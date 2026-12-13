import Submission.M115
import Submission.M128
import Submission.M140
import Submission.M4
import Submission.M6
import Submission.M60
import Submission.M62
import Submission.M73
import Submission.M75
import Submission.M77
import Submission.M78
import Submission.M83

set_option autoImplicit true
set_option maxHeartbeats 800000

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit tiles: `l2et_hi`

The region `[128, hi)` of the explicit placement, with the junk arena, fits below `2^(w-1)`:
the arena of depth `d` spans at most `(4·rank)^(d+5)` cells, the depth is at most `2·mid+2`, and
the ragged width and the job count are polynomial in `n`, while `w = l2weW·(log₂ n+2)`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem l2eh_choose_sum_le (m N : ℕ) : ∑ k ∈ Finset.range m, N.choose k ≤ 2^N := by
  calc ∑ k ∈ Finset.range m, N.choose k ≤ ∑ k ∈ Finset.range ((N+1)+m), N.choose k :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    _ = ∑ k ∈ Finset.range (N+1), N.choose k := by
        have h0 : ∑ i ∈ Finset.range m, N.choose (N+1+i) = 0 :=
          Finset.sum_eq_zero (fun i _ => Nat.choose_eq_zero_of_lt (by omega))
        rw [Finset.sum_range_add, h0, add_zero]
    _ = 2^N := Nat.sum_range_choose N

theorem l2eh_trace_le {a b Q : ℕ} (ha : a ≤ Q) (hb : b ≤ Q) (n : ℕ) :
    selectorTraceSpace a b n ≤ (2*Q)^n := by
  induction n with
  | zero => simp [selectorTraceSpace]
  | succ n ih =>
    have h1 : b*selectorTraceSpace a b n ≤ Q*(2*Q)^n := Nat.mul_le_mul hb ih
    have h2 : a^(n+1) ≤ Q*(2*Q)^n := by
      rw [pow_succ']
      exact Nat.mul_le_mul ha ((Nat.pow_le_pow_left ha n).trans (Nat.pow_le_pow_left (by omega) n))
    simp only [selectorTraceSpace]
    calc _ ≤ Q*(2*Q)^n+Q*(2*Q)^n := Nat.add_le_add h1 h2
      _ = (2*Q)^(n+1) := by ring

theorem l2eh_visit_le {a b Q : ℕ} (ha : a ≤ Q) (hb : b ≤ Q) (hQ : 1 ≤ Q) (n : ℕ) :
    SelectorBuildTask.visitFuel a b n ≤ (4*Q)^(n+1) := by
  induction n with
  | zero => simp [SelectorBuildTask.visitFuel]; omega
  | succ n ih =>
    simp only [SelectorBuildTask.visitFuel]
    have hX4 : 4*Q ≤ (4*Q)^(n+1) := Nat.le_self_pow (by omega) _
    have h1 : b*(SelectorBuildTask.visitFuel a b n+1) ≤ Q*(2*(4*Q)^(n+1)) :=
      Nat.mul_le_mul hb (by omega)
    have h1' : Q*(2*(4*Q)^(n+1)) = 2*(Q*(4*Q)^(n+1)) := by ring
    have h2 : a^(n+1) ≤ (4*Q)^(n+1) :=
      (Nat.pow_le_pow_left ha _).trans (Nat.pow_le_pow_left (by omega) _)
    have h3 : (4*Q)^(n+1+1) = 4*(Q*(4*Q)^(n+1)) := by rw [pow_succ]; ring
    have h4 : (4*Q)^(n+1) ≤ Q*(4*Q)^(n+1) := Nat.le_mul_of_pos_left _ hQ
    rw [h3]
    omega

theorem l2eh_arena_le (st R I C Q d : ℕ) (hQ : 1 ≤ Q) (h1 : R*I ≤ Q) (h2 : I*C ≤ Q)
    (h3 : R*C ≤ Q) :
    (SelectorTileArena.mk st R I C Q d).endAddress+1 ≤ st+(4*Q)^(d+5) := by
  simp only [SelectorTileArena.endAddress,SelectorTileArena.records,SelectorTileArena.stack,
    SelectorTileArena.offset,SelectorTileArena.space,SelectorTileArena.power,
    SelectorTileArena.outputWork,SelectorTileArena.products,SelectorTileArena.rightWork,
    SelectorTileArena.leftWork,SelectorTileArena.rightInput,SelectorTileArena.leftInput,
    SelectorTileArena.metadata,SelectorTileMetadataLayout.limit,SelectorTileArena.outCoef,
    SelectorTileArena.rightCoef,SelectorTileArena.leftCoef,SelectorTileArena.reserve,
    SelectorTileArena.outWidth,SelectorTileArena.leftWidth,SelectorTileArena.rightWidth]
  have hX4 : 4*Q ≤ (4*Q)^(d+1) := Nat.le_self_pow (by omega) _
  have hpw : ∀ a ≤ Q, a^d ≤ (4*Q)^(d+1) := fun a ha =>
    (Nat.pow_le_pow_left (show a ≤ 4*Q by omega) d).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hS : ∀ a ≤ Q, ∀ b ≤ Q, selectorTraceSpace a b d ≤ (4*Q)^(d+1) := fun a ha b hb =>
    (l2eh_trace_le ha hb d).trans
      ((Nat.pow_le_pow_left (by omega) d).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have hXQ : (4*Q)^(d+1) ≤ Q*(4*Q)^(d+1) := Nat.le_mul_of_pos_left _ hQ
  have hV : ∀ a ≤ Q, ∀ b ≤ Q, 6*(1+2*b)*SelectorBuildTask.visitFuel a b d ≤ 18*(Q*(4*Q)^(d+1)) :=
    fun a ha b hb => by
      have := l2eh_visit_le ha hb hQ d
      calc 6*(1+2*b)*SelectorBuildTask.visitFuel a b d ≤ 6*(1+2*Q)*(4*Q)^(d+1) :=
            Nat.mul_le_mul (by omega) this
        _ = 6*(4*Q)^(d+1)+12*(Q*(4*Q)^(d+1)) := by ring
        _ ≤ _ := by omega
  have hd : d ≤ (4*Q)^(d+1) :=
    (Nat.lt_two_pow_self (n := d)).le.trans
      ((Nat.pow_le_pow_left (by omega) d).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have hQQ : Q*Q ≤ Q*(4*Q)^(d+1) := Nat.mul_le_mul_left Q (by omega)
  have p1 : Q*(R*I) ≤ Q*Q := Nat.mul_le_mul_left Q h1
  have p2 : Q*(I*C) ≤ Q*Q := Nat.mul_le_mul_left Q h2
  have p3 : R*C*Q ≤ Q*Q := Nat.mul_le_mul_right Q h3
  have e1 := hpw (R*I) h1
  have e2 := hpw (I*C) h2
  have e3 := hpw Q le_rfl
  have s1 := hS Q le_rfl (R*I) h1
  have s2 := hS Q le_rfl (I*C) h2
  have s3 := hS (R*C) h3 Q le_rfl
  have v1 := hV Q le_rfl (R*I) h1
  have v2 := hV Q le_rfl (I*C) h2
  have v3 := hV (R*C) h3 Q le_rfl
  have hfin : 256*(Q*(4*Q)^(d+1)) ≤ (4*Q)^(d+5) := by
    have e : (4*Q)^(d+5) = (4*Q)^4*(4*Q)^(d+1) := by
      rw [← pow_add]; congr 1; omega
    have hq4 : Q ≤ Q^4 := Nat.le_self_pow (by norm_num) Q
    have e4 : (4*Q)^4 = 256*Q^4 := by ring
    rw [e, e4]
    calc 256*(Q*(4*Q)^(d+1)) = (256*Q)*(4*Q)^(d+1) := by ring
      _ ≤ (256*Q^4)*(4*Q)^(d+1) := Nat.mul_le_mul_right _ (by omega)
  omega

theorem l2eh_act : l2wAction.rank < 2^l2weAct ∧ l2wAction.formula.scale.toNat < 2^l2weAct := by
  have h : l2wAction.rank+l2wAction.formula.scale.toNat+(l2wAction.words.map Int.natAbs).sum+2 <
      2^(Nat.log 2 (l2wAction.rank+l2wAction.formula.scale.toNat+
        (l2wAction.words.map Int.natAbs).sum+2)+1) :=
    Nat.lt_pow_succ_log_self (by decide) _
  unfold l2weAct
  constructor <;> omega

theorem l2eh_span_le (d : ℕ) : l2weSpan d ≤ 2^((l2weAct+2)*(d+5)) := by
  obtain ⟨t, ht, hR, hI, hC, -, h1, h2, h3⟩ := l2wAction_spec
  have hQ : 1 ≤ l2wAction.rank := by
    have : 0 < l2wAction.rows*l2wAction.inner := by rw [hR, hI]; positivity
    omega
  have hA := l2eh_act.1
  have hE := l2eh_arena_le 0 l2wAction.rows l2wAction.inner l2wAction.cols l2wAction.rank d hQ h1 h2 h3
  have h4 : 2^(l2weAct+2) = 4*2^l2weAct := by ring
  calc l2weSpan d ≤ 0+(4*l2wAction.rank)^(d+5) := hE
    _ ≤ (2^(l2weAct+2))^(d+5) := by
        rw [zero_add]; exact Nat.pow_le_pow_left (by omega) _
    _ = _ := by rw [← pow_mul]

theorem l2eh_depth_le {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} [NeZero (outer x hp)]
    (hW : l2Win x hp ≤ outer x hp) (g : L2WGroup (mid x hp) (outer x hp)) :
    l2wDepth x hp hW g ≤ 2*mid x hp+2 := by
  obtain ⟨t, ht, -, hI, -⟩ := l2wAction_spec
  have hI2 : 1 < l2wAction.inner := by rw [hI]; exact Nat.one_lt_pow ht.ne' (by norm_num)
  have hsum : l2wInner x hp hW g ≤ 2^(l2Win x hp) := by
    unfold l2wInner
    rw [Fin.sum_univ_eq_sum_range (fun j => (l2Win x hp).choose j)]
    exact l2eh_choose_sum_le _ _
  have hc : Nat.clog l2wAction.inner (l2wInner x hp hW g) ≤ l2Win x hp :=
    (Nat.clog_le_iff_le_pow hI2).mpr (hsum.trans (Nat.pow_le_pow_left hI2 _))
  have hW2 : l2Win x hp ≤ 2*mid x hp+1 := by unfold l2Win; omega
  unfold l2wDepth
  omega

theorem l2eh_packed_le {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {plan : Plan x hp} {pairC : ℕ}
    (hFit : (x.s*x.p)^4 ≤ x.n) (hGood : PlanGood x hp plan pairC) :
    l2Packed x hp plan ≤ 2^(4*Nat.log 2 x.n+16) := by
  have hM := l2wm_mid_le hp hFit
  have hT := l2wm_mid_outer_le x hp
  have hAct (j : ℕ) : l2Active x hp plan j ≤ selectorLowFullFoldCutoff (mid x hp) := by
    unfold l2Active; omega
  have hSum : l2Packed x hp plan ≤ 2*(l2Jobs x hp plan*selectorLowFullFoldCutoff (mid x hp)) := by
    unfold l2Packed selectorLowRaggedPrefix
    have := Finset.sum_le_sum (s := Finset.range (l2Jobs x hp plan)) (fun j _ => hAct j)
    simp only [Finset.sum_const,Finset.card_range,smul_eq_mul] at this
    omega
  have hcop : l2Copies x hp plan ≤ 2^(4*mid x hp) := by
    unfold l2Copies selectorLowChannelCardPrefix
    rw [lowRunSite_card]
    have h1 := l2eh_choose_sum_le (selectorLowFullFoldCutoff (mid x hp)) (2*mid x hp)
    have h2 : plan.shiftsL.length*plan.shiftsR.length ≤ 2^mid x hp*2^mid x hp :=
      Nat.mul_le_mul hGood.1 hGood.2.1
    calc _ ≤ 2^(2*mid x hp)*(2^mid x hp*2^mid x hp) := Nat.mul_le_mul h1 h2
      _ = 2^(4*mid x hp) := by rw [← pow_add, ← pow_add]; congr 1; omega
  have hMp := Nat.lt_two_pow_self (n := mid x hp)
  have hcut : selectorLowFullFoldCutoff (mid x hp) ≤ 2^(mid x hp) :=
    (selectorLowFullFoldCutoff_le _).trans (by omega)
  have hruns : runs x hp ≤ 2^(mid x hp+5) := by
    have : 2^(mid x hp+5) = 32*2^(mid x hp) := by ring
    show 2*(mid x hp+outer x hp)+1 ≤ _
    omega
  have hs : x.s ≤ x.n := by
    have h1 : x.s ≤ x.s*x.p := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne x.p))
    have h2 : x.s*x.p ≤ (x.s*x.p)^4 := Nat.le_self_pow (by norm_num) _
    omega
  have hn2 : x.n < 2^(Nat.log 2 x.n+1) := Nat.lt_pow_succ_log_self (by decide) x.n
  have hlen : x.len ≤ 2^(3*Nat.log 2 x.n+4) := by
    have e : 2^(Nat.log 2 x.n+2) = 2*2^(Nat.log 2 x.n+1) := by ring
    have hq : (x.n+x.s-1)/x.s ≤ 2^(Nat.log 2 x.n+2) := (Nat.div_le_self _ _).trans (by omega)
    have hnn : x.n*x.n ≤ 2^(Nat.log 2 x.n+1)*2^(Nat.log 2 x.n+1) := Nat.mul_le_mul hn2.le hn2.le
    show (x.n+x.s-1)/x.s*(x.n*x.n) ≤ _
    calc _ ≤ 2^(Nat.log 2 x.n+2)*(2^(Nat.log 2 x.n+1)*2^(Nat.log 2 x.n+1)) := Nat.mul_le_mul hq hnn
      _ = 2^(3*Nat.log 2 x.n+4) := by rw [← pow_add, ← pow_add]; congr 1; omega
  calc l2Packed x hp plan
      ≤ 2*(x.len*runs x hp*l2Copies x hp plan*selectorLowFullFoldCutoff (mid x hp)) := hSum
    _ ≤ 2*(2^(3*Nat.log 2 x.n+4)*2^(mid x hp+5)*2^(4*mid x hp)*2^(mid x hp)) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hlen hruns) hcop) hcut)
    _ = 2^(1+(3*Nat.log 2 x.n+4)+(mid x hp+5)+4*mid x hp+mid x hp) := by ring
    _ ≤ 2^(4*Nat.log 2 x.n+16) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem l2eh_len_le {M k : ℕ} (D : List (L2WJob M k)) (h : ∀ J ∈ D, 1 ≤ l2weCnt J) :
    D.length ≤ (D.map l2weCnt).sum := by
  induction D with
  | nil => simp
  | cons J D ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have h1 := h J (by simp)
    have h2 := ih (fun J' hJ' => h J' (by simp [hJ']))
    omega

theorem l2eh_blk_le {M k : ℕ} (w S : ℕ) (D : List (L2WJob M k)) (h : ∀ J ∈ D, l2weSpan J.depth ≤ S) :
    (D.map (l2weBlk w)).sum ≤ (D.map l2weCnt).sum+D.length*(6+w+S) := by
  induction D with
  | nil => simp
  | cons J D ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have h1 := h J (by simp)
    have h2 := ih (fun J' hJ' => h J' (by simp [hJ']))
    have h3 : l2weBits w J.depth ≤ w := by unfold l2weBits; omega
    have h4 : (D.length+1)*(6+w+S) = D.length*(6+w+S)+(6+w+S) := by ring
    have h5 : l2weBlk w J = l2weCnt J+6+l2weBits w J.depth+l2weSpan J.depth := rfl
    rw [h4, h5]
    omega

theorem l2et_hi_done : stub_pi% @APSPResearch.Frontier.l2et_hi.stmt := by
  intro x _ hp hn source plan pairC hP hFit hGood D hD w
  have hw : w = 200*Nat.log 2 x.n+400+64*(l2weAct*Nat.log 2 x.n)+128*l2weAct := by
    show l2weW*(Nat.log 2 x.n+2) = _
    unfold l2weW; ring
  have hM := l2wm_mid_le hp hFit
  have hAct := l2eh_act
  obtain ⟨G, hGd⟩ : ∃ G, G = 2^(5*Nat.log 2 x.n+21) := ⟨_, rfl⟩
  obtain ⟨Y, hYd⟩ : ∃ Y, Y = 2^((l2weAct+2)*(Nat.log 2 x.n+9)) := ⟨_, rfl⟩
  have hZ : (l2weAct+2)*(Nat.log 2 x.n+9) =
      l2weAct*Nat.log 2 x.n+9*l2weAct+2*Nat.log 2 x.n+18 := by ring
  have hspan : ∀ d ≤ Nat.log 2 x.n+4, l2weSpan d ≤ Y := fun d hd => by
    rw [hYd]
    exact (l2eh_span_le d).trans (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (by omega)))
  have hwY : w ≤ Y := by
    have hA2 := Nat.lt_two_pow_self (n := l2weAct)
    have hL2 := Nat.lt_two_pow_self (n := Nat.log 2 x.n)
    have e1 : 2^(l2weAct+8) = 256*2^l2weAct := by ring
    have e2 : 2^(Nat.log 2 x.n+1) = 2*2^(Nat.log 2 x.n) := by ring
    have hwE : w = (200+64*l2weAct)*(Nat.log 2 x.n+2) := by rw [hw]; ring
    calc w = (200+64*l2weAct)*(Nat.log 2 x.n+2) := hwE
      _ ≤ 2^(l2weAct+8)*2^(Nat.log 2 x.n+1) := Nat.mul_le_mul (by omega) (by omega)
      _ = 2^(l2weAct+8+(Nat.log 2 x.n+1)) := by rw [← pow_add]
      _ ≤ Y := by rw [hYd]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hG1 : 1 ≤ G := by rw [hGd]; exact Nat.one_le_two_pow
  have hY1 : 1 ≤ Y := by rw [hYd]; exact Nat.one_le_two_pow
  have hGY : G ≤ G*Y := Nat.le_mul_of_pos_right _ hY1
  have hYG : Y ≤ G*Y := Nat.le_mul_of_pos_left _ hG1
  have hfin : ∀ c, c ≤ 512*(G*Y) → c ≤ 2^(w-1) := fun c hc => hc.trans (by
    rw [hGd, hYd, show (512 : ℕ) = 2^9 by norm_num, ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega))
  have hs0 := hspan 0 (by omega)
  rcases hD with ⟨h0, rfl⟩ | ⟨_, hW, hG⟩
  · have hP0 := l2et_outer0_done (plan := plan) hP h0
    refine ⟨?_, fun j => j.elim0⟩
    unfold l2weHi l2weBank l2weBase l2weStage
    simp only [List.map_nil, List.sum_nil, List.length_nil, hP0]
    apply hfin
    omega
  · have hcnt := (l2et_count_done hG).1
    have hmem : ∀ J ∈ D, J.depth ≤ Nat.log 2 x.n+4 ∧ 1 ≤ l2weCnt J := by
      intro J hJ
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hJ
      have hs : D[i].depth = l2wDepth x hp hW D[i].grp ∧ 0 < D[i].rows.length ∧ _ ∧
          0 < D[i].cols.length ∧ _ := hG.2.2.1 ⟨i, hi⟩
      have := l2eh_depth_le hW D[i].grp
      refine ⟨by omega, ?_⟩
      unfold l2weCnt; exact Nat.mul_pos hs.2.1 hs.2.2.2.1
    have hlen := l2eh_len_le D (fun J hJ => (hmem J hJ).2)
    have hblk := l2eh_blk_le w Y D (fun J hJ => hspan _ (hmem J hJ).1)
    have hpk := l2eh_packed_le hFit hGood
    have hT := l2wm_mid_outer_le x hp
    have hout : outer x hp ≤ 2^(Nat.log 2 x.n+5) := by
      have hMp := Nat.lt_two_pow_self (n := mid x hp)
      have e : 2^(mid x hp+4) = 16*2^(mid x hp) := by ring
      have : outer x hp ≤ 2^(mid x hp+4) := by omega
      exact this.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hK : outer x hp*l2Packed x hp plan ≤ G := by
      rw [hGd]
      refine (Nat.mul_le_mul hout hpk).trans ?_
      rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpkG : l2Packed x hp plan ≤ G := by
      rw [hGd]; exact hpk.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hDY : D.length*(6+w+Y) ≤ 6*G+2*(G*Y) := by
      have hDG : D.length ≤ G := by omega
      calc D.length*(6+w+Y) ≤ G*(6+2*Y) := Nat.mul_le_mul hDG (by omega)
        _ = 6*G+2*(G*Y) := by ring
    refine ⟨?_, ?_⟩
    · unfold l2weHi l2weBank l2weBase l2weStage
      apply hfin
      omega
    · intro j
      have hd := (hmem D[j] (List.getElem_mem _)).1
      have e : l2weAct*(Nat.log 2 x.n+4) = l2weAct*Nat.log 2 x.n+4*l2weAct := by ring
      have hAd : l2weAct*D[j].depth ≤ l2weAct*(Nat.log 2 x.n+4) := Nat.mul_le_mul_left _ hd
      unfold l2weDiv
      calc l2wAction.formula.scale.toNat^D[j].depth ≤ (2^l2weAct)^D[j].depth :=
            Nat.pow_le_pow_left hAct.2.le _
        _ = 2^(l2weAct*D[j].depth) := by rw [← pow_mul]
        _ < 2^(w-1) := Nat.pow_lt_pow_right (by norm_num) (by omega)

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit tiles: the value part

`l2et_value_done : type_of% @l2et_value`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open scoped Matrix Polynomial

noncomputable section

theorem ev_inner_le {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hW : l2Win x hp ≤ outer x hp}
    (g : L2WGroup (mid x hp) (outer x hp)) : l2wInner x hp hW g ≤ 2^outer x hp := by
  unfold l2wInner
  rw [Fin.sum_univ_eq_sum_range (fun j => (l2Win x hp).choose j)]
  calc _ ≤ ∑ j ∈ Finset.range (l2Win x hp+1), (l2Win x hp).choose j := by
        apply Finset.sum_le_sum_of_ne_zero
        intro j _ hj
        have : j ≤ l2Win x hp := by
          by_contra h
          exact hj (Nat.choose_eq_zero_of_lt (not_le.mp h))
        simpa using Nat.lt_succ_of_le this
    _ = 2^l2Win x hp := Nat.sum_range_choose _
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hW

theorem ev_inner_ge : 2 ≤ l2wAction.inner := by
  obtain ⟨t,ht,-,h,-⟩ := l2wAction_spec
  rw [h]
  calc 2 ≤ 2^10 := by norm_num
    _ ≤ (2^10)^t := Nat.le_self_pow (by omega) _

theorem ev_depth_le {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hW : l2Win x hp ≤ outer x hp}
    (g : L2WGroup (mid x hp) (outer x hp)) : l2wDepth x hp hW g ≤ outer x hp+1 := by
  unfold l2wDepth
  have : Nat.clog l2wAction.inner (l2wInner x hp hW g) ≤ outer x hp := by
    rw [Nat.clog_le_iff_le_pow (by have := ev_inner_ge; omega)]
    exact (ev_inner_le g).trans (Nat.pow_le_pow_left ev_inner_ge _)
  omega

theorem ev_log_scale (d : ℕ) : Nat.log 2 (l2weDiv d) ≤ d*l2weAct := by
  have hs : l2wAction.formula.scale.toNat < 2^l2weAct := by
    unfold l2weAct
    refine lt_of_le_of_lt ?_ (Nat.lt_pow_succ_log_self (by norm_num) _)
    omega
  have hne : l2weDiv d ≠ 0 := (l2weDiv_pos d).ne'
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [l2weDiv]
  · have : l2weDiv d < 2^(d*l2weAct) := by
      unfold l2weDiv
      rw [mul_comm, pow_mul]
      exact Nat.pow_lt_pow_left hs hd.ne'
    exact (Nat.log_lt_of_lt_pow hne this).le

theorem ev_A_le {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
    {plan : Plan x hp} [NeZero (outer x hp)] {hW : l2Win x hp ≤ outer x hp}
    (J : L2WJob (mid x hp) (outer x hp)) (r c : ℕ) :
    |l2wAEntry x hp hn source plan hW J r c| ≤ 1 ∧
      (l2wInner x hp hW J.grp ≤ c → l2wAEntry x hp hn source plan hW J r c = 0) := by
  unfold l2wAEntry
  constructor
  · split_ifs with h
    · unfold selectorLowGroupedDegreeSelector lowWindowSelectorRow
      split_ifs <;> simp
    · simp
  · intro hc
    rw [dite_eq_right_iff.mpr (fun h => absurd h.2 (not_lt.mpr hc))]

theorem ev_pow_bound (M k : ℕ) :
    (2 : ℤ)^k*(4^(k+k)*((12 : ℤ)^(M+k)*((2 : ℤ)^(M+k)*2^k)*2^(2*M))) ≤ 2^(11*(M+k)) := by
  have h4 : (4 : ℤ)^(k+k) = 2^(2*(k+k)) := by rw [pow_mul]; norm_num
  have h12 : (12 : ℤ)^(M+k) ≤ 2^(4*(M+k)) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  calc (2 : ℤ)^k*(4^(k+k)*((12 : ℤ)^(M+k)*((2 : ℤ)^(M+k)*2^k)*2^(2*M)))
      ≤ 2^k*(2^(2*(k+k))*(2^(4*(M+k))*((2 : ℤ)^(M+k)*2^k)*2^(2*M))) := by
        rw [h4]; gcongr
    _ = 2^(k+(2*(k+k)+(4*(M+k)+((M+k)+k)+2*M))) := by ring
    _ ≤ 2^(11*(M+k)) := pow_le_pow_right₀ (by norm_num) (by omega)

theorem l2et_value_done : stub_pi% @l2et_value.stmt := by
  intro x _ hp hn source plan pairC hP hFit hGood _ hW D hD w j
  have hM := l2wm_mid_le hp hFit
  have hT := l2wm_mid_outer_le x hp
  have hw : w = (200+64*l2weAct)*(Nat.log 2 x.n+2) := rfl
  obtain ⟨hdep,-,-,-,-⟩ := hD.2.2.1 j
  have hd : D[j].depth ≤ outer x hp+1 := hdep ▸ ev_depth_le _
  have hlog := ev_log_scale D[j].depth
  have hAr := ev_arith (mid x hp) (outer x hp) (Nat.log 2 x.n) D[j].depth l2weAct w hM (by omega) hd hw
  obtain ⟨E, hE⟩ : ∃ E, E = 11*(mid x hp+outer x hp) := ⟨_, rfl⟩
  rw [← hE] at hAr
  have hBB1 : ∀ c v, |l2etB x hp hn source plan hW D j c v| ≤ 4^(outer x hp+outer x hp)*evCompB x hp := by
    intro c v
    have := ev_bentry_abs_le (hn := hn) (source := source) (plan := plan) (hW := hW) D[j] c v
    simpa [l2etB] using this
  have hP0 : (0 : ℤ) ≤ 4^(outer x hp+outer x hp)*evCompB x hp := by
    unfold evCompB evRawB; positivity
  have hpow := ev_pow_bound (mid x hp) (outer x hp)
  rw [← hE] at hpow
  have hk1 : (1 : ℤ) ≤ 2^(outer x hp) := one_le_pow₀ (by norm_num)
  have hBB2 : (4 : ℤ)^(outer x hp+outer x hp)*evCompB x hp ≤ 2^E := by
    refine le_trans ?_ hpow
    unfold evCompB evRawB
    nlinarith [hP0, hk1, show (0 : ℤ) ≤ 4^(outer x hp+outer x hp)*((12 : ℤ)^(mid x hp+outer x hp)*((2 : ℤ)^(mid x hp+outer x hp)*2^(outer x hp))*2^(2*mid x hp)) from by positivity]
  have hBB : ∀ c v, |l2etB x hp hn source plan hW D j c v| ≤ 2^E := fun c v => (hBB1 c v).trans hBB2
  have hAA : ∀ r c, |l2etA x hp hn source plan hW D j r c| ≤ 1 ∧
      (l2wInner x hp hW D[j].grp ≤ c → l2etA x hp hn source plan hW D j r c = 0) := by
    intro r c
    have := ev_A_le (hn := hn) (source := source) (plan := plan) (hW := hW) D[j] r c
    simpa [l2etA] using this
  have hSig : ∀ z : ℤ, |z| ≤ 2^E → h2QSigned w z := by
    intro z hz
    have h1 : (2 : ℤ)^E ≤ 2^(w-1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (2 : ℤ)^E < 2^(w-1) := pow_lt_pow_right₀ (by norm_num) (by omega)
    obtain ⟨a,b⟩ := abs_le.mp hz
    exact ⟨by linarith,by linarith⟩
  refine ⟨?_,fun r c => hSig _ ?_,fun c v => hSig _ (hBB c v)⟩
  · intro t _
    have hv := ev_val_bound D[j].depth D[j].cols.length (l2etA x hp hn source plan hW D j)
      (l2etB x hp hn source plan hW D j) (l2wInner x hp hW D[j].grp)
      (4^(outer x hp+outer x hp)*evCompB x hp) (fun r c => (hAA r c).1) (fun r c => (hAA r c).2)
      hBB1 t
    have hm : (l2wInner x hp hW D[j].grp : ℤ) ≤ 2^(outer x hp) := by exact_mod_cast ev_inner_le _
    have h1 : |l2etVal D[j].depth D[j].cols.length (l2etA x hp hn source plan hW D j)
        (l2etB x hp hn source plan hW D j) t| ≤ 2^E :=
      hv.trans ((mul_le_mul_of_nonneg_right hm hP0).trans hpow)
    have hbits : E < l2weBits w D[j].depth := by unfold l2weBits; omega
    have h2 : (2 : ℤ)^E < 2^(l2weBits w D[j].depth) := pow_lt_pow_right₀ (by norm_num) hbits
    have h3 := h1.trans_lt h2
    rw [Int.abs_eq_natAbs] at h3
    exact_mod_cast h3
  · exact (hAA r c).1.trans (one_le_pow₀ (by norm_num))

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit place: the `src` loop

Round `j < t` of the place stage. It writes the `src` row `[aP j, bP j, cur, cur+cnt]` at
`fr+4j` and zeroes the two lists `[cur, cur+2cnt)` with `fill`. Here `cnt = nr·nc` comes from
the plan row `tab+8j`, `aP j = M(at+j)` (the A-panel table), and `bP j = M(bt+j)`.
The registers used are `2 fr, 4 bt, 7 tab, 11 at, 12 cur`, with `13` as the counter.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

def l2wepRound (pFill : ℕ) : Stmt :=
  .set 14 (v 7 +' k 8 *' v 13) ;;
  .set 15 (M (v 14 +' k 1) *' M (v 14 +' k 3)) ;;
  .set 16 (v 2 +' k 4 *' v 13) ;;
  .store (v 16) (M (v 11 +' v 13)) ;;
  .store (v 16 +' k 1) (M (v 4 +' v 13)) ;;
  .store (v 16 +' k 2) (v 12) ;;
  .store (v 16 +' k 3) (v 12 +' v 15) ;;
  .call pFill [v 12,k 2 *' v 15,k 0] 17 ;;
  .set 12 (v 12 +' k 2 *' v 15)

/-- The values of a run of the loop. -/
structure L2wepCfg where
  fr : ℕ
  bt : ℕ
  tab : ℕ
  apt : ℕ
  E : ℕ
  t : ℕ
  nr : ℕ → ℕ
  nc : ℕ → ℕ
  aP : ℕ → ℕ
  bP : ℕ → ℕ

namespace L2wepCfg

variable (c : L2wepCfg)

def cnt (j : ℕ) : ℕ := c.nr j*c.nc j

def cur (j : ℕ) : ℕ := c.E+2*∑ i ∈ Finset.range j, c.cnt i

def row (i : ℕ) : List ℕ := [c.aP i,c.bP i,c.cur i,c.cur i+c.cnt i]

def memP (μ : ℕ → ℤ) (j z : ℕ) : ℤ :=
  if c.fr ≤ z ∧ z < c.fr+4*j then ((c.row ((z-c.fr)/4)).getD ((z-c.fr)%4) 0 : ℤ)
  else if c.E ≤ z ∧ z < c.cur j then 0 else μ z

theorem cur_succ (j : ℕ) : c.cur (j+1) = c.cur j+2*c.cnt j := by
  simp [cur,Finset.sum_range_succ]; ring

theorem cur_mono {i j : ℕ} (h : i ≤ j) : c.cur i ≤ c.cur j := by
  unfold cur
  have := Finset.sum_le_sum_of_subset (f := c.cnt) (Finset.range_mono h)
  omega

/-- The facts of a run. -/
structure Ok (lim : Limits) (μ : ℕ → ℤ) (live : Set ℤ) : Prop where
  rows : ∀ j < c.t, μ (c.tab+8*j+1) = c.nr j ∧ μ (c.tab+8*j+3) = c.nc j ∧
    ((c.tab+8*j+1 : ℕ) : ℤ) ∈ live ∧ ((c.tab+8*j+3 : ℕ) : ℤ) ∈ live ∧ c.tab+8*j+3 < c.fr
  aps : ∀ j < c.t, μ (c.apt+j) = c.aP j ∧ ((c.apt+j : ℕ) : ℤ) ∈ live
  bps : ∀ j < c.t, μ (c.bt+j) = c.bP j ∧ ((c.bt+j : ℕ) : ℤ) ∈ live ∧ c.bt+j < c.fr
  lay1 : c.fr+4*c.t ≤ c.apt
  lay2 : c.apt+c.t ≤ c.E
  sp : c.cur c.t ≤ lim.space
  sw : (lim.space : ℤ) ≤ lim.word
  wP : ∀ j < c.t, c.aP j ≤ lim.space ∧ c.bP j ≤ lim.space
  w8 : (8 : ℤ) ≤ lim.word

/-- The registers of the loop. -/
def Regs (σ : State) : Prop :=
  σ.loc 2 = c.fr ∧ σ.loc 4 = c.bt ∧ σ.loc 7 = c.tab ∧ σ.loc 11 = c.apt

theorem Regs.of {c : L2wepCfg} {σ σ' : State} (h : c.Regs σ)
    (hl : ∀ y, y = 2 ∨ y = 4 ∨ y = 7 ∨ y = 11 → σ'.loc y = σ.loc y) : c.Regs σ' := by
  obtain ⟨h2,h4,h7,h11⟩ := h
  exact ⟨by rw [hl 2 (by omega)]; exact h2,by rw [hl 4 (by omega)]; exact h4,
    by rw [hl 7 (by omega)]; exact h7,by rw [hl 11 (by omega)]; exact h11⟩

/-- The invariant before round `j`. -/
def Inv (μ : ℕ → ℤ) (live : Set ℤ) (j : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  c.Regs σ ∧ σ.loc 12 = c.cur j ∧ σ.mem = c.memP μ j ∧ live ⊆ r ∧
  (∀ z, (c.fr ≤ z ∧ z < c.fr+4*j) ∨ (c.E ≤ z ∧ z < c.cur j) → (z : ℤ) ∈ r)

end L2wepCfg

def l2wepTime (cnt : ℕ) : ℕ := 26*cnt+80

section Round

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 12000000 in
theorem l2wepRound_iends {pFill : ℕ} (hFill : P[pFill]? = some fillBody) (hd : d < lim.depth)
    {c : L2wepCfg} {μ : ℕ → ℤ} {live : Set ℤ} (ok : c.Ok lim μ live)
    {j : ℕ} {σ : State} {r : Set ℤ} (hj : j < c.t) (h13 : σ.loc 13 = (j : ℤ))
    (hI : c.Inv μ live j σ r) :
    IEnds lim P d (l2wepRound pFill) σ r (l2wepTime (c.cnt j)) fun σ' r' =>
      σ'.loc 13 = j ∧ (∀ y < 12, σ'.loc y = σ.loc y) ∧
        c.Inv μ live (j+1) { σ' with loc := Function.update σ'.loc 13 ((j : ℤ)+1) } r' := by
  obtain ⟨hR,h12,hm,hl,hw⟩ := hI
  have hR0 := hR
  obtain ⟨g2,g4,g7,g11⟩ := hR
  obtain ⟨m1,m3,l1,l3,s3⟩ := ok.rows j hj
  obtain ⟨ma,la⟩ := ok.aps j hj
  obtain ⟨mb,lb,sb⟩ := ok.bps j hj
  obtain ⟨wa,wb⟩ := ok.wP j hj
  have lay1 := ok.lay1
  have lay2 := ok.lay2
  have hsp := ok.sp
  have hsw := ok.sw
  have hcj : c.cur (j+1) ≤ c.cur c.t := c.cur_mono (by omega)
  have hcs := c.cur_succ j
  have hE : c.E ≤ c.cur j := by have := c.cur_mono (Nat.zero_le j); simpa [L2wepCfg.cur] using this
  have hcnt : c.cnt j = c.nr j*c.nc j := rfl
  have wsp : ((lim.space : ℕ) : ℤ) ≤ lim.word := hsw
  have hj4 : 4*j+4 ≤ 4*c.t := by omega
  -- reads outside the written parts
  have hmR (z : ℕ) (hz : z < c.fr ∨ (c.fr+4*c.t ≤ z ∧ z < c.E)) : σ.mem z = μ z := by
    rw [hm]; unfold L2wepCfg.memP; split_ifs <;> first | rfl | omega
  have e14 : ESR lim σ r (v 7 +' k 8 *' v 13) ((c.tab+8*j : ℕ) : ℤ) :=
    ESR.addN (ESR.var g7) (ESR.mulN (ESR.const (by omega)) (ESR.var h13) (l2we_wle (y := lim.space) (by omega) wsp))
      (l2we_wle (y := lim.space) (by omega) wsp)
  refine IEnds.setG e14 (by simp only [Expr.cost,l2wepTime]; omega) fun σ1 a1 a2 a3 => ?_
  have hmem1 : σ1.mem = σ.mem := a3
  have hcw : ((c.nr j*c.nc j : ℕ) : ℤ) ≤ lim.word := l2we_wle (y := lim.space) (by
    have : 2*c.cnt j ≤ c.cur (j+1) := by omega
    rw [hcnt] at this; omega) wsp
  have hnr : c.nr j ≤ lim.space ∨ c.nc j = 0 := by
    rcases Nat.eq_zero_or_pos (c.nc j) with h|h
    · exact Or.inr h
    · left; have : c.nr j ≤ c.nr j*c.nc j := Nat.le_mul_of_pos_right _ h
      have : 2*c.cnt j ≤ c.cur (j+1) := by omega
      rw [hcnt] at this; omega
  have hnc : c.nc j ≤ lim.space ∨ c.nr j = 0 := by
    rcases Nat.eq_zero_or_pos (c.nr j) with h|h
    · exact Or.inr h
    · left; have : c.nc j ≤ c.nr j*c.nc j := Nat.le_mul_of_pos_left _ h
      have : 2*c.cnt j ≤ c.cur (j+1) := by omega
      rw [hcnt] at this; omega
  -- the counts: if a factor is `0` the bound of the other is not needed
  have eNR : ESR lim σ1 r (M (v 14 +' k 1)) (c.nr j : ℤ) :=
    ESR.load (ESR.addN (ESR.var a1) (ESR.const (by omega)) (l2we_wle (y := lim.space) (by omega) wsp))
      (by omega) (by rw [hmem1,hmR _ (Or.inl (by omega)),m1]) (hl l1)
  have eNC : ESR lim σ1 r (M (v 14 +' k 3)) (c.nc j : ℤ) :=
    ESR.load (ESR.addN (ESR.var a1) (ESR.const (by omega)) (l2we_wle (y := lim.space) (by omega) wsp))
      (by omega) (by rw [hmem1,hmR _ (Or.inl (by omega)),m3]) (hl l3)
  have e15 : ESR lim σ1 r (M (v 14 +' k 1) *' M (v 14 +' k 3)) ((c.nr j*c.nc j : ℕ) : ℤ) := by
    have := ESR.mul eNR eNC (by rw [abs_of_nonneg (by positivity)]; push_cast at hcw; exact hcw)
    push_cast; exact this
  refine IEnds.setG e15 (by simp only [Expr.cost,l2wepTime]; omega) fun σ2 b1 b2 b3 => ?_
  have hR2 : c.Regs σ2 := hR0.of fun y hy => by rw [b2 y (by omega),a2 y (by omega)]
  obtain ⟨n2,n4,n7,n11⟩ := hR2
  have k12 : σ2.loc 12 = (c.cur j : ℤ) := by rw [b2 12 (by omega),a2 12 (by omega)]; exact h12
  have k13 : σ2.loc 13 = (j : ℤ) := by rw [b2 13 (by omega),a2 13 (by omega)]; exact h13
  have hmem2 : σ2.mem = σ.mem := by rw [b3,a3]
  have e16 : ESR lim σ2 r (v 2 +' k 4 *' v 13) ((c.fr+4*j : ℕ) : ℤ) :=
    ESR.addN (ESR.var n2) (ESR.mulN (ESR.const (by omega)) (ESR.var k13) (l2we_wle (y := lim.space) (by omega) wsp))
      (l2we_wle (y := lim.space) (by omega) wsp)
  refine IEnds.setG e16 (by simp only [Expr.cost,l2wepTime]; omega) fun σ3 c1 c2 c3 => ?_
  have q12 : σ3.loc 12 = (c.cur j : ℤ) := by rw [c2 12 (by omega)]; exact k12
  have q13 : σ3.loc 13 = (j : ℤ) := by rw [c2 13 (by omega)]; exact k13
  have q15 : σ3.loc 15 = ((c.nr j*c.nc j : ℕ) : ℤ) := by rw [c2 15 (by omega)]; exact b1
  have q4 : σ3.loc 4 = (c.bt : ℤ) := by rw [c2 4 (by omega)]; exact n4
  have q11 : σ3.loc 11 = (c.apt : ℤ) := by rw [c2 11 (by omega)]; exact n11
  have hmem3 : σ3.mem = σ.mem := by rw [c3,hmem2]
  -- the four stores
  have eA : ESR lim σ3 r (M (v 11 +' v 13)) (c.aP j : ℤ) :=
    ESR.load (ESR.addN (ESR.var q11) (ESR.var q13) (l2we_wle (y := lim.space) (by omega) wsp))
      (by omega) (by rw [hmem3,hmR _ (Or.inr (by omega)),ma]) (hl la)
  refine IEnds.storeG (b := c.fr+4*j) (ESR.var c1) eA (by omega) (by simp only [Expr.cost,l2wepTime]; omega)
    fun σ4 d1 d2 d3 => ?_
  have eB : ESR lim σ4 (insert ((c.fr+4*j : ℕ) : ℤ) r) (M (v 4 +' v 13)) (c.bP j : ℤ) :=
    ESR.load (ESR.addN (ESR.var (by rw [d1]; exact q4)) (ESR.var (by rw [d1]; exact q13))
      (l2we_wle (y := lim.space) (by omega) wsp)) (by omega)
      (by rw [d3 _ (by omega),hmem3,hmR _ (Or.inl sb),mb]) (Set.mem_insert_of_mem _ (hl lb))
  refine IEnds.storeG (b := c.fr+4*j+1) (ESR.addN (ESR.var (by rw [d1]; exact c1)) (ESR.const (by omega))
      (l2we_wle (y := lim.space) (by omega) wsp)) eB (by omega) (by simp only [Expr.cost,l2wepTime]; omega)
    fun σ5 f1 f2 f3 => ?_
  have r12 : σ5.loc 12 = (c.cur j : ℤ) := by rw [f1,d1]; exact q12
  have r15 : σ5.loc 15 = ((c.nr j*c.nc j : ℕ) : ℤ) := by rw [f1,d1]; exact q15
  have r16 : σ5.loc 16 = ((c.fr+4*j : ℕ) : ℤ) := by rw [f1,d1]; exact c1
  refine IEnds.storeG (b := c.fr+4*j+2) (ESR.addN (ESR.var r16) (ESR.const (by omega))
      (l2we_wle (y := lim.space) (by omega) wsp)) (ESR.var r12) (by omega) (by simp only [Expr.cost,l2wepTime]; omega)
    fun σ6 g1 g2' g3 => ?_
  have s12 : σ6.loc 12 = (c.cur j : ℤ) := by rw [g1]; exact r12
  have s15 : σ6.loc 15 = ((c.nr j*c.nc j : ℕ) : ℤ) := by rw [g1]; exact r15
  have s16 : σ6.loc 16 = ((c.fr+4*j : ℕ) : ℤ) := by rw [g1]; exact r16
  refine IEnds.storeG (b := c.fr+4*j+3) (ESR.addN (ESR.var s16) (ESR.const (by omega))
      (l2we_wle (y := lim.space) (by omega) wsp))
    (ESR.addN (ESR.var s12) (ESR.var s15) (l2we_wle (y := lim.space) (by rw [← hcnt]; omega) wsp))
    (by omega) (by simp only [Expr.cost,l2wepTime]; omega) fun σ7 h1 h2 h3 => ?_
  have t12 : σ7.loc 12 = (c.cur j : ℤ) := by rw [h1]; exact s12
  have t15 : σ7.loc 15 = ((c.nr j*c.nc j : ℕ) : ℤ) := by rw [h1]; exact s15
  -- the fill
  have eL := ESR.mulN (σ := σ7) (r := insert ((c.fr+4*j+3 : ℕ) : ℤ) (insert ((c.fr+4*j+2 : ℕ) : ℤ)
      (insert ((c.fr+4*j+1 : ℕ) : ℤ) (insert ((c.fr+4*j : ℕ) : ℤ) r))))
    (ESR.const (n := 2) (by omega)) (ESR.var t15) (l2we_wle (y := lim.space) (by rw [← hcnt]; omega) wsp)
  refine IEnds.callG (x := 17) (fill_imeets (d := d+1) (dst := c.cur j) (n := 2*(c.nr j*c.nc j))
    (x := 0) hFill hsw (by rw [← hcnt]; omega))
    (List.Forall₂.cons (ESR.var t12) (List.Forall₂.cons (by push_cast at eL ⊢; exact eL)
      (List.Forall₂.cons (ESR.const (n := 0) (by omega)) List.Forall₂.nil))) hd
    (by simp only [Expr.cost,fillTime,l2wepTime,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; rw [← hcnt]; omega) ?_
  rintro - μ8 r8 ⟨z8,s8,l8,sp8⟩ σ8 i1 i2 i3
  have u12 : σ8.loc 12 = (c.cur j : ℤ) := by rw [i2 12 (by omega),h1]; exact s12
  have u15 : σ8.loc 15 = ((c.nr j*c.nc j : ℕ) : ℤ) := by rw [i2 15 (by omega),h1]; exact s15
  have eC := ESR.addN (σ := σ8) (r := r8) (ESR.var u12) (ESR.mulN (ESR.const (n := 2) (by omega))
    (ESR.var u15) (l2we_wle (y := lim.space) (by rw [← hcnt]; omega) wsp))
    (l2we_wle (y := lim.space) (by rw [← hcnt]; omega) wsp)
  refine IEnds.l2vsSetL eC (by simp only [Expr.cost,l2wepTime,fillTime,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; rw [← hcnt]; omega)
    fun σ9 j1 j2 j3 => ?_
  have hloc (y : ℕ) (hy : y ≠ 12) (h14 : y ≠ 14) (h15 : y ≠ 15) (h16 : y ≠ 16) (h17 : y ≠ 17) :
      σ9.loc y = σ.loc y := by
    rw [j2 y hy,i2 y h17,h1,g1,f1,d1,c2 y h16,b2 y h15,a2 y h14]
  refine ⟨by rw [hloc 13 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h13,
    fun y hy => hloc y (by omega) (by omega) (by omega) (by omega) (by omega),?_,?_,?_,?_,?_⟩
  · exact (show c.Regs σ from ⟨g2,g4,g7,g11⟩).of fun y hy => by
      simp only [Function.update_apply]; rw [if_neg (by omega)]
      exact hloc y (by omega) (by omega) (by omega) (by omega) (by omega)
  · simp only [Function.update_apply]; rw [if_neg (by omega),j1,hcs,hcnt]
  · -- the memory
    show σ9.mem = _
    rw [j3,i3]
    funext z
    have hz8 := s8 z
    simp only [Outside] at hz8
    by_cases hA : c.cur j ≤ z ∧ z < c.cur j+2*(c.nr j*c.nc j)
    · rw [show z = c.cur j+(z-c.cur j) by clear * - hA; omega,z8 _ (by clear * - hA; omega),← show z = c.cur j+(z-c.cur j) by clear * - hA; omega]
      unfold L2wepCfg.memP; clear * - hA hcs hcnt hE lay1 lay2 hj4 hj hcj
      split_ifs <;> first | rfl | omega
    · rw [hz8 (by clear * - hA; omega)]
      by_cases h3' : z = c.fr+4*j+3
      · subst h3'; rw [h2]
        unfold L2wepCfg.memP; rw [if_pos (by omega)]
        have e1 : (c.fr+4*j+3-c.fr)/4 = j := by omega
        have e2 : (c.fr+4*j+3-c.fr)%4 = 3 := by omega
        rw [e1,e2]; simp [L2wepCfg.row,hcnt]
      rw [h3 _ h3']
      by_cases h2' : z = c.fr+4*j+2
      · subst h2'; rw [g2']
        unfold L2wepCfg.memP; rw [if_pos (by omega)]
        have e1 : (c.fr+4*j+2-c.fr)/4 = j := by omega
        have e2 : (c.fr+4*j+2-c.fr)%4 = 2 := by omega
        rw [e1,e2]; simp [L2wepCfg.row]
      rw [g3 _ h2']
      by_cases h1' : z = c.fr+4*j+1
      · subst h1'; rw [f2]
        unfold L2wepCfg.memP; rw [if_pos (by omega)]
        have e1 : (c.fr+4*j+1-c.fr)/4 = j := by omega
        have e2 : (c.fr+4*j+1-c.fr)%4 = 1 := by omega
        rw [e1,e2]; simp [L2wepCfg.row]
      rw [f3 _ h1']
      by_cases h0' : z = c.fr+4*j
      · subst h0'; rw [d2]
        unfold L2wepCfg.memP; rw [if_pos (by omega)]
        have e1 : (c.fr+4*j-c.fr)/4 = j := by omega
        have e2 : (c.fr+4*j-c.fr)%4 = 0 := by omega
        rw [e1,e2]; simp [L2wepCfg.row]
      rw [d3 _ h0',hmem3,hm]
      unfold L2wepCfg.memP
      rw [hcs,hcnt]
      clear * - hA h3' h2' h1' h0' hcs hcnt hE lay1 lay2 hj4 hj hcj
      split_ifs <;> first | rfl | omega
  · intro z hz
    apply l8
    exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
      (Set.mem_insert_of_mem _ (hl hz))))
  · intro z hz
    rw [hcs,hcnt] at hz
    by_cases hA : c.cur j ≤ z ∧ z < c.cur j+2*(c.nr j*c.nc j)
    · have := sp8 ((z : ℤ)-c.cur j) (by omega) (by push_cast; omega)
      rw [show ((c.cur j : ℕ) : ℤ)+((z : ℤ)-c.cur j) = z by ring] at this; exact this
    · apply l8
      simp only [Set.mem_insert_iff]
      by_cases h3' : z = c.fr+4*j+3
      · left; rw [h3']
      by_cases h2' : z = c.fr+4*j+2
      · right; left; rw [h2']
      by_cases h1' : z = c.fr+4*j+1
      · right; right; left; rw [h1']
      by_cases h0' : z = c.fr+4*j
      · right; right; right; left; rw [h0']
      right; right; right; right
      exact hw z (by clear * - hz hA h3' h2' h1' h0' hE lay1 lay2 hj4 hcs hcnt; omega)

end Round

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit place: the stage body

`l2wepBody b` from the frame `[0, r, fr]`, with the record `[fr₀, pr, bt, lay, B, lt]` at `r`.

* `w = l2weW·(log₂ n+2)` (`n = M(M(lay+10))`).
* `alloc [pr, apt]` with `apt = fr+4t` writes the A-panel table at `apt` and the zeroed panels
  `(rows·inner)^depth` after it, and returns `E`.
* The loop `l2wepRound` writes `src = fr`.
* The record `[r'+8, pr, bt, lay, B, lt, fr, w]` goes at `r' = cur t`.

Library at `b`: `[l2wepBody b, l2wbAllocBody (b+2) l2weL, fillBody, log2Body]`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

def l2wepRec : Stmt :=
  .store (v 12) (v 12 +' k 8) ;; .store (v 12 +' k 1) (v 3) ;; .store (v 12 +' k 2) (v 4) ;;
  .store (v 12 +' k 3) (v 5) ;; .store (v 12 +' k 4) (M (v 1 +' k 4)) ;;
  .store (v 12 +' k 5) (M (v 1 +' k 5)) ;; .store (v 12 +' k 6) (v 2) ;;
  .store (v 12 +' k 7) (v 10) ;;
  .set 0 (v 12)

def l2wepBody (b : ℕ) : Stmt :=
  .set 3 (M (v 1 +' k 1)) ;; .set 4 (M (v 1 +' k 2)) ;; .set 5 (M (v 1 +' k 3)) ;;
  .set 6 (M (v 3 +' k 2)) ;; .set 7 (M (v 3 +' k 1)) ;;
  .set 8 (M (v 5 +' k 10)) ;; .set 8 (M (v 8)) ;;
  .call (b+3) [v 8] 9 ;;
  .set 10 (k l2weW *' (v 9 +' k 2)) ;;
  .set 11 (v 2 +' k 4 *' v 6) ;;
  .call (b+1) [v 3,v 11] 12 ;;
  Stmt.for 13 (v 6) (l2wepRound (b+2)) ;; l2wepRec

def l2wepLib (b : ℕ) : Program := [l2wepBody b,l2wbAllocBody (b+2) l2weL,fillBody,log2Body]

theorem l2wepLib_get {P : Program} {b : ℕ} (h : Installed P b (l2wepLib b)) :
    P[b]? = some (l2wepBody b) ∧ P[b+1]? = some (l2wbAllocBody (b+2) l2weL) ∧
      P[b+2]? = some fillBody ∧ P[b+3]? = some log2Body := by
  refine ⟨?_,?_,?_,?_⟩
  · simpa [l2wepLib] using h 0 (by simp [l2wepLib])
  · simpa [l2wepLib] using h 1 (by simp [l2wepLib])
  · simpa [l2wepLib] using h 2 (by simp [l2wepLib])
  · simpa [l2wepLib] using h 3 (by simp [l2wepLib])

/-- The width `w` of the stage. -/
def l2wepW (n : ℕ) : ℕ := l2weW*(Nat.log 2 n+2)

theorem l2weL_ge : 2 ≤ l2weL := by
  obtain ⟨t,ht,h1,h2,-⟩ := l2wAction_spec
  unfold l2weL
  rw [h1,h2,← mul_pow]
  calc 2 ≤ 2^11*2^10 := by norm_num
    _ = (2^11*2^10)^1 := (pow_one _).symm
    _ ≤ (2^11*2^10)^t := Nat.pow_le_pow_right (by norm_num) ht

section Rec

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 4000000 in
theorem l2wepRec_iends {σ : State} {r : Set ℤ} {top rr fr pr bt lay B lt w : ℕ}
    (h12 : σ.loc 12 = top) (h1 : σ.loc 1 = rr) (h2 : σ.loc 2 = fr) (h3 : σ.loc 3 = pr)
    (h4 : σ.loc 4 = bt) (h5 : σ.loc 5 = lay) (h10 : σ.loc 10 = w)
    (m4 : σ.mem (rr+4) = B) (m5 : σ.mem (rr+5) = lt) (l4 : ((rr+4 : ℕ) : ℤ) ∈ r)
    (l5 : ((rr+5 : ℕ) : ℤ) ∈ r) (hr : rr+6 ≤ top)
    (hsp : top+8 ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) :
    IEnds lim P d l2wepRec σ r 80 fun σ' r' =>
      σ'.loc 0 = top ∧
      σ'.mem = (fun z => if top ≤ z ∧ z < top+8 then
        (([top+8,pr,bt,lay,B,lt,fr,w] : List ℕ).getD (z-top) 0 : ℤ) else σ.mem z) ∧
      r ⊆ r' ∧ ∀ i < 8, ((top+i : ℕ) : ℤ) ∈ r' := by
  have wsp : ((lim.space : ℕ) : ℤ) ≤ lim.word := hsw
  have W (x : ℕ) (hx : x ≤ lim.space) : (x : ℤ) ≤ lim.word := l2we_wle hx wsp
  have A (i : ℕ) (hi : i < 8) (σ' : State) (hl : σ'.loc 12 = top) (r' : Set ℤ) :
      ESR lim σ' r' (v 12 +' k i) ((top+i : ℕ) : ℤ) :=
    ESR.addN (ESR.var hl) (ESR.const (W i (by omega))) (W _ (by omega))
  unfold l2wepRec
  refine IEnds.storeG (b := top) (ESR.var h12) (ESR.addN (ESR.var h12) (ESR.const (W 8 (by omega)))
    (W _ (by omega))) (by omega) (by simp [Expr.cost]) fun σ1 a1 a2 a3 => ?_
  refine IEnds.storeG (b := top+1) (A 1 (by omega) σ1 (by rw [a1]; exact h12 : State.loc _ 12 = (top : ℤ)) _)
    (ESR.var (by rw [a1]; exact h3 : State.loc _ 3 = (pr : ℤ))) (by omega) (by simp [Expr.cost]) fun σ2 b1 b2 b3 => ?_
  refine IEnds.storeG (b := top+2) (A 2 (by omega) σ2 (by rw [b1,a1]; exact h12 : State.loc _ 12 = (top : ℤ)) _)
    (ESR.var (by rw [b1,a1]; exact h4 : State.loc _ 4 = (bt : ℤ))) (by omega) (by simp [Expr.cost]) fun σ3 c1 c2 c3 => ?_
  refine IEnds.storeG (b := top+3) (A 3 (by omega) σ3 (by rw [c1,b1,a1]; exact h12 : State.loc _ 12 = (top : ℤ)) _)
    (ESR.var (by rw [c1,b1,a1]; exact h5 : State.loc _ 5 = (lay : ℤ))) (by omega) (by simp [Expr.cost]) fun σ4 d1 d2 d3 => ?_
  have eB : ESR lim σ4 (insert ((top+3 : ℕ) : ℤ) (insert ((top+2 : ℕ) : ℤ) (insert ((top+1 : ℕ) : ℤ)
      (insert (top : ℤ) r)))) (M (v 1 +' k 4)) (B : ℤ) :=
    ESR.load (ESR.addN (ESR.var (by rw [d1,c1,b1,a1]; exact h1 : State.loc _ 1 = (rr : ℤ))) (ESR.const (W 4 (by omega)))
      (W _ (by omega))) (by omega)
      (by rw [d3 _ (by omega),c3 _ (by omega),b3 _ (by omega),a3 _ (by omega)]; exact m4)
      (by simp only [Set.mem_insert_iff]; exact Or.inr (Or.inr (Or.inr (Or.inr l4))))
  refine IEnds.storeG (b := top+4) (A 4 (by omega) σ4 (by rw [d1,c1,b1,a1]; exact h12 : State.loc _ 12 = (top : ℤ)) _)
    eB (by omega) (by simp [Expr.cost]) fun σ5 e1 e2 e3 => ?_
  have eL : ESR lim σ5 (insert ((top+4 : ℕ) : ℤ) (insert ((top+3 : ℕ) : ℤ) (insert ((top+2 : ℕ) : ℤ)
      (insert ((top+1 : ℕ) : ℤ) (insert (top : ℤ) r))))) (M (v 1 +' k 5)) (lt : ℤ) :=
    ESR.load (ESR.addN (ESR.var (by rw [e1,d1,c1,b1,a1]; exact h1 : State.loc _ 1 = (rr : ℤ))) (ESR.const (W 5 (by omega)))
      (W _ (by omega))) (by omega)
      (by rw [e3 _ (by omega),d3 _ (by omega),c3 _ (by omega),b3 _ (by omega),a3 _ (by omega)]; exact m5)
      (by simp only [Set.mem_insert_iff]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr l5)))))
  refine IEnds.storeG (b := top+5) (A 5 (by omega) σ5 (by rw [e1,d1,c1,b1,a1]; exact h12 : State.loc _ 12 = (top : ℤ)) _)
    eL (by omega) (by simp [Expr.cost]) fun σ6 f1 f2 f3 => ?_
  refine IEnds.storeG (b := top+6) (A 6 (by omega) σ6 (by rw [f1,e1,d1,c1,b1,a1]; exact h12 : State.loc _ 12 = (top : ℤ)) _)
    (ESR.var (by rw [f1,e1,d1,c1,b1,a1]; exact h2 : State.loc _ 2 = (fr : ℤ))) (by omega) (by simp [Expr.cost]) fun σ7 g1 g2 g3 => ?_
  refine IEnds.storeG (b := top+7) (A 7 (by omega) σ7 (by rw [g1,f1,e1,d1,c1,b1,a1]; exact h12 : State.loc _ 12 = (top : ℤ)) _)
    (ESR.var (by rw [g1,f1,e1,d1,c1,b1,a1]; exact h10 : State.loc _ 10 = (w : ℤ))) (by omega) (by simp [Expr.cost])
    fun σ8 i1 i2 i3 => ?_
  refine IEnds.l2vsSetL (ESR.var (by rw [i1,g1,f1,e1,d1,c1,b1,a1]; exact h12 : State.loc _ 12 = (top : ℤ))) (by simp [Expr.cost])
    fun σ9 j1 j2 j3 => ?_
  refine ⟨j1,?_,fun z hz => by simp only [Set.mem_insert_iff]; tauto,fun i hi => ?_⟩
  · rw [j3]
    funext z
    by_cases h7 : z = top+7
    · subst h7; rw [i2]; simp
    rw [i3 _ h7]
    by_cases h6 : z = top+6
    · subst h6; rw [g2]; simp
    rw [g3 _ h6]
    by_cases h5' : z = top+5
    · subst h5'; rw [f2]; simp
    rw [f3 _ h5']
    by_cases h4' : z = top+4
    · subst h4'; rw [e2]; simp
    rw [e3 _ h4']
    by_cases h3' : z = top+3
    · subst h3'; rw [d2]; simp
    rw [d3 _ h3']
    by_cases h2' : z = top+2
    · subst h2'; rw [c2]; simp
    rw [c3 _ h2']
    by_cases h1' : z = top+1
    · subst h1'; rw [b2]; simp
    rw [b3 _ h1']
    by_cases h0' : z = top
    · subst h0'; rw [a2]; simp
    rw [a3 _ h0']
    rw [if_neg (by omega)]
  · simp only [Set.mem_insert_iff]
    interval_cases i <;> simp

end Rec

section Run

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The `src` loop of the stage as a configuration. -/
def l2wepCfg (fr bt tab : ℕ) (ds : List ℕ) (nr nc bP : ℕ → ℕ) : L2wepCfg :=
  { fr := fr, bt := bt, tab := tab, apt := fr+4*ds.length,
    E := l2wbAPtr l2weL ds (fr+4*ds.length) ds.length, t := ds.length, nr := nr, nc := nc,
    aP := fun j => l2wbAPtr l2weL ds (fr+4*ds.length) j, bP := bP }

/-- The time of the body. -/
def l2wepTimeOf (n : ℕ) (ds : List ℕ) (nr nc : ℕ → ℕ) : ℕ :=
  200+log2Time n+l2wbAllocTime l2weL ds+
    ((∑ j ∈ Finset.range ds.length, (1+l2wepTime (nr j*nc j)+7))+1+5)+80

set_option maxHeartbeats 16000000 in
theorem l2wepBody_iends {b : ℕ} (hL : Installed P b (l2wepLib b)) {mem : ℕ → ℤ} {live : Set ℤ}
    {r fr pr bt lay B lt tab stop n : ℕ} {ds : List ℕ} {nr nc bP : ℕ → ℕ}
    (m1 : mem (r+1) = pr) (m2 : mem (r+2) = bt) (m3 : mem (r+3) = lay) (m4 : mem (r+4) = B)
    (m5 : mem (r+5) = lt) (lr : ∀ i < 6, ((r+i : ℕ) : ℤ) ∈ live)
    (p1 : mem (pr+1) = tab) (p2 : mem (pr+2) = ds.length)
    (lp1 : ((pr+1 : ℕ) : ℤ) ∈ live) (lp2 : ((pr+2 : ℕ) : ℤ) ∈ live)
    (s0 : mem (lay+10) = stop) (s1 : mem stop = n)
    (ls0 : ((lay+10 : ℕ) : ℤ) ∈ live) (ls1 : (stop : ℤ) ∈ live)
    (rows : ∀ j < ds.length, mem (tab+8*j+1) = nr j ∧ mem (tab+8*j+3) = nc j ∧
      ((tab+8*j+1 : ℕ) : ℤ) ∈ live ∧ ((tab+8*j+3 : ℕ) : ℤ) ∈ live)
    (dps : ∀ j (h : j < ds.length), mem (tab+8*j+4) = (ds[j] : ℤ) ∧ ((tab+8*j+4 : ℕ) : ℤ) ∈ live)
    (bps : ∀ j < ds.length, mem (bt+j) = bP j ∧ ((bt+j : ℕ) : ℤ) ∈ live ∧ bt+j < fr)
    (bf1 : r+6 ≤ fr) (bf2 : pr+3 ≤ fr) (bf3 : tab+8*ds.length ≤ fr) (bf4 : lay+11 ≤ fr)
    (bf5 : stop < fr)
    (sp : (l2wepCfg fr bt tab ds nr nc bP).cur ds.length+8 ≤ lim.space)
    (sw : (lim.space : ℤ) ≤ lim.word)
    (wn : ((2*n+2 : ℕ) : ℤ) ≤ lim.word) (wW : ((l2wepW n : ℕ) : ℤ) ≤ lim.word)
    (wL : ((l2weL+8 : ℕ) : ℤ) ≤ lim.word)
    (wB : ∀ j < ds.length, bP j ≤ lim.space)
    (dp : d+1 < lim.depth) :
    IEnds lim P d (l2wepBody b) ⟨frame [0,(r : ℤ),(fr : ℤ)],mem⟩ live (l2wepTimeOf n ds nr nc)
      fun σ' live' => σ'.loc 0 = ((l2wepCfg fr bt tab ds nr nc bP).cur ds.length : ℤ) ∧ live ⊆ live' ∧
        ∃ μA : ℕ → ℤ,
          (∀ z, (z < fr+4*ds.length ∨ (l2wepCfg fr bt tab ds nr nc bP).E ≤ z) → μA z = mem z) ∧
          (∀ j (h : j < ds.length),
            oracleLightDenseSpan live' (l2wbAPtr l2weL ds (fr+4*ds.length) j) (l2weL^ds[j]) ∧
            ∀ q < l2weL^ds[j], μA (l2wbAPtr l2weL ds (fr+4*ds.length) j+q) = 0) ∧
          σ'.mem = (fun z => if (l2wepCfg fr bt tab ds nr nc bP).cur ds.length ≤ z ∧
              z < (l2wepCfg fr bt tab ds nr nc bP).cur ds.length+8 then
            (([(l2wepCfg fr bt tab ds nr nc bP).cur ds.length+8,pr,bt,lay,B,lt,fr,l2wepW n] : List ℕ).getD
              (z-(l2wepCfg fr bt tab ds nr nc bP).cur ds.length) 0 : ℤ)
            else (l2wepCfg fr bt tab ds nr nc bP).memP μA ds.length z) ∧
          (∀ z, (fr ≤ z ∧ z < fr+4*ds.length) ∨
            ((l2wepCfg fr bt tab ds nr nc bP).E ≤ z ∧ z < (l2wepCfg fr bt tab ds nr nc bP).cur ds.length) →
            (z : ℤ) ∈ live') ∧
          ∀ i < 8, (((l2wepCfg fr bt tab ds nr nc bP).cur ds.length+i : ℕ) : ℤ) ∈ live' := by
  obtain ⟨hb0,hb1,hb2,hb3⟩ := l2wepLib_get hL
  set c := l2wepCfg fr bt tab ds nr nc bP with hc
  have hct : c.t = ds.length := rfl
  have hcf : c.fr = fr := rfl
  have hcA : c.apt = fr+4*ds.length := rfl
  have hcE : c.E = l2wbAPtr l2weL ds (fr+4*ds.length) ds.length := rfl
  have hE0 : l2wbAPtr l2weL ds (fr+4*ds.length) 0 = fr+4*ds.length+ds.length := by simp [l2wbAPtr]
  have hEle : fr+4*ds.length+ds.length ≤ c.E := by
    rw [hcE,← hE0]; exact l2wbAPtr_mono _ _ _ (Nat.zero_le _)
  have hc0 : c.cur 0 = c.E := by simp [L2wepCfg.cur]
  have hEt : c.E ≤ c.cur ds.length := by rw [← hc0]; exact c.cur_mono (Nat.zero_le _)
  have hEeq : c.E = fr+4*ds.length+ds.length+(ds.map (l2weL^·)).sum := by
    rw [hcE]; unfold l2wbAPtr; rw [List.take_length]
  have W (x : ℕ) (hx : x ≤ lim.space) : (x : ℤ) ≤ lim.word := l2we_wle hx sw
  have hWw : (l2weW : ℤ) ≤ lim.word := l2we_wle (Nat.le_mul_of_pos_right _ (by omega)) wW
  have hW1 : 1 ≤ l2weW := by unfold l2weW; omega
  have hLw : ((Nat.log 2 n+2 : ℕ) : ℤ) ≤ lim.word := l2we_wle (Nat.le_mul_of_pos_left _ hW1) wW
  have h8 : (8 : ℤ) ≤ lim.word := by push_cast at wL; omega
  have hLc : (l2weL : ℤ) ≤ lim.word := by push_cast at wL; omega
  have f1 : (⟨frame [0,(r : ℤ),(fr : ℤ)],mem⟩ : State).loc 1 = (r : ℤ) := by simp [frame]
  unfold l2wepBody l2wepTimeOf
  -- the prelude
  refine IEnds.setG (ESR.load (ESR.addN (ESR.var f1) (ESR.const (W 1 (by omega))) (W _ (by omega)))
    (by omega) (show mem (r+1) = pr from m1) (lr 1 (by omega))) (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    fun σ1 g1 g1' g1m => ?_
  refine IEnds.setG (ESR.load (ESR.addN (ESR.var (by rw [g1' 1 (by omega)]; exact f1))
      (ESR.const (W 2 (by omega))) (W _ (by omega)))
    (by omega) (show σ1.mem (r+2) = (bt : ℤ) by rw [g1m]; exact m2) (lr 2 (by omega))) (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    fun σ2 g2 g2' g2m => ?_
  refine IEnds.setG (ESR.load (ESR.addN (ESR.var (by rw [g2' 1 (by omega),g1' 1 (by omega)]; exact f1))
      (ESR.const (W 3 (by omega))) (W _ (by omega)))
    (by omega) (show σ2.mem (r+3) = (lay : ℤ) by rw [g2m,g1m]; exact m3) (lr 3 (by omega))) (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    fun σ3 g3 g3' g3m => ?_
  have q3 : σ3.loc 3 = (pr : ℤ) := by rw [g3' 3 (by omega),g2' 3 (by omega)]; exact g1
  refine IEnds.setG (ESR.load (ESR.addN (ESR.var q3) (ESR.const (W 2 (by omega))) (W _ (by omega)))
    (by omega) (show σ3.mem (pr+2) = (ds.length : ℤ) by rw [g3m,g2m,g1m]; exact p2) lp2) (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    fun σ4 g4 g4' g4m => ?_
  refine IEnds.setG (ESR.load (ESR.addN (ESR.var (by rw [g4' 3 (by omega)]; exact q3))
      (ESR.const (W 1 (by omega))) (W _ (by omega)))
    (by omega) (show σ4.mem (pr+1) = (tab : ℤ) by rw [g4m,g3m,g2m,g1m]; exact p1) lp1) (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    fun σ5 g5 g5' g5m => ?_
  have q5 : σ5.loc 5 = (lay : ℤ) := by rw [g5' 5 (by omega),g4' 5 (by omega)]; exact g3
  refine IEnds.setG (ESR.load (ESR.addN (ESR.var q5) (ESR.const (W 10 (by omega))) (W _ (by omega)))
    (by omega) (show σ5.mem (lay+10) = (stop : ℤ) by rw [g5m,g4m,g3m,g2m,g1m]; exact s0) ls0) (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    fun σ6 g6 g6' g6m => ?_
  refine IEnds.setG (ESR.load (ESR.var g6) (by omega) (show σ6.mem stop = (n : ℤ) by rw [g6m,g5m,g4m,g3m,g2m,g1m]; exact s1) ls1)
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ7 g7 g7' g7m => ?_
  have hm7 : σ7.mem = mem := by rw [g7m,g6m,g5m,g4m,g3m,g2m,g1m]
  refine IEnds.callG (x := 9) (l2wbv_log2_imeets (d := d+1) (μ := σ7.mem) (r := live) hb3 wn)
    (List.Forall₂.cons (ESR.var g7) List.Forall₂.nil) (by omega)
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
  rintro ret8 μ8 L8 ⟨e8,rfl,hL8⟩ σ8 g8 g8' g8m
  refine IEnds.setG (ESR.mulN (ESR.const hWw) (ESR.addN (ESR.var (by rw [g8]; exact e8 : σ8.loc 9 = ((Nat.log 2 n : ℕ) : ℤ)))
      (ESR.const (by omega)) hLw) wW) (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    fun σ9 g9 g9' g9m => ?_
  have q6 : σ9.loc 6 = (ds.length : ℤ) := by
    rw [g9' 6 (by omega),g8' 6 (by omega),g7' 6 (by omega),g6' 6 (by omega),g5' 6 (by omega)]; exact g4
  have q2 : σ9.loc 2 = (fr : ℤ) := by
    rw [g9' 2 (by omega),g8' 2 (by omega),g7' 2 (by omega),g6' 2 (by omega),g5' 2 (by omega),
      g4' 2 (by omega),g3' 2 (by omega),g2' 2 (by omega),g1' 2 (by omega)]; simp [frame]
  refine IEnds.setG (ESR.addN (ESR.var q2) (ESR.mulN (ESR.const (W 4 (by omega))) (ESR.var q6)
      (W _ (by omega))) (W _ (by omega))) (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    fun σ10 g10 g10' g10m => ?_
  have hm10 : σ10.mem = mem := by rw [g10m,g9m,g8m,hm7]
  have q3' : σ10.loc 3 = (pr : ℤ) := by
    rw [g10' 3 (by omega),g9' 3 (by omega),g8' 3 (by omega),g7' 3 (by omega),g6' 3 (by omega),
      g5' 3 (by omega),g4' 3 (by omega)]; exact q3
  -- the allocation
  have hAl := l2wbAlloc_iends (P := P) (d := d+1) (mem := σ10.mem) (live := L8) (r := pr)
    (bt := fr+4*ds.length) (tab := tab) ds hb2 (by omega) sw l2weL_ge hLc h8
    (by rw [hm10]; exact p1) (by rw [hm10]; exact p2) (hL8 lp1) (hL8 lp2)
    (fun j h => ⟨by rw [hm10]; exact (dps j h).1,hL8 (dps j h).2⟩) (by omega) (by omega)
    (by have := hEeq; omega)
  refine IEnds.callG (x := 12) (IMeets.of_body hb1 hAl (R := fun ret μ' live' =>
      ret = (l2wbAPtr l2weL ds (fr+4*ds.length) ds.length : ℤ) ∧ L8 ⊆ live' ∧
      (∀ z, (z < fr+4*ds.length ∨ l2wbAPtr l2weL ds (fr+4*ds.length) ds.length ≤ z) → μ' z = σ10.mem z) ∧
      ∀ j (h : j < ds.length), μ' (fr+4*ds.length+j) = (l2wbAPtr l2weL ds (fr+4*ds.length) j : ℤ) ∧
        ((fr+4*ds.length+j : ℕ) : ℤ) ∈ live' ∧
        oracleLightDenseSpan live' (l2wbAPtr l2weL ds (fr+4*ds.length) j) (l2weL^ds[j]) ∧
        ∀ q < l2weL^ds[j], μ' (l2wbAPtr l2weL ds (fr+4*ds.length) j+q) = 0))
    (List.Forall₂.cons (ESR.var q3') (List.Forall₂.cons (ESR.var g10) List.Forall₂.nil)) (by omega)
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
  rintro retA μA LA ⟨eA,hLA,hkA,hjA⟩ σA gA gA' gAm
  rw [hm10] at hkA
  -- registers after the allocation
  have rA : ∀ y, y ≠ 12 → y ≠ 11 → y ≠ 10 → y ≠ 9 → y ≠ 8 → y ≠ 7 → y ≠ 6 → y ≠ 5 → y ≠ 4 → y ≠ 3 →
      σA.loc y = (⟨frame [0,(r : ℤ),(fr : ℤ)],mem⟩ : State).loc y := by
    intro y a12 a11 a10 a9 a8 a7 a6 a5 a4 a3
    rw [gA' y a12,g10' y a11,g9' y a10,g8' y a9,g7' y a8,g6' y a8,g5' y a7,g4' y a6,g3' y a5,
      g2' y a4,g1' y a3]
  have rA1 : σA.loc 1 = (r : ℤ) := by rw [rA 1 (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)]; exact f1
  have rA2 : σA.loc 2 = (fr : ℤ) := by rw [gA' 2 (by omega),g10' 2 (by omega)]; exact q2
  have rA3 : σA.loc 3 = (pr : ℤ) := by rw [gA' 3 (by omega)]; exact q3'
  have rA4 : σA.loc 4 = (bt : ℤ) := by
    rw [gA' 4 (by omega),g10' 4 (by omega),g9' 4 (by omega),g8' 4 (by omega),g7' 4 (by omega),
      g6' 4 (by omega),g5' 4 (by omega),g4' 4 (by omega),g3' 4 (by omega)]; exact g2
  have rA5 : σA.loc 5 = (lay : ℤ) := by
    rw [gA' 5 (by omega),g10' 5 (by omega),g9' 5 (by omega),g8' 5 (by omega),g7' 5 (by omega),
      g6' 5 (by omega)]; exact q5
  have rA6 : σA.loc 6 = (ds.length : ℤ) := by rw [gA' 6 (by omega),g10' 6 (by omega)]; exact q6
  have rA7 : σA.loc 7 = (tab : ℤ) := by
    rw [gA' 7 (by omega),g10' 7 (by omega),g9' 7 (by omega),g8' 7 (by omega),g7' 7 (by omega),
      g6' 7 (by omega)]; exact g5
  have rA10 : σA.loc 10 = (l2wepW n : ℤ) := by
    rw [gA' 10 (by omega),g10' 10 (by omega),g9]; rfl
  have rA11 : σA.loc 11 = ((fr+4*ds.length : ℕ) : ℤ) := by rw [gA' 11 (by omega)]; exact g10
  have rA12 : σA.loc 12 = (c.E : ℤ) := by rw [gA,eA,hcE]
  have hlA : live ⊆ LA := hL8.trans hLA
  -- the loop
  have ok : c.Ok lim μA LA := by
    refine ⟨fun j hj => ?_,fun j hj => ?_,fun j hj => ?_,le_rfl,by rw [hcA]; omega,
      by rw [hct]; omega,sw,fun j hj => ⟨?_,wB j hj⟩,by omega⟩
    · rw [hct] at hj
      obtain ⟨a1,a2,a3,a4⟩ := rows j hj
      show μA (tab+8*j+1) = (nr j : ℤ) ∧ μA (tab+8*j+3) = (nc j : ℤ) ∧ ((tab+8*j+1 : ℕ) : ℤ) ∈ LA ∧
        ((tab+8*j+3 : ℕ) : ℤ) ∈ LA ∧ tab+8*j+3 < fr
      exact ⟨by rw [hkA (tab+8*j+1) (Or.inl (by omega))]; exact a1,
        by rw [hkA (tab+8*j+3) (Or.inl (by omega))]; exact a2,hlA a3,hlA a4,by omega⟩
    · obtain ⟨a1,a2,-,-⟩ := hjA j hj
      exact ⟨a1,a2⟩
    · rw [hct] at hj
      obtain ⟨a1,a2,a3⟩ := bps j hj
      show μA (bt+j) = (bP j : ℤ) ∧ ((bt+j : ℕ) : ℤ) ∈ LA ∧ bt+j < fr
      exact ⟨by rw [hkA (bt+j) (Or.inl (by omega))]; exact a1,hlA a2,a3⟩
    · rw [hct] at hj
      have := l2wbAPtr_mono l2weL ds (fr+4*ds.length) (Nat.le_of_lt hj)
      show l2wbAPtr l2weL ds (fr+4*ds.length) j ≤ lim.space
      rw [hcE] at hEt; omega
  refine IEnds.seq (Q₁ := fun σ r => c.Inv μA LA c.t σ r ∧ ∀ y < 12, σ.loc y = σA.loc y)
    ((∑ j ∈ Finset.range ds.length, (1+l2wepTime (nr j*nc j)+7))+1+5) ?_ ?_ (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
  · refine IEnds.forVar (fun j σ r => c.Inv μA LA j σ r ∧ ∀ y < 12, σ.loc y = σA.loc y) ds.length
      (fun j => l2wepTime (nr j*nc j)) ⟨⟨⟨?_,?_,?_,?_⟩,?_,?_,le_rfl,fun z hz => by omega⟩,?_⟩ ?_
      (fun σ r h h' => h') ?_ (W _ (by omega)) (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    · show Function.update σA.loc 13 0 2 = _; rw [Function.update_of_ne (by omega)]; exact rA2
    · show Function.update σA.loc 13 0 4 = _; rw [Function.update_of_ne (by omega)]; exact rA4
    · show Function.update σA.loc 13 0 7 = _; rw [Function.update_of_ne (by omega)]; exact rA7
    · show Function.update σA.loc 13 0 11 = _; rw [Function.update_of_ne (by omega)]; exact rA11
    · show Function.update σA.loc 13 0 12 = _; rw [Function.update_of_ne (by omega),hc0]; exact rA12
    · show σA.mem = _
      rw [gAm]; funext z; unfold L2wepCfg.memP; split_ifs <;> first | omega | rfl
    · intro y hy; show Function.update σA.loc 13 0 y = _; rw [Function.update_of_ne (by omega)]
    · intro j σ r hj h13 hI
      refine (l2wepRound_iends hb2 (by omega) ok hj h13 hI.1).mono le_rfl ?_
      rintro σ' r' ⟨x1,x2,x3⟩
      refine ⟨x1,x3,fun y hy => ?_⟩
      show Function.update σ'.loc 13 _ y = _
      rw [Function.update_of_ne (by omega),x2 y hy,hI.2 y hy]
    · intro j σ r hj h13 hI
      exact ESR.var (by rw [hI.2 6 (by omega)]; exact rA6)
  rintro σL rL ⟨⟨hReg,h12,hmem,hLL,hspan⟩,hy⟩
  have hmL : ∀ z < fr, σL.mem z = mem z := fun z hz => by
    rw [hmem]; unfold L2wepCfg.memP
    rw [if_neg (by omega),if_neg (by omega),hkA z (Or.inl (by omega))]
  refine (l2wepRec_iends (top := c.cur c.t) (rr := r) (fr := fr) (pr := pr) (bt := bt) (lay := lay)
    (B := B) (lt := lt) (w := l2wepW n) h12 (by rw [hy 1 (by omega)]; exact rA1)
    (by rw [hy 2 (by omega)]; exact rA2) (by rw [hy 3 (by omega)]; exact rA3)
    (by rw [hy 4 (by omega)]; exact rA4) (by rw [hy 5 (by omega)]; exact rA5)
    (by rw [hy 10 (by omega)]; exact rA10) (by rw [hmL (r+4) (by omega)]; exact m4)
    (by rw [hmL (r+5) (by omega)]; exact m5) (hLL (hlA (lr 4 (by omega)))) (hLL (hlA (lr 5 (by omega))))
    (by rw [hct]; omega) (by rw [hct]; omega) sw).mono (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
  rintro σ' r' ⟨o1,o2,o3,o4⟩
  refine ⟨o1,fun z hz => o3 (hLL (hlA hz)),μA,fun z hz => hkA z (by rw [hcE] at hz; exact hz),
    fun j h => ⟨fun i h1 h2 => o3 (hLL ((hjA j h).2.2.1 i h1 h2)),(hjA j h).2.2.2⟩,?_,
    fun z hz => o3 (hspan z hz),o4⟩
  rw [o2,hmem,hct]

end Run

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, panel fit (4/4 a): `k·l2Packed` fits (`l2w_entriesFits`)

`l2Width_main` with one more logarithm: `k ≤ 10·L`, so `k·l2WidthMax ≤ 540·(pairC+1)·u·L^5·#ch`
and the polylog costs `n^{6·10⁻¹⁴}`. Off the regular set the clock is `k·l2WidthMax` itself.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

set_option maxHeartbeats 2000000 in
theorem l2wp_entries_main (pairC : ℕ) : ∃ C N : ℕ, ∀ pars, h2Regular N pars →
    (⌈(10107/1000 : ℝ)*((h2Mid pars : ℕ) : ℝ)⌉₊-h2Mid pars)*l2WidthMax pairC pars ≤ C*(h2Env pars+1) := by
  let ψ := binomialEntropy 1 (8024864471460624/10^17 : ℝ)
  let b := fullFoldWitnessBlockExponent
  let ε₁ : ℝ := 1/10^14
  let A : ℝ := 2*(2/ε₁+1)
  let K : ℝ := 540*((pairC : ℝ)+1)*2*A^6*8
  have hψ0 : 0 ≤ ψ := lowEntropy_nonneg
  have hψ1 : ψ ≤ 1 := lowEntropy_le_one
  have hε₁ : 0 < ε₁ := by norm_num [ε₁]
  have hA : 0 ≤ A := by positivity
  have hK : 0 ≤ K := by positivity
  refine ⟨⌈K⌉₊,2,fun pars hReg => ?_⟩
  obtain ⟨hN,hs,hp2,hpb⟩ := hReg
  set n := parN pars with hn
  set s := parS pars with hsdef
  set p := parP pars with hpdef
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn1R : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨_,hsHi,hs1,hsn⟩ := fullFoldWitnessBlock_bounds hn1
  rw [← hs] at hsHi hs1 hsn
  have hb : 0 ≤ b := by unfold b fullFoldWitnessBlockExponent; positivity
  have hb0 : fullFoldWitnessBlockExponent+1/10^14 ≤ 1 := by
    unfold fullFoldWitnessBlockExponent; norm_num
  have hpn : p ≤ n := by
    have h1 : (p : ℝ) ≤ n := hpb.trans (by
      calc (n : ℝ)^(fullFoldWitnessBlockExponent+1/10^14) ≤ (n : ℝ)^(1:ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hnR hb0
        _ = n := Real.rpow_one _)
    exact_mod_cast h1
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hφ : 0 ≤ h2Phase pars := by
    unfold h2Phase
    exact Real.logb_nonneg hn1R (by exact_mod_cast (show 1 ≤ p by omega))
  have hpφ : (p : ℝ) = (n : ℝ)^(h2Phase pars) := by
    unfold h2Phase
    exact (Real.rpow_logb hn0 hn1R.ne' hp0).symm
  set φ := h2Phase pars with hφdef
  set M := h2Mid pars with hMdef
  set u := (n+s-1)/s*(n*n) with hudef
  set ℓ := Nat.log 2 n with hℓ
  set L := ℓ+M+1 with hLdef
  set chan := lowChannelCount M with hchandef
  have hsp : 1 ≤ s*p := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hM4 : 4^M ≤ 4*(s*p) := four_pow_clog_le _ hsp
  have hMl : M ≤ ℓ+1 := by
    have h1 : n < 2^(ℓ+1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have h2 : n*n < 4^(ℓ+1) := by
      calc n*n < 2^(ℓ+1)*2^(ℓ+1) := Nat.mul_lt_mul'' h1 h1
        _ = 4^(ℓ+1) := by rw [← mul_pow]; norm_num
    have h3 : 4^M < 4^(ℓ+2) := by
      calc 4^M ≤ 4*(s*p) := hM4
        _ ≤ 4*(n*n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hsn hpn)
        _ < 4*4^(ℓ+1) := by omega
        _ = 4^(ℓ+2) := by ring
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 4)).mp h3
    omega
  -- the natural bound (as in `l2WidthMax_le_env`)
  have hruns : 2*(M+(⌈(10107/1000 : ℝ)*((M : ℕ) : ℝ)⌉₊-M))+1 ≤ 27*L := by
    have := outer_le M; omega
  have hw : selectorLowFullFoldCutoff M ≤ L := (selectorLowFullFoldCutoff_le M).trans (by omega)
  have hlog : (ℓ+1)^2 ≤ L^2 := Nat.pow_le_pow_left (by omega) 2
  have hW0 : l2WidthMax pairC pars ≤ 54*(pairC+1)*(u*(L^4*chan)) := by
    unfold l2WidthMax h2WidthMax
    change 2*(u*(2*(M+(⌈(10107/1000 : ℝ)*((M : ℕ) : ℝ)⌉₊-M))+1)*(chan*(pairC*(ℓ+1)^2)))*
      selectorLowFullFoldCutoff M ≤ _
    calc 2*(u*(2*(M+(⌈(10107/1000 : ℝ)*((M : ℕ) : ℝ)⌉₊-M))+1)*(chan*(pairC*(ℓ+1)^2)))*
          selectorLowFullFoldCutoff M ≤ 2*(u*(27*L)*(chan*(pairC*L^2)))*L := by gcongr
      _ = 54*pairC*(u*(L^4*chan)) := by ring
      _ ≤ 54*(pairC+1)*(u*(L^4*chan)) := by gcongr; omega
  have hkL : ⌈(10107/1000 : ℝ)*((M : ℕ) : ℝ)⌉₊-M ≤ 10*L := by
    have := outer_le M; omega
  have hW : (⌈(10107/1000 : ℝ)*((M : ℕ) : ℝ)⌉₊-M)*l2WidthMax pairC pars ≤
      540*(pairC+1)*(u*(L^5*chan)) := by
    calc (⌈(10107/1000 : ℝ)*((M : ℕ) : ℝ)⌉₊-M)*l2WidthMax pairC pars ≤
          (10*L)*(54*(pairC+1)*(u*(L^4*chan))) := Nat.mul_le_mul hkL hW0
      _ = _ := by ring
  -- real bounds on the three factors
  have hu : (u : ℝ) ≤ 2*(n : ℝ)^(3-b) := by
    have h := selectorWitnessBlockMajorRequests_le hn1
    have he : u = walshNativeBlockCount n (fullFoldWitnessBlock n)*n*n := by
      rw [hudef]; unfold walshNativeBlockCount; rw [hs]; ring
    rw [he]; exact h
  have hL : (L : ℝ) ≤ A*(n : ℝ)^ε₁ := by
    have h := natLog_succ_le_rpow hn1 hε₁
    have h2 : (L : ℝ) ≤ 2*(((ℓ : ℕ) : ℝ)+1) := by
      have : L ≤ 2*(ℓ+1) := by omega
      exact_mod_cast this
    calc _ ≤ 2*(((ℓ : ℕ) : ℝ)+1) := h2
      _ ≤ 2*((2/ε₁+1)*(n : ℝ)^ε₁) := by gcongr
      _ = _ := by ring
  have hVol : ((2 : ℝ)^(2*M))^ψ ≤ 8*(n : ℝ)^((b+φ)*ψ) := by
    have h1 : (2 : ℝ)^(2*M) ≤ 8*(n : ℝ)^(b+φ) := by
      have e1 : (2 : ℝ)^(2*M) = ((4^M : ℕ) : ℝ) := by push_cast; rw [pow_mul]; norm_num
      have h4 : ((4^M : ℕ) : ℝ) ≤ 4*((s : ℝ)*(p : ℝ)) := by exact_mod_cast hM4
      rw [e1]
      calc _ ≤ 4*((s : ℝ)*(p : ℝ)) := h4
        _ ≤ 4*((2*(n : ℝ)^b)*(n : ℝ)^φ) := by rw [hpφ]; gcongr
        _ = 8*(n : ℝ)^(b+φ) := by rw [Real.rpow_add hn0]; ring
    have h8 : (8 : ℝ)^ψ ≤ 8 := by
      calc (8 : ℝ)^ψ ≤ (8 : ℝ)^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hψ1
        _ = 8 := Real.rpow_one _
    calc ((2 : ℝ)^(2*M))^ψ ≤ (8*(n : ℝ)^(b+φ))^ψ := Real.rpow_le_rpow (by positivity) h1 hψ0
      _ = (8 : ℝ)^ψ*(n : ℝ)^((b+φ)*ψ) := by
          rw [Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_mul hn0.le]
      _ ≤ 8*(n : ℝ)^((b+φ)*ψ) := by gcongr
  have hChan : (chan : ℝ) ≤ (L : ℝ)*(8*(n : ℝ)^((b+φ)*ψ)) := by
    have h := lowChannelCount_le M
    have hw' : (selectorLowFullFoldCutoff M : ℝ) ≤ (L : ℝ) := by exact_mod_cast hw
    calc _ ≤ _ := h
      _ ≤ _ := by gcongr
  -- assemble
  let X := 3-b+(b+φ)*ψ+6*ε₁
  have hReal : (((⌈(10107/1000 : ℝ)*((M : ℕ) : ℝ)⌉₊-M)*l2WidthMax pairC pars : ℕ) : ℝ) ≤ K*(n : ℝ)^X := by
    have hW' : (((⌈(10107/1000 : ℝ)*((M : ℕ) : ℝ)⌉₊-M)*l2WidthMax pairC pars : ℕ) : ℝ) ≤
        540*((pairC : ℝ)+1)*((u : ℝ)*((L : ℝ)^5*(chan : ℝ))) := by
      exact_mod_cast hW
    have hL4 : (L : ℝ)^5 ≤ (A*(n : ℝ)^ε₁)^5 := pow_le_pow_left₀ (by positivity) hL 5
    calc _ ≤ 540*((pairC : ℝ)+1)*((u : ℝ)*((L : ℝ)^5*(chan : ℝ))) := hW'
      _ ≤ 540*((pairC : ℝ)+1)*((2*(n : ℝ)^(3-b))*((A*(n : ℝ)^ε₁)^5*
            ((A*(n : ℝ)^ε₁)*(8*(n : ℝ)^((b+φ)*ψ))))) := by
          gcongr
          exact hChan.trans (by gcongr)
      _ = K*(n : ℝ)^X := by
          have e2 : (n : ℝ)^X = (n : ℝ)^(3-b)*(((n : ℝ)^ε₁)^(5+1)*(n : ℝ)^((b+φ)*ψ)) := by
            rw [← Real.rpow_mul_natCast hn0.le,← Real.rpow_add hn0,← Real.rpow_add hn0]
            congr 1
            simp only [X]; push_cast; ring
          rw [e2]
          simp only [K]
          ring
  have hExp : X ≤ savedHighSparsePerTrialReadExponent φ+h2EnvSlack := by
    have h := savedHighSparseIncidenceExponent_le_read φ ψ (1/10^13) hφ
      lowEntropy_le_readBudget le_rfl
    simp only [savedHighSparseIncidenceExponent] at h
    simp only [X,ε₁,h2EnvSlack,b]
    norm_num at h ⊢
    linarith
  have hEnv : (n : ℝ)^(savedHighSparsePerTrialReadExponent φ+h2EnvSlack) ≤ (h2Env pars : ℝ) := by
    refine le_trans ?_ (h2Env_ceil_le _)
    refine le_trans ?_ (Nat.le_ceil _)
    have : (0 : ℝ) ≤ (parN pars : ℝ)^(savedHighProductPerTrialStartupExponent (h2Phase pars)+h2EnvSlack) := by
      positivity
    linarith
  have hfin : (((⌈(10107/1000 : ℝ)*((M : ℕ) : ℝ)⌉₊-M)*l2WidthMax pairC pars : ℕ) : ℝ) ≤
      (⌈K⌉₊ : ℝ)*((h2Env pars : ℝ)+1) := by
    have h1 : (((⌈(10107/1000 : ℝ)*((M : ℕ) : ℝ)⌉₊-M)*l2WidthMax pairC pars : ℕ) : ℝ) ≤
        K*(h2Env pars : ℝ) :=
      hReal.trans (mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow_of_exponent_le hnR hExp).trans hEnv) hK)
    have h2 : K ≤ (⌈K⌉₊ : ℝ) := Nat.le_ceil K
    have h0 : (0 : ℝ) ≤ (h2Env pars : ℝ) := by positivity
    nlinarith
  exact_mod_cast hfin

/-- The off-regular clock of the entries. -/
def l2wpEntriesClock (pairC : ℕ) (pars : List ℕ) : ℕ :=
  (⌈(10107/1000 : ℝ)*((h2Mid pars : ℕ) : ℝ)⌉₊-h2Mid pars)*l2WidthMax pairC pars

theorem l2w_entriesFits_done : stub_pi% @l2w_entriesFits.stmt := by
  intro pairC
  obtain ⟨C,N,hC⟩ := l2wp_entries_main pairC
  refine ⟨C,N,l2wpEntriesClock pairC,fun x _ hp plan hG => ?_⟩
  have hP := frontierL2P_packed_done pairC x hp plan hG
  have hle : outer x hp*l2Packed x hp plan ≤ l2wpEntriesClock pairC (foldedScratchOracleTask.pars x) :=
    Nat.mul_le_mul_left _ hP
  unfold h2Clock
  split_ifs with hR
  · simpa using hle.trans (hC _ hR)
  · exact hle.trans (Nat.le_add_left _ _)

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer: `frontierL2W_cost`

`frontierL2W_cost` bounds four clocks. Each is a part of the form `L2WCostFits pairC q`.
`frontierL2W_cost_of_parts` merges them into one clock.

| part | proof |
|---|---|
| `l2w_widthFits` | `T.width = l2Packed ≤ l2WidthMax` (`frontierL2P_packed_done`), then `l2Width_main` |
| `l2w_denseFits` | region cells (`l2w_cellsSum_le`: arena `≤ K·fuelTerm`, `l2wa_span_le`) + per job dense work `≤ panelWork+22·|r||c|`; `(w+66)·entries` by `l2w_bitsFits` |
| `l2w_tileFits` | region cells as above + per job descriptor `≤ 106·panelWork+l2wTileC·|r||c|`; `w ≤ h2WMax ≤ 2W(env+1)` (`l2w_wMax_clock`, `l2w_n_le_env`) |
| `l2w_dispatchFits` | per job (`l2w_job_fuel_le`, from `runtimeBatchScatterFuel_logRate`): `fuel ≤ coef(d)·ι^{121/10+ε}+(16·bits+52)·count+73`; `bits ≤ w` (from `L2WLay`) |

* `l2w_fuelSumFits` (L): `Σ_{J∈D} coef(d)·(a.inner^d)^{121/10+ε} ≤ clock`. Grid chunking with
  `ρκ = ι^{121/10}` gives `Σ_{J∈g} ι^{121/10+ε} ≤ 2(R·C·ι^ε+C·ι^{11/10+ε})`. Then apply
  `l2w_inventory` at `e = 11/10+ε` and `frontierL2P_levelStartup_done`.
* `l2w_bitsFits` (S/M): `(h2WMax+1)·outer·l2Packed ≤ clock`.

**Margin.** `coef(d) = O(log n)`, `ι^ε` and `ball^ε` cost `n^{≤10⁻¹²}`. `l2w_reads_lower` (proved:
`reads ≥ 0.403054777`) together with `ψ < 0.40305471` gives `(b+φ)(reads-ψ) ≥ 2.9·10⁻⁹`, which pays
for them, so `ψ ≤ 0.4030547` is not needed.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- A clock quantity of the writer's output fits the H2 clock. -/
def L2WCostFits (pairC W : ℕ) (q : H2QTiles → ℕ) : Prop :=
  ∃ (K N : ℕ) (g : List ℕ → ℕ), ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (T : H2QTiles), 1 < x.p → PlanGood x hp plan pairC →
    L2WOut x hp hn source plan T → L2WLay W T x hp plan →
    q T ≤ h2Clock K N g (foldedScratchOracleTask.pars x)

/-- (margin, proved) The exact read budget: `reads ≥ 0.403054777`. The true value is `0.40305477708`. -/
theorem l2w_reads_lower : (403054777/10^9 : ℝ) ≤ savedHighSparseReadBudget := by
  norm_num [savedHighSparseReadBudget, PriceTreeReplay.replayBudgets, savedBudgetDecrease]

/-- (width, proved) `T.width = l2Packed ≤ l2WidthMax ≤ C·(h2Env+1)`. -/
theorem l2w_widthFits (pairC W : ℕ) : L2WCostFits pairC W (·.width) := by
  obtain ⟨C,N,hW⟩ := l2Width_main pairC
  refine ⟨C,N,l2WidthMax pairC,fun x _ hp hn source plan T _ hG _ hL => ?_⟩
  have hWidth : T.width ≤ l2WidthMax pairC (foldedScratchOracleTask.pars x) :=
    hL.2.2.2.1 ▸ frontierL2P_packed_done pairC x hp plan hG
  unfold h2Clock
  split_ifs with hR
  · simpa using hWidth.trans (hW _ hR)
  · exact hWidth.trans (Nat.le_add_left _ _)

/-- The coefficient words of the low action (independent of depth). -/
def l2wCoefLen : ℕ :=
  l2wAction.rank*(l2wAction.rows*l2wAction.inner)+l2wAction.rank*(l2wAction.inner*l2wAction.cols)+
    l2wAction.rows*l2wAction.cols*l2wAction.rank

/-- A linear combination of three clocks and a constant is a clock. -/
theorem l2w_clock_lin (a b c₀ K₁ N₁ K₂ N₂ K₃ N₃ : ℕ) (g₁ g₂ g₃ : List ℕ → ℕ) :
    ∃ (K N : ℕ) (g : List ℕ → ℕ), ∀ pars, a*h2Clock K₁ N₁ g₁ pars+b*h2Clock K₂ N₂ g₂ pars+
      h2Clock K₃ N₃ g₃ pars+c₀ ≤ h2Clock K N g pars :=
  ⟨_,_,_,fun pars => le_trans (Nat.add_le_add_right (Nat.add_le_add_right (le_trans
    (Nat.add_le_add (h2Clock_affine a 0 K₁ N₁ g₁ pars) (h2Clock_affine b 0 K₂ N₂ g₂ pars))
    (h2Clock_add _ _ _ _ 0 _ _ pars)) _) c₀) (h2Clock_add _ _ K₃ N₃ c₀ _ g₃ pars)⟩

/-- `n ≤ h2Env` on regular parameters: the read exponent is at least `3-b ≥ 1`. -/
theorem l2w_n_le_env {N : ℕ} {pars : List ℕ} (hR : h2Regular N pars) : parN pars ≤ h2Env pars := by
  obtain ⟨-,-,hp2,-⟩ := hR
  set n := parN pars
  rcases Nat.eq_zero_or_pos n with h0 | hn1
  · rw [h0]; exact Nat.zero_le _
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hφ : 0 ≤ h2Phase pars := by
    unfold h2Phase Real.logb
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ parP pars by omega)))
      (Real.log_nonneg hnR)
  have hRead := savedHighSparseIncidenceExponent_le_read (h2Phase pars) 0 0 hφ
    (le_trans (by norm_num) l2w_reads_lower) (by norm_num)
  have hE : (1 : ℝ) ≤ savedHighSparsePerTrialReadExponent (h2Phase pars)+h2EnvSlack := by
    have : (0 : ℝ) ≤ h2EnvSlack := by unfold h2EnvSlack; positivity
    unfold savedHighSparseIncidenceExponent fullFoldWitnessBlockExponent at hRead
    linarith
  have h1 : (n : ℝ) ≤ (n : ℝ)^(savedHighSparsePerTrialReadExponent (h2Phase pars)+h2EnvSlack) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hnR hE
  have h2 : (0 : ℝ) ≤ (n : ℝ)^(savedHighProductPerTrialStartupExponent (h2Phase pars)+h2EnvSlack) :=
    by positivity
  have h3 := ((show (n : ℝ) ≤ (n : ℝ)^(savedHighProductPerTrialStartupExponent (h2Phase pars)+
      h2EnvSlack)+(n : ℝ)^(savedHighSparsePerTrialReadExponent (h2Phase pars)+h2EnvSlack) by
    linarith).trans (Nat.le_ceil _)).trans (h2Env_ceil_le pars)
  exact_mod_cast h3

/-- The word size fits a clock: `h2WMax W = W·(log n+2) ≤ 2W·(env+1)`. -/
theorem l2w_wMax_clock (W : ℕ) (pars : List ℕ) :
    h2WMax W pars ≤ h2Clock (2*W) 1 (h2WMax W) pars := by
  unfold h2Clock
  split_ifs with hR
  · have h1 := l2w_n_le_env hR
    have h2 := Nat.log_le_self 2 (parN pars)
    unfold h2WMax
    calc W*(Nat.log 2 (parN pars)+2) ≤ W*(2*(h2Env pars+1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2*W*(h2Env pars+1)+0 := by ring
  · exact Nat.le_add_left _ _

/-- The constant of the tile part per entry. -/
def l2wTileC : ℕ := 2+(1380+10*l2wCoefLen+selectorArenaMetadataTime+selectorJobDispatchRowTime)

/-- The machine coefficient of a depth-`d` job of the low action. -/
def l2wFuelCoef (d : ℕ) : ℕ :=
  selectorBilinearMachineCoefficient l2wAction.rows l2wAction.inner l2wAction.cols l2wAction.rank d+
    45*d+232

/-- The core-fuel term of one plan job: `coef(d)·(a.inner^d)^{121/10+ε}`. -/
def l2wFuelTerm {M k : ℕ} (J : L2WJob M k) : ℝ :=
  (l2wFuelCoef J.depth : ℝ)*(((l2wAction.inner : ℕ) : ℝ)^J.depth)^((121/10 : ℝ)+l2wEps)

set_option linter.unusedVariables false in
/-- (dispatch math, L) The core fuel of a good plan fits a clock. Grid chunking gives
`Σ_{J∈g} ι^{121/10+ε} ≤ 2(R·C·ι^ε+C·ι^{11/10+ε})` (`ρκ = ι^{121/10}`); then `l2w_inventory` at
`e = 11/10+ε` and `frontierL2P_levelStartup_done`. The `coef(d) = O(log n)` factor, `ι^ε` and
`ball^ε` cost `n^{≤10⁻¹²}`, paid by `l2w_reads_lower` (`(b+φ)(reads-ψ) ≥ 2.9·10⁻⁹`). -/
def l2w_fuelSumFits.stmt (pairC : ℕ) (_ : ∃ (K N : ℕ) (g : List ℕ → ℕ), ∀ (x : OracleInst) [NeZero x.p]
    (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) [NeZero (outer x hp)]
    (hW : l2Win x hp ≤ outer x hp) (D : List (L2WJob (mid x hp) (outer x hp))),
    PlanGood x hp plan pairC → L2WPlanGood x hp hn source plan hW D →
    (D.map l2wFuelTerm).sum ≤ (h2Clock K N g (foldedScratchOracleTask.pars x) : ℝ)) :
    Prop := True

set_option linter.unusedVariables false in
/-- (dispatch math, S/M) The batch-read term: `(h2WMax+1)·outer·l2Packed` fits a clock. This is the
entries bound `l2w_entriesFits` with a `log n` factor, inside the same slack. -/
def l2w_bitsFits.stmt (pairC W : ℕ) (_ : ∃ (K N : ℕ) (g : List ℕ → ℕ), ∀ (x : OracleInst) [NeZero x.p]
    (hp : 0 < x.p) (plan : Plan x hp), PlanGood x hp plan pairC →
    (h2WMax W (foldedScratchOracleTask.pars x)+1)*(outer x hp*l2Packed x hp plan) ≤
      h2Clock K N g (foldedScratchOracleTask.pars x)) :
    Prop := True

/-- The charge of a batch is at most its fuel plus `29`. -/
theorem l2w_charge_le (c f : ℕ) : selectorBatchDispatchCharge c f ≤ f+29 := by
  unfold selectorBatchDispatchCharge; split_ifs <;> omega

/-- (per job, proved) `fuel ≤ coef(d)·ι^{121/10+ε}+(16·bits+52)·count+73`, from
`SelectorTileArena.runtimeBatchScatterFuel_logRate` with `inner' = a.inner^{d-1}` (`d ≥ 1`). -/
theorem l2w_job_fuel_le {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} [NeZero (outer x hp)] {hW : l2Win x hp ≤ outer x hp}
    {D : List (L2WJob (mid x hp) (outer x hp))} {T : H2QTiles}
    (hD : L2WPlanGood x hp hn source plan hW D) (hR : L2WRealizes x hp hn source plan hW D T)
    (j : Fin D.length) :
    (((T.jobs j).fuel : ℕ) : ℝ) ≤ l2wFuelTerm D[j]+
      (((16*(T.jobs j).d.bits+52)*(T.jobs j).b.count+73 : ℕ) : ℝ) := by
  obtain ⟨-,hRows,hInner,hCols,hRank,hDepth,-,-⟩ := hR.2 j
  obtain ⟨hd,-⟩ := hD.2.2.1 j
  obtain ⟨t,ht,hr,hi,-,hRate,hL,hRt,hO⟩ := l2wAction_spec
  set J := T.jobs j
  set d := D[j].depth
  have hd1 : 1 ≤ d := by rw [hd]; unfold l2wDepth; exact le_max_left _ _
  have hι : 2 ≤ l2wAction.inner := by
    rw [hi]; exact le_trans (by norm_num) (Nat.le_self_pow (by omega) (2^10))
  have hLog : J.p.depth = (Nat.log J.p.inner (l2wAction.inner^(d-1))).succ := by
    rw [hInner,Nat.log_pow (by omega),hDepth]; omega
  have hW0 : (0 : ℝ) ≤ 121/10+l2wEps := by unfold l2wEps; positivity
  have h := SelectorTileArena.runtimeBatchScatterFuel_logRate J.p J.h J.F ((121/10 : ℝ)+l2wEps)
    J.d.bits J.b.count hLog (Nat.pow_pos (by omega))
    (by rw [hRows,hInner,hRank]; exact hL) (by rw [hInner,hCols,hRank]; exact hRt)
    (by rw [hRows,hCols,hRank]; exact hO) (by rw [hRank]; exact lt_of_lt_of_le (Nat.mul_pos (by rw [hr]; positivity) (by omega)) hL)
    hW0 (by rw [hRank,hInner]; exact hRate)
  have e1 : (J.p.inner : ℝ)^((121/10 : ℝ)+l2wEps)*((l2wAction.inner^(d-1) : ℕ) : ℝ)^((121/10 : ℝ)+l2wEps) =
      (((l2wAction.inner : ℕ) : ℝ)^d)^((121/10 : ℝ)+l2wEps) := by
    rw [hInner,← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    push_cast
    rw [← pow_succ']
    congr 1; omega
  have e2 : selectorBilinearMachineCoefficient J.p.rows J.p.inner J.p.cols J.p.rank J.p.depth+
      45*J.p.depth+232 = l2wFuelCoef d := by
    rw [hRows,hInner,hCols,hRank,hDepth]; rfl
  rw [e2,mul_assoc,e1] at h
  unfold SelectorTileScheduledJob.fuel
  exact h


/-! ## Region cells: the arena is charged to the core fuel -/

/-- The arena constant of the low action: `endAddress+1-start ≤ K·(d+1)·rank^d`. -/
def l2wArenaK : ℕ := 1000*(l2wAction.rank+1)^2

/-- (per job, proved) The region cells of a job: the arena is at most `K·fuelTerm`
(`l2wa_span_le`, `rank ≤ ι^{121/10+ε}`, `d+1 ≤ coef(d)`), and `bits ≤ w`. -/
theorem l2w_job_cells_le {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} [NeZero (outer x hp)] {hW : l2Win x hp ≤ outer x hp}
    {D : List (L2WJob (mid x hp) (outer x hp))} {T : H2QTiles}
    (hD : L2WPlanGood x hp hn source plan hW D) (hR : L2WRealizes x hp hn source plan hW D T)
    (j : Fin D.length) (hb : (T.jobs j).d.bits ≤ T.w) :
    ((l2wJobCells (T.jobs j) : ℕ) : ℝ) ≤ (l2wArenaK : ℝ)*l2wFuelTerm D[j]+
      (((T.w+44)*(D[j].rows.length*D[j].cols.length) : ℕ) : ℝ) := by
  obtain ⟨-,hRows,hInner,hCols,hRank,hDepth,hCount,-⟩ := hR.2 j
  obtain ⟨-,hr0,-,hc0,-⟩ := hD.2.2.1 j
  obtain ⟨t,ht,hr,hi,-,hRate,hL,hRt,hO⟩ := l2wAction_spec
  set J := T.jobs j
  set d := D[j].depth
  set e := D[j].rows.length*D[j].cols.length
  have hpos : 1 ≤ e := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hm : 1 ≤ l2wAction.rank := le_trans (Nat.mul_pos (by rw [hr]; positivity)
    (by rw [hi]; positivity)) hL
  have hSpan := l2wa_span_le J.p
    (by simp only [SelectorTileArena.leftWidth]; rw [hRows,hInner,hRank]; exact hL)
    (by simp only [SelectorTileArena.rightWidth]; rw [hInner,hCols,hRank]; exact hRt)
    (by simp only [SelectorTileArena.outWidth]; rw [hRows,hCols,hRank]; exact hO)
    (by rw [hRank]; exact hm)
  rw [hRank,hDepth] at hSpan
  -- the arena in reals
  have hι0 : (0 : ℝ) ≤ ((l2wAction.inner : ℕ) : ℝ) := Nat.cast_nonneg _
  have hE : (0 : ℝ) ≤ 121/10+l2wEps := by unfold l2wEps; positivity
  have hPow : ((l2wAction.rank^d : ℕ) : ℝ) ≤ (((l2wAction.inner : ℕ) : ℝ)^d)^((121/10 : ℝ)+l2wEps) := by
    push_cast
    calc (l2wAction.rank : ℝ)^d ≤ ((((l2wAction.inner : ℕ) : ℝ))^((121/10 : ℝ)+l2wEps))^d :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hRate d
      _ = (((l2wAction.inner : ℕ) : ℝ)^d)^((121/10 : ℝ)+l2wEps) := by
          rw [← Real.rpow_natCast, ← Real.rpow_natCast (((l2wAction.inner : ℕ) : ℝ)) d,
            ← Real.rpow_mul hι0, ← Real.rpow_mul hι0, mul_comm]
  have hCoef : ((d+1 : ℕ) : ℝ) ≤ (l2wFuelCoef d : ℝ) := by
    unfold l2wFuelCoef; exact_mod_cast (by omega : d+1 ≤ _)
  have hArena : (((J.p.endAddress+1-J.p.start : ℕ)) : ℝ) ≤ (l2wArenaK : ℝ)*l2wFuelTerm D[j] := by
    have h1 : (((J.p.endAddress+1-J.p.start : ℕ)) : ℝ) ≤
        ((l2wArenaK*((d+1)*l2wAction.rank^d) : ℕ) : ℝ) := by
      unfold l2wArenaK; exact_mod_cast hSpan
    have h2 : (((d+1)*l2wAction.rank^d : ℕ) : ℝ) ≤ l2wFuelTerm D[j] := by
      unfold l2wFuelTerm
      rw [Nat.cast_mul]
      exact mul_le_mul hCoef hPow (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    rw [Nat.cast_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
  have hRest : J.d.bits+5*J.b.count+39 ≤ (T.w+44)*e := by
    rw [hCount]
    have h1 : T.w ≤ T.w*e := Nat.le_mul_of_pos_right _ hpos
    have h2 : (T.w+44)*e = T.w*e+44*e := by ring
    omega
  have hRest' : ((J.d.bits+5*J.b.count+39 : ℕ) : ℝ) ≤ (((T.w+44)*e : ℕ) : ℝ) := by
    exact_mod_cast hRest
  unfold l2wJobCells
  rw [show J.p.endAddress+1-J.p.start+J.d.bits+5*J.b.count+39 =
    (J.p.endAddress+1-J.p.start)+(J.d.bits+5*J.b.count+39) by ring]
  push_cast [Nat.cast_add] at hArena hRest' ⊢
  linarith

/-- (sum, proved) The region cells of a realized plan. -/
theorem l2w_cellsSum_le {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} [NeZero (outer x hp)] {hW : l2Win x hp ≤ outer x hp}
    {D : List (L2WJob (mid x hp) (outer x hp))} {T : H2QTiles}
    (hD : L2WPlanGood x hp hn source plan hW D) (hR : L2WRealizes x hp hn source plan hW D T)
    (hb : ∀ j < T.total, (T.jobs j).d.bits ≤ T.w) :
    ((l2wRegion T : ℕ) : ℝ) ≤ (l2wArenaK : ℝ)*(D.map l2wFuelTerm).sum+
      (((T.w+44)*l2wEntries D : ℕ) : ℝ) := by
  have hTot := hR.1
  unfold l2wRegion
  rw [hTot,Finset.sum_range,Nat.cast_sum,← Fin.sum_univ_fun_getElem D l2wFuelTerm,Finset.mul_sum,
    l2wEntries,← Fin.sum_univ_fun_getElem D (fun J => J.rows.length*J.cols.length),Finset.mul_sum,
    Nat.cast_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => l2w_job_cells_le hD hR i (hb i (by rw [hTot]; exact i.2))

/-- Per job: the dense work besides the region. -/
theorem l2w_job_dense_le {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} [NeZero (outer x hp)] {hW : l2Win x hp ≤ outer x hp}
    {D : List (L2WJob (mid x hp) (outer x hp))} {T : H2QTiles}
    (hD : L2WPlanGood x hp hn source plan hW D) (hR : L2WRealizes x hp hn source plan hW D T)
    (j : Fin D.length) :
    ((T.jobs j).p.rows*(T.jobs j).p.inner)^(T.jobs j).p.depth+
      ((T.jobs j).p.inner*(T.jobs j).p.cols)^(T.jobs j).p.depth+2*(T.jobs j).b.count+20 ≤
      l2wPanelWork D[j]+22*(D[j].rows.length*D[j].cols.length) := by
  obtain ⟨-,hRows,hInner,hCols,hRank,hDepth,hCount,-⟩ := hR.2 j
  obtain ⟨-,hr0,-,hc0,-⟩ := hD.2.2.1 j
  have hpos : 1 ≤ D[j].rows.length*D[j].cols.length := Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (by omega) (by omega))
  unfold l2wPanelWork
  rw [hRows,hInner,hCols,hDepth,hCount]
  omega



/-- Per job of a realized plan: the descriptor time. -/
theorem l2w_job_tile_le {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} [NeZero (outer x hp)] {hW : l2Win x hp ≤ outer x hp}
    {D : List (L2WJob (mid x hp) (outer x hp))} {T : H2QTiles}
    (hD : L2WPlanGood x hp hn source plan hW D) (hR : L2WRealizes x hp hn source plan hW D T)
    (j : Fin D.length) :
    h2QJobDescTime (T.jobs j) ≤ 106*l2wPanelWork D[j]+l2wTileC*(D[j].rows.length*D[j].cols.length) := by
  obtain ⟨-,hRows,hInner,hCols,hRank,hDepth,hCount,-⟩ := hR.2 j
  obtain ⟨-,hr0,-,hc0,-⟩ := hD.2.2.1 j
  have hpos : 1 ≤ D[j].rows.length*D[j].cols.length := Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (by omega) (by omega))
  have hLen : ((T.jobs j).p.coefficientWords (T.jobs j).F).length = l2wCoefLen := by
    simp only [SelectorTileArena.coefficientWords,List.length_append,selectorArenaCoeffWords_length,
      SelectorTileArena.leftWidth,SelectorTileArena.rightWidth,SelectorTileArena.outWidth,l2wCoefLen,
      hRows,hInner,hCols,hRank]
  have hd : D[j].depth ≤ (l2wAction.rows*l2wAction.inner)^D[j].depth := by
    obtain ⟨t,ht,hr,hi,-⟩ := l2wAction_spec
    have : 1 < l2wAction.rows*l2wAction.inner := by
      have h1 : 2 ≤ l2wAction.rows := by
        rw [hr]; exact le_trans (by norm_num) (Nat.le_self_pow (by omega) (2^11))
      have h2 : 1 ≤ l2wAction.inner := by rw [hi]; exact Nat.one_le_pow _ _ (by norm_num)
      nlinarith
    exact (Nat.lt_pow_self this).le
  have hd2 : D[j].depth ≤ l2wPanelWork D[j] :=
    le_trans hd (le_trans (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (Nat.le_add_right _ _))
  unfold l2wPanelWork h2QJobDescTime selectorArenaShapeTime l2wTileC at *
  rw [hLen,hDepth]
  have h1 := Nat.le_mul_of_pos_right
    (1380+10*l2wCoefLen+selectorArenaMetadataTime+selectorJobDispatchRowTime) hpos
  nlinarith


/-- Merge clocks: every one of four clocks is below their sum clock. -/
theorem l2w_clock_merge (K₁ N₁ K₂ N₂ : ℕ) (g₁ g₂ : List ℕ → ℕ) :
    ∀ pars, h2Clock K₁ N₁ g₁ pars ≤
        h2Clock (K₁+K₂) (max N₁ N₂) (fun p => h2Clock K₁ N₁ g₁ p+h2Clock K₂ N₂ g₂ p) pars ∧
      h2Clock K₂ N₂ g₂ pars ≤
        h2Clock (K₁+K₂) (max N₁ N₂) (fun p => h2Clock K₁ N₁ g₁ p+h2Clock K₂ N₂ g₂ p) pars :=
  fun _ => ⟨h2Clock_mono (Nat.le_add_right _ _) (le_max_left _ _) (Nat.le_add_right _ _),
    h2Clock_mono (Nat.le_add_left _ _) (le_max_right _ _) (Nat.le_add_left _ _)⟩


end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-! # L2 writer, math part `cells`: the polynomial space bound `frontierL2W_cells`

Only `L2WLay` is used: every arena fits below `2^(w-1)` (`Fits.top`), every batch count is below
`2^(w-1)`, the descriptor table gives `T.total < 2^(w-1)`, and `T.w ≤ W·(log₂ n+2)`. -/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open scoped Matrix Polynomial

/-- The arena pieces counted by `l2wJobCells` lie below the end address. -/
theorem l2wm_arena_parts_le (p : SelectorTileArena)
    (F : ScaledIntegerSelectorFormula p.rows p.inner p.cols p.rank) :
    (p.rows*p.inner)^p.depth+(p.inner*p.cols)^p.depth+(p.coefficientWords F).length ≤
      p.endAddress := by
  have hc := p.coefficientWords_end F
  have h1 : p.leftCoef ≤ p.leftCoef := le_rfl
  simp only [SelectorTileArena.endAddress,SelectorTileArena.records,SelectorTileArena.stack,
    SelectorTileArena.offset,SelectorTileArena.space,SelectorTileArena.power,
    SelectorTileArena.outputWork,SelectorTileArena.products,SelectorTileArena.rightWork,
    SelectorTileArena.leftWork,SelectorTileArena.rightInput,SelectorTileArena.leftInput,
    SelectorTileMetadataLayout.limit,SelectorTileArena.leftWidth,SelectorTileArena.rightWidth] at hc ⊢
  omega

theorem l2wm_jobCells_le {w : ℕ} (J : SelectorTileScheduledJob w) :
    l2wJobCells J ≤ 202*2^w := by
  have htop := J.h.top
  have hcount := J.batchCount_le_word
  have hparts := l2wm_arena_parts_le J.p J.F
  have hw : 1 ≤ w := le_trans (by norm_num) J.h.width
  have h2 : (2 : ℕ)^w = 2*2^(w-1) := by
    rw [← pow_succ']; congr 1; omega
  have htop' : J.p.endAddress < 2^(w-1) := by exact_mod_cast htop
  have hcount' : J.b.count ≤ 2^(w-1) := by exact_mod_cast hcount
  have hbits' : J.d.bits ≤ 2^(w-1) := by exact_mod_cast J.d.bitsFit
  have hpos : 1 ≤ 2^(w-1) := Nat.one_le_two_pow
  unfold l2wJobCells
  omega

theorem l2wm_parN_le (pars : List ℕ) : parN pars+1 ≤ (pars.map (·+1)).prod := by
  cases pars with
  | nil => simp [parN]
  | cons n ps =>
    have : 0 < (ps.map (·+1)).prod := List.prod_pos (by simp)
    simp only [parN,List.getElem?_cons_zero,Option.getD_some,List.map_cons,List.prod_cons]
    exact Nat.le_mul_of_pos_right _ this

theorem l2wm_four_pow_le (W : ℕ) (pars : List ℕ) {w : ℕ} (hw : w ≤ h2WMax W pars) :
    4^w ≤ 2^(4*W)*(parN pars+1)^(2*W) := by
  have hL : 2^(Nat.log 2 (parN pars)) ≤ parN pars+1 := by
    rcases Nat.eq_zero_or_pos (parN pars) with h|h
    · simp [h]
    · exact (Nat.pow_log_le_self 2 h.ne').trans (Nat.le_succ _)
  calc 4^w ≤ 4^(h2WMax W pars) := Nat.pow_le_pow_right (by norm_num) hw
    _ = 2^(4*W)*(2^(Nat.log 2 (parN pars)))^(2*W) := by
        unfold h2WMax
        rw [show (4 : ℕ) = 2^2 by norm_num, ← pow_mul, ← pow_mul, ← pow_add]
        congr 1; ring
    _ ≤ 2^(4*W)*(parN pars+1)^(2*W) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL _)

theorem frontierL2W_cells_done : stub_pi% @APSPResearch.Frontier.frontierL2W_cells.stmt := by
  intro pairC W
  refine ⟨4*W+10,2*W,polyBound (4*W+10) (2*W),fun _ => le_rfl,?_⟩
  intro x _ hp hn source plan T _ _ hL
  obtain ⟨h12,hWMax,-,-,-,-,-,-,-,hLayout,hRegion,-⟩ := hL
  set pars := foldedScratchOracleTask.pars x
  have h4 := l2wm_four_pow_le W pars hWMax
  have hpoly : 2^(4*W+10)*(parN pars+1)^(2*W) ≤ polyBound (4*W+10) (2*W) pars := by
    unfold polyBound
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (l2wm_parN_le pars) _)
  -- total < 2^(w-1)
  have hTop := hLayout.tableTop
  have hBase := hLayout.baseLower
  have hTot : T.total ≤ 2^T.w := by
    have : (T.total : ℤ) < (2 : ℤ)^(T.w-1) := by omega
    have : T.total < 2^(T.w-1) := by exact_mod_cast this
    exact this.le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))
  have hReg : l2wRegion T ≤ 202*4^T.w := by
    unfold l2wRegion
    calc ∑ j ∈ Finset.range T.total, l2wJobCells (T.jobs j)
        ≤ ∑ _j ∈ Finset.range T.total, 202*2^T.w := Finset.sum_le_sum fun j _ => l2wm_jobCells_le _
      _ = T.total*(202*2^T.w) := by simp
      _ ≤ 2^T.w*(202*2^T.w) := Nat.mul_le_mul_right _ hTot
      _ = 202*4^T.w := by rw [show (4 : ℕ) = 2*2 by norm_num, mul_pow]; ring
  have h2w : 2^T.w ≤ 4^T.w := Nat.pow_le_pow_left (by norm_num) _
  have hw4 : T.w ≤ 4^T.w := (Nat.lt_two_pow_self).le.trans h2w
  have h1 : 1 ≤ 4^T.w := Nat.one_le_pow _ _ (by norm_num)
  have hfin : 1024*4^T.w ≤ polyBound (4*W+10) (2*W) pars := by
    calc 1024*4^T.w ≤ 1024*(2^(4*W)*(parN pars+1)^(2*W)) := Nat.mul_le_mul_left _ h4
      _ = 2^(4*W+10)*(parN pars+1)^(2*W) := by
          rw [← mul_assoc, pow_add, mul_comm (2^(4*W)) (2^10)]; norm_num
      _ ≤ _ := hpoly
  constructor
  · unfold h2QTileCells
    have : 2^T.w*1 ≤ 2^T.w*2^T.w := Nat.mul_le_mul_left _ Nat.one_le_two_pow
    omega
  · omega

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit place: the stage `frontierL2WE_place`

The body `l2wepBody` from `L2WELabeled`, glued into an
`L2Stage`:
* the kept facts move along (`l2weKept_transport`), as every write is at or above `fr`;
* the allocation `[fr, top+8)` is `src` (`4|D|` words), the A table (`|D|`), the A panels
  (`Σ (rows·inner)^d`), the request and offset lists (`2·entries`) and the record;
* the time is `O(Σ panelWork+entries+log n)` and fits a clock via `hPanel`,
  `l2w_entriesFits_done` and `l2w_wMax_clock`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## Transport of the kept facts -/

theorem l2wePanelsAt_transport {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {D : List (L2WJob (mid x hp) (outer x hp))}
    {mem mem' : ℕ → ℤ} {live live' : Set ℤ} {bt top : ℕ}
    (h : L2WPanelsAt x hp hn source plan D mem live bt top) (hSame : ∀ z < top, mem' z = mem z)
    (hLive : live ⊆ live') : L2WPanelsAt x hp hn source plan D mem' live' bt top := by
  rcases h with h0|⟨inst,hW,hG,hb,hsp,hJ⟩
  · exact Or.inl h0
  · refine Or.inr ⟨inst,hW,hG,hb,fun i h1 h2 => hLive (hsp i h1 h2),fun j => ?_⟩
    obtain ⟨b,hb1,hb2,hb3,hb4⟩ := hJ j
    have hj := j.isLt
    refine ⟨b,by rw [hSame _ (by omega)]; exact hb1,hb2,fun i h1 h2 => hLive (hb3 i h1 h2),
      fun c w => ?_⟩
    have := h2QDenseIndex_lt' c w
    rw [hSame _ (by omega)]; exact hb4 c w

theorem l2weLabAt_transport {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {mem mem' : ℕ → ℤ} {live live' : Set ℤ} {lt top : ℕ}
    (h : L2WELabAt x hp hn source mem live lt top) (hSame : ∀ z < top, mem' z = mem z)
    (hLive : live ⊆ live') : L2WELabAt x hp hn source mem' live' lt top := by
  obtain ⟨h1,h2,h3⟩ := h
  refine ⟨fun q hq side => ?_,h2,fun i a b => hLive (h3 i a b)⟩
  have hb : lt+2*q+(if side then 1 else 0) < top := by
    generalize x.n*x.n = N at hq h2
    split_ifs <;> omega
  rw [hSame _ hb]; exact h1 q hq side

theorem l2weKept_transport {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {lay : ℕ} {D : List (L2WJob (mid x hp) (outer x hp))}
    {mem mem' : ℕ → ℤ} {live live' : Set ℤ} {pr bt lt top : ℕ}
    (h : L2WEKept x hp hn source plan lay D mem live pr bt lt top)
    (hSame : ∀ z < top, mem' z = mem z) (hLive : live ⊆ live') :
    L2WEKept x hp hn source plan lay D mem' live' pr bt lt top :=
  ⟨h.1,h.2.1,l2wPlanAt_transport h.2.2.1 hSame hLive,l2wePanelsAt_transport h.2.2.2.1 hSame hLive,
    l2weLabAt_transport h.2.2.2.2 hSame hLive⟩

/-! ## Sums and bounds -/

theorem l2wep_sum_get {α : Type*} (D : List α) (g : α → ℕ) :
    ∑ j ∈ Finset.range D.length, (D[j]?.map g).getD 0 = (D.map g).sum := by
  induction D with
  | nil => simp
  | cons a D ih =>
    rw [List.length_cons,Finset.sum_range_succ']
    simp [ih,add_comm]

theorem l2wep_time_sum (f : ℕ → ℕ) (m : ℕ) :
    ∑ j ∈ Finset.range m, (1+l2wepTime (f j)+7) = 26*∑ j ∈ Finset.range m, f j+88*m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ,Finset.sum_range_succ,ih]; simp only [l2wepTime]; ring

theorem l2wep_alloc_time_le {M k : ℕ} (D : List (L2WJob M k)) :
    l2wbAllocTime l2weL (D.map L2WJob.depth) ≤ 103*((D.map l2wPanelWork).sum+1) := by
  have key : ((D.map L2WJob.depth).map fun t => 48+12*t+13*l2weL^t).sum ≤
      73*(D.map l2wPanelWork).sum := by
    induction D with
    | nil => simp
    | cons J D ih =>
      simp only [List.map_cons,List.sum_cons] at ih ⊢
      have h1 : J.depth < l2weL^J.depth := Nat.lt_pow_self (by have := l2weL_ge; omega)
      have h2 : l2weL^J.depth ≤ l2wPanelWork J := by unfold l2wPanelWork l2weL; omega
      omega
  unfold l2wbAllocTime
  omega

theorem l2wep_pow_le_work {M k : ℕ} (D : List (L2WJob M k)) :
    ((D.map L2WJob.depth).map (l2weL^·)).sum ≤ (D.map l2wPanelWork).sum := by
  induction D with
  | nil => simp
  | cons J D ih =>
    simp only [List.map_cons,List.sum_cons] at ih ⊢
    have h2 : l2weL^J.depth ≤ l2wPanelWork J := by unfold l2wPanelWork l2weL; omega
    omega

theorem l2wep_len_le_work {M k : ℕ} (D : List (L2WJob M k)) : D.length ≤ (D.map l2wPanelWork).sum := by
  induction D with
  | nil => simp
  | cons J D ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
    have h1 : 1 ≤ l2weL^J.depth := Nat.one_le_pow _ _ (by have := l2weL_ge; omega)
    have h2 : l2weL^J.depth ≤ l2wPanelWork J := by unfold l2wPanelWork l2weL; omega
    omega

/-- The cells of the stage, for every good plan. -/
theorem l2wep_cells (pairC : ℕ) : ∃ s k : ℕ, ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)
    (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (D : List (L2WJob (mid x hp) (outer x hp))),
    PlanGood x hp plan pairC →
    ((outer x hp = 0 ∧ D = []) ∨ ∃ (_ : NeZero (outer x hp)) (hW : l2Win x hp ≤ outer x hp),
      L2WPlanGood x hp hn source plan hW D) →
    5*D.length+((D.map L2WJob.depth).map (l2weL^·)).sum+2*l2wEntries D+8 ≤
      polyBound s k (foldedScratchOracleTask.pars x) := by
  obtain ⟨s,k,hS⟩ := l2wb_sizePoly_done pairC
  refine ⟨2*s+8,2*k,fun x _ hp hn source plan D hG hOut => ?_⟩
  have hP8 := h2Q_polyBound_ge (2*s+8) (2*k) (foldedScratchOracleTask.pars x)
  rcases hOut with ⟨-,rfl⟩|⟨inst,hW,hGood⟩
  · simp [l2wEntries]; omega
  obtain ⟨hA,hQ⟩ := hS x hp plan hG
  set pars := foldedScratchOracleTask.pars x
  have hE := l2w_entries_le_done hGood
  have hC := l2w_panel_crude_done hGood
  have hL := l2wep_len_le_work D
  have hSz := l2wep_pow_le_work D
  generalize hEd : l2wEntries D = E at hE hC
  generalize hWd : (D.map l2wPanelWork).sum = Wk at hC hL hSz
  generalize hAd : polyBound s k pars = A at hA hQ
  generalize hQd : (l2wAction.rows*l2wAction.inner*l2wAction.cols)^(l2Win x hp+1) = Q at hQ hC
  have hEA : E ≤ A := hE.trans hA
  have hMul := l2wb_polyBound_mul s k pars
  rw [hAd] at hMul
  have m1 : E*(2*Q+2*E) ≤ A*(2*A+2*A) := Nat.mul_le_mul hEA (by omega)
  have hA1 := h2Q_polyBound_pos s k pars
  rw [hAd] at hA1
  have hAA : A ≤ A*A := Nat.le_mul_of_pos_right _ hA1
  have h4 : A*(2*A+2*A) = 4*(A*A) := by ring
  have e : polyBound (2*s+8) (2*k) pars = 256*polyBound (2*s) (2*k) pars := by
    unfold polyBound; rw [pow_add]; ring
  rw [e,← hMul]
  omega

/-! ## Facts of the layout -/

def l2wepNr {M k : ℕ} (D : List (L2WJob M k)) (j : ℕ) : ℕ := (D[j]?.map fun J => J.rows.length).getD 0
def l2wepNc {M k : ℕ} (D : List (L2WJob M k)) (j : ℕ) : ℕ := (D[j]?.map fun J => J.cols.length).getD 0

theorem l2wepNr_eq {M k : ℕ} (D : List (L2WJob M k)) (j : ℕ) (h : j < D.length) :
    l2wepNr D j = D[j].rows.length := by simp [l2wepNr,List.getElem?_eq_getElem h]

theorem l2wepNc_eq {M k : ℕ} (D : List (L2WJob M k)) (j : ℕ) (h : j < D.length) :
    l2wepNc D j = D[j].cols.length := by simp [l2wepNc,List.getElem?_eq_getElem h]

theorem l2wep_entries {M k : ℕ} (D : List (L2WJob M k)) :
    ∑ j ∈ Finset.range D.length, l2wepNr D j*l2wepNc D j = l2wEntries D := by
  rw [l2wEntries,← l2wep_sum_get]
  refine Finset.sum_congr rfl fun j hj => ?_
  cases h : D[j]? <;> simp [l2wepNr,l2wepNc,h]

theorem l2wep_top_eq (fr bt tab : ℕ) (ds : List ℕ) (nr nc bP : ℕ → ℕ) :
    (l2wepCfg fr bt tab ds nr nc bP).cur ds.length =
      fr+5*ds.length+(ds.map (l2weL^·)).sum+2*∑ j ∈ Finset.range ds.length, nr j*nc j := by
  have hE : (l2wepCfg fr bt tab ds nr nc bP).E = fr+4*ds.length+ds.length+(ds.map (l2weL^·)).sum := by
    show l2wbAPtr l2weL ds (fr+4*ds.length) ds.length = _
    unfold l2wbAPtr; rw [List.take_length]
  unfold L2wepCfg.cur
  rw [hE]
  simp only [L2wepCfg.cnt]
  show _+2*∑ i ∈ Finset.range ds.length, nr i*nc i = _
  ring

theorem l2wep_memP_row (c : L2wepCfg) (μ : ℕ → ℤ) {t j i : ℕ} (ht : c.t = t) (hj : j < c.t)
    (hi : i < 4) : c.memP μ t (c.fr+4*j+i) = ((c.row j).getD i 0 : ℤ) := by
  subst ht
  unfold L2wepCfg.memP
  rw [if_pos (by omega),show (c.fr+4*j+i-c.fr)/4 = j by omega,show (c.fr+4*j+i-c.fr)%4 = i by omega]

theorem l2wep_memP_mid (c : L2wepCfg) (μ : ℕ → ℤ) {t z : ℕ} (ht : c.t = t)
    (h1 : c.fr+4*c.t ≤ z ∨ z < c.fr) (h2 : z < c.E) : c.memP μ t z = μ z := by
  subst ht
  unfold L2wepCfg.memP
  rw [if_neg (by omega),if_neg (by omega)]

theorem l2wep_span {L : Set ℤ} {a : ℕ} {len : ℤ}
    (h : ∀ z : ℕ, a ≤ z → (z : ℤ) < a+len → (z : ℤ) ∈ L) : oracleLightDenseSpan L a len := by
  intro i h0 h1
  have := h (a+i.toNat) (by omega) (by omega)
  rwa [show ((a+i.toNat : ℕ) : ℤ) = (a : ℤ)+i by omega] at this

theorem l2wep_span_pt {L : Set ℤ} {a : ℕ} {len : ℤ} (h : oracleLightDenseSpan L a len) :
    ∀ z : ℕ, a ≤ z → (z : ℤ) < a+len → (z : ℤ) ∈ L := by
  intro z h1 h2
  have := h ((z : ℤ)-a) (by omega) (by omega)
  rwa [show (a : ℤ)+((z : ℤ)-a) = z by ring] at this

/-- The word need. -/
def l2wepWord (pars : List ℕ) : ℕ := (l2weW+l2weL+10)*(parN pars+2)

theorem l2wepWord_poly : ∃ s k : ℕ, ∀ pars, l2wepWord pars ≤ polyBound s k pars := by
  refine ⟨2*(l2weW+l2weL+10),1,fun pars => ?_⟩
  have hN := l2wm_parN_le pars
  have hC : 2*(l2weW+l2weL+10) ≤ 2^(2*(l2weW+l2weL+10)) := Nat.lt_two_pow_self.le
  unfold l2wepWord polyBound
  rw [pow_one]
  generalize (pars.map (·+1)).prod = Q at hN
  generalize l2weW+l2weL+10 = C at hC
  calc C*(parN pars+2) ≤ C*(2*Q) := Nat.mul_le_mul_left _ (by omega)
    _ = (2*C)*Q := by ring
    _ ≤ 2^(2*C)*Q := Nat.mul_le_mul_right _ hC

set_option maxHeartbeats 32000000 in
/-- The place stage, `type_of% @frontierL2WE_place`. -/
theorem frontierL2WE_place_done : stub_pi% @APSPResearch.Frontier.frontierL2WE_place.stmt := by
  intro ps hPanel
  obtain ⟨sC,kC,hCells⟩ := l2wep_cells ps.pairC
  obtain ⟨sW,kW,hWp⟩ := l2wepWord_poly
  obtain ⟨K₂,N₂,g₂,h₂⟩ := hPanel
  obtain ⟨K₃,N₃,g₃,h₃⟩ := l2w_entriesFits_done ps.pairC
  refine ⟨{
    lib := l2wepLib
    entry := 0
    K := 600*(K₂+(K₃+2*1)+1)
    N := max N₂ (max N₃ 1)
    g := fun pars => 600*(g₂ pars+(g₃ pars+h2WMax 1 pars)+1)
    need := fun pars => ⟨l2wepWord pars,polyBound sC kC pars,2⟩
    need_poly := ?_
    spec := ?_ }⟩
  · refine ⟨sC+sW+2,kC+kW,fun pars => ⟨?_,?_,?_⟩⟩
    · exact (hWp pars).trans (polyBound_mono (by omega) (by omega) pars)
    · exact polyBound_mono (by omega) (by omega) pars
    · have := h2Q_polyBound_ge (sC+sW+2) (kC+kW) pars
      show 2 ≤ _; omega
  intro base P hInst lim d x _ hp hn source plan gh mem live r fr hPre hOk
  obtain ⟨hLaid,hLay,pr,bt,lt,D,hRec,hSpR,hrf,hKept⟩ := hPre
  have hKept0 := hKept
  obtain ⟨hlp,hpr,hPlan,hPan,hLab⟩ := hKept
  obtain ⟨tab,hSeg,hSpP,hpt,htr,hSpT,hJ⟩ := hPlan
  obtain ⟨hIn,hCtx,hCtxL,hStopLay,hLayL,hdr,ragged,lengths,h1,h2,h9,h10,-⟩ := id hLaid
  have hPG : PlanGood x hp plan ps.pairC := hLaid.1.2.2.1
  set pars := foldedScratchOracleTask.pars x with hpars
  have hpn : parN pars = x.n := by simp [hpars,parN,foldedScratchOracleTask,oracleTask]
  have hWd : ((l2wepWord pars : ℕ) : ℤ) ≤ lim.word := hOk.word
  have hCl : fr+polyBound sC kC pars ≤ lim.space := hOk.cells
  have hsw : (lim.space : ℤ) ≤ lim.word := hOk.space
  have hDp : d+2 ≤ lim.depth := hOk.depth
  -- the record and the plan
  have m1 : mem (r+1) = (pr : ℤ) := by simpa using hRec 1 (by simp)
  have m2 : mem (r+2) = (bt : ℤ) := by simpa using hRec 2 (by simp)
  have m3 : mem (r+3) = (gh.lay : ℤ) := by simpa using hRec 3 (by simp)
  have m4 : mem (r+4) = ((selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card : ℤ) := by
    simpa using hRec 4 (by simp)
  have m5 : mem (r+5) = (lt : ℤ) := by simpa using hRec 5 (by simp)
  have lr : ∀ i < 6, ((r+i : ℕ) : ℤ) ∈ live := fun i hi => by
    have := hSpR (i : ℤ) (by positivity) (by exact_mod_cast hi); push_cast; exact this
  have p1 : mem (pr+1) = (tab : ℤ) := by simpa using hSeg 1 (by simp)
  have p2 : mem (pr+2) = ((D.map L2WJob.depth).length : ℤ) := by simpa using hSeg 2 (by simp)
  have lp1 : ((pr+1 : ℕ) : ℤ) ∈ live := by
    have := hSpP 1 (by norm_num) (by norm_num); push_cast; exact this
  have lp2 : ((pr+2 : ℕ) : ℤ) ∈ live := by
    have := hSpP 2 (by norm_num) (by norm_num); push_cast; exact this
  have c0 : mem gh.stop = (x.n : ℤ) := by
    have := hCtx 0 (by simp [passContext,slabArgVals,foldedScratchOracleTask])
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using this
  have ls1 : (gh.stop : ℤ) ∈ live := by
    have := hCtxL 0 (by norm_num) (by norm_num); simpa using this
  have ls0 : ((gh.lay+10 : ℕ) : ℤ) ∈ live := by
    have := hLayL 10 (by norm_num) (by norm_num); push_cast; exact this
  have hlen : (D.map L2WJob.depth).length = D.length := List.length_map _
  have rows : ∀ j < (D.map L2WJob.depth).length, mem (tab+8*j+1) = (l2wepNr D j : ℤ) ∧
      mem (tab+8*j+3) = (l2wepNc D j : ℤ) ∧ ((tab+8*j+1 : ℕ) : ℤ) ∈ live ∧
      ((tab+8*j+3 : ℕ) : ℤ) ∈ live := by
    intro j hj
    rw [hlen] at hj
    obtain ⟨rp,cp,gp,hS,-⟩ := hJ ⟨j,hj⟩
    refine ⟨?_,?_,?_,?_⟩
    · rw [l2wepNr_eq D j hj]; have := hS 1 (by simp); simpa [Nat.add_assoc] using this
    · rw [l2wepNc_eq D j hj]; have := hS 3 (by simp); simpa [Nat.add_assoc] using this
    · have := hSpT (8*j+1) (by omega) (by push_cast; omega); push_cast; simpa [add_assoc] using this
    · have := hSpT (8*j+3) (by omega) (by push_cast; omega); push_cast; simpa [add_assoc] using this
  have dps : ∀ j (h : j < (D.map L2WJob.depth).length),
      mem (tab+8*j+4) = ((D.map L2WJob.depth)[j] : ℤ) ∧ ((tab+8*j+4 : ℕ) : ℤ) ∈ live := by
    intro j h
    rw [List.length_map] at h
    obtain ⟨rp,cp,gp,hS,-⟩ := hJ ⟨j,h⟩
    refine ⟨?_,?_⟩
    · have := hS 4 (by simp)
      simpa [Nat.add_assoc] using this
    · have := hSpT (8*j+4) (by omega) (by push_cast; omega)
      push_cast; simpa [add_assoc] using this
  have hBP : ∀ j < D.length, ∃ b : ℕ, mem (bt+j) = b ∧ ((bt+j : ℕ) : ℤ) ∈ live ∧ bt+j < r ∧ b ≤ r := by
    intro j hj
    rcases hPan with ⟨-,hD⟩|⟨inst,hW,hG,hb,hsp,hJb⟩
    · subst hD; simp at hj
    · obtain ⟨b,hb1,hb2,-,-⟩ := hJb ⟨j,hj⟩
      refine ⟨b,hb1,?_,by omega,by omega⟩
      have := hsp (j : ℤ) (by positivity) (by exact_mod_cast hj); push_cast; exact this
  have bps : ∀ j < (D.map L2WJob.depth).length, mem (bt+j) = ((mem (bt+j)).toNat : ℤ) ∧
      ((bt+j : ℕ) : ℤ) ∈ live ∧ bt+j < fr := by
    intro j hj
    rw [hlen] at hj
    obtain ⟨b,hb1,hb2,hb3,-⟩ := hBP j hj
    exact ⟨by rw [hb1]; simp,hb2,by omega⟩
  have wB : ∀ j < (D.map L2WJob.depth).length, (mem (bt+j)).toNat ≤ lim.space := by
    intro j hj
    rw [hlen] at hj
    obtain ⟨b,hb1,-,-,hb4⟩ := hBP j hj
    rw [hb1]; simp; omega
  -- the cells
  have hOut : (outer x hp = 0 ∧ D = []) ∨ ∃ (_ : NeZero (outer x hp)) (hW : l2Win x hp ≤ outer x hp),
      L2WPlanGood x hp hn source plan hW D := by
    rcases hPan with h|⟨inst,hW,hG,-⟩
    · exact Or.inl h
    · exact Or.inr ⟨inst,hW,hG⟩
  have hC : 5*D.length+((D.map L2WJob.depth).map (l2weL^·)).sum+2*l2wEntries D+8 ≤
      polyBound sC kC pars := hCells x hp hn source plan D hPG hOut
  have hTop := l2wep_top_eq fr bt tab (D.map L2WJob.depth) (l2wepNr D) (l2wepNc D)
    (fun j => (mem (bt+j)).toNat)
  have hent : ∑ j ∈ Finset.range (D.map L2WJob.depth).length, l2wepNr D j*l2wepNc D j = l2wEntries D := by
    rw [hlen]; exact l2wep_entries D
  -- the words
  have hC2 : 2 ≤ l2weW+l2weL+10 := by omega
  have hWd' : ((l2weW+l2weL+10)*(x.n+2) : ℤ) ≤ lim.word := by
    unfold l2wepWord at hWd; rw [hpn] at hWd; exact_mod_cast hWd
  have wn : ((2*x.n+2 : ℕ) : ℤ) ≤ lim.word := by
    have := Nat.mul_le_mul hC2 (le_refl (x.n+2))
    have : ((2*x.n+2 : ℕ) : ℤ) ≤ ((l2weW+l2weL+10)*(x.n+2) : ℕ) := by exact_mod_cast (by omega)
    push_cast at this ⊢; omega
  have wW : ((l2wepW x.n : ℕ) : ℤ) ≤ lim.word := by
    have := Nat.mul_le_mul (show l2weW ≤ l2weW+l2weL+10 by omega)
      (show Nat.log 2 x.n+2 ≤ x.n+2 by have := Nat.log_le_self 2 x.n; omega)
    have : ((l2wepW x.n : ℕ) : ℤ) ≤ ((l2weW+l2weL+10)*(x.n+2) : ℕ) := by
      unfold l2wepW; exact_mod_cast this
    push_cast at this hWd' ⊢; omega
  have wL : ((l2weL+8 : ℕ) : ℤ) ≤ lim.word := by
    have := Nat.le_mul_of_pos_right (l2weW+l2weL+10) (show 0 < x.n+2 by omega)
    have : ((l2weL+8 : ℕ) : ℤ) ≤ ((l2weW+l2weL+10)*(x.n+2) : ℕ) := by exact_mod_cast (by omega)
    push_cast at this hWd' ⊢; omega
  -- the run
  have key := l2wepBody_iends (P := P) (d := d) (b := base) hInst (mem := mem) (live := live)
    (r := r) (fr := fr) (pr := pr) (bt := bt) (lay := gh.lay)
    (B := (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card) (lt := lt) (tab := tab)
    (stop := gh.stop) (n := x.n) (ds := D.map L2WJob.depth) (nr := l2wepNr D) (nc := l2wepNc D)
    (bP := fun j => (mem (bt+j)).toNat) m1 m2 m3 m4 m5 lr p1 p2 lp1 lp2 h10 c0 ls0 ls1 rows dps bps
    (by omega) (by omega) (by rw [hlen]; omega) (by omega) (by omega)
    (by omega) hsw wn wW wL wB (by omega)
  obtain ⟨σ',t,live',hExec,ht,o1,hll,μA,hkA,hAP,hmem,hspan,hrec⟩ := key
  set ds := D.map L2WJob.depth with hds
  set c := l2wepCfg fr bt tab ds (l2wepNr D) (l2wepNc D) (fun j => (mem (bt+j)).toNat) with hc
  set top := c.cur ds.length with htop
  have hcf : c.fr = fr := rfl
  have hct : c.t = ds.length := rfl
  have hcE : c.E = l2wbAPtr l2weL ds (fr+4*ds.length) ds.length := rfl
  have hc0 : c.cur 0 = c.E := by simp [L2wepCfg.cur]
  have hA0 : l2wbAPtr l2weL ds (fr+4*ds.length) 0 = fr+4*ds.length+ds.length := by simp [l2wbAPtr]
  have hL : ∀ i (h : i < D.length), l2weL^ds[i]'(by rw [hlen]; exact h) =
      (l2wAction.rows*l2wAction.inner)^D[i].depth := by
    intro i h; simp [hds,l2weL]
  have hsucc : ∀ i (h : i < D.length), l2wbAPtr l2weL ds (fr+4*ds.length) (i+1) =
      l2wbAPtr l2weL ds (fr+4*ds.length) i+(l2wAction.rows*l2wAction.inner)^D[i].depth := by
    intro i h
    rw [l2wbAPtr_succ _ _ _ _ (by rw [hlen]; exact h),hL i h]
  have hcnt : ∀ i (h : i < D.length), c.cnt i = l2weCnt D[i] := by
    intro i h; show l2wepNr D i*l2wepNc D i = _; rw [l2wepNr_eq D i h,l2wepNc_eq D i h]; rfl
  have F1 : ∀ j, fr+4*ds.length+ds.length ≤ l2wbAPtr l2weL ds (fr+4*ds.length) j := fun j => by
    rw [← hA0]; exact l2wbAPtr_mono _ _ _ (Nat.zero_le _)
  have FA : ∀ i j (h : i < D.length), i < j →
      l2wbAPtr l2weL ds (fr+4*ds.length) i+(l2wAction.rows*l2wAction.inner)^D[i].depth ≤
        l2wbAPtr l2weL ds (fr+4*ds.length) j := by
    intro i j h hij
    rw [← hsucc i h]; exact l2wbAPtr_mono _ _ _ hij
  have FR : ∀ i j (h : i < D.length), i < j → c.cur i+2*l2weCnt D[i] ≤ c.cur j := by
    intro i j h hij
    rw [← hcnt i h,← c.cur_succ i]; exact c.cur_mono hij
  have FE : ∀ j, c.E ≤ c.cur j := fun j => by rw [← hc0]; exact c.cur_mono (Nat.zero_le _)
  have hEfr := F1 ds.length
  rw [← hcE] at hEfr
  have hlow : ∀ z < fr, σ'.mem z = mem z := by
    intro z hz
    rw [hmem]; dsimp only
    rw [if_neg (by omega),l2wep_memP_mid c μA hct (Or.inr hz) (by omega),hkA z (Or.inl (by omega))]
  have hwid : l2weWid pars = l2wepW x.n := by unfold l2weWid h2WMax l2wepW; rw [hpn]
  have hwid' : l2weWid (foldedScratchOracleTask.pars x) = l2wepW x.n := hwid
  have hR8 : ∀ i < 8, σ'.mem (top+i) = ((([top+8,pr,bt,gh.lay,
      (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card,lt,fr,l2wepW x.n] : List ℕ).getD i 0 : ℕ) : ℤ) := by
    intro i hi
    rw [hmem]; dsimp only; rw [if_pos (by omega),Nat.add_sub_cancel_left]
  refine ⟨_,by simpa using (l2wepLib_get hInst).1,σ',t,live',top,top+8,?_,hExec,o1,by omega,
    by omega,?_,by simpa using hR8 0 (by norm_num),by simpa using hrec 0 (by norm_num),hlow,?_⟩
  · -- the clock
    have hT1 : ∑ j ∈ Finset.range ds.length, (1+l2wepTime (l2wepNr D j*l2wepNc D j)+7) =
        26*l2wEntries D+88*ds.length := by rw [l2wep_time_sum,hent]
    have hAT : l2wbAllocTime l2weL ds ≤ 103*((D.map l2wPanelWork).sum+1) := l2wep_alloc_time_le D
    have hLW := l2wep_len_le_work D
    have hWM := l2w_wMax_clock 1 pars
    have hWMe : h2WMax 1 pars = Nat.log 2 x.n+2 := by unfold h2WMax; rw [hpn]; ring
    have hPW : (D.map l2wPanelWork).sum ≤ h2Clock K₂ N₂ g₂ pars := by
      rcases hOut with ⟨-,hD⟩|⟨inst,hW',hG⟩
      · subst hD; simp
      · exact h₂ x hp hn source plan hW' D hPG hG
    have hEn : l2wEntries D ≤ h2Clock K₃ N₃ g₃ pars := by
      rcases hOut with ⟨-,hD⟩|⟨inst,hW',hG⟩
      · subst hD; simp [l2wEntries]
      · exact (l2w_entries_le_done hG).trans (h₃ x hp plan hPG)
    have hadd := l2wb_clock_add K₃ N₃ (2*1) 1 g₃ (h2WMax 1) pars
    have hcomb := l2wb_clock_combine 600 K₂ N₂ (K₃+2*1) (max N₃ 1) g₂
      (fun pars => g₃ pars+h2WMax 1 pars) pars
    have hlt : t ≤ l2wepTimeOf x.n ds (l2wepNr D) (l2wepNc D) := ht
    unfold l2wepTimeOf at hlt
    rw [hT1] at hlt
    simp only [log2Time] at hlt
    refine le_trans ?_ hcomb
    omega
  · show top+8 ≤ fr+polyBound sC kC pars
    omega
  -- the postcondition
  refine ⟨frontierL2Bd_laidTransport hLaid (fun z hz => hlow z (by omega)) hll,by omega,
    pr,bt,lt,fr,r,D,fun j => l2wbAPtr l2weL ds (fr+4*ds.length) j,fun j => (mem (bt+j)).toNat,
    fun j => c.cur j,fun j => c.cur j+c.cnt j,?_,?_,le_rfl,by omega,
    l2weKept_transport hKept0 (fun z hz => hlow z (by omega)) hll,⟨?_,by omega,by omega,?_,?_⟩,?_,?_,?_⟩
  · intro i hi
    simp only [List.length_cons,List.length_nil] at hi
    rw [hR8 i hi]
    interval_cases i <;> simp [hwid']
  · exact l2wep_span fun z h1 h2 => by
      have := hrec (z-top) (by omega)
      rwa [show top+(z-top) = z by omega] at this
  · intro j hj i hi
    simp only [List.length_cons,List.length_nil] at hi
    have hj' : j < c.t := by rw [hct,hlen]; exact hj
    have hrow := l2wep_memP_row c μA hct hj' hi
    rw [hcf] at hrow
    have hFj := F1 j
    rw [hmem]; dsimp only; rw [if_neg (by omega),hrow]
    interval_cases i <;> rfl
  · exact l2wep_span fun z h1 h2 => hspan z (Or.inl ⟨h1,by omega⟩)
  · intro j
    have hj := j.isLt
    simp only [Fin.getElem_fin]
    have a1 := F1 j
    have a2 := FA j ds.length hj (by omega)
    have a3 := FE j
    have a4 := FR j ds.length hj (by omega)
    have a5 := hcnt j hj
    rw [← hcE] at a2
    refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,?_,?_,?_⟩
    · have hs := (hAP j (by omega)).1
      have e : ((l2weL : ℤ))^(ds[j.val]'(by omega)) =
          ((l2wAction.rows : ℤ)*l2wAction.inner)^D[j.val].depth := by
        have := hL j hj; exact_mod_cast this
      exact l2wep_span fun z h1 h2 => l2wep_span_pt hs z h1 (by rw [e]; omega)
    · exact l2wep_span fun z h1 h2 => hspan z (Or.inr ⟨by omega,by omega⟩)
    · exact l2wep_span fun z h1 h2 => hspan z (Or.inr ⟨by omega,by omega⟩)
  · intro j hj
    obtain ⟨b,hb1,-,hb3,-⟩ := hBP j hj
    show σ'.mem (bt+j) = ((mem (bt+j)).toNat : ℤ)
    rw [hlow (bt+j) (by omega),hb1]; omega
  · intro i j
    have hi := i.isLt
    have hj := j.isLt
    simp only [Fin.getElem_fin]
    have ai1 := F1 i
    have ai2 := FA i ds.length hi (by omega)
    have ai3 := FE i
    have ai4 := FR i ds.length hi (by omega)
    have ai5 := hcnt i hi
    have aj1 := F1 j
    have aj2 := FA j ds.length hj (by omega)
    have aj3 := FE j
    have aj4 := FR j ds.length hj (by omega)
    have aj5 := hcnt j hj
    rw [← hcE] at ai2 aj2
    have hne : i ≠ j → i.val < j.val ∨ j.val < i.val := fun h => by
      have := Fin.val_ne_of_ne h; omega
    refine ⟨fun h => ?_,fun h => ?_,fun h => ?_,?_,?_,?_,?_,?_,?_⟩
    · rcases hne h with h'|h'
      · exact Or.inl (FA i j hi h')
      · exact Or.inr (FA j i hj h')
    · rcases hne h with h'|h'
      · have := FR i j hi h'; exact Or.inl (by omega)
      · have := FR j i hj h'; exact Or.inr (by omega)
    · rcases hne h with h'|h'
      · have := FR i j hi h'; exact Or.inl (by omega)
      · have := FR j i hj h'; exact Or.inr (by omega)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · rcases Nat.lt_trichotomy i.val j.val with h'|h'|h'
      · have := FR i j hi h'; exact Or.inl (by omega)
      · have e : i = j := Fin.ext h'
        subst e; exact Or.inl (by omega)
      · have := FR j i hj h'; exact Or.inr (by omega)
    · exact Or.inr (by omega)
    · exact Or.inr (by omega)
    · exact Or.inr (by omega)
  · intro j a ha
    have hj := j.isLt
    simp only [Fin.getElem_fin] at ha ⊢
    have a1 := F1 j
    have a2 := FA j ds.length hj (by omega)
    have a3 := FE ds.length
    rw [← hcE] at a2
    rw [hmem]; dsimp only
    rw [if_neg (by omega),l2wep_memP_mid c μA hct (Or.inl (by omega)) (by omega)]
    exact (hAP j (by omega)).2 a (by rw [hL j hj]; exact ha)

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 emit lists glue: the output of the body gives `L2WELists` (`l2wel_post`)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## Sums of the counts -/

/-- The count sum of the jobs from `a` on. -/
def l2welDS {Mm k : ℕ} (D : List (L2WJob Mm k)) (a : ℕ) : ℕ := ((D.drop a).map l2weCnt).sum

theorem l2welDS_succ {Mm k : ℕ} (D : List (L2WJob Mm k)) {j : ℕ} (hj : j < D.length) :
    l2welDS D j = l2weCnt D[j]+l2welDS D (j+1) := by
  unfold l2welDS
  rw [List.drop_eq_getElem_cons hj, List.map_cons, List.sum_cons]

theorem l2welDS_anti {Mm k : ℕ} (D : List (L2WJob Mm k)) {a b : ℕ} (h : a ≤ b) :
    l2welDS D b ≤ l2welDS D a := by
  induction D generalizing a b with
  | nil => simp [l2welDS]
  | cons J D ih =>
    unfold l2welDS
    rcases a with _ | a <;> rcases b with _ | b
    · exact le_rfl
    · simp only [List.drop_succ_cons, List.drop_zero, List.map_cons, List.sum_cons]
      have := ih (Nat.zero_le b)
      unfold l2welDS at this
      simp only [List.drop_zero] at this
      omega
    · omega
    · simp only [List.drop_succ_cons]
      exact ih (by omega)


theorem l2wel_getD_cnt {Mm k : ℕ} (D : List (L2WJob Mm k)) {j : ℕ} (hj : j < D.length) :
    (D.map l2weCnt).getD j 0 = l2weCnt D[j] := by
  simp [List.getD_eq_getElem?_getD, hj]

theorem l2wel_nr_eq {Mm k : ℕ} (D : List (L2WJob Mm k)) {j : ℕ} (hj : j < D.length) :
    l2welNr D j = D[j].rows.length := by
  simp [l2welNr, List.getD_eq_getElem?_getD, hj]

theorem l2wel_nc_eq {Mm k : ℕ} (D : List (L2WJob Mm k)) {j : ℕ} (hj : j < D.length) :
    l2welNc D j = D[j].cols.length := by
  simp [l2welNc, List.getD_eq_getElem?_getD, hj]

theorem l2weAAt_transport {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {D : List (L2WJob (mid x hp) (outer x hp))}
    {mem mem' : ℕ → ℤ} {aPtr : ℕ → ℕ} {top : ℕ}
    (h : L2WEAAt x hp hn source plan D mem aPtr)
    (hb : ∀ j : Fin D.length, aPtr j+(l2wAction.rows*l2wAction.inner)^D[j].depth ≤ top)
    (hSame : ∀ z < top, mem' z = mem z) : L2WEAAt x hp hn source plan D mem' aPtr := by
  rcases h with h0 | ⟨inst,hW,hG,h⟩
  · exact Or.inl h0
  · refine Or.inr ⟨inst,hW,hG,fun j a ha c hc => ?_⟩
    have hlt : a*l2wAction.inner^D[j].depth+c < (l2wAction.rows*l2wAction.inner)^D[j].depth := by
      rw [mul_pow]
      have : a*l2wAction.inner^D[j].depth+c < (a+1)*l2wAction.inner^D[j].depth := by nlinarith
      exact this.trans_le (Nat.mul_le_mul_right _ ha)
    rw [hSame _ (by have := hb j; omega)]
    exact h j a ha c hc

theorem l2wel_post_done : stub_pi% @l2wel_post.stmt := by
  intro ps lim x _ hp hn source plan gh mem live r fr pr bt lt src r₀ D aPtr bPtr reqPtr offPtr hP c E
    hr hfr hpr hlay hsrc hD hw hid σ' live' hOut
  obtain ⟨hLaid,hlay11,hSeg,hspan8,hr8,hr0,hKept,hAlloc,hBPtr,hApart,hAAt⟩ := hP
  obtain ⟨o1,o2,o3,o4,o5,oJ⟩ := hOut
  subst hr hfr hpr hsrc hD
  obtain ⟨hA1,hA2,hA3,hA4,hA5⟩ := hAlloc
  have hG : c.fr ≤ c.src2 := by unfold L2welCfg.src2 L2welCfg.G; omega
  have hL : c.src2+4*c.t ≤ c.L := le_rfl
  have hlow : ∀ z < c.fr, σ'.mem z = mem z := o4
  have hsig : c.sigma = l2welDS c.D 0 := by simp [L2welCfg.sigma,l2welDS]
  have hLs : c.L ≤ c.L+2*c.sigma := by omega
  have hcnt : ∀ j (hj : j < c.D.length), c.nrF j*c.ncF j = l2weCnt c.D[j] := by
    intro j hj
    unfold L2welCfg.nrF L2welCfg.ncF l2weCnt
    rw [l2wel_nr_eq _ hj,l2wel_nc_eq _ hj]
  have hreq : ∀ j, c.reqPtr j = c.L+2*l2welDS c.D (j+1) := fun j => rfl
  have hoff : ∀ j (hj : j < c.D.length), c.offPtr j = c.reqPtr j+l2weCnt c.D[j] := by
    intro j hj
    unfold L2welCfg.offPtr
    rw [l2wel_getD_cnt _ hj]
  have hreqLo : ∀ j, c.L ≤ c.reqPtr j := fun j => by rw [hreq]; omega
  -- ordering of the lists: `i < j` puts `j` below `i`
  have hord : ∀ i j (hi : i < c.D.length) (hj : j < c.D.length), i < j →
      c.offPtr j+l2weCnt c.D[j] ≤ c.reqPtr i := by
    intro i j hi hj hij
    rw [hoff j hj,hreq,hreq]
    have h1 := l2welDS_succ c.D hj
    have h2 := l2welDS_anti c.D (show i+1 ≤ j by omega)
    omega
  have hend : ∀ j (hj : j < c.D.length), c.offPtr j+l2weCnt c.D[j] ≤ c.L+2*c.sigma := by
    intro j hj
    rw [hoff j hj,hreq,hsig]
    have h1 := l2welDS_succ c.D hj
    have h2 := l2welDS_anti c.D (Nat.zero_le j)
    omega
  have ht : c.t = c.D.length := rfl
  have hbt : ∀ j (hj : j < c.D.length), bt+j < r₀ := by
    intro j hj
    obtain ⟨-,-,-,hPan,-⟩ := hKept
    rcases hPan with ⟨-,hD0⟩ | ⟨-,-,-,hb,-⟩
    · rw [hD0] at hj; simp at hj
    · omega
  have e2 := hSeg 2 (by simp)
  have e4 := hSeg 4 (by simp)
  have e5 := hSeg 5 (by simp)
  simp only [List.getElem_cons_succ,List.getElem_cons_zero] at e2 e4 e5
  refine ⟨frontierL2Bd_laidTransport hLaid (fun z hz => hlow z (by omega)) o5,by omega,
    c.pr,bt,lt,c.src2,r₀,c.D,aPtr,bPtr,c.reqPtr,c.offPtr,?seg,o3,by omega,by omega,
    l2weKept_transport hKept (fun z hz => hlow z (by omega)) o5,
    ⟨?a1,by omega,by omega,?a4,?a5⟩,?bptr,?apart,
    l2weAAt_transport hAAt (top := c.fr) (fun j => by have := (hA5 j).2.1; omega) hlow,?lists⟩
  case seg =>
    intro i hi
    simp only [List.length_cons,List.length_nil] at hi
    have g0 := o2 0 (by simp)
    have g1 := o2 1 (by simp)
    have g2 := o2 2 (by simp)
    have g3 := o2 3 (by simp)
    have g4 := o2 4 (by simp)
    have g5 := o2 5 (by simp)
    have g6 := o2 6 (by simp)
    have g7 := o2 7 (by simp)
    simp only [List.getElem_cons_succ,List.getElem_cons_zero] at g0 g1 g2 g3 g4 g5 g6 g7
    interval_cases i
    · simpa using g0
    · simpa [hlay] using g1
    · simpa [hlay,e2] using g2
    · simpa [hlay] using g3
    · simpa [hlay,e4] using g4
    · simpa [hlay,e5] using g5
    · simpa using g6
    · simpa [hw] using g7
  case a1 =>
    intro j hj
    have hj' : j < c.t := hj
    have g := (oJ j hj').1
    have h0 := hA1 j hj
    intro i hi
    simp only [List.length_cons,List.length_nil] at hi
    have g0 := g 0 (by simp); have g1 := g 1 (by simp); have g2 := g 2 (by simp); have g3 := g 3 (by simp)
    have k0 := h0 0 (by simp); have k1 := h0 1 (by simp)
    simp only [List.getElem_cons_succ,List.getElem_cons_zero] at g0 g1 g2 g3 k0 k1
    interval_cases i
    · simp only [List.getElem_cons_zero]; rw [g0]; simpa using k0
    · simp only [List.getElem_cons_succ,List.getElem_cons_zero]; rw [g1]; simpa using k1
    · simpa using g2
    · simpa using g3
  case a4 =>
    refine l2wep_span fun z h1 h2 => ?_
    have hj : (z-c.src2)/4 < c.D.length := by omega
    have := l2wep_span_pt (oJ _ hj).2.1 z (by push_cast; omega) (by push_cast; omega)
    simpa using this
  case a5 =>
    intro j
    have hj := j.isLt
    have hj' : (j : ℕ) < c.t := hj
    obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9⟩ := hA5 j
    obtain ⟨-,-,s1,s2,-⟩ := oJ j hj'
    have hc := hcnt j hj
    have hr1 := hreqLo j
    have hr2 := hend j hj
    have hr3 := hoff j hj
    simp only [Fin.getElem_fin] at *
    refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,
      fun i h0 h1 => o5 (b7 i h0 h1),?_,?_⟩
    · have hcz : ((c.nrF j : ℤ)*(c.ncF j : ℤ)) = (l2weCnt c.D[(j : ℕ)] : ℤ) := by exact_mod_cast hc
      rw [hcz] at s1; exact s1
    · have hcz : ((c.nrF j : ℤ)*(c.ncF j : ℤ)) = (l2weCnt c.D[(j : ℕ)] : ℤ) := by exact_mod_cast hc
      rw [hcz] at s2; exact s2
  case bptr =>
    intro j hj
    rw [hlow (bt+j) (by have := hbt j hj; omega)]
    exact hBPtr j hj
  case apart =>
    intro i j
    have hi := i.isLt
    have hj := j.isLt
    have bi := (hA5 i).2.1
    have bj := (hA5 j).2.1
    have oi := hoff i hi
    have oj := hoff j hj
    have ri := hreqLo i
    have rj := hreqLo j
    obtain ⟨p1,-⟩ := hApart i j
    simp only [Fin.getElem_fin] at *
    have hij : (i : ℕ) < j ∨ (i : ℕ) = j ∨ (j : ℕ) < i := by omega
    refine ⟨p1,fun hne => ?_,fun hne => ?_,Or.inl (by omega),Or.inl (by omega),?_,
      Or.inl (by omega),Or.inr (by omega),Or.inr (by omega)⟩
    · rcases hij with h | h | h
      · right; have := hord i j hi hj h; omega
      · exact absurd (Fin.ext h) hne
      · left; have := hord j i hj hi h; omega
    · rcases hij with h | h | h
      · right; have := hord i j hi hj h; omega
      · exact absurd (Fin.ext h) hne
      · left; have := hord j i hj hi h; omega
    · rcases hij with h | h | h
      · right; have := hord i j hi hj h; omega
      · left; have e : i = j := Fin.ext h; subst e; omega
      · left; have := hord j i hj hi h; omega
  case lists =>
    intro j i hi
    have hj := j.isLt
    have hj' : (j : ℕ) < c.t := hj
    have hc := hcnt j hj
    obtain ⟨-,-,-,-,h⟩ := oJ j hj'
    obtain ⟨q1,q2⟩ := h i (by rw [hc]; simpa using hi)
    obtain ⟨u1,u2⟩ := hid j hj i (by simpa using hi)
    simp only [Fin.getElem_fin] at *
    exact ⟨q1.trans u1,q2.trans u2⟩

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 emit lists glue: the identities `reqF = l2weReq`, `offF = l2weOff`
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem l2wel_work_shift (st d : ℕ) :
    (l2weArena st d).outputWork = st+(l2weArena 0 d).outputWork := by
  simp only [SelectorTileArena.outputWork,SelectorTileArena.products,SelectorTileArena.rightWork,
    SelectorTileArena.leftWork,SelectorTileArena.rightInput,SelectorTileArena.leftInput,
    SelectorTileArena.metadata,SelectorTileMetadataLayout.limit,SelectorTileArena.outCoef,
    SelectorTileArena.rightCoef,SelectorTileArena.leftCoef,l2weArena,SelectorTileArena.outWidth,
    SelectorTileArena.leftWidth,SelectorTileArena.rightWidth]
  omega

theorem l2wel_ids {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {plan : Plan x hp}
    {D : List (L2WJob (mid x hp) (outer x hp))}
    (c : L2welCfg (mid x hp) (outer x hp)) (E : L2welData)
    (hD : c.D = D) (hw : c.w = l2weWid (foldedScratchOracleTask.pars x))
    (hP0 : c.P0 = l2weBank (l2Packed x hp plan) D+outer x hp*l2Packed x hp plan) (hn : c.n = x.n) (hruns : c.runs = runs x hp) (hS : c.S = l2weS1 x hp plan)
    (hslab : c.slab = slabWidth x hp) (hcop : c.copies = l2Copies x hp plan)
    (hpre : ∀ q, E.pre q = l2wePre x hp plan q) (hact : ∀ q, E.act q = l2Active x hp plan q)
    (hrow : ∀ j (hj : j < D.length), ∀ a (ha : a < D[j].rows.length), E.rowv j a = D[j].rows[a])
    (hcol : ∀ j (hj : j < D.length), ∀ b (hb : b < D[j].cols.length),
      (E.c0 j b,E.c1 j b,E.c2 j b) = D[j].cols[b])
    (hrun : ∀ j (hj : j < D.length), E.run j = D[j].grp.run)
    (hside : ∀ j (hj : j < D.length), E.side j = if D[j].grp.side then 1 else 0)
    (hc1lt : ∀ j (hj : j < D.length), ∀ b (hb : b < D[j].cols.length), D[j].cols[b].2.1 < l2Copies x hp plan)
    (hrl : ∀ j (hj : j < D.length), D[j].rows.length ≤ l2wAction.rows^D[j].depth)
    (hcl : ∀ j (hj : j < D.length), D[j].cols.length ≤ l2wAction.cols^D[j].depth) :
    L2welIds x hp plan c E D := by
  subst hD
  intro j hj e he
  have hnr := l2wel_nr_eq c.D hj
  have hnc := l2wel_nc_eq c.D hj
  have hcpos : 0 < c.D[j].cols.length := by
    unfold l2weCnt at he
    rcases Nat.eq_zero_or_pos c.D[j].cols.length with h | h
    · rw [h] at he; simp at he
    · exact h
  have hrpos : 0 < c.D[j].rows.length := by
    unfold l2weCnt at he
    rcases Nat.eq_zero_or_pos c.D[j].rows.length with h | h
    · rw [h] at he; simp at he
    · exact h
  have ha : e/c.D[j].cols.length < c.D[j].rows.length := by
    unfold l2weCnt at he
    exact (Nat.div_lt_iff_lt_mul hcpos).mpr he
  have hb : e%c.D[j].cols.length < c.D[j].cols.length := Nat.mod_lt _ hcpos
  have ncF : c.ncF j = c.D[j].cols.length := hnc
  have hcb := hcol j hj _ hb
  have e0 : E.c0 j (e%c.D[j].cols.length) = (c.D[j].cols[e%c.D[j].cols.length]).1 := by
    rw [← hcb]
  have e1 : E.c1 j (e%c.D[j].cols.length) = (c.D[j].cols[e%c.D[j].cols.length]).2.1 := by
    rw [← hcb]
  have e2 : E.c2 j (e%c.D[j].cols.length) = (c.D[j].cols[e%c.D[j].cols.length]).2.2 := by
    rw [← hcb]
  constructor
  · -- the request
    unfold L2welCfg.reqF L2wejCfg.reqV L2wejCfg.Q L2welCfg.jcfg
    simp only [ncF]
    rw [hrow j hj _ ha,e0,e1,e2,hrun j hj,hside j hj,hpre,hact,hS,hn,hruns]
    unfold l2weReq l2wReqOf
    simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ha,List.getElem?_eq_getElem hb,
      Option.getD_some]
    rw [l2we_target_eq _ _ (hc1lt j hj _ hb)]
    cases hs : c.D[j].grp.side <;> simp [hs]
  · -- the offset
    obtain ⟨hR,hC,-⟩ := l2we_RC
    have hrl' := hrl j hj
    have hcl' := hcl j hj
    unfold L2welCfg.offF L2wejCfg.offV L2welCfg.jcfg
    simp only [ncF]
    unfold l2weOff
    simp only []
    rw [l2we_idx_eq l2wAction.rows l2wAction.cols _ _ _ (by exact hR) (by exact hC)
      (lt_of_lt_of_le ha hrl') (lt_of_lt_of_le hb hcl')]
    unfold L2welCfg.obF L2welCfg.stF L2welCfg.accF L2welCfg.depF l2weSt l2weP l2weRel
    rw [hP0,hw]
    have hd : (c.D.map (·.depth)).getD j 0 = c.D[j].depth := by
      simp [List.getD_eq_getElem?_getD,hj]
    have hcnt : c.nrF j*c.ncF j = l2weCnt c.D[j] := by
      unfold l2weCnt L2welCfg.nrF L2welCfg.ncF; rw [hnr,hnc]
    rw [hd,hcnt]
    unfold l2weRw l2weCl
    norm_cast
    have hs := l2wel_work_shift (l2weBank (l2Packed x hp plan) c.D+outer x hp*l2Packed x hp plan+
      (List.map (l2weBlk (l2weWid (foldedScratchOracleTask.pars x))) (List.drop (j+1) c.D)).sum+
      l2weCnt c.D[j]+6+l2weBits (l2weWid (foldedScratchOracleTask.pars x)) c.D[j].depth) c.D[j].depth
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
# L2 index stage, jobs: the items read from the bucket and class tables satisfy `L2WIGrid`

The jobs body walks `rem ≤ M/2`, rounds `τ = start+k·(opp+2·side) < 4k`, bucket `b < nb`, `run < runs`
and emits an item when the class list of `(side, opp, rem)` is nonempty. The rows
of the item are the slice `π[off b, off (b+1))` of the bucket permutation. `l2wjItems` is this
list as a function of the memory; `l2wjItems_grid` proves `L2WIGrid` from `L2WBucketsAt` and
`L2WColsAt`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! ## The items as a function of the memory -/

/-- A memory word as a natural number. -/
def l2wjW (mem : ℕ → ℤ) (z : ℕ) : ℕ := (mem z).toNat

/-- The side of round `τ = start+k·u` (`u = opp+2·side`). -/
def l2wjSideOf (k τ : ℕ) : Bool := decide (2 ≤ τ/k)

/-- The opposite axis of round `τ`. -/
def l2wjOppOf (k τ : ℕ) : Bool := decide (τ/k%2 = 1)

/-- The rows of bucket `b` of round `τ`: `π[off b, off (b+1))` (header `[πp, nb, op]` at `bt+3τ`). -/
def l2wjRows (mem : ℕ → ℤ) (bt τ b : ℕ) : List ℕ :=
  (List.range (l2wjW mem (l2wjW mem (bt+3*τ+2)+(b+1)) - l2wjW mem (l2wjW mem (bt+3*τ+2)+b))).map
    fun i => l2wjW mem (l2wjW mem (bt+3*τ)+(l2wjW mem (l2wjW mem (bt+3*τ+2)+b)+i))

/-- The length of the class list `(u, rem)`: the word `ct+2κ+1`, `κ = rem+(Mh+1)·u`. -/
def l2wjClen (mem : ℕ → ℤ) (ct Mh rem u : ℕ) : ℕ :=
  l2wjW mem (ct+2*(rem+(Mh+1)*u)+1)

/-- The items of `(rem, τ)`: none if the class list is empty, else bucket by bucket, run by run. -/
def l2wjItemsAt (mem : ℕ → ℤ) (bt ct k runs Mh rem τ : ℕ) : List L2WIItem :=
  if l2wjClen mem ct Mh rem (τ/k) = 0 then [] else
    (List.range (l2wjW mem (bt+3*τ+1))).flatMap fun b =>
      (List.range runs).map fun run =>
        ⟨l2wjSideOf k τ,l2wjOppOf k τ,τ%k,run,rem,l2wjRows mem bt τ b⟩

/-- All items: `rem ≤ Mh`, then `τ < 4k`. -/
def l2wjItems (mem : ℕ → ℤ) (bt ct k runs Mh : ℕ) : List L2WIItem :=
  (List.range (Mh+1)).flatMap fun rem => (List.range (4*k)).flatMap fun τ =>
    l2wjItemsAt mem bt ct k runs Mh rem τ

/-! ## Decoding the rounds -/

theorem l2wj_tau_enc {k τ : ℕ} (hτ : τ < 4*k) :
    l2wTau k (l2wjSideOf k τ) (l2wjOppOf k τ) (τ%k) = τ ∧
      (if l2wjOppOf k τ then 1 else 0)+2*(if l2wjSideOf k τ then 1 else 0) = τ/k := by
  have hk : 0 < k := by omega
  have hu : τ/k < 4 := (Nat.div_lt_iff_lt_mul hk).mpr (by omega)
  have e : (if l2wjOppOf k τ then 1 else 0)+2*(if l2wjSideOf k τ then 1 else 0) = τ/k := by
    unfold l2wjOppOf l2wjSideOf
    interval_cases (τ/k) <;> simp
  refine ⟨?_,e⟩
  unfold l2wTau
  rw [e]
  exact Nat.mod_add_div τ k

theorem l2wj_tau_dec {k : ℕ} (side opp : Bool) {start : ℕ} (hs : start < k) :
    l2wTau k side opp start < 4*k ∧
      l2wTau k side opp start/k = (if opp then 1 else 0)+2*(if side then 1 else 0) ∧
      l2wTau k side opp start%k = start ∧ l2wjSideOf k (l2wTau k side opp start) = side ∧
      l2wjOppOf k (l2wTau k side opp start) = opp := by
  have hk : 0 < k := by omega
  have hd : l2wTau k side opp start/k = (if opp then 1 else 0)+2*(if side then 1 else 0) := by
    unfold l2wTau
    rw [Nat.add_mul_div_left _ _ hk,Nat.div_eq_of_lt hs,zero_add]
  refine ⟨?_,hd,?_,?_,?_⟩
  · unfold l2wTau
    have : (if opp then 1 else 0)+2*(if side then 1 else 0) ≤ 3 := by
      cases side <;> cases opp <;> simp
    nlinarith
  · unfold l2wTau
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hs]
  · unfold l2wjSideOf; rw [hd]; cases side <;> cases opp <;> simp
  · unfold l2wjOppOf; rw [hd]; cases side <;> cases opp <;> simp

/-! ## Pure facts of the buckets -/

section Pure

variable {N nb : ℕ} {π off : ℕ → ℕ}

theorem l2wj_off_mono (oinc : ∀ b < nb, off b < off (b+1)) {b b' : ℕ} (h : b ≤ b')
    (h' : b' ≤ nb) : off b ≤ off b' := by
  induction b' with
  | zero => obtain rfl : b = 0 := by omega
            exact le_rfl
  | succ b' ih =>
    rcases Nat.lt_or_ge b (b'+1) with hb|hb
    · exact (ih (by omega) (by omega)).trans (oinc b' (by omega)).le
    · obtain rfl : b = b'+1 := by omega
      exact le_rfl

theorem l2wj_bucket_of (o0 : off 0 = 0) (oN : off nb = N)
    (oinc : ∀ b < nb, off b < off (b+1)) {i : ℕ} (hi : i < N) :
    ∃ b < nb, off b ≤ i ∧ i < off (b+1) := by
  have hex : ∃ b, b < nb ∧ i < off (b+1) := by
    have hnb : 0 < nb := by
      rcases Nat.eq_zero_or_pos nb with h|h
      · subst h; omega
      · exact h
    exact ⟨nb-1,by omega,by rw [show nb-1+1 = nb by omega,oN]; exact hi⟩
  classical
  set b := Nat.find hex with hb
  obtain ⟨h1,h2⟩ := Nat.find_spec hex
  refine ⟨b,h1,?_,h2⟩
  rcases Nat.eq_zero_or_pos b with h0|h0
  · rw [h0,o0]; exact Nat.zero_le _
  · have := Nat.find_min hex (show b-1 < b by omega)
    simp only [not_and,not_lt] at this
    have e := this (by omega)
    rwa [show b-1+1 = b by omega] at e

theorem l2wj_surj (hπ : ∀ i < N, π i < N) (hinj : ∀ i < N, ∀ j < N, π i = π j → i = j)
    {q : ℕ} (hq : q < N) : ∃ i < N, π i = q := by
  classical
  have hsub : (Finset.range N).image π ⊆ Finset.range N := by
    intro y hy
    simp only [Finset.mem_image,Finset.mem_range] at hy
    obtain ⟨i,hi,rfl⟩ := hy
    exact Finset.mem_range.mpr (hπ i hi)
  have hcard : (Finset.range N).card ≤ ((Finset.range N).image π).card := by
    rw [Finset.card_image_of_injOn]
    intro i hi j hj h
    exact hinj i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) h
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have : q ∈ (Finset.range N).image π := by rw [heq]; exact Finset.mem_range.mpr hq
  simp only [Finset.mem_image,Finset.mem_range] at this
  exact this

/-- The slice of bucket `b`. -/
def l2wjSlice (π off : ℕ → ℕ) (b : ℕ) : List ℕ :=
  (List.range (off (b+1)-off b)).map fun i => π (off b+i)

theorem l2wjSlice_ne_nil (oinc : ∀ b < nb, off b < off (b+1)) {b : ℕ} (hb : b < nb) :
    l2wjSlice π off b ≠ [] := by
  have := oinc b hb
  simp only [l2wjSlice,ne_eq,List.map_eq_nil_iff,List.range_eq_nil]; omega

theorem l2wjSlice_head (oinc : ∀ b < nb, off b < off (b+1)) {b : ℕ} (hb : b < nb) :
    (l2wjSlice π off b).headD 0 = π (off b) := by
  have := oinc b hb
  obtain ⟨m,hm⟩ : ∃ m, off (b+1)-off b = m+1 := ⟨off (b+1)-off b-1,by omega⟩
  simp [l2wjSlice,hm,List.range_succ_eq_map]

theorem l2wjSlice_nodup (oN : off nb = N) (oinc : ∀ b < nb, off b < off (b+1))
    (hinj : ∀ i < N, ∀ j < N, π i = π j → i = j) {b : ℕ} (hb : b < nb) :
    (l2wjSlice π off b).Nodup := by
  have hle := l2wj_off_mono oinc (show b+1 ≤ nb by omega) le_rfl
  rw [oN] at hle
  refine List.Nodup.map_on ?_ List.nodup_range
  intro i hi j hj h
  simp only [List.mem_range] at hi hj
  have := hinj _ (by omega) _ (by omega) h
  omega

variable {S : Type*}

theorem l2wjSlice_mem (sig : ℕ → S) (hπ : ∀ i < N, π i < N)
    (hinj : ∀ i < N, ∀ j < N, π i = π j → i = j) (o0 : off 0 = 0) (oN : off nb = N)
    (oinc : ∀ b < nb, off b < off (b+1))
    (oc : ∀ b < nb, ∀ i, off b ≤ i → i < off (b+1) → sig (π i) = sig (π (off b)))
    (od : ∀ b < nb, ∀ b' < nb, b ≠ b' → sig (π (off b)) ≠ sig (π (off b')))
    {b : ℕ} (hb : b < nb) (q : ℕ) :
    q ∈ l2wjSlice π off b ↔ q < N ∧ sig q = sig (π (off b)) := by
  have hle := l2wj_off_mono oinc (show b+1 ≤ nb by omega) le_rfl
  rw [oN] at hle
  constructor
  · intro h
    simp only [l2wjSlice,List.mem_map,List.mem_range] at h
    obtain ⟨i,hi,rfl⟩ := h
    exact ⟨hπ _ (by omega),oc b hb _ (by omega) (by omega)⟩
  · rintro ⟨hq,hs⟩
    obtain ⟨i,hi,rfl⟩ := l2wj_surj hπ hinj hq
    obtain ⟨b',hb',h1,h2⟩ := l2wj_bucket_of o0 oN oinc hi
    have e := oc b' hb' i h1 h2
    have hbb : b' = b := by
      by_contra hne
      exact od b' hb' b hb hne (e.symm.trans hs)
    subst hbb
    simp only [l2wjSlice,List.mem_map,List.mem_range]
    exact ⟨i-off b',by omega,by rw [show off b'+(i-off b') = i by omega]⟩

end Pure

/-! ## A tagged `flatMap` is duplicate-free -/

theorem l2wj_nodup_flatMap {α β γ : Type*} {l : List α} {f : α → List β} (tag : β → γ) (t : α → γ)
    (hl : l.Nodup) (hf : ∀ a ∈ l, (f a).Nodup) (ht : ∀ a ∈ l, ∀ y ∈ f a, tag y = t a)
    (hinj : ∀ a ∈ l, ∀ a' ∈ l, t a = t a' → a = a') : (l.flatMap f).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨hf,?_⟩
  refine (List.Pairwise.imp_of_mem ?_ (List.nodup_iff_pairwise_ne.mp hl))
  intro a a' ha ha' hne y hy hy'
  exact hne (hinj a ha a' ha' ((ht a ha y hy).symm.trans (ht a' ha' y hy')))

/-! ## The grid -/

section Grid

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
  {plan : Plan x hp}

theorem l2wColsOf_rem_le {side opp : Bool} {rem : ℕ} (h : l2wColsOf x hp plan side opp rem ≠ []) :
    rem ≤ mid x hp/2 := by
  obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil _ h
  simp only [l2wColsOf,List.mem_flatMap,List.mem_filter,List.mem_range,Bool.and_eq_true,
    beq_iff_eq] at hy
  obtain ⟨-,-,c,⟨-,-,hc⟩,-⟩ := hy
  rw [← hc]
  unfold l2wRemOf
  split_ifs <;> omega

/-- The bucket data of round `τ` read through the memory. -/
theorem l2wj_bucket {mem : ℕ → ℤ} {live : Set ℤ} {bt top : ℕ}
    (hB : L2WBucketsAt x hp hn source mem live bt top) {τ : ℕ} (hτ : τ < 4*outer x hp) :
    ∃ (nb : ℕ) (π off : ℕ → ℕ),
      l2wjW mem (bt+3*τ+1) = nb ∧
      (∀ b < nb, l2wjRows mem bt τ b = l2wjSlice π off b) ∧
      (∀ i < x.n*x.n, π i < x.n*x.n) ∧
      (∀ i < x.n*x.n, ∀ j < x.n*x.n, π i = π j → i = j) ∧
      off 0 = 0 ∧ off nb = x.n*x.n ∧ (∀ b < nb, off b < off (b+1)) ∧
      (∀ b < nb, ∀ i, off b ≤ i → i < off (b+1) →
        l2wPairSig x hp hn source (π i) (l2wjSideOf (outer x hp) τ) (l2wjOppOf (outer x hp) τ)
            (τ%outer x hp) =
          l2wPairSig x hp hn source (π (off b)) (l2wjSideOf (outer x hp) τ)
            (l2wjOppOf (outer x hp) τ) (τ%outer x hp)) ∧
      (∀ b < nb, ∀ b' < nb, b ≠ b' →
        l2wPairSig x hp hn source (π (off b)) (l2wjSideOf (outer x hp) τ) (l2wjOppOf (outer x hp) τ)
            (τ%outer x hp) ≠
          l2wPairSig x hp hn source (π (off b')) (l2wjSideOf (outer x hp) τ)
            (l2wjOppOf (outer x hp) τ) (τ%outer x hp)) := by
  obtain ⟨-,-,hB⟩ := hB
  have hk : 0 < outer x hp := by omega
  obtain ⟨πp,nb,op,π,off,hseg,hπ,hinj,hoff,o0,oN,oinc,oc,od,-⟩ :=
    hB (l2wjSideOf (outer x hp) τ) (l2wjOppOf (outer x hp) τ) (τ%outer x hp) (Nat.mod_lt _ hk)
  rw [(l2wj_tau_enc hτ).1] at hseg
  have s0 : mem (bt+3*τ) = πp := by simpa using hseg 0 (by simp)
  have s1 : mem (bt+3*τ+1) = nb := by simpa using hseg 1 (by simp)
  have s2 : mem (bt+3*τ+2) = op := by simpa using hseg 2 (by simp)
  have hle : ∀ b ≤ nb, off b ≤ x.n*x.n := fun b hb => by
    rw [← oN]; exact l2wj_off_mono oinc hb le_rfl
  refine ⟨nb,π,off,by simp [l2wjW,s1],fun b hb => ?_,fun i hi => (hπ i hi).2,hinj,o0,oN,oinc,
    oc,od⟩
  have hb1 := hle (b+1) (by omega)
  have ob : l2wjW mem (op+b) = off b := by simp [l2wjW,hoff b (by omega)]
  have ob1 : l2wjW mem (op+(b+1)) = off (b+1) := by simp [l2wjW,hoff (b+1) (by omega)]
  have e2 : l2wjW mem (bt+3*τ+2) = op := by simp [l2wjW,s2]
  have e0 : l2wjW mem (bt+3*τ) = πp := by simp [l2wjW,s0]
  unfold l2wjRows l2wjSlice
  rw [e2,e0,ob,ob1]
  refine List.map_congr_left fun i hi => ?_
  simp only [List.mem_range] at hi
  have := oinc b hb
  simp [l2wjW,(hπ (off b+i) (by omega)).1]

/-- The class lengths read through the memory. -/
theorem l2wj_clen {mem : ℕ → ℤ} {live : Set ℤ} {ct top : ℕ}
    (hC : L2WColsAt x hp plan mem live ct top) {τ : ℕ} (hτ : τ < 4*outer x hp) {rem : ℕ}
    (hr : rem ≤ mid x hp/2) :
    l2wjClen mem ct (mid x hp/2) rem (τ/outer x hp) =
      (l2wColsOf x hp plan (l2wjSideOf (outer x hp) τ) (l2wjOppOf (outer x hp) τ) rem).length := by
  obtain ⟨-,-,hC⟩ := hC
  obtain ⟨cp,hseg,-⟩ := hC (l2wjSideOf (outer x hp) τ) (l2wjOppOf (outer x hp) τ) rem hr
  have := hseg 1 (by simp)
  simp only [l2wjClen,l2wjW]
  simp only [l2wKappa,(l2wj_tau_enc hτ).2] at this
  rw [this]; simp

theorem l2wjItems_mem {mem : ℕ → ℤ} {bt ct k runs Mh : ℕ} {it : L2WIItem} :
    it ∈ l2wjItems mem bt ct k runs Mh ↔
      ∃ (rem τ b run : ℕ), rem ≤ Mh ∧ τ < 4*k ∧ l2wjClen mem ct Mh rem (τ/k) ≠ 0 ∧
        b < l2wjW mem (bt+3*τ+1) ∧ run < runs ∧
        it = ⟨l2wjSideOf k τ,l2wjOppOf k τ,τ%k,run,rem,l2wjRows mem bt τ b⟩ := by
  simp only [l2wjItems,l2wjItemsAt,List.mem_flatMap,List.mem_range]
  constructor
  · rintro ⟨rem,hrem,τ,hτ,h⟩
    split_ifs at h with hc
    · simp at h
    · simp only [List.mem_flatMap,List.mem_map,List.mem_range] at h
      obtain ⟨b,hb,run,hrun,rfl⟩ := h
      exact ⟨rem,τ,b,run,by omega,hτ,hc,hb,hrun,rfl⟩
  · rintro ⟨rem,τ,b,run,hrem,hτ,hc,hb,hrun,rfl⟩
    refine ⟨rem,by omega,τ,hτ,?_⟩
    rw [if_neg hc]
    simp only [List.mem_flatMap,List.mem_map,List.mem_range]
    exact ⟨b,hb,run,hrun,rfl⟩

set_option maxHeartbeats 4000000 in
/-- The items of the jobs body form a grid. -/
theorem l2wjItems_grid {mem : ℕ → ℤ} {live : Set ℤ} {bt ct top : ℕ}
    (hB : L2WBucketsAt x hp hn source mem live bt top) (hC : L2WColsAt x hp plan mem live ct top) :
    L2WIGrid x hp hn source plan
      (l2wjItems mem bt ct (outer x hp) (runs x hp) (mid x hp/2)) := by
  set k := outer x hp
  refine ⟨fun it hit => ?_,?_,?_⟩
  · -- one item
    obtain ⟨rem,τ,b,run,hrem,hτ,hc,hb,hrun,rfl⟩ := l2wjItems_mem.mp hit
    obtain ⟨nb,π,off,hnb,hrows,hπ,hinj,o0,oN,oinc,oc,od⟩ :=
      l2wj_bucket (hn := hn) (source := source) hB hτ
    rw [hnb] at hb
    rw [l2wj_clen hC hτ hrem] at hc
    rw [hrows b hb]
    refine ⟨Nat.mod_lt _ (by omega),hrun,l2wjSlice_ne_nil oinc hb,
      l2wjSlice_nodup oN oinc hinj hb,fun h => hc (by rw [h]; rfl),fun q => ?_⟩
    rw [l2wjSlice_head oinc hb]
    exact l2wjSlice_mem (fun q => l2wPairSig x hp hn source q (l2wjSideOf k τ) (l2wjOppOf k τ)
      (τ%k)) hπ hinj o0 oN oinc oc od hb q
  · -- distinct identities
    unfold l2wjItems
    rw [List.map_flatMap]
    refine l2wj_nodup_flatMap (fun y => y.2.2.2.2.1) id List.nodup_range ?_ ?_
      (fun a _ a' _ h => h)
    rotate_left
    · intro rem _ y hy
      obtain ⟨it,hit,rfl⟩ := List.mem_map.mp hy
      simp only [List.mem_flatMap,List.mem_range] at hit
      obtain ⟨τ,-,hit⟩ := hit
      unfold l2wjItemsAt at hit
      split_ifs at hit
      · simp at hit
      · simp only [List.mem_flatMap,List.mem_map,List.mem_range] at hit
        obtain ⟨_,_,_,_,rfl⟩ := hit
        rfl
    intro rem hrem
    rw [List.map_flatMap]
    refine l2wj_nodup_flatMap (fun y => (y.1,y.2.1,y.2.2.1))
      (fun τ => (l2wjSideOf k τ,l2wjOppOf k τ,τ%k)) List.nodup_range ?_ ?_ ?_
    rotate_left
    · intro τ _ y hy
      obtain ⟨it,hit,rfl⟩ := List.mem_map.mp hy
      unfold l2wjItemsAt at hit
      split_ifs at hit
      · simp at hit
      · simp only [List.mem_flatMap,List.mem_map,List.mem_range] at hit
        obtain ⟨_,_,_,_,rfl⟩ := hit
        rfl
    · intro τ hτ τ' hτ' h
      have h1 := (l2wj_tau_enc (List.mem_range.mp hτ)).1
      have h2 := (l2wj_tau_enc (List.mem_range.mp hτ')).1
      simp only [Prod.mk.injEq] at h
      rw [← h1,← h2,h.1,h.2.1,h.2.2]
    intro τ hτ
    have hτ' : τ < 4*k := List.mem_range.mp hτ
    unfold l2wjItemsAt
    split_ifs with hc
    · simp
    obtain ⟨nb,π,off,hnb,hrows,hπ,hinj,o0,oN,oinc,oc,od⟩ :=
      l2wj_bucket (hn := hn) (source := source) hB hτ'
    rw [hnb,List.map_flatMap]
    refine l2wj_nodup_flatMap (fun y => y.2.2.2.2.2)
      (fun b => l2wPairSig x hp hn source (π (off b)) (l2wjSideOf k τ) (l2wjOppOf k τ) (τ%k))
      List.nodup_range ?_ ?_ ?_
    rotate_left
    · intro b hb y hy
      have hb' := List.mem_range.mp hb
      obtain ⟨it,hit,rfl⟩ := List.mem_map.mp hy
      simp only [List.mem_map,List.mem_range] at hit
      obtain ⟨_,_,rfl⟩ := hit
      simp only [l2wIKey]
      rw [hrows b hb',l2wjSlice_head oinc hb']
    · intro b hb b' hb' h
      by_contra hne
      exact od b (List.mem_range.mp hb) b' (List.mem_range.mp hb') hne h
    intro b _
    rw [List.map_map]
    refine List.Nodup.map_on ?_ List.nodup_range
    intro a _ a' _ h
    simp only [Function.comp,l2wIKey,Prod.mk.injEq] at h
    exact h.2.2.2.1
  · -- coverage
    intro side opp start run rem q hs hrun hq hcols
    have hrem := l2wColsOf_rem_le hcols
    obtain ⟨hτ,hu,hst,hsd,hop⟩ := l2wj_tau_dec (k := k) side opp hs
    set τ := l2wTau k side opp start
    obtain ⟨nb,π,off,hnb,hrows,hπ,hinj,o0,oN,oinc,oc,od⟩ :=
      l2wj_bucket (hn := hn) (source := source) hB hτ
    obtain ⟨i,hi,rfl⟩ := l2wj_surj hπ hinj hq
    obtain ⟨b,hb,h1,h2⟩ := l2wj_bucket_of o0 oN oinc hi
    refine ⟨⟨l2wjSideOf k τ,l2wjOppOf k τ,τ%k,run,rem,l2wjRows mem bt τ b⟩,
      l2wjItems_mem.mpr ⟨rem,τ,b,run,hrem,hτ,?_,by rw [hnb]; exact hb,hrun,rfl⟩,
      hsd,hop,hst,rfl,rfl,?_⟩
    · rw [l2wj_clen hC hτ hrem,hsd,hop]
      intro h; exact hcols (List.eq_nil_of_length_eq_zero h)
    · show π i ∈ l2wjRows mem bt τ b
      rw [hrows b hb]
      simp only [l2wjSlice,List.mem_map,List.mem_range]
      exact ⟨i-off b,by omega,by rw [show off b+(i-off b) = i by omega]⟩

end Grid

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 index stage, jobs: code

The body `l2wjBody b` runs from `[0,r,fr]` (record `[fr,srt,xi,lay,B,pt,ct,bt]` at `r`).

* prelude: `lay`, `stop = M(lay+10)`, `n = M(stop)`, `N = n²`, `pt`, `ct`, `bt`,
  `M = clog₄(s·p)`, `k = ⌈10.107M⌉-M`, `S = 4+4k`, `W = (36M+24)/25` and `Mh = M/2` (division by
  counting), `runs = 2(M+k)+1`, the record `rec = fr+W+2` (the Pascal scratch of `binomBody` is
  `[fr, fr+W+2)`), the group words at `gbase = rec+5` (one 10-word slot per
  `(rem, τ, b, run)`, `Imax = (Mh+1)·4k·N·runs` slots) and the table at `tab = gbase+10·Imax`;
* if `k ≠ 0`, for each `rem ≤ Mh`: `cap = rem·W/k`, `inner = Σ_{j ≤ cap} C(W,j)`, the depth
  `d` (least `d ≥ 1` with `inner ≤ a.inner^d`) with `RP = a.rows^d`, `CP = a.cols^d`; then for each
  round `τ = start+k·u < 4k` with a nonempty class list `(rem, u)`, each bucket `b`, each run: the
  ten group words of the first pair of the bucket, and one 8-word row per (row chunk, column chunk);
* the record `[tab+8J, tab, J, lay, B]` at `rec`.

The action sizes `a.rows, a.inner, a.cols` are fixed constants (literals).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp Light.Sec2

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-- `q := a/m` by counting (`m ≥ 1`); `acc` is scratch. -/
def l2wjDiv (q acc : ℕ) (a m : Expr) : Stmt :=
  .set q (k 0) ;; .set acc (k 0) ;;
  .while (v acc +' m <' a +' k 1) (.set acc (v acc +' m) ;; .set q (v q +' k 1))

/-- The prelude. -/
def l2wjPre (b : ℕ) : Stmt :=
  .set 3 (M (v 1 +' k 3)) ;;
  .set 4 (M (v 3 +' k 10)) ;;
  .set 5 (M (v 4)) ;;
  .set 6 (v 5 *' v 5) ;;
  .set 7 (M (v 1 +' k 5)) ;;
  .set 11 (M (v 1 +' k 6)) ;;
  .set 12 (M (v 1 +' k 7)) ;;
  .call (b+1) [M (v 4 +' k 5),M (v 4 +' k 6)] 8 ;;
  .call (b+2) [v 8] 9 ;;
  .set 9 (v 9 -' v 8) ;;
  .set 10 (k 4 +' k 4 *' v 9) ;;
  .set 15 (k 2 *' (v 8 +' v 9) +' k 1) ;;
  (l2wjDiv 13 20 (k 36 *' v 8 +' k 24) (k 25) ;;
  (l2wjDiv 14 20 (v 8) (k 2) ;;
  (.set 19 (v 2 +' v 13 +' k 2) ;;
  .set 17 (v 19 +' k 5) ;;
  .set 16 (v 17 +' k 10 *' ((v 14 +' k 1) *' (k 4 *' v 9) *' v 6 *' v 15)) ;;
  .set 50 (k 0))))

/-- Stores `es[j]` at `base+i+j`. -/
def l2wjStores (base : Expr) : ℕ → List Expr → Stmt
  | _, [] => .skip
  | i, e :: es => .store (base +' k i) e ;; l2wjStores base (i+1) es

/-- One row of the table: `[rpp, nr, cpp, nc, d, gp, 0, 0]` at `tab+8J`, then `J+1`. -/
def l2wjEmit : Stmt :=
  l2wjStores (v 16 +' k 8 *' v 50) 0 [v 51,v 47,v 52,v 49,v 24,v 45,k 0,k 0] ;;
  .set 50 (v 50 +' k 1)

/-- One column chunk: `nc = min(cr, CP)`. -/
def l2wjCol : Stmt :=
  .ite (v 48 <' v 27) (.set 49 (v 48)) (.set 49 (v 27)) ;;
  (l2wjEmit ;;
  (.set 48 (v 48 -' v 49) ;;
  .set 52 (v 52 +' k 3 *' v 49)))

/-- One row chunk: `nr = min(rr, RP)`, then all column chunks. -/
def l2wjRow : Stmt :=
  .ite (v 46 <' v 26) (.set 47 (v 46)) (.set 47 (v 26)) ;;
  (.set 48 (v 39) ;;
  .set 52 (v 38) ;;
  (.while (k 0 <' v 48) l2wjCol ;;
  (.set 46 (v 46 -' v 47) ;;
  .set 51 (v 51 +' v 47))))

/-- The row base of pair `q = v 43` in the pair table: `pt+q·S`. -/
def l2wjPairE : Expr := v 7 +' v 43 *' v 10

/-- The ten group words of the item at slot `gp`. -/
def l2wjGroup : Stmt :=
  l2wjStores (v 45) 0 [M (l2wjPairE +' k 0),M (l2wjPairE +' k 1),M (l2wjPairE +' k 2),
    M (l2wjPairE +' k 3),v 44,v 31,v 32,v 21,v 33,M (l2wjPairE +' k 4 +' v 34)]

/-- The slot expression `gbase+10·(((rem·4k+τ)·N+b)·runs+run)`. -/
def l2wjSlotE : Expr :=
  v 17 +' k 10 *' ((((v 21 *' (k 4 *' v 9) +' v 34) *' v 6 +' v 40) *' v 15) +' v 44)

/-- One item (run `v 44`). -/
def l2wjItem : Stmt :=
  .set 45 l2wjSlotE ;;
  (l2wjGroup ;;
  (.set 46 (v 42) ;;
  .set 51 (v 35 +' v 41) ;;
  .while (k 0 <' v 46) l2wjRow))

/-- One bucket (`v 40`). -/
def l2wjBkt : Stmt :=
  .set 41 (M (v 37 +' v 40)) ;;
  .set 42 (M (v 37 +' v 40 +' k 1) -' v 41) ;;
  .set 43 (M (v 35 +' v 41)) ;;
  Stmt.for 44 (v 15) l2wjItem

/-- The class pointer `ct+2·(rem+(Mh+1)·u)`. -/
def l2wjKapE : Expr := v 11 +' k 2 *' (v 21 +' (v 14 +' k 1) *' v 30)

/-- One round `τ = v 34 = start+k·u` (`start = v 33`, `u = v 30`). -/
def l2wjTau : Stmt :=
  .set 35 (M (v 12 +' k 3 *' v 34)) ;;
  .set 36 (M (v 12 +' k 3 *' v 34 +' k 1)) ;;
  .set 37 (M (v 12 +' k 3 *' v 34 +' k 2)) ;;
  .set 38 (M l2wjKapE) ;;
  .set 39 (M (l2wjKapE +' k 1)) ;;
  (.ite (v 30 <' k 2) (.set 31 (k 0)) (.set 31 (k 1)) ;;
  (.set 32 (v 30 -' k 2 *' v 31) ;;
  (.ite (v 39 =' k 0) .skip (Stmt.for 40 (v 36) l2wjBkt) ;;
  (.set 33 (v 33 +' k 1) ;;
  .ite (v 33 =' v 9) (.set 33 (k 0) ;; .set 30 (v 30 +' k 1)) .skip))))

/-- `inner = Σ_{j ≤ cap} C(W,j)`. -/
def l2wjInner (b : ℕ) : Stmt :=
  .set 23 (k 0) ;;
  Stmt.for 28 (v 22 +' k 1) (.call (b+3) [v 13,v 28,v 2] 29 ;; .set 23 (v 23 +' v 29))

/-- The depth `d = v 24` with `a.inner^d = v 25`, `RP = v 26`, `CP = v 27`. -/
def l2wjDepth : Stmt :=
  .set 24 (k 1) ;; .set 25 (k l2wAction.inner) ;; .set 26 (k l2wAction.rows) ;;
  .set 27 (k l2wAction.cols) ;;
  .while (v 25 <' v 23) (.set 25 (v 25 *' k l2wAction.inner) ;; .set 26 (v 26 *' k l2wAction.rows) ;;
    .set 27 (v 27 *' k l2wAction.cols) ;; .set 24 (v 24 +' k 1))

/-- One class budget `rem = v 21`. -/
def l2wjRem (b : ℕ) : Stmt :=
  l2wjDiv 22 20 (v 21 *' v 13) (v 9) ;;
  (l2wjInner b ;;
  (l2wjDepth ;;
  (.set 33 (k 0) ;; .set 30 (k 0) ;;
  Stmt.for 34 (k 4 *' v 9) l2wjTau)))

/-- The record. -/
def l2wjPost : Stmt :=
  l2wjStores (v 19) 0 [v 16 +' k 8 *' v 50,v 16,v 50,v 3,M (v 1 +' k 4)] ;;
  .set 0 (v 19)

def l2wjBody (b : ℕ) : Stmt :=
  l2wjPre b ;;
  (.ite (v 9 =' k 0) .skip (Stmt.for 21 (v 14 +' k 1) (l2wjRem b)) ;;
  l2wjPost)

def l2wjLib (b : ℕ) : Program := [l2wjBody b,pcClog4Body,pcCeilBody,binomBody]

theorem l2wjLib_get {P : Program} {b : ℕ} (h : Installed P b (l2wjLib b)) :
    P[b+0]? = some (l2wjBody b) ∧ P[b+1]? = some pcClog4Body ∧ P[b+2]? = some pcCeilBody ∧
    P[b+3]? = some binomBody := by
  refine ⟨?_,?_,?_,?_⟩ <;>
  · rw [h _ (by simp [l2wjLib])]; rfl

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 index stage, jobs: configuration, the table invariant and the store sequences

`L2wjCfg` holds the scalars of a run; `L2wjTab` says that the rows `P` (raw jobs: rows, columns,
depth, group words) are written at `tab`; `L2wjSt` adds the registers, the frame below `fr` and
the job counter `J = v 50`. `l2wjStores_iends` runs a list of stores at consecutive cells.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-- The scalars of a run of the jobs body. -/
structure L2wjCfg where
  r : ℕ
  fr : ℕ
  lay : ℕ
  stop : ℕ
  n : ℕ
  pt : ℕ
  ct : ℕ
  bt : ℕ
  M : ℕ
  k : ℕ
  W : ℕ
  Mh : ℕ

namespace L2wjCfg

variable (c : L2wjCfg)

def N : ℕ := c.n*c.n
def S : ℕ := 4+4*c.k
def runs : ℕ := 2*(c.M+c.k)+1
def rc : ℕ := c.fr+c.W+2
def gbase : ℕ := c.rc+5
def Imax : ℕ := (c.Mh+1)*(4*c.k)*c.N*c.runs
def tab : ℕ := c.gbase+10*c.Imax

/-- The group slot of `(rem, τ, b, run)`. -/
def slot (rem τ b run : ℕ) : ℕ := c.gbase+10*((((rem*(4*c.k)+τ)*c.N+b)*c.runs)+run)

/-- The registers that hold the scalars. -/
def Regs (σ : State) : Prop :=
  σ.loc 1 = c.r ∧ σ.loc 2 = c.fr ∧ σ.loc 3 = c.lay ∧ σ.loc 4 = c.stop ∧ σ.loc 5 = c.n ∧
  σ.loc 6 = c.N ∧ σ.loc 7 = c.pt ∧ σ.loc 8 = c.M ∧ σ.loc 9 = c.k ∧ σ.loc 10 = c.S ∧
  σ.loc 11 = c.ct ∧ σ.loc 12 = c.bt ∧ σ.loc 13 = c.W ∧ σ.loc 14 = c.Mh ∧ σ.loc 15 = c.runs ∧
  σ.loc 16 = c.tab ∧ σ.loc 17 = c.gbase ∧ σ.loc 19 = c.rc

/-- The scalar registers. -/
def regSet : List ℕ := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,19]

theorem Regs.of_loc {c : L2wjCfg} {σ σ' : State} (h : c.Regs σ)
    (hl : ∀ y ∈ regSet, σ'.loc y = σ.loc y) : c.Regs σ' := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h19⟩ := h
  simp only [regSet,List.mem_cons,List.not_mem_nil,or_false] at hl
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    (rw [hl _ (by simp)]; assumption)



/-- The registers, unchanged outside `≥ 20`. -/
theorem Regs.keep {c : L2wjCfg} {σ σ' : State} (h : c.Regs σ)
    (hl : ∀ y, y < 20 → σ'.loc y = σ.loc y) : c.Regs σ' :=
  h.of_loc fun y hy => by
    simp only [regSet,List.mem_cons,List.not_mem_nil,or_false] at hy
    exact hl y (by omega)

end L2wjCfg

/-! ## Raw jobs and the table -/

/-- A job as the table stores it. -/
structure L2wjRaw where
  rows : List ℕ
  cols : List (ℕ × ℕ × ℕ)
  depth : ℕ
  gw : List ℤ

/-- Row `j` of the table holds `J`; its groups words lie in `[gbase, G)`. -/
def L2wjRowAt (c : L2wjCfg) (μ : ℕ → ℤ) (live : Set ℤ) (G j : ℕ) (J : L2wjRaw) : Prop :=
  ∃ rp cp gp : ℕ, Seg μ (c.tab+8*j) [(rp : ℤ),(J.rows.length : ℤ),(cp : ℤ),(J.cols.length : ℤ),
      (J.depth : ℤ),(gp : ℤ),0,0] ∧
    (∀ a : Fin J.rows.length, μ (rp+a.val) = J.rows[a]) ∧
    (∀ b : Fin J.cols.length, Seg μ (cp+3*b.val)
      [(J.cols[b].1 : ℤ),(J.cols[b].2.1 : ℤ),(J.cols[b].2.2 : ℤ)]) ∧
    Seg μ gp J.gw ∧ J.gw.length = 10 ∧
    rp+J.rows.length ≤ c.fr ∧ cp+3*J.cols.length ≤ c.fr ∧ c.gbase ≤ gp ∧ gp+10 ≤ G ∧
    oracleLightDenseSpan live rp J.rows.length ∧ oracleLightDenseSpan live cp (3*J.cols.length) ∧
    oracleLightDenseSpan live gp 10 ∧ oracleLightDenseSpan live (c.tab+8*j) 8

/-- The rows `P` are written at `tab`. -/
def L2wjTab (c : L2wjCfg) (μ : ℕ → ℤ) (live : Set ℤ) (G : ℕ) (P : List L2wjRaw) : Prop :=
  ∀ j (hj : j < P.length), L2wjRowAt c μ live G j P[j]

theorem l2wj_seg_congr {μ μ' : ℕ → ℤ} {a : ℕ} {l : List ℤ} (h : Seg μ a l)
    (hm : ∀ i < l.length, μ' (a+i) = μ (a+i)) : Seg μ' a l :=
  fun i hi => by rw [hm i hi]; exact h i hi

theorem l2wj_span_mono {live live' : Set ℤ} {a n : ℤ} (h : oracleLightDenseSpan live a n)
    (hl : live ⊆ live') : oracleLightDenseSpan live' a n :=
  fun i h1 h2 => hl (h i h1 h2)

theorem L2wjRowAt.mono {c : L2wjCfg} {μ μ' : ℕ → ℤ} {live live' : Set ℤ} {G G' j : ℕ}
    {J : L2wjRaw} (h : L2wjRowAt c μ live G j J)
    (hm : ∀ z, (z < c.fr ∨ (c.gbase ≤ z ∧ z < G) ∨ (c.tab+8*j ≤ z ∧ z < c.tab+8*j+8)) →
      μ' z = μ z) (hl : live ⊆ live') (hG : G ≤ G') : L2wjRowAt c μ' live' G' j J := by
  obtain ⟨rp,cp,gp,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩ := h
  refine ⟨rp,cp,gp,l2wj_seg_congr h1 fun i hi => hm _ (Or.inr (Or.inr ⟨by omega,by
      simp at hi; omega⟩)),
    fun a => by rw [hm _ (Or.inl (by have := a.isLt; omega))]; exact h2 a,
    fun b => l2wj_seg_congr (h3 b) fun i hi => hm _ (Or.inl (by
      have := b.isLt; simp at hi; omega)),
    l2wj_seg_congr h4 fun i hi => hm _ (Or.inr (Or.inl ⟨by omega,by rw [h5] at hi; omega⟩)),
    h5,h6,h7,h8,by omega,l2wj_span_mono h10 hl,l2wj_span_mono h11 hl,l2wj_span_mono h12 hl,
    l2wj_span_mono h13 hl⟩

theorem L2wjTab.mono {c : L2wjCfg} {μ μ' : ℕ → ℤ} {live live' : Set ℤ} {G G' : ℕ}
    {P : List L2wjRaw} (h : L2wjTab c μ live G P)
    (hm : ∀ z, (z < c.fr ∨ (c.gbase ≤ z ∧ z < G) ∨ (c.tab ≤ z ∧ z < c.tab+8*P.length)) →
      μ' z = μ z) (hl : live ⊆ live') (hG : G ≤ G') : L2wjTab c μ' live' G' P :=
  fun j hj => (h j hj).mono (fun z hz => hm z (by
    rcases hz with hz|hz|hz
    · exact Or.inl hz
    · exact Or.inr (Or.inl hz)
    · exact Or.inr (Or.inr ⟨by omega,by omega⟩))) hl hG

theorem L2wjTab.snoc {c : L2wjCfg} {μ : ℕ → ℤ} {live : Set ℤ} {G : ℕ} {P : List L2wjRaw}
    {J : L2wjRaw} (h : L2wjTab c μ live G P) (hJ : L2wjRowAt c μ live G P.length J) :
    L2wjTab c μ live G (P ++ [J]) := by
  intro j hj
  simp only [List.length_append,List.length_singleton] at hj
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj|rfl
  · rw [List.getElem_append_left hj]; exact h j hj
  · simpa using hJ

/-- The state of the emission: registers, the counter `J = v 50 = |P|`, the frame below `fr`,
the rows `P` at `tab`, group words of written rows below `G`. -/
def L2wjSt (c : L2wjCfg) (μ0 : ℕ → ℤ) (live0 : Set ℤ) (σ : State) (r : Set ℤ)
    (P : List L2wjRaw) (G : ℕ) : Prop :=
  c.Regs σ ∧ σ.loc 50 = P.length ∧ (∀ z < c.fr, σ.mem z = μ0 z) ∧ live0 ⊆ r ∧
    L2wjTab c σ.mem r G P ∧ c.gbase ≤ G

/-! ## Store sequences -/

section Stores

variable {lim : Limits} {P : Program} {d : ℕ}

theorem l2wjStores_cost (base : Expr) (i : ℕ) (e : Expr) :
    (base +' k i).cost+e.cost+1 = base.cost+e.cost+3 := by
  simp only [Expr.cost]; omega

/-- The time of a store sequence. -/
def l2wjStoresTime (base : Expr) (es : List Expr) : ℕ :=
  es.length*(base.cost+3)+(es.map Expr.cost).sum+1

set_option maxHeartbeats 4000000 in
theorem l2wjStores_iends {base : Expr} {B : ℕ} {es : List Expr} :
    ∀ {σ : State} {r : Set ℤ} {zs : List ℤ} {i : ℕ},
    B+i+es.length ≤ lim.space → ((B+i+es.length : ℕ) : ℤ) ≤ lim.word →
    (∀ σ' : State, ∀ r' : Set ℤ, σ'.loc = σ.loc →
      (∀ z, (z < B+i ∨ B+i+es.length ≤ z) → σ'.mem z = σ.mem z) → r ⊆ r' →
      ESR lim σ' r' base B ∧ List.Forall₂ (ESR lim σ' r') es zs) →
    IEnds lim P d (l2wjStores base i es) σ r (l2wjStoresTime base es)
      (fun σ' r' => σ'.loc = σ.loc ∧ (∀ j (h : j < zs.length), σ'.mem (B+i+j) = zs[j]) ∧
        (∀ z, (z < B+i ∨ B+i+es.length ≤ z) → σ'.mem z = σ.mem z) ∧ r ⊆ r' ∧
        ∀ j < es.length, ((B+i+j : ℕ) : ℤ) ∈ r') := by
  induction es with
  | nil =>
    intro σ r zs i _ _ hv
    obtain ⟨-,hz⟩ := hv σ r rfl (fun _ _ => rfl) le_rfl
    cases hz
    exact IEnds.skip ⟨rfl,fun j h => absurd h (by simp),fun _ _ => rfl,le_rfl,
      fun j h => absurd h (by simp)⟩
  | cons e es ih =>
    intro σ r zs i hS hW hv
    obtain ⟨hb,hz⟩ := hv σ r rfl (fun _ _ => rfl) le_rfl
    obtain ⟨z,zs',he,hes,rfl⟩ : ∃ z zs', ESR lim σ r e z ∧ List.Forall₂ (ESR lim σ r) es zs' ∧
        zs = z :: zs' := by
      cases hz with
      | cons h1 h2 => exact ⟨_,_,h1,h2,rfl⟩
    simp only [List.length_cons] at hS hW
    have hWi : ((B+i : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : B+i ≤ B+i+(es.length+1))) hW
    have hi : ((i : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : i ≤ B+i)) hWi
    have ha : ESR lim σ r (base +' k i) ((B+i : ℕ) : ℤ) := ESR.addN hb (ESR.const hi) hWi
    have hT : (base +' k i).cost+e.cost+1 ≤ l2wjStoresTime base (e :: es) := by
      rw [l2wjStores_cost]; simp only [l2wjStoresTime,List.length_cons,List.map_cons,List.sum_cons]
      rw [Nat.succ_mul]; omega
    refine IEnds.storeG ha he (by omega) hT fun σ1 l1 m1 o1 => ?_
    have ht : l2wjStoresTime base (e :: es)-((base +' k i).cost+e.cost+1) =
        l2wjStoresTime base es := by
      rw [l2wjStores_cost]; simp only [l2wjStoresTime,List.length_cons,List.map_cons,List.sum_cons]
      rw [Nat.succ_mul]; omega
    rw [ht]
    have hih := ih (σ := σ1) (r := insert ((B+i : ℕ) : ℤ) r) (zs := zs') (i := i+1)
      (by omega) (by push_cast at hW ⊢; omega) (fun σ' r' hl hm hr => by
        have hm' : ∀ z, (z < B+i ∨ B+i+(es.length+1) ≤ z) → σ'.mem z = σ.mem z := fun z hz => by
          rw [hm z (by omega),o1 z (by omega)]
        obtain ⟨h1,h2⟩ := hv σ' r' (by rw [hl,l1]) hm' ((Set.subset_insert _ _).trans hr)
        cases h2 with
        | cons _ h4 => exact ⟨h1,h4⟩)
    refine IEnds.mono hih le_rfl fun σ' r' ⟨p1,p2,p3,p4,p5⟩ => ⟨by rw [p1,l1],?_,?_,
      (Set.subset_insert _ _).trans p4,?_⟩
    · intro j hj
      rcases j with _|j
      · simp only [List.getElem_cons_zero,Nat.add_zero]
        rw [p3 _ (Or.inl (by omega)),m1]
      · simp only [List.getElem_cons_succ]
        rw [show B+i+(j+1) = B+(i+1)+j by omega]
        exact p2 j (by simp at hj; omega)
    · intro z hz
      simp only [List.length_cons] at hz
      rw [p3 z (by omega),o1 z (by omega)]
    · intro j hj
      rcases j with _|j
      · exact p4 (by simp)
      · rw [show B+i+(j+1) = B+(i+1)+j by omega]
        exact p5 j (by simp at hj; omega)

end Stores

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 index stage, jobs: one table row, the group words, the column-chunk loop
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace L2wjCfg

variable {c : L2wjCfg} {σ : State}

theorem Regs.l1 (h : c.Regs σ) : σ.loc 1 = c.r := h.1
theorem Regs.l2 (h : c.Regs σ) : σ.loc 2 = c.fr := h.2.1
theorem Regs.l3 (h : c.Regs σ) : σ.loc 3 = c.lay := h.2.2.1
theorem Regs.l6 (h : c.Regs σ) : σ.loc 6 = c.N := h.2.2.2.2.2.1
theorem Regs.l7 (h : c.Regs σ) : σ.loc 7 = c.pt := h.2.2.2.2.2.2.1
theorem Regs.l9 (h : c.Regs σ) : σ.loc 9 = c.k := h.2.2.2.2.2.2.2.2.1
theorem Regs.l10 (h : c.Regs σ) : σ.loc 10 = c.S := h.2.2.2.2.2.2.2.2.2.1
theorem Regs.l11 (h : c.Regs σ) : σ.loc 11 = c.ct := h.2.2.2.2.2.2.2.2.2.2.1
theorem Regs.l12 (h : c.Regs σ) : σ.loc 12 = c.bt := h.2.2.2.2.2.2.2.2.2.2.2.1
theorem Regs.l13 (h : c.Regs σ) : σ.loc 13 = c.W := h.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem Regs.l14 (h : c.Regs σ) : σ.loc 14 = c.Mh := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem Regs.l15 (h : c.Regs σ) : σ.loc 15 = c.runs := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem Regs.l16 (h : c.Regs σ) : σ.loc 16 = c.tab := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem Regs.l17 (h : c.Regs σ) : σ.loc 17 = c.gbase := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem Regs.l19 (h : c.Regs σ) : σ.loc 19 = c.rc := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem fr_le_tab (c : L2wjCfg) : c.fr+c.W+7 ≤ c.tab := by
  unfold tab gbase rc; omega

end L2wjCfg

/-! ## Small rules -/

section Rules

variable {lim : Limits} {P : Program} {d : ℕ}

theorem ESR.lt_cond {σ : State} {r : Set ℤ} {a b : Expr} {za zb : ℤ} (ha : ESR lim σ r a za)
    (hb : ESR lim σ r b zb) :
    Cond.Safe lim σ (a <' b) ∧ (Cond.Holds σ (a <' b) ↔ za < zb) ∧
      OracleNativeConditionReads σ r (a <' b) :=
  ⟨⟨ha.1,hb.1⟩,by simp only [Cond.Holds,ha.2.1,hb.2.1],⟨ha.2.2,hb.2.2⟩⟩

theorem ESR.eq_cond {σ : State} {r : Set ℤ} {a b : Expr} {za zb : ℤ} (ha : ESR lim σ r a za)
    (hb : ESR lim σ r b zb) :
    Cond.Safe lim σ (a =' b) ∧ (Cond.Holds σ (a =' b) ↔ za = zb) ∧
      OracleNativeConditionReads σ r (a =' b) :=
  ⟨⟨ha.1,hb.1⟩,by simp only [Cond.Holds,ha.2.1,hb.2.1],⟨ha.2.2,hb.2.2⟩⟩

/-- `x := min(A, B)` by one comparison. -/
theorem l2wj_min_iends {σ : State} {r : Set ℤ} {x a b A B : ℕ} (ha : σ.loc a = A) (hb : σ.loc b = B) :
    IEnds lim P d (.ite (v a <' v b) (.set x (v a)) (.set x (v b))) σ r 6
      (fun σ' r' => σ'.loc x = (min A B : ℕ) ∧ (∀ y, y ≠ x → σ'.loc y = σ.loc y) ∧
        σ'.mem = σ.mem ∧ r' = r) := by
  obtain ⟨c1,c2,c3⟩ := ESR.lt_cond (lim := lim) (r := r) (ESR.var ha) (ESR.var hb)
  refine IEnds.ite c1 c3 (fun h => ?_) (fun h => ?_) (by simp [Cond.cost,Expr.cost])
  · have hAB : A < B := by exact_mod_cast c2.mp h
    refine IEnds.set trivial trivial (by simp [Cond.cost,Expr.cost]) ⟨?_,?_,rfl,rfl⟩
    · simp [Expr.val,ha,Nat.min_eq_left hAB.le]
    · intro y hy; simp [Function.update_apply,hy]
  · have hAB : B ≤ A := by
      have : ¬ ((A : ℤ) < B) := fun h' => h (c2.mpr h')
      omega
    refine IEnds.set trivial trivial (by simp [Cond.cost,Expr.cost]) ⟨?_,?_,rfl,rfl⟩
    · simp [Expr.val,hb,Nat.min_eq_right hAB]
    · intro y hy; simp [Function.update_apply,hy]

end Rules

/-! ## Chunk arithmetic -/

theorem l2wj_nchunk {L C j : ℕ} (hC : 0 < C) : j < (L+C-1)/C ↔ j*C < L := by
  rw [← Nat.succ_le_iff,Nat.le_div_iff_mul_le hC,Nat.succ_mul]
  omega


theorem l2wj_nchunk_mul {L C : ℕ} (hC : 0 < C) : L ≤ (L+C-1)/C*C := by
  have := Nat.div_add_mod (L+C-1) C
  have := Nat.mod_lt (L+C-1) hC
  have e : (L+C-1)/C*C = C*((L+C-1)/C) := Nat.mul_comm _ _
  omega

theorem l2wj_chunk_len {α : Type*} (l : List α) (m C : ℕ) :
    ((l.drop m).take C).length = min C (l.length-m) := by
  simp [List.length_take,List.length_drop]

theorem l2wj_flatMap_len {α β : Type*} {n m : ℕ} (f : ℕ → List β) (hf : ∀ i, (f i).length = m) :
    ((List.range n).flatMap f).length = n*m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,List.length_append,ih]
    simp [hf,Nat.succ_mul]

/-! ## One row of the table -/

section Emit

variable {lim : Limits} {P : Program} {d : ℕ} {c : L2wjCfg} {μ0 : ℕ → ℤ} {live0 : Set ℤ}

set_option maxHeartbeats 8000000 in
theorem l2wjEmit_iends {σ : State} {r : Set ℤ} {Ps : List L2wjRaw} {G : ℕ} {J : L2wjRaw}
    {rpp cpp gp : ℕ} (st : L2wjSt c μ0 live0 σ r Ps G) (hsp : (lim.space : ℤ) ≤ lim.word)
    (hroom : c.tab+8*(Ps.length+1) ≤ lim.space)
    (h51 : σ.loc 51 = rpp) (h47 : σ.loc 47 = J.rows.length) (h52 : σ.loc 52 = cpp)
    (h49 : σ.loc 49 = J.cols.length) (h24 : σ.loc 24 = J.depth) (h45 : σ.loc 45 = gp)
    (hrows : ∀ a : Fin J.rows.length, μ0 (rpp+a.val) = J.rows[a])
    (hcols : ∀ b : Fin J.cols.length, Seg μ0 (cpp+3*b.val)
      [(J.cols[b].1 : ℤ),(J.cols[b].2.1 : ℤ),(J.cols[b].2.2 : ℤ)])
    (hgw : Seg σ.mem gp J.gw) (hgl : J.gw.length = 10)
    (hrb : rpp+J.rows.length ≤ c.fr) (hcb : cpp+3*J.cols.length ≤ c.fr) (hg1 : c.gbase ≤ gp)
    (hg2 : gp+10 ≤ G) (hGt : G ≤ c.tab)
    (lr : oracleLightDenseSpan live0 rpp J.rows.length)
    (lc : oracleLightDenseSpan live0 cpp (3*J.cols.length)) (lg : oracleLightDenseSpan r gp 10) :
    IEnds lim P d l2wjEmit σ r 80 (fun σ' r' => L2wjSt c μ0 live0 σ' r' (Ps ++ [J]) G ∧
      (∀ y, y ≠ 50 → σ'.loc y = σ.loc y) ∧ (∀ z < c.tab, σ'.mem z = σ.mem z) ∧ r ⊆ r') := by
  obtain ⟨hR,h50,hmem,hlive,htab,hG0⟩ := st
  have hft := c.fr_le_tab
  have hW : ∀ z ≤ lim.space, (z : ℤ) ≤ lim.word := fun z hz =>
    le_trans (by exact_mod_cast hz) hsp
  set B := c.tab+8*Ps.length with hB
  unfold l2wjEmit
  refine IEnds.seq (l2wjStoresTime (v 16 +' k 8 *' v 50) [v 51,v 47,v 52,v 49,v 24,v 45,k 0,k 0])
    (l2wjStores_iends (B := B) (zs := [(rpp : ℤ),(J.rows.length : ℤ),(cpp : ℤ),(J.cols.length : ℤ),
      (J.depth : ℤ),(gp : ℤ),((0 : ℕ) : ℤ),((0 : ℕ) : ℤ)]) (by simp; omega) (hW _ (by simp; omega))
      fun σ' r' hl hm hr => ⟨?_,?_⟩) ?_ (by simp [l2wjStoresTime,Expr.cost])
  · rw [hB]
    exact ESR.addN (ESR.var (by rw [hl]; exact hR.l16)) (ESR.mulN (ESR.const (hW 8 (by omega)))
      (ESR.var (by rw [hl,h50])) (hW _ (by omega))) (hW _ (by omega))
  · refine .cons (ESR.var (by rw [hl,h51])) (.cons (ESR.var (by rw [hl,h47]))
      (.cons (ESR.var (by rw [hl,h52])) (.cons (ESR.var (by rw [hl,h49]))
      (.cons (ESR.var (by rw [hl,h24])) (.cons (ESR.var (by rw [hl,h45]))
      (.cons (ESR.const (hW 0 (by omega))) (.cons (ESR.const (hW 0 (by omega))) .nil)))))))
  rintro σ1 r1 ⟨p1,p2,p3,p4,p5⟩
  have hL : ESR lim σ1 r1 (v 50 +' k 1) (((Ps.length+1 : ℕ) : ℤ)) :=
    ESR.addN (ESR.var (by rw [p1,h50])) (ESR.const (hW 1 (by omega))) (hW _ (by omega))
  refine IEnds.set hL.1 hL.2.2 (by simp [Expr.cost,l2wjStoresTime]) ?_
  rw [hL.2.1]
  have hm1 : ∀ z, (z < B ∨ B+8 ≤ z) → σ1.mem z = σ.mem z := fun z hz => p3 z (by simpa using hz)
  refine ⟨⟨hR.keep fun y hy => by simp only [Function.update_apply]; rw [if_neg (by omega),p1],
    by simp,fun z hz => by simp only; rw [hm1 z (Or.inl (by omega))]; exact hmem z hz,
    hlive.trans p4,?_,hG0⟩,fun y hy => by simp only [Function.update_apply]; rw [if_neg hy,p1],
    fun z hz => by simp only; exact hm1 z (Or.inl (by omega)),p4⟩
  simp only
  refine (htab.mono (fun z hz => hm1 z (Or.inl (by omega))) p4 le_rfl).snoc ?_
  have hm1' : ∀ z < c.fr, σ1.mem z = μ0 z := fun z hz => by
    rw [hm1 z (Or.inl (by omega))]; exact hmem z hz
  refine ⟨rpp,cpp,gp,fun i hi => ?_,fun a => by rw [hm1' _ (by have := a.isLt; omega)]; exact hrows a,
    fun b => l2wj_seg_congr (hcols b) fun i hi => hm1' _ (by have := b.isLt; simp at hi; omega),
    l2wj_seg_congr hgw fun i hi => hm1 _ (Or.inl (by rw [hgl] at hi; omega)),hgl,hrb,hcb,hg1,hg2,
    l2wj_span_mono lr (hlive.trans p4),l2wj_span_mono lc (hlive.trans p4),l2wj_span_mono lg p4,
    fun i h1 h2 => ?_⟩
  · have := p2 i (by simpa using hi)
    rw [← hB]; simpa using this
  · obtain ⟨i,rfl⟩ := Int.eq_ofNat_of_zero_le h1
    have h5 := p5 i (by simp; omega)
    convert h5 using 1
    rw [hB]; push_cast; ring

end Emit

/-! ## The group words -/

section Group

variable {lim : Limits} {P : Program} {d : ℕ} {c : L2wjCfg} {μ0 : ℕ → ℤ} {live0 : Set ℤ}

/-- The ten group words of item `(rem, τ, run)` with first pair `q`. -/
def L2wjCfg.gwOf (c : L2wjCfg) (μ0 : ℕ → ℤ) (q run : ℕ) (sw ow : ℤ) (rem st τ : ℕ) : List ℤ :=
  [μ0 (c.pt+q*c.S+0),μ0 (c.pt+q*c.S+1),μ0 (c.pt+q*c.S+2),μ0 (c.pt+q*c.S+3),(run : ℤ),sw,ow,
    (rem : ℤ),(st : ℤ),μ0 (c.pt+q*c.S+(4+τ))]

set_option maxHeartbeats 8000000 in
theorem l2wjGroup_iends {σ : State} {r : Set ℤ} {Ps : List L2wjRaw} {G gp q run rem st τ : ℕ}
    {sw ow : ℤ} (sT : L2wjSt c μ0 live0 σ r Ps G) (hsp : (lim.space : ℤ) ≤ lim.word)
    (hroom : c.tab ≤ lim.space)
    (h45 : σ.loc 45 = gp) (h43 : σ.loc 43 = q) (h44 : σ.loc 44 = run) (h31 : σ.loc 31 = sw)
    (h32 : σ.loc 32 = ow) (h21 : σ.loc 21 = rem) (h33 : σ.loc 33 = st) (h34 : σ.loc 34 = τ)
    (hq : q < c.N) (hτ : τ < 4*c.k)
    (htl : ∀ j < c.S, ((c.pt+q*c.S+j : ℕ) : ℤ) ∈ live0) (htb : c.pt+c.N*c.S ≤ c.fr)
    (hG : G ≤ gp) (hgp : gp+10 ≤ c.tab) :
    IEnds lim P d l2wjGroup σ r 90 (fun σ' r' => L2wjSt c μ0 live0 σ' r' Ps (gp+10) ∧
      Seg σ'.mem gp (c.gwOf μ0 q run sw ow rem st τ) ∧ oracleLightDenseSpan r' gp 10 ∧
      σ'.loc = σ.loc ∧ (∀ z, (z < gp ∨ gp+10 ≤ z) → σ'.mem z = σ.mem z) ∧ r ⊆ r') := by
  obtain ⟨hR,h50,hmem,hlive,htab,hG0⟩ := sT
  have hft := c.fr_le_tab
  have hgb : c.fr+c.W+7 ≤ c.gbase := by unfold L2wjCfg.gbase L2wjCfg.rc; omega
  have hW : ∀ z ≤ lim.space, (z : ℤ) ≤ lim.word := fun z hz =>
    le_trans (by exact_mod_cast hz) hsp
  have hS : c.S = 4+4*c.k := rfl
  have hqS : (q+1)*c.S ≤ c.N*c.S := Nat.mul_le_mul_right _ (by omega)
  rw [add_mul,one_mul] at hqS
  -- the pair-table loads
  have hpair : ∀ σ' : State, ∀ r' : Set ℤ, σ'.loc = σ.loc → (∀ z < c.fr, σ'.mem z = μ0 z) →
      live0 ⊆ r' → ∀ j < c.S, ∀ e : Expr, ESR lim σ' r' e ((c.pt+q*c.S+j : ℕ) : ℤ) →
      ESR lim σ' r' (M e) (μ0 (c.pt+q*c.S+j)) := fun σ' r' hl hm hr j hj e he =>
    ESR.load he (by omega) (hm _ (by omega)) (hr (htl j hj))
  have hbase : ∀ σ' : State, ∀ r' : Set ℤ, σ'.loc = σ.loc →
      ESR lim σ' r' l2wjPairE ((c.pt+q*c.S : ℕ) : ℤ) := fun σ' r' hl =>
    ESR.addN (ESR.var (by rw [hl]; exact hR.l7)) (ESR.mulN (ESR.var (by rw [hl,h43]))
      (ESR.var (by rw [hl]; exact hR.l10)) (hW _ (by nlinarith))) (hW _ (by omega))
  unfold l2wjGroup
  refine IEnds.mono (l2wjStores_iends (B := gp) (i := 0) (zs := c.gwOf μ0 q run sw ow rem st τ)
    (by simp; omega) (hW _ (by simp; omega)) fun σ' r' hl hm hr => ⟨ESR.var (by rw [hl,h45]),?_⟩)
    (by simp [l2wjStoresTime,Expr.cost,l2wjPairE]) ?_
  · have hm' : ∀ z < c.fr, σ'.mem z = μ0 z := fun z hz => by
      rw [hm z (Or.inl (by omega))]; exact hmem z hz
    have hr' := hlive.trans hr
    have hj : ∀ j < 4, ESR lim σ' r' (M (l2wjPairE +' k j)) (μ0 (c.pt+q*c.S+j)) := fun j hj =>
      hpair σ' r' hl hm' hr' j (by omega) _ (ESR.addN (hbase σ' r' hl) (ESR.const (hW j (by omega)))
        (hW _ (by omega)))
    refine .cons (hj 0 (by omega)) (.cons (hj 1 (by omega)) (.cons (hj 2 (by omega))
      (.cons (hj 3 (by omega)) (.cons (ESR.var (by rw [hl,h44])) (.cons (ESR.var (by rw [hl,h31]))
      (.cons (ESR.var (by rw [hl,h32])) (.cons (ESR.var (by rw [hl,h21]))
      (.cons (ESR.var (by rw [hl,h33])) (.cons ?_ .nil)))))))))
    have ha := ESR.addN (ESR.addN (hbase σ' r' hl) (ESR.const (hW 4 (by omega))) (hW _ (by omega)))
      (ESR.var (lim := lim) (r := r') (σ := σ') (x := 34) (z := ((τ : ℕ) : ℤ)) (by rw [hl,h34]))
      (hW _ (by omega))
    rw [show c.pt+q*c.S+4+τ = c.pt+q*c.S+(4+τ) by omega] at ha
    exact hpair σ' r' hl hm' hr' (4+τ) (by omega) _ ha
  · rintro σ' r' ⟨p1,p2,p3,p4,p5⟩
    simp only [List.length_cons,List.length_nil,Nat.add_zero] at p3 p5
    refine ⟨⟨hR.keep fun y _ => by rw [p1],by rw [p1,h50],fun z hz => by
      rw [p3 z (Or.inl (by omega))]; exact hmem z hz,hlive.trans p4,
      htab.mono (fun z hz => p3 z (by omega)) p4 (by omega),hG0.trans (by omega)⟩,
      fun i hi => by simpa using p2 i hi,fun i h1 h2 => ?_,p1,fun z hz => p3 z (by omega),p4⟩
    obtain ⟨i,rfl⟩ := Int.eq_ofNat_of_zero_le h1
    have := p5 i (by omega)
    push_cast at this ⊢; simpa using this

end Group

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 index stage, jobs: the chunk loops and one item

The column-chunk loop writes `l2wjColJobs`, the row-chunk loop `l2wjRowJobs` (all
(row chunk, column chunk) pairs, row-major), and `l2wjItem` writes the group words of the item at
its slot and then its jobs.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- The jobs of one row chunk `Rc`: one per column chunk. -/
def l2wjColJobs (Rc : List ℕ) (Cs : List (ℕ × ℕ × ℕ)) (CP d : ℕ) (gw : List ℤ) : List L2wjRaw :=
  (List.range ((Cs.length+CP-1)/CP)).map fun j => ⟨Rc,(Cs.drop (j*CP)).take CP,d,gw⟩

/-- The jobs of one item: row chunk by row chunk, column chunk by column chunk. -/
def l2wjRowJobs (Rs : List ℕ) (Cs : List (ℕ × ℕ × ℕ)) (RP CP d : ℕ) (gw : List ℤ) :
    List L2wjRaw :=
  (List.range ((Rs.length+RP-1)/RP)).flatMap fun i =>
    l2wjColJobs ((Rs.drop (i*RP)).take RP) Cs CP d gw

def l2wjColTime (nJ : ℕ) : ℕ := nJ*104+4
def l2wjRowTime (nI nJ : ℕ) : ℕ := nI*(l2wjColTime nJ+34)+4
def l2wjItemTime (nI nJ : ℕ) : ℕ := l2wjRowTime nI nJ+120

theorem l2wjColJobs_len (Rc : List ℕ) (Cs : List (ℕ × ℕ × ℕ)) (CP d : ℕ) (gw : List ℤ) :
    (l2wjColJobs Rc Cs CP d gw).length = (Cs.length+CP-1)/CP := by
  simp [l2wjColJobs]

theorem l2wjRowJobs_len (Rs : List ℕ) (Cs : List (ℕ × ℕ × ℕ)) (RP CP d : ℕ) (gw : List ℤ) :
    (l2wjRowJobs Rs Cs RP CP d gw).length = (Rs.length+RP-1)/RP*((Cs.length+CP-1)/CP) :=
  l2wj_flatMap_len (α := ℕ) _ fun i => l2wjColJobs_len _ _ _ _ _

theorem l2wj_sum_const (n b : ℕ) : ∑ _i ∈ Finset.range n, b = n*b := by simp

section Loops

variable {lim : Limits} {P : Program} {d : ℕ} {c : L2wjCfg} {μ0 : ℕ → ℤ} {live0 : Set ℤ}

/-- The invariant of the column-chunk loop after `j` chunks. -/
def L2wjColInv (c : L2wjCfg) (μ0 : ℕ → ℤ) (live0 : Set ℤ) (σ0 : State) (r0 : Set ℤ)
    (Ps : List L2wjRaw) (G : ℕ) (Rc : List ℕ) (Cs : List (ℕ × ℕ × ℕ)) (cp CP dd : ℕ) (gw : List ℤ)
    (j : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  L2wjSt c μ0 live0 σ r (Ps ++ (List.range j).map fun j => ⟨Rc,(Cs.drop (j*CP)).take CP,dd,gw⟩) G ∧
  (∀ y, y ≠ 48 → y ≠ 49 → y ≠ 50 → y ≠ 52 → σ.loc y = σ0.loc y) ∧
  σ.loc 48 = ((Cs.length-min Cs.length (j*CP) : ℕ) : ℤ) ∧
  σ.loc 52 = ((cp+3*min Cs.length (j*CP) : ℕ) : ℤ) ∧
  (∀ z < c.tab, σ.mem z = σ0.mem z) ∧ r0 ⊆ r

set_option maxHeartbeats 16000000 in
theorem l2wjCols_iends {σ : State} {r : Set ℤ} {Ps : List L2wjRaw} {G : ℕ} {Rc : List ℕ}
    {Cs : List (ℕ × ℕ × ℕ)} {CP dd : ℕ} {gw : List ℤ} {rpp cp gp : ℕ}
    (st : L2wjSt c μ0 live0 σ r Ps G) (hsp : (lim.space : ℤ) ≤ lim.word)
    (hroom : c.tab+8*(Ps.length+(Cs.length+CP-1)/CP) ≤ lim.space)
    (h48 : σ.loc 48 = Cs.length) (h52 : σ.loc 52 = cp) (h47 : σ.loc 47 = Rc.length)
    (h51 : σ.loc 51 = rpp) (h24 : σ.loc 24 = dd) (h45 : σ.loc 45 = gp) (h27 : σ.loc 27 = CP)
    (hCP : 0 < CP)
    (hrows : ∀ a (h : a < Rc.length), μ0 (rpp+a) = Rc[a]) (hrb : rpp+Rc.length ≤ c.fr)
    (lr : oracleLightDenseSpan live0 rpp Rc.length)
    (hcols : ∀ b (h : b < Cs.length), Seg μ0 (cp+3*b)
      [(Cs[b].1 : ℤ),(Cs[b].2.1 : ℤ),(Cs[b].2.2 : ℤ)]) (hcb : cp+3*Cs.length ≤ c.fr)
    (lc : oracleLightDenseSpan live0 cp (3*Cs.length))
    (hgw : Seg σ.mem gp gw) (hgl : gw.length = 10) (hg1 : c.gbase ≤ gp) (hg2 : gp+10 ≤ G)
    (hGt : G ≤ c.tab) (lg : oracleLightDenseSpan r gp 10) :
    IEnds lim P d (.while (k 0 <' v 48) l2wjCol) σ r (l2wjColTime ((Cs.length+CP-1)/CP))
      (fun σ' r' => L2wjSt c μ0 live0 σ' r' (Ps ++ l2wjColJobs Rc Cs CP dd gw) G ∧
        (∀ y, y ≠ 48 → y ≠ 49 → y ≠ 50 → y ≠ 52 → σ'.loc y = σ.loc y) ∧
        (∀ z < c.tab, σ'.mem z = σ.mem z) ∧ r ⊆ r') := by
  have hft := c.fr_le_tab
  have hW : ∀ z ≤ lim.space, (z : ℤ) ≤ lim.word := fun z hz =>
    le_trans (by exact_mod_cast hz) hsp
  set nJ := (Cs.length+CP-1)/CP with hnJ
  have hmulJ := l2wj_nchunk_mul (L := Cs.length) hCP
  have hzero : (0 : ℤ) ≤ lim.word := hW 0 (Nat.zero_le _)
  have ht : l2wjColTime nJ = ∑ i ∈ Finset.range nJ, ((k 0 <' v 48).cost+1+(fun _ => 100) i) +
      ((k 0 <' v 48).cost+1) := by
    rw [l2wj_sum_const]; simp [l2wjColTime,Cond.cost,Expr.cost]
  rw [ht]
  refine IEnds.whileVar (L2wjColInv c μ0 live0 σ r Ps G Rc Cs cp CP dd gw) nJ (fun _ => 100)
    ⟨by simpa using st,fun _ _ _ _ _ => rfl,by simp [h48],by simp [h52],fun _ _ => rfl,le_rfl⟩
    ?_ ?_
  · intro i σ1 r1 hi ⟨i1,i2,i3,i4,i5,i6⟩
    have hiC : i*CP < Cs.length := (l2wj_nchunk hCP).mp hi
    have hmin : min Cs.length (i*CP) = i*CP := Nat.min_eq_right hiC.le
    rw [hmin] at i3 i4
    obtain ⟨cs1,cs2,cs3⟩ := ESR.lt_cond (lim := lim) (r := r1) (σ := σ1)
      (ESR.const (n := 0) hzero) (ESR.var i3)
    refine ⟨cs1,cs2.mpr (by push_cast; omega),cs3,?_⟩
    have hlen := List.length_append (as := Ps)
      (bs := (List.range i).map fun j => (⟨Rc,(Cs.drop (j*CP)).take CP,dd,gw⟩ : L2wjRaw))
    simp only [List.length_map,List.length_range] at hlen
    unfold l2wjCol
    refine IEnds.seq 6 (l2wj_min_iends (x := 49) i3 (by rw [i2 27 (by omega) (by omega) (by omega)
      (by omega),h27])) ?_ (by omega)
    rintro σ2 r2 ⟨a1,a2,a3,rfl⟩
    set J : L2wjRaw := ⟨Rc,(Cs.drop (i*CP)).take CP,dd,gw⟩ with hJ
    have hJc : J.cols.length = min CP (Cs.length-i*CP) := l2wj_chunk_len _ _ _
    have hst2 : L2wjSt c μ0 live0 σ2 r2
        (Ps ++ (List.range i).map fun j => ⟨Rc,(Cs.drop (j*CP)).take CP,dd,gw⟩) G := by
      obtain ⟨s1,s2,s3,s4,s5,s6⟩ := i1
      exact ⟨s1.keep fun y hy => by rw [a2 y (by omega)],by rw [a2 50 (by omega),s2],
        fun z hz => by rw [a3]; exact s3 z hz,s4,by rw [a3]; exact s5,s6⟩
    have l2 : ∀ y, y ≠ 48 → y ≠ 49 → y ≠ 50 → y ≠ 52 → σ2.loc y = σ.loc y := fun y h1 h2 h3 h4 => by
      rw [a2 y h2]; exact i2 y h1 h2 h3 h4
    refine IEnds.seq 80 (l2wjEmit_iends (J := J) (rpp := rpp) (cpp := cp+3*(i*CP)) (gp := gp) hst2 hsp
      (by rw [hlen]; nlinarith) (by rw [l2 51 (by omega) (by omega) (by omega) (by omega),h51])
      (by rw [l2 47 (by omega) (by omega) (by omega) (by omega),h47])
      (by rw [a2 52 (by omega),i4]) (by rw [a1,hJc,Nat.min_comm])
      (by rw [l2 24 (by omega) (by omega) (by omega) (by omega),h24])
      (by rw [l2 45 (by omega) (by omega) (by omega) (by omega),h45])
      (fun a => hrows a.val a.isLt) (fun b => ?_)
      (l2wj_seg_congr hgw fun j hj => by rw [a3,i5 _ (by rw [hgl] at hj; omega)]) hgl hrb ?_
      hg1 hg2 hGt lr ?_ (l2wj_span_mono lg i6)) ?_ (by omega)
    · have hb : b.val < min CP (Cs.length-i*CP) := lt_of_lt_of_eq b.isLt hJc
      have e : J.cols[b] = Cs[i*CP+b.val]'(by omega) := by
        simp only [hJ,Fin.getElem_fin,List.getElem_take,List.getElem_drop]
      rw [e]
      have := hcols (i*CP+b.val) (by omega)
      rwa [show cp+3*(i*CP+b.val) = cp+3*(i*CP)+3*b.val by ring] at this
    · rw [hJc]; have := Nat.min_le_right CP (Cs.length-i*CP); omega
    · rw [hJc]
      intro j h1 h2
      have := Nat.min_le_right CP (Cs.length-i*CP)
      have e := lc (3*(i*CP : ℕ)+j) (by omega) (by push_cast at h2 ⊢; omega)
      push_cast at e ⊢; rwa [add_assoc]
    rintro σ3 r3 ⟨b1,b2,b3,b4⟩
    have hnc : σ3.loc 49 = ((min (Cs.length-i*CP) CP : ℕ) : ℤ) := by rw [b2 49 (by omega),a1]
    have e48 : σ3.loc 48 = ((Cs.length-i*CP : ℕ) : ℤ) := by rw [b2 48 (by omega),a2 48 (by omega),i3]
    have e52 : σ3.loc 52 = ((cp+3*(i*CP) : ℕ) : ℤ) := by rw [b2 52 (by omega),a2 52 (by omega),i4]
    have hm1 := Nat.min_le_left (Cs.length-i*CP) CP
    have hm2 := Nat.min_le_right (Cs.length-i*CP) CP
    refine IEnds.setG (ESR.subN (ESR.var e48) (ESR.var hnc) hm1 (hW _ (by omega)))
      (by simp [Expr.cost]) fun σ4 d1 d2 d3 => ?_
    refine IEnds.set (e := v 52 +' k 3 *' v 49) ?_ ?_ (by simp [Expr.cost]) ?_
    · exact (ESR.addN (ESR.var (by rw [d2 52 (by omega)]; exact e52))
        (ESR.mulN (ESR.const (hW 3 (by omega))) (ESR.var (by rw [d2 49 (by omega)]; exact hnc))
        (hW _ (by omega))) (hW _ (by omega)) : ESR lim σ4 r3 _ _).1
    · exact (ESR.addN (ESR.var (by rw [d2 52 (by omega)]; exact e52))
        (ESR.mulN (ESR.const (hW 3 (by omega))) (ESR.var (by rw [d2 49 (by omega)]; exact hnc))
        (hW _ (by omega))) (hW _ (by omega)) : ESR lim σ4 r3 _ _).2.2
    have hv : Expr.val σ4 (v 52 +' k 3 *' v 49) = ((cp+3*(i*CP)+3*min (Cs.length-i*CP) CP : ℕ) : ℤ) := by
      simp only [Expr.val,Op.eval,d2 52 (by omega),d2 49 (by omega),e52,hnc]; push_cast; ring
    rw [hv]
    have hmin' : min Cs.length ((i+1)*CP) = i*CP+min (Cs.length-i*CP) CP := by
      rw [add_mul,one_mul]; omega
    refine ⟨⟨b1.1.keep fun y hy => by simp only [Function.update_apply]; rw [if_neg (by omega),d2 y (by omega)],
      by simp only [Function.update_apply]; rw [if_neg (by omega),d2 50 (by omega),b1.2.1]; simp,
      fun z hz => by simp only; rw [d3]; exact b1.2.2.1 z hz,b1.2.2.2.1,?_,b1.2.2.2.2.2⟩,
      fun y h1 h2 h3 h4 => ?_,?_,?_,fun z hz => ?_,i6.trans b4⟩
    · simp only
      rw [d3,List.range_succ,List.map_append,List.map_singleton,← List.append_assoc]
      exact b1.2.2.2.2.1
    · simp only [Function.update_apply]
      rw [if_neg h4,d2 y h1,b2 y h3,a2 y h2]; exact i2 y h1 h2 h3 h4
    · simp only [Function.update_apply]; rw [if_neg (by omega),d1,hmin']; push_cast; omega
    · simp only [Function.update_apply,if_pos rfl]; rw [hmin']; push_cast; ring
    · simp only; rw [d3,b3 z hz,a3]; exact i5 z hz
  · intro σ1 r1 ⟨i1,i2,i3,i4,i5,i6⟩
    have hmin : min Cs.length (nJ*CP) = Cs.length := Nat.min_eq_left hmulJ
    rw [hmin] at i3
    obtain ⟨cs1,cs2,cs3⟩ := ESR.lt_cond (lim := lim) (r := r1) (σ := σ1)
      (ESR.const (n := 0) hzero) (ESR.var i3)
    refine ⟨cs1,fun h => by have := cs2.mp h; push_cast at this; omega,cs3,?_,i2,i5,i6⟩
    simpa [l2wjColJobs] using i1

end Loops

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 index stage, jobs: the row-chunk loop and one item
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem L2wjCfg.slot_le_tab (c : L2wjCfg) {rem τ b run : ℕ} (hrem : rem ≤ c.Mh) (hτ : τ < 4*c.k)
    (hb : b < c.N) (hrun : run < c.runs) : c.slot rem τ b run+10 ≤ c.tab := by
  unfold L2wjCfg.slot L2wjCfg.tab L2wjCfg.Imax
  set A := rem*(4*c.k)+τ
  have h1 : A+1 ≤ (c.Mh+1)*(4*c.k) := by
    have : (rem+1)*(4*c.k) ≤ (c.Mh+1)*(4*c.k) := Nat.mul_le_mul_right _ (by omega)
    have e : (rem+1)*(4*c.k) = rem*(4*c.k)+4*c.k := by ring
    omega
  have h2 : A*c.N+b+1 ≤ (c.Mh+1)*(4*c.k)*c.N := by
    have := Nat.mul_le_mul_right c.N h1
    have e : (A+1)*c.N = A*c.N+c.N := by ring
    omega
  have h3 : (A*c.N+b)*c.runs+run+1 ≤ (c.Mh+1)*(4*c.k)*c.N*c.runs := by
    have := Nat.mul_le_mul_right c.runs h2
    have e : (A*c.N+b+1)*c.runs = (A*c.N+b)*c.runs+c.runs := by ring
    omega
  omega

section Loops

variable {lim : Limits} {P : Program} {d : ℕ} {c : L2wjCfg} {μ0 : ℕ → ℤ} {live0 : Set ℤ}

/-- The invariant of the row-chunk loop after `i` chunks. -/
def L2wjRowInv (c : L2wjCfg) (μ0 : ℕ → ℤ) (live0 : Set ℤ) (σ0 : State) (r0 : Set ℤ)
    (Ps : List L2wjRaw) (G : ℕ) (Rs : List ℕ) (Cs : List (ℕ × ℕ × ℕ)) (rbase RP CP dd : ℕ)
    (gw : List ℤ) (i : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  L2wjSt c μ0 live0 σ r (Ps ++ (List.range i).flatMap fun i =>
    l2wjColJobs ((Rs.drop (i*RP)).take RP) Cs CP dd gw) G ∧
  (∀ y, (y < 46 ∨ 52 < y) → σ.loc y = σ0.loc y) ∧
  σ.loc 46 = ((Rs.length-min Rs.length (i*RP) : ℕ) : ℤ) ∧
  σ.loc 51 = ((rbase+min Rs.length (i*RP) : ℕ) : ℤ) ∧
  (∀ z < c.tab, σ.mem z = σ0.mem z) ∧ r0 ⊆ r

set_option maxHeartbeats 16000000 in
theorem l2wjRows_iends {σ : State} {r : Set ℤ} {Ps : List L2wjRaw} {G : ℕ} {Rs : List ℕ}
    {Cs : List (ℕ × ℕ × ℕ)} {RP CP dd : ℕ} {gw : List ℤ} {rbase cp gp : ℕ}
    (st : L2wjSt c μ0 live0 σ r Ps G) (hsp : (lim.space : ℤ) ≤ lim.word)
    (hroom : c.tab+8*(Ps.length+(Rs.length+RP-1)/RP*((Cs.length+CP-1)/CP)) ≤ lim.space)
    (h46 : σ.loc 46 = Rs.length) (h51 : σ.loc 51 = rbase) (h26 : σ.loc 26 = RP)
    (h39 : σ.loc 39 = Cs.length) (h38 : σ.loc 38 = cp) (h24 : σ.loc 24 = dd) (h45 : σ.loc 45 = gp)
    (h27 : σ.loc 27 = CP) (hRP : 0 < RP) (hCP : 0 < CP)
    (hrows : ∀ a (h : a < Rs.length), μ0 (rbase+a) = Rs[a]) (hrb : rbase+Rs.length ≤ c.fr)
    (lr : oracleLightDenseSpan live0 rbase Rs.length)
    (hcols : ∀ b (h : b < Cs.length), Seg μ0 (cp+3*b)
      [(Cs[b].1 : ℤ),(Cs[b].2.1 : ℤ),(Cs[b].2.2 : ℤ)]) (hcb : cp+3*Cs.length ≤ c.fr)
    (lc : oracleLightDenseSpan live0 cp (3*Cs.length))
    (hgw : Seg σ.mem gp gw) (hgl : gw.length = 10) (hg1 : c.gbase ≤ gp) (hg2 : gp+10 ≤ G)
    (hGt : G ≤ c.tab) (lg : oracleLightDenseSpan r gp 10) :
    IEnds lim P d (.while (k 0 <' v 46) l2wjRow) σ r
      (l2wjRowTime ((Rs.length+RP-1)/RP) ((Cs.length+CP-1)/CP))
      (fun σ' r' => L2wjSt c μ0 live0 σ' r' (Ps ++ l2wjRowJobs Rs Cs RP CP dd gw) G ∧
        (∀ y, (y < 46 ∨ 52 < y) → σ'.loc y = σ.loc y) ∧
        (∀ z < c.tab, σ'.mem z = σ.mem z) ∧ r ⊆ r') := by
  have hft := c.fr_le_tab
  have hW : ∀ z ≤ lim.space, (z : ℤ) ≤ lim.word := fun z hz =>
    le_trans (by exact_mod_cast hz) hsp
  set nI := (Rs.length+RP-1)/RP with hnI
  set nJ := (Cs.length+CP-1)/CP with hnJ
  have hmulI := l2wj_nchunk_mul (L := Rs.length) hRP
  have hzero : (0 : ℤ) ≤ lim.word := hW 0 (Nat.zero_le _)
  have ht : l2wjRowTime nI nJ = ∑ i ∈ Finset.range nI, ((k 0 <' v 46).cost+1+(fun _ => l2wjColTime nJ+30) i) +
      ((k 0 <' v 46).cost+1) := by
    rw [l2wj_sum_const]; simp only [l2wjRowTime,Cond.cost,Expr.cost]; ring
  rw [ht]
  refine IEnds.whileVar (L2wjRowInv c μ0 live0 σ r Ps G Rs Cs rbase RP CP dd gw) nI
    (fun _ => l2wjColTime nJ+30)
    ⟨by simpa using st,fun _ _ => rfl,by simp [h46],by simp [h51],fun _ _ => rfl,le_rfl⟩ ?_ ?_
  · intro i σ1 r1 hi ⟨i1,i2,i3,i4,i5,i6⟩
    have hiR : i*RP < Rs.length := (l2wj_nchunk hRP).mp hi
    have hmin : min Rs.length (i*RP) = i*RP := Nat.min_eq_right hiR.le
    rw [hmin] at i3 i4
    obtain ⟨cs1,cs2,cs3⟩ := ESR.lt_cond (lim := lim) (r := r1) (σ := σ1)
      (ESR.const (n := 0) hzero) (ESR.var i3)
    refine ⟨cs1,cs2.mpr (by push_cast; omega),cs3,?_⟩
    have hlen : (Ps ++ (List.range i).flatMap fun i =>
        l2wjColJobs ((Rs.drop (i*RP)).take RP) Cs CP dd gw).length = Ps.length+i*nJ := by
      rw [List.length_append,l2wj_flatMap_len (α := ℕ) _ fun i => l2wjColJobs_len _ _ _ _ _]
    have hinJ : (i+1)*nJ ≤ nI*nJ := Nat.mul_le_mul_right _ hi
    rw [add_mul,one_mul] at hinJ
    unfold l2wjRow
    have l26 : σ1.loc 26 = RP := by rw [i2 26 (by omega),h26]
    refine IEnds.seq 6 (l2wj_min_iends (x := 47) i3 l26) ?_ (by omega)
    rintro σ2 r2 ⟨a1,a2,a3,a4⟩
    rw [a4]
    have l2 : ∀ y, (y < 46 ∨ 52 < y) → σ2.loc y = σ.loc y := fun y hy => by
      rw [a2 y (by omega)]; exact i2 y hy
    have hst2 := i1
    obtain ⟨s1,s2,s3,s4,s5,s6⟩ := i1
    refine IEnds.setG (ESR.var (l2 39 (by omega) ▸ h39 : σ2.loc 39 = Cs.length))
      (by simp [Expr.cost]) fun σ3 b1 b2 b3 => ?_
    refine IEnds.setG (ESR.var (by rw [b2 38 (by omega),l2 38 (by omega)]; exact h38 :
      σ3.loc 38 = ((cp : ℕ) : ℤ))) (by simp [Expr.cost]) fun σ4 c1 c2 c3 => ?_
    set Rc := (Rs.drop (i*RP)).take RP with hRc
    have hRcl : Rc.length = min RP (Rs.length-i*RP) := l2wj_chunk_len _ _ _
    have hst4 : L2wjSt c μ0 live0 σ4 r1 (Ps ++ (List.range i).flatMap fun i =>
        l2wjColJobs ((Rs.drop (i*RP)).take RP) Cs CP dd gw) G :=
      ⟨s1.keep fun y hy => by rw [c2 y (by omega),b2 y (by omega),a2 y (by omega)],
        by rw [c2 50 (by omega),b2 50 (by omega),a2 50 (by omega),s2],
        fun z hz => by rw [c3,b3,a3]; exact s3 z hz,s4,by rw [c3,b3,a3]; exact s5,s6⟩
    have l4 : ∀ y, (y < 46 ∨ 52 < y) → σ4.loc y = σ.loc y := fun y hy => by
      rw [c2 y (by omega),b2 y (by omega)]; exact l2 y hy
    have m4 : ∀ z < c.tab, σ4.mem z = σ.mem z := fun z hz => by rw [c3,b3,a3]; exact i5 z hz
    refine IEnds.seq (l2wjColTime nJ) (l2wjCols_iends (Rc := Rc) (Cs := Cs) (CP := CP) (dd := dd)
      (gw := gw) (rpp := rbase+i*RP) (cp := cp) (gp := gp) hst4 hsp (by rw [hlen]; nlinarith)
      (by rw [c2 48 (by omega),b1]) c1
      (by rw [c2 47 (by omega),b2 47 (by omega),a1,hRcl,Nat.min_comm])
      (by rw [c2 51 (by omega),b2 51 (by omega),a2 51 (by omega),i4])
      (by rw [l4 24 (by omega),h24]) (by rw [l4 45 (by omega),h45]) (by rw [l4 27 (by omega),h27])
      hCP (fun a ha => ?_) ?_ ?_ hcols hcb lc
      (l2wj_seg_congr hgw fun j hj => by rw [m4 _ (by rw [hgl] at hj; omega)]) hgl hg1 hg2 hGt
      (l2wj_span_mono lg i6)) ?_ (by simp only [Expr.cost]; omega)
    · have ha' : a < min RP (Rs.length-i*RP) := lt_of_lt_of_eq ha hRcl
      have e : Rc[a] = Rs[i*RP+a]'(by omega) := by
        simp only [hRc,List.getElem_take,List.getElem_drop]
      rw [e,show rbase+i*RP+a = rbase+(i*RP+a) by ring]
      exact hrows _ _
    · rw [hRcl]; have := Nat.min_le_right RP (Rs.length-i*RP); omega
    · rw [hRcl]
      intro j h1 h2
      have := Nat.min_le_right RP (Rs.length-i*RP)
      have e := lr ((i*RP : ℕ)+j) (by omega) (by push_cast at h2 ⊢; omega)
      push_cast at e ⊢; rwa [add_assoc]
    rintro σ5 r5 ⟨e1,e2,e3,e4⟩
    have hnr : σ5.loc 47 = ((min (Rs.length-i*RP) RP : ℕ) : ℤ) := by
      rw [e2 47 (by omega) (by omega) (by omega) (by omega),c2 47 (by omega),b2 47 (by omega),a1]
    have e46 : σ5.loc 46 = ((Rs.length-i*RP : ℕ) : ℤ) := by
      rw [e2 46 (by omega) (by omega) (by omega) (by omega),c2 46 (by omega),b2 46 (by omega),
        a2 46 (by omega),i3]
    have e51 : σ5.loc 51 = ((rbase+i*RP : ℕ) : ℤ) := by
      rw [e2 51 (by omega) (by omega) (by omega) (by omega),c2 51 (by omega),b2 51 (by omega),
        a2 51 (by omega),i4]
    have hm1 := Nat.min_le_left (Rs.length-i*RP) RP
    have hm2 := Nat.min_le_right (Rs.length-i*RP) RP
    refine IEnds.setG (ESR.subN (ESR.var e46) (ESR.var hnr) hm1 (hW _ (by omega)))
      (by simp [Expr.cost]) fun σ6 d1 d2 d3 => ?_
    have hE : ESR lim σ6 r5 (v 51 +' v 47) ((rbase+i*RP+min (Rs.length-i*RP) RP : ℕ) : ℤ) :=
      ESR.addN (ESR.var (by rw [d2 51 (by omega)]; exact e51))
        (ESR.var (by rw [d2 47 (by omega)]; exact hnr)) (hW _ (by omega))
    refine IEnds.set hE.1 hE.2.2 (by simp [Expr.cost]) ?_
    rw [hE.2.1]
    have hmin' : min Rs.length ((i+1)*RP) = i*RP+min (Rs.length-i*RP) RP := by
      rw [add_mul,one_mul]; omega
    refine ⟨⟨e1.1.keep fun y hy => by simp only [Function.update_apply]; rw [if_neg (by omega),d2 y (by omega)],
      by simp only [Function.update_apply]; rw [if_neg (by omega),d2 50 (by omega),e1.2.1,
        List.range_succ,List.flatMap_append,List.flatMap_singleton,← List.append_assoc],
      fun z hz => by simp only; rw [d3]; exact e1.2.2.1 z hz,e1.2.2.2.1,?_,e1.2.2.2.2.2⟩,
      fun y hy => ?_,?_,?_,fun z hz => ?_,i6.trans e4⟩
    · simp only
      rw [d3,List.range_succ,List.flatMap_append,List.flatMap_singleton,← List.append_assoc]
      exact e1.2.2.2.2.1
    · simp only [Function.update_apply]
      rw [if_neg (by omega),d2 y (by omega),e2 y (by omega) (by omega) (by omega) (by omega)]
      exact l4 y hy
    · simp only [Function.update_apply]; rw [if_neg (by omega),d1,hmin']; push_cast; omega
    · simp only [Function.update_apply,if_pos rfl]; rw [hmin']; push_cast; ring
    · simp only; rw [d3,e3 z hz]; exact m4 z hz
  · intro σ1 r1 ⟨i1,i2,i3,i4,i5,i6⟩
    have hmin : min Rs.length (nI*RP) = Rs.length := Nat.min_eq_left hmulI
    rw [hmin] at i3
    obtain ⟨cs1,cs2,cs3⟩ := ESR.lt_cond (lim := lim) (r := r1) (σ := σ1)
      (ESR.const (n := 0) hzero) (ESR.var i3)
    refine ⟨cs1,fun h => by have := cs2.mp h; push_cast at this; omega,cs3,?_,i2,i5,i6⟩
    simpa [l2wjRowJobs] using i1

/-- The slot expression has the slot as value. -/
theorem l2wjSlotE_esr {σ : State} {r : Set ℤ} {rem τ b run : ℕ} (hR : c.Regs σ)
    (hsp : (lim.space : ℤ) ≤ lim.word) (hroom : c.tab ≤ lim.space)
    (h21 : σ.loc 21 = rem) (h34 : σ.loc 34 = τ) (h40 : σ.loc 40 = b) (h44 : σ.loc 44 = run)
    (hrem : rem ≤ c.Mh) (hτ : τ < 4*c.k) (hb : b < c.N) (hrun : run < c.runs) :
    ESR lim σ r l2wjSlotE ((c.slot rem τ b run : ℕ) : ℤ) := by
  have hW : ∀ z ≤ lim.space, (z : ℤ) ≤ lim.word := fun z hz =>
    le_trans (by exact_mod_cast hz) hsp
  have hst := c.slot_le_tab hrem hτ hb hrun
  have hN : 1 ≤ c.N := by omega
  have hr1 : 1 ≤ c.runs := by unfold L2wjCfg.runs; omega
  set A := rem*(4*c.k)+τ
  have hA : A ≤ A*c.N := Nat.le_mul_of_pos_right _ hN
  set B := A*c.N+b
  have hB : B ≤ B*c.runs := Nat.le_mul_of_pos_right _ hr1
  set C := B*c.runs+run
  have hslot : c.slot rem τ b run = c.gbase+10*C := rfl
  have h4k : 4*c.k ≤ c.tab := by
    have h1 : 4*c.k ≤ (c.Mh+1)*(4*c.k) := Nat.le_mul_of_pos_left _ (by omega)
    have h2 : (c.Mh+1)*(4*c.k) ≤ (c.Mh+1)*(4*c.k)*c.N := Nat.le_mul_of_pos_right _ hN
    have h3 : (c.Mh+1)*(4*c.k)*c.N ≤ (c.Mh+1)*(4*c.k)*c.N*c.runs := Nat.le_mul_of_pos_right _ hr1
    have : c.tab = c.gbase+10*((c.Mh+1)*(4*c.k)*c.N*c.runs) := rfl
    omega
  have hRk : rem*(4*c.k) ≤ A := Nat.le_add_right _ _
  rw [hslot]
  exact ESR.addN (ESR.var hR.l17) (ESR.mulN (ESR.const (hW 10 (by omega)))
    (ESR.addN (ESR.mulN (ESR.addN (ESR.mulN (ESR.addN (ESR.mulN (ESR.var h21)
      (ESR.mulN (ESR.const (hW 4 (by omega))) (ESR.var hR.l9) (hW _ (by omega))) (hW _ (by omega)))
      (ESR.var h34) (hW _ (by omega))) (ESR.var hR.l6) (hW _ (by omega))) (ESR.var h40)
      (hW _ (by omega))) (ESR.var hR.l15) (hW _ (by omega))) (ESR.var h44) (hW _ (by omega)))
    (hW _ (by omega))) (hW _ (by omega))

set_option maxHeartbeats 16000000 in
theorem l2wjItem_iends {σ : State} {r : Set ℤ} {Ps : List L2wjRaw} {G : ℕ} {Rs : List ℕ}
    {Cs : List (ℕ × ℕ × ℕ)} {RP CP dd rem τ b run q πp o0 cp st : ℕ} {sw ow : ℤ}
    (sT : L2wjSt c μ0 live0 σ r Ps G) (hsp : (lim.space : ℤ) ≤ lim.word)
    (hroom : c.tab+8*(Ps.length+(Rs.length+RP-1)/RP*((Cs.length+CP-1)/CP)) ≤ lim.space)
    (h21 : σ.loc 21 = rem) (h34 : σ.loc 34 = τ) (h40 : σ.loc 40 = b) (h44 : σ.loc 44 = run)
    (h42 : σ.loc 42 = Rs.length) (h35 : σ.loc 35 = πp) (h41 : σ.loc 41 = o0) (h43 : σ.loc 43 = q)
    (h31 : σ.loc 31 = sw) (h32 : σ.loc 32 = ow) (h33 : σ.loc 33 = st)
    (h39 : σ.loc 39 = Cs.length) (h38 : σ.loc 38 = cp) (h24 : σ.loc 24 = dd) (h26 : σ.loc 26 = RP)
    (h27 : σ.loc 27 = CP)
    (hrem : rem ≤ c.Mh) (hτ : τ < 4*c.k) (hb : b < c.N) (hrun : run < c.runs)
    (hG : G ≤ c.slot rem τ b run) (hq : q < c.N)
    (htl : ∀ j < c.S, ((c.pt+q*c.S+j : ℕ) : ℤ) ∈ live0) (htb : c.pt+c.N*c.S ≤ c.fr)
    (hRP : 0 < RP) (hCP : 0 < CP)
    (hrows : ∀ a (h : a < Rs.length), μ0 (πp+o0+a) = Rs[a]) (hrb : πp+o0+Rs.length ≤ c.fr)
    (lr : oracleLightDenseSpan live0 (πp+o0) Rs.length)
    (hcols : ∀ b (h : b < Cs.length), Seg μ0 (cp+3*b)
      [(Cs[b].1 : ℤ),(Cs[b].2.1 : ℤ),(Cs[b].2.2 : ℤ)]) (hcb : cp+3*Cs.length ≤ c.fr)
    (lc : oracleLightDenseSpan live0 cp (3*Cs.length)) :
    IEnds lim P d l2wjItem σ r (l2wjItemTime ((Rs.length+RP-1)/RP) ((Cs.length+CP-1)/CP))
      (fun σ' r' => L2wjSt c μ0 live0 σ' r'
        (Ps ++ l2wjRowJobs Rs Cs RP CP dd (c.gwOf μ0 q run sw ow rem st τ)) (c.slot rem τ b run+10) ∧
        (∀ y, (y < 45 ∨ 52 < y) → σ'.loc y = σ.loc y) ∧ r ⊆ r') := by
  have hft := c.fr_le_tab
  have hW : ∀ z ≤ lim.space, (z : ℤ) ≤ lim.word := fun z hz =>
    le_trans (by exact_mod_cast hz) hsp
  have hst := c.slot_le_tab hrem hτ hb hrun
  have hR := sT.1
  unfold l2wjItem
  refine IEnds.setG (l2wjSlotE_esr hR hsp (by omega) h21 h34 h40 h44 hrem hτ hb hrun)
    (by simp [Expr.cost,l2wjSlotE,l2wjItemTime]) fun σ1 a1 a2 a3 => ?_
  have st1 : L2wjSt c μ0 live0 σ1 r Ps G := by
    obtain ⟨s1,s2,s3,s4,s5,s6⟩ := sT
    exact ⟨s1.keep fun y hy => a2 y (by omega),by rw [a2 50 (by omega),s2],
      fun z hz => by rw [a3]; exact s3 z hz,s4,by rw [a3]; exact s5,s6⟩
  have l1 : ∀ y, y ≠ 45 → σ1.loc y = σ.loc y := a2
  refine IEnds.seq 90 (l2wjGroup_iends (gp := c.slot rem τ b run) (q := q) (run := run) (rem := rem)
    (st := st) (τ := τ) (sw := sw) (ow := ow) st1 hsp (by omega) a1 (by rw [l1 43 (by omega),h43])
    (by rw [l1 44 (by omega),h44]) (by rw [l1 31 (by omega),h31]) (by rw [l1 32 (by omega),h32])
    (by rw [l1 21 (by omega),h21]) (by rw [l1 33 (by omega),h33]) (by rw [l1 34 (by omega),h34])
    hq hτ htl htb hG hst) ?_ (by simp [Expr.cost,l2wjSlotE,l2wjItemTime])
  rintro σ2 r2 ⟨g1,g2,g3,g4,g5,g6⟩
  have l2 : ∀ y, y ≠ 45 → σ2.loc y = σ.loc y := fun y hy => by rw [g4]; exact l1 y hy
  refine IEnds.setG (ESR.var (by rw [l2 42 (by omega),h42] : σ2.loc 42 = ((Rs.length : ℕ) : ℤ)))
    (by simp [Expr.cost,l2wjSlotE,l2wjItemTime]) fun σ3 b1 b2 b3 => ?_
  have hE : ESR lim σ3 r2 (v 35 +' v 41) ((πp+o0 : ℕ) : ℤ) :=
    ESR.addN (ESR.var (by rw [b2 35 (by omega),l2 35 (by omega),h35]))
      (ESR.var (by rw [b2 41 (by omega),l2 41 (by omega),h41])) (hW _ (by omega))
  refine IEnds.setG hE (by simp [Expr.cost,l2wjSlotE,l2wjItemTime]) fun σ4 c1 c2 c3 => ?_
  have l4 : ∀ y, y ≠ 45 → y ≠ 46 → y ≠ 51 → σ4.loc y = σ.loc y := fun y h1 h2 h3 => by
    rw [c2 y h3,b2 y h2]; exact l2 y h1
  have st4 : L2wjSt c μ0 live0 σ4 r2 Ps (c.slot rem τ b run+10) := by
    obtain ⟨s1,s2,s3,s4,s5,s6⟩ := g1
    exact ⟨s1.keep fun y hy => by rw [c2 y (by omega),b2 y (by omega)],
      by rw [c2 50 (by omega),b2 50 (by omega),s2],
      fun z hz => by rw [c3,b3]; exact s3 z hz,s4,by rw [c3,b3]; exact s5,s6⟩
  refine IEnds.mono (l2wjRows_iends (Rs := Rs) (Cs := Cs) (RP := RP) (CP := CP) (dd := dd)
    (gw := c.gwOf μ0 q run sw ow rem st τ) (rbase := πp+o0) (cp := cp) (gp := c.slot rem τ b run)
    st4 hsp hroom (by rw [c2 46 (by omega),b1]) c1 (by rw [l4 26 (by omega) (by omega) (by omega),h26])
    (by rw [l4 39 (by omega) (by omega) (by omega),h39]) (by rw [l4 38 (by omega) (by omega) (by omega),h38])
    (by rw [l4 24 (by omega) (by omega) (by omega),h24])
    (by rw [c2 45 (by omega),b2 45 (by omega),g4,a1])
    (by rw [l4 27 (by omega) (by omega) (by omega),h27]) hRP hCP hrows hrb lr hcols hcb lc
    (by rw [c3,b3]; exact g2) (by simp [L2wjCfg.gwOf]) (by unfold L2wjCfg.slot; omega) le_rfl hst g3)
    (by simp [Expr.cost,l2wjSlotE,l2wjItemTime]) ?_
  rintro σ5 r5 ⟨e1,e2,e3,e4⟩
  refine ⟨e1,fun y hy => ?_,g6.trans e4⟩
  rw [e2 y (by omega)]
  exact l4 y (by omega) (by omega) (by omega)

end Loops

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 index stage, jobs: the input tables read through the memory, the run loop and one bucket
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace L2wjCfg

variable (c : L2wjCfg)

/-! ## The input tables -/

/-- Bucket header `[πp, nb, op]` of round `τ` at `bt+3τ`. -/
def πp (μ : ℕ → ℤ) (τ : ℕ) : ℕ := l2wjW μ (c.bt+3*τ)
def nb (μ : ℕ → ℤ) (τ : ℕ) : ℕ := l2wjW μ (c.bt+3*τ+1)
def op (μ : ℕ → ℤ) (τ : ℕ) : ℕ := l2wjW μ (c.bt+3*τ+2)
/-- Offset `b` of round `τ`. -/
def off (μ : ℕ → ℤ) (τ b : ℕ) : ℕ := l2wjW μ (c.op μ τ+b)
/-- First pair of bucket `b`. -/
def q0 (μ : ℕ → ℤ) (τ b : ℕ) : ℕ := l2wjW μ (c.πp μ τ+c.off μ τ b)
/-- Class header address of `(rem, u)`. -/
def kap (rem u : ℕ) : ℕ := c.ct+2*(rem+(c.Mh+1)*u)
def cpo (μ : ℕ → ℤ) (rem u : ℕ) : ℕ := l2wjW μ (c.kap rem u)
def clen (μ : ℕ → ℤ) (rem u : ℕ) : ℕ := l2wjW μ (c.kap rem u+1)
/-- The class list of `(rem, u)` read from the memory. -/
def colsM (μ : ℕ → ℤ) (rem u : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (c.clen μ rem u)).map fun b =>
    (l2wjW μ (c.cpo μ rem u+3*b),l2wjW μ (c.cpo μ rem u+3*b+1),l2wjW μ (c.cpo μ rem u+3*b+2))
/-- The side and opposite-axis words of round `τ`. -/
def sideW (τ : ℕ) : ℤ := if τ/c.k < 2 then 0 else 1
def oppW (τ : ℕ) : ℤ := ((τ/c.k : ℕ) : ℤ)-2*c.sideW τ

/-- The jobs of item `(rem, τ, b, run)` (depth data `dd, RP, CP` of `rem`). -/
def itemJobs (μ : ℕ → ℤ) (dd RP CP rem τ b run : ℕ) : List L2wjRaw :=
  l2wjRowJobs (l2wjRows μ c.bt τ b) (c.colsM μ rem (τ/c.k)) RP CP dd
    (c.gwOf μ (c.q0 μ τ b) run (c.sideW τ) (c.oppW τ) rem (τ%c.k) τ)

/-- The jobs of bucket `b`. -/
def bJobs (μ : ℕ → ℤ) (dd RP CP rem τ b : ℕ) : List L2wjRaw :=
  (List.range c.runs).flatMap (c.itemJobs μ dd RP CP rem τ b)

/-- What the jobs body needs from the input tables (below `fr`, live, nonnegative). -/
structure InOk (μ : ℕ → ℤ) (live : Set ℤ) : Prop where
  hdr : ∀ τ < 4*c.k, ∀ i < 3, 0 ≤ μ (c.bt+3*τ+i) ∧ ((c.bt+3*τ+i : ℕ) : ℤ) ∈ live
  hdrb : c.bt+12*c.k ≤ c.fr
  offs : ∀ τ < 4*c.k, ∀ b ≤ c.nb μ τ, 0 ≤ μ (c.op μ τ+b) ∧ ((c.op μ τ+b : ℕ) : ℤ) ∈ live
  offb : ∀ τ < 4*c.k, c.op μ τ+c.nb μ τ+1 ≤ c.fr
  off0 : ∀ τ < 4*c.k, c.off μ τ 0 = 0
  offN : ∀ τ < 4*c.k, c.off μ τ (c.nb μ τ) = c.N
  offinc : ∀ τ < 4*c.k, ∀ b < c.nb μ τ, c.off μ τ b < c.off μ τ (b+1)
  perm : ∀ τ < 4*c.k, ∀ i < c.N, 0 ≤ μ (c.πp μ τ+i) ∧ ((c.πp μ τ+i : ℕ) : ℤ) ∈ live ∧
    l2wjW μ (c.πp μ τ+i) < c.N
  permb : ∀ τ < 4*c.k, c.πp μ τ+c.N ≤ c.fr
  cls : ∀ rem ≤ c.Mh, ∀ u < 4, 0 ≤ μ (c.kap rem u) ∧ 0 ≤ μ (c.kap rem u+1) ∧
    ((c.kap rem u : ℕ) : ℤ) ∈ live ∧ ((c.kap rem u+1 : ℕ) : ℤ) ∈ live
  clsb : c.ct+2*(4*(c.Mh+1)) ≤ c.fr
  clsd : ∀ rem ≤ c.Mh, ∀ u < 4, c.cpo μ rem u+3*c.clen μ rem u ≤ c.fr ∧
    ∀ j < 3*c.clen μ rem u, 0 ≤ μ (c.cpo μ rem u+j) ∧ ((c.cpo μ rem u+j : ℕ) : ℤ) ∈ live
  tab : ∀ q < c.N, ∀ j < c.S, ((c.pt+q*c.S+j : ℕ) : ℤ) ∈ live
  tabb : c.pt+c.N*c.S ≤ c.fr

variable {c}

theorem l2wjW_eq {μ : ℕ → ℤ} {z : ℕ} (h : 0 ≤ μ z) : μ z = (l2wjW μ z : ℤ) := by
  simp [l2wjW,Int.toNat_of_nonneg h]

theorem InOk.off_mono {μ : ℕ → ℤ} {live : Set ℤ} (h : c.InOk μ live) {τ : ℕ} (hτ : τ < 4*c.k)
    {b b' : ℕ} (hb : b ≤ b') (hb' : b' ≤ c.nb μ τ) : c.off μ τ b ≤ c.off μ τ b' :=
  l2wj_off_mono (h.offinc τ hτ) hb hb'

theorem InOk.off_le {μ : ℕ → ℤ} {live : Set ℤ} (h : c.InOk μ live) {τ : ℕ} (hτ : τ < 4*c.k)
    {b : ℕ} (hb : b ≤ c.nb μ τ) : c.off μ τ b ≤ c.N := by
  rw [← h.offN τ hτ]; exact h.off_mono hτ hb le_rfl

theorem InOk.nb_le {μ : ℕ → ℤ} {live : Set ℤ} (h : c.InOk μ live) {τ : ℕ} (hτ : τ < 4*c.k) :
    c.nb μ τ ≤ c.N := by
  have : ∀ b ≤ c.nb μ τ, b ≤ c.off μ τ b := by
    intro b hb
    induction b with
    | zero => exact Nat.zero_le _
    | succ b ih => have := h.offinc τ hτ b (by omega); have := ih (by omega); omega
  have := this _ le_rfl
  rw [h.offN τ hτ] at this; exact this

/-- The rows of bucket `b` sit at `πp+off b`. -/
theorem InOk.rows {μ : ℕ → ℤ} {live : Set ℤ} (h : c.InOk μ live) {τ b : ℕ} (hτ : τ < 4*c.k)
    (hb : b < c.nb μ τ) :
    (l2wjRows μ c.bt τ b).length = c.off μ τ (b+1)-c.off μ τ b ∧
    (∀ a (ha : a < (l2wjRows μ c.bt τ b).length),
      μ (c.πp μ τ+c.off μ τ b+a) = ((l2wjRows μ c.bt τ b)[a] : ℤ)) ∧
    c.πp μ τ+c.off μ τ b+(l2wjRows μ c.bt τ b).length ≤ c.fr ∧
    oracleLightDenseSpan live (c.πp μ τ+c.off μ τ b) (l2wjRows μ c.bt τ b).length := by
  have hl : (l2wjRows μ c.bt τ b).length = c.off μ τ (b+1)-c.off μ τ b := by simp [l2wjRows,off,op]
  have h1 := h.off_le hτ (b := b+1) (by omega)
  have h2 := h.offinc τ hτ b hb
  have hpb := h.permb τ hτ
  refine ⟨hl,fun a ha => ?_,by rw [hl]; omega,fun i h1' h2' => ?_⟩
  · rw [hl] at ha
    have hp := h.perm τ hτ (c.off μ τ b+a) (by omega)
    rw [show c.πp μ τ+c.off μ τ b+a = c.πp μ τ+(c.off μ τ b+a) by ring,l2wjW_eq hp.1]
    simp [l2wjRows,πp,off,op]
  · obtain ⟨i,rfl⟩ := Int.eq_ofNat_of_zero_le h1'
    rw [hl] at h2'
    have hp := h.perm τ hτ (c.off μ τ b+i) (by push_cast at h2'; omega)
    push_cast at hp ⊢
    rw [add_assoc]; exact hp.2.1

/-- The class list of `(rem, u)` sits at `cpo`. -/
theorem InOk.cols {μ : ℕ → ℤ} {live : Set ℤ} (h : c.InOk μ live) {rem u : ℕ} (hrem : rem ≤ c.Mh)
    (hu : u < 4) :
    (c.colsM μ rem u).length = c.clen μ rem u ∧
    (∀ b (hb : b < (c.colsM μ rem u).length), Seg μ (c.cpo μ rem u+3*b)
      [((c.colsM μ rem u)[b].1 : ℤ),((c.colsM μ rem u)[b].2.1 : ℤ),((c.colsM μ rem u)[b].2.2 : ℤ)]) ∧
    c.cpo μ rem u+3*(c.colsM μ rem u).length ≤ c.fr ∧
    oracleLightDenseSpan live (c.cpo μ rem u) (3*(c.colsM μ rem u).length) := by
  have hl : (c.colsM μ rem u).length = c.clen μ rem u := by simp [colsM]
  obtain ⟨hb,hd⟩ := h.clsd rem hrem u hu
  refine ⟨hl,fun b hb' => ?_,by rw [hl]; exact hb,fun i h1 h2 => ?_⟩
  · rw [hl] at hb'
    intro i hi
    simp only [List.length_cons,List.length_nil] at hi
    have e : ∀ j < 3, μ (c.cpo μ rem u+3*b+j) = (l2wjW μ (c.cpo μ rem u+3*b+j) : ℤ) := fun j hj => by
      have := (hd (3*b+j) (by omega)).1
      rw [← add_assoc] at this
      exact l2wjW_eq this
    interval_cases i
    · simpa [colsM] using e 0 (by omega)
    · simpa [colsM] using e 1 (by omega)
    · simpa [colsM] using e 2 (by omega)
  · obtain ⟨i,rfl⟩ := Int.eq_ofNat_of_zero_le h1
    rw [hl] at h2
    have := (hd i (by push_cast at h2; omega)).2
    push_cast at this ⊢; exact this

end L2wjCfg

section Loops

variable {lim : Limits} {P : Program} {d : ℕ} {c : L2wjCfg} {μ0 : ℕ → ℤ} {live0 : Set ℤ}

/-- The time of one bucket. -/
def l2wjBktTime (runs nI nJ : ℕ) : ℕ := runs*(l2wjItemTime nI nJ+8)+30

set_option maxHeartbeats 16000000 in
theorem l2wjBkt_iends {σ : State} {r : Set ℤ} {Ps : List L2wjRaw} {G dd RP CP rem τ b : ℕ}
    (sT : L2wjSt c μ0 live0 σ r Ps G) (inp : c.InOk μ0 live0) (hsp : (lim.space : ℤ) ≤ lim.word)
    (hroom : c.tab+8*(Ps.length+(c.bJobs μ0 dd RP CP rem τ b).length) ≤ lim.space)
    (h21 : σ.loc 21 = rem) (h34 : σ.loc 34 = τ) (h40 : σ.loc 40 = b)
    (h35 : σ.loc 35 = c.πp μ0 τ) (h37 : σ.loc 37 = c.op μ0 τ)
    (h31 : σ.loc 31 = c.sideW τ) (h32 : σ.loc 32 = c.oppW τ) (h33 : σ.loc 33 = ((τ%c.k : ℕ) : ℤ))
    (h39 : σ.loc 39 = c.clen μ0 rem (τ/c.k)) (h38 : σ.loc 38 = c.cpo μ0 rem (τ/c.k))
    (h24 : σ.loc 24 = dd) (h26 : σ.loc 26 = RP) (h27 : σ.loc 27 = CP)
    (hrem : rem ≤ c.Mh) (hτ : τ < 4*c.k) (hb : b < c.nb μ0 τ) (hG : G ≤ c.slot rem τ b 0)
    (hRP : 0 < RP) (hCP : 0 < CP) :
    IEnds lim P d l2wjBkt σ r
      (l2wjBktTime c.runs ((c.off μ0 τ (b+1)-c.off μ0 τ b+RP-1)/RP)
        ((c.clen μ0 rem (τ/c.k)+CP-1)/CP))
      (fun σ' r' => L2wjSt c μ0 live0 σ' r' (Ps ++ c.bJobs μ0 dd RP CP rem τ b)
        (c.slot rem τ (b+1) 0) ∧ (∀ y, (y < 41 ∨ 52 < y) → σ'.loc y = σ.loc y) ∧ r ⊆ r') := by
  have hft := c.fr_le_tab
  have hW : ∀ z ≤ lim.space, (z : ℤ) ≤ lim.word := fun z hz =>
    le_trans (by exact_mod_cast hz) hsp
  have hR := sT.1
  have hk : 0 < c.k := by omega
  have hu : τ/c.k < 4 := (Nat.div_lt_iff_lt_mul hk).mpr (by omega)
  have hnbN := inp.nb_le hτ
  have hbN : b < c.N := by omega
  obtain ⟨rl,rv,rb,rlive⟩ := inp.rows hτ hb
  obtain ⟨cl,cv,cb,clive⟩ := inp.cols hrem hu
  have hof := inp.offs τ hτ b (by omega)
  have hof1 := inp.offs τ hτ (b+1) (by omega)
  have hob := inp.offb τ hτ
  have hoN := inp.off_le hτ (b := b+1) (by omega)
  have hinc := inp.offinc τ hτ b hb
  have hpb := inp.permb τ hτ
  have hq := inp.perm τ hτ (c.off μ0 τ b) (by omega)
  set nI := (c.off μ0 τ (b+1)-c.off μ0 τ b+RP-1)/RP
  set nJ := (c.clen μ0 rem (τ/c.k)+CP-1)/CP
  have hmem := sT.2.2.1
  have hlive := sT.2.2.2.1
  unfold l2wjBkt
  -- o0 = off b
  have e41 : ESR lim σ r (M (v 37 +' v 40)) ((c.off μ0 τ b : ℕ) : ℤ) :=
    ESR.load (ESR.addN (ESR.var h37) (ESR.var h40) (hW _ (by omega))) (by omega)
      (by rw [hmem _ (by omega)]; exact L2wjCfg.l2wjW_eq hof.1) (hlive hof.2)
  refine IEnds.setG e41 (by simp [Expr.cost,l2wjBktTime]) fun σ1 a1 a2 a3 => ?_
  have e42 : ESR lim σ1 r (M (v 37 +' v 40 +' k 1) -' v 41)
      (((c.off μ0 τ (b+1)-c.off μ0 τ b : ℕ) : ℤ)) :=
    ESR.subN (ESR.load (ESR.addN (ESR.addN (ESR.var (by rw [a2 37 (by omega),h37]))
      (ESR.var (by rw [a2 40 (by omega),h40])) (hW _ (by omega))) (ESR.const (hW 1 (by omega)))
      (hW _ (by omega))) (by omega) (by rw [a3,hmem _ (by omega),add_assoc]; exact L2wjCfg.l2wjW_eq hof1.1)
      (by rw [add_assoc]; exact hlive hof1.2)) (ESR.var a1) hinc.le (hW _ (by omega))
  refine IEnds.setG e42 (by simp [Expr.cost,l2wjBktTime]) fun σ2 b1 b2 b3 => ?_
  have e43 : ESR lim σ2 r (M (v 35 +' v 41)) ((c.q0 μ0 τ b : ℕ) : ℤ) :=
    ESR.load (ESR.addN (ESR.var (by rw [b2 35 (by omega),a2 35 (by omega),h35]))
      (ESR.var (by rw [b2 41 (by omega),a1])) (hW _ (by omega))) (by omega)
      (by rw [b3,a3,hmem _ (by omega)]; exact L2wjCfg.l2wjW_eq hq.1) (hlive hq.2.1)
  refine IEnds.setG e43 (by simp [Expr.cost,l2wjBktTime]) fun σ3 c1 c2 c3 => ?_
  have l3 : ∀ y, y ≠ 41 → y ≠ 42 → y ≠ 43 → σ3.loc y = σ.loc y := fun y h1 h2 h3 => by
    rw [c2 y h3,b2 y h2,a2 y h1]
  have st3 : L2wjSt c μ0 live0 σ3 r Ps G := by
    obtain ⟨s1,s2,s3,s4,s5,s6⟩ := sT
    exact ⟨s1.keep fun y hy => l3 y (by omega) (by omega) (by omega),
      by rw [l3 50 (by omega) (by omega) (by omega),s2],
      fun z hz => by rw [c3,b3,a3]; exact s3 z hz,s4,by rw [c3,b3,a3]; exact s5,s6⟩
  have hqN : c.q0 μ0 τ b < c.N := hq.2.2
  have hlenJ : ∀ run, (c.itemJobs μ0 dd RP CP rem τ b run).length = nI*nJ := fun run => by
    simp only [L2wjCfg.itemJobs]; rw [l2wjRowJobs_len,rl,cl]
  have hbl : (c.bJobs μ0 dd RP CP rem τ b).length = c.runs*(nI*nJ) :=
    l2wj_flatMap_len (α := ℕ) _ hlenJ
  rw [hbl] at hroom
  have hrt : l2wjBktTime c.runs nI nJ-((M (v 37 +' v 40)).cost+1)-((M (v 37 +' v 40 +' k 1) -' v 41).cost+1)-
      ((M (v 35 +' v 41)).cost+1) = ∑ j ∈ Finset.range c.runs, ((v 15).cost+(fun _ => l2wjItemTime nI nJ) j+7)+
      (v 15).cost+5+(l2wjBktTime c.runs nI nJ-c.runs*(l2wjItemTime nI nJ+8)-25) := by
    rw [l2wj_sum_const]
    have e : c.runs*((v 15).cost+l2wjItemTime nI nJ+7) = c.runs*(l2wjItemTime nI nJ+8) := by
      simp only [Expr.cost]; ring
    rw [e]; simp only [Expr.cost,l2wjBktTime]; omega
  rw [hrt]
  refine IEnds.mono (IEnds.forVar (i := 44) (hi := v 15) (body := l2wjItem)
    (fun j σ' r' => L2wjSt c μ0 live0 σ' r' (Ps ++ (List.range j).flatMap
      (c.itemJobs μ0 dd RP CP rem τ b)) (c.slot rem τ b j) ∧
      (∀ y, (y < 44 ∨ 52 < y) → σ'.loc y = σ3.loc y) ∧ r ⊆ r')
    c.runs (fun _ => l2wjItemTime nI nJ) ?_ ?_ (fun σ' r' _ h => h) ?_ (hW _ ?_) le_rfl)
    (Nat.le_add_right _ _) ?_
  · obtain ⟨s1,s2,s3,s4,s5,s6⟩ := st3
    refine ⟨⟨s1.keep fun y hy => by dsimp only; exact Function.update_of_ne (by omega) _ _,
      by dsimp only; rw [Function.update_of_ne (by omega),s2]; simp,s3,s4,
      by simpa using s5.mono (fun z _ => rfl) le_rfl hG,s6.trans hG⟩,
      fun y hy => by dsimp only; exact Function.update_of_ne (by omega) _ _,le_rfl⟩
  · intro j σ' r' hj hloc ⟨i1,i2,i3⟩
    have l' : ∀ y, (y < 44 ∨ 52 < y) → y ≠ 41 → y ≠ 42 → y ≠ 43 → σ'.loc y = σ.loc y :=
      fun y hy h1 h2 h3 => by rw [i2 y hy]; exact l3 y h1 h2 h3
    have hlen : (Ps ++ (List.range j).flatMap (c.itemJobs μ0 dd RP CP rem τ b)).length =
        Ps.length+j*(nI*nJ) := by
      rw [List.length_append,l2wj_flatMap_len (α := ℕ) _ hlenJ]
    have hjr : (j+1)*(nI*nJ) ≤ c.runs*(nI*nJ) := Nat.mul_le_mul_right _ hj
    rw [add_mul,one_mul] at hjr
    have hrun : j < c.runs := hj
    refine IEnds.mono (l2wjItem_iends (Rs := l2wjRows μ0 c.bt τ b) (Cs := c.colsM μ0 rem (τ/c.k))
      (RP := RP) (CP := CP) (dd := dd) (rem := rem) (τ := τ) (b := b) (run := j)
      (q := c.q0 μ0 τ b) (πp := c.πp μ0 τ) (o0 := c.off μ0 τ b) (cp := c.cpo μ0 rem (τ/c.k))
      (st := τ%c.k) (sw := c.sideW τ) (ow := c.oppW τ) i1 hsp
      (by rw [hlen,rl,cl]; change c.tab+8*(Ps.length+j*(nI*nJ)+nI*nJ) ≤ lim.space; omega)
      (by rw [l' 21 (by omega) (by omega) (by omega) (by omega),h21])
      (by rw [l' 34 (by omega) (by omega) (by omega) (by omega),h34])
      (by rw [l' 40 (by omega) (by omega) (by omega) (by omega),h40]) hloc
      (by rw [i2 42 (by omega),c2 42 (by omega),b1,rl])
      (by rw [l' 35 (by omega) (by omega) (by omega) (by omega),h35])
      (by rw [i2 41 (by omega),c2 41 (by omega),b2 41 (by omega),a1])
      (by rw [i2 43 (by omega),c1])
      (by rw [l' 31 (by omega) (by omega) (by omega) (by omega),h31])
      (by rw [l' 32 (by omega) (by omega) (by omega) (by omega),h32])
      (by rw [l' 33 (by omega) (by omega) (by omega) (by omega),h33])
      (by rw [l' 39 (by omega) (by omega) (by omega) (by omega),h39,cl])
      (by rw [l' 38 (by omega) (by omega) (by omega) (by omega),h38])
      (by rw [l' 24 (by omega) (by omega) (by omega) (by omega),h24])
      (by rw [l' 26 (by omega) (by omega) (by omega) (by omega),h26])
      (by rw [l' 27 (by omega) (by omega) (by omega) (by omega),h27])
      hrem hτ hbN hrun le_rfl hqN (inp.tab _ hqN) inp.tabb hRP hCP rv rb rlive cv cb clive)
      (by rw [rl,cl]) ?_
    rintro σ'' r'' ⟨e1,e2,e3⟩
    refine ⟨by rw [e2 44 (by omega),hloc],?_,?_,i3.trans e3⟩
    · obtain ⟨s1,s2,s3,s4,s5,s6⟩ := e1
      refine ⟨s1.keep fun y hy => by dsimp only; exact Function.update_of_ne (by omega) _ _,
        by dsimp only; rw [Function.update_of_ne (by omega),s2,List.range_succ,List.flatMap_append,
          List.flatMap_singleton,← List.append_assoc]; rfl,s3,s4,?_,s6⟩
      simp only
      rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,← List.append_assoc]
      have e : c.slot rem τ b j+10 = c.slot rem τ b (j+1) := by unfold L2wjCfg.slot; ring
      rw [← e]
      exact s5
    · intro y hy
      simp only [Function.update_apply]
      rw [if_neg (by omega),e2 y (by omega)]
      exact i2 y hy
  · intro j σ' r' hj hloc ⟨i1,i2,i3⟩
    exact ⟨trivial,by simp [Expr.val,i2 15 (by omega),c2 15 (by omega),b2 15 (by omega),
      a2 15 (by omega),hR.l15],trivial⟩
  · have h1 : 0 < (c.Mh+1)*(4*c.k)*c.N := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    have h2 : c.runs ≤ (c.Mh+1)*(4*c.k)*c.N*c.runs := Nat.le_mul_of_pos_left _ h1
    have : c.tab = c.gbase+10*((c.Mh+1)*(4*c.k)*c.N*c.runs) := rfl
    omega
  · rintro σ' r' ⟨i1,i2,i3⟩
    refine ⟨?_,fun y hy => by rw [i2 y (by omega)]; exact l3 y (by omega) (by omega) (by omega),i3⟩
    have e : c.slot rem τ b c.runs = c.slot rem τ (b+1) 0 := by unfold L2wjCfg.slot; ring
    rw [← e]
    exact i1

end Loops

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 index stage, jobs: one round `τ` (header, class, side/opp words, the bucket loop, the next
`start`/`u`)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem l2wj_succ_divmod {k τ : ℕ} (hk : 0 < k) :
    (τ%k+1 = k → (τ+1)%k = 0 ∧ (τ+1)/k = τ/k+1) ∧
      (τ%k+1 ≠ k → (τ+1)%k = τ%k+1 ∧ (τ+1)/k = τ/k) := by
  have h := Nat.div_add_mod τ k
  have hm := Nat.mod_lt τ hk
  constructor
  · intro he
    have e : τ+1 = k*(τ/k+1) := by rw [mul_add,mul_one]; omega
    rw [e,Nat.mul_mod_right,Nat.mul_div_cancel_left _ hk]; exact ⟨rfl,rfl⟩
  · intro hne
    have e : τ+1 = (τ%k+1)+k*(τ/k) := by omega
    rw [e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega),Nat.add_mul_div_left _ _ hk,
      Nat.div_eq_of_lt (by omega)]
    exact ⟨rfl,by omega⟩

theorem l2wj_flatMap_len_le {β : Type*} (f : ℕ → List β) {j n : ℕ} (h : j < n) :
    ((List.range j).flatMap f).length+(f j).length ≤ ((List.range n).flatMap f).length := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,List.length_append]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h|rfl
    · have := ih h; omega
    · simp

namespace L2wjCfg

variable (c : L2wjCfg)

/-- The jobs of round `τ` (class `rem`). -/
def τJobs (μ : ℕ → ℤ) (dd RP CP rem τ : ℕ) : List L2wjRaw :=
  if c.clen μ rem (τ/c.k) = 0 then [] else
    (List.range (c.nb μ τ)).flatMap (c.bJobs μ dd RP CP rem τ)

/-- The time of the bucket loop of round `τ`. -/
def bLoopTime (μ : ℕ → ℤ) (RP CP rem τ : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (c.nb μ τ), ((v 36).cost+l2wjBktTime c.runs
    ((c.off μ τ (j+1)-c.off μ τ j+RP-1)/RP) ((c.clen μ rem (τ/c.k)+CP-1)/CP)+7)+(v 36).cost+5

/-- The time of round `τ`. -/
def tauTime (μ : ℕ → ℤ) (RP CP rem τ : ℕ) : ℕ :=
  100+(if c.clen μ rem (τ/c.k) = 0 then 0 else c.bLoopTime μ RP CP rem τ)

end L2wjCfg

section Loops

variable {lim : Limits} {P : Program} {d : ℕ} {c : L2wjCfg} {μ0 : ℕ → ℤ} {live0 : Set ℤ}

theorem L2wjCfg.slot_mono_b (c : L2wjCfg) {rem τ b : ℕ} (hb : b ≤ c.N) :
    c.slot rem τ b 0 ≤ c.slot rem (τ+1) 0 0 := by
  unfold L2wjCfg.slot
  have := Nat.mul_le_mul_right c.runs (show (rem*(4*c.k)+τ)*c.N+b ≤ (rem*(4*c.k)+(τ+1))*c.N+0 by
    rw [show (rem*(4*c.k)+(τ+1))*c.N = (rem*(4*c.k)+τ)*c.N+c.N by ring]; omega)
  omega

set_option maxHeartbeats 32000000 in
theorem l2wjTau_iends {σ : State} {r : Set ℤ} {Ps : List L2wjRaw} {G dd RP CP rem τ : ℕ}
    (sT : L2wjSt c μ0 live0 σ r Ps G) (inp : c.InOk μ0 live0) (hsp : (lim.space : ℤ) ≤ lim.word)
    (hroom : c.tab+8*(Ps.length+(c.τJobs μ0 dd RP CP rem τ).length) ≤ lim.space)
    (h21 : σ.loc 21 = rem) (h34 : σ.loc 34 = τ) (h30 : σ.loc 30 = ((τ/c.k : ℕ) : ℤ))
    (h33 : σ.loc 33 = ((τ%c.k : ℕ) : ℤ)) (h24 : σ.loc 24 = dd) (h26 : σ.loc 26 = RP)
    (h27 : σ.loc 27 = CP) (hrem : rem ≤ c.Mh) (hτ : τ < 4*c.k) (hG : G ≤ c.slot rem τ 0 0)
    (hRP : 0 < RP) (hCP : 0 < CP) :
    IEnds lim P d l2wjTau σ r (c.tauTime μ0 RP CP rem τ)
      (fun σ' r' => L2wjSt c μ0 live0 σ' r' (Ps ++ c.τJobs μ0 dd RP CP rem τ) (c.slot rem (τ+1) 0 0) ∧
        σ'.loc 30 = (((τ+1)/c.k : ℕ) : ℤ) ∧ σ'.loc 33 = (((τ+1)%c.k : ℕ) : ℤ) ∧
        (∀ y, (y < 30 ∨ y = 34 ∨ 52 < y) → σ'.loc y = σ.loc y) ∧ r ⊆ r') := by
  have hft := c.fr_le_tab
  have hW : ∀ z ≤ lim.space, (z : ℤ) ≤ lim.word := fun z hz =>
    le_trans (by exact_mod_cast hz) hsp
  have hR := sT.1
  unfold L2wjCfg.tauTime
  set B := (if c.clen μ0 rem (τ/c.k) = 0 then 0 else c.bLoopTime μ0 RP CP rem τ) with hB
  have hk : 0 < c.k := by omega
  have hu : τ/c.k < 4 := (Nat.div_lt_iff_lt_mul hk).mpr (by omega)
  have hmem := sT.2.2.1
  have hlive := sT.2.2.2.1
  have hdb := inp.hdrb
  have hcb := inp.clsb
  have hkap : c.kap rem (τ/c.k)+2 ≤ c.ct+2*(4*(c.Mh+1)) := by
    unfold L2wjCfg.kap
    have : (c.Mh+1)*(τ/c.k) ≤ (c.Mh+1)*3 := Nat.mul_le_mul_left _ (by omega)
    omega
  obtain ⟨cl0,cl1,cl2,cl3⟩ := inp.cls rem hrem (τ/c.k) hu
  have hh : ∀ i < 3, ESR lim σ r (M (v 12 +' k 3 *' v 34 +' k i)) (μ0 (c.bt+3*τ+i)) := fun i hi =>
    ESR.load (ESR.addN (ESR.addN (ESR.var hR.l12) (ESR.mulN (ESR.const (hW 3 (by omega)))
      (ESR.var h34) (hW _ (by omega))) (hW _ (by omega))) (ESR.const (hW i (by omega)))
      (hW _ (by omega))) (by omega) (hmem _ (by omega)) (hlive (inp.hdr τ hτ i hi).2)
  unfold l2wjTau
  -- the header
  have e35 : ESR lim σ r (M (v 12 +' k 3 *' v 34)) ((c.πp μ0 τ : ℕ) : ℤ) := by
    have := ESR.load (lim := lim) (σ := σ) (r := r) (w := μ0 (c.bt+3*τ)) (ESR.addN (ESR.var hR.l12)
      (ESR.mulN (ESR.const (hW 3 (by omega))) (ESR.var h34) (hW _ (by omega))) (hW _ (by omega)))
      (by omega) (hmem _ (by omega)) (by simpa using hlive (inp.hdr τ hτ 0 (by omega)).2)
    rwa [show μ0 (c.bt+3*τ) = ((c.πp μ0 τ : ℕ) : ℤ) by
      have := (inp.hdr τ hτ 0 (by omega)).1; simp at this; exact L2wjCfg.l2wjW_eq this] at this
  refine IEnds.setG e35 (by simp only [Expr.cost,Cond.cost]; omega) fun σ1 a1 a2 a3 => ?_
  have hh1 : ∀ i < 3, ESR lim σ1 r (M (v 12 +' k 3 *' v 34 +' k i)) (μ0 (c.bt+3*τ+i)) := fun i hi =>
    ESR.load (ESR.addN (ESR.addN (ESR.var (by rw [a2 12 (by omega)]; exact hR.l12))
      (ESR.mulN (ESR.const (hW 3 (by omega))) (ESR.var (by rw [a2 34 (by omega)]; exact h34))
      (hW _ (by omega))) (hW _ (by omega))) (ESR.const (hW i (by omega))) (hW _ (by omega)))
      (by omega) (by rw [a3]; exact hmem _ (by omega)) (hlive (inp.hdr τ hτ i hi).2)
  have e36 := hh1 1 (by omega)
  rw [show μ0 (c.bt+3*τ+1) = ((c.nb μ0 τ : ℕ) : ℤ) from L2wjCfg.l2wjW_eq (inp.hdr τ hτ 1 (by omega)).1] at e36
  refine IEnds.setG e36 (by simp only [Expr.cost,Cond.cost]; omega) fun σ2 b1 b2 b3 => ?_
  have hh2 : ∀ i < 3, ESR lim σ2 r (M (v 12 +' k 3 *' v 34 +' k i)) (μ0 (c.bt+3*τ+i)) := fun i hi =>
    ESR.load (ESR.addN (ESR.addN (ESR.var (by rw [b2 12 (by omega),a2 12 (by omega)]; exact hR.l12))
      (ESR.mulN (ESR.const (hW 3 (by omega))) (ESR.var (by rw [b2 34 (by omega),a2 34 (by omega)]; exact h34))
      (hW _ (by omega))) (hW _ (by omega))) (ESR.const (hW i (by omega))) (hW _ (by omega)))
      (by omega) (by rw [b3,a3]; exact hmem _ (by omega)) (hlive (inp.hdr τ hτ i hi).2)
  have e37 := hh2 2 (by omega)
  rw [show μ0 (c.bt+3*τ+2) = ((c.op μ0 τ : ℕ) : ℤ) from L2wjCfg.l2wjW_eq (inp.hdr τ hτ 2 (by omega)).1] at e37
  refine IEnds.setG e37 (by simp only [Expr.cost,Cond.cost]; omega) fun σ3 c1 c2 c3 => ?_
  have l3 : ∀ y, y ≠ 35 → y ≠ 36 → y ≠ 37 → σ3.loc y = σ.loc y := fun y h1 h2 h3 => by
    rw [c2 y h3,b2 y h2,a2 y h1]
  -- the class header
  have hK : ∀ σ' : State, (∀ y, y < 35 → σ'.loc y = σ.loc y) → σ'.mem = σ.mem →
      ESR lim σ' r l2wjKapE ((c.kap rem (τ/c.k) : ℕ) : ℤ) := fun σ' hl hm => by
    unfold l2wjKapE L2wjCfg.kap
    have hMu : (c.Mh+1)*(τ/c.k) ≤ (c.Mh+1)*3 := Nat.mul_le_mul_left _ (by omega)
    exact ESR.addN (ESR.var (by rw [hl 11 (by omega)]; exact hR.l11)) (ESR.mulN
      (ESR.const (hW 2 (by omega))) (ESR.addN (ESR.var (by rw [hl 21 (by omega)]; exact h21))
      (ESR.mulN (ESR.addN (ESR.var (by rw [hl 14 (by omega)]; exact hR.l14))
        (ESR.const (hW 1 (by omega))) (hW _ (by omega))) (ESR.var (by rw [hl 30 (by omega)]; exact h30))
        (hW _ (by omega))) (hW _ (by omega))) (hW _ (by omega))) (hW _ (by omega))
  have e38 : ESR lim σ3 r (M l2wjKapE) ((c.cpo μ0 rem (τ/c.k) : ℕ) : ℤ) :=
    ESR.load (hK σ3 (fun y hy => l3 y (by omega) (by omega) (by omega)) (by rw [c3,b3,a3]))
      (by omega) (by rw [c3,b3,a3,hmem _ (by omega)]; exact L2wjCfg.l2wjW_eq cl0) (hlive cl2)
  refine IEnds.setG e38 (by simp only [Expr.cost,Cond.cost,l2wjKapE]; omega) fun σ4 d1 d2 d3 => ?_
  have e39 : ESR lim σ4 r (M (l2wjKapE +' k 1)) ((c.clen μ0 rem (τ/c.k) : ℕ) : ℤ) :=
    ESR.load (ESR.addN (hK σ4
      (fun y hy => by rw [d2 y (by omega)]; exact l3 y (by omega) (by omega) (by omega))
      (by rw [d3,c3,b3,a3])) (ESR.const (hW 1 (by omega))) (hW _ (by omega)))
      (by omega) (by rw [d3,c3,b3,a3,hmem _ (by omega)]; exact L2wjCfg.l2wjW_eq cl1) (hlive cl3)
  refine IEnds.setG e39 (by simp only [Expr.cost,Cond.cost,l2wjKapE]; omega) fun σ5 e1 e2 e3 => ?_
  have l5 : ∀ y, (y < 35 ∨ 39 < y) → σ5.loc y = σ.loc y := fun y hy => by
    rw [e2 y (by omega),d2 y (by omega)]; exact l3 y (by omega) (by omega) (by omega)
  have m5 : σ5.mem = σ.mem := by rw [e3,d3,c3,b3,a3]
  have f35 : σ5.loc 35 = ((c.πp μ0 τ : ℕ) : ℤ) := by
    rw [e2 35 (by omega),d2 35 (by omega),c2 35 (by omega),b2 35 (by omega),a1]
  have f36 : σ5.loc 36 = ((c.nb μ0 τ : ℕ) : ℤ) := by
    rw [e2 36 (by omega),d2 36 (by omega),c2 36 (by omega),b1]
  have f37 : σ5.loc 37 = ((c.op μ0 τ : ℕ) : ℤ) := by rw [e2 37 (by omega),d2 37 (by omega),c1]
  have f38 : σ5.loc 38 = ((c.cpo μ0 rem (τ/c.k) : ℕ) : ℤ) := by rw [e2 38 (by omega),d1]
  have st5 : L2wjSt c μ0 live0 σ5 r Ps G := by
    obtain ⟨s1,s2,s3,s4,s5,s6⟩ := sT
    exact ⟨s1.keep fun y hy => l5 y (by omega),by rw [l5 50 (by omega),s2],
      fun z hz => by rw [m5]; exact s3 z hz,s4,by rw [m5]; exact s5,s6⟩
  have hsw : c.sideW τ = 0 ∨ c.sideW τ = 1 := by unfold L2wjCfg.sideW; split_ifs <;> simp
  have hz0 : (0 : ℤ) ≤ lim.word := hW 0 (by omega)
  have hz1 : (1 : ℤ) ≤ lim.word := by have := hW 1 (by omega); simpa using this
  -- the side word
  refine IEnds.seq 6 (Q₁ := fun σ' r' => σ'.loc 31 = c.sideW τ ∧ (∀ y, y ≠ 31 → σ'.loc y = σ5.loc y) ∧
    σ'.mem = σ5.mem ∧ r' = r) ?_ ?_ (by simp only [Expr.cost,Cond.cost,l2wjKapE]; omega)
  · obtain ⟨q1,q2,q3⟩ := ESR.lt_cond (lim := lim) (r := r) (σ := σ5)
      (ESR.var (x := 30) ((l5 30 (by omega)).trans h30)) (ESR.const (n := 2) (hW 2 (by omega)))
    refine IEnds.ite q1 q3 (fun h => ?_) (fun h => ?_) (by simp [Cond.cost,Expr.cost])
    · have hu2 : (τ/c.k) < 2 := by have := q2.mp h; push_cast at this; omega
      refine IEnds.set (ESR.const (n := 0) (r := r) hz0).1 (ESR.const (n := 0) (r := r) hz0).2.2
        (by simp [Cond.cost,Expr.cost]) ⟨?_,fun y hy => by simp [Function.update_apply,hy],rfl,rfl⟩
      simp [Expr.val,L2wjCfg.sideW,hu2]
    · have hu2 : ¬ (τ/c.k) < 2 := by intro h'; exact h (q2.mpr (by push_cast; omega))
      refine IEnds.set (ESR.const (n := 1) (r := r) (by simpa using hz1)).1
        (ESR.const (n := 1) (r := r) (by simpa using hz1)).2.2
        (by simp [Cond.cost,Expr.cost]) ⟨?_,fun y hy => by simp [Function.update_apply,hy],rfl,rfl⟩
      simp [Expr.val,L2wjCfg.sideW,hu2]
  rintro σ6 r6 ⟨g1,g2,g3,g4⟩
  subst r6
  -- the opposite word
  have hopp : ESR lim σ6 r (v 30 -' k 2 *' v 31) (c.oppW τ) := by
    have h2s := ESR.mul (lim := lim) (r := r) (σ := σ6) (ESR.const (n := 2) (hW 2 (by omega)))
      (ESR.var g1) (by rcases hsw with h|h <;> rw [h] <;> simp <;> linarith [hW 2 (by omega)])
    have := ESR.sub (ESR.var (((g2 30 (by omega)).trans (l5 30 (by omega))).trans h30)) h2s
      (by
        have hw4 : (4 : ℤ) ≤ lim.word := by exact_mod_cast hW 4 (by omega)
        have hu4 : ((τ/c.k : ℕ) : ℤ) < 4 := by exact_mod_cast hu
        have ht0 : (0 : ℤ) ≤ ((τ/c.k : ℕ) : ℤ) := by positivity
        generalize ((τ/c.k : ℕ) : ℤ) = t at hu4 ht0 ⊢
        rcases hsw with h|h <;> rw [h] <;> rw [abs_le] <;> constructor <;> push_cast <;> omega)
    unfold L2wjCfg.oppW; push_cast at this ⊢; exact this
  refine IEnds.setG hopp (by simp only [Expr.cost,Cond.cost,l2wjKapE]; omega) fun σ7 h1 h2 h3 => ?_
  have l7 : ∀ y, (y < 31 ∨ (32 < y ∧ y < 35) ∨ 39 < y) → σ7.loc y = σ.loc y := fun y hy => by
    rw [h2 y (by omega),g2 y (by omega)]; exact l5 y (by omega)
  have m7 : σ7.mem = σ.mem := by rw [h3,g3,m5]
  have st7 : L2wjSt c μ0 live0 σ7 r Ps G := by
    obtain ⟨s1,s2,s3,s4,s5,s6⟩ := st5
    exact ⟨s1.keep fun y hy => by rw [h2 y (by omega),g2 y (by omega)],
      by rw [h2 50 (by omega),g2 50 (by omega),s2],
      fun z hz => by rw [h3,g3]; exact s3 z hz,s4,by rw [h3,g3]; exact s5,s6⟩
  have k31 : σ7.loc 31 = c.sideW τ := by rw [h2 31 (by omega),g1]
  have k32 : σ7.loc 32 = c.oppW τ := h1
  have k35 : σ7.loc 35 = ((c.πp μ0 τ : ℕ) : ℤ) := by rw [h2 35 (by omega),g2 35 (by omega),f35]
  have k36 : σ7.loc 36 = ((c.nb μ0 τ : ℕ) : ℤ) := by rw [h2 36 (by omega),g2 36 (by omega),f36]
  have k37 : σ7.loc 37 = ((c.op μ0 τ : ℕ) : ℤ) := by rw [h2 37 (by omega),g2 37 (by omega),f37]
  have k38 : σ7.loc 38 = ((c.cpo μ0 rem (τ/c.k) : ℕ) : ℤ) := by rw [h2 38 (by omega),g2 38 (by omega),f38]
  have k39 : σ7.loc 39 = ((c.clen μ0 rem (τ/c.k) : ℕ) : ℤ) := by rw [h2 39 (by omega),g2 39 (by omega),e1]
  have hslot0 : c.slot rem τ 0 0 ≤ c.slot rem (τ+1) 0 0 := c.slot_mono_b (by omega)
  have hnbN := inp.nb_le hτ
  have hslotN : c.slot rem τ (c.nb μ0 τ) 0 ≤ c.slot rem (τ+1) 0 0 := c.slot_mono_b hnbN
  -- the bucket loop
  refine IEnds.seq ((Cond.cost (v 39 =' k 0))+1+B) (Q₁ := fun σ' r' => L2wjSt c μ0 live0 σ' r'
      (Ps ++ c.τJobs μ0 dd RP CP rem τ) (c.slot rem (τ+1) 0 0) ∧
      (∀ y, (y < 40 ∨ 52 < y) → σ'.loc y = σ7.loc y) ∧ r ⊆ r') ?_ ?_
    (by simp only [Expr.cost,Cond.cost,l2wjKapE]; omega)
  · obtain ⟨q1,q2,q3⟩ := ESR.eq_cond (lim := lim) (r := r) (σ := σ7) (ESR.var k39)
      (ESR.const (n := 0) hz0)
    refine IEnds.ite q1 q3 (fun h => ?_) (fun h => ?_) (by omega)
    · have hc : c.clen μ0 rem (τ/c.k) = 0 := by have := q2.mp h; push_cast at this; omega
      refine IEnds.skip ⟨?_,fun y _ => rfl,le_rfl⟩
      simp only [L2wjCfg.τJobs,hc,if_pos,List.append_nil]
      obtain ⟨s1,s2,s3,s4,s5,s6⟩ := st7
      exact ⟨s1,s2,s3,s4,s5.mono (fun z _ => rfl) le_rfl (hG.trans hslot0),s6.trans (hG.trans hslot0)⟩
    · have hc : c.clen μ0 rem (τ/c.k) ≠ 0 := by
        intro h'; exact h (q2.mpr (by simp [h']))
      rw [hB,if_neg hc,show Cond.cost (v 39 =' k 0)+1+c.bLoopTime μ0 RP CP rem τ-(Cond.cost (v 39 =' k 0)+1) =
        c.bLoopTime μ0 RP CP rem τ by omega]
      have hτJ : c.τJobs μ0 dd RP CP rem τ = (List.range (c.nb μ0 τ)).flatMap
          (c.bJobs μ0 dd RP CP rem τ) := by simp only [L2wjCfg.τJobs,if_neg hc]
      rw [hτJ] at hroom ⊢
      refine IEnds.forVar (i := 40) (hi := v 36) (body := l2wjBkt)
        (fun j σ' r' => L2wjSt c μ0 live0 σ' r' (Ps ++ (List.range j).flatMap
          (c.bJobs μ0 dd RP CP rem τ)) (c.slot rem τ j 0) ∧
          (∀ y, (y < 40 ∨ 52 < y) → σ'.loc y = σ7.loc y) ∧ r ⊆ r')
        (c.nb μ0 τ) (fun j => l2wjBktTime c.runs ((c.off μ0 τ (j+1)-c.off μ0 τ j+RP-1)/RP)
          ((c.clen μ0 rem (τ/c.k)+CP-1)/CP)) ?_ ?_ ?_ ?_ ?_ ?_
      · obtain ⟨s1,s2,s3,s4,s5,s6⟩ := st7
        refine ⟨⟨s1.keep fun y hy => by dsimp only; exact Function.update_of_ne (by omega) _ _,
          by dsimp only; rw [Function.update_of_ne (by omega),s2]; simp,s3,s4,
          by simpa using s5.mono (fun z _ => rfl) le_rfl hG,s6.trans hG⟩,
          fun y hy => by dsimp only; exact Function.update_of_ne (by omega) _ _,le_rfl⟩
      · intro j σ' r' hj hloc ⟨i1,i2,i3⟩
        have hle := l2wj_flatMap_len_le (c.bJobs μ0 dd RP CP rem τ) hj
        refine IEnds.mono (l2wjBkt_iends (dd := dd) (RP := RP) (CP := CP) (rem := rem) (τ := τ)
          (b := j) i1 inp hsp (by rw [List.length_append]; omega)
          (by rw [i2 21 (by omega),l7 21 (by omega),h21]) (by rw [i2 34 (by omega),l7 34 (by omega),h34])
          hloc (by rw [i2 35 (by omega),k35]) (by rw [i2 37 (by omega),k37])
          (by rw [i2 31 (by omega),k31]) (by rw [i2 32 (by omega),k32])
          (by rw [i2 33 (by omega),l7 33 (by omega),h33])
          (by rw [i2 39 (by omega),k39]) (by rw [i2 38 (by omega),k38])
          (by rw [i2 24 (by omega),l7 24 (by omega),h24]) (by rw [i2 26 (by omega),l7 26 (by omega),h26])
          (by rw [i2 27 (by omega),l7 27 (by omega),h27]) hrem hτ hj le_rfl hRP hCP) le_rfl ?_
        rintro σ'' r'' ⟨e1,e2,e3⟩
        refine ⟨by rw [e2 40 (by omega),hloc],?_,?_,i3.trans e3⟩
        · obtain ⟨s1,s2,s3,s4,s5,s6⟩ := e1
          refine ⟨s1.keep fun y hy => by dsimp only; exact Function.update_of_ne (by omega) _ _,
            by dsimp only; rw [Function.update_of_ne (by omega),s2,List.range_succ,List.flatMap_append,
              List.flatMap_singleton,← List.append_assoc],s3,s4,?_,s6⟩
          simp only
          rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,← List.append_assoc]
          exact s5
        · intro y hy
          dsimp only
          rw [Function.update_of_ne (by omega),e2 y (by omega)]
          exact i2 y hy
      · intro σ' r' hloc ⟨i1,i2,i3⟩
        refine ⟨?_,i2,i3⟩
        obtain ⟨s1,s2,s3,s4,s5,s6⟩ := i1
        exact ⟨s1,s2,s3,s4,s5.mono (fun z _ => rfl) le_rfl hslotN,s6.trans hslotN⟩
      · intro j σ' r' hj hloc ⟨i1,i2,i3⟩
        exact ⟨trivial,by simp [Expr.val,i2 36 (by omega),k36],trivial⟩
      · have := inp.offb τ hτ; exact hW _ (by omega)
      · simp only [L2wjCfg.bLoopTime]; exact le_rfl
  rintro σ8 r8 ⟨j1,j2,j3⟩
  have st8 := j1
  -- start+1
  have k33 : σ8.loc 33 = ((τ%c.k : ℕ) : ℤ) := by rw [j2 33 (by omega),l7 33 (by omega),h33]
  have hmk := Nat.mod_lt τ hk
  refine IEnds.setG (ESR.addN (ESR.var k33) (ESR.const (n := 1) (by simpa using hz1))
    (hW _ (by omega))) (by simp only [Expr.cost,Cond.cost,l2wjKapE]; omega) fun σ9 p1 p2 p3 => ?_
  obtain ⟨q1,q2,q3⟩ := ESR.eq_cond (lim := lim) (r := r8) (σ := σ9) (ESR.var p1)
    (ESR.var (((p2 9 (by omega)).trans ((j2 9 (by omega)).trans (l7 9 (by omega)))).trans hR.l9))
  have k30 : σ9.loc 30 = (((τ/c.k) : ℕ) : ℤ) := by
    rw [p2 30 (by omega),j2 30 (by omega),l7 30 (by omega)]; exact h30
  obtain ⟨dm1,dm2⟩ := l2wj_succ_divmod (τ := τ) hk
  have hst9 : ∀ σ' : State, (∀ y, y < 30 → σ'.loc y = σ9.loc y) → σ'.loc 50 = σ9.loc 50 →
      σ'.mem = σ9.mem → L2wjSt c μ0 live0 σ' r8 (Ps ++ c.τJobs μ0 dd RP CP rem τ)
        (c.slot rem (τ+1) 0 0) := fun σ' hl h50 hm => by
    obtain ⟨s1,s2,s3,s4,s5,s6⟩ := st8
    exact ⟨s1.keep fun y hy => by rw [hl y (by omega),p2 y (by omega)],
      by rw [h50,p2 50 (by omega),s2],fun z hz => by rw [hm,p3]; exact s3 z hz,s4,
      by rw [hm,p3]; exact s5,s6⟩
  refine IEnds.ite q1 q3 (fun h => ?_) (fun h => ?_) (by simp only [Expr.cost,Cond.cost,l2wjKapE]; omega)
  · have he : τ%c.k+1 = c.k := by have := q2.mp h; push_cast at this; omega
    obtain ⟨dmm,dmd⟩ := dm1 he
    refine IEnds.setG (ESR.const (n := 0) (r := r8) hz0) (by simp only [Expr.cost,Cond.cost,l2wjKapE]; omega)
      fun σ10 t1 t2 t3 => ?_
    have hE : ESR lim σ10 r8 (v 30 +' k 1) (((τ/c.k)+1 : ℕ) : ℤ) :=
      ESR.addN (ESR.var (by rw [t2 30 (by omega),k30])) (ESR.const (n := 1) (by simpa using hz1))
        (hW _ (by omega))
    refine IEnds.set hE.1 hE.2.2 (by simp only [Expr.cost,Cond.cost,l2wjKapE]; omega) ⟨?_,?_,?_,?_,j3⟩
    · exact hst9 _ (fun y hy => by dsimp only; rw [Function.update_of_ne (by omega),t2 y (by omega)])
        (by dsimp only; rw [Function.update_of_ne (by omega),t2 50 (by omega)]) (by dsimp only; rw [t3])
    · dsimp only; rw [Function.update_self,hE.2.1,dmd]
    · simp [Function.update_apply,t1,dmm]
    · intro y hy
      simp only [Function.update_apply]
      rw [if_neg (by omega),t2 y (by omega),p2 y (by omega),j2 y (by omega)]
      exact l7 y (by omega)
  · have he : τ%c.k+1 ≠ c.k := fun he => h (q2.mpr (by rw [he]))
    obtain ⟨dmm,dmd⟩ := dm2 he
    refine IEnds.skip ⟨hst9 σ9 (fun _ _ => rfl) rfl rfl,by rw [k30,dmd],by rw [p1,dmm],
      fun y hy => ?_,j3⟩
    rw [p2 y (by omega),j2 y (by omega)]
    exact l7 y (by omega)

end Loops

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 index stage, jobs: the division loop, the inner count (binomial calls), the depth, one class
budget `rem`
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Light.Sec2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem l2wj_sum_le {n B : ℕ} {f : ℕ → ℕ} (h : ∀ j < n, f j ≤ B) :
    ∑ j ∈ Finset.range n, f j ≤ n*B := by
  calc ∑ j ∈ Finset.range n, f j ≤ ∑ _j ∈ Finset.range n, B :=
        Finset.sum_le_sum fun j hj => h j (Finset.mem_range.mp hj)
    _ = n*B := by simp

theorem l2wj_choose_sum_le {W j : ℕ} (hj : j ≤ W+1) : ∑ i ∈ Finset.range j, W.choose i ≤ 2^W :=
  calc _ ≤ ∑ i ∈ Finset.range (W+1), W.choose i :=
        Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr hj)
    _ = 2^W := Nat.sum_range_choose W

theorem l2wj_action : ∃ t : ℕ, 0 < t ∧ l2wAction.rows = (2^11)^t ∧ l2wAction.inner = (2^10)^t ∧
    l2wAction.cols = (2^110)^t := by
  obtain ⟨t,ht,h1,h2,h3,-⟩ := l2wAction_spec
  exact ⟨t,ht,h1,h2,h3⟩

theorem l2wj_inner_ge : 2 ≤ l2wAction.inner := by
  obtain ⟨t,ht,-,h2,-⟩ := l2wj_action
  rw [h2]
  calc 2 ≤ 2^10 := by norm_num
    _ ≤ (2^10)^t := Nat.le_self_pow (by omega) _

theorem l2wj_cols_eq : l2wAction.cols = l2wAction.inner^11 := by
  obtain ⟨t,ht,-,h2,h3⟩ := l2wj_action
  rw [h2,h3,← pow_mul,← pow_mul,← pow_mul]; ring_nf

theorem l2wj_rows_le : l2wAction.rows ≤ l2wAction.cols := by
  obtain ⟨t,ht,h1,-,h3⟩ := l2wj_action
  rw [h1,h3]; exact Nat.pow_le_pow_left (Nat.pow_le_pow_right (by norm_num) (by norm_num)) _

/-- The depth of an inner count. -/
def l2wjDep (inner : ℕ) : ℕ := max 1 (Nat.clog l2wAction.inner inner)

section Div

variable {lim : Limits} {P : Program} {d : ℕ}

/-- A last `x := e`. -/
theorem IEnds.setJ {σ : State} {r : Set ℤ} {T x : ℕ} {e : Expr} {Q : State → Set ℤ → Prop} {z : ℤ}
    (he : ESR lim σ r e z) (hT : e.cost+1 ≤ T)
    (h : ∀ σ' : State, σ'.loc x = z → (∀ y, y ≠ x → σ'.loc y = σ.loc y) → σ'.mem = σ.mem → Q σ' r) :
    IEnds lim P d (.set x e) σ r T Q :=
  IEnds.set he.1 he.2.2 hT (h _ (by simp [he.2.1]) (fun y hy => by simp [Function.update_apply,hy]) rfl)

/-- The time of the division loop. -/
def l2wjDivTime (a m : Expr) (n : ℕ) : ℕ := n*(a.cost+2*m.cost+13)+(a.cost+m.cost+10)

theorem l2wjDiv_iends {σ : State} {r : Set ℤ} {q acc : ℕ} {a m : Expr} {A Mv : ℕ} (hqa : q ≠ acc)
    (ha : ∀ σ' : State, (∀ y, y ≠ q → y ≠ acc → σ'.loc y = σ.loc y) → σ'.mem = σ.mem →
      ESR lim σ' r a A)
    (hm : ∀ σ' : State, (∀ y, y ≠ q → y ≠ acc → σ'.loc y = σ.loc y) → σ'.mem = σ.mem →
      ESR lim σ' r m Mv)
    (hM : 0 < Mv) (hW : ((A+Mv+1 : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d (l2wjDiv q acc a m) σ r (l2wjDivTime a m (A/Mv))
      (fun σ' r' => σ'.loc q = ((A/Mv : ℕ) : ℤ) ∧ (∀ y, y ≠ q → y ≠ acc → σ'.loc y = σ.loc y) ∧
        σ'.mem = σ.mem ∧ r' = r) := by
  have hW' : ∀ z ≤ A+Mv+1, (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hW
  have hdm : A/Mv*Mv ≤ A := Nat.div_mul_le_self A Mv
  have hds : A/Mv ≤ A := Nat.div_le_self A Mv
  have hlt : A < A/Mv*Mv+Mv := Nat.lt_div_mul_add hM
  unfold l2wjDiv
  refine IEnds.setG (ESR.const (n := 0) (hW' 0 (by omega))) (by simp only [Expr.cost,l2wjDivTime]; omega)
    fun σ1 a1 a2 a3 => ?_
  refine IEnds.setG (ESR.const (n := 0) (hW' 0 (by omega))) (by simp only [Expr.cost,l2wjDivTime]; omega)
    fun σ2 b1 b2 b3 => ?_
  refine IEnds.mono (IEnds.whileVar (fun i σ' r' => σ'.loc q = (i : ℤ) ∧ σ'.loc acc = ((i*Mv : ℕ) : ℤ) ∧
      (∀ y, y ≠ q → y ≠ acc → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r)
    (A/Mv) (fun _ => m.cost+7) ?_ ?_ ?_) ?_ (fun _ _ h => h)
  · refine ⟨(b2 q hqa).trans a1,by rw [b1]; simp,fun y h1 h2 => by rw [b2 y h2,a2 y h1],
      by rw [b3,a3],rfl⟩
  · rintro i σ' r' hi ⟨i1,i2,i3,i4,rfl⟩
    have ea := ha σ' i3 i4
    have em := hm σ' i3 i4
    have hiA : (i+1)*Mv ≤ A := (Nat.le_div_iff_mul_le hM).mp hi
    rw [add_mul,one_mul] at hiA
    obtain ⟨c1,c2,c3⟩ := ESR.lt_cond (ESR.addN (ESR.var i2) em (hW' _ (by omega)))
      (ESR.addN ea (ESR.const (n := 1) (hW' 1 (by omega))) (hW' _ (by omega)))
    have hlt' : i*Mv+Mv < A+1 := by omega
    refine ⟨c1,c2.mpr (by exact_mod_cast hlt'),c3,?_⟩
    refine IEnds.seq (m.cost+3) (IEnds.setJ (ESR.addN (ESR.var i2) em (hW' _ (by omega)))
      (by simp only [Expr.cost]; omega) (Q := fun σ'' r'' => σ''.loc acc = ((i*Mv+Mv : ℕ) : ℤ) ∧
        (∀ y, y ≠ acc → σ''.loc y = σ'.loc y) ∧ σ''.mem = σ'.mem ∧ r'' = r')
      fun σ'' h1 h2 h3 => ⟨h1,h2,h3,rfl⟩) ?_ (by omega)
    rintro σ'' r'' ⟨e1,e2,e3,rfl⟩
    refine IEnds.setJ (ESR.addN (ESR.var ((e2 q hqa).trans i1)) (ESR.const (n := 1) (hW' 1 (by omega)))
      (hW' _ (by omega))) (by simp only [Expr.cost]; omega) fun σ3 f1 f2 f3 => ⟨f1,?_,?_,?_,rfl⟩
    · rw [f2 acc hqa.symm,e1,add_mul,one_mul]
    · intro y h1 h2; rw [f2 y h1,e2 y h2,i3 y h1 h2]
    · rw [f3,e3,i4]
  · rintro σ' r' ⟨i1,i2,i3,i4,rfl⟩
    have ea := ha σ' i3 i4
    have em := hm σ' i3 i4
    obtain ⟨c1,c2,c3⟩ := ESR.lt_cond (ESR.addN (ESR.var i2) em (hW' _ (by omega)))
      (ESR.addN ea (ESR.const (n := 1) (hW' 1 (by omega))) (hW' _ (by omega)))
    refine ⟨c1,fun h => ?_,c3,i1,i3,i4,rfl⟩
    have : A/Mv*Mv+Mv < A+1 := by exact_mod_cast c2.mp h
    omega
  · refine le_trans (Nat.add_le_add_right (l2wj_sum_le (B := a.cost+2*m.cost+13) fun j _ => ?_) _) ?_
    · simp only [Cond.cost,Expr.cost]; omega
    · simp only [Cond.cost,Expr.cost,l2wjDivTime]; omega

end Div

section Inner

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The time of the inner count. -/
def l2wjInnerTime (W cap : ℕ) : ℕ := (cap+1)*(30*(W+1)^2+19)+10

theorem l2wjInner_iends {b : ℕ} {σ : State} {r : Set ℤ} {W cap fr : ℕ}
    (hb3 : P[b+3]? = some binomBody) (std : Std lim) (hd : d < lim.depth)
    (h13 : σ.loc 13 = W) (h22 : σ.loc 22 = cap) (h2 : σ.loc 2 = fr) (hcap : cap ≤ W)
    (hroom : fr+(W+2) ≤ lim.space) (hW : ((2^W : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d (l2wjInner b) σ r (l2wjInnerTime W cap)
      (fun σ' r' => σ'.loc 23 = ((∑ j ∈ Finset.range (cap+1), W.choose j : ℕ) : ℤ) ∧
        (∀ y, y ≠ 23 → y ≠ 28 → y ≠ 29 → σ'.loc y = σ.loc y) ∧
        SameOutside σ.mem σ'.mem fr (W+2) ∧ r ⊆ r') := by
  have hW' : ∀ z : ℕ, z ≤ 2^W → (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hW
  have hWp : W < 2^W := Nat.lt_pow_self (by norm_num)
  unfold l2wjInner
  refine IEnds.setG (ESR.const (n := 0) (hW' 0 (by omega))) (by simp only [Expr.cost,l2wjInnerTime]; omega)
    fun σ0 a1 a2 a3 => ?_
  refine IEnds.forVar (i := 28) (hi := v 22 +' k 1)
    (fun j σ' r' => σ'.loc 23 = ((∑ i ∈ Finset.range j, W.choose i : ℕ) : ℤ) ∧
      (∀ y, y ≠ 23 → y ≠ 28 → y ≠ 29 → σ'.loc y = σ.loc y) ∧ SameOutside σ.mem σ'.mem fr (W+2) ∧
        r ⊆ r')
    (cap+1) (fun _ => 30*(W+1)^2+9) ?_ ?_ (fun _ _ _ h => h) ?_ (hW' _ (by omega)) ?_
  · refine ⟨by dsimp only; rw [Function.update_of_ne (by omega),a1]; simp,
      fun y h1 h2 h3 => by dsimp only; rw [Function.update_of_ne h2,a2 y h1],
      by dsimp only; rw [a3]; exact fun _ _ => rfl,le_rfl⟩
  · rintro j σ' r' hj hloc ⟨i1,i2,i3,i4⟩
    refine IEnds.callG (l2_binom_imeets (d := d+1) (L := W) (m := j) (pas := fr) (μ := σ'.mem) (r := r')
      hb3 std hroom (by omega) hW)
      (List.Forall₂.cons (ESR.var ((i2 13 (by omega) (by omega) (by omega)).trans h13))
        (List.Forall₂.cons (ESR.var hloc)
          (List.Forall₂.cons (ESR.var ((i2 2 (by omega) (by omega) (by omega)).trans h2))
            List.Forall₂.nil))) hd
      (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega)
      fun ret μ' r'' ⟨e1,e2,e3⟩ σ'' f1 f2 f3 => ?_
    have hs := l2wj_choose_sum_le (W := W) (j := j+1) (by omega)
    rw [Finset.sum_range_succ] at hs
    refine IEnds.setJ (ESR.addN (ESR.var ((f2 23 (by omega)).trans i1)) (ESR.var (f1.trans e1))
      (hW' _ hs)) (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega)
      fun σ3 g1 g2 g3 => ⟨?_,?_,?_,?_,?_⟩
    · rw [g2 28 (by omega),f2 28 (by omega),hloc]
    · dsimp only; rw [Function.update_of_ne (by omega),g1,Finset.sum_range_succ]
    · intro y h1 h2 h3
      dsimp only; rw [Function.update_of_ne h2,g2 y h1,f2 y h3,i2 y h1 h2 h3]
    · dsimp only; rw [g3,f3]; exact fun z hz => (e2 z hz).trans (i3 z hz)
    · exact i4.trans e3
  · rintro j σ' r' hj hloc ⟨i1,i2,i3,i4⟩
    have h := ESR.addN (lim := lim) (r := r') (ESR.var ((i2 22 (by omega) (by omega) (by omega)).trans h22))
      (ESR.const (n := 1) (hW' 1 (Nat.one_le_two_pow))) (hW' _ (by omega))
    exact ⟨h.1,h.2.1,h.2.2⟩
  · refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
      (l2wj_sum_le (B := 30*(W+1)^2+19) fun j _ => ?_) _) _) ?_
    · simp only [Expr.cost]; omega
    · simp only [Expr.cost,l2wjInnerTime]; omega

end Inner

section Depth

variable {lim : Limits} {P : Program} {d : ℕ}

theorem l2wj_dep_spec {inner e : ℕ} (hin : 1 ≤ inner) (he : 1 ≤ e) :
    (l2wAction.inner^e < inner ↔ e < l2wjDep inner) := by
  have hb := l2wj_inner_ge
  rw [← Nat.lt_clog_iff_pow_lt (by omega)]
  unfold l2wjDep; omega

theorem l2wj_dep_le {inner e : ℕ} (hin : 1 ≤ inner) (he : 1 ≤ e) (hd : e ≤ l2wjDep inner) :
    l2wAction.inner^e ≤ l2wAction.inner*inner := by
  have hb := l2wj_inner_ge
  obtain ⟨e,rfl⟩ : ∃ e', e = e'+1 := ⟨e-1,by omega⟩
  rw [pow_succ,mul_comm]
  apply Nat.mul_le_mul_left
  rcases Nat.eq_zero_or_pos e with h|h
  · subst h; simpa using hin
  · exact ((l2wj_dep_spec hin h).mpr (by omega)).le

theorem l2wj_dep_vals {inner e : ℕ} (hin : 1 ≤ inner) (he : 1 ≤ e) (hd : e ≤ l2wjDep inner) :
    l2wAction.inner^e ≤ (l2wAction.inner*inner)^11 ∧ l2wAction.rows^e ≤ (l2wAction.inner*inner)^11 ∧
      l2wAction.cols^e ≤ (l2wAction.inner*inner)^11 := by
  have h1 := l2wj_dep_le hin he hd
  have hc : l2wAction.cols^e ≤ (l2wAction.inner*inner)^11 := by
    rw [l2wj_cols_eq,← pow_mul,mul_comm 11 e,pow_mul]
    exact Nat.pow_le_pow_left h1 _
  have hpos : 1 ≤ l2wAction.inner*inner := Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (by have := l2wj_inner_ge; omega) (by omega))
  refine ⟨h1.trans (Nat.le_self_pow (by norm_num) _),
    (Nat.pow_le_pow_left l2wj_rows_le _).trans hc,hc⟩

/-- The time of the depth loop. -/
def l2wjDepthTime (dep : ℕ) : ℕ := (dep-1)*20+12

theorem l2wjDepth_iends {σ : State} {r : Set ℤ} {inner : ℕ} (h23 : σ.loc 23 = inner)
    (hin : 1 ≤ inner) (hW : (((l2wAction.inner*inner)^11 : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d l2wjDepth σ r (l2wjDepthTime (l2wjDep inner))
      (fun σ' r' => σ'.loc 24 = ((l2wjDep inner : ℕ) : ℤ) ∧
        σ'.loc 26 = ((l2wAction.rows^l2wjDep inner : ℕ) : ℤ) ∧
        σ'.loc 27 = ((l2wAction.cols^l2wjDep inner : ℕ) : ℤ) ∧
        (∀ y, y ≠ 24 → y ≠ 25 → y ≠ 26 → y ≠ 27 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r) := by
  set B := (l2wAction.inner*inner)^11 with hB
  have hW' : ∀ z ≤ B, (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hW
  set dep := l2wjDep inner with hdep
  have hd1 : 1 ≤ dep := le_max_left _ _
  have hv := fun e (h1 : 1 ≤ e) (h2 : e ≤ dep) => l2wj_dep_vals hin h1 h2
  obtain ⟨v1,v2,v3⟩ := hv 1 le_rfl hd1
  simp only [pow_one] at v1 v2 v3
  have hBpos : 1 ≤ B := le_trans (by have := l2wj_inner_ge; omega) v1
  unfold l2wjDepth
  refine IEnds.setG (ESR.const (n := 1) (hW' 1 hBpos)) (by simp only [Expr.cost,l2wjDepthTime]; omega)
    fun σ1 a1 a2 a3 => ?_
  refine IEnds.setG (ESR.const (n := l2wAction.inner) (hW' _ v1))
    (by simp only [Expr.cost,l2wjDepthTime]; omega) fun σ2 b1 b2 b3 => ?_
  refine IEnds.setG (ESR.const (n := l2wAction.rows) (hW' _ v2))
    (by simp only [Expr.cost,l2wjDepthTime]; omega) fun σ3 c1 c2 c3 => ?_
  refine IEnds.setG (ESR.const (n := l2wAction.cols) (hW' _ v3))
    (by simp only [Expr.cost,l2wjDepthTime]; omega) fun σ4 d1 d2 d3 => ?_
  refine IEnds.mono (IEnds.whileVar (fun i σ' r' => σ'.loc 24 = ((i+1 : ℕ) : ℤ) ∧
      σ'.loc 25 = ((l2wAction.inner^(i+1) : ℕ) : ℤ) ∧ σ'.loc 26 = ((l2wAction.rows^(i+1) : ℕ) : ℤ) ∧
      σ'.loc 27 = ((l2wAction.cols^(i+1) : ℕ) : ℤ) ∧
      (∀ y, y ≠ 24 → y ≠ 25 → y ≠ 26 → y ≠ 27 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r)
    (dep-1) (fun _ => 16) ?_ ?_ ?_) ?_ (fun _ _ h => h)
  · refine ⟨(((d2 24 (by omega)).trans (c2 24 (by omega))).trans (b2 24 (by omega))).trans a1,
      by rw [d2 25 (by omega),c2 25 (by omega),b1]; simp,by rw [d2 26 (by omega),c1]; simp,
      by rw [d1]; simp,fun y h1 h2 h3 h4 => by rw [d2 y h4,c2 y h3,b2 y h2,a2 y h1],
      by rw [d3,c3,b3,a3],rfl⟩
  · rintro i σ' r' hi ⟨i1,i2,i3,i4,i5,i6,rfl⟩
    obtain ⟨w1,w2,w3⟩ := hv (i+2) (by omega) (by omega)
    have h23' : σ'.loc 23 = inner := (i5 23 (by omega) (by omega) (by omega) (by omega)).trans h23
    obtain ⟨q1,q2,q3⟩ := ESR.lt_cond (lim := lim) (r := r') (ESR.var i2) (ESR.var h23')
    refine ⟨q1,q2.mpr (by exact_mod_cast (l2wj_dep_spec hin (by omega)).mpr (by omega)),q3,?_⟩
    rw [pow_succ] at w1 w2 w3
    refine IEnds.setG (ESR.mulN (ESR.var i2) (ESR.const (hW' _ v1)) (hW' _ w1))
      (by simp only [Expr.cost]; omega) fun σ1 e1 e2 e3 => ?_
    refine IEnds.setG (ESR.mulN (ESR.var ((e2 26 (by omega)).trans i3)) (ESR.const (hW' _ v2)) (hW' _ w2))
      (by simp only [Expr.cost]; omega) fun σ2 f1 f2 f3 => ?_
    refine IEnds.setG (ESR.mulN (ESR.var (((f2 27 (by omega)).trans (e2 27 (by omega))).trans i4))
      (ESR.const (hW' _ v3)) (hW' _ w3)) (by simp only [Expr.cost]; omega) fun σ3 g1 g2 g3 => ?_
    have hi1 : ((i+1+1 : ℕ) : ℤ) ≤ lim.word := hW' _ (by
      have := Nat.lt_pow_self (n := i+2) (show 1 < l2wAction.inner by have := l2wj_inner_ge; omega)
      rw [pow_succ] at this; omega)
    refine IEnds.setJ (ESR.addN (ESR.var ((((g2 24 (by omega)).trans (f2 24 (by omega))).trans
      (e2 24 (by omega))).trans i1)) (ESR.const (n := 1) (hW' 1 hBpos)) hi1)
      (by simp only [Expr.cost]; omega) fun σ4 h1 h2 h3 => ⟨h1,?_,?_,?_,?_,?_,rfl⟩
    · rw [h2 25 (by omega),g2 25 (by omega),f2 25 (by omega),e1,pow_succ _ (i+1)]
    · rw [h2 26 (by omega),g2 26 (by omega),f1,pow_succ _ (i+1)]
    · rw [h2 27 (by omega),g1,pow_succ _ (i+1)]
    · intro y y1 y2 y3 y4
      rw [h2 y y1,g2 y y4,f2 y y3,e2 y y2,i5 y y1 y2 y3 y4]
    · rw [h3,g3,f3,e3,i6]
  · rintro σ' r' ⟨i1,i2,i3,i4,i5,i6,rfl⟩
    have h23' : σ'.loc 23 = inner := (i5 23 (by omega) (by omega) (by omega) (by omega)).trans h23
    have e : dep-1+1 = dep := by omega
    rw [e] at i1 i2 i3 i4
    obtain ⟨q1,q2,q3⟩ := ESR.lt_cond (lim := lim) (r := r') (ESR.var i2) (ESR.var h23')
    refine ⟨q1,fun h => ?_,q3,i1,i3,i4,i5,i6,rfl⟩
    have := (l2wj_dep_spec hin hd1).mp (by exact_mod_cast q2.mp h)
    omega
  · refine le_trans (Nat.add_le_add_right (l2wj_sum_le (B := 20) fun j _ => ?_) _) ?_
    · simp only [Cond.cost,Expr.cost]; try omega
    · simp only [Cond.cost,Expr.cost,l2wjDepthTime]; omega

end Depth

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 index stage, jobs: one class budget `rem` (cap, inner count, depth, the `4k` rounds)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Light.Sec2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem l2wj_rows_pos : 0 < l2wAction.rows := by
  obtain ⟨t,-,h1,-,-⟩ := l2wj_action; rw [h1]; positivity

theorem l2wj_cols_pos : 0 < l2wAction.cols := by
  obtain ⟨t,-,-,-,h3⟩ := l2wj_action; rw [h3]; positivity

namespace L2wjCfg

variable (c : L2wjCfg)

/-- The window cap of `rem`. -/
def capOf (rem : ℕ) : ℕ := rem*c.W/c.k
/-- The inner count of `rem`. -/
def innerOf (rem : ℕ) : ℕ := ∑ j ∈ Finset.range (c.capOf rem+1), c.W.choose j
/-- The depth and the chunk sizes of `rem`. -/
def depOf (rem : ℕ) : ℕ := l2wjDep (c.innerOf rem)
def RPOf (rem : ℕ) : ℕ := l2wAction.rows^c.depOf rem
def CPOf (rem : ℕ) : ℕ := l2wAction.cols^c.depOf rem

/-- The jobs of class budget `rem`. -/
def remJobs (μ : ℕ → ℤ) (rem : ℕ) : List L2wjRaw :=
  (List.range (4*c.k)).flatMap (c.τJobs μ (c.depOf rem) (c.RPOf rem) (c.CPOf rem) rem)

/-- The time of class budget `rem`. -/
def remTime (μ : ℕ → ℤ) (rem : ℕ) : ℕ :=
  l2wjDivTime (v 21 *' v 13) (v 9) (c.capOf rem)+l2wjInnerTime c.W (c.capOf rem)+
    l2wjDepthTime (c.depOf rem)+4+
    ((∑ τ ∈ Finset.range (4*c.k), (c.tauTime μ (c.RPOf rem) (c.CPOf rem) rem τ+10))+8)

/-- The word bound of the depth loop. -/
def Bw : ℕ := (l2wAction.inner*2^c.W)^11

end L2wjCfg

section Loops

variable {lim : Limits} {P : Program} {d : ℕ} {c : L2wjCfg} {μ0 : ℕ → ℤ} {live0 : Set ℤ}

theorem L2wjCfg.two_pow_le_Bw (c : L2wjCfg) : 2^c.W ≤ c.Bw := by
  unfold L2wjCfg.Bw
  calc 2^c.W ≤ l2wAction.inner*2^c.W := Nat.le_mul_of_pos_left _ (by have := l2wj_inner_ge; omega)
    _ ≤ _ := Nat.le_self_pow (by norm_num) _

set_option maxHeartbeats 32000000 in
theorem l2wjRem_iends {b : ℕ} {σ : State} {r : Set ℤ} {Ps : List L2wjRaw} {G rem : ℕ}
    (sT : L2wjSt c μ0 live0 σ r Ps G) (inp : c.InOk μ0 live0) (std : Std lim) (hd : d < lim.depth)
    (hb3 : P[b+3]? = some binomBody)
    (hroom : c.tab+8*(Ps.length+(c.remJobs μ0 rem).length) ≤ lim.space)
    (h21 : σ.loc 21 = rem) (hrem : rem ≤ c.Mh) (hk : 0 < c.k) (hWk : c.W ≤ c.k) (hMW : c.Mh ≤ c.W)
    (hG : G ≤ c.slot rem 0 0 0) (hBw : ((c.Bw : ℕ) : ℤ) ≤ lim.word)
    (hsm : c.Mh*c.W+c.k+1 ≤ c.Bw) :
    IEnds lim P d (l2wjRem b) σ r (c.remTime μ0 rem)
      (fun σ' r' => L2wjSt c μ0 live0 σ' r' (Ps ++ c.remJobs μ0 rem) (c.slot (rem+1) 0 0 0) ∧
        (∀ y, (y < 20 ∨ y = 21 ∨ 52 < y) → σ'.loc y = σ.loc y) ∧ r ⊆ r') := by
  have hR := sT.1
  have hft := c.fr_le_tab
  have hsp : (lim.space : ℤ) ≤ lim.word := std.space_le
  have hW : ∀ z ≤ lim.space, (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hsp
  have hB : ∀ z ≤ c.Bw, (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hBw
  have hgb : c.fr+c.W+7 ≤ c.gbase := by unfold L2wjCfg.gbase L2wjCfg.rc; omega
  have hgG := sT.2.2.2.2.2
  have hdb := inp.hdrb
  have hcap : c.capOf rem ≤ c.W := by
    unfold L2wjCfg.capOf
    have : rem*c.W/c.k ≤ rem :=
      Nat.div_le_of_le_mul (by rw [mul_comm c.k]; exact Nat.mul_le_mul_left rem hWk)
    omega
  have h2W := c.two_pow_le_Bw
  have hrW : rem*c.W ≤ c.Mh*c.W := Nat.mul_le_mul_right _ hrem
  unfold l2wjRem
  -- the cap
  refine IEnds.seq (l2wjDivTime (v 21 *' v 13) (v 9) (c.capOf rem))
    (l2wjDiv_iends (q := 22) (acc := 20) (A := rem*c.W) (Mv := c.k) (by omega)
      (fun σ' hl hm => ESR.mulN (ESR.var ((hl 21 (by omega) (by omega)).trans h21))
        (ESR.var ((hl 13 (by omega) (by omega)).trans hR.l13)) (hB _ (by omega)))
      (fun σ' hl hm => ESR.var ((hl 9 (by omega) (by omega)).trans hR.l9)) hk (hB _ (by omega)))
    ?_ (by unfold L2wjCfg.remTime; omega)
  rintro σ1 r1 ⟨a1,a2,a3,rfl⟩
  -- the inner count
  refine IEnds.seq (l2wjInnerTime c.W (c.capOf rem))
    (l2wjInner_iends (W := c.W) (cap := c.capOf rem) (fr := c.fr) hb3 std hd
      ((a2 13 (by omega) (by omega)).trans hR.l13) a1 ((a2 2 (by omega) (by omega)).trans hR.l2) hcap
      (by omega) (hB _ h2W)) ?_ (by unfold L2wjCfg.remTime; omega)
  rintro σ2 r2 ⟨b1,b2,b3,b4⟩
  have hin1 : 1 ≤ c.innerOf rem := by
    unfold L2wjCfg.innerOf; rw [Finset.sum_range_succ']; simp only [Nat.choose_zero_right]; omega
  have hinW : c.innerOf rem ≤ 2^c.W := l2wj_choose_sum_le (by omega)
  have hBd : (l2wAction.inner*c.innerOf rem)^11 ≤ c.Bw :=
    Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hinW) _
  -- the depth
  refine IEnds.seq (l2wjDepthTime (c.depOf rem))
    (l2wjDepth_iends (inner := c.innerOf rem) b1 hin1 (hB _ hBd)) ?_
    (by unfold L2wjCfg.remTime; omega)
  rintro σ3 r3 ⟨c1,c2,c3,c4,c5,hr3⟩
  subst r3
  refine IEnds.setG (ESR.const (n := 0) (hW 0 (by omega)))
    (by simp only [Expr.cost,L2wjCfg.remTime]; omega) fun σ4 d1 d2 d3 => ?_
  refine IEnds.setG (ESR.const (n := 0) (hW 0 (by omega)))
    (by simp only [Expr.cost,L2wjCfg.remTime]; omega) fun σ5 e1 e2 e3 => ?_
  have l5 : ∀ y, (y < 20 ∨ y = 21 ∨ y = 31 ∨ y = 32 ∨ 33 < y) → σ5.loc y = σ.loc y := fun y hy => by
    rw [e2 y (by omega),d2 y (by omega),c4 y (by omega) (by omega) (by omega) (by omega),
      b2 y (by omega) (by omega) (by omega),a2 y (by omega) (by omega)]
  have m5 : ∀ z, (z < c.fr ∨ c.fr+(c.W+2) ≤ z) → σ5.mem z = σ.mem z := fun z hz => by
    rw [e3,d3,c5,b3 z hz,a3]
  have st5 : L2wjSt c μ0 live0 σ5 r2 Ps (c.slot rem 0 0 0) := by
    obtain ⟨s1,s2,s3,s4,s5,s6⟩ := sT
    refine ⟨s1.keep fun y hy => l5 y (by omega),by rw [l5 50 (by omega),s2],
      fun z hz => by rw [m5 z (Or.inl hz)]; exact s3 z hz,s4.trans b4,?_,hgG.trans hG⟩
    exact s5.mono (fun z hz => m5 z (by omega)) b4 hG
  have hRP : 0 < c.RPOf rem := pow_pos l2wj_rows_pos _
  have hCP : 0 < c.CPOf rem := pow_pos l2wj_cols_pos _
  have k24 : σ5.loc 24 = ((c.depOf rem : ℕ) : ℤ) := by rw [e2 24 (by omega),d2 24 (by omega)]; exact c1
  have k26 : σ5.loc 26 = ((c.RPOf rem : ℕ) : ℤ) := by rw [e2 26 (by omega),d2 26 (by omega)]; exact c2
  have k27 : σ5.loc 27 = ((c.CPOf rem : ℕ) : ℤ) := by rw [e2 27 (by omega),d2 27 (by omega)]; exact c3
  have k30 : σ5.loc 30 = ((0/c.k : ℕ) : ℤ) := by rw [e1]; simp
  have k33 : σ5.loc 33 = ((0%c.k : ℕ) : ℤ) := by rw [e2 33 (by omega),d1]; simp
  -- the rounds
  refine IEnds.forVar (i := 34) (hi := k 4 *' v 9)
    (fun τ σ' r' => L2wjSt c μ0 live0 σ' r'
      (Ps ++ (List.range τ).flatMap (c.τJobs μ0 (c.depOf rem) (c.RPOf rem) (c.CPOf rem) rem))
      (c.slot rem τ 0 0) ∧ σ'.loc 30 = ((τ/c.k : ℕ) : ℤ) ∧ σ'.loc 33 = ((τ%c.k : ℕ) : ℤ) ∧
      (∀ y, (y < 30 ∨ 52 < y) → σ'.loc y = σ5.loc y) ∧ r2 ⊆ r')
    (4*c.k) (fun τ => c.tauTime μ0 (c.RPOf rem) (c.CPOf rem) rem τ) ?_ ?_ ?_ ?_ ?_ ?_
  · obtain ⟨s1,s2,s3,s4,s5,s6⟩ := st5
    refine ⟨⟨s1.keep fun y hy => by dsimp only; exact Function.update_of_ne (by omega) _ _,
      by dsimp only; rw [Function.update_of_ne (by omega),s2]; simp,s3,s4,by simpa using s5,s6⟩,
      by dsimp only; rw [Function.update_of_ne (by omega)]; exact k30,
      by dsimp only; rw [Function.update_of_ne (by omega)]; exact k33,
      fun y hy => by dsimp only; exact Function.update_of_ne (by omega) _ _,le_rfl⟩
  · rintro τ σ' r' hτ hloc ⟨i1,i2,i3,i4,i5⟩
    have hle := l2wj_flatMap_len_le (c.τJobs μ0 (c.depOf rem) (c.RPOf rem) (c.CPOf rem) rem) hτ
    have hrj : (c.remJobs μ0 rem).length =
        ((List.range (4*c.k)).flatMap (c.τJobs μ0 (c.depOf rem) (c.RPOf rem) (c.CPOf rem) rem)).length :=
      rfl
    refine IEnds.mono (l2wjTau_iends (dd := c.depOf rem) (RP := c.RPOf rem) (CP := c.CPOf rem)
      (rem := rem) (τ := τ) i1 inp hsp (by rw [List.length_append]; omega)
      (((i4 21 (by omega)).trans (l5 21 (by omega))).trans h21) hloc i2 i3
      ((i4 24 (by omega)).trans k24) ((i4 26 (by omega)).trans k26) ((i4 27 (by omega)).trans k27)
      hrem hτ le_rfl hRP hCP) le_rfl ?_
    rintro σ'' r'' ⟨e1,e2,e3,e4,e5⟩
    refine ⟨by rw [e4 34 (by omega),hloc],?_,?_,?_,?_,i5.trans e5⟩
    · obtain ⟨s1,s2,s3,s4,s5,s6⟩ := e1
      refine ⟨s1.keep fun y hy => by dsimp only; exact Function.update_of_ne (by omega) _ _,
        by dsimp only; rw [Function.update_of_ne (by omega),s2,List.range_succ,List.flatMap_append,
          List.flatMap_singleton,← List.append_assoc],s3,s4,?_,s6⟩
      simp only
      rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,← List.append_assoc]
      exact s5
    · dsimp only; rw [Function.update_of_ne (by omega)]; exact e2
    · dsimp only; rw [Function.update_of_ne (by omega)]; exact e3
    · intro y hy
      dsimp only; rw [Function.update_of_ne (by omega),e4 y (by omega)]; exact i4 y hy
  · rintro σ' r' hloc ⟨i1,i2,i3,i4,i5⟩
    refine ⟨?_,fun y hy => (i4 y (by omega)).trans (l5 y (by omega)),b4.trans i5⟩
    have e : c.slot rem (4*c.k) 0 0 = c.slot (rem+1) 0 0 0 := by unfold L2wjCfg.slot; ring
    rw [← e]; exact i1
  · rintro τ σ' r' hτ hloc ⟨i1,i2,i3,i4,i5⟩
    have h := ESR.mulN (lim := lim) (r := r') (ESR.const (n := 4) (hW 4 (by omega)))
      (ESR.var (((i4 9 (by omega)).trans (l5 9 (by omega))).trans hR.l9)) (hW _ (by omega))
    exact ⟨h.1,h.2.1,h.2.2⟩
  · exact hW _ (by omega)
  · refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Finset.sum_le_sum
      (g := fun τ => c.tauTime μ0 (c.RPOf rem) (c.CPOf rem) rem τ+10)
      fun j _ => by simp only [Expr.cost]; omega) _) _) ?_
    simp only [Expr.cost,L2wjCfg.remTime]; omega

end Loops

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 index stage, jobs: the prelude, the loop over class budgets, the record, the whole body
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Light.Sec2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace L2wjCfg

variable (c : L2wjCfg)

/-- All jobs (for `k > 0`). -/
def allJobs (μ : ℕ → ℤ) : List L2wjRaw := (List.range (c.Mh+1)).flatMap (c.remJobs μ)
/-- The jobs of the body. -/
def jobsOut (μ : ℕ → ℤ) : List L2wjRaw := if c.k = 0 then [] else c.allJobs μ
/-- The time of the loop over class budgets. -/
def loopTime (μ : ℕ → ℤ) : ℕ := (∑ rem ∈ Finset.range (c.Mh+1), (c.remTime μ rem+10))+8

end L2wjCfg

section Body

variable {lim : Limits} {P : Program} {d : ℕ} {c : L2wjCfg} {μ0 : ℕ → ℤ} {live0 : Set ℤ}

/-- The prelude time. -/
def l2wjPreTime (c : L2wjCfg) (K : ℕ) : ℕ := 12*c.M+10*K+20*c.W+16*c.Mh+800

set_option maxHeartbeats 32000000 in
theorem l2wjPre_iends {b : ℕ} {σ : State} {r : Set ℤ} (c : L2wjCfg) {s p K : ℕ}
    (hb1 : P[b+1]? = some pcClog4Body) (hb2 : P[b+2]? = some pcCeilBody)
    (hd : d < lim.depth) (hA : ∀ z, z ≤ lim.space → (z : ℤ) ≤ lim.word)
    (h1 : σ.loc 1 = c.r) (h2 : σ.loc 2 = c.fr)
    (m3 : σ.mem (c.r+3) = c.lay) (m10 : σ.mem (c.lay+10) = c.stop) (m0 : σ.mem c.stop = c.n)
    (m5 : σ.mem (c.stop+5) = s) (m6 : σ.mem (c.stop+6) = p) (mpt : σ.mem (c.r+5) = c.pt)
    (mct : σ.mem (c.r+6) = c.ct) (mbt : σ.mem (c.r+7) = c.bt)
    (lr : ∀ i < 8, ((c.r+i : ℕ) : ℤ) ∈ r) (l10 : ((c.lay+10 : ℕ) : ℤ) ∈ r) (l0 : (c.stop : ℤ) ∈ r)
    (l5 : ((c.stop+5 : ℕ) : ℤ) ∈ r) (l6 : ((c.stop+6 : ℕ) : ℤ) ∈ r)
    (hrf : c.r+8 ≤ c.fr) (hlay : c.lay+11 ≤ c.fr) (hstop : c.stop+7 ≤ c.fr) (hn1 : 1 ≤ c.n)
    (hM : c.M = Nat.clog 4 (s*p)) (hM4 : 4^c.M ≤ 2*c.n) (hK : ∀ j, j < K ↔ 1000*j < 10107*c.M)
    (hKle : K ≤ 11*c.M+1) (hMK : c.M ≤ K) (hk : c.k = K-c.M) (hWd : c.W = (36*c.M+24)/25)
    (hMh : c.Mh = c.M/2) (hroom : c.tab+2^20*(c.n+1)^2 ≤ lim.space) :
    IEnds lim P d (l2wjPre b) σ r (l2wjPreTime c K) (fun σ' r' =>
      c.Regs σ' ∧ σ'.loc 50 = 0 ∧ σ'.mem = σ.mem ∧ r ⊆ r') := by
  have hMn : c.M ≤ 2*c.n := (Nat.lt_pow_self (by norm_num : 1 < 4)).le.trans hM4
  have hft := c.fr_le_tab
  have hrcE : c.rc = c.fr+c.W+2 := rfl
  have hgE : c.gbase = c.rc+5 := rfl
  have hP : 2^20*(c.n+1)^2 = 2^20*(c.n*c.n)+2^21*c.n+2^20 := by ring
  have hnn : c.n ≤ c.n*c.n := Nat.le_mul_of_pos_right _ (by omega)
  have hNs : c.n*c.n ≤ lim.space := by omega
  have hsm : ∀ z, z ≤ 2^20*(c.n*c.n)+2^21*c.n+2^20 → (z : ℤ) ≤ lim.word := fun z hz =>
    hA z (by omega)
  have hIm : c.Imax ≤ c.tab := by unfold L2wjCfg.tab; omega
  have hN1 : 1 ≤ c.N := by unfold L2wjCfg.N; nlinarith
  have hr1 : 1 ≤ c.runs := by unfold L2wjCfg.runs; omega
  have hp1 : (c.Mh+1)*(4*c.k) ≤ (c.Mh+1)*(4*c.k)*c.N := Nat.le_mul_of_pos_right _ hN1
  have hp2 : (c.Mh+1)*(4*c.k)*c.N ≤ c.Imax := Nat.le_mul_of_pos_right _ hr1
  unfold l2wjPre l2wjPreTime
  -- lay
  refine IEnds.setG (ESR.load (w := ((c.lay : ℕ) : ℤ)) (ESR.addN (ESR.var h1)
    (ESR.const (hsm 3 (by omega))) (hA _ (by omega))) (by omega) m3 (lr 3 (by omega)))
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ1 a1 o1 n1 => ?_
  -- stop
  refine IEnds.setG (ESR.load (w := ((c.stop : ℕ) : ℤ)) (ESR.addN (ESR.var a1)
    (ESR.const (hsm 10 (by omega))) (hA _ (by omega))) (by omega) (by rw [n1]; exact m10) l10)
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ2 a2 o2 n2 => ?_
  -- n
  refine IEnds.setG (ESR.load (w := ((c.n : ℕ) : ℤ)) (ESR.var a2) (by omega) (by rw [n2,n1]; exact m0) l0)
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ3 a3 o3 n3 => ?_
  -- N
  refine IEnds.setG (ESR.mulN (ESR.var a3) (ESR.var a3) (hA _ hNs) : ESR lim σ3 r (v 5 *' v 5) ((c.N : ℕ) : ℤ))
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ4 a4 o4 n4 => ?_
  -- pt
  refine IEnds.setG (ESR.load (w := ((c.pt : ℕ) : ℤ)) (ESR.addN (ESR.var (((((o4 1 (by omega)).trans (o3 1 (by omega))).trans (o2 1 (by omega))).trans (o1 1 (by omega))).trans h1))
    (ESR.const (hsm 5 (by omega))) (hA _ (by omega))) (by omega) (by rw [n4,n3,n2,n1]; exact mpt) (lr 5 (by omega)))
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ5 a5 o5 n5 => ?_
  -- ct
  refine IEnds.setG (ESR.load (w := ((c.ct : ℕ) : ℤ)) (ESR.addN (ESR.var ((((((o5 1 (by omega)).trans (o4 1 (by omega))).trans (o3 1 (by omega))).trans (o2 1 (by omega))).trans (o1 1 (by omega))).trans h1))
    (ESR.const (hsm 6 (by omega))) (hA _ (by omega))) (by omega) (by rw [n5,n4,n3,n2,n1]; exact mct) (lr 6 (by omega)))
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ6 a6 o6 n6 => ?_
  -- bt
  refine IEnds.setG (ESR.load (w := ((c.bt : ℕ) : ℤ)) (ESR.addN (ESR.var (((((((o6 1 (by omega)).trans (o5 1 (by omega))).trans (o4 1 (by omega))).trans (o3 1 (by omega))).trans (o2 1 (by omega))).trans (o1 1 (by omega))).trans h1))
    (ESR.const (hsm 7 (by omega))) (hA _ (by omega))) (by omega) (by rw [n6,n5,n4,n3,n2,n1]; exact mbt) (lr 7 (by omega)))
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ7 a7 o7 n7 => ?_
  -- M
  have hσ7m : σ7.mem = σ.mem := by rw [n7,n6,n5,n4,n3,n2,n1]
  have hs7 : ESR lim σ7 r (M (v 4 +' k 5)) (s : ℤ) :=
    ESR.load (ESR.addN (ESR.var ((((((o7 4 (by omega)).trans (o6 4 (by omega))).trans (o5 4 (by omega))).trans (o4 4 (by omega))).trans (o3 4 (by omega))).trans a2)) (ESR.const (hsm 5 (by omega))) (hA _ (by omega))) (by omega)
      (by rw [hσ7m]; exact m5) l5
  have hp7 : ESR lim σ7 r (M (v 4 +' k 6)) (p : ℤ) :=
    ESR.load (ESR.addN (ESR.var ((((((o7 4 (by omega)).trans (o6 4 (by omega))).trans (o5 4 (by omega))).trans (o4 4 (by omega))).trans (o3 4 (by omega))).trans a2)) (ESR.const (hsm 6 (by omega))) (hA _ (by omega))) (by omega)
      (by rw [hσ7m]; exact m6) l6
  have hclog := l2_clog_imeets (P := P) (d := d+1) (μ := σ7.mem) (r := r) (s := s) (q := p)
    (B := 2*c.n+4) hb1 (hsm _ (by omega)) (by rw [← hM]; omega) (by omega)
  rw [← hM] at hclog
  refine IEnds.callG (x := 8) hclog (.cons hs7 (.cons hp7 .nil)) hd
    (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega)
    fun ret μ' r8 ⟨e1,e2,e3⟩ σ8 a8 o8 n8 => ?_
  rw [e1] at a8
  rw [e2] at n8
  -- K
  refine IEnds.callG (x := 9) (l2wbk_ceil_imeets (M := c.M) (T := K) (B := 10107*c.M+1000*K+20000)
    hb2 (hsm _ (by omega)) hK (by omega) (by omega) (by omega)) (.cons (ESR.var a8) .nil) hd
    (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega)
    fun ret' μ'' r9 ⟨f1,f2,f3⟩ σ9 a9 o9 n9 => ?_
  rw [f1] at a9
  rw [f2] at n9
  -- k
  have e10 : ESR lim σ9 r9 (v 9 -' v 8) ((c.k : ℕ) : ℤ) := by
    rw [hk]; exact ESR.subN (ESR.var a9) (ESR.var ((o9 8 (by omega)).trans a8)) hMK (hsm _ (by omega))
  refine IEnds.setG e10 (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ10 a10 o10 n10 => ?_
  -- S
  refine IEnds.setG (ESR.addN (ESR.const (hsm 4 (by omega))) (ESR.mulN (ESR.const (hsm 4 (by omega)))
    (ESR.var a10) (hsm _ (by omega))) (hsm _ (by omega)) : ESR lim σ10 r9 (k 4 +' k 4 *' v 9) ((c.S : ℕ) : ℤ))
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ11 a11 o11 n11 => ?_
  -- runs
  refine IEnds.setG (ESR.addN (ESR.mulN (ESR.const (hsm 2 (by omega))) (ESR.addN (ESR.var ((((o11 8 (by omega)).trans (o10 8 (by omega))).trans (o9 8 (by omega))).trans a8))
    (ESR.var ((o11 9 (by omega)).trans a10)) (hsm _ (by omega))) (hsm _ (by omega))) (ESR.const (hsm 1 (by omega)))
    (hsm _ (by omega)) : ESR lim σ11 r9 (k 2 *' (v 8 +' v 9) +' k 1) ((c.runs : ℕ) : ℤ))
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ12 a12 o12 n12 => ?_
  -- W
  refine IEnds.seq (l2wjDivTime (k 36 *' v 8 +' k 24) (k 25) c.W)
    (by
      have := l2wjDiv_iends (lim := lim) (P := P) (d := d) (σ := σ12) (r := r9) (q := 13) (acc := 20)
        (a := k 36 *' v 8 +' k 24) (m := k 25) (A := 36*c.M+24) (Mv := 25) (by omega)
        (fun σ' hl hm => ESR.addN (ESR.mulN (ESR.const (hsm 36 (by omega)))
          (ESR.var ((hl 8 (by omega) (by omega)).trans (((((o12 8 (by omega)).trans (o11 8 (by omega))).trans (o10 8 (by omega))).trans (o9 8 (by omega))).trans a8))) (hsm _ (by omega)))
          (ESR.const (hsm 24 (by omega))) (hsm _ (by omega)))
        (fun σ' hl hm => ESR.const (hsm 25 (by omega))) (by omega) (hsm _ (by omega))
      rw [← hWd] at this; exact this) ?_ (by simp only [Expr.cost,l2wjDivTime,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
  rintro σ13 r13 ⟨a13,o13,n13,hr13⟩
  subst r13
  -- Mh
  refine IEnds.seq (l2wjDivTime (v 8) (k 2) c.Mh)
    (by
      have := l2wjDiv_iends (lim := lim) (P := P) (d := d) (σ := σ13) (r := r9) (q := 14) (acc := 20)
        (a := v 8) (m := k 2) (A := c.M) (Mv := 2) (by omega)
        (fun σ' hl hm => ESR.var ((hl 8 (by omega) (by omega)).trans ((((((o13 8 (by omega) (by omega)).trans (o12 8 (by omega))).trans (o11 8 (by omega))).trans (o10 8 (by omega))).trans (o9 8 (by omega))).trans a8)))
        (fun σ' hl hm => ESR.const (hsm 2 (by omega))) (by omega) (hsm _ (by omega))
      rw [← hMh] at this; exact this) ?_ (by simp only [Expr.cost,l2wjDivTime,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
  rintro σ14 r14 ⟨a14,o14,n14,hr14⟩
  subst r14
  -- rc
  refine IEnds.setG (ESR.addN (ESR.addN (ESR.var (((((((((((((((o14 2 (by omega) (by omega)).trans (o13 2 (by omega) (by omega))).trans (o12 2 (by omega))).trans (o11 2 (by omega))).trans (o10 2 (by omega))).trans (o9 2 (by omega))).trans (o8 2 (by omega))).trans (o7 2 (by omega))).trans (o6 2 (by omega))).trans (o5 2 (by omega))).trans (o4 2 (by omega))).trans (o3 2 (by omega))).trans (o2 2 (by omega))).trans (o1 2 (by omega))).trans h2)) (ESR.var ((o14 13 (by omega) (by omega)).trans a13)) (hA _ (by omega)))
    (ESR.const (hsm 2 (by omega))) (hA _ (by omega)) : ESR lim σ14 r9 (v 2 +' v 13 +' k 2) ((c.rc : ℕ) : ℤ))
    (by simp only [Expr.cost,l2wjDivTime,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ15 a15 o15 n15 => ?_
  -- gbase
  refine IEnds.setG (ESR.addN (ESR.var a15) (ESR.const (hsm 5 (by omega))) (hA _ (by omega)) :
    ESR lim σ15 r9 (v 19 +' k 5) ((c.gbase : ℕ) : ℤ))
    (by simp only [Expr.cost,l2wjDivTime,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ16 a16 o16 n16 => ?_
  -- tab
  have hImE : c.Imax = (c.Mh+1)*(4*c.k)*c.N*c.runs := rfl
  have hTE : c.tab = c.gbase+10*c.Imax := rfl
  have eTab : ESR lim σ16 r9 (v 17 +' k 10 *' ((v 14 +' k 1) *' (k 4 *' v 9) *' v 6 *' v 15))
      ((c.tab : ℕ) : ℤ) :=
    ESR.addN (ESR.var a16) (ESR.mulN (ESR.const (hsm 10 (by omega)))
      (ESR.mulN (ESR.mulN (ESR.mulN (ESR.addN (ESR.var (((o16 14 (by omega)).trans (o15 14 (by omega))).trans a14)) (ESR.const (hsm 1 (by omega)))
        (hsm _ (by omega))) (ESR.mulN (ESR.const (hsm 4 (by omega))) (ESR.var (((((((o16 9 (by omega)).trans (o15 9 (by omega))).trans (o14 9 (by omega) (by omega))).trans (o13 9 (by omega) (by omega))).trans (o12 9 (by omega))).trans (o11 9 (by omega))).trans a10)) (hsm _ (by omega)))
        (hA _ (by omega))) (ESR.var (((((((((((((o16 6 (by omega)).trans (o15 6 (by omega))).trans (o14 6 (by omega) (by omega))).trans (o13 6 (by omega) (by omega))).trans (o12 6 (by omega))).trans (o11 6 (by omega))).trans (o10 6 (by omega))).trans (o9 6 (by omega))).trans (o8 6 (by omega))).trans (o7 6 (by omega))).trans (o6 6 (by omega))).trans (o5 6 (by omega))).trans a4)) (hA _ (by omega))) (ESR.var (((((o16 15 (by omega)).trans (o15 15 (by omega))).trans (o14 15 (by omega) (by omega))).trans (o13 15 (by omega) (by omega))).trans a12)) (hA _ (by omega)))
      (hA _ (by omega))) (hA _ (by omega))
  refine IEnds.setG eTab (by simp only [Expr.cost,l2wjDivTime,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ17 a17 o17 n17 => ?_
  -- #jobs
  refine IEnds.setJ (ESR.const (n := 0) (hsm 0 (by omega))) (by simp only [Expr.cost,l2wjDivTime,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    fun σ18 a18 o18 n18 => ⟨?_,by simpa using a18,by rw [n18,n17,n16,n15,n14,n13,n12,n11,n10,n9,n8,n7,n6,n5,n4,n3,n2,n1],e3.trans f3⟩
  exact ⟨(((((((((((((((((((o18 1 (by omega)).trans (o17 1 (by omega))).trans (o16 1 (by omega))).trans (o15 1 (by omega))).trans (o14 1 (by omega) (by omega))).trans (o13 1 (by omega) (by omega))).trans (o12 1 (by omega))).trans (o11 1 (by omega))).trans (o10 1 (by omega))).trans (o9 1 (by omega))).trans (o8 1 (by omega))).trans (o7 1 (by omega))).trans (o6 1 (by omega))).trans (o5 1 (by omega))).trans (o4 1 (by omega))).trans (o3 1 (by omega))).trans (o2 1 (by omega))).trans (o1 1 (by omega))).trans h1),(((((((((((((((((((o18 2 (by omega)).trans (o17 2 (by omega))).trans (o16 2 (by omega))).trans (o15 2 (by omega))).trans (o14 2 (by omega) (by omega))).trans (o13 2 (by omega) (by omega))).trans (o12 2 (by omega))).trans (o11 2 (by omega))).trans (o10 2 (by omega))).trans (o9 2 (by omega))).trans (o8 2 (by omega))).trans (o7 2 (by omega))).trans (o6 2 (by omega))).trans (o5 2 (by omega))).trans (o4 2 (by omega))).trans (o3 2 (by omega))).trans (o2 2 (by omega))).trans (o1 2 (by omega))).trans h2),((((((((((((((((((o18 3 (by omega)).trans (o17 3 (by omega))).trans (o16 3 (by omega))).trans (o15 3 (by omega))).trans (o14 3 (by omega) (by omega))).trans (o13 3 (by omega) (by omega))).trans (o12 3 (by omega))).trans (o11 3 (by omega))).trans (o10 3 (by omega))).trans (o9 3 (by omega))).trans (o8 3 (by omega))).trans (o7 3 (by omega))).trans (o6 3 (by omega))).trans (o5 3 (by omega))).trans (o4 3 (by omega))).trans (o3 3 (by omega))).trans (o2 3 (by omega))).trans a1),(((((((((((((((((o18 4 (by omega)).trans (o17 4 (by omega))).trans (o16 4 (by omega))).trans (o15 4 (by omega))).trans (o14 4 (by omega) (by omega))).trans (o13 4 (by omega) (by omega))).trans (o12 4 (by omega))).trans (o11 4 (by omega))).trans (o10 4 (by omega))).trans (o9 4 (by omega))).trans (o8 4 (by omega))).trans (o7 4 (by omega))).trans (o6 4 (by omega))).trans (o5 4 (by omega))).trans (o4 4 (by omega))).trans (o3 4 (by omega))).trans a2),((((((((((((((((o18 5 (by omega)).trans (o17 5 (by omega))).trans (o16 5 (by omega))).trans (o15 5 (by omega))).trans (o14 5 (by omega) (by omega))).trans (o13 5 (by omega) (by omega))).trans (o12 5 (by omega))).trans (o11 5 (by omega))).trans (o10 5 (by omega))).trans (o9 5 (by omega))).trans (o8 5 (by omega))).trans (o7 5 (by omega))).trans (o6 5 (by omega))).trans (o5 5 (by omega))).trans (o4 5 (by omega))).trans a3),(((((((((((((((o18 6 (by omega)).trans (o17 6 (by omega))).trans (o16 6 (by omega))).trans (o15 6 (by omega))).trans (o14 6 (by omega) (by omega))).trans (o13 6 (by omega) (by omega))).trans (o12 6 (by omega))).trans (o11 6 (by omega))).trans (o10 6 (by omega))).trans (o9 6 (by omega))).trans (o8 6 (by omega))).trans (o7 6 (by omega))).trans (o6 6 (by omega))).trans (o5 6 (by omega))).trans a4),((((((((((((((o18 7 (by omega)).trans (o17 7 (by omega))).trans (o16 7 (by omega))).trans (o15 7 (by omega))).trans (o14 7 (by omega) (by omega))).trans (o13 7 (by omega) (by omega))).trans (o12 7 (by omega))).trans (o11 7 (by omega))).trans (o10 7 (by omega))).trans (o9 7 (by omega))).trans (o8 7 (by omega))).trans (o7 7 (by omega))).trans (o6 7 (by omega))).trans a5),(((((((((((o18 8 (by omega)).trans (o17 8 (by omega))).trans (o16 8 (by omega))).trans (o15 8 (by omega))).trans (o14 8 (by omega) (by omega))).trans (o13 8 (by omega) (by omega))).trans (o12 8 (by omega))).trans (o11 8 (by omega))).trans (o10 8 (by omega))).trans (o9 8 (by omega))).trans a8),(((((((((o18 9 (by omega)).trans (o17 9 (by omega))).trans (o16 9 (by omega))).trans (o15 9 (by omega))).trans (o14 9 (by omega) (by omega))).trans (o13 9 (by omega) (by omega))).trans (o12 9 (by omega))).trans (o11 9 (by omega))).trans a10),((((((((o18 10 (by omega)).trans (o17 10 (by omega))).trans (o16 10 (by omega))).trans (o15 10 (by omega))).trans (o14 10 (by omega) (by omega))).trans (o13 10 (by omega) (by omega))).trans (o12 10 (by omega))).trans a11),
    (((((((((((((o18 11 (by omega)).trans (o17 11 (by omega))).trans (o16 11 (by omega))).trans (o15 11 (by omega))).trans (o14 11 (by omega) (by omega))).trans (o13 11 (by omega) (by omega))).trans (o12 11 (by omega))).trans (o11 11 (by omega))).trans (o10 11 (by omega))).trans (o9 11 (by omega))).trans (o8 11 (by omega))).trans (o7 11 (by omega))).trans a6),((((((((((((o18 12 (by omega)).trans (o17 12 (by omega))).trans (o16 12 (by omega))).trans (o15 12 (by omega))).trans (o14 12 (by omega) (by omega))).trans (o13 12 (by omega) (by omega))).trans (o12 12 (by omega))).trans (o11 12 (by omega))).trans (o10 12 (by omega))).trans (o9 12 (by omega))).trans (o8 12 (by omega))).trans a7),((((((o18 13 (by omega)).trans (o17 13 (by omega))).trans (o16 13 (by omega))).trans (o15 13 (by omega))).trans (o14 13 (by omega) (by omega))).trans a13),(((((o18 14 (by omega)).trans (o17 14 (by omega))).trans (o16 14 (by omega))).trans (o15 14 (by omega))).trans a14),(((((((o18 15 (by omega)).trans (o17 15 (by omega))).trans (o16 15 (by omega))).trans (o15 15 (by omega))).trans (o14 15 (by omega) (by omega))).trans (o13 15 (by omega) (by omega))).trans a12),((o18 16 (by omega)).trans a17),(((o18 17 (by omega)).trans (o17 17 (by omega))).trans a16),((((o18 19 (by omega)).trans (o17 19 (by omega))).trans (o16 19 (by omega))).trans a15)⟩

set_option maxHeartbeats 16000000 in
theorem l2wjLoop_iends {b : ℕ} {σ : State} {r : Set ℤ}
    (sT : L2wjSt c μ0 live0 σ r [] c.gbase) (inp : c.InOk μ0 live0) (std : Std lim)
    (hd : d < lim.depth) (hb3 : P[b+3]? = some binomBody)
    (hroom : c.tab+8*(c.allJobs μ0).length ≤ lim.space) (hk : 0 < c.k) (hWk : c.W ≤ c.k)
    (hMW : c.Mh ≤ c.W) (hBw : ((c.Bw : ℕ) : ℤ) ≤ lim.word) (hsm : c.Mh*c.W+c.k+1 ≤ c.Bw) :
    IEnds lim P d (Stmt.for 21 (v 14 +' k 1) (l2wjRem b)) σ r (c.loopTime μ0)
      (fun σ' r' => L2wjSt c μ0 live0 σ' r' (c.allJobs μ0) (c.slot (c.Mh+1) 0 0 0) ∧
        (∀ y, y < 20 → σ'.loc y = σ.loc y) ∧ r ⊆ r') := by
  have hR := sT.1
  have hft := c.fr_le_tab
  have hsp : (lim.space : ℤ) ≤ lim.word := std.space_le
  have hW : ∀ z ≤ lim.space, (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hsp
  have hMs : c.Mh+1 ≤ lim.space := by
    have := inp.clsb; omega
  refine IEnds.forVar (i := 21) (hi := v 14 +' k 1)
    (fun rem σ' r' => L2wjSt c μ0 live0 σ' r' ((List.range rem).flatMap (c.remJobs μ0))
      (c.slot rem 0 0 0) ∧ (∀ y, (y < 20 ∨ 52 < y) → σ'.loc y = σ.loc y) ∧ r ⊆ r')
    (c.Mh+1) (fun rem => c.remTime μ0 rem) ?_ ?_ ?_ ?_ (hW _ hMs) ?_
  · obtain ⟨s1,s2,s3,s4,s5,s6⟩ := sT
    have e : c.slot 0 0 0 0 = c.gbase := by unfold L2wjCfg.slot; simp
    refine ⟨⟨s1.keep fun y hy => by dsimp only; exact Function.update_of_ne (by omega) _ _,
      by dsimp only; rw [Function.update_of_ne (by omega),s2]; simp,s3,s4,by simpa [e] using s5,
      by rw [e]⟩,fun y hy => by dsimp only; exact Function.update_of_ne (by omega) _ _,le_rfl⟩
  · rintro rem σ' r' hrem hloc ⟨i1,i2,i3⟩
    have hle := l2wj_flatMap_len_le (c.remJobs μ0) hrem
    refine IEnds.mono (l2wjRem_iends (b := b) (rem := rem) i1 inp std hd hb3
      (by unfold L2wjCfg.allJobs at hroom; omega) hloc (by omega) hk hWk hMW le_rfl hBw hsm)
      le_rfl ?_
    rintro σ'' r'' ⟨e1,e2,e3⟩
    refine ⟨by rw [e2 21 (by omega),hloc],?_,?_,i3.trans e3⟩
    · obtain ⟨s1,s2,s3,s4,s5,s6⟩ := e1
      refine ⟨s1.keep fun y hy => by dsimp only; exact Function.update_of_ne (by omega) _ _,
        by dsimp only; rw [Function.update_of_ne (by omega),s2,List.range_succ,List.flatMap_append,
          List.flatMap_singleton],s3,s4,?_,s6⟩
      simp only
      rw [List.range_succ,List.flatMap_append,List.flatMap_singleton]
      exact s5
    · intro y hy
      dsimp only; rw [Function.update_of_ne (by omega),e2 y (by omega)]; exact i2 y hy
  · rintro σ' r' hloc ⟨i1,i2,i3⟩
    exact ⟨i1,fun y hy => i2 y (by omega),i3⟩
  · rintro rem σ' r' hrem hloc ⟨i1,i2,i3⟩
    have h := ESR.addN (lim := lim) (r := r') (ESR.var ((i2 14 (by omega)).trans hR.l14))
      (ESR.const (n := 1) (hW 1 (by omega))) (hW _ hMs)
    exact ⟨h.1,h.2.1,h.2.2⟩
  · refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Finset.sum_le_sum
      (g := fun rem => c.remTime μ0 rem+10) fun j _ => by simp only [Expr.cost]; omega) _) _) ?_
    simp only [Expr.cost,L2wjCfg.loopTime]; omega

/-- The time of the record. -/
def l2wjPostTime : ℕ :=
  l2wjStoresTime (v 19) [v 16 +' k 8 *' v 50,v 16,v 50,v 3,M (v 1 +' k 4)]+2

set_option maxHeartbeats 8000000 in
theorem l2wjPost_iends {σ : State} {r : Set ℤ} {D : List L2wjRaw} {Bz : ℤ} (hR : c.Regs σ)
    (h50 : σ.loc 50 = D.length) (mB : σ.mem (c.r+4) = Bz) (lB : ((c.r+4 : ℕ) : ℤ) ∈ r)
    (hrf : c.r+5 ≤ c.fr) (hroom : c.tab+8*D.length ≤ lim.space)
    (hA : ∀ z, z ≤ lim.space → (z : ℤ) ≤ lim.word) :
    IEnds lim P d l2wjPost σ r l2wjPostTime (fun σ' r' => σ'.loc 0 = c.rc ∧
      Seg σ'.mem c.rc [((c.tab+8*D.length : ℕ) : ℤ),(c.tab : ℤ),(D.length : ℤ),(c.lay : ℤ),Bz] ∧
      (∀ z, (z < c.rc ∨ c.rc+5 ≤ z) → σ'.mem z = σ.mem z) ∧ r ⊆ r' ∧
      ∀ j < 5, ((c.rc+j : ℕ) : ℤ) ∈ r') := by
  have hft := c.fr_le_tab
  have hrc : c.rc+5 ≤ c.tab := by unfold L2wjCfg.tab L2wjCfg.gbase; omega
  have hrc' : c.fr < c.rc := by unfold L2wjCfg.rc; omega
  unfold l2wjPost
  refine IEnds.seq (l2wjStoresTime (v 19) [v 16 +' k 8 *' v 50,v 16,v 50,v 3,M (v 1 +' k 4)])
    (l2wjStores_iends (B := c.rc) (i := 0)
      (zs := [((c.tab+8*D.length : ℕ) : ℤ),(c.tab : ℤ),(D.length : ℤ),(c.lay : ℤ),Bz])
      (by simp; omega) (hA _ (by simp; omega)) ?_) ?_ (by unfold l2wjPostTime; omega)
  · intro σ' r' hl hm hr
    have l : ∀ y, σ'.loc y = σ.loc y := fun y => by rw [hl]
    refine ⟨ESR.var ((l 19).trans hR.l19),.cons (ESR.addN (ESR.var ((l 16).trans hR.l16))
      (ESR.mulN (ESR.const (hA 8 (by omega))) (ESR.var ((l 50).trans h50)) (hA _ (by omega)))
      (hA _ (by omega))) (.cons (ESR.var ((l 16).trans hR.l16)) (.cons (ESR.var ((l 50).trans h50))
      (.cons (ESR.var ((l 3).trans hR.l3)) (.cons (ESR.load (ESR.addN (ESR.var ((l 1).trans hR.l1))
        (ESR.const (hA 4 (by omega))) (hA _ (by omega))) (by omega)
        (by rw [hm _ (Or.inl (by omega))]; exact mB) (hr lB)) .nil))))⟩
  · rintro σ1 r1 ⟨a1,a2,a3,a4,a5⟩
    refine IEnds.setJ (ESR.var (((congrFun a1 19).trans hR.l19)))
      (by unfold l2wjPostTime; simp only [Expr.cost]; omega) fun σ2 b1 b2 b3 => ⟨b1,?_,?_,a4,?_⟩
    · intro i hi
      rw [b3]
      have := a2 i (by simpa using hi)
      simpa using this
    · intro z hz; rw [b3]; exact a3 z (by simpa using hz)
    · intro j hj; have := a5 j (by simpa using hj); simpa using this

end Body

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 index stage, jobs: the whole body (prelude, `k = 0` test, loop, record)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Light.Sec2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- The time of the body. -/
def l2wjBodyTime (c : L2wjCfg) (K : ℕ) (μ : ℕ → ℤ) : ℕ :=
  l2wjPreTime c K+(4+(if c.k = 0 then 0 else c.loopTime μ))+l2wjPostTime

theorem L2wjCfg.slot_top (c : L2wjCfg) : c.slot (c.Mh+1) 0 0 0 = c.tab := by
  unfold L2wjCfg.slot L2wjCfg.tab L2wjCfg.Imax; ring

section Body

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 16000000 in
theorem l2wjBody_iends {b : ℕ} {σ : State} {r : Set ℤ} (c : L2wjCfg) {s p K : ℕ} {Bz : ℤ}
    (hb1 : P[b+1]? = some pcClog4Body) (hb2 : P[b+2]? = some pcCeilBody)
    (hb3 : P[b+3]? = some binomBody) (std : Std lim) (hd : d < lim.depth)
    (h1 : σ.loc 1 = c.r) (h2 : σ.loc 2 = c.fr)
    (m3 : σ.mem (c.r+3) = c.lay) (m4 : σ.mem (c.r+4) = Bz) (m10 : σ.mem (c.lay+10) = c.stop)
    (m0 : σ.mem c.stop = c.n) (m5 : σ.mem (c.stop+5) = s) (m6 : σ.mem (c.stop+6) = p)
    (mpt : σ.mem (c.r+5) = c.pt) (mct : σ.mem (c.r+6) = c.ct) (mbt : σ.mem (c.r+7) = c.bt)
    (lr : ∀ i < 8, ((c.r+i : ℕ) : ℤ) ∈ r) (l10 : ((c.lay+10 : ℕ) : ℤ) ∈ r) (l0 : (c.stop : ℤ) ∈ r)
    (l5 : ((c.stop+5 : ℕ) : ℤ) ∈ r) (l6 : ((c.stop+6 : ℕ) : ℤ) ∈ r)
    (hrf : c.r+8 ≤ c.fr) (hlay : c.lay+11 ≤ c.fr) (hstop : c.stop+7 ≤ c.fr) (hn1 : 1 ≤ c.n)
    (hM : c.M = Nat.clog 4 (s*p)) (hM4 : 4^c.M ≤ 2*c.n) (hK : ∀ j, j < K ↔ 1000*j < 10107*c.M)
    (hKle : K ≤ 11*c.M+1) (hMK : c.M ≤ K) (hk : c.k = K-c.M) (hWd : c.W = (36*c.M+24)/25)
    (hMh : c.Mh = c.M/2) (hWk : 0 < c.k → c.W ≤ c.k) (hMW : c.Mh ≤ c.W)
    (inp : 0 < c.k → c.InOk σ.mem r)
    (hroom : c.tab+8*(c.jobsOut σ.mem).length+2^20*(c.n+1)^2 ≤ lim.space)
    (hBw : ((c.Bw : ℕ) : ℤ) ≤ lim.word) (hsm : c.Mh*c.W+c.k+1 ≤ c.Bw) :
    IEnds lim P d (l2wjBody b) σ r (l2wjBodyTime c K σ.mem) (fun σ' r' =>
      σ'.loc 0 = c.rc ∧
      Seg σ'.mem c.rc [((c.tab+8*(c.jobsOut σ.mem).length : ℕ) : ℤ),(c.tab : ℤ),
        ((c.jobsOut σ.mem).length : ℤ),(c.lay : ℤ),Bz] ∧
      (∀ j < 5, ((c.rc+j : ℕ) : ℤ) ∈ r') ∧ L2wjTab c σ'.mem r' c.tab (c.jobsOut σ.mem) ∧
      (∀ z < c.fr, σ'.mem z = σ.mem z) ∧ r ⊆ r') := by
  have hA : ∀ z, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz =>
    le_trans (by exact_mod_cast hz) std.space_le
  have hft := c.fr_le_tab
  have hrcE : c.rc = c.fr+c.W+2 := rfl
  have hgE : c.gbase = c.rc+5 := rfl
  have hgt : c.gbase ≤ c.tab := by unfold L2wjCfg.tab; omega
  unfold l2wjBody l2wjBodyTime
  obtain ⟨B,hB⟩ : ∃ B, B = (if c.k = 0 then 0 else c.loopTime σ.mem) := ⟨_,rfl⟩
  rw [← hB]
  refine IEnds.seq (l2wjPreTime c K) (l2wjPre_iends c hb1 hb2 hd hA h1 h2 m3 m10 m0 m5 m6 mpt mct mbt
    lr l10 l0 l5 l6 hrf hlay hstop hn1 hM hM4 hK hKle hMK hk hWd hMh (by omega)) ?_ (by omega)
  rintro σ1 r1 ⟨R1,z1,mm1,rr1⟩
  have st1 : L2wjSt c σ.mem r σ1 r1 [] c.gbase :=
    ⟨R1,by rw [z1]; simp,fun z _ => by rw [mm1],rr1,fun j hj => absurd hj (by simp),le_rfl⟩
  refine IEnds.seq (4+B) (Q₁ := fun σ' r' => L2wjSt c σ.mem r σ' r' (c.jobsOut σ.mem) c.tab ∧
    (∀ y, y < 20 → σ'.loc y = σ1.loc y) ∧ r1 ⊆ r') ?_ ?_ (by omega)
  · obtain ⟨q1,q2,q3⟩ := ESR.eq_cond (lim := lim) (r := r1) (σ := σ1) (ESR.var R1.l9)
      (ESR.const (n := 0) (hA 0 (by omega)))
    refine IEnds.ite q1 q3 (fun h => ?_) (fun h => ?_) (by simp only [Cond.cost,Expr.cost]; omega)
    · have hk0 : c.k = 0 := by have := q2.mp h; exact_mod_cast this
      have hj : c.jobsOut σ.mem = [] := by simp [L2wjCfg.jobsOut,hk0]
      rw [hj]
      obtain ⟨s1,s2,s3,s4,s5,s6⟩ := st1
      exact IEnds.skip ⟨⟨s1,s2,s3,s4,fun j hj => absurd hj (by simp),hgt⟩,fun _ _ => rfl,le_rfl⟩
    · have hk0 : c.k ≠ 0 := fun h' => h (q2.mpr (by simp [h']))
      have hj : c.jobsOut σ.mem = c.allJobs σ.mem := by simp [L2wjCfg.jobsOut,hk0]
      rw [hj] at hroom ⊢
      rw [hB,if_neg hk0]
      refine IEnds.mono (l2wjLoop_iends (b := b) st1 (inp (by omega)) std hd hb3 (by omega) (by omega)
        (hWk (by omega)) hMW hBw hsm) (by simp only [Cond.cost,Expr.cost]; omega) ?_
      rintro σ' r' ⟨e1,e2,e3⟩
      rw [c.slot_top] at e1
      exact ⟨e1,e2,e3⟩
  · rintro σ2 r2 ⟨st2,f2,rr2⟩
    obtain ⟨s1,s2,s3,s4,s5,s6⟩ := st2
    refine IEnds.mono (l2wjPost_iends (D := c.jobsOut σ.mem) (Bz := Bz) s1 s2
      (by rw [s3 _ (by omega)]; exact m4) (s4 (lr 4 (by omega))) (by omega) (by omega) hA)
      (by omega) ?_
    rintro σ3 r3 ⟨g1,g2,g3,g4,g5⟩
    refine ⟨g1,g2,g5,s5.mono (fun z hz => g3 z (by omega)) g4 le_rfl,
      fun z hz => by rw [g3 z (by omega)]; exact s3 z hz,rr1.trans (rr2.trans g4)⟩

end Body

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 index stage, jobs: the jobs the body writes are the plan of the grid items

`l2wjCfgOf` fixes the scalars of a run from the instance. The input tables give `InOk`
(`l2wj_inOk`); the table rows are `(l2wIxPlan items).map l2wjToRaw` (`l2wj_allJobs_eq`); the
table and the record give `L2WPlanAt` (`l2wj_planAt`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Light.Sec2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- A job as the table stores it. -/
def l2wjToRaw {M k : ℕ} (J : L2WJob M k) : L2wjRaw := ⟨J.rows,J.cols,J.depth,l2wGroupWords J.grp⟩

theorem l2wj_flatMap_congr {α β : Type*} {l : List α} {f g : α → List β} (h : ∀ a ∈ l, f a = g a) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons]
    rw [h a (by simp),ih (fun b hb => h b (by simp [hb]))]

theorem l2wj_span_get {live : Set ℤ} {a : ℕ} {n : ℤ} (h : oracleLightDenseSpan live (a : ℤ) n)
    {i : ℕ} (hi : (i : ℤ) < n) : ((a+i : ℕ) : ℤ) ∈ live := by
  have := h i (by positivity) hi; push_cast; exact this

theorem l2wj_headD_map {f : ℕ → ℕ} {L : ℕ} (hL : 0 < L) : ((List.range L).map f).headD 0 = f 0 := by
  obtain ⟨m,rfl⟩ : ∃ m, L = m+1 := ⟨L-1,by omega⟩
  rw [List.range_succ_eq_map]; simp

theorem l2wj_toNat {z : ℕ} : ((z : ℤ)).toNat = z := Int.toNat_natCast z

section Link

variable (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)

/-- The scalars of a run, from the instance. -/
def l2wjCfgOf (r fr lay stop pt ct bt : ℕ) : L2wjCfg :=
  ⟨r,fr,lay,stop,x.n,pt,ct,bt,mid x hp,outer x hp,l2Win x hp,mid x hp/2⟩

variable {x hp} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp}

/-- The grid chunking as the table stores it. -/
theorem l2wj_grid_map [NeZero (outer x hp)] (hW : l2Win x hp ≤ outer x hp)
    (g : L2WGroup (mid x hp) (outer x hp)) (rows : List ℕ) (cols : List (ℕ × ℕ × ℕ)) :
    (l2wGridJobs x hp hW g rows cols).map l2wjToRaw =
      l2wjRowJobs rows cols (l2wAction.rows^l2wDepth x hp hW g) (l2wAction.cols^l2wDepth x hp hW g)
        (l2wDepth x hp hW g) (l2wGroupWords g) := by
  simp only [l2wGridJobs,l2wChunks,l2wjRowJobs,l2wjColJobs,List.map_flatMap,List.flatMap_map,
    List.map_map]
  rfl

variable {r fr lay stop pt ct bt : ℕ}

theorem l2wj_bk (c : L2wjCfg) {mem : ℕ → ℤ} {live : Set ℤ} {top : ℕ} (ck : c.k = outer x hp) (cbt : c.bt = bt)
    (hB : L2WBucketsAt x hp hn source mem live bt top) :
    ∀ τ < 4*c.k, ∃ (πp nb op : ℕ) (π off : ℕ → ℕ),
      c.πp mem τ = πp ∧ c.nb mem τ = nb ∧ c.op mem τ = op ∧
      (∀ i < 3, ∃ w : ℕ, mem (c.bt+3*τ+i) = w) ∧
      (∀ i < x.n*x.n, mem (πp+i) = (π i : ℤ) ∧ π i < x.n*x.n) ∧
      (∀ b ≤ nb, mem (op+b) = (off b : ℤ)) ∧
      off 0 = 0 ∧ off nb = x.n*x.n ∧ (∀ b < nb, off b < off (b+1)) ∧
      πp+x.n*x.n ≤ top ∧ op+nb+1 ≤ top ∧
      oracleLightDenseSpan live πp (x.n*x.n) ∧ oracleLightDenseSpan live op (nb+1) := by
  obtain ⟨hB1,hB2,hB3⟩ := hB
  intro τ hτ
  rw [ck] at hτ
  have hk : 0 < outer x hp := by omega
  obtain ⟨πp,nb,op,π,off,hseg,hπ,-,hoff,o0,oN,oinc,-,-,h1,h2,s1,s2⟩ :=
    hB3 (l2wjSideOf (outer x hp) τ) (l2wjOppOf (outer x hp) τ) (τ%outer x hp) (Nat.mod_lt _ hk)
  rw [(l2wj_tau_enc hτ).1] at hseg
  have e0 : mem (bt+3*τ) = πp := by simpa using hseg 0 (by simp)
  have e1 : mem (bt+3*τ+1) = nb := by simpa using hseg 1 (by simp)
  have e2 : mem (bt+3*τ+2) = op := by simpa using hseg 2 (by simp)
  refine ⟨πp,nb,op,π,off,?_,?_,?_,?_,fun i hi => hπ i hi,hoff,o0,oN,oinc,h1,h2,s1,s2⟩
  · simp only [L2wjCfg.πp,l2wjW,cbt,e0,l2wj_toNat]
  · simp only [L2wjCfg.nb,l2wjW,cbt,e1,l2wj_toNat]
  · simp only [L2wjCfg.op,l2wjW,cbt,e2,l2wj_toNat]
  · intro i hi
    interval_cases i
    · exact ⟨πp,by rw [cbt]; simpa using e0⟩
    · exact ⟨nb,by rw [cbt]; exact e1⟩
    · exact ⟨op,by rw [cbt]; exact e2⟩

theorem l2wj_cl (c : L2wjCfg) {mem : ℕ → ℤ} {live : Set ℤ} {top : ℕ} (cMh : c.Mh = mid x hp/2) (cct : c.ct = ct)
    (hC : L2WColsAt x hp plan mem live ct top) :
    ∀ rem ≤ mid x hp/2, ∀ u < 4, ∃ cp : ℕ,
      mem (c.kap rem u) = cp ∧
      mem (c.kap rem u+1) = ((c.colsM mem rem u).length : ℤ) ∧
      c.colsM mem rem u = l2wColsOf x hp plan (decide (2 ≤ u)) (decide (u%2 = 1)) rem ∧
      c.cpo mem rem u = cp ∧
      cp+3*(c.colsM mem rem u).length ≤ top ∧
      oracleLightDenseSpan live cp (3*(c.colsM mem rem u).length) ∧
      c.kap rem u+1 < ct+2*(4*(mid x hp/2+1)) ∧
      (∀ j < 3*(c.colsM mem rem u).length, ∃ w : ℕ, mem (cp+j) = w) := by
  obtain ⟨hC1,hC2,hC3⟩ := hC
  intro rem hrem u hu
  obtain ⟨cp,hseg,htr,hcb,hcs⟩ := hC3 (decide (2 ≤ u)) (decide (u%2 = 1)) rem hrem
  have hκ : l2wKappa x hp (decide (2 ≤ u)) (decide (u%2 = 1)) rem = rem+(c.Mh+1)*u := by
    unfold l2wKappa; rw [cMh]; interval_cases u <;> simp
  rw [hκ] at hseg
  have e0 : mem (c.kap rem u) = cp := by simpa [L2wjCfg.kap,cct] using hseg 0 (by simp)
  have e1 : mem (c.kap rem u+1) =
      ((l2wColsOf x hp plan (decide (2 ≤ u)) (decide (u%2 = 1)) rem).length : ℤ) := by
    simpa [L2wjCfg.kap,cct] using hseg 1 (by simp)
  have hcpo : c.cpo mem rem u = cp := by simp only [L2wjCfg.cpo,l2wjW,e0,l2wj_toNat]
  have hlen : c.clen mem rem u = (l2wColsOf x hp plan (decide (2 ≤ u)) (decide (u%2 = 1)) rem).length := by
    simp only [L2wjCfg.clen,l2wjW,e1,l2wj_toNat]
  have heq : c.colsM mem rem u = l2wColsOf x hp plan (decide (2 ≤ u)) (decide (u%2 = 1)) rem := by
    apply List.ext_getElem
    · simp [L2wjCfg.colsM,hlen]
    · intro b h1 h2
      have t := htr ⟨b,h2⟩
      have t0 := t 0 (by simp)
      have t1 := t 1 (by simp)
      have t2 := t 2 (by simp)
      simp only [List.getElem_cons_zero,List.getElem_cons_succ,Fin.getElem_fin] at t0 t1 t2
      simp only [L2wjCfg.colsM,List.getElem_map,List.getElem_range,hcpo,l2wjW]
      rw [show cp+3*b+0 = cp+3*b by rfl] at t0
      rw [t0,t1,t2]
      simp
  have hk2 : c.kap rem u+1 < ct+2*(4*(mid x hp/2+1)) := by
    unfold L2wjCfg.kap
    have : (c.Mh+1)*u ≤ (c.Mh+1)*3 := Nat.mul_le_mul_left _ (by omega)
    rw [cMh] at this ⊢; rw [cct]; omega
  refine ⟨cp,e0,by rw [heq]; exact e1,heq,hcpo,by rw [heq]; exact hcb,by rw [heq]; exact hcs,hk2,?_⟩
  intro j hj
  rw [heq] at hj
  have t := htr ⟨j/3,by omega⟩
  have e : cp+j = cp+3*(j/3)+j%3 := by omega
  rw [e]
  rcases (by omega : j%3 = 0 ∨ j%3 = 1 ∨ j%3 = 2) with h|h|h <;> rw [h]
  · exact ⟨_,by simpa using t 0 (by simp)⟩
  · exact ⟨_,by simpa using t 1 (by simp)⟩
  · exact ⟨_,by simpa using t 2 (by simp)⟩

theorem l2wj_inOk {mem : ℕ → ℤ} {live : Set ℤ} {top : ℕ}
    (hB : L2WBucketsAt x hp hn source mem live bt top) (hC : L2WColsAt x hp plan mem live ct top)
    (hT : L2WPairTabAt x hp hn source mem live pt top) (htop : top ≤ fr) :
    (l2wjCfgOf x hp r fr lay stop pt ct bt).InOk mem live := by
  set c := l2wjCfgOf x hp r fr lay stop pt ct bt with hc
  have ck : c.k = outer x hp := rfl
  have cbt : c.bt = bt := rfl
  have cct : c.ct = ct := rfl
  have cpt : c.pt = pt := rfl
  have cMh : c.Mh = mid x hp/2 := rfl
  have cN : c.N = x.n*x.n := rfl
  have cS : c.S = l2wPairStride x hp := rfl
  have cfr : c.fr = fr := rfl
  obtain ⟨hB1,hB2,hB3⟩ := hB
  obtain ⟨hC1,hC2,hC3⟩ := hC
  obtain ⟨hT1,hT2,hT3⟩ := hT
  have bk := l2wj_bk (hn := hn) (source := source) c ck cbt ⟨hB1,hB2,hB3⟩
  have cl := l2wj_cl (plan := plan) c cMh cct ⟨hC1,hC2,hC3⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro τ hτ i hi
    obtain ⟨πp,nb,op,π,off,-,-,-,hw,-⟩ := bk τ hτ
    obtain ⟨w,hw⟩ := hw i hi
    refine ⟨by rw [hw]; positivity,?_⟩
    have := l2wj_span_get (i := 3*τ+i) hB2 (by push_cast; rw [ck] at hτ; omega)
    rw [show bt+(3*τ+i) = c.bt+3*τ+i by rw [cbt]; ring] at this
    exact this
  · rw [cbt,cfr,ck]; omega
  · intro τ hτ b hb
    obtain ⟨πp,nb,op,π,off,-,hnb,hop,-,-,hoff,-,-,-,-,h2,-,s2⟩ := bk τ hτ
    rw [hnb] at hb; rw [hop]
    exact ⟨by rw [hoff b hb]; positivity,l2wj_span_get s2 (by push_cast; omega)⟩
  · intro τ hτ
    obtain ⟨πp,nb,op,π,off,-,hnb,hop,-,-,-,-,-,-,-,h2,-,-⟩ := bk τ hτ
    rw [hnb,hop,cfr]; omega
  · intro τ hτ
    obtain ⟨πp,nb,op,π,off,-,hnb,hop,-,-,hoff,o0,-⟩ := bk τ hτ
    simp only [L2wjCfg.off,hop,l2wjW,hoff 0 (Nat.zero_le _),o0,l2wj_toNat]
  · intro τ hτ
    obtain ⟨πp,nb,op,π,off,-,hnb,hop,-,-,hoff,-,oN,-⟩ := bk τ hτ
    simp only [L2wjCfg.off,hop,hnb,l2wjW,hoff nb le_rfl,oN,l2wj_toNat,cN]
  · intro τ hτ b hb
    obtain ⟨πp,nb,op,π,off,-,hnb,hop,-,-,hoff,-,-,oinc,-⟩ := bk τ hτ
    rw [hnb] at hb
    simp only [L2wjCfg.off,hop,l2wjW,hoff b hb.le,hoff (b+1) hb,l2wj_toNat]
    exact oinc b hb
  · intro τ hτ i hi
    obtain ⟨πp,nb,op,π,off,hπp,-,-,-,hπ,-,-,-,-,-,-,s1,-⟩ := bk τ hτ
    rw [cN] at hi
    rw [hπp]
    obtain ⟨h1,h2⟩ := hπ i hi
    refine ⟨by rw [h1]; positivity,l2wj_span_get s1 (by push_cast; nlinarith),?_⟩
    simp only [l2wjW,h1,l2wj_toNat,cN]; exact h2
  · intro τ hτ
    obtain ⟨πp,nb,op,π,off,hπp,-,-,-,-,-,-,-,-,h1,-⟩ := bk τ hτ
    rw [hπp,cN,cfr]; omega
  · intro rem hrem u hu
    obtain ⟨cp,e0,e1,-,-,-,-,hk2,-⟩ := cl rem hrem u hu
    refine ⟨by rw [e0]; positivity,by rw [e1]; positivity,?_,?_⟩
    · have := l2wj_span_get (i := c.kap rem u-ct) hC2 (by push_cast; unfold L2wjCfg.kap at hk2 ⊢; omega)
      rwa [show ct+(c.kap rem u-ct) = c.kap rem u by unfold L2wjCfg.kap; rw [cct]; omega] at this
    · have := l2wj_span_get (i := c.kap rem u+1-ct) hC2 (by push_cast; unfold L2wjCfg.kap at hk2 ⊢; omega)
      rwa [show ct+(c.kap rem u+1-ct) = c.kap rem u+1 by unfold L2wjCfg.kap; rw [cct]; omega] at this
  · rw [cct,cMh,cfr]; omega
  · intro rem hrem u hu
    obtain ⟨cp,e0,e1,heq,hcpo,hcb,hcs,-,hw⟩ := cl rem hrem u hu
    have hlen : c.clen mem rem u = (c.colsM mem rem u).length := by simp [L2wjCfg.colsM]
    rw [hcpo,hlen]
    refine ⟨by rw [cfr]; omega,fun j hj => ⟨?_,l2wj_span_get hcs (by push_cast; omega)⟩⟩
    obtain ⟨w,hw⟩ := hw j hj
    rw [hw]; positivity
  · intro q hq j hj
    rw [cN] at hq; rw [cS] at hj
    have hlt : q*l2wPairStride x hp+j < x.n*x.n*l2wPairStride x hp := by
      have : (q+1)*l2wPairStride x hp ≤ x.n*x.n*l2wPairStride x hp := Nat.mul_le_mul_right _ hq
      rw [add_mul,one_mul] at this; omega
    have := l2wj_span_get (i := q*l2wPairStride x hp+j) hT3 (by exact_mod_cast hlt)
    rwa [show pt+(q*l2wPairStride x hp+j) = c.pt+q*c.S+j by rw [cpt,cS]; ring] at this
  · rw [cpt,cN,cS,cfr]; omega

/-- The ten group words the body copies are the words of the pair group of the first row. -/
theorem l2wj_gw_eq {mem : ℕ → ℤ} {live : Set ℤ} {top : ℕ}
    (hT : L2WPairTabAt x hp hn source mem live pt top) {q τ run rem : ℕ} (hq : q < x.n*x.n)
    (hτ : τ < 4*outer x hp) :
    (l2wjCfgOf x hp r fr lay stop pt ct bt).gwOf mem q run
        ((l2wjCfgOf x hp r fr lay stop pt ct bt).sideW τ) ((l2wjCfgOf x hp r fr lay stop pt ct bt).oppW τ)
        rem (τ%outer x hp) τ =
      l2wGroupWords (l2wPairGroup x hp hn source q run (l2wjSideOf (outer x hp) τ)
        (l2wjOppOf (outer x hp) τ) rem (τ%outer x hp)) := by
  have hk : 0 < outer x hp := by omega
  have hu : τ/outer x hp < 4 := (Nat.div_lt_iff_lt_mul hk).mpr (by omega)
  obtain ⟨hseg,hkey⟩ := hT.1 q hq
  have hk9 := hkey (l2wjSideOf (outer x hp) τ) (l2wjOppOf (outer x hp) τ) (τ%outer x hp) (Nat.mod_lt _ hk)
  rw [(l2wj_tau_enc hτ).1] at hk9
  have g0 : mem (pt+q*l2wPairStride x hp+0) = ((l2wGeomAt x hp hn source q).1 : ℤ) := hseg 0 (by simp)
  have g1 : mem (pt+q*l2wPairStride x hp+1) = ((l2wGeomAt x hp hn source q).2.1 : ℤ) := hseg 1 (by simp)
  have g2 : mem (pt+q*l2wPairStride x hp+2) = (siteMask (l2wGeomAt x hp hn source q).2.2.1 : ℤ) :=
    hseg 2 (by simp)
  have g3 : mem (pt+q*l2wPairStride x hp+3) = (siteMask (l2wGeomAt x hp hn source q).2.2.2 : ℤ) :=
    hseg 3 (by simp)
  have g9 : mem (pt+q*l2wPairStride x hp+(4+τ)) = (l2wKeyAt x hp hn source q (l2wjSideOf (outer x hp) τ)
      (l2wjOppOf (outer x hp) τ) (τ%outer x hp) : ℤ) := by rw [← add_assoc]; exact hk9
  have hsw : (l2wjCfgOf x hp r fr lay stop pt ct bt).sideW τ =
      if l2wjSideOf (outer x hp) τ then 1 else 0 := by
    by_cases h : τ/outer x hp < 2
    · have hs : l2wjSideOf (outer x hp) τ = false := by simp [l2wjSideOf]; omega
      rw [hs]
      show (if τ/outer x hp < 2 then (0 : ℤ) else 1) = _
      simp [h]
    · have hs : l2wjSideOf (outer x hp) τ = true := by simp [l2wjSideOf]; omega
      rw [hs]
      show (if τ/outer x hp < 2 then (0 : ℤ) else 1) = _
      simp [h]
  have how : (l2wjCfgOf x hp r fr lay stop pt ct bt).oppW τ =
      if l2wjOppOf (outer x hp) τ then 1 else 0 := by
    obtain ⟨u,hu'⟩ : ∃ u, τ/outer x hp = u := ⟨_,rfl⟩
    have ho : l2wjOppOf (outer x hp) τ = decide (u%2 = 1) := by simp only [l2wjOppOf,hu']
    rw [ho]
    show ((τ/outer x hp : ℕ) : ℤ)-2*(if τ/outer x hp < 2 then (0 : ℤ) else 1) = _
    rw [hu']
    rw [hu'] at hu
    interval_cases u <;> simp
  simp only [L2wjCfg.gwOf,l2wGroupWords,l2wPairGroup,hsw,how]
  show [mem (pt+q*l2wPairStride x hp+0),mem (pt+q*l2wPairStride x hp+1),mem (pt+q*l2wPairStride x hp+2),
    mem (pt+q*l2wPairStride x hp+3),_,_,_,_,_,mem (pt+q*l2wPairStride x hp+(4+τ))] = _
  rw [g0,g1,g2,g3,g9]
  rfl

/-- The jobs the body writes are the plan of the grid items. -/
theorem l2wj_allJobs_eq [NeZero (outer x hp)] (hW : l2Win x hp ≤ outer x hp) {mem : ℕ → ℤ}
    {live : Set ℤ} {top : ℕ}
    (hB : L2WBucketsAt x hp hn source mem live bt top) (hC : L2WColsAt x hp plan mem live ct top)
    (hT : L2WPairTabAt x hp hn source mem live pt top) :
    (l2wjCfgOf x hp r fr lay stop pt ct bt).allJobs mem =
      (l2wIxPlan x hp hn source plan hW
        (l2wjItems mem bt ct (outer x hp) (runs x hp) (mid x hp/2))).map l2wjToRaw := by
  set c := l2wjCfgOf x hp r fr lay stop pt ct bt with hc
  have ck : c.k = outer x hp := rfl
  have cbt : c.bt = bt := rfl
  have cct : c.ct = ct := rfl
  have cMh : c.Mh = mid x hp/2 := rfl
  have bk := l2wj_bk (hn := hn) (source := source) c ck cbt hB
  have cl := l2wj_cl (plan := plan) c cMh cct hC
  unfold L2wjCfg.allJobs l2wIxPlan l2wjItems
  rw [List.map_flatMap,List.flatMap_assoc]
  refine l2wj_flatMap_congr fun rem hrem => ?_
  rw [List.mem_range] at hrem
  unfold L2wjCfg.remJobs
  rw [List.flatMap_assoc]
  refine l2wj_flatMap_congr fun τ hτ => ?_
  rw [List.mem_range] at hτ
  have hk : 0 < outer x hp := by omega
  have hu : τ/outer x hp < 4 := (Nat.div_lt_iff_lt_mul hk).mpr (by omega)
  unfold L2wjCfg.τJobs l2wjItemsAt
  have hclen : c.clen mem rem (τ/c.k) = l2wjClen mem ct (mid x hp/2) rem (τ/outer x hp) := rfl
  rw [hclen]
  split_ifs with h0
  · rfl
  rw [List.flatMap_assoc]
  obtain ⟨πp,nb,op,π,off,hπp,hnb,hop,-,hπ,hoff,o0,oN,oinc,-⟩ := bk τ hτ
  have hnb' : l2wjW mem (bt+3*τ+1) = nb := hnb
  rw [hnb,hnb']
  refine l2wj_flatMap_congr fun b hb => ?_
  rw [List.mem_range] at hb
  unfold L2wjCfg.bJobs
  rw [List.flatMap_map]
  refine l2wj_flatMap_congr fun run hrun => ?_
  dsimp only
  rw [l2wj_grid_map]
  -- the columns
  have hcols : c.colsM mem rem (τ/c.k) =
      l2wColsOf x hp plan (l2wjSideOf (outer x hp) τ) (l2wjOppOf (outer x hp) τ) rem := by
    obtain ⟨-,-,-,h,-⟩ := cl rem (by have : c.Mh = mid x hp/2 := cMh; omega) (τ/outer x hp) hu
    exact h
  -- the first row
  have hoffc : ∀ b' ≤ nb, c.off mem τ b' = off b' := fun b' h' => by
    simp only [L2wjCfg.off,hop,l2wjW,hoff b' h',l2wj_toNat]
  have hrows : l2wjRows mem bt τ b = (List.range (c.off mem τ (b+1)-c.off mem τ b)).map
      fun i => l2wjW mem (c.πp mem τ+(c.off mem τ b+i)) := rfl
  have hhead : (l2wjRows mem bt τ b).headD 0 = c.q0 mem τ b := by
    rw [hrows,l2wj_headD_map (by rw [hoffc b hb.le,hoffc (b+1) hb]; have := oinc b hb; omega)]
    rfl
  have hbN : off b < x.n*x.n := by
    have h1 := l2wj_off_mono oinc (show b+1 ≤ nb by omega) le_rfl
    have h2 := oinc b hb
    rw [oN] at h1; omega
  have hq : c.q0 mem τ b < x.n*x.n := by
    have e : c.q0 mem τ b = π (off b) := by
      simp only [L2wjCfg.q0,hπp,hoffc b hb.le,l2wjW]
      rw [(hπ (off b) hbN).1,l2wj_toNat]
    rw [e]
    exact (hπ (off b) hbN).2
  have hgw : c.gwOf mem (c.q0 mem τ b) run (c.sideW τ) (c.oppW τ) rem (τ%c.k) τ = _ :=
    l2wj_gw_eq (r := r) (fr := fr) (lay := lay) (stop := stop) (ct := ct) (bt := bt) (run := run)
    (rem := rem) hT hq hτ
  -- the depth
  have hdep : c.depOf rem = l2wDepth x hp hW (l2wPairGroup x hp hn source (c.q0 mem τ b) run
      (l2wjSideOf (outer x hp) τ) (l2wjOppOf (outer x hp) τ) rem (τ%outer x hp)) := by
    unfold L2wjCfg.depOf l2wjDep L2wjCfg.innerOf L2wjCfg.capOf l2wDepth l2wInner l2wCapOf
    rw [Fin.sum_univ_eq_sum_range (fun j => (l2Win x hp).choose j)]
    rfl
  rw [hhead]
  unfold L2wjCfg.itemJobs L2wjCfg.RPOf L2wjCfg.CPOf
  rw [hcols,← hdep,hgw]
  rfl

/-- The table rows and the record give the plan. -/
theorem l2wj_planAt {M k : ℕ} (c : L2wjCfg) {μ : ℕ → ℤ} {live : Set ℤ} (D : List (L2WJob M k))
    {B : ℕ}
    (hrec : Seg μ c.rc [((c.tab+8*(D.map l2wjToRaw).length : ℕ) : ℤ),(c.tab : ℤ),
        ((D.map l2wjToRaw).length : ℤ),(c.lay : ℤ),(B : ℤ)])
    (hl : ∀ j < 5, ((c.rc+j : ℕ) : ℤ) ∈ live) (htab : L2wjTab c μ live c.tab (D.map l2wjToRaw)) :
    L2WPlanAt D c.lay B μ live c.rc (c.tab+8*(D.map l2wjToRaw).length) := by
  rw [List.length_map]
  have hgt : c.gbase ≤ c.tab := by unfold L2wjCfg.tab; omega
  have hgE : c.gbase = c.rc+5 := rfl
  have hft := c.fr_le_tab
  simp only [List.length_map] at hrec htab
  refine ⟨c.tab,hrec,fun i h0 h1 => ?_,by omega,le_rfl,fun i h0 h1 => ?_,fun j => ?_⟩
  · obtain ⟨i,rfl⟩ : ∃ i' : ℕ, i = i' := ⟨i.toNat,by omega⟩
    have := hl i (by omega); push_cast at this; exact this
  · obtain ⟨i,rfl⟩ : ∃ i' : ℕ, i = i' := ⟨i.toNat,by omega⟩
    have hj : i/8 < D.length := by omega
    obtain ⟨rp,cp,gp,-,-,-,-,-,-,-,-,-,-,-,-,hsp⟩ := htab (i/8) (by simpa using hj)
    have := hsp ((i%8 : ℕ) : ℤ) (by omega) (by omega)
    convert this using 1
    push_cast; omega
  · have hr : L2wjRowAt c μ live c.tab j.val (l2wjToRaw D[j]) := by
      have := htab j.val (by simp); rwa [List.getElem_map] at this
    obtain ⟨rp,cp,gp,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩ := hr
    have h6' : rp+D[j].rows.length ≤ c.fr := h6
    have h7' : cp+3*D[j].cols.length ≤ c.fr := h7
    exact ⟨rp,cp,gp,h1,h2,h3,h4,by omega,by omega,by omega,h10,h11,h12⟩

end Link

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 index stage, jobs: counts and times

The number of jobs is at most `(M/2+1)·4k·runs·n²·C` and the loop time is
`O((M/2+1)·(W³+k·runs·n²·C))`, where `C` bounds the class list lengths
(`≤ slabs·copies·cut`, `l2wjColsOf_len_le`). The rows of a round add up to `n²` (`l2wj_tele`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Light.Sec2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## Pure facts -/

theorem l2wj_ceil_le (a R : ℕ) : (a+R-1)/R ≤ a := by
  rcases Nat.eq_zero_or_pos R with rfl|hR
  · simp
  rcases Nat.eq_zero_or_pos a with rfl|ha
  · simp only [zero_add]; exact (Nat.div_eq_of_lt (by omega)).le
  · apply Nat.div_le_of_le_mul
    have : R*a = (R-1)*a+a := by
      obtain ⟨r,rfl⟩ : ∃ r, R = r+1 := ⟨R-1,by omega⟩
      simp only [Nat.add_sub_cancel]; ring
    have : R-1 ≤ (R-1)*a := Nat.le_mul_of_pos_right _ ha
    omega

theorem l2wj_rflat_len {β : Type*} (f : ℕ → List β) (n : ℕ) :
    ((List.range n).flatMap f).length = ∑ i ∈ Finset.range n, (f i).length := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.flatMap_append,List.length_append,ih,Finset.sum_range_succ]; simp

theorem l2wj_tele {f : ℕ → ℕ} {n : ℕ} (h : ∀ b < n, f b ≤ f (b+1)) :
    ∀ m ≤ n, (∑ j ∈ Finset.range m, (f (j+1)-f j))+f 0 = f m := by
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have := ih (by omega); have := h m (by omega); omega

theorem l2wj_channelCount_le (M : ℕ) : lowChannelCount M ≤ 4^M := by
  unfold lowChannelCount
  have hsub : Finset.range (selectorLowFullFoldCutoff M) ⊆ Finset.range (2*M+1) :=
    Finset.range_subset_range.mpr (l2wc_cutoff_le M)
  calc ∑ k ∈ Finset.range (selectorLowFullFoldCutoff M), (2*M).choose k
      ≤ ∑ k ∈ Finset.range (2*M+1), (2*M).choose k := Finset.sum_le_sum_of_subset hsub
    _ = 2^(2*M) := Nat.sum_range_choose (2*M)
    _ = 4^M := by rw [pow_mul]; norm_num

/-- A class list has at most `slabs·copies·cut` columns. -/
theorem l2wjColsOf_len_le {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {plan : Plan x hp}
    (side opp : Bool) (rem : ℕ) :
    (l2wColsOf x hp plan side opp rem).length ≤
      l2wSlabs x*(l2Copies x hp plan*selectorLowFullFoldCutoff (mid x hp)) := by
  unfold l2wColsOf
  rw [List.length_flatMap]
  refine (List.sum_le_card_nsmul _ (l2Copies x hp plan*selectorLowFullFoldCutoff (mid x hp)) ?_).trans
    (by simp)
  intro a ha
  obtain ⟨slab,-,rfl⟩ := List.mem_map.mp ha
  rw [List.length_flatMap]
  refine (List.sum_le_card_nsmul _ (selectorLowFullFoldCutoff (mid x hp)) ?_).trans ?_
  · intro a ha
    obtain ⟨c,-,rfl⟩ := List.mem_map.mp ha
    simp only [List.length_map,List.length_range]
    exact Nat.sub_le _ _
  · simp only [List.length_map,smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((List.length_filter_le _ _).trans (by simp))

theorem l2wj_bkt_le {R a a' b b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') :
    l2wjBktTime R a b ≤ R*(b'*104+38)*a'+R*132+30 := by
  unfold l2wjBktTime l2wjItemTime l2wjRowTime l2wjColTime
  have h1 : a*(b*104+4+34) ≤ a'*(b'*104+38) := Nat.mul_le_mul ha (by omega)
  have h2 := Nat.mul_le_mul_left R (show a*(b*104+4+34)+4+120+8 ≤ a'*(b'*104+38)+132 by omega)
  nlinarith [h2]

namespace L2wjCfg

variable (c : L2wjCfg)

theorem cap_le {rem : ℕ} (h : rem ≤ c.k) : c.capOf rem ≤ c.W := by
  unfold capOf
  rcases Nat.eq_zero_or_pos c.k with hk|hk
  · rw [hk]; simp
  · exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ h)

theorem depOf_le {rem : ℕ} (hcap : c.capOf rem ≤ c.W) : c.depOf rem ≤ c.W+1 := by
  have hin1 : 1 ≤ c.innerOf rem := by
    unfold innerOf; rw [Finset.sum_range_succ']; simp
  have hin2 : c.innerOf rem ≤ 2^c.W := l2wj_choose_sum_le (by omega)
  by_contra h
  push_neg at h
  have h1 := (l2wj_dep_spec hin1 (e := c.W+1) (by omega)).mpr h
  have h2 : 2^(c.W+1) ≤ l2wAction.inner^(c.W+1) := Nat.pow_le_pow_left l2wj_inner_ge _
  have h3 : 2^c.W < 2^(c.W+1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  omega

variable {c}

theorem tauTime_le {μ : ℕ → ℤ} {live : Set ℤ} (inp : c.InOk μ live) {τ RP CP rem Cm : ℕ}
    (hτ : τ < 4*c.k) (hC : c.clen μ rem (τ/c.k) ≤ Cm) (hr : 1 ≤ c.runs) :
    c.tauTime μ RP CP rem τ ≤ 106+c.runs*(c.N*(104*Cm+208)) := by
  unfold tauTime
  split_ifs with h
  · omega
  unfold bLoopTime
  have hnJ : (c.clen μ rem (τ/c.k)+CP-1)/CP ≤ Cm := (l2wj_ceil_le _ _).trans hC
  have hs : ∑ j ∈ Finset.range (c.nb μ τ), ((v 36).cost+l2wjBktTime c.runs
      ((c.off μ τ (j+1)-c.off μ τ j+RP-1)/RP) ((c.clen μ rem (τ/c.k)+CP-1)/CP)+7) ≤
      c.runs*(Cm*104+38)*(∑ j ∈ Finset.range (c.nb μ τ), (c.off μ τ (j+1)-c.off μ τ j))+
        c.nb μ τ*(c.runs*132+38) := by
    calc _ ≤ ∑ j ∈ Finset.range (c.nb μ τ), (c.runs*(Cm*104+38)*(c.off μ τ (j+1)-c.off μ τ j)+
          (c.runs*132+38)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have := l2wj_bkt_le (R := c.runs) (l2wj_ceil_le (c.off μ τ (j+1)-c.off μ τ j) RP) hnJ
          simp only [Expr.cost]
          omega
      _ = _ := by rw [Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_const,Finset.card_range,smul_eq_mul]
  have ht := l2wj_tele (fun b hb => (inp.offinc τ hτ b hb).le) (c.nb μ τ) le_rfl
  rw [inp.off0 τ hτ,inp.offN τ hτ] at ht
  have hsum : ∑ j ∈ Finset.range (c.nb μ τ), (c.off μ τ (j+1)-c.off μ τ j) = c.N := by omega
  rw [hsum] at hs
  have hnb := inp.nb_le hτ
  have a1 : c.nb μ τ*(c.runs*132+38) ≤ c.N*(c.runs*170) := Nat.mul_le_mul hnb (by omega)
  simp only [Expr.cost] at hs ⊢
  nlinarith [a1,hs]

theorem remTime_le {μ : ℕ → ℤ} {live : Set ℤ} (inp : c.InOk μ live) {rem Cm : ℕ}
    (hrem : rem ≤ c.k) (hC : ∀ u < 4, c.clen μ rem u ≤ Cm) (hr : 1 ≤ c.runs) :
    c.remTime μ rem ≤ 100*(c.W+1)^3+4*c.k*(116+c.runs*(c.N*(104*Cm+208)))+60 := by
  have hcap := c.cap_le hrem
  have hdep := c.depOf_le hcap
  unfold remTime
  have hτ : ∑ τ ∈ Finset.range (4*c.k), (c.tauTime μ (c.RPOf rem) (c.CPOf rem) rem τ+10) ≤
      4*c.k*(116+c.runs*(c.N*(104*Cm+208))) := by
    refine l2wj_sum_le fun τ hτ => ?_
    have hk : 0 < c.k := by omega
    have := tauTime_le inp hτ (hC _ ((Nat.div_lt_iff_lt_mul hk).mpr (by omega))) hr
      (RP := c.RPOf rem) (CP := c.CPOf rem)
    omega
  simp only [l2wjDivTime,l2wjInnerTime,l2wjDepthTime,Expr.cost,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil]
  have h1 : (c.capOf rem+1)*(30*(c.W+1)^2+19) ≤ (c.W+1)*(30*(c.W+1)^2+19) :=
    Nat.mul_le_mul_right _ (by omega)
  have h2 : (c.W+1) ≤ (c.W+1)^3 := Nat.le_self_pow (by norm_num) _
  have e : (c.W+1)*(30*(c.W+1)^2+19) = 30*(c.W+1)^3+19*(c.W+1) := by ring
  have h3 : (c.depOf rem-1)*20 ≤ c.W*20 := Nat.mul_le_mul_right _ (by omega)
  omega

theorem loopTime_le {μ : ℕ → ℤ} {live : Set ℤ} (inp : c.InOk μ live) {Cm : ℕ}
    (hMk : c.Mh ≤ c.k) (hC : ∀ rem ≤ c.Mh, ∀ u < 4, c.clen μ rem u ≤ Cm) (hr : 1 ≤ c.runs) :
    c.loopTime μ ≤ (c.Mh+1)*(100*(c.W+1)^3+4*c.k*(116+c.runs*(c.N*(104*Cm+208)))+70)+8 := by
  unfold loopTime
  have := l2wj_sum_le (n := c.Mh+1) (f := fun rem => c.remTime μ rem+10)
    (B := 100*(c.W+1)^3+4*c.k*(116+c.runs*(c.N*(104*Cm+208)))+70) fun rem hrem => by
      have := remTime_le inp (rem := rem) (by omega) (hC rem (by omega)) hr
      omega
  omega

theorem allJobs_len_le {μ : ℕ → ℤ} {live : Set ℤ} (inp : c.InOk μ live) {Cm : ℕ}
    (hC : ∀ rem ≤ c.Mh, ∀ u < 4, c.clen μ rem u ≤ Cm) :
    (c.allJobs μ).length ≤ (c.Mh+1)*(4*c.k*(c.runs*(c.N*Cm))) := by
  unfold allJobs
  rw [l2wj_rflat_len]
  refine l2wj_sum_le fun rem hrem => ?_
  unfold remJobs
  rw [l2wj_rflat_len]
  refine l2wj_sum_le fun τ hτ => ?_
  have hk : 0 < c.k := by omega
  have hu : τ/c.k < 4 := (Nat.div_lt_iff_lt_mul hk).mpr (by omega)
  unfold τJobs
  split_ifs with h0
  · simp
  rw [l2wj_rflat_len]
  have hs : ∑ b ∈ Finset.range (c.nb μ τ),
      (c.bJobs μ (c.depOf rem) (c.RPOf rem) (c.CPOf rem) rem τ b).length ≤
      ∑ b ∈ Finset.range (c.nb μ τ), c.runs*(Cm*(c.off μ τ (b+1)-c.off μ τ b)) := by
    refine Finset.sum_le_sum fun b hb => ?_
    rw [Finset.mem_range] at hb
    unfold bJobs
    rw [l2wj_rflat_len]
    refine l2wj_sum_le fun run hrun => ?_
    unfold itemJobs
    have hcl : (c.colsM μ rem (τ/c.k)).length = c.clen μ rem (τ/c.k) := by simp [L2wjCfg.colsM]
    rw [l2wjRowJobs_len,(inp.rows hτ hb).1,hcl]
    calc _ ≤ (c.off μ τ (b+1)-c.off μ τ b)*Cm :=
          Nat.mul_le_mul (l2wj_ceil_le _ _) ((l2wj_ceil_le _ _).trans (hC rem (by omega) _ hu))
      _ = Cm*(c.off μ τ (b+1)-c.off μ τ b) := by ring
  rw [← Finset.mul_sum,← Finset.mul_sum] at hs
  have ht := l2wj_tele (fun b hb => (inp.offinc τ hτ b hb).le) (c.nb μ τ) le_rfl
  rw [inp.off0 τ hτ,inp.offN τ hτ] at ht
  have hsum : ∑ j ∈ Finset.range (c.nb μ τ), (c.off μ τ (j+1)-c.off μ τ j) = c.N := by omega
  rw [hsum] at hs
  calc _ ≤ c.runs*(Cm*c.N) := hs
    _ = _ := by ring

end L2wjCfg

/-! ## The class list bound from the class tables -/

section Clen

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {plan : Plan x hp}

theorem l2wj_clen_le {r fr lay stop pt ct bt : ℕ} {mem : ℕ → ℤ} {live : Set ℤ} {top : ℕ}
    (hC : L2WColsAt x hp plan mem live ct top) :
    ∀ rem ≤ (l2wjCfgOf x hp r fr lay stop pt ct bt).Mh, ∀ u < 4,
      (l2wjCfgOf x hp r fr lay stop pt ct bt).clen mem rem u ≤
        l2wSlabs x*(l2Copies x hp plan*selectorLowFullFoldCutoff (mid x hp)) := by
  intro rem hrem u hu
  obtain ⟨cp,-,e1,heq,-⟩ := l2wj_cl (plan := plan) (l2wjCfgOf x hp r fr lay stop pt ct bt) rfl rfl hC rem hrem u hu
  have : (l2wjCfgOf x hp r fr lay stop pt ct bt).clen mem rem u =
      ((l2wjCfgOf x hp r fr lay stop pt ct bt).colsM mem rem u).length := by
    simp only [L2wjCfg.clen,l2wjW,e1,l2wj_toNat]
  rw [this,heq]
  exact l2wjColsOf_len_le _ _ _

end Clen

/-! ## The clock and the cells as polynomials -/

theorem l2wj_clock_arith {G E S N pc M K W Mh k runs Cm Post : ℕ} (hG : 1 ≤ G) (hE : 1 ≤ E)
    (hS : 1 ≤ S) (hM : M ≤ G) (hK : K ≤ 12*G) (hW : W ≤ 3*G) (hMh : Mh ≤ G) (hk : k ≤ 11*G)
    (hr : runs ≤ 25*G) (hCm : Cm ≤ S*(E*(pc*G^2))*G) (hPost : Post ≤ 1000) :
    12*M+10*K+20*W+16*Mh+800+(4+((Mh+1)*(100*(W+1)^3+4*k*(116+runs*(N*(104*Cm+208)))+70)+8))+
      Post ≤ 10^7*(pc+1)*((S*N+1)*(G^6*E)) := by
  set U := S*E*G^3 with hU
  have hG3 : 1 ≤ G^3 := Nat.one_le_pow _ _ hG
  have hU1 : 1 ≤ U := by
    rw [hU]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have f1 : Cm ≤ pc*U := by
    calc Cm ≤ S*(E*(pc*G^2))*G := hCm
      _ = pc*U := by rw [hU]; ring
  have f2 : 104*Cm+208 ≤ 208*(pc+1)*U := by nlinarith
  have f3 : runs*(N*(104*Cm+208)) ≤ (25*G)*(N*(208*(pc+1)*U)) :=
    Nat.mul_le_mul hr (Nat.mul_le_mul_left _ f2)
  set A := (pc+1)*(G^4*(S*N+1)*E) with hA
  have hA1 : 1 ≤ A := by rw [hA]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have f4 : (25*G)*(N*(208*(pc+1)*U)) ≤ 5200*A := by
    have e : (25*G)*(N*(208*(pc+1)*U)) = 5200*((pc+1)*(G^4*(S*N)*E)) := by rw [hU]; ring
    rw [e]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (by omega))))
  have f5 : 4*k*(116+runs*(N*(104*Cm+208))) ≤ (44*G)*(5316*A) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hW3 : (W+1)^3 ≤ (4*G)^3 := Nat.pow_le_pow_left (by omega) 3
  set B := (pc+1)*(G^5*(S*N+1)*E) with hB
  have hGA : G*A = B := by rw [hA,hB]; ring
  have hG3B : G^3 ≤ B := by
    rw [hB]
    calc G^3 ≤ G^5 := Nat.pow_le_pow_right hG (by norm_num)
      _ = 1*(G^5*1*1) := by ring
      _ ≤ (pc+1)*(G^5*(S*N+1)*E) := by gcongr <;> omega
  have hB1 : 1 ≤ B := le_trans hG3 hG3B
  have f6 : 100*(W+1)^3+4*k*(116+runs*(N*(104*Cm+208)))+70 ≤ 250000*B := by
    have e1 : (44*G)*(5316*A) = 233904*(G*A) := by ring
    have e2 : (4*G)^3 = 64*G^3 := by ring
    rw [e1,hGA] at f5
    rw [e2] at hW3
    omega
  have f7 : (Mh+1)*(100*(W+1)^3+4*k*(116+runs*(N*(104*Cm+208)))+70) ≤ (2*G)*(250000*B) :=
    Nat.mul_le_mul (by omega) f6
  set V := (pc+1)*((S*N+1)*(G^6*E)) with hV
  have hGB : G*B = V := by rw [hB,hV]; ring
  have hV1 : G ≤ V := by
    rw [← hGB]; exact Nat.le_mul_of_pos_right _ (by omega)
  have e3 : (2*G)*(250000*B) = 500000*(G*B) := by ring
  rw [e3,hGB] at f7
  have e4 : 10^7*(pc+1)*((S*N+1)*(G^6*E)) = 10^7*V := by rw [hV]; ring
  rw [e4]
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
# L2 emit lists glue: the per-job time is linear in the panel work and the entries
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- The geometry time coefficient. -/
def l2welA : ℕ := 120+14*(Nat.log 2 l2weS+1)+212

theorem l2wel_log_pow (a d : ℕ) (ha : 0 < a) : Nat.log 2 (a^d) ≤ d*(Nat.log 2 a+1) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have h1 : a < 2^(Nat.log 2 a+1) := Nat.lt_pow_succ_log_self (by norm_num) a
    have h2 : a^d < (2^(Nat.log 2 a+1))^d := Nat.pow_lt_pow_left h1 (by omega)
    rw [← pow_mul, mul_comm] at h2
    have := Nat.log_lt_of_lt_pow (by positivity) h2
    omega

theorem l2wel_geoTime_le (d : ℕ) : l2weGeoTime d ≤ l2welA*(d+1) := by
  have hS : 0 < l2weS := by
    unfold l2weS
    have := l2wAction.formula.scale_pos
    omega
  have h := l2wel_log_pow l2weS d hS
  unfold l2weGeoTime l2welA log2Time l2weDiv
  change 120*d+(14*Nat.log 2 (l2wAction.formula.scale.toNat^d)+12)+200 ≤ _
  change Nat.log 2 (l2weS^d) ≤ _ at h
  have e : l2wAction.formula.scale.toNat = l2weS := rfl
  rw [e]
  nlinarith

theorem l2wel_L_ge : 2 ≤ l2weL := by
  obtain ⟨t,ht,hr,hi,-⟩ := l2wAction_spec
  unfold l2weL
  rw [hr,hi]
  have h1 : 1 ≤ (2^11)^t := Nat.one_le_pow _ _ (by norm_num)
  have h2 : 2 ≤ (2^10)^t := by
    calc 2 ≤ 2^10 := by norm_num
      _ = (2^10)^1 := (pow_one _).symm
      _ ≤ (2^10)^t := Nat.pow_le_pow_right (by norm_num) ht
  nlinarith

theorem l2wel_d_le (d : ℕ) : d+1 ≤ l2weL^d := by
  calc d+1 ≤ 2^d := Nat.succ_le_of_lt (Nat.lt_two_pow_self)
    _ ≤ l2weL^d := Nat.pow_le_pow_left l2wel_L_ge d

theorem l2wel_job_le {Mm k : ℕ} (J : L2WJob Mm k) (hr : 0 < J.rows.length) (hc : 0 < J.cols.length) :
    l2weGeoTime J.depth+l2wejTime J.rows.length J.cols.length+408 ≤
      l2welA*l2wPanelWork J+888*(J.rows.length*J.cols.length) := by
  have h1 := l2wel_geoTime_le J.depth
  have h2 := l2wel_d_le J.depth
  have h3 : J.depth+1 ≤ l2wPanelWork J := by
    unfold l2wPanelWork
    have : l2weL^J.depth = (l2wAction.rows*l2wAction.inner)^J.depth := rfl
    omega
  have h4 : l2welA*(J.depth+1) ≤ l2welA*l2wPanelWork J := Nat.mul_le_mul_left _ h3
  have h5 : 1 ≤ J.rows.length*J.cols.length := Nat.mul_pos hr hc
  have h6 : J.rows.length ≤ J.rows.length*J.cols.length := Nat.le_mul_of_pos_right _ hc
  have h7 : J.cols.length ≤ J.rows.length*J.cols.length := Nat.le_mul_of_pos_left _ hr
  unfold l2wejTime
  nlinarith

theorem l2wel_DTime_le {Mm k : ℕ} (D : List (L2WJob Mm k))
    (h : ∀ J ∈ D, 0 < J.rows.length ∧ 0 < J.cols.length) :
    l2welDTime D+D.length ≤ l2welA*(D.map l2wPanelWork).sum+889*l2wEntries D := by
  induction D with
  | nil => simp [l2welDTime,l2wEntries]
  | cons J D ih =>
    have ih := ih (fun J hJ => h J (List.mem_cons_of_mem _ hJ))
    obtain ⟨hr,hc⟩ := h J (List.mem_cons_self ..)
    have hj := l2wel_job_le J hr hc
    have h5 : 1 ≤ J.rows.length*J.cols.length := Nat.mul_pos hr hc
    simp only [l2welDTime,l2wEntries,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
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
# L2 emit lists glue: `mid` and the copies fit the envelope
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

theorem l2wel_regular_facts {N : ℕ} {pars : List ℕ} (hReg : h2Regular (max N 2) pars) :
    h2Regular N pars ∧ 2 ≤ parN pars ∧ 1 ≤ parS pars ∧ parS pars ≤ parN pars ∧
      parP pars ≤ parN pars ∧ h2Mid pars ≤ h2Env pars := by
  obtain ⟨hN,hs,hp2,hpb⟩ := hReg
  have hN' : N ≤ parN pars := (le_max_left _ _).trans hN
  have hN2 : 2 ≤ parN pars := (le_max_right _ _).trans hN
  set n := parN pars with hn
  set s := parS pars with hsdef
  set p := parP pars with hpdef
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  obtain ⟨_,_,hs1,hsn⟩ := fullFoldWitnessBlock_bounds hn1
  rw [← hs] at hs1 hsn
  have hb0 : fullFoldWitnessBlockExponent+1/10^14 ≤ 1 := by
    unfold fullFoldWitnessBlockExponent; norm_num
  have hpn : p ≤ n := by
    have h1 : (p : ℝ) ≤ n := hpb.trans (by
      calc (n : ℝ)^(fullFoldWitnessBlockExponent+1/10^14) ≤ (n : ℝ)^(1:ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hnR hb0
        _ = n := Real.rpow_one _)
    exact_mod_cast h1
  have hMl : h2Mid pars ≤ Nat.log 2 n+1 := by
    change Nat.clog 4 (s*p) ≤ Nat.log 2 n+1
    have hsp : 1 ≤ s*p := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    have hM4 := c6_four_pow_clog_le _ hsp
    have h1 : n < 2^(Nat.log 2 n+1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have h2 : n*n < 4^(Nat.log 2 n+1) := by
      calc n*n < 2^(Nat.log 2 n+1)*2^(Nat.log 2 n+1) := Nat.mul_lt_mul'' h1 h1
        _ = 4^(Nat.log 2 n+1) := by rw [← mul_pow]; norm_num
    have h3 : 4^(Nat.clog 4 (s*p)) < 4^(Nat.log 2 n+2) := by
      calc 4^(Nat.clog 4 (s*p)) ≤ 4*(s*p) := hM4
        _ ≤ 4*(n*n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hsn hpn)
        _ < 4*4^(Nat.log 2 n+1) := by omega
        _ = 4^(Nat.log 2 n+2) := by ring
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 4)).mp h3
    omega
  have hlog : Nat.log 2 n < n := Nat.log_lt_self 2 (by omega)
  have hU := h2EnvU_le pars
  have hU2 : n^2 ≤ h2EnvU pars := by
    unfold h2EnvU
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hn2 : n ≤ n^2 := by nlinarith
  exact ⟨⟨hN',hs,hp2,hpb⟩,hN2,hs1,hsn,hpn,by omega⟩

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 emit lists glue: the body time fits the H2 clock (`l2wel_clockFits`)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- Off-regular bound of the copies. -/
def l2welCopB (pairC : ℕ) (pars : List ℕ) : ℕ :=
  lowChannelCount (h2Mid pars)*(pairC*(Nat.log 2 (parN pars)+1)^2)

theorem l2wel_copies_le (pairC : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {plan : Plan x hp}
    (hGood : PlanGood x hp plan pairC) :
    l2Copies x hp plan ≤ l2welCopB pairC (foldedScratchOracleTask.pars x) := by
  have hT : plan.shiftsL.length*plan.shiftsR.length ≤ pairC*(Nat.log 2 x.n+1)^2 := hGood.2.2.1
  unfold l2Copies selectorLowChannelCardPrefix l2welCopB
  rw [lowRunSite_card]
  exact Nat.mul_le_mul_left _ hT

theorem l2wel_copB_le_width (pairC : ℕ) {pars : List ℕ} (h : 2 ≤ parN pars) (hs : 1 ≤ parS pars)
    (hsn : parS pars ≤ parN pars) :
    l2welCopB pairC pars ≤ l2WidthMax pairC pars := by
  unfold l2welCopB l2WidthMax h2WidthMax
  have h1 : 1 ≤ (parN pars+parS pars-1)/parS pars := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr; omega
  have h2 : 1 ≤ parN pars*parN pars := Nat.mul_pos (by omega) (by omega)
  have h3 : 1 ≤ selectorLowFullFoldCutoff (h2Mid pars) := by unfold selectorLowFullFoldCutoff; omega
  set C := lowChannelCount (h2Mid pars)*(pairC*(Nat.log 2 (parN pars)+1)^2)
  set Wd := (parN pars+parS pars-1)/parS pars*(parN pars*parN pars)*
    (2*(h2Mid pars+(⌈(10107/1000 : ℝ)*((h2Mid pars : ℕ) : ℝ)⌉₊-h2Mid pars))+1)
  have hW : 1 ≤ Wd := Nat.mul_pos (Nat.mul_pos h1 h2) (by omega)
  have : C ≤ Wd*C := Nat.le_mul_of_pos_left _ hW
  have : Wd*C ≤ 2*(Wd*C)*selectorLowFullFoldCutoff (h2Mid pars) := by nlinarith
  omega

theorem l2wel_clockFits_done : stub_pi% @l2wel_clockFits.stmt := by
  intro pairC hPanel
  obtain ⟨KE,NE,gE,hE⟩ := l2w_entriesFits_done pairC
  obtain ⟨KP,NP,gP,hP⟩ := hPanel
  obtain ⟨Cw,Nw,hWd⟩ := frontierL2Bd_widthEnv_done pairC
  refine ⟨53340*KE+60*l2welA*KP+122+60*Cw+1210, max (max NE NP) (max Nw 2),
    fun pars => 53340*h2Clock KE NE gE pars+60*l2welA*h2Clock KP NP gP pars+122*h2Mid pars+
      60*l2welCopB pairC pars+1210, ?_⟩
  intro x _ hp hn source plan D hGood hOut
  set pars := foldedScratchOracleTask.pars x with hpars
  have hMid : h2Mid pars = mid x hp := rfl
  have hCop := l2wel_copies_le pairC hGood
  -- the entries and the panel work
  obtain ⟨hEn, hPW, hDT⟩ : l2wEntries D ≤ h2Clock KE NE gE pars ∧
      (D.map l2wPanelWork).sum ≤ h2Clock KP NP gP pars ∧
      l2welDTime D+D.length ≤ l2welA*(D.map l2wPanelWork).sum+889*l2wEntries D := by
    rcases hOut with ⟨_,rfl⟩ | ⟨hNZ,hW,hG⟩
    · simp [l2wEntries,l2welDTime]
    · refine ⟨?_,?_,?_⟩
      · exact (l2w_entries_le_done hG).trans (hE x hp plan hGood)
      · exact hP x hp hn source plan hW D hGood hG
      · refine l2wel_DTime_le D fun J hJ => ?_
        obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hJ
        obtain ⟨_,a,_,b,_⟩ := hG.2.2.1 ⟨j,hj⟩
        exact ⟨a,b⟩
  have hLen : D.length ≤ l2welDTime D+D.length := Nat.le_add_left _ _
  -- the time of the body
  have hT : 12*mid x hp+10*(11*mid x hp+1)+60*l2Copies x hp plan+60*D.length+1200+l2welDTime D ≤
      122*h2Mid pars+60*l2welCopB pairC pars+1210+60*(l2welA*(D.map l2wPanelWork).sum+889*l2wEntries D) := by
    have : l2Copies x hp plan ≤ l2welCopB pairC pars := hCop
    have e2 : (mid x hp) = h2Mid pars := hMid.symm
    omega
  have hT' : 12*mid x hp+10*(11*mid x hp+1)+60*l2Copies x hp plan+60*D.length+1200+l2welDTime D ≤
      53340*h2Clock KE NE gE pars+60*l2welA*h2Clock KP NP gP pars+122*h2Mid pars+
        60*l2welCopB pairC pars+1210 := by
    have h1 : 60*l2welA*(D.map l2wPanelWork).sum ≤ 60*l2welA*h2Clock KP NP gP pars :=
      Nat.mul_le_mul_left _ hPW
    have h2 : 53340*l2wEntries D ≤ 53340*h2Clock KE NE gE pars := Nat.mul_le_mul_left _ hEn
    nlinarith
  refine hT'.trans ?_
  unfold h2Clock
  by_cases hR : h2Regular (max (max NE NP) (max Nw 2)) pars
  · rw [if_pos hR]
    have hRE : h2Regular NE pars := h2Regular_mono ((le_max_left _ _).trans (le_max_left _ _)) hR
    have hRP : h2Regular NP pars := h2Regular_mono ((le_max_right _ _).trans (le_max_left _ _)) hR
    have hRW : h2Regular (max Nw 2) pars := h2Regular_mono (le_max_right _ _) hR
    obtain ⟨hRW',h2n,hs1,hsn,-,hMidE⟩ := l2wel_regular_facts (N := Nw) hRW
    rw [if_pos hRE, if_pos hRP]
    have hw := hWd pars hRW'
    have hcb := (l2wel_copB_le_width pairC h2n hs1 hsn).trans hw
    set e := h2Env pars+1
    have e1 : 1 ≤ e := Nat.succ_pos _
    have hm' : h2Mid pars ≤ e := by omega
    have : 1210 ≤ 1210*e := Nat.le_mul_of_pos_right _ e1
    have k1 : 122*h2Mid pars ≤ 122*e := Nat.mul_le_mul_left _ hm'
    have k2 : 60*l2welCopB pairC pars ≤ 60*(Cw*e) := Nat.mul_le_mul_left _ hcb
    have hk : (53340*KE+60*l2welA*KP+122+60*Cw+1210)*e =
        53340*(KE*e)+60*l2welA*(KP*e)+122*e+60*(Cw*e)+1210*e := by ring
    rw [hk]
    linarith
  · rw [if_neg hR]
    simp only [Nat.add_zero]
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
# L2 emit lists glue: the need is polynomial
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

theorem l2welNeed_poly_done : stub_pi% @l2welNeed_poly.stmt := by
  refine ⟨4*l2weW+8, 4*l2weW, fun pars => ?_⟩
  set q := (pars.map (·+1)).prod with hq
  have hn : parN pars + 1 ≤ q := oracleParam_le_prod pars 0
  have hq1 : 1 ≤ q := by omega
  set W := l2weW with hW
  set n := parN pars
  -- 2^(log n + 2) ≤ 4 q
  have hlog : 2^(Nat.log 2 n + 2) ≤ 4*q := by
    rw [pow_add]
    have : 2^(Nat.log 2 n) ≤ n + 1 := by
      rcases Nat.eq_zero_or_pos n with h | h
      · simp [h]
      · exact (Nat.pow_log_le_self 2 (by omega)).trans (by omega)
    nlinarith
  have hB : 2^(l2weWid pars) ≤ 4^W * q^W := by
    unfold l2weWid h2WMax
    rw [mul_comm, pow_mul]
    calc (2^(Nat.log 2 (parN pars) + 2))^W ≤ (4*q)^W := Nat.pow_le_pow_left hlog W
      _ = 4^W*q^W := mul_pow _ _ _
  set B := 2^(l2weWid pars)
  have hB1 : 1 ≤ B := Nat.one_le_two_pow
  set A := 4^W with hA
  have hA1 : 1 ≤ A := Nat.one_le_pow _ _ (by norm_num)
  have hq2 : q^W ≤ q^(4*W) := Nat.pow_le_pow_right hq1 (by omega)
  have hq3 : q^(2*W) ≤ q^(4*W) := Nat.pow_le_pow_right hq1 (by omega)
  have hq4 : q^W*q^W = q^(2*W) := by rw [← pow_add]; ring_nf
  have hQ1 : 1 ≤ q^(4*W) := Nat.one_le_pow _ _ hq1
  have hBB : B*B ≤ (A*A)*q^(4*W) := by
    calc B*B ≤ (A*q^W)*(A*q^W) := Nat.mul_le_mul hB hB
      _ = (A*A)*(q^W*q^W) := by ring
      _ ≤ (A*A)*q^(4*W) := Nat.mul_le_mul_left _ (hq4 ▸ hq3)
  have hBA : B ≤ A*q^(4*W) := hB.trans (Nat.mul_le_mul_left _ hq2)
  have hAA : 128*(A*A) = 2^(4*W+7) := by
    rw [hA, ← pow_add, show (4:ℕ) = 2^2 by norm_num, ← pow_mul, show (128:ℕ) = 2^7 by norm_num, ← pow_add]
    ring_nf
  have hs : (2:ℕ)^(4*W+8) = 2*(128*(A*A)) := by rw [hAA]; ring
  unfold polyBound
  have hAA1 : 1 ≤ A*A := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hA' : A ≤ A*A := Nat.le_mul_of_pos_left _ hA1
  show 4*B^2+4*B+16 ≤ _ ∧ 64*B ≤ _ ∧ 3 ≤ _
  simp only [pow_two]
  rw [← hq]
  have hXQ : 1 ≤ (A*A)*q^(4*W) := Nat.mul_pos hAA1 hQ1
  have hAQ : A*q^(4*W) ≤ (A*A)*q^(4*W) := Nat.mul_le_mul_right _ hA'
  refine ⟨?_, ?_, ?_⟩ <;> rw [hs]
  · nlinarith
  · nlinarith
  · nlinarith

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit lists: the tail of a round

`l2welRoundB_iends`: the `src''` row `[src[j].0, src[j].1, cur, cur+cnt]`, then `acc += blk` and
`cur += 2·cnt`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- The tail of a round (after the job call). -/
def l2welRoundB : Stmt :=
  .set 44 (v 27 +' k 4 *' v 33) ;;
  .set 45 (v 5 +' k 4 *' v 33) ;;
  .store (v 44) (M (v 45)) ;;
  .store (v 44 +' k 1) (M (v 45 +' k 1)) ;;
  .store (v 44 +' k 2) (v 28) ;;
  .store (v 44 +' k 3) (v 28 +' v 40) ;;
  .set 31 (v 31 +' v 40 +' k 6 +' M (v 26 +' k 1) +' M (v 26)) ;;
  .set 28 (v 28 +' k 2 *' v 40)

set_option maxHeartbeats 4000000 in
theorem l2welRoundB_iends {lim : Limits} {P : Program} {d : ℕ} {Mm k : ℕ} (c : L2welCfg Mm k)
    {j cur acc cnt bits span T : ℕ} {a0 a1 : ℤ} {σ : State} {r : Set ℤ}
    (hR : L2welRg c cur acc σ) (h33 : σ.loc 33 = j) (h40 : σ.loc 40 = cnt)
    (m0 : σ.mem (c.src+4*j) = a0) (m1 : σ.mem (c.src+4*j+1) = a1)
    (l0 : ((c.src+4*j : ℕ) : ℤ) ∈ r) (l1 : ((c.src+4*j+1 : ℕ) : ℤ) ∈ r)
    (mG : σ.mem c.G = (span : ℤ)) (mG1 : σ.mem (c.G+1) = (bits : ℤ))
    (lG : ((c.G : ℕ) : ℤ) ∈ r) (lG1 : ((c.G+1 : ℕ) : ℤ) ∈ r)
    (hsrc : c.src+4*j+1 < c.G) (hs2 : c.src2+4*j+4 ≤ lim.space)
    (hw1 : ((acc+cnt+6+bits+span : ℕ) : ℤ) ≤ lim.word) (hw2 : ((cur+2*cnt : ℕ) : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hT : 60 ≤ T) :
    IEnds lim P d l2welRoundB σ r T fun σ' r' =>
      L2welRg c (cur+2*cnt) (acc+cnt+6+bits+span) σ' ∧ σ'.loc 32 = σ.loc 32 ∧
      Seg σ'.mem (c.src2+4*j) [a0,a1,(cur : ℤ),((cur+cnt : ℕ) : ℤ)] ∧
      (∀ z, (z < c.src2+4*j ∨ c.src2+4*j+4 ≤ z) → σ'.mem z = σ.mem z) ∧
      r ⊆ r' ∧ oracleLightDenseSpan r' (c.src2+4*j) 4 := by
  obtain ⟨hRg,h28,h31⟩ := hR
  have hRg0 := hRg
  obtain ⟨g1,g2,g3,g4,g5,g6,g7,g8,g11,g14,g17,g18,g21,g22,g26,g27,g29,g30⟩ := hRg0
  have hG2 : c.src2 = c.G+4 := rfl
  have W {z : ℕ} (h : z ≤ lim.space) : (z : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h) hsw
  unfold l2welRoundB
  -- 44 := src2+4j, 45 := src+4j
  refine IEnds.setG (ESR.addN (ESR.var g27) (ESR.mulN (ESR.const (W (z := 4) (by omega)))
      (ESR.var h33) (W (by omega))) (W (z := c.src2+4*j) (by omega)))
    (by simp only [Expr.cost]; omega) fun σ1 p1 p2 p3 => ?_
  refine IEnds.setG (ESR.addN (ESR.var (by rw [p2 5 (by decide)]; exact g5))
      (ESR.mulN (ESR.const (W (z := 4) (by omega))) (ESR.var (by rw [p2 33 (by decide)]; exact h33))
        (W (by omega))) (W (z := c.src+4*j) (by omega)))
    (by simp only [Expr.cost]; omega) fun σ2 b1 b2 b3 => ?_
  have e44 : σ2.loc 44 = ((c.src2+4*j : ℕ) : ℤ) := by rw [b2 44 (by decide),p1]
  have hm2 : σ2.mem = σ.mem := by rw [b3,p3]
  -- the four stores
  refine IEnds.storeG (b := c.src2+4*j) (ESR.var e44)
    (ESR.load (w := a0) (ESR.var b1) (by omega) (by rw [hm2]; exact m0) l0) (by omega)
    (by simp only [Expr.cost]; omega) fun σ3 c1 c2 c3 => ?_
  refine IEnds.storeG (b := c.src2+4*j+1)
    (ESR.addN (ESR.var (by rw [c1]; try exact e44)) (ESR.const (W (z := 1) (by omega))) (W (by omega)))
    (ESR.load (w := a1) (ESR.addN (ESR.var (by rw [c1]; try exact b1)) (ESR.const (W (z := 1) (by omega)))
      (W (by omega))) (by omega) (by rw [c3 _ (by omega),hm2]; exact m1) (Set.mem_insert_of_mem _ l1))
    (by omega) (by simp only [Expr.cost]; omega) fun σ4 d1 d2 d3 => ?_
  have e28 : σ4.loc 28 = ((cur : ℕ) : ℤ) := by rw [d1,c1,b2 28 (by decide),p2 28 (by decide),h28]
  have e40 : σ4.loc 40 = ((cnt : ℕ) : ℤ) := by rw [d1,c1,b2 40 (by decide),p2 40 (by decide),h40]
  refine IEnds.storeG (b := c.src2+4*j+2)
    (ESR.addN (ESR.var (by rw [d1,c1]; exact e44)) (ESR.const (W (z := 2) (by omega))) (W (by omega)))
    (ESR.var e28) (by omega) (by simp only [Expr.cost]; omega) fun σ5 e1 e2 e3 => ?_
  refine IEnds.storeG (b := c.src2+4*j+3)
    (ESR.addN (ESR.var (by rw [e1,d1,c1]; exact e44)) (ESR.const (W (z := 3) (by omega))) (W (by omega)))
    (ESR.addN (ESR.var (by rw [e1]; exact e28)) (ESR.var (by rw [e1]; exact e40))
      (le_trans (by exact_mod_cast (show cur+cnt ≤ cur+2*cnt by omega)) hw2))
    (by omega) (by simp only [Expr.cost]; omega) fun σ6 f1 f2 f3 => ?_
  -- the memory after the stores
  have hmem6 : ∀ z, (z < c.src2+4*j ∨ c.src2+4*j+4 ≤ z) → σ6.mem z = σ.mem z := by
    intro z hz
    rw [f3 z (by omega),e3 z (by omega),d3 z (by omega),c3 z (by omega),hm2]
  have hloc6 : ∀ y, y ≠ 44 → y ≠ 45 → σ6.loc y = σ.loc y := fun y h1 h2 => by
    rw [f1,e1,d1,c1,b2 y h2,p2 y h1]
  set rr := insert ((c.src2+4*j+3 : ℕ) : ℤ) (insert ((c.src2+4*j+2 : ℕ) : ℤ)
    (insert ((c.src2+4*j+1 : ℕ) : ℤ) (insert ((c.src2+4*j : ℕ) : ℤ) r))) with hrr
  have hrsub : r ⊆ rr := fun z hz => by simp [hrr,hz]
  -- acc += blk
  refine IEnds.setG (z := ((acc+cnt+6+bits+span : ℕ) : ℤ))
    (ESR.addN (ESR.addN (ESR.addN (ESR.addN (ESR.var (by rw [hloc6 31 (by decide) (by decide)]; exact h31))
      (ESR.var (by rw [hloc6 40 (by decide) (by decide)]; exact h40))
        (le_trans (by exact_mod_cast (show acc+cnt ≤ acc+cnt+6+bits+span by omega)) hw1))
      (ESR.const (W (z := 6) (by omega)))
        (le_trans (by exact_mod_cast (show acc+cnt+6 ≤ acc+cnt+6+bits+span by omega)) hw1))
      (ESR.load (ESR.addN (ESR.var (by rw [hloc6 26 (by decide) (by decide)]; exact g26))
        (ESR.const (W (z := 1) (by omega))) (W (by omega))) (by omega)
        (by rw [hmem6 _ (Or.inl (by omega))]; exact mG1) (hrsub lG1))
        (le_trans (by exact_mod_cast (show acc+cnt+6+bits ≤ acc+cnt+6+bits+span by omega)) hw1))
      (ESR.load (ESR.var (by rw [hloc6 26 (by decide) (by decide)]; exact g26)) (by omega)
        (by rw [hmem6 _ (Or.inl (by omega))]; exact mG) (hrsub lG)) hw1)
    (by simp only [Expr.cost]; omega) fun σ7 g1' g2' g3' => ?_
  refine IEnds.l2vsSetL (z := ((cur+2*cnt : ℕ) : ℤ))
    (ESR.addN (ESR.var (by rw [g2' 28 (by decide),hloc6 28 (by decide) (by decide)]; exact h28))
      (ESR.mulN (ESR.const (W (z := 2) (by omega)))
        (ESR.var (by rw [g2' 40 (by decide),hloc6 40 (by decide) (by decide)]; exact h40))
        (le_trans (by exact_mod_cast (show 2*cnt ≤ cur+2*cnt by omega)) hw2)) hw2)
    (by simp only [Expr.cost]; omega) fun σ8 h1' h2' h3' => ?_
  have hloc8 : ∀ y, y ≠ 44 → y ≠ 45 → y ≠ 31 → y ≠ 28 → σ8.loc y = σ.loc y := fun y a b c' d' => by
    rw [h2' y d',g2' y c',hloc6 y a b]
  have hm8 : σ8.mem = σ6.mem := by rw [h3',g3']
  refine ⟨⟨hRg.of fun y hy _ _ _ _ _ _ _ _ _ _ _ h28' => hloc8 y (by omega) (by omega) (by omega) h28',
    h1',by rw [h2' 31 (by decide)]; exact g1'⟩,hloc8 32 (by decide) (by decide) (by decide) (by decide),
    ?_,fun z hz => by rw [hm8]; exact hmem6 z hz,hrsub,?_⟩
  · intro q hq
    simp only [List.length_cons,List.length_nil] at hq
    rw [hm8]
    match q,hq with
    | 0,_ =>
      simp only [List.getElem_cons_zero,Nat.add_zero]
      rw [f3 _ (by omega),e3 _ (by omega),d3 _ (by omega)]
      exact c2
    | 1,_ =>
      simp only [List.getElem_cons_succ,List.getElem_cons_zero]
      rw [f3 _ (by omega),e3 _ (by omega)]
      exact d2
    | 2,_ =>
      simp only [List.getElem_cons_succ,List.getElem_cons_zero]
      rw [f3 _ (by omega)]
      exact e2
    | 3,_ =>
      simp only [List.getElem_cons_succ,List.getElem_cons_zero]
      rw [f2]
  · intro q h0 h4
    have : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> simp [hrr]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit lists: the head of a round

`l2welRoundA_iends`: the plan row of job `j = t-1-i`, the geometry call, `st`, `ob` and the job call,
then the tail `l2welRoundB` (in continuation form). `l2wel_jobOk`: the hypotheses of the per-job
writer from the walk facts.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false


section Acc

variable {Mm k : ℕ} {c : L2welCfg Mm k} {cur acc : ℕ} {σ : State}

theorem L2welRg.l2 (h : L2welRg c cur acc σ) : σ.loc 2 = c.fr := h.1.2.1
theorem L2welRg.l6 (h : L2welRg c cur acc σ) : σ.loc 6 = c.w := h.1.2.2.2.2.2.1
theorem L2welRg.l7 (h : L2welRg c cur acc σ) : σ.loc 7 = c.tab := h.1.2.2.2.2.2.2.1
theorem L2welRg.l8 (h : L2welRg c cur acc σ) : σ.loc 8 = c.t := h.1.2.2.2.2.2.2.2.1
theorem L2welRg.l11 (h : L2welRg c cur acc σ) : σ.loc 11 = c.lengths := h.1.2.2.2.2.2.2.2.2.1
theorem L2welRg.l14 (h : L2welRg c cur acc σ) : σ.loc 14 = ((c.n*c.n : ℕ) : ℤ) :=
  h.1.2.2.2.2.2.2.2.2.2.1
theorem L2welRg.l18 (h : L2welRg c cur acc σ) : σ.loc 18 = c.runs := h.1.2.2.2.2.2.2.2.2.2.2.2.1
theorem L2welRg.l21 (h : L2welRg c cur acc σ) : σ.loc 21 = c.S := h.1.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem L2welRg.l26 (h : L2welRg c cur acc σ) : σ.loc 26 = c.G :=
  h.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem L2welRg.l30 (h : L2welRg c cur acc σ) : σ.loc 30 = c.P0 :=
  h.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
theorem L2welRg.l28 (h : L2welRg c cur acc σ) : σ.loc 28 = cur := h.2.1
theorem L2welRg.l31 (h : L2welRg c cur acc σ) : σ.loc 31 = acc := h.2.2

end Acc

theorem ESR.l2welTo {lim : Limits} {σ : State} {r : Set ℤ} {e : Expr} {z z' : ℤ} (h : ESR lim σ r e z)
    (hz : z = z') : ESR lim σ r e z' := hz ▸ h

theorem L2wejCfg.memR_off (c : L2wejCfg) (μ : ℕ → ℤ) {n e : ℕ} (hn : n = c.nr*c.nc)
    (hoff : c.off = c.req+n) (he : e < n) :
    c.memR μ n (c.req+n+e) = (c.offV (e/c.nc) (e%c.nc) : ℤ) := by
  subst hn
  unfold L2wejCfg.memR L2wejCfg.memO
  rw [if_neg (by omega),if_pos (by omega)]
  congr 3 <;> omega

theorem L2wejCfg.memR_out (c : L2wejCfg) (μ : ℕ → ℤ) {n z : ℕ} (hn : n = c.nr*c.nc)
    (hoff : c.off = c.req+n) (hz : z < c.req ∨ c.req+2*n ≤ z) : c.memR μ n z = μ z := by
  subst hn
  unfold L2wejCfg.memR L2wejCfg.memO
  rw [if_neg (by omega),if_neg (by omega)]

/-- The state after the job call of round `i` (job `j`), from the round start `σ0, r0`. -/
def L2welMid {Mm k : ℕ} (c : L2welCfg Mm k) (E : L2welData) (i j : ℕ) (σ0 : State) (r0 : Set ℤ)
    (σ : State) (r : Set ℤ) : Prop :=
  L2welRg c (c.reqPtr j) (c.accF c.w j) σ ∧ σ.loc 33 = j ∧ σ.loc 40 = ((c.nrF j*c.ncF j : ℕ) : ℤ) ∧
  σ.loc 32 = i ∧
  σ.mem c.G = (l2weSpan (c.depF j) : ℤ) ∧ σ.mem (c.G+1) = (l2weBits c.w (c.depF j) : ℤ) ∧
  ((c.G : ℕ) : ℤ) ∈ r ∧ ((c.G+1 : ℕ) : ℤ) ∈ r ∧ r0 ⊆ r ∧
  (∀ z, (z < c.G ∨ c.G+4 ≤ z) → (z < c.reqPtr j ∨ c.reqPtr j+2*(c.nrF j*c.ncF j) ≤ z) →
    σ.mem z = σ0.mem z) ∧
  ∀ e < c.nrF j*c.ncF j, σ.mem (c.reqPtr j+e) = c.reqF c.w E j e ∧
    σ.mem (c.reqPtr j+c.nrF j*c.ncF j+e) = c.offF c.w E j e ∧
    ((c.reqPtr j+e : ℕ) : ℤ) ∈ r ∧ ((c.reqPtr j+c.nrF j*c.ncF j+e : ℕ) : ℤ) ∈ r

/-- The hypotheses of the per-job writer. -/
theorem l2wel_jobOk {lim : Limits} {Mm k : ℕ} {c : L2welCfg Mm k} {E : L2welData} {μ0 : ℕ → ℤ}
    {live0 : Set ℤ} (F : L2welWF lim c E μ0 live0)
    (hpre : ∀ q < c.copies, μ0 (c.fr+q) = E.pre q ∧ ((c.fr+q : ℕ) : ℤ) ∈ live0)
    {j : ℕ} (hj : j < c.t) {μ : ℕ → ℤ} {live : Set ℤ} (hμ : ∀ z < c.G, μ z = μ0 z) (hl : live0 ⊆ live) :
    (c.jcfg c.w E j).Ok lim μ live := by
  have hL := c.L_eq
  have hG : c.G = c.fr+c.copies+1 := rfl
  have hr := c.reqPtr_ge j
  have hoff := c.offPtr_eq j hj
  have hle := c.reqPtr_le j hj
  have hsp := F.hsp
  refine ⟨(F.pos j hj).1,(F.pos j hj).2,F.runs1,F.sw,F.wO,F.wOff j hj,F.wQ j hj,F.wReq j hj,?_,?_,?_,?_,?_⟩
  · show c.reqPtr j+c.nrF j*c.ncF j ≤ lim.space; omega
  · show c.offPtr j+c.nrF j*c.ncF j ≤ lim.space; omega
  · intro a ha
    obtain ⟨h1,h2,h3⟩ := F.rows j hj a ha
    refine ⟨by rw [show (c.jcfg c.w E j).rp+a = E.rp j+a from rfl,hμ (E.rp j+a) (by omega)]; exact h1,hl h2,?_,?_⟩
    · show E.rp j+a < c.reqPtr j; omega
    · show E.rp j+a < c.offPtr j; omega
  · intro b hb
    obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := F.cols j hj b hb
    refine ⟨by show μ (E.cp j+3*b) = _; rw [hμ (E.cp j+3*b) (by omega)]; exact h1,
      by show μ (E.cp j+3*b+1) = _; rw [hμ (E.cp j+3*b+1) (by omega)]; exact h2,
      by show μ (E.cp j+3*b+2) = _; rw [hμ (E.cp j+3*b+2) (by omega)]; exact h3,hl h4,hl h5,hl h6,?_,?_⟩
    · show E.cp j+3*b+2 < c.reqPtr j; omega
    · show E.cp j+3*b+2 < c.offPtr j; omega
  · intro b hb
    have hc := F.c1lt j hj b hb
    obtain ⟨p1,p2⟩ := hpre _ hc
    obtain ⟨q1,q2⟩ := F.lens _ hc
    have hlen := F.hlen
    refine ⟨by show μ (c.fr+E.c1 j b) = _; rw [hμ (c.fr+E.c1 j b) (by omega)]; exact p1,
      by show μ (c.lengths+E.c1 j b) = _; rw [hμ (c.lengths+E.c1 j b) (by omega)]; exact q1,hl p2,hl q2,?_,?_,?_,?_⟩
    all_goals (simp only [L2welCfg.jcfg]; omega)

theorem l2wel_ob_le {Mm k : ℕ} (c : L2welCfg Mm k) (E : L2welData) (j : ℕ) :
    c.obF c.w j ≤ (c.jcfg c.w E j).offV 0 0 := by
  unfold L2wejCfg.offV; exact Nat.le_add_right_of_le (Nat.le_add_right _ _)

set_option maxHeartbeats 16000000 in
/-- (round head) Steps `33 … 41` (the job call), then the tail in continuation form. -/
theorem l2welRoundA_iends {lim : Limits} {P : Program} {d b : ℕ} {Mm kk : ℕ} (c : L2welCfg Mm kk)
    (E : L2welData) {μ0 : ℕ → ℤ} {live0 : Set ℤ}
    (hb1 : P[b+1]? = some (l2weGeoBody (b+3))) (hb2 : P[b+2]? = some l2wejBody)
    (hb3 : P[b+3]? = some log2Body) (hd : d+1 < lim.depth) (F : L2welWF lim c E μ0 live0)
    (hpre : ∀ q < c.copies, μ0 (c.fr+q) = E.pre q ∧ ((c.fr+q : ℕ) : ℤ) ∈ live0)
    {i j : ℕ} (hi : i < c.t) (hj : j = c.t-1-i) {σ : State} {r : Set ℤ} {T TB : ℕ}
    {Q : State → Set ℤ → Prop}
    (hR : L2welRg c (c.reqPtr j) (c.accF c.w j) σ) (h32 : σ.loc 32 = i)
    (hlive : live0 ⊆ r) (hmem : ∀ z < c.G, σ.mem z = μ0 z)
    (hT : l2weGeoTime (c.depF j)+l2wejTime (c.nrF j) (c.ncF j)+100+TB ≤ T)
    (K : ∀ σa ra, L2welMid c E i j σ r σa ra → IEnds lim P d l2welRoundB σa ra TB Q) :
    IEnds lim P d (l2welRound b) σ r T Q := by
  have hjt : j < c.t := by omega
  have hL := c.L_eq
  have hG : c.G = c.fr+c.copies+1 := rfl
  have hsp := F.hsp
  have htab := F.htab
  have hsw := F.sw
  have hrg := c.reqPtr_ge j
  have hrl := c.reqPtr_le j hjt
  have hoff := c.offPtr_eq j hjt
  have W {z : ℕ} (h : z ≤ lim.space) : (z : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h) hsw
  obtain ⟨r0,r1,r2,r3,r4,r5⟩ := F.row j hjt
  have rl := F.rowL j hjt
  obtain ⟨gr1,gr2,gl1,gl2,gle⟩ := F.grp j hjt
  have hpos := F.pos j hjt
  have hcs := c.cnt_le_sigma j hjt
  have hacc := c.acc_le c.w j hjt
  have hwT := F.wTop
  have hbits := F.bits j hjt
  unfold l2welRound
  -- 33 := t-1-i
  refine IEnds.setG (z := ((c.t-1-i : ℕ) : ℤ)) (ESR.subN (ESR.subN (ESR.var hR.l8)
      (ESR.const (W (z := 1) (by omega))) (by omega) (W (by omega))) (ESR.var h32) (by omega) (W (by omega)))
    (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega) fun σ1 a1 a2 a3 => ?_
  rw [← hj] at a1
  have hR1 := hR.upd (x := 33) (Or.inr (by decide)) a2
  -- 25 := tab+8j
  refine IEnds.setG (ESR.addN (ESR.var hR1.l7) (ESR.mulN (ESR.const (W (z := 8) (by omega)))
      (ESR.var a1) (W (by omega))) (W (z := c.tab+8*j) (by omega)))
    (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega) fun σ2 b1 b2 b3 => ?_
  have hR2 := hR1.upd (x := 25) (Or.inl rfl) b2
  have m2 : σ2.mem = σ.mem := by rw [b3,a3]
  have ld (q : ℕ) (hq : q < 6) : ((c.tab+8*j+q : ℕ) : ℤ) ∈ r := hlive (rl q hq)
  -- the plan row
  refine IEnds.setG (z := ((E.rp j : ℕ) : ℤ)) (ESR.load (ESR.var b1) (by omega)
      (by rw [m2,hmem _ (by omega)]; exact r0) (by simpa using ld 0 (by norm_num)))
    (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega) fun σ3 c1 c2 c3 => ?_
  have hR3 := hR2.upd (x := 34) (Or.inr (by decide)) c2
  have e25 : σ3.loc 25 = ((c.tab+8*j : ℕ) : ℤ) := by rw [c2 25 (by decide),b1]
  have rd (q : ℕ) (hq : q < 6) (σx : State) (hx : σx.loc 25 = ((c.tab+8*j : ℕ) : ℤ)) :
      ESR lim σx r (v 25 +' k q) ((c.tab+8*j+q : ℕ) : ℤ) :=
    ESR.addN (ESR.var hx) (ESR.const (W (z := q) (by omega))) (W (by omega))
  refine IEnds.setG (z := ((c.nrF j : ℕ) : ℤ)) (ESR.load (rd 1 (by norm_num) σ3 e25) (by omega)
      (by rw [c3,m2,hmem _ (by omega)]; exact r1) (ld 1 (by norm_num)))
    (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega) fun σ4 d1 d2 d3 => ?_
  have hR4 := hR3.upd (x := 35) (Or.inr (by decide)) d2
  have e25' : σ4.loc 25 = ((c.tab+8*j : ℕ) : ℤ) := by rw [d2 25 (by decide),e25]
  refine IEnds.setG (z := ((E.cp j : ℕ) : ℤ)) (ESR.load (rd 2 (by norm_num) σ4 e25') (by omega)
      (by rw [d3,c3,m2,hmem _ (by omega)]; exact r2) (ld 2 (by norm_num)))
    (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega) fun σ5 f1 f2 f3 => ?_
  have hR5 := hR4.upd (x := 36) (Or.inr (by decide)) f2
  have e25'' : σ5.loc 25 = ((c.tab+8*j : ℕ) : ℤ) := by rw [f2 25 (by decide),e25']
  refine IEnds.setG (z := ((c.ncF j : ℕ) : ℤ)) (ESR.load (rd 3 (by norm_num) σ5 e25'') (by omega)
      (by rw [f3,d3,c3,m2,hmem _ (by omega)]; exact r3) (ld 3 (by norm_num)))
    (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega) fun σ6 g1 g2 g3 => ?_
  have hR6 := hR5.upd (x := 37) (Or.inr (by decide)) g2
  have e25₃ : σ6.loc 25 = ((c.tab+8*j : ℕ) : ℤ) := by rw [g2 25 (by decide),e25'']
  refine IEnds.setG (z := ((c.depF j : ℕ) : ℤ)) (ESR.load (rd 4 (by norm_num) σ6 e25₃) (by omega)
      (by rw [g3,f3,d3,c3,m2,hmem _ (by omega)]; exact r4) (ld 4 (by norm_num)))
    (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega) fun σ7 h1 h2 h3 => ?_
  have hR7 := hR6.upd (x := 38) (Or.inr (by decide)) h2
  have e25₄ : σ7.loc 25 = ((c.tab+8*j : ℕ) : ℤ) := by rw [h2 25 (by decide),e25₃]
  refine IEnds.setG (z := ((E.gp j : ℕ) : ℤ)) (ESR.load (rd 5 (by norm_num) σ7 e25₄) (by omega)
      (by rw [h3,g3,f3,d3,c3,m2,hmem _ (by omega)]; exact r5) (ld 5 (by norm_num)))
    (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega) fun σ8 k1 k2 k3 => ?_
  have hR8 := hR7.upd (x := 39) (Or.inr (by decide)) k2
  have m8 : σ8.mem = σ.mem := by rw [k3,h3,g3,f3,d3,c3,m2]
  -- registers 33 … 39 at σ8
  have q33 : σ8.loc 33 = j := by
    rw [k2 33 (by decide),h2 33 (by decide),g2 33 (by decide),f2 33 (by decide),d2 33 (by decide),
      c2 33 (by decide),b2 33 (by decide),a1]
  have q34 : σ8.loc 34 = ((E.rp j : ℕ) : ℤ) := by
    rw [k2 34 (by decide),h2 34 (by decide),g2 34 (by decide),f2 34 (by decide),d2 34 (by decide),c1]
  have q35 : σ8.loc 35 = ((c.nrF j : ℕ) : ℤ) := by
    rw [k2 35 (by decide),h2 35 (by decide),g2 35 (by decide),f2 35 (by decide),d1]
  have q36 : σ8.loc 36 = ((E.cp j : ℕ) : ℤ) := by
    rw [k2 36 (by decide),h2 36 (by decide),g2 36 (by decide),f1]
  have q37 : σ8.loc 37 = ((c.ncF j : ℕ) : ℤ) := by rw [k2 37 (by decide),h2 37 (by decide),g1]
  have q38 : σ8.loc 38 = ((c.depF j : ℕ) : ℤ) := by rw [k2 38 (by decide),h1]
  have q39 : σ8.loc 39 = ((E.gp j : ℕ) : ℤ) := k1
  have q32 : σ8.loc 32 = i := by
    rw [k2 32 (by decide),h2 32 (by decide),g2 32 (by decide),f2 32 (by decide),d2 32 (by decide),
      c2 32 (by decide),b2 32 (by decide),a2 32 (by decide),h32]
  clear a1 a2 a3 b1 b2 b3 c1 c2 c3 d1 d2 d3 f1 f2 f3 g1 g2 g3 h1 h2 h3 k1 k2 k3 m2 e25 e25' e25'' e25₃ e25₄
    hR1 hR2 hR3 hR4 hR5 hR6 hR7 rd
  -- 40 := cnt
  refine IEnds.setG (z := ((c.nrF j*c.ncF j : ℕ) : ℤ)) (ESR.mulN (ESR.var q35) (ESR.var q37) (W (by omega)))
    (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega) fun σ9 n1 n2 n3 => ?_
  have hR9 := hR8.upd (x := 40) (Or.inr (by decide)) n2
  have m9 : σ9.mem = σ.mem := by rw [n3,m8]
  -- the geometry call
  have hGeo := l2weGeo_imeets (P := P) (d := d+1) (entry := b+1) (pLog := b+3) (w := c.w)
    (n := c.depF j) (out := c.G) (μ := σ9.mem) (r := r) hb1 hb3 (F.wGeo j hjt) (by omega) hsw hd
  refine IEnds.callG hGeo (.cons (ESR.var hR9.l6) (.cons (ESR.var (by rw [n2 38 (by decide)]; exact q38))
      (.cons (ESR.var hR9.l26) .nil))) (by omega) (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega)
      fun ret μg rg ⟨⟨mg0,mg1,mg2,mg3,hsame⟩,⟨rsub,rG⟩⟩ σ10 o1 o2 o3 => ?_
  have hR10 := hR9.upd (x := 41) (Or.inr (by decide)) o2
  have mgG : ∀ z, (z < c.G ∨ c.G+4 ≤ z) → μg z = σ.mem z := fun z hz => by
    rw [hsame z hz,m9]
  have mgb : μg (c.G+1) = ((l2weBits c.w (c.depF j) : ℕ) : ℤ) := by
    rw [mg1]; unfold l2weBits; omega
  have rG0 : ((c.G : ℕ) : ℤ) ∈ rg := by simpa using rG 0 (by norm_num)
  have rG1 : ((c.G+1 : ℕ) : ℤ) ∈ rg := rG 1 (by norm_num)
  have rG2 : ((c.G+2 : ℕ) : ℤ) ∈ rg := rG 2 (by norm_num)
  -- 42 := st
  have hst : c.stF c.w j ≤ c.P0+(c.D.map (l2weBlk c.w)).sum := by unfold L2welCfg.stF; omega
  have Wst {z : ℕ} (h : z ≤ c.stF c.w j) : (z : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (h.trans hst)) hwT
  refine IEnds.setG (z := ((c.stF c.w j : ℕ) : ℤ))
    (ESR.addN (ESR.addN (ESR.addN (ESR.addN (ESR.var hR10.l30) (ESR.var hR10.l31)
      (Wst (by unfold L2welCfg.stF; omega))) (ESR.var (by rw [o2 40 (by decide),n1]))
      (Wst (by unfold L2welCfg.stF; omega))) (ESR.const (W (z := 6) (by omega)))
      (Wst (by unfold L2welCfg.stF; omega)))
      (ESR.load (ESR.addN (ESR.var hR10.l26) (ESR.const (W (z := 1) (by omega))) (W (by omega)))
        (by omega) (by rw [o3]; exact mgb) rG1) (Wst le_rfl))
    (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega) fun σ11 s1 s2 s3 => ?_
  have hR11 := hR10.upd (x := 42) (Or.inr (by decide)) s2
  -- 43 := ob
  have hob : ((c.obF c.w j : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast l2wel_ob_le c E j) (F.wOff j hjt 0 hpos.1 0 hpos.2)
  refine IEnds.setG (z := ((c.obF c.w j : ℕ) : ℤ))
    (ESR.addN (ESR.var s1) (ESR.load (ESR.addN (ESR.var hR11.l26) (ESR.const (W (z := 2) (by omega)))
      (W (by omega))) (by omega) (by rw [s3,o3]; exact mg2) rG2) hob)
    (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega) fun σ12 t1 t2 t3 => ?_
  have hR12 := hR11.upd (x := 43) (Or.inr (by decide)) t2
  have m12 : σ12.mem = μg := by rw [t3,s3,o3]
  have k12 : ∀ y, y ≠ 41 → y ≠ 42 → y ≠ 43 → σ12.loc y = σ9.loc y := fun y a b' c' => by
    rw [t2 y c',s2 y b',o2 y a]
  -- the job call
  have hμ : ∀ z < c.G, σ12.mem z = μ0 z := fun z hz => by
    rw [m12,mgG z (Or.inl hz),hmem z hz]
  have ok := l2wel_jobOk F hpre hjt hμ (hlive.trans rsub)
  have hJob := l2wej_imeets (P := P) (d := d+1) hb2 ok
  have v9 (y : ℕ) (z : ℤ) (h41 : y ≠ 41) (h42 : y ≠ 42) (h43 : y ≠ 43) (h40 : y ≠ 40) (h : σ8.loc y = z) :
      ESR lim σ12 rg (v y) z := ESR.var (by rw [k12 y h41 h42 h43,n2 y h40]; exact h)
  have mrun : σ12.mem (E.gp j+4) = ((E.run j : ℕ) : ℤ) := by rw [hμ _ (by omega)]; exact gr1
  have mside : σ12.mem (E.gp j+5) = ((E.side j : ℕ) : ℤ) := by rw [hμ _ (by omega)]; exact gr2
  have e39 : σ12.loc 39 = ((E.gp j : ℕ) : ℤ) := by rw [k12 39 (by decide) (by decide) (by decide),n2 39 (by decide),q39]
  have e28 := hR12.l28
  have e40 : σ12.loc 40 = ((c.nrF j*c.ncF j : ℕ) : ℤ) := by
    rw [k12 40 (by decide) (by decide) (by decide),n1]
  have hJT : l2wejTime (c.jcfg c.w E j).nr (c.jcfg c.w E j).nc = l2wejTime (c.nrF j) (c.ncF j) := rfl
  refine IEnds.callG hJob
    (.cons (ESR.var e28) (.cons (ESR.l2welTo (ESR.addN (ESR.var e28) (ESR.var e40) (W (by omega)))
      (by rw [show (c.jcfg c.w E j).off = c.offPtr j from rfl,hoff])) (.cons (ESR.var t1) (.cons (v9 34 _ (by decide) (by decide) (by decide) (by decide) q34)
      (.cons (v9 35 _ (by decide) (by decide) (by decide) (by decide) q35)
      (.cons (v9 36 _ (by decide) (by decide) (by decide) (by decide) q36)
      (.cons (v9 37 _ (by decide) (by decide) (by decide) (by decide) q37)
      (.cons (ESR.load (ESR.addN (ESR.var e39) (ESR.const (W (z := 4) (by omega))) (W (by omega)))
        (by omega) mrun (rsub (hlive gl1)))
      (.cons (ESR.load (ESR.addN (ESR.var e39) (ESR.const (W (z := 5) (by omega))) (W (by omega)))
        (by omega) mside (rsub (hlive gl2)))
      (.cons (ESR.var hR12.l14) (.cons (ESR.var hR12.l18) (.cons (ESR.var hR12.l21)
      (.cons (ESR.var hR12.l11) (.cons (ESR.var hR12.l2) .nil))))))))))))))
    (by omega) (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega)
    fun ret μj rj ⟨hμj,hsub,hlj⟩ σ13 u1 u2 u3 => ?_
  refine (K σ13 rj ?_).mono (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega)
    (fun _ _ h => h)
  have hR13 := hR12.upd (x := 41) (Or.inr (by decide)) u2
  have hn : c.nrF j*c.ncF j = (c.jcfg c.w E j).nr*(c.jcfg c.w E j).nc := rfl
  have hoffJ : (c.jcfg c.w E j).off = (c.jcfg c.w E j).req+c.nrF j*c.ncF j := hoff
  have k13 : ∀ y, y ≠ 41 → y ≠ 42 → y ≠ 43 → σ13.loc y = σ9.loc y := fun y a b' c' => by
    rw [u2 y a,k12 y a b' c']
  refine ⟨hR13,by rw [k13 33 (by decide) (by decide) (by decide),n2 33 (by decide),q33],
    by rw [k13 40 (by decide) (by decide) (by decide),n1],
    by rw [k13 32 (by decide) (by decide) (by decide),n2 32 (by decide),q32],
    ?_,?_,hsub rG0,hsub rG1,rsub.trans hsub,?_,?_⟩
  · rw [u3,hμj,← hn,L2wejCfg.memR_out (n := c.nrF j*c.ncF j) _ _ rfl hoffJ (Or.inl (show c.G < c.reqPtr j by omega)),m12]; exact mg0
  · rw [u3,hμj,← hn,L2wejCfg.memR_out (n := c.nrF j*c.ncF j) _ _ rfl hoffJ (Or.inl (show c.G+1 < c.reqPtr j by omega)),m12]; exact mgb
  · intro z hz1 hz2
    rw [u3,hμj,← hn,L2wejCfg.memR_out (n := c.nrF j*c.ncF j) _ _ rfl hoffJ hz2,m12]; exact mgG z hz1
  · intro e he
    obtain ⟨l1,l2⟩ := hlj e he
    refine ⟨?_,?_,l1,?_⟩
    · rw [u3,hμj,← hn]; exact L2wejCfg.memR_at (n := c.nrF j*c.ncF j) _ _ he
    · rw [u3,hμj,← hn]; exact L2wejCfg.memR_off (n := c.nrF j*c.ncF j) _ _ rfl hoffJ he
    · have : (c.jcfg c.w E j).off+e = c.reqPtr j+c.nrF j*c.ncF j+e := by rw [hoffJ]; rfl
      rw [← this]; exact l2

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit lists: one round of the walk

`l2welRound_iends_done`: the head (`l2welRoundA_iends`), the tail (`l2welRoundB_iends`), and the
invariant step.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

set_option maxHeartbeats 8000000 in
theorem l2welRound_iends_done : stub_pi% @l2welRound_iends.stmt := by
  intro lim P d b Mm kk c E μ0 live0 hb1 hb2 hb3 hd F hpre i hi σ r h32 hI
  obtain ⟨j,hjdef⟩ : ∃ j, j = c.t-1-i := ⟨_,rfl⟩
  rw [← hjdef]
  have hjt : j < c.t := by omega
  obtain ⟨hRegs,h28,h31,hl0,hfr,hjobs⟩ := hI
  have htj : c.t-i = j+1 := by omega
  rw [htj] at h28 h31 hfr hjobs
  have hR : L2welRg c (c.reqPtr j) (c.accF c.w j) σ := ⟨hRegs,h28,h31⟩
  have hL := c.L_eq
  have hG : c.G = c.fr+c.copies+1 := rfl
  have hS2 : c.src2 = c.G+4 := rfl
  have hsp := F.hsp
  have hsrc := F.hsrc
  have hsw := F.sw
  have hrg := c.reqPtr_ge j
  have hrl := c.reqPtr_le j hjt
  have hre := c.reqPtr_end j hjt
  have hoff := c.offPtr_eq j hjt
  have hbd := c.blk_drop c.w j hjt
  have hacc := c.acc_le c.w j hjt
  have hwT := F.wTop
  have hmem : ∀ z < c.G, σ.mem z = μ0 z := fun z hz => hfr z (Or.inl hz) (Or.inl (by omega))
  refine l2welRoundA_iends c E hb1 hb2 hb3 hd F hpre hi hjdef hR h32 hl0 hmem (TB := 60)
    (by unfold l2welRoundTime; omega) ?_
  intro σa ra hM
  obtain ⟨hRa,a33,a40,a32,aG,aG1,lG,lG1,rsub,afr,alists⟩ := hM
  have hma : ∀ z < c.G, σa.mem z = μ0 z := fun z hz => by
    rw [afr z (Or.inl hz) (Or.inl (by omega)),hmem z hz]
  refine (l2welRoundB_iends c (a0 := μ0 (c.src+4*j)) (a1 := μ0 (c.src+4*j+1)) hRa a33 a40
    (hma _ (by omega)) (hma _ (by omega)) (rsub (hl0 (F.srcL j hjt).1)) (rsub (hl0 (F.srcL j hjt).2))
    aG aG1 lG lG1 (by omega) (by omega)
    (le_trans (by exact_mod_cast (show c.accF c.w j+c.nrF j*c.ncF j+6+l2weBits c.w (c.depF j)+
      l2weSpan (c.depF j) ≤ c.P0+(c.D.map (l2weBlk c.w)).sum by omega)) hwT)
    (le_trans (by exact_mod_cast (show c.reqPtr j+2*(c.nrF j*c.ncF j) ≤ lim.space by omega)) hsw)
    hsw le_rfl).mono le_rfl ?_
  rintro σb rb ⟨hRb,b32,bseg,bfr,bsub,bspan⟩
  refine ⟨by rw [b32,a32],?_⟩
  have ht1 : c.t-(i+1) = j := by omega
  unfold L2welInv
  rw [ht1]
  obtain ⟨hRg',b28,b31⟩ := hRb
  refine ⟨hRg',by rw [b28,hre],by rw [b31,hbd]; push_cast; ring,hl0.trans (rsub.trans bsub),?_,?_⟩
  · intro z hz1 hz2
    have e1 : c.L+2*((c.D.drop j).map l2weCnt).sum = c.reqPtr j+2*(c.nrF j*c.ncF j) := hre.symm
    rw [e1] at hz1
    rw [bfr z (by omega),afr z (by omega) (by omega)]
    exact hfr z (by have : c.reqPtr j = c.L+2*((c.D.drop (j+1)).map l2weCnt).sum := rfl; omega) hz2
  · intro j' hj' hj't
    rcases Nat.eq_or_lt_of_le hj' with rfl|hlt
    · have hc := c.cnt_eq j hj't
      refine ⟨?_,bspan,?_,?_,?_⟩
      · intro q hq
        rw [bseg q (by simpa using hq)]
        simp only [List.length_cons,List.length_nil] at hq
        match q,hq with
        | 0,_ => rfl
        | 1,_ => rfl
        | 2,_ => rfl
        | 3,_ => simp only [List.getElem_cons_succ,List.getElem_cons_zero]; rw [hoff]
      · rw [hc]; intro q h0 h1
        have := (alists q.toNat (by omega)).2.2.1
        rw [show ((c.reqPtr j : ℕ) : ℤ)+q = ((c.reqPtr j+q.toNat : ℕ) : ℤ) by push_cast; omega]
        exact bsub this
      · rw [hc]; intro q h0 h1
        have := (alists q.toNat (by omega)).2.2.2
        rw [show ((c.offPtr j : ℕ) : ℤ)+q = ((c.reqPtr j+c.nrF j*c.ncF j+q.toNat : ℕ) : ℤ) by
          rw [hoff]; push_cast; omega]
        exact bsub this
      · rw [hc]; intro e he
        obtain ⟨v1,v2,-,-⟩ := alists e he
        refine ⟨by rw [bfr _ (by omega)]; exact v1,?_⟩
        rw [hoff,bfr _ (by omega)]; exact v2
    · obtain ⟨s1,s2,s3,s4,s5⟩ := hjobs j' (by omega) hj't
      have hlt' := c.reqPtr_lt hlt hj't
      have hc := c.cnt_eq j' hj't
      have hoff' := c.offPtr_eq j' hj't
      have hrg' := c.reqPtr_ge j'
      refine ⟨?_,fun q h0 h1 => bsub (rsub (s2 q h0 h1)),fun q h0 h1 => bsub (rsub (s3 q h0 h1)),
        fun q h0 h1 => bsub (rsub (s4 q h0 h1)),?_⟩
      · intro q hq
        have hq4 : q < 4 := by simpa using hq
        rw [bfr _ (by omega),afr _ (by omega) (by omega)]
        exact s1 q hq
      · intro e he
        rw [hc] at he
        obtain ⟨v1,v2⟩ := s5 e (by rw [hc]; exact he)
        refine ⟨?_,?_⟩
        · rw [bfr _ (by omega),afr _ (by omega) (by omega)]; exact v1
        · rw [bfr _ (by omega),afr _ (by omega) (by omega)]; exact v2

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit lists: the walk over the jobs

`l2welWalk_iends_done`: the `for 32 < t` loop of `l2welRound_iends_done`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

theorem l2welWalk_iends_done : stub_pi% @l2welWalk_iends.stmt := by
  intro lim P d b Mm kk c E μ0 live0 hb1 hb2 hb3 hd F hpre σ r hI
  have hts := c.t_le_sigma
  have hsp := F.hsp
  have hL := c.L_eq
  have hsw := F.sw
  refine IEnds.forVar (fun j σ r => L2welInv c c.w μ0 live0 (c.offF c.w E) (c.reqF c.w E) j σ r) c.t
    (fun j => l2welRoundTime c (c.t-1-j)) (hI.upd32 0) ?_ (fun σ r h h' => h') ?_
    (le_trans (by exact_mod_cast (show c.t ≤ lim.space by omega)) hsw) ?_
  · intro j σ r hj h32 hJ
    refine (l2welRound_iends_done c E hb1 hb2 hb3 hd F hpre hj h32 hJ).mono le_rfl ?_
    rintro σ' r' ⟨e32,hJ'⟩
    exact ⟨e32,hJ'.upd32 _⟩
  · rintro j σ r hj h32 ⟨hR,-⟩
    exact ⟨trivial,by simp [Expr.val,hR.2.2.2.2.2.2.2.1],trivial⟩
  · have e := Finset.sum_range_reflect (fun j => l2welRoundTime c j+8) c.t
    simp only [Expr.cost] at e ⊢
    unfold l2welWalkTime
    rw [← e]
    have : ∀ j ∈ Finset.range c.t, 1+l2welRoundTime c (c.t-1-j)+7 = l2welRoundTime c (c.t-1-j)+8 :=
      fun j _ => by omega
    rw [Finset.sum_congr rfl this]

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit lists: the record

`l2welRec_iends_done`: the eight stores of the record `[r'+8, pr, bt, lay, B, lt, src'', w]` at
`r' = L+2σ`, then `0 := r'`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

set_option maxHeartbeats 4000000 in
/-- `l2welRec_iends` without the (unused) bound on `w`. -/
theorem l2welRec_iends' {lim : Limits} {P : Program} {d : ℕ} {Mm kk : ℕ} (c : L2welCfg Mm kk)
    {σ : State} {r : Set ℤ} {bt B lt : ℤ} (hR : c.Regs σ) (h28 : σ.loc 28 = ((c.L+2*c.sigma : ℕ) : ℤ))
    (m2 : σ.mem (c.r+2) = bt) (m4 : σ.mem (c.r+4) = B) (m5 : σ.mem (c.r+5) = lt)
    (l2 : ((c.r+2 : ℕ) : ℤ) ∈ r) (l4 : ((c.r+4 : ℕ) : ℤ) ∈ r) (l5 : ((c.r+5 : ℕ) : ℤ) ∈ r)
    (hr : c.r+8 ≤ c.fr) (hfr : c.fr ≤ c.L) (hsp : c.L+2*c.sigma+8 ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) :
    IEnds lim P d l2welRec σ r 100 fun σ' r' =>
      σ'.loc 0 = ((c.L+2*c.sigma : ℕ) : ℤ) ∧
      Seg σ'.mem (c.L+2*c.sigma) [((c.L+2*c.sigma+8 : ℕ) : ℤ),(c.pr : ℤ),bt,(c.lay : ℤ),B,lt,
        (c.src2 : ℤ),(c.w : ℤ)] ∧
      oracleLightDenseSpan r' (c.L+2*c.sigma) 8 ∧
      (∀ z, (z < c.L+2*c.sigma ∨ c.L+2*c.sigma+8 ≤ z) → σ'.mem z = σ.mem z) ∧ r ⊆ r' := by
  obtain ⟨g1,g2,g3,g4,g5,g6,g7,g8,g11,g14,g17,g18,g21,g22,g26,g27,g29,g30⟩ := hR
  have hL := c.L_eq
  have hG : c.G = c.fr+c.copies+1 := rfl
  have hS2 : c.src2 = c.G+4 := rfl
  have W {z : ℕ} (h : z ≤ lim.space) : (z : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h) hsw
  have hb0 : ∃ b0, b0 = c.L+2*c.sigma := ⟨_,rfl⟩
  obtain ⟨b0,hb0⟩ := hb0
  rw [← hb0] at h28 ⊢
  have A (σx : State) (hx : σx.loc = σ.loc) (rx : Set ℤ) (q : ℕ) (hq : q ≤ 8) :
      ESR lim σx rx (v 28 +' k q) ((b0+q : ℕ) : ℤ) :=
    ESR.addN (ESR.var (by rw [hx]; exact h28)) (ESR.const (W (by omega))) (W (by omega))
  have Ld (σx : State) (hx : σx.loc = σ.loc) (rx : Set ℤ) (hrx : r ⊆ rx)
      (hm : ∀ z < b0, σx.mem z = σ.mem z) (q : ℕ) (hq : q < 8) (wv : ℤ) (hw : σ.mem (c.r+q) = wv)
      (hlq : ((c.r+q : ℕ) : ℤ) ∈ r) : ESR lim σx rx (M (v 1 +' k q)) wv :=
    ESR.load (ESR.addN (ESR.var (by rw [hx]; exact g1)) (ESR.const (W (by omega))) (W (by omega)))
      (by omega) (by rw [hm _ (by omega)]; exact hw) (hrx hlq)
  have Vr (σx : State) (hx : σx.loc = σ.loc) (rx : Set ℤ) (y : ℕ) (z : ℤ) (h : σ.loc y = z) :
      ESR lim σx rx (v y) z := ESR.var (by rw [hx]; exact h)
  unfold l2welRec
  -- 0
  refine IEnds.storeG (b := b0) (ESR.var h28) (A σ rfl r 8 le_rfl) (by omega)
    (by simp only [Expr.cost]; omega) fun σ1 a1 a2 a3 => ?_
  have k1 : ∀ z < b0, σ1.mem z = σ.mem z := fun z hz => a3 z (by omega)
  -- 1
  refine IEnds.storeG (b := b0+1) (A σ1 a1 _ 1 (by omega)) (Vr σ1 a1 _ 3 _ g3) (by omega)
    (by simp only [Expr.cost]; omega) fun σ2 b1 b2 b3 => ?_
  have x2 : σ2.loc = σ.loc := b1.trans a1
  have k2 : ∀ z < b0, σ2.mem z = σ.mem z := fun z hz => by rw [b3 z (by omega),k1 z hz]
  -- 2
  refine IEnds.storeG (b := b0+2) (A σ2 x2 _ 2 (by omega))
    (Ld σ2 x2 _ (fun z h => by simp [h]) k2 2 (by omega) bt m2 l2) (by omega)
    (by simp only [Expr.cost]; omega) fun σ3 c1 c2 c3 => ?_
  have x3 : σ3.loc = σ.loc := c1.trans x2
  have k3 : ∀ z < b0, σ3.mem z = σ.mem z := fun z hz => by rw [c3 z (by omega),k2 z hz]
  -- 3
  refine IEnds.storeG (b := b0+3) (A σ3 x3 _ 3 (by omega)) (Vr σ3 x3 _ 4 _ g4) (by omega)
    (by simp only [Expr.cost]; omega) fun σ4 d1 d2 d3 => ?_
  have x4 : σ4.loc = σ.loc := d1.trans x3
  have k4 : ∀ z < b0, σ4.mem z = σ.mem z := fun z hz => by rw [d3 z (by omega),k3 z hz]
  -- 4
  refine IEnds.storeG (b := b0+4) (A σ4 x4 _ 4 (by omega))
    (Ld σ4 x4 _ (fun z h => by simp [h]) k4 4 (by omega) B m4 l4) (by omega)
    (by simp only [Expr.cost]; omega) fun σ5 e1 e2 e3 => ?_
  have x5 : σ5.loc = σ.loc := e1.trans x4
  have k5 : ∀ z < b0, σ5.mem z = σ.mem z := fun z hz => by rw [e3 z (by omega),k4 z hz]
  -- 5
  refine IEnds.storeG (b := b0+5) (A σ5 x5 _ 5 (by omega))
    (Ld σ5 x5 _ (fun z h => by simp [h]) k5 5 (by omega) lt m5 l5) (by omega)
    (by simp only [Expr.cost]; omega) fun σ6 f1 f2 f3 => ?_
  have x6 : σ6.loc = σ.loc := f1.trans x5
  -- 6
  refine IEnds.storeG (b := b0+6) (A σ6 x6 _ 6 (by omega)) (Vr σ6 x6 _ 27 _ g27) (by omega)
    (by simp only [Expr.cost]; omega) fun σ7 h1 h2 h3 => ?_
  have x7 : σ7.loc = σ.loc := h1.trans x6
  -- 7
  refine IEnds.storeG (b := b0+7) (A σ7 x7 _ 7 (by omega)) (Vr σ7 x7 _ 6 _ g6) (by omega)
    (by simp only [Expr.cost]; omega) fun σ8 i1 i2 i3 => ?_
  have x8 : σ8.loc = σ.loc := i1.trans x7
  refine IEnds.l2vsSetL (x := 0) (Vr σ8 x8 _ 28 _ h28) (by simp only [Expr.cost]; omega)
    fun σ9 j1 j2 j3 => ?_
  refine ⟨j1,?_,?_,?_,fun z hz => by simp [hz]⟩
  · intro q hq
    simp only [List.length_cons,List.length_nil] at hq
    rw [j3]
    match q,hq with
    | 0,_ =>
      simp only [List.getElem_cons_zero,Nat.add_zero]
      rw [i3 _ (by omega),h3 _ (by omega),f3 _ (by omega),e3 _ (by omega),d3 _ (by omega),
        c3 _ (by omega),b3 _ (by omega)]; exact a2
    | 1,_ =>
      simp only [List.getElem_cons_succ,List.getElem_cons_zero]
      rw [i3 _ (by omega),h3 _ (by omega),f3 _ (by omega),e3 _ (by omega),d3 _ (by omega),
        c3 _ (by omega)]; exact b2
    | 2,_ =>
      simp only [List.getElem_cons_succ,List.getElem_cons_zero]
      rw [i3 _ (by omega),h3 _ (by omega),f3 _ (by omega),e3 _ (by omega),d3 _ (by omega)]; exact c2
    | 3,_ =>
      simp only [List.getElem_cons_succ,List.getElem_cons_zero]
      rw [i3 _ (by omega),h3 _ (by omega),f3 _ (by omega),e3 _ (by omega)]; exact d2
    | 4,_ =>
      simp only [List.getElem_cons_succ,List.getElem_cons_zero]
      rw [i3 _ (by omega),h3 _ (by omega),f3 _ (by omega)]; exact e2
    | 5,_ =>
      simp only [List.getElem_cons_succ,List.getElem_cons_zero]
      rw [i3 _ (by omega),h3 _ (by omega)]; exact f2
    | 6,_ =>
      simp only [List.getElem_cons_succ,List.getElem_cons_zero]
      rw [i3 _ (by omega)]; exact h2
    | 7,_ =>
      simp only [List.getElem_cons_succ,List.getElem_cons_zero]
      exact i2
  · intro q h0 h8
    have : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (simp only [Set.mem_insert_iff]; push_cast [hb0]; omega)
  · intro z hz
    rw [j3,i3 _ (by omega),h3 _ (by omega),f3 _ (by omega),e3 _ (by omega),d3 _ (by omega),
      c3 _ (by omega),b3 _ (by omega),a3 _ (by omega)]


end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit lists: the body

`l2welBody_iends_done`: the prelude (`l2welPre_iends`), the walk (`l2welWalk_iends_done`) and the
record (`l2welRec_iends'`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- The well-formedness facts only read memory below `fr`. -/
theorem L2welWF.transport {lim : Limits} {Mm k : ℕ} {c : L2welCfg Mm k} {E : L2welData}
    {μ μ' : ℕ → ℤ} {live live' : Set ℤ} (F : L2welWF lim c E μ live)
    (hμ : ∀ z < c.fr, μ' z = μ z) (hl : live ⊆ live') : L2welWF lim c E μ' live' := by
  have htab := F.htab
  have hlen := F.hlen
  refine ⟨fun j hj => ?_,fun j hj q hq => hl (F.rowL j hj q hq),htab,fun j hj => ?_,
    fun j hj => ⟨hl (F.srcL j hj).1,hl (F.srcL j hj).2⟩,F.hsrc,fun j hj a ha => ?_,fun j hj b hb => ?_,
    F.c1lt,fun q hq => ?_,hlen,F.pos,F.runs1,F.sw,F.wO,F.bits,F.wGeo,F.wTop,F.wOff,F.wQ,F.wReq,F.hsp⟩
  · obtain ⟨a0,a1,a2,a3,a4,a5⟩ := F.row j hj
    exact ⟨by rw [hμ _ (by omega)]; exact a0,by rw [hμ _ (by omega)]; exact a1,
      by rw [hμ _ (by omega)]; exact a2,by rw [hμ _ (by omega)]; exact a3,
      by rw [hμ _ (by omega)]; exact a4,by rw [hμ _ (by omega)]; exact a5⟩
  · obtain ⟨g0,g1,g2,g3,g4⟩ := F.grp j hj
    exact ⟨by rw [hμ _ (by omega)]; exact g0,by rw [hμ _ (by omega)]; exact g1,hl g2,hl g3,g4⟩
  · obtain ⟨a0,a1,a2⟩ := F.rows j hj a ha
    exact ⟨by rw [hμ _ a2]; exact a0,hl a1,a2⟩
  · obtain ⟨b0,b1,b2,b3,b4,b5,b6⟩ := F.cols j hj b hb
    exact ⟨by rw [hμ _ (by omega)]; exact b0,by rw [hμ _ (by omega)]; exact b1,
      by rw [hμ _ (by omega)]; exact b2,hl b3,hl b4,hl b5,b6⟩
  · obtain ⟨q0,q1⟩ := F.lens q hq
    exact ⟨by rw [hμ _ (by omega)]; exact q0,hl q1⟩

set_option maxHeartbeats 8000000 in
theorem l2welBody_iends_done : stub_pi% @l2welBody_iends.stmt := by
  intro lim P d b σ r Mm kk c E s p lo K hb1 hb2 hb3 hb4 hb5 hd I F hpre l2 l4 l5
  have hr8 := I.hr8
  have hL := c.L_eq
  have hG : c.G = c.fr+c.copies+1 := rfl
  have hS2 : c.src2 = c.G+4 := rfl
  have hsp := F.hsp
  have hsw := F.sw
  have hsrc := F.hsrc
  unfold l2welBody l2welBodyTime
  refine IEnds.seq (l2welPreTime c K) (l2welPre_iends c hb4 hb5 (by omega) I) ?_ (by omega)
  rintro σ1 r1 ⟨hR1,p28,p31,ptab,pfr,psub,plive⟩
  have F1 : L2welWF lim c E σ1.mem r1 := F.transport (fun z hz => pfr z (Or.inl hz)) psub
  have hpre1 : ∀ q < c.copies, σ1.mem (c.fr+q) = E.pre q ∧ ((c.fr+q : ℕ) : ℤ) ∈ r1 :=
    fun q hq => ⟨by rw [ptab q hq.le,hpre q hq.le],plive q hq.le⟩
  have hdl : c.D.drop c.t = [] := List.drop_length
  have hI0 : L2welInv c c.w σ1.mem r1 (c.offF c.w E) (c.reqF c.w E) 0 σ1 r1 := by
    refine ⟨hR1,?_,?_,subset_rfl,fun z _ _ => rfl,fun j hj hjt => absurd hjt (by omega)⟩
    · rw [Nat.sub_zero,hdl]; simpa using p28
    · rw [Nat.sub_zero,hdl]; simpa using p31
  refine IEnds.seq (l2welWalkTime c) (l2welWalk_iends_done c E hb1 hb2 hb3 hd F1 hpre1 hI0) ?_
    (by omega)
  rintro σ2 r2 ⟨hR2,q28,q31,qsub,qfr,qjobs⟩
  rw [Nat.sub_self,List.drop_zero] at q28 qfr
  have k2 : ∀ z < c.fr, σ2.mem z = σ.mem z := fun z hz => by
    rw [qfr z (Or.inl (by omega)) (Or.inl (by omega)),pfr z (Or.inl hz)]
  refine (l2welRec_iends' c (bt := σ.mem (c.r+2)) (B := σ.mem (c.r+4)) (lt := σ.mem (c.r+5)) hR2 q28
    (k2 _ (by omega)) (k2 _ (by omega)) (k2 _ (by omega)) (qsub (psub l2)) (qsub (psub l4))
    (qsub (psub l5)) hr8 (by omega) hsp hsw).mono (by omega) ?_
  rintro σ3 r3 ⟨e0,eseg,espan,efr,esub⟩
  refine ⟨e0,eseg,espan,fun z hz => by rw [efr z (Or.inl (by omega)),k2 z hz],
    psub.trans (qsub.trans esub),fun j hj => ?_⟩
  obtain ⟨s1,s2,s3,s4,s5⟩ := qjobs j (by omega) hj
  have hc := c.cnt_eq j hj
  have hrl := c.reqPtr_le j hj
  have hrg := c.reqPtr_ge j
  have hoff := c.offPtr_eq j hj
  rw [hc] at s3 s4 s5
  refine ⟨?_,fun q h0 h1 => esub (s2 q h0 h1),fun q h0 h1 => esub (s3 q h0 h1),
    fun q h0 h1 => esub (s4 q h0 h1),fun e he => ?_⟩
  · intro q hq
    have hq4 : q < 4 := by simpa using hq
    rw [efr _ (Or.inl (by omega)),s1 q hq,pfr _ (Or.inl (by omega)),pfr _ (Or.inl (by omega))]
  · obtain ⟨v1,v2⟩ := s5 e he
    exact ⟨by rw [efr _ (Or.inl (by omega))]; exact v1,by rw [efr _ (Or.inl (by omega))]; exact v2⟩

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, index stage, pairs: sizes, need and clock
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem l2wpNeed_poly : PolyNeedN l2wpNeed := by
  refine ⟨26,4,fun pars => ?_⟩
  have hN : parN pars+1 ≤ (pars.map (·+1)).prod := oracleParam_le_prod pars 0
  have hU : parU pars+1 ≤ (pars.map (·+1)).prod := oracleParam_le_prod pars 1
  have hP : parP pars+1 ≤ (pars.map (·+1)).prod := oracleParam_le_prod pars 3
  set Q := (pars.map (·+1)).prod with hQ
  have hQ1 : 1 ≤ Q := le_trans (by omega) hN
  have hQ4 : Q ≤ Q^4 := by simpa using Nat.pow_le_pow_right hQ1 (show 1 ≤ 4 by norm_num)
  have hn4 : (parN pars+1)^4 ≤ Q^4 := Nat.pow_le_pow_left hN 4
  have hb : polyBound 26 4 pars = 2^26*Q^4 := by unfold polyBound; rfl
  refine ⟨?_,?_,?_⟩ <;> simp only [l2wpNeed] <;> rw [hb] <;> omega

theorem l2wip_time_le {x : OracleInst} (hp : 0 < x.p) (hn : 0 < x.n) (hs : 1 ≤ x.s)
    (hFit : oracleLightPhysicalTrialFits 4 x.n x.s x.p) :
    l2wpEntryTime x hp ≤ l2wpTime (foldedScratchOracleTask.pars x) := by
  obtain ⟨-,hWM,hMW,-,-,-,-,-⟩ := pcLayout_size x hp hn hs hFit
  have hA : l2wpA x ≤ mid x hp := by
    show Nat.clog 4 x.p ≤ Nat.clog 4 (x.s*x.p)
    exact Nat.clog_mono_right 4 (Nat.le_mul_of_pos_left _ (by omega))
  have hMid : h2Mid (foldedScratchOracleTask.pars x) = mid x hp := rfl
  have hN : parN (foldedScratchOracleTask.pars x) = x.n := rfl
  have hU : parU (foldedScratchOracleTask.pars x) = x.U := rfl
  have hk : outer x hp ≤ pcW x hp := by simp only [pcW]; omega
  have hLP : l2wpLP x hp = pcW x hp+l2wpA x+(Nat.log 2 x.n+1) := rfl
  unfold l2wpEntryTime l2wpTime h2EnvU l2Lg
  rw [hMid,hN,hU]
  set M := mid x hp
  set W := pcW x hp
  set kk := outer x hp
  set LP := l2wpLP x hp
  set L := Nat.log 2 x.n+M+1 with hL
  set u := Nat.log 2 (x.U+1)+1 with hu
  set n := x.n
  have hL1 : 1 ≤ L := by omega
  have hLP' : LP ≤ 12*L := by omega
  have hkL : kk ≤ 11*L := by omega
  have hLL : L ≤ L^2 := by simpa using Nat.pow_le_pow_right hL1 (show 1 ≤ 2 by norm_num)
  have hk2 : (kk+1)^2 ≤ 144*L^2 := by
    calc (kk+1)^2 ≤ (12*L)^2 := Nat.pow_le_pow_left (by omega) 2
      _ = 144*L^2 := by ring
  have hkk : kk*kk ≤ 121*L^2 := by
    calc kk*kk ≤ (11*L)*(11*L) := Nat.mul_le_mul hkL hkL
      _ = 121*L^2 := by ring
  have hPT : l2wpPairTime x.U LP kk+40 ≤ 43*u+2^20*L^2 := by
    unfold l2wpPairTime l2wpDivTime l2wpDecTime l2wpSignsTime l2wpKeysTime l2wpKeyTime
    have e : 4*kk*(200*kk+20+40) = 800*(kk*kk)+240*kk := by ring
    omega
  have hZ1 : n^2*L^2 ≤ (n+1)^2*(L+1)^2 :=
    Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) (Nat.pow_le_pow_left (by omega) 2)
  have hZ2 : n ≤ (n+1)^2*(L+1)^2 := by
    have h1 : n ≤ (n+1)^2 := by nlinarith
    exact h1.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hZ3 : L ≤ (n+1)^2*(L+1)^2 := by
    have h1 : L ≤ (L+1)^2 := by nlinarith
    exact h1.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hA : 2000*(W+LP+10)+n*(n*(l2wpPairTime x.U LP kk+40)+20) ≤
      2000*(W+LP+10)+n*(n*(43*u+2^20*L^2)+20) := by
    have h1 := Nat.mul_le_mul_left n hPT
    have h2 := Nat.mul_le_mul_left n (Nat.add_le_add_right h1 20)
    omega
  have hB : 2000*(W+LP+10)+n*(n*(43*u+2^20*L^2)+20) =
      43*(n^2*u)+2^20*(n^2*L^2)+20*n+2000*(W+LP+10) := by ring
  have hC : (n+1)^2*(L+1)^2 ≤ 2^40*(n+1)^2*(L+1)^2 → True := fun _ => trivial
  clear hC
  generalize hZ : (n+1)^2*(L+1)^2 = Z at hZ1 hZ2 hZ3
  rw [Nat.mul_assoc (2^40),hZ]
  omega

theorem l2wp_time_env : ∃ C N : ℕ, ∀ pars, h2Regular N pars → l2wpTime pars ≤ C*(h2Env pars+1) := by
  obtain ⟨C,N,h⟩ := l2LayEnv_le 2
  refine ⟨43+2^44*C,N+1,fun pars hR => ?_⟩
  have hE := h pars ⟨le_trans (by omega) hR.1,hR.2⟩
  have hU := h2EnvU_le pars
  have hn : 1 ≤ parN pars := by have := hR.1; omega
  have hs : 1 ≤ parS pars := by rw [hR.2.1]; exact (fullFoldWitnessBlock_bounds hn).2.2.1
  have hreq : parN pars*parN pars ≤ l2Req pars := by
    unfold l2Req
    have : 1 ≤ (parN pars+parS pars-1)/parS pars := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    exact Nat.le_mul_of_pos_left _ this
  have hc := lowChannelCount_pos (h2Mid pars)
  have hL1 : 1 ≤ l2Lg pars := by unfold l2Lg; omega
  have h1 : (parN pars+1)^2 ≤ 4*(l2Req pars+1) := by
    have : (parN pars+1)^2 ≤ (2*parN pars)^2 := Nat.pow_le_pow_left (by omega) 2
    have e : (2*parN pars)^2 = 4*(parN pars*parN pars) := by ring
    omega
  have h2 : (l2Lg pars+1)^2 ≤ 4*(l2Lg pars^2*lowChannelCount (h2Mid pars)) := by
    have : (l2Lg pars+1)^2 ≤ (2*l2Lg pars)^2 := Nat.pow_le_pow_left (by omega) 2
    have e : (2*l2Lg pars)^2 = 4*l2Lg pars^2 := by ring
    have : l2Lg pars^2 ≤ l2Lg pars^2*lowChannelCount (h2Mid pars) := Nat.le_mul_of_pos_right _ hc
    omega
  have hkey : (parN pars+1)^2*(l2Lg pars+1)^2 ≤ 16*l2LayEnv 2 pars := by
    calc _ ≤ (4*(l2Req pars+1))*(4*(l2Lg pars^2*lowChannelCount (h2Mid pars))) := Nat.mul_le_mul h1 h2
      _ = 16*l2LayEnv 2 pars := by unfold l2LayEnv; ring
  have e1 : l2wpTime pars = 43*h2EnvU pars+2^40*((parN pars+1)^2*(l2Lg pars+1)^2) := by
    unfold l2wpTime; ring
  have e2 : (43+2^44*C)*(h2Env pars+1) = 43*(h2Env pars+1)+2^44*(C*(h2Env pars+1)) := by ring
  rw [e1,e2]
  omega

set_option maxHeartbeats 1000000 in
/-- The run configuration is within the limits, and its cells within the need. -/
theorem l2wp_ok {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    {source mem : ℕ → ℤ} {live : Set ℤ} {fr₀ fr srt xi d : ℕ}
    (hIn : InputFacts x hp lim source mem live fr₀) (hab : x.ab+x.n*x.n ≤ fr)
    (hsrt : srt+pcB x hp ≤ fr) (hxi : xi+outer x hp*pcW x hp ≤ fr)
    (hOk : (l2wpNeed (foldedScratchOracleTask.pars x)).Ok lim fr d) :
    (l2wpCfgOf x hp fr srt xi).Ok lim ∧
    (l2wpCfgOf x hp fr srt xi).E+(Nat.log 2 (x.U+1)+2) ≤
      fr+(l2wpNeed (foldedScratchOracleTask.pars x)).cells := by
  have hs : 1 ≤ x.s := hIn.pre.2.1
  obtain ⟨hMid,hWM,hMW,-,h2W4,hsp2n,-,-⟩ := pcLayout_size x hp hn hs hIn.guard.2
  obtain ⟨hTiff,-,-⟩ := pcCeil_facts (mid x hp) _ (pcW_eq x hp)
  obtain ⟨mB1,mBW,mmsk,mg⟩ := l2wp_mskFacts x hp
  obtain ⟨hside0,hsidep,hpside,-⟩ := oracleUnitSide_bounds hp
  have hA : l2wpA x ≤ mid x hp := by
    show Nat.clog 4 x.p ≤ Nat.clog 4 (x.s*x.p)
    exact Nat.clog_mono_right 4 (Nat.le_mul_of_pos_left _ (by omega))
  have hsideA : oracleUnitSide x.p = 2^l2wpA x := rfl
  have hw : ((4*x.U+4*x.p+16 : ℕ) : ℤ) ≤ lim.word := hOk.word
  have hc : fr+(2^24*(x.n+1)^4+x.U+2) ≤ lim.space := hOk.cells
  have hcl : (l2wpNeed (foldedScratchOracleTask.pars x)).cells = 2^24*(x.n+1)^4+x.U+2 := rfl
  have hWT := (hTiff (pcW x hp)).not.mp (lt_irrefl _)
  have hWk : pcW x hp = mid x hp+outer x hp := rfl
  have hLP : l2wpLP x hp = pcW x hp+l2wpA x+(Nat.log 2 x.n+1) := rfl
  have hlogn : Nat.log 2 x.n < x.n := Nat.log_lt_self 2 hn.ne'
  have hlogU : Nat.log 2 (x.U+1) ≤ x.U := by
    have := Nat.log_lt_self 2 (show x.U+1 ≠ 0 by omega); omega
  have hn2 : x.n ≤ 2^(Nat.log 2 x.n+1) := (Nat.lt_pow_succ_log_self (by norm_num) _).le
  have hn2' : 2^(Nat.log 2 x.n+1) ≤ 2*x.n := by
    rw [pow_succ]; have := Nat.pow_log_le_self 2 hn.ne'; omega
  -- the cells
  have hE : (l2wpCfgOf x hp fr srt xi).E =
      fr+(pcW x hp+l2wpA x+(Nat.log 2 x.n+1))+9*outer x hp+3*pcW x hp+
        x.n*x.n*(4+4*outer x hp)+6 := by
    simp only [L2wpCfg.E,L2wpCfg.rc,L2wpCfg.pt,L2wpCfg.CB,L2wpCfg.MB,L2wpCfg.B2,L2wpCfg.A2,
      L2wpCfg.A1,L2wpCfg.S,l2wpCfgOf,l2wpGeoOf,hLP]
    ring
  have hm1 : 1 ≤ x.n+1 := by omega
  have hk4 : outer x hp ≤ 4*(x.n+1) := by omega
  have hcube : x.n*x.n*(4+4*outer x hp) ≤ 20*(x.n+1)^4 := by
    have h1 : x.n*x.n*(4+4*outer x hp) ≤ (x.n+1)*(x.n+1)*(4+4*(4*(x.n+1))) :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    have h2 : (x.n+1)*(x.n+1)*(4+4*(4*(x.n+1))) = 4*(x.n+1)^2+16*(x.n+1)^3 := by ring
    have p2 : (x.n+1)^2 ≤ (x.n+1)^4 := Nat.pow_le_pow_right hm1 (by norm_num)
    have p3 : (x.n+1)^3 ≤ (x.n+1)^4 := Nat.pow_le_pow_right hm1 (by norm_num)
    omega
  have p1 : x.n+1 ≤ (x.n+1)^4 := by simpa using Nat.pow_le_pow_right hm1 (show 1 ≤ 4 by norm_num)
  have hcells : (l2wpCfgOf x hp fr srt xi).E+(Nat.log 2 (x.U+1)+2) ≤
      fr+(2^24*(x.n+1)^4+x.U+2) := by
    rw [hE]; omega
  refine ⟨?_,by rw [hcl]; exact hcells⟩
  -- the words
  have hN2 : 2 ≤ 2*x.n := by omega
  have hNw : (((2*x.n)^132 : ℕ) : ℤ) ≤ lim.word := by have := hIn.word; push_cast; exact this
  have hpow {u v : ℕ} (h : u ≤ v) : (2*x.n)^u ≤ (2*x.n)^v := Nat.pow_le_pow_right (by omega) h
  have hsN : oracleUnitSide x.p ≤ 2*x.n := by
    have : x.p ≤ x.s*x.p := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have h4k : 4^outer x hp ≤ (2*x.n)^8 := by
    calc 4^outer x hp ≤ 4^pcW x hp := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = (2^pcW x hp)^2 := by rw [← pow_mul,show 4 = 2^2 by rfl,← pow_mul,Nat.mul_comm]
      _ ≤ ((2*x.n)^4)^2 := Nat.pow_le_pow_left h2W4 2
      _ = (2*x.n)^8 := by rw [← pow_mul]
  have hwidth : pcB x hp*4^outer x hp ≤ (2*x.n)^12 := by
    calc pcB x hp*4^outer x hp ≤ (2*x.n)^4*(2*x.n)^8 := Nat.mul_le_mul (mBW.trans h2W4) h4k
      _ = (2*x.n)^12 := by rw [← pow_add]
  have h2LP : 2^l2wpLP x hp ≤ (2*x.n)^6 := by
    rw [hLP,pow_add 2 (pcW x hp+l2wpA x) (Nat.log 2 x.n+1),pow_add 2 (pcW x hp) (l2wpA x),← hsideA]
    calc 2^pcW x hp*oracleUnitSide x.p*2^(Nat.log 2 x.n+1) ≤ (2*x.n)^4*(2*x.n)*(2*x.n) :=
          Nat.mul_le_mul (Nat.mul_le_mul h2W4 hsN) hn2'
      _ = (2*x.n)^6 := by ring
  have hN1 : 2*x.n ≤ (2*x.n)^12 := by simpa using hpow (show 1 ≤ 12 by norm_num)
  have hDiv : (pcB x hp*4^outer x hp+oracleUnitSide x.p)*2^l2wpLP x hp ≤ (2*x.n)^132 := by
    have h1 : pcB x hp*4^outer x hp+oracleUnitSide x.p ≤ (2*x.n)^12*(2*x.n) := by
      have : (2*x.n)^12+(2*x.n)^12 ≤ (2*x.n)^12*(2*x.n) := by
        rw [← Nat.mul_two]; exact Nat.mul_le_mul_left _ hN2
      omega
    calc (pcB x hp*4^outer x hp+oracleUnitSide x.p)*2^l2wpLP x hp ≤ ((2*x.n)^12*(2*x.n))*(2*x.n)^6 :=
          Nat.mul_le_mul h1 h2LP
      _ = (2*x.n)^19 := by ring
      _ ≤ (2*x.n)^132 := hpow (by norm_num)
  have hKey : 4^(2*outer x hp) ≤ (2*x.n)^132 := by
    calc 4^(2*outer x hp) = (4^outer x hp)^2 := by rw [pow_mul']
      _ ≤ ((2*x.n)^8)^2 := Nat.pow_le_pow_left h4k 2
      _ = (2*x.n)^16 := by rw [← pow_mul]
      _ ≤ (2*x.n)^132 := hpow (by norm_num)
  have hBig : 2^16 ≤ (2*x.n)^132 :=
    (Nat.pow_le_pow_left hN2 16).trans (hpow (by norm_num))
  have hK4 : 4^outer x hp = 2^outer x hp*2^outer x hp := by
    rw [← mul_pow]; norm_num
  have hroom : (l2wpCfgOf x hp fr srt xi).E+(Nat.log 2 (x.U+1)+2) ≤ lim.space := by omega
  refine ⟨hIn.space,hroom,?_,?_,?_,?_,?_,hside0,hpside,rfl,hK4,rfl,mB1,hn,?_,mBW,?_,?_,
    hsrt,hxi,hab,mmsk,mg,?_⟩
  · have : ((2^16 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hBig) hNw
    simpa using this
  · exact le_trans (by exact_mod_cast hDiv) hNw
  · exact le_trans (by exact_mod_cast hKey) hNw
  · push_cast at hw; exact hw
  · show 1 ≤ x.p; omega
  · show x.n*oracleUnitSide x.p ≤ 2^l2wpLP x hp
    rw [hLP,pow_add 2 (pcW x hp+l2wpA x) (Nat.log 2 x.n+1),pow_add 2 (pcW x hp) (l2wpA x),← hsideA]
    have h1 : 1 ≤ 2^pcW x hp := Nat.one_le_two_pow
    rw [Nat.mul_comm x.n]
    exact Nat.mul_le_mul (Nat.le_mul_of_pos_left _ h1) hn2
  · show outer x hp ≤ pcW x hp; omega
  · show pcW x hp ≤ l2wpLP x hp; omega
  · show l2Win x hp ≤ outer x hp
    simp only [l2Win]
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
# L2 writer, index stage, pairs: the entry, the sizes and the clock
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

set_option maxHeartbeats 8000000 in
/-- The entry body. -/
theorem l2wp_entry_iends {ps : PlanStage} {base : ℕ} {P : Program}
    (hInst : Installed P base (l2wipLib base)) {lim : Limits} {d : ℕ} {x : OracleInst} [NeZero x.p]
    {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {gh : L2Ghost}
    {mem : ℕ → ℤ} {live : Set ℤ} {r fr srt xi : ℕ}
    (hLaid : L2LaidAt ps lim x hp source plan gh mem live gh.lay) (hlay : gh.lay+11 ≤ r)
    (hRec : Seg mem r [(fr : ℤ),(srt : ℤ),(xi : ℤ),(gh.lay : ℤ),(pcB x hp : ℤ)])
    (hRecL : oracleLightDenseSpan live r 5) (hrfr : r+5 ≤ fr)
    (hS : L2WSortedAt x hp mem live srt r) (hG : L2WGammaAt x hp mem live xi r)
    (hOk : (l2wpNeed (foldedScratchOracleTask.pars x)).Ok lim fr d) :
    IEnds lim P d (l2wipEntry base) ⟨frame [0,(r : ℤ),(fr : ℤ)],mem⟩ live (l2wpEntryTime x hp)
      (fun σ' r' =>
        σ'.loc 0 = ((l2wpCfgOf x hp fr srt xi).rc : ℤ) ∧ (∀ z < fr, σ'.mem z = mem z) ∧
        live ⊆ r' ∧
        Seg σ'.mem (l2wpCfgOf x hp fr srt xi).rc
          [((l2wpCfgOf x hp fr srt xi).E : ℤ),(srt : ℤ),(xi : ℤ),(gh.lay : ℤ),(pcB x hp : ℤ),
            ((l2wpCfgOf x hp fr srt xi).pt : ℤ)] ∧
        oracleLightDenseSpan r' (l2wpCfgOf x hp fr srt xi).rc 6 ∧
        (∀ q < x.n*x.n, (l2wpCfgOf x hp fr srt xi).RowOk σ'.mem q (l2wpRes x source q)) ∧
        ∀ t < x.n*x.n*(l2wpCfgOf x hp fr srt xi).S,
          (((l2wpCfgOf x hp fr srt xi).pt+t : ℕ) : ℤ) ∈ r') := by
  obtain ⟨hIn,hCtx,hCtxL,hStopLay,hLayL,hdr,ragged,lengths,-,-,-,h10,-⟩ := hLaid
  obtain ⟨hF,-,-,hFree⟩ := hIn
  have hTri := hF.pre.1
  have hs1 : 1 ≤ x.s := hF.pre.2.1
  have hFit := hF.guard.2
  have hab0 := hTri.belowAB
  simp only [freeBase,descBase,powersBase,loBase] at hFree
  -- the pass context
  have cx : ∀ i (hi : i < 14), mem (gh.stop+i) = (passContext x hp gh.fr₀ gh.stop)[i]'(by
      simpa [passContext,slabArgVals,foldedScratchOracleTask] using hi) := fun i hi => hCtx i _
  have c0 : mem gh.stop = (x.n : ℤ) := by
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using cx 0 (by norm_num)
  have c2 : mem (gh.stop+2) = (x.ab : ℤ) := by
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using cx 2 (by norm_num)
  have c5 : mem (gh.stop+5) = (x.s : ℤ) := by
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using cx 5 (by norm_num)
  have c6 : mem (gh.stop+6) = (x.p : ℤ) := by
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using cx 6 (by norm_num)
  have lc : ∀ i < 14, ((gh.stop+i : ℕ) : ℤ) ∈ live := fun i hi => by
    have := hCtxL i (by positivity) (by exact_mod_cast hi); push_cast; exact this
  have l10 : ((gh.lay+10 : ℕ) : ℤ) ∈ live := by
    have := hLayL 10 (by norm_num) (by norm_num); push_cast; exact this
  -- the record
  have m1 : mem (r+1) = (srt : ℤ) := by simpa using hRec 1 (by simp)
  have m2 : mem (r+2) = (xi : ℤ) := by simpa using hRec 2 (by simp)
  have m3 : mem (r+3) = (gh.lay : ℤ) := by simpa using hRec 3 (by simp)
  have m4 : mem (r+4) = (pcB x hp : ℤ) := by simpa using hRec 4 (by simp)
  have lr : ∀ i < 5, ((r+i : ℕ) : ℤ) ∈ live := fun i hi => by
    have := hRecL i (by positivity) (by exact_mod_cast hi); push_cast; exact this
  obtain ⟨sl,sv,stop',sspan⟩ := hS
  obtain ⟨gv,gtop,gspan⟩ := hG
  have hab : x.ab+x.n*x.n ≤ fr := by omega
  obtain ⟨ok,hcells⟩ := l2wp_ok (srt := srt) (xi := xi) hn hF hab (by omega) (by omega) hOk
  have hdep := hOk.depth
  have hcl := hOk.cells
  simp only [l2wpNeed] at hdep
  have hroom := ok.room
  have hsp := ok.sp
  have hw : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hsp
  have hwN : (((2*x.n)^132 : ℕ) : ℤ) ≤ lim.word := by push_cast; exact hF.word
  set c := l2wpCfgOf x hp fr srt xi with hc
  have hpw : c.pw = fr := rfl
  have hA1 : c.A1 = c.pw+c.LP := rfl
  have hE6 : c.E = c.rc+6 := rfl
  have hrc : c.rc = c.pt+c.G.n*c.G.n*c.S := rfl
  have hptA : c.A1 ≤ c.pt := by
    simp only [L2wpCfg.pt,L2wpCfg.CB,L2wpCfg.MB,L2wpCfg.B2,L2wpCfg.A2]; omega
  have hWc : c.G.W = pcW x hp := rfl
  have hLc : c.LP = l2wpLP x hp := rfl
  have hnc : c.G.n = x.n := rfl
  have hnnc : c.G.n*c.G.n = x.n*x.n := rfl
  have hBc : c.Bc = pcB x hp := rfl
  have hcab : c.ab = x.ab := rfl
  have hcsrt : c.srt = srt := rfl
  have hcxi : c.xi = xi := rfl
  have hkWc : c.G.k*c.G.W = outer x hp*pcW x hp := rfl
  have hn1 := ok.n1
  have hwP : ((2^c.LP : ℕ) : ℤ) ≤ lim.word := by
    refine le_trans ?_ ok.wDiv
    have h1 := ok.side1
    exact_mod_cast Nat.le_mul_of_pos_left _ (by omega)
  -- the clock
  have hloop : l2wpLoopTime c ≤ c.G.n*(c.G.n*(l2wpPairTime c.U c.LP c.G.k+40)+20) := by
    unfold l2wpLoopTime; linarith only [hn1, Nat.zero_le (c.G.n*c.G.n)]
  have hTe : l2wpEntryTime x hp = 2000*(pcW x hp+l2wpLP x hp+10)+
      c.G.n*(c.G.n*(l2wpPairTime c.U c.LP c.G.k+40)+20) := rfl
  rw [hTe]
  unfold l2wipEntry
  have R0 : L2wpRegsAt (l2wpRegs c r gh.lay gh.stop x.s (mid x hp) (l2wpA x) (Nat.log 2 x.n+1)) 3
      (frame [0,(r : ℤ),(fr : ℤ)]) := by
    intro y h1 h2; interval_cases y <;> rfl
  refine l2wp_pre_loads (c := c) (σ := ⟨frame [0,(r : ℤ),(fr : ℤ)],mem⟩) R0 m1 m2 m3 m4 h10 c0 c2 c5 c6
    (lr 1 (by norm_num)) (lr 2 (by norm_num)) (lr 3 (by norm_num)) (lr 4 (by norm_num)) l10
    (by simpa using lc 0 (by norm_num)) (lc 2 (by norm_num)) (lc 5 (by norm_num))
    (lc 6 (by norm_num)) (by omega) (by omega) (by omega) hw (by omega) fun σ1 R1 n1 => ?_
  refine l2wp_pre_calls hInst (by omega) hn hs1 hFit ok hwN R1 (by omega) fun σ2 r2 R2 n2 s2 => ?_
  refine l2wp_pre_arith (c := c) R2 rfl (by omega) hw (by omega) fun σ3 R3 n3 => ?_
  refine l2wp_powers (c := c) R3 rfl rfl (by omega) hsp hwP (by omega) fun σ4 r4 R4 hpw4 hf4 s4 => ?_
  have e4 : ∀ y < fr, σ4.mem y = mem y := fun y hy => by
    rw [hf4 y (Or.inl hy),n3,n2,n1]
  have hM : c.Mem σ4.mem r4 := by
    refine ⟨fun t ht => ⟨by rw [e4 _ (by omega)]; exact sv t ht,s4 (s2 ?_)⟩,
      fun i hi j hj => ?_,hpw4,fun q hq => s4 (s2 (hF.input_live ⟨by positivity,?_⟩))⟩
    · have := sspan t (by positivity) (by exact_mod_cast ht); push_cast; exact this
    · have hij : i*c.G.W+j < c.G.k*c.G.W := by
        have := Nat.mul_le_mul_right c.G.W (show i+1 ≤ c.G.k by omega)
        rw [Nat.succ_mul] at this; omega
      refine ⟨?_,s4 (s2 ?_)⟩
      · rw [e4 _ (by omega)]
        have := gv ⟨i,hi⟩ ⟨j,hj⟩
        simp only at this
        rw [show c.xi+i*c.G.W+j = xi+i*pcW x hp+j from rfl,this]
        show _ = (((if h : i < outer x hp ∧ j < pcW x hp then ((pcΓ x hp).2 ⟨i,h.1⟩ ⟨j,h.2⟩).val
          else 0 : ℕ)) : ℤ)
        rw [dif_pos ⟨hi,hj⟩]
      · have := gspan (i*c.G.W+j) (by positivity) (by exact_mod_cast hij)
        push_cast at this ⊢; rw [add_assoc]; exact this
    · have : x.ab+q < gh.fr₀ := by omega
      exact_mod_cast this
  have hV : ∀ q < c.G.n*c.G.n, |σ4.mem (c.ab+q)| ≤ (c.U : ℤ) := by
    intro q hq
    have hl : q < x.AB.length := by rw [hTri.lenAB]; exact hq
    rw [hcab,e4 _ (by omega),hF.kept _ (by simp only [loBase]; omega),hTri.segAB q hl]
    exact hTri.leAB _ (List.getElem_mem hl)
  refine l2wp_pairs (c := c) hInst (by omega) ok R4 hM hV (by omega)
    fun σ5 r5 R5 hf5 s5 hrows hlv => ?_
  refine (l2wp_emit (c := c) R5 (by omega) hsp).mono (by omega) ?_
  rintro σ6 r6 ⟨a6,f6,s6,seg6,sp6⟩
  have hrow : ∀ q < c.G.n*c.G.n, ∀ t < c.S, c.row q+t < c.rc := fun q hq t ht => by
    have := c.row_lt hq ht; simpa [L2wpCfg.row,hrc] using this
  refine ⟨a6,fun z hz => by rw [f6 z (by omega),hf5 z (by omega),e4 z hz],
    fun z hz => s6 (s5 (s4 (s2 hz))),seg6,sp6,fun q hq => ?_,fun t ht => ?_⟩
  · have := (hrows q hq).frame (μ' := σ6.mem) fun t ht => f6 _ (hrow q hq t ht)
    have hq' : x.ab+q < loBase x gh.fr₀ := by simp only [loBase]; omega
    rwa [hcab,e4 _ (by omega),hF.kept _ hq'] at this
  · have hS0 : 0 < c.S := by simp only [L2wpCfg.S]; omega
    have hq : t/c.S < c.G.n*c.G.n := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact ht)
    have := s6 (hlv (t/c.S) hq (t%c.S) (Nat.mod_lt _ hS0))
    rwa [show c.row (t/c.S)+t%c.S = c.pt+t by
      simp only [L2wpCfg.row]; rw [Nat.add_assoc,Nat.mul_comm,Nat.div_add_mod]] at this

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true
namespace APSPResearch
open Light ThreeSumApsp APSP.PriceCertificate




end APSPResearch

end
