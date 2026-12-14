import Submission.M128
import Submission.M37
import Submission.M4
import Submission.M6
import Submission.M64
import Submission.M70
import Submission.M71
import Submission.M72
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
# L2 writer, index stage, pairs: the keys, the side decoder and one pair
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem l2wp_bnat (j : ℕ) (hj : j < 2) : ((if decide (j = 1) then 1 else 0 : ℕ) : ℤ) = j ∧
    (if decide (j = 1) then 1 else 0 : ℤ) = j := by
  interval_cases j <;> simp

theorem l2wp_tau_eq (kk j5 j6 j7 : ℕ) (h5 : j5 < 2) (h6 : j6 < 2) :
    l2wTau kk (decide (j5 = 1)) (decide (j6 = 1)) j7 = j7+kk*(j6+2*j5) := by
  interval_cases j5 <;> interval_cases j6 <;> simp [l2wTau]

theorem l2wp_tau_lt (kk : ℕ) (sd opp : Bool) (st : ℕ) (h : st < kk) :
    l2wTau kk sd opp st < 4*kk := by
  cases sd <;> cases opp <;> simp [l2wTau] <;> omega

theorem l2wp_tau_inj (kk : ℕ) (sd opp sd' opp' : Bool) (st st' : ℕ) (h : st < kk) (h' : st' < kk)
    (he : l2wTau kk sd opp st = l2wTau kk sd' opp' st') : sd = sd' ∧ opp = opp' ∧ st = st' := by
  cases sd <;> cases opp <;> cases sd' <;> cases opp' <;> simp [l2wTau] at he ⊢ <;> omega

/-- Frames of the decoder writes. -/
theorem L2wpCfg.out_of {c : L2wpCfg} {sd : Bool} {rw y dst L : ℕ} (h : ¬ c.DecW sd rw y)
    (hreg : dst ≤ y → y < dst+L → c.DecW sd rw y) : Outside dst L y := by
  unfold Outside; by_contra hc; push_neg at hc; exact h (hreg hc.1 hc.2)

theorem L2wpCfg.decW_A (c : L2wpCfg) (sd : Bool) (rw y : ℕ) (h1 : c.A1+c.sk sd ≤ y)
    (h2 : y < c.A1+c.sk sd+c.G.k) : c.DecW sd rw y := Or.inr (Or.inr (Or.inl ⟨h1,h2⟩))

theorem L2wpCfg.decW_A' (c : L2wpCfg) (sd : Bool) (rw y : ℕ)
    (h1 : c.A1+(if sd then c.G.k else 2*c.G.k) ≤ y)
    (h2 : y < c.A1+(if sd then c.G.k else 2*c.G.k)+c.G.k) : c.DecW sd rw y := by
  cases sd
  · simp only [Bool.false_eq_true,if_false] at h1 h2
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,h1,by omega⟩)))
  · exact c.decW_A true rw y (by simpa [L2wpCfg.sk] using h1) (by simpa [L2wpCfg.sk] using h2)

theorem L2wpCfg.decW_B (c : L2wpCfg) (sd : Bool) (rw y : ℕ) (h1 : c.B2+c.sk sd ≤ y)
    (h2 : y < c.B2+c.sk sd+c.G.k) : c.DecW sd rw y :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1,h2⟩))))

theorem L2wpCfg.decW_M (c : L2wpCfg) (sd : Bool) (rw y : ℕ) (h1 : c.MB+c.sW sd ≤ y)
    (h2 : y < c.MB+c.sW sd+c.G.W) : c.DecW sd rw y :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1,h2⟩)))))

theorem L2wpCfg.decW_C (c : L2wpCfg) (sd : Bool) (rw y : ℕ) (h1 : c.CB+c.sk sd ≤ y)
    (h2 : y < c.CB+c.sk sd+c.G.k) : c.DecW sd rw y :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1,h2⟩)))))

/-- The read memory survives writes at or above `A1`. -/
theorem L2wpCfg.Mem.mono {lim : Limits} {c : L2wpCfg} (ok : c.Ok lim) {μ μ' : ℕ → ℤ}
    {r r' : Set ℤ} (h : c.Mem μ r) (hμ : ∀ y < c.A1, μ' y = μ y) (hr : r ⊆ r') : c.Mem μ' r' := by
  obtain ⟨e1,-⟩ := c.lay
  have h1 := ok.srt
  have h2 := ok.xi
  refine ⟨fun t ht => ⟨by rw [hμ _ (by omega)]; exact (h.1 t ht).1,hr (h.1 t ht).2⟩,
    fun i hi j hj => ⟨?_,hr (h.2.1 i hi j hj).2⟩,
    fun b hb => ⟨by rw [hμ _ (by omega)]; exact (h.2.2.1 b hb).1,hr (h.2.2.1 b hb).2⟩,
    fun q hq => hr (h.2.2.2 q hq)⟩
  have : (i+1)*c.G.W ≤ c.G.k*c.G.W := Nat.mul_le_mul_right _ hi
  rw [Nat.add_mul,Nat.one_mul] at this
  rw [hμ _ (by omega)]; exact (h.2.1 i hi j hj).1

theorem L2wpGeo.cols_getD_lt (G : L2wpGeo) (m t : ℕ) (ht : t < (G.cols m).length) :
    (G.cols m).getD t 0 < G.W := by
  rw [List.getD_eq_getElem _ _ ht]
  have := List.getElem_mem ht
  simp only [L2wpGeo.cols,List.mem_filter,List.mem_reverse,List.mem_range] at this
  exact this.1

theorem L2wpCfg.decW_false (c : L2wpCfg) (rw y : ℕ) : c.DecW false rw y ↔
    (y = rw ∨ y = rw+2 ∨ (c.A1 ≤ y ∧ y < c.A1+c.G.k) ∨ (c.A1+2*c.G.k ≤ y ∧ y < c.A1+3*c.G.k) ∨
      (c.B2 ≤ y ∧ y < c.B2+c.G.k) ∨ (c.MB ≤ y ∧ y < c.MB+c.G.W) ∨
      (c.CB ≤ y ∧ y < c.CB+c.G.k)) := by
  simp [L2wpCfg.DecW,L2wpCfg.sk,L2wpCfg.sW,l2wpSn]

theorem L2wpCfg.decW_true (c : L2wpCfg) (rw y : ℕ) : c.DecW true rw y ↔
    (y = rw+1 ∨ y = rw+3 ∨ (c.A1+c.G.k ≤ y ∧ y < c.A1+2*c.G.k) ∨
      (c.B2+c.G.k ≤ y ∧ y < c.B2+2*c.G.k) ∨ (c.MB+c.G.W ≤ y ∧ y < c.MB+2*c.G.W) ∨
      (c.CB+c.G.k ≤ y ∧ y < c.CB+2*c.G.k)) := by
  simp only [L2wpCfg.DecW,L2wpCfg.sk,L2wpCfg.sW,l2wpSn,if_true,Bool.true_eq_false,false_and,
    false_or]
  omega

theorem L2wpCfg.sgnW_false (c : L2wpCfg) (y : ℕ) : c.SgnW false y ↔
    ((c.A2 ≤ y ∧ y < c.A2+c.G.k) ∨ (c.A2+2*c.G.k ≤ y ∧ y < c.A2+3*c.G.k)) := by
  simp [L2wpCfg.SgnW,L2wpCfg.sk]

theorem L2wpCfg.sgnW_true (c : L2wpCfg) (y : ℕ) : c.SgnW true y ↔
    (c.A2+c.G.k ≤ y ∧ y < c.A2+2*c.G.k) := by
  simp only [L2wpCfg.SgnW,L2wpCfg.sk,if_true,Bool.true_eq_false,false_and,or_false]
  omega

/-- Time side conditions of the decoder and pair procedures. -/
macro "dt" : tactic => `(tactic| (simp only [Expr.cost,Cond.cost,List.map_cons,List.map_nil,
  List.sum_cons,List.sum_nil,l2wpDecTime,l2wpDivTime,l2wpBitsTime,l2wpColsTime,l2wpSignsTime,
  l2wpKeysTime,l2wpPairTime,emodTime] at *; omega))

macro "dtp" : tactic => `(tactic| (simp only [Expr.cost,Cond.cost,List.map_cons,List.map_nil,
  List.sum_cons,List.sum_nil,l2wpDecTime,l2wpDivTime,l2wpBitsTime,l2wpColsTime,l2wpSignsTime,
  l2wpKeysTime,l2wpPairTime,emodTime]; omega))

macro "dtg" : tactic => `(tactic| (simp only [Expr.cost,Cond.cost,List.map_cons,List.map_nil,
  List.sum_cons,List.sum_nil,l2wpDecTime]; omega))

section Procs

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 2000000 in
/-- (part) The `4k` key codes of row `q`. -/
theorem l2wp_keys_imeets {b : ℕ} (hP : P[b+11]? = some (l2wpKeysBody b))
    (hK : P[b+10]? = some l2wpKeyBody) (hd : d < lim.depth) (c : L2wpCfg) (ok : c.Ok lim)
    {μ : ℕ → ℤ} {r : Set ℤ} {q : ℕ} (hq : q < c.G.n*c.G.n) (F S : Bool → ℕ → ℕ)
    (hF : ∀ sd t, t < 2*c.G.k → μ (c.A1+c.sk sd+t) = (F sd t : ℤ) ∧ F sd t ≤ 1 ∧
      ((c.A1+c.sk sd+t : ℕ) : ℤ) ∈ r)
    (hS : ∀ sd t, t < 2*c.G.k → μ (c.A2+c.sk sd+t) = (S sd t : ℤ) ∧ S sd t ≤ 1 ∧
      ((c.A2+c.sk sd+t : ℕ) : ℤ) ∈ r) :
    IMeets lim P (b+11) d [(c.A1 : ℤ),(c.A2 : ℤ),(c.G.k : ℤ),(c.G.Win : ℤ),((c.row q+4 : ℕ) : ℤ)]
      μ r (l2wpKeysTime c.G.k) (fun _ μ' r' =>
        (∀ (sd opp : Bool) (st : ℕ), st < c.G.k →
          μ' (c.row q+4+l2wTau c.G.k sd opp st) = (l2wpKeyOf (F sd) (S sd) c.G.k c.G.Win opp st : ℤ)) ∧
        (∀ y, Outside (c.row q+4) (4*c.G.k) y → μ' y = μ y) ∧ r ⊆ r' ∧
        ∀ t < 4*c.G.k, ((c.row q+4+t : ℕ) : ℤ) ∈ r') := by
  refine IMeets.of_body hP ?_
  obtain ⟨e1,e2,e3,e4,e5,e6,e7,e8,e9⟩ := c.lay
  have hroom := ok.room
  have hpt : c.pt ≤ c.rc := by omega
  have hrowS : c.row q+c.S ≤ c.rc := by
    have : (q+1)*c.S ≤ c.G.n*c.G.n*c.S := Nat.mul_le_mul_right _ hq
    simp only [L2wpCfg.row]; first | omega_lite | nlinarith
  set kk := c.G.k with hkk
  set base := c.row q+4 with hbase
  have hbA : c.A2+3*kk ≤ base := by simp only [hbase,L2wpCfg.row]; omega
  have hbs : base+4*kk ≤ lim.space := by omega
  have hsps : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => by
    have : ((z : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hz
    have := ok.sp; omega
  have hbig := ok.big
  have hwk : ∀ z : ℕ, z ≤ 4 → (z : ℤ) ≤ lim.word := fun z hz => by
    have : (z : ℤ) ≤ 4 := by exact_mod_cast hz
    omega
  set W : ℕ → (ℕ → ℤ) → Set ℤ → Prop := fun N μ' r' =>
    (∀ (sd opp : Bool) (st : ℕ), st < kk → l2wTau kk sd opp st < N →
      μ' (base+l2wTau kk sd opp st) = (l2wpKeyOf (F sd) (S sd) kk c.G.Win opp st : ℤ)) ∧
    (∀ y, Outside base (4*kk) y → μ' y = μ y) ∧ r ⊆ r' ∧ ∀ t < N, t < 4*kk →
      ((base+t : ℕ) : ℤ) ∈ r' with hW
  set σ0 : State := ⟨frame [(c.A1 : ℤ),(c.A2 : ℤ),(kk : ℤ),(c.G.Win : ℤ),((base : ℕ) : ℤ)],μ⟩
    with hσ0
  have f0 : σ0.loc 0 = c.A1 := by simp [hσ0,frame]
  have f1 : σ0.loc 1 = c.A2 := by simp [hσ0,frame]
  have f2 : σ0.loc 2 = kk := by simp [hσ0,frame]
  have f3 : σ0.loc 3 = c.G.Win := by simp [hσ0,frame]
  have f4 : σ0.loc 4 = base := by simp [hσ0,frame]
  obtain ⟨Tin,hTin⟩ : ∃ T, T = kk*(l2wpKeyTime kk+30)+6 := ⟨_,rfl⟩
  obtain ⟨Tmid,hTmid⟩ : ∃ T, T = 2*Tin+22 := ⟨_,rfl⟩
  have hKT : 4*Tin+90+2 ≤ l2wpKeysTime kk := by
    subst hTin; simp only [l2wpKeysTime]; first | omega_lite | nlinarith
  unfold l2wpKeysBody
  refine IEnds.thenI (4*Tin+90)
    (IEnds.for (i := 5) (hi := k 2) (b := Tmid)
    (n := 2) (Q := fun σ' r' => W (4*kk) σ'.mem r')
    (fun j5 σ' r' => (∀ y < 5, σ'.loc y = σ0.loc y) ∧ W (kk*(2*j5)) σ'.mem r') ?_ ?_ ?_ ?_
    (hwk 2 (by omega)) (by simp only [Expr.cost]; omega)) (by omega) ?_
  · refine ⟨fun y hy => ?_,fun sd opp st hst h => by omega,fun y _ => rfl,subset_rfl,
      fun t ht => by omega⟩
    simp only [Function.update_apply,show y ≠ 5 by omega,ite_false]
  · rintro j5 σ5 r5 hj5 hc5 ⟨hy5,hW5⟩
    refine IEnds.for (i := 6) (hi := k 2) (b := Tin) (n := 2)
      (fun j6 σ' r' => (∀ y < 5, σ'.loc y = σ0.loc y) ∧ σ'.loc 5 = j5 ∧
        W (kk*(j6+2*j5)) σ'.mem r') ?_ ?_ ?_ ?_ (hwk 2 (by omega))
      (by simp only [Expr.cost]; omega)
    · refine ⟨fun y hy => ?_,?_,?_⟩
      · simp only [Function.update_apply,show y ≠ 6 by omega,ite_false]; exact hy5 y hy
      · simp only [Function.update_apply,show (5 : ℕ) ≠ 6 by omega,ite_false]; exact hc5
      · simpa using hW5
    · rintro j6 σ6 r6 hj6 hc6 ⟨hy6,h65,hW6⟩
      refine IEnds.for (i := 7) (hi := v 2) (b := l2wpKeyTime kk+22) (n := kk)
        (fun j7 σ' r' => (∀ y < 5, σ'.loc y = σ0.loc y) ∧ σ'.loc 5 = j5 ∧ σ'.loc 6 = j6 ∧
          W (j7+kk*(j6+2*j5)) σ'.mem r') ?_ ?_ ?_ ?_ (hsps kk (by omega))
        (by subst hTin; simp only [Expr.cost]; first | omega_lite | nlinarith)
      · refine ⟨fun y hy => ?_,?_,?_,?_⟩
        · simp only [Function.update_apply,show y ≠ 7 by omega,ite_false]; exact hy6 y hy
        · simp only [Function.update_apply,show (5 : ℕ) ≠ 7 by omega,ite_false]; exact h65
        · simp only [Function.update_apply,show (6 : ℕ) ≠ 7 by omega,ite_false]; exact hc6
        · simpa using hW6
      · rintro j7 σ7 r7 hj7 hc7 ⟨hy7,h75,h76,hW7,hout7,hsub7,hlive7⟩
        set sd := decide (j5 = 1) with hsd
        set opp := decide (j6 = 1) with hopp
        obtain ⟨b5,b5'⟩ := l2wp_bnat j5 hj5
        obtain ⟨b6,b6'⟩ := l2wp_bnat j6 hj6
        have hsk : c.sk sd = j5*kk := by
          simp only [L2wpCfg.sk,hsd,hkk]; interval_cases j5 <;> simp
        have hj5k : j5*kk ≤ kk := by interval_cases j5 <;> simp
        have htau := l2wp_tau_eq kk j5 j6 j7 hj5 hj6
        have htlt : j7+kk*(j6+2*j5) < 4*kk := by
          rw [← htau]; exact l2wp_tau_lt kk _ _ j7 hj7
        have hFk : ∀ t < 2*kk, σ7.mem (c.A1+(if sd then kk else 0)+t) = (F sd t : ℤ) ∧
            F sd t ≤ 1 ∧ ((c.A1+(if sd then kk else 0)+t : ℕ) : ℤ) ∈ r7 := fun t ht => by
          have := hF sd t ht
          have hsk' : (if sd then kk else 0) = c.sk sd := rfl
          rw [hsk'] at ⊢
          refine ⟨?_,this.2.1,hsub7 this.2.2⟩
          rw [hout7 _ (by unfold Outside; rw [hsk]; left; omega)]
          exact this.1
        have hSk : ∀ t < 2*kk, σ7.mem (c.A2+(if sd then kk else 0)+t) = (S sd t : ℤ) ∧
            S sd t ≤ 1 ∧ ((c.A2+(if sd then kk else 0)+t : ℕ) : ℤ) ∈ r7 := fun t ht => by
          have := hS sd t ht
          have hsk' : (if sd then kk else 0) = c.sk sd := rfl
          rw [hsk'] at ⊢
          refine ⟨?_,this.2.1,hsub7 this.2.2⟩
          rw [hout7 _ (by unfold Outside; rw [hsk]; left; omega)]
          exact this.1
        have hkey := l2wp_key_imeets (d := d+1) (A1 := c.A1) (A2 := c.A2) (kk := kk)
          (Win := c.G.Win) (st := j7) hK sd opp (F sd) (S sd) hFk hSk hj7
          ⟨by omega,by omega⟩ ok.sp (μ := σ7.mem) (r := r7) ok.wKey (by omega)
        have l0 : σ7.loc 0 = c.A1 := by rw [hy7 0 (by omega),f0]
        have l1 : σ7.loc 1 = c.A2 := by rw [hy7 1 (by omega),f1]
        have l2 : σ7.loc 2 = kk := by rw [hy7 2 (by omega),f2]
        have l3 : σ7.loc 3 = c.G.Win := by rw [hy7 3 (by omega),f3]
        have l4 : σ7.loc 4 = base := by rw [hy7 4 (by omega),f4]
        refine IEnds.callI hkey (.cons (IPR.var l0) (.cons (IPR.var l1) (.cons (IPR.var l2)
          (.cons (IPR.var l3) (.cons (IPR.var (by rw [h75,b5'])) (.cons (IPR.var (by rw [h76,b6']))
          (.cons (IPR.var hc7) .nil))))))) hd (by simp [Expr.cost] <;> omega)
          fun ret μ' r' ⟨hret,hμ,hr⟩ σa a8 oa na => ?_
        subst μ' r'
        have eA : IPR lim σa r7 (v 4 +' v 7 +' v 2 *' (v 6 +' k 2 *' v 5))
            ((base+j7+kk*(j6+2*j5) : ℕ) : ℤ) :=
          IPR.addN (IPR.addN (IPR.var (by rw [oa 4 (by omega),l4]))
            (IPR.var (by rw [oa 7 (by omega),hc7])) (hsps _ (by omega)))
            (IPR.mulN (IPR.var (by rw [oa 2 (by omega),l2])) (IPR.addN (IPR.var (by rw [oa 6 (by omega),h76]))
              (IPR.mulN (IPR.const (n := 2) (hwk 2 (by omega))) (IPR.var (by rw [oa 5 (by omega),h75]))
                (hwk _ (by omega))) (hwk _ (by omega))) (hsps _ (by first | omega_lite | nlinarith)))
            (hsps _ (by omega))
        refine IEnds.storeLP eA (IPR.var a8) (by omega) (by simp [Expr.cost] <;> omega)
          fun σb ob mb1 mb2 => ?_
        refine ⟨by rw [ob,oa 7 (by omega),hc7],fun y hy => ?_,?_,?_,
          fun sd' opp' st' hst' hlt => ?_,fun y hy => ?_,
          hsub7.trans (Set.subset_insert _ _),fun t ht ht' => ?_⟩
        · simp only [Function.update_apply,show y ≠ 7 by omega,ite_false,ob]
          rw [oa y (by omega),hy7 y hy]
        · simp only [Function.update_apply,show (5 : ℕ) ≠ 7 by omega,ite_false,ob]
          rw [oa 5 (by omega),h75]
        · simp only [Function.update_apply,show (6 : ℕ) ≠ 7 by omega,ite_false,ob]
          rw [oa 6 (by omega),h76]
        · by_cases he : l2wTau kk sd' opp' st' = j7+kk*(j6+2*j5)
          · rw [← htau] at he
            obtain ⟨q1,q2,q3⟩ := l2wp_tau_inj kk _ _ _ _ _ _ hst' hj7 he
            rw [q1,q2,q3,htau,show base+(j7+kk*(j6+2*j5)) = base+j7+kk*(j6+2*j5) by omega,mb1,hret]
          · rw [mb2 _ (by omega),hμ]
            exact hW7 sd' opp' st' hst' (by omega)
        · rw [mb2 _ (by unfold Outside at hy; omega),hμ]; exact hout7 y hy
        · by_cases he : t = j7+kk*(j6+2*j5)
          · subst he
            rw [show base+(j7+kk*(j6+2*j5)) = base+j7+kk*(j6+2*j5) by omega]
            exact Set.mem_insert _ _
          · exact Set.mem_insert_of_mem _ (hlive7 t (by omega) ht')
      · rintro σ' r' - ⟨hy,h5,h6,hW'⟩
        refine ⟨h6,fun y hy' => ?_,?_,?_⟩
        · simp only [Function.update_apply,show y ≠ 6 by omega,ite_false]; exact hy y hy'
        · simp only [Function.update_apply,show (5 : ℕ) ≠ 6 by omega,ite_false]; exact h5
        · rw [show kk*((j6+1)+2*j5) = kk+kk*(j6+2*j5) by ring]; exact hW'
      · rintro j7 σ' r' - - ⟨hy,-⟩
        exact ⟨trivial,by simp [Expr.val,hy 2 (by omega),f2],trivial⟩
    · rintro σ' r' - ⟨hy,h5,hW'⟩
      refine ⟨h5,fun y hy' => ?_,?_⟩
      · simp only [Function.update_apply,show y ≠ 5 by omega,ite_false]; exact hy y hy'
      · rw [show kk*(2*(j5+1)) = kk*(2+2*j5) by ring]; exact hW'
    · rintro j6 σ' r' - - -
      exact ⟨hwk 2 (by omega),by simp [Expr.val],trivial⟩
  · rintro σ' r' - ⟨-,hW'⟩
    rw [show 4*kk = kk*(2*2) by ring]; exact hW'
  · rintro j5 σ' r' - - -
    exact ⟨hwk 2 (by omega),by simp [Expr.val],trivial⟩
  · rintro σ' r' ⟨hw1,hw2,hw3,hw4⟩
    refine IEnds.setLP (IPR.const (n := 0) (hwk 0 (by omega))) (by simp only [Expr.cost]; omega)
      fun σx _ _ nx => ⟨fun sd opp st hst => ?_,fun y hy => by
        rw [nx]; exact hw2 y hy,hw3,fun t ht => hw4 t ht ht⟩
    rw [nx]; exact hw1 sd opp st hst (l2wp_tau_lt kk sd opp st hst)

set_option maxHeartbeats 4000000 in
/-- (part) The decoder of side `sd` at position `z`. -/
theorem l2wp_dec_imeets {b : ℕ} (hInst : Installed P b (l2wipLib b)) (hd : d < lim.depth)
    (c : L2wpCfg) (ok : c.Ok lim) {μ : ℕ → ℤ} {r : Set ℤ} (hM : c.Mem μ r) (sd : Bool) {z q : ℕ}
    (hz : z < c.G.n*c.G.side) (hq : q < c.G.n*c.G.n) :
    IMeets lim P (b+12) d (c.decVals sd z (c.row q)) μ r (l2wpDecTime c.LP) (fun _ μ' r' =>
      μ' (c.row q+l2wpSn sd) = (c.G.band z : ℤ) ∧ μ' (c.row q+2+l2wpSn sd) = (c.G.mask z : ℤ) ∧
      (∀ j < c.G.k, μ' (c.A1+c.sk sd+j) = (l2wpBit (c.G.w1 z) j : ℤ) ∧
        (sd = false → μ' (c.A1+2*c.G.k+j) = (l2wpBit (c.G.w1 z) j : ℤ))) ∧
      (∀ j < c.G.k, μ' (c.B2+c.sk sd+j) = (l2wpBit (c.G.w2 z) j : ℤ)) ∧
      (∀ j < c.G.W, μ' (c.MB+c.sW sd+j) = (l2wpBit (c.G.mask z) j : ℤ)) ∧
      (∀ t < c.G.k, μ' (c.CB+c.sk sd+t) = ((c.G.cols (c.G.mask z)).getD t 0 : ℤ)) ∧
      (∀ y, ¬ c.DecW sd (c.row q) y → μ' y = μ y) ∧ r ⊆ r' ∧
      ∀ y, c.DecW sd (c.row q) y → (y : ℤ) ∈ r') := by
  obtain ⟨-,-,-,-,-,-,hDiv,hBits,hCols,-,-,-,hDec,-⟩ := l2wipLib_get hInst
  refine IMeets.of_body hDec ?_
  obtain ⟨e1,e2,e3,e4,e5,e6,e7,e8,e9⟩ := c.lay
  have hroom := ok.room
  have hsk := c.sk_le sd
  have hsW := c.sW_le sd
  have hK2 := ok.K2
  have hK4 := ok.K4
  have hwd := ok.width
  have hBc1 := ok.Bc1
  have hkW := ok.kW
  have hWL := ok.WL
  have hsp := ok.sp
  have hbig := ok.big
  set kk := c.G.k with hkk
  set WW := c.G.W with hWW
  set wd := c.G.width with hwdd
  set K4 := c.G.K4 with hK4d
  set K2 := c.G.K2 with hK2d
  set LP := c.LP with hLPd
  set pw := c.pw with hpwd
  set rw := c.row q with hrw
  have hrowS : rw+c.S ≤ c.rc := by
    have : (q+1)*c.S ≤ c.G.n*c.G.n*c.S := Nat.mul_le_mul_right _ hq
    rw [Nat.add_mul,Nat.one_mul] at this
    simp only [hrw,L2wpCfg.row]; omega
  have hptrw : c.pt ≤ rw := by simp only [hrw,L2wpCfg.row]; omega
  have hsn : l2wpSn sd ≤ 1 := by cases sd <;> simp [l2wpSn]
  have hK2p : 1 ≤ K2 := by rw [hK2]; exact Nat.one_le_two_pow
  have hK4p : 1 ≤ K4 := by rw [hK4]; exact Nat.mul_pos hK2p hK2p
  have hK2K4 : K2 ≤ K4 := by rw [hK4]; exact Nat.le_mul_of_pos_right _ hK2p
  have hK4wd : K4 ≤ wd := by rw [hwd]; exact Nat.le_mul_of_pos_left _ hBc1
  have h2LP : 1 ≤ 2^LP := Nat.one_le_two_pow
  have hzLP : z < 2^LP := lt_of_lt_of_le hz ok.nside
  have hwdW : ((wd*2^LP : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) ok.wDiv
  have hwdL : ∀ y : ℕ, y ≤ wd*2^LP → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hwdW
  have hLPwd : 2^LP ≤ wd*2^LP := Nat.le_mul_of_pos_left _ (by omega)
  have hsps : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy => by
    have : ((y : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hy
    omega
  have hkLP : 2^kk ≤ 2^LP := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hWLP : 2^WW ≤ 2^LP := Nat.pow_le_pow_right (by norm_num) (by omega)
  -- the values
  set x1 := z/wd with hx1
  set m1 := z%wd with hm1d
  set rk := m1/K4 with hrkd
  set m2 := m1%K4 with hm2d
  set w1v := m2/K2 with hw1d
  set w2v := m2%K2 with hw2d
  have hm1 : m1 < wd := Nat.mod_lt _ (by omega)
  have hrk : rk < c.Bc := Nat.div_lt_of_lt_mul (by rw [hwd] at hm1; linarith [Nat.mul_comm c.Bc K4])
  have hm2 : m2 < K4 := Nat.mod_lt _ (by omega)
  have hw1 : w1v < K2 := Nat.div_lt_of_lt_mul (by rw [hK4] at hm2; exact hm2)
  have hw2 : w2v < K2 := Nat.mod_lt _ (by omega)
  obtain ⟨hmk,hmkl⟩ := ok.msk rk hrk
  set mk := c.G.msk rk with hmkd
  have hBcW : c.Bc*K4 ≤ K4*2^LP := by
    have := ok.BcW; rw [← hWW] at this; rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  have hK2L : K2*2^LP ≤ K4*2^LP := Nat.mul_le_mul_right _ hK2K4
  have hK4L : K4*2^LP ≤ wd*2^LP := Nat.mul_le_mul_right _ hK4wd
  have hK2k : K2 = 2^kk := hK2
  -- the powers stay
  have hpwk : ∀ (μ' : ℕ → ℤ) (r' : Set ℤ), (∀ y < c.A1, μ' y = μ y) → r ⊆ r' →
      ∀ b < LP, μ' (pw+b) = ((2^b : ℕ) : ℤ) ∧ ((pw+b : ℕ) : ℤ) ∈ r' := fun μ' r' h1 h2 b hb =>
    ⟨by rw [h1 _ (by omega)]; exact (hM.2.2.1 b hb).1,h2 (hM.2.2.1 b hb).2⟩
  have hDecW : ∀ y, c.DecW sd rw y → c.A1 ≤ y := fun y hy => by
    simp only [L2wpCfg.DecW] at hy; omega
  -- the frame
  set σ0 : State := ⟨frame (c.decVals sd z rw),μ⟩ with hσ0
  have fr : ∀ i : ℕ, σ0.loc i = (c.decVals sd z rw).getD i 0 := fun i => rfl
  have f0 : σ0.loc 0 = z := rfl
  have f1 : σ0.loc 1 = wd := rfl
  have f2 : σ0.loc 2 = K4 := rfl
  have f3 : σ0.loc 3 = K2 := rfl
  have f4 : σ0.loc 4 = pw := rfl
  have f5 : σ0.loc 5 = LP := rfl
  have f6 : σ0.loc 6 = c.srt := rfl
  have f7 : σ0.loc 7 = WW := rfl
  have f8 : σ0.loc 8 = kk := rfl
  have f9 : σ0.loc 9 = ((c.A1+c.sk sd : ℕ) : ℤ) := rfl
  have f10 : σ0.loc 10 = ((c.A1+(if sd then kk else 2*kk) : ℕ) : ℤ) := rfl
  have f11 : σ0.loc 11 = ((c.B2+c.sk sd : ℕ) : ℤ) := rfl
  have f12 : σ0.loc 12 = ((c.MB+c.sW sd : ℕ) : ℤ) := rfl
  have f13 : σ0.loc 13 = ((c.CB+c.sk sd : ℕ) : ℤ) := rfl
  have f14 : σ0.loc 14 = ((rw+l2wpSn sd : ℕ) : ℤ) := rfl
  have f15 : σ0.loc 15 = ((rw+2+l2wpSn sd : ℕ) : ℤ) := rfl
  have hD2 : c.A1+kk ≤ c.A1+(if sd then kk else 2*kk) ∧
      c.A1+(if sd then kk else 2*kk) ≤ c.A1+2*kk := by split <;> omega
  unfold l2wpDecBody
  -- band
  refine IEnds.callI (l2wp_div_imeets (d := d+1) hDiv (a := z) (m := wd) (pw := pw) (L := LP)
    (by omega) (by omega) (hM.2.2.1) (by omega) hsp hwdW)
    (.cons (IPR.var f0) (.cons (IPR.var f1) (.cons (IPR.var f4) (.cons (IPR.var f5) .nil)))) hd
    (by dt) fun ret μ' r' ⟨hret,hμ,hr⟩ σ1 a1 o1 n1 => ?_
  rw [hμ] at n1; subst r'
  have l1 : ∀ y < 16, σ1.loc y = σ0.loc y := fun y hy => o1 y (by omega)
  have a1' : σ1.loc 16 = x1 := by rw [a1,hret]
  refine IEnds.setI (IPR.eq (IPR.subN (IPR.var (by rw [l1 0 (by omega),f0]))
    (IPR.mulN (IPR.var (by rw [l1 1 (by omega),f1])) (IPR.var a1')
      (hwdL _ (le_trans (Nat.mul_div_le z wd) (by omega))))
    (Nat.mul_div_le z wd) (hwdL _ (by omega))) (show ((z-wd*(z/wd) : ℕ) : ℤ) = (m1 : ℤ) by
      rw [hm1d,Nat.mod_def])) (by dt) fun σ2 a2 o2 n2 => ?_
  have l2 : ∀ y < 16, σ2.loc y = σ0.loc y := fun y hy => by rw [o2 y (by omega),l1 y hy]
  -- rank
  refine IEnds.callI (l2wp_div_imeets (d := d+1) hDiv (a := m1) (m := K4) (pw := pw) (L := LP)
    (by omega) (by rw [hwd] at hm1; omega) (by rw [n2,n1]; exact hM.2.2.1) (by omega) hsp
    (hwdL _ hK4L))
    (.cons (IPR.var a2) (.cons (IPR.var (by rw [l2 2 (by omega),f2])) (.cons
      (IPR.var (by rw [l2 4 (by omega),f4])) (.cons (IPR.var (by rw [l2 5 (by omega),f5])) .nil))))
    hd (by dt) fun ret μ' r' ⟨hret,hμ,hr⟩ σ3 a3 o3 n3 => ?_
  rw [hμ] at n3; subst r'
  have l3 : ∀ y < 16, σ3.loc y = σ0.loc y := fun y hy => by rw [o3 y (by omega),l2 y hy]
  have a3' : σ3.loc 18 = rk := by rw [a3,hret]
  have a2' : σ3.loc 17 = m1 := by rw [o3 17 (by omega),a2]
  refine IEnds.setI (IPR.eq (IPR.subN (IPR.var a2')
    (IPR.mulN (IPR.var (by rw [l3 2 (by omega),f2])) (IPR.var a3')
      (hwdL _ (le_trans (Nat.mul_div_le m1 K4) (by omega))))
    (Nat.mul_div_le m1 K4) (hwdL _ (by omega))) (show ((m1-K4*(m1/K4) : ℕ) : ℤ) = (m2 : ℤ) by
      rw [hm2d,Nat.mod_def])) (by dt) fun σ4 a4 o4 n4 => ?_
  have l4 : ∀ y < 16, σ4.loc y = σ0.loc y := fun y hy => by rw [o4 y (by omega),l3 y hy]
  -- first and second labels
  refine IEnds.callI (l2wp_div_imeets (d := d+1) hDiv (a := m2) (m := K2) (pw := pw) (L := LP)
    (by omega) (by
      have : K4 ≤ K2*2^LP := by rw [hK4]; exact Nat.mul_le_mul_left _ (by rw [hK2k]; exact hkLP)
      omega) (by rw [n4,n3,n2,n1]; exact hM.2.2.1) (by omega) hsp
    (hwdL _ (le_trans hK2L hK4L)))
    (.cons (IPR.var a4) (.cons (IPR.var (by rw [l4 3 (by omega),f3])) (.cons
      (IPR.var (by rw [l4 4 (by omega),f4])) (.cons (IPR.var (by rw [l4 5 (by omega),f5])) .nil))))
    hd (by dt) fun ret μ' r' ⟨hret,hμ,hr⟩ σ5 a5 o5 n5 => ?_
  rw [hμ] at n5; subst r'
  have l5 : ∀ y < 16, σ5.loc y = σ0.loc y := fun y hy => by rw [o5 y (by omega),l4 y hy]
  have a5' : σ5.loc 20 = w1v := by rw [a5,hret]
  have a4' : σ5.loc 19 = m2 := by rw [o5 19 (by omega),a4]
  refine IEnds.setI (IPR.eq (IPR.subN (IPR.var a4')
    (IPR.mulN (IPR.var (by rw [l5 3 (by omega),f3])) (IPR.var a5')
      (hwdL _ (le_trans (Nat.mul_div_le m2 K2) (by omega))))
    (Nat.mul_div_le m2 K2) (hwdL _ (by omega))) (show ((m2-K2*(m2/K2) : ℕ) : ℤ) = (w2v : ℤ) by
      rw [hw2d,Nat.mod_def])) (by dt) fun σ6 a6 o6 n6 => ?_
  have l6 : ∀ y < 16, σ6.loc y = σ0.loc y := fun y hy => by rw [o6 y (by omega),l5 y hy]
  have hmem6 : σ6.mem = μ := by rw [n6,n5,n4,n3,n2,n1]
  -- the mask
  have hsrt := hM.1 rk hrk
  refine IEnds.setI (IPR.load (w := ((mk : ℕ) : ℤ)) (IPR.addN (IPR.var (by rw [l6 6 (by omega),f6]))
    (IPR.var (by rw [o6 18 (by omega),o5 18 (by omega),o4 18 (by omega),a3']))
    (hsps _ (by have := ok.srt; omega))) (by have := ok.srt; omega)
    (by rw [hmem6]; exact hsrt.1) hsrt.2) (by dt) fun σ7 a7 o7 n7 => ?_
  have l7 : ∀ y < 16, σ7.loc y = σ0.loc y := fun y hy => by rw [o7 y (by omega),l6 y hy]
  have hmem7 : σ7.mem = μ := by rw [n7,hmem6]
  -- the two words
  refine IEnds.storeI (b := rw+l2wpSn sd) (IPR.var (by rw [l7 14 (by omega),f14]))
    (IPR.var (by rw [o7 16 (by omega),o6 16 (by omega),o5 16 (by omega),o4 16 (by omega),
      o3 16 (by omega),o2 16 (by omega),a1']))
    (by omega) (by dt) fun σ8 o8 m8 k8 => ?_
  have g20 : σ7.loc 20 = w1v := by rw [o7 20 (by omega),o6 20 (by omega),a5']
  have g21 : σ7.loc 21 = w2v := by rw [o7 21 (by omega),a6]
  have g22 : σ7.loc 22 = mk := a7
  have hsk2 : c.sk sd+kk ≤ 2*kk := by omega
  refine IEnds.storeI (b := rw+2+l2wpSn sd) (IPR.var (by rw [o8,l7 15 (by omega),f15]))
    (IPR.var (by rw [o8,g22])) (by omega) (by dt) fun σ9 o9 m9 k9 => ?_
  set r9 := insert ((rw+2+l2wpSn sd : ℕ) : ℤ) (insert ((rw+l2wpSn sd : ℕ) : ℤ) r) with hr9
  have hsub9 : r ⊆ r9 := (Set.subset_insert _ _).trans (Set.subset_insert _ _)
  have F9 : ∀ y, ¬ c.DecW sd rw y → σ9.mem y = μ y := fun y hy => by
    simp only [L2wpCfg.DecW,not_or] at hy
    rw [k9 _ hy.2.1,k8 _ hy.1,hmem7]
  have L9 : ∀ y, σ9.loc y = σ7.loc y := fun y => by rw [o9,o8]
  have hw2k : ((2^kk : ℕ) : ℤ) ≤ lim.word := hwdL _ (by omega)
  have hw2W : ((2^WW : ℕ) : ℤ) ≤ lim.word := hwdL _ (by omega)
  have hpwF : ∀ (μ' : ℕ → ℤ) (r' : Set ℤ), (∀ y, ¬ c.DecW sd rw y → μ' y = μ y) → r ⊆ r' →
      ∀ b < LP, μ' (pw+b) = ((2^b : ℕ) : ℤ) ∧ ((pw+b : ℕ) : ℤ) ∈ r' := fun μ' r' h1 h2 =>
    hpwk μ' r' (fun y hy => h1 y (fun h => by have := hDecW y h; omega)) h2
  -- first labels
  refine IEnds.callI (l2wp_bits_imeets (d := d+1) hBits (val := w1v) (L := kk) (pw := pw)
    (dst := c.A1+c.sk sd) (by rw [← hK2k]; exact hw1)
    (fun b hb => hpwF _ _ F9 hsub9 b (by omega)) (by omega) (by omega) (by omega) hsp hw2k)
    (.cons (IPR.var (by rw [L9,g20])) (.cons (IPR.var (by rw [L9,l7 8 (by omega),f8]))
      (.cons (IPR.var (by rw [L9,l7 4 (by omega),f4]))
      (.cons (IPR.var (by rw [L9,l7 9 (by omega),f9])) .nil)))) hd (by dt)
    fun ret μa ra ⟨va,fa,sa,la⟩ σa aa oa na => ?_
  have Fa : ∀ y, ¬ c.DecW sd rw y → μa y = μ y := fun y hy => by
    rw [fa y (L2wpCfg.out_of hy (c.decW_A sd rw y))]; exact F9 y hy
  have La : ∀ y, y ≠ 23 → σa.loc y = σ7.loc y := fun y hy => by rw [oa y hy,L9]
  -- first labels, copy
  refine IEnds.callI (l2wp_bits_imeets (d := d+1) hBits (val := w1v) (L := kk) (pw := pw)
    (dst := c.A1+(if sd then kk else 2*kk)) (by rw [← hK2k]; exact hw1)
    (fun b hb => by rw [na]; exact hpwF _ _ Fa (hsub9.trans sa) b (by omega)) (by omega)
    (by omega) (by omega) hsp hw2k)
    (.cons (IPR.var (by rw [La 20 (by omega),g20]))
      (.cons (IPR.var (by rw [La 8 (by omega),l7 8 (by omega),f8]))
      (.cons (IPR.var (by rw [La 4 (by omega),l7 4 (by omega),f4]))
      (.cons (IPR.var (by rw [La 10 (by omega),l7 10 (by omega),f10])) .nil)))) hd (by dt)
    fun ret μb rb ⟨vb,fb,sb,lb⟩ σb ab ob nb => ?_
  rw [na] at fb
  have Fb : ∀ y, ¬ c.DecW sd rw y → μb y = μ y := fun y hy => by
    rw [fb y (L2wpCfg.out_of hy (c.decW_A' sd rw y))]
    exact Fa y hy
  have Lb : ∀ y, y ≠ 23 → σb.loc y = σ7.loc y := fun y hy => by rw [ob y hy,La y hy]
  -- second labels
  refine IEnds.callI (l2wp_bits_imeets (d := d+1) hBits (val := w2v) (L := kk) (pw := pw)
    (dst := c.B2+c.sk sd) (by rw [← hK2k]; exact hw2)
    (fun b hb => by rw [nb]; exact hpwF _ _ Fb ((hsub9.trans sa).trans sb) b (by omega))
    (by omega) (by omega) (by omega) hsp hw2k)
    (.cons (IPR.var (by rw [Lb 21 (by omega),g21]))
      (.cons (IPR.var (by rw [Lb 8 (by omega),l7 8 (by omega),f8]))
      (.cons (IPR.var (by rw [Lb 4 (by omega),l7 4 (by omega),f4]))
      (.cons (IPR.var (by rw [Lb 11 (by omega),l7 11 (by omega),f11])) .nil)))) hd (by dt)
    fun ret μc rc ⟨vc,fc,sc,lc⟩ σc ac oc nc => ?_
  rw [nb] at fc
  have Fc : ∀ y, ¬ c.DecW sd rw y → μc y = μ y := fun y hy => by
    rw [fc y (L2wpCfg.out_of hy (c.decW_B sd rw y))]; exact Fb y hy
  have Lc : ∀ y, y ≠ 23 → σc.loc y = σ7.loc y := fun y hy => by rw [oc y hy,Lb y hy]
  -- mask bits
  refine IEnds.callI (l2wp_bits_imeets (d := d+1) hBits (val := mk) (L := WW) (pw := pw)
    (dst := c.MB+c.sW sd) hmk
    (fun b hb => by rw [nc]; exact hpwF _ _ Fc (((hsub9.trans sa).trans sb).trans sc) b (by omega))
    (by omega) (by omega) (by omega) hsp hw2W)
    (.cons (IPR.var (by rw [Lc 22 (by omega),g22]))
      (.cons (IPR.var (by rw [Lc 7 (by omega),l7 7 (by omega),f7]))
      (.cons (IPR.var (by rw [Lc 4 (by omega),l7 4 (by omega),f4]))
      (.cons (IPR.var (by rw [Lc 12 (by omega),l7 12 (by omega),f12])) .nil)))) hd (by dt)
    fun ret μd rd ⟨vd,fd,sd',ld⟩ σd ad od nd => ?_
  rw [nc] at fd
  have Fd : ∀ y, ¬ c.DecW sd rw y → μd y = μ y := fun y hy => by
    rw [fd y (L2wpCfg.out_of hy (c.decW_M sd rw y))]; exact Fc y hy
  have Ld : ∀ y, y ≠ 23 → σd.loc y = σ7.loc y := fun y hy => by rw [od y hy,Lc y hy]
  -- complement columns
  refine IEnds.callI (l2wp_cols_imeets (d := d+1) hCols (mb := c.MB+c.sW sd) (W := WW)
    (cb := c.CB+c.sk sd) mk (fun cc hcc => ⟨by rw [nd]; exact vd cc hcc,ld cc hcc⟩)
    (by omega) (by omega) (by omega) hsp (by omega))
    (.cons (IPR.var (by rw [Ld 12 (by omega),l7 12 (by omega),f12]))
      (.cons (IPR.var (by rw [Ld 7 (by omega),l7 7 (by omega),f7]))
      (.cons (IPR.var (by rw [Ld 13 (by omega),l7 13 (by omega),f13])) .nil))) hd (by dt)
    fun ret μe re ⟨_,ve,fe,se,le⟩ σe ae oe ne => ?_
  rw [nd] at fe
  have hcl : ((List.range WW).reverse.filter fun cc => !mk.testBit cc).length = kk := hmkl
  refine IEnds.setLP (IPR.const (n := 0) (hsps 0 (by omega))) (by dt) fun σf _ _ nf => ?_
  rw [nf,ne]
  have sub : r ⊆ re := (((hsub9.trans sa).trans sb).trans sc).trans sd' |>.trans se
  -- the values
  have vRow : ∀ y, (rw ≤ y) → μe y = σ9.mem y := fun y hy => by
    rw [fe y (by unfold Outside; omega),fd y (by unfold Outside; omega),
      fc y (by unfold Outside; omega),fb y (by unfold Outside; split <;> omega),
      fa y (by unfold Outside; omega)]
  refine ⟨?_,?_,fun j hj => ⟨?_,fun hs => ?_⟩,fun j hj => ?_,fun j hj => ?_,fun t ht => ?_,
    fun y hy => ?_,sub,fun y hy => ?_⟩
  · rw [vRow _ (by omega),k9 _ (by omega),m8]; rfl
  · rw [vRow _ (by omega),m9]; rfl
  · rw [fe _ (by unfold Outside; omega),fd _ (by unfold Outside; omega),
      fc _ (by unfold Outside; omega)]
    cases sd
    · rw [fb _ (by unfold Outside; simp; omega)]; exact va j hj
    · have := vb j hj; simp only [if_true] at this
      simp only [L2wpCfg.sk,if_true] at this ⊢; exact this
  · subst hs
    rw [fe _ (by unfold Outside; omega),fd _ (by unfold Outside; omega),
      fc _ (by unfold Outside; omega)]
    first | exact vb j hj | (have := vb j hj; simp only [Bool.false_eq_true,if_false,if_true] at this ⊢; exact this)
  · rw [fe _ (by unfold Outside; omega),fd _ (by unfold Outside; omega)]; exact vc j hj
  · rw [fe _ (by unfold Outside; rw [hcl]; omega)]; exact vd j hj
  · rw [List.getD_eq_getElem _ _ (by show t < (c.G.cols mk).length; rw [hmkl]; exact ht)]
    exact ve t (by rw [hcl]; exact ht)
  · rw [fe _ (L2wpCfg.out_of hy (fun h1 h2 => c.decW_C sd rw y h1 (by rw [hcl] at h2; exact h2)))]
    exact Fd y hy
  · have sub9 : r9 ⊆ re := (((sa.trans sb).trans sc).trans sd').trans se
    simp only [L2wpCfg.DecW] at hy
    rcases hy with h|h|⟨h1,h2⟩|⟨hs,h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩
    · subst h; exact sub9 (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    · subst h; exact sub9 (Set.mem_insert _ _)
    · have := la (y-(c.A1+c.sk sd)) (by omega)
      rw [show c.A1+c.sk sd+(y-(c.A1+c.sk sd)) = y by omega] at this
      exact (((sb.trans sc).trans sd').trans se) this
    · subst hs
      have := lb (y-(c.A1+2*kk)) (by omega)
      simp only [Bool.false_eq_true,if_false] at this
      rw [show c.A1+2*kk+(y-(c.A1+2*kk)) = y by omega] at this
      exact ((sc.trans sd').trans se) this
    · have := lc (y-(c.B2+c.sk sd)) (by omega)
      rw [show c.B2+c.sk sd+(y-(c.B2+c.sk sd)) = y by omega] at this
      exact (sd'.trans se) this
    · have := ld (y-(c.MB+c.sW sd)) (by omega)
      rw [show c.MB+c.sW sd+(y-(c.MB+c.sW sd)) = y by omega] at this
      exact se this
    · have := le (y-(c.CB+c.sk sd)) (by rw [hcl]; omega)
      rwa [show c.CB+c.sk sd+(y-(c.CB+c.sk sd)) = y by omega] at this

end Procs

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, index stage, pairs: one pair

`l2wp_pair_imeets` runs the pair procedure for `q = i·n+j`: reduce, split, and then the tail
`l2wp_pair_tail` (the two decoders, the signs and the keys).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

section Procs

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
/-- The tail of the pair body: the decoders, the signs and the keys. -/
theorem l2wp_pair_tail {b : ℕ} (hInst : Installed P b (l2wipLib b)) (hd : d+1 < lim.depth)
    (c : L2wpCfg) (ok : c.Ok lim) {μ : ℕ → ℤ} {r r7 : Set ℤ} {i j res zl zr : ℕ} {σ7 : State}
    (hi : i < c.G.n) (hj : j < c.G.n) (hM7 : c.Mem σ7.mem r7)
    (l7 : ∀ y < 24, σ7.loc y = frame (c.pairVals i j) y)
    (g28 : σ7.loc 28 = zl) (g29 : σ7.loc 29 = zr)
    (g30 : σ7.loc 30 = ((c.pt+(i*c.G.n+j)*c.S : ℕ) : ℤ))
    (hzlq : c.G.zl res (i*c.G.n+j) = zl) (hzrq : c.G.zr res (i*c.G.n+j) = zr)
    (hzl' : zl < c.G.n*c.G.side) (hzr' : zr < c.G.n*c.G.side)
    (hk : ∀ y < c.E, σ7.mem y = μ y) (hs : r ⊆ r7) {T : ℕ}
    (hT : 2*l2wpDecTime c.LP+2*l2wpSignsTime c.G.k+l2wpKeysTime c.G.k+200 ≤ T) :
    IEnds lim P d
      (.call (b+12) [v 28,v 6,v 7,v 8,v 13,v 12,v 14,v 10,v 9,v 16,v 16 +' k 2 *' v 9,
        v 18,v 19,v 20,v 30,v 30 +' k 2] 31 ;;
      .call (b+12) [v 29,v 6,v 7,v 8,v 13,v 12,v 14,v 10,v 9,v 16 +' v 9,v 16 +' v 9,
        v 18 +' v 9,v 19 +' v 10,v 20 +' v 9,v 30 +' k 1,v 30 +' k 3] 31 ;;
      .call (b+9) [v 15,v 10,v 9,v 20,v 18 +' v 9,v 17,v 17 +' k 2 *' v 9] 31 ;;
      .call (b+9) [v 15,v 10,v 9,v 20 +' v 9,v 18,v 17 +' v 9,v 17 +' v 9] 31 ;;
      .call (b+11) [v 16,v 17,v 9,v 11,v 30 +' k 4] 31 ;;
      .set 0 (k 0)) σ7 r7 T (fun σ' r' =>
      c.RowOk σ'.mem (i*c.G.n+j) res ∧
      (∀ y, (y < c.A1 ∨ (c.pt ≤ y ∧ y < c.E ∧ Outside (c.row (i*c.G.n+j)) c.S y)) → σ'.mem y = μ y) ∧
      r ⊆ r' ∧ ∀ t < c.S, ((c.row (i*c.G.n+j)+t : ℕ) : ℤ) ∈ r') := by
  obtain ⟨-,-,-,-,-,-,-,-,-,hSigns,hKey',hKeys,hDec,-⟩ := l2wipLib_get hInst
  obtain ⟨e1,e2,e3,e4,e5,e6,e7,e8,e9⟩ := c.lay
  have hroom := ok.room
  have hsp := ok.sp
  have hbig := ok.big
  have hkW := ok.kW
  have hWL := ok.WL
  have hn1 := ok.n1
  have hs1 := ok.side1
  simp only [l2wpDecTime] at hT
  set nn := c.G.n with hnn
  set sd := c.G.side with hsdd
  set q := i*nn+j with hqd
  have hq : q < nn*nn := by
    have : (i+1)*nn ≤ nn*nn := Nat.mul_le_mul_right _ hi
    rw [Nat.add_mul,Nat.one_mul] at this; omega
  set rw := c.row q with hrw
  have hrowS : rw+c.S ≤ c.rc := by
    have : (q+1)*c.S ≤ nn*nn*c.S := Nat.mul_le_mul_right _ hq
    rw [Nat.add_mul,Nat.one_mul] at this
    simp only [hrw,L2wpCfg.row]; omega
  have hrowv : rw = c.pt+q*c.S := rfl
  have hptrw : c.pt ≤ rw := by simp only [hrw,L2wpCfg.row]; omega
  have hsps : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy => by
    have : ((y : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hy
    omega
  set σ0 : State := ⟨frame (c.pairVals i j),μ⟩ with hσ0
  replace g28 : True → σ7.loc 28 = zl := fun _ => g28
  replace g29 : True → σ7.loc 29 = zr := fun _ => g29
  replace g30 : True → σ7.loc 30 = ((c.pt+q*c.S : ℕ) : ℤ) := fun _ => g30
  replace l7 : ∀ y < 24, σ7.loc y = σ0.loc y := l7
  have f6 : True → σ0.loc 6 = ((c.G.width : ℕ) : ℤ) := fun _ => rfl
  have f7 : True → σ0.loc 7 = ((c.G.K4 : ℕ) : ℤ) := fun _ => rfl
  have f8 : True → σ0.loc 8 = ((c.G.K2 : ℕ) : ℤ) := fun _ => rfl
  have f9 : True → σ0.loc 9 = ((c.G.k : ℕ) : ℤ) := fun _ => rfl
  have f10 : True → σ0.loc 10 = ((c.G.W : ℕ) : ℤ) := fun _ => rfl
  have f11 : True → σ0.loc 11 = ((c.G.Win : ℕ) : ℤ) := fun _ => rfl
  have f12 : True → σ0.loc 12 = ((c.LP : ℕ) : ℤ) := fun _ => rfl
  have f13 : True → σ0.loc 13 = ((c.pw : ℕ) : ℤ) := fun _ => rfl
  have f14 : True → σ0.loc 14 = ((c.srt : ℕ) : ℤ) := fun _ => rfl
  have f15 : True → σ0.loc 15 = ((c.xi : ℕ) : ℤ) := fun _ => rfl
  have f16 : True → σ0.loc 16 = ((c.A1 : ℕ) : ℤ) := fun _ => rfl
  have f17 : True → σ0.loc 17 = ((c.A2 : ℕ) : ℤ) := fun _ => rfl
  have f18 : True → σ0.loc 18 = ((c.B2 : ℕ) : ℤ) := fun _ => rfl
  have f19 : True → σ0.loc 19 = ((c.MB : ℕ) : ℤ) := fun _ => rfl
  have f20 : True → σ0.loc 20 = ((c.CB : ℕ) : ℤ) := fun _ => rfl
  have hA1rw : c.A1 ≤ rw := by omega
  have L7 : ∀ y < 24, ∀ z : ℤ, σ0.loc y = z → IPR lim σ7 r7 (v y) z := fun y hy z h =>
    IPR.var (by rw [l7 y hy]; exact h)
  have hk2 : ((2*c.G.k : ℕ) : ℤ) ≤ lim.word := hsps _ (by omega)
  -- the left decoder
  refine IEnds.callI (l2wp_dec_imeets (d := d+1) hInst hd c ok hM7 false hzl' hq)
    (.cons (IPR.var (g28 trivial)) (.cons (L7 6 (by decide) _ (f6 trivial)) (.cons (L7 7 (by decide) _ (f7 trivial))
    (.cons (L7 8 (by decide) _ (f8 trivial)) (.cons (L7 13 (by decide) _ (f13 trivial)) (.cons (L7 12 (by decide) _ (f12 trivial))
    (.cons (L7 14 (by decide) _ (f14 trivial)) (.cons (L7 10 (by decide) _ (f10 trivial)) (.cons (L7 9 (by decide) _ (f9 trivial))
    (.cons (IPR.eq (L7 16 (by decide) _ (f16 trivial)) (by simp [L2wpCfg.sk]))
    (.cons (IPR.eq (IPR.addN (L7 16 (by decide) _ (f16 trivial)) (IPR.mulN (IPR.const (n := 2)
      (hsps _ (by omega))) (L7 9 (by decide) _ (f9 trivial)) hk2) (hsps _ (by omega))) (by simp))
    (.cons (IPR.eq (L7 18 (by decide) _ (f18 trivial)) (by simp [L2wpCfg.sk]))
    (.cons (IPR.eq (L7 19 (by decide) _ (f19 trivial)) (by simp [L2wpCfg.sW]))
    (.cons (IPR.eq (L7 20 (by decide) _ (f20 trivial)) (by simp [L2wpCfg.sk]))
    (.cons (IPR.eq (IPR.var (g30 trivial)) (by simp [l2wpSn,hrw,L2wpCfg.row]))
    (.cons (IPR.eq (IPR.addN (IPR.var (g30 trivial)) (IPR.const (n := 2) (hsps _ (by omega)))
      (hsps _ (by omega))) (by simp [l2wpSn,hrw,L2wpCfg.row]))
    .nil)))))))))))))))) (by omega) (by dtg)
    fun ret μ8 r8 ⟨d1b,d1m,d1a,d1b2,d1mb,d1c,d1f,d1s,d1l⟩ σ8 _ o8 n8 => ?_
  have hM8 : c.Mem μ8 r8 := hM7.mono ok (fun y hy => d1f y (by rw [c.decW_false]; omega)) d1s
  rw [← n8] at hM8
  have L8 : ∀ y < 24, ∀ z : ℤ, σ0.loc y = z → IPR lim σ8 r8 (v y) z := fun y hy z h =>
    IPR.var (by rw [o8 y (by omega),l7 y hy,h])
  -- the right decoder
  refine IEnds.callI (l2wp_dec_imeets (d := d+1) hInst hd c ok hM8 true hzr' hq)
    (.cons (IPR.var (by rw [o8 29 (by decide),(g29 trivial)])) (.cons (L8 6 (by decide) _ (f6 trivial))
    (.cons (L8 7 (by decide) _ (f7 trivial))
    (.cons (L8 8 (by decide) _ (f8 trivial)) (.cons (L8 13 (by decide) _ (f13 trivial)) (.cons (L8 12 (by decide) _ (f12 trivial))
    (.cons (L8 14 (by decide) _ (f14 trivial)) (.cons (L8 10 (by decide) _ (f10 trivial)) (.cons (L8 9 (by decide) _ (f9 trivial))
    (.cons (IPR.eq (IPR.addN (L8 16 (by decide) _ (f16 trivial)) (L8 9 (by decide) _ (f9 trivial)) (hsps _ (by omega)))
      (by simp [L2wpCfg.sk]))
    (.cons (IPR.eq (IPR.addN (L8 16 (by decide) _ (f16 trivial)) (L8 9 (by decide) _ (f9 trivial)) (hsps _ (by omega)))
      (by simp))
    (.cons (IPR.eq (IPR.addN (L8 18 (by decide) _ (f18 trivial)) (L8 9 (by decide) _ (f9 trivial)) (hsps _ (by omega)))
      (by simp [L2wpCfg.sk]))
    (.cons (IPR.eq (IPR.addN (L8 19 (by decide) _ (f19 trivial)) (L8 10 (by decide) _ (f10 trivial)) (hsps _ (by omega)))
      (by simp [L2wpCfg.sW]))
    (.cons (IPR.eq (IPR.addN (L8 20 (by decide) _ (f20 trivial)) (L8 9 (by decide) _ (f9 trivial)) (hsps _ (by omega)))
      (by simp [L2wpCfg.sk]))
    (.cons (IPR.eq (IPR.addN (IPR.var (by rw [o8 30 (by decide),(g30 trivial)]))
      (IPR.const (n := 1) (hsps _ (by omega))) (hsps _ (by omega)))
      (by simp [l2wpSn,hrw,L2wpCfg.row]))
    (.cons (IPR.eq (IPR.addN (IPR.var (by rw [o8 30 (by decide),(g30 trivial)]))
      (IPR.const (n := 3) (hsps _ (by omega))) (hsps _ (by omega)))
      (by simp [l2wpSn,hrw,L2wpCfg.row]; omega))
    .nil)))))))))))))))) (by omega) (by dtg)
    fun ret μ9 r9 ⟨d2b,d2m,d2a,d2b2,d2mb,d2c,d2f,d2s,d2l⟩ σ9 _ o9 n9 => ?_
  rw [n8] at d2f
  have hM9 : c.Mem μ9 r9 := hM8.mono ok (fun y hy => by
    rw [d2f y (by rw [c.decW_true]; omega),n8]) d2s
  rw [← n9] at hM9
  have L9 : ∀ y < 24, ∀ z : ℤ, σ0.loc y = z → IPR lim σ9 r9 (v y) z := fun y hy z h =>
    IPR.var (by rw [o9 y (by omega),o8 y (by omega),l7 y hy,h])
  have hsk0 : c.sk false = 0 := rfl
  have hsk1 : c.sk true = c.G.k := rfl
  have hsW0 : c.sW false = 0 := rfl
  have hsW1 : c.sW true = c.G.W := rfl
  have hsk1' : c.sk (!false) = c.G.k := rfl
  have hsk0' : c.sk (!true) = 0 := rfl
  have hsW1' : c.sW (!false) = c.G.W := rfl
  have hsW0' : c.sW (!true) = 0 := rfl
  -- values of the decoders after both
  have hlen : ∀ z, z < nn*sd → (c.G.cols (c.G.mask z)).length = c.G.k := fun z hz => by
    have hrk : c.G.rank z < c.Bc := by
      have hK2 : 0 < c.G.K2 := by rw [ok.K2]; exact Nat.two_pow_pos _
      have hK4 : 0 < c.G.K4 := by rw [ok.K4]; exact Nat.mul_pos hK2 hK2
      have hwd : 0 < c.G.width := by rw [ok.width]; exact Nat.mul_pos (by have := ok.Bc1; omega) hK4
      have hm : z%c.G.width < c.G.width := Nat.mod_lt _ hwd
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm,← ok.width]; exact hm)
    exact (ok.msk _ hrk).2
  -- the left signs
  refine IEnds.callI (l2wp_signs_imeets (d := d+1) hSigns c ok hM9 false
    (fun t => (c.G.cols (c.G.mask zl)).getD t 0) (fun t => l2wpBit (c.G.w2 zr) t)
    (fun t ht => ⟨by
        rw [n9,d2f _ (by rw [c.decW_true]; omega)]; simpa [hsk0] using d1c t ht,
      c.G.cols_getD_lt _ _ (by rw [hlen zl hzl']; exact ht),
      d2s (d1l _ (c.decW_C false rw _ (by omega) (by omega)))⟩)
    (fun t ht => ⟨by rw [n9]; simpa [hsk1] using d2b2 t ht,
      by unfold l2wpBit; split <;> omega,d2l _ (c.decW_B true rw _ (by omega) (by omega))⟩))
    (.cons (L9 15 (by decide) _ (f15 trivial)) (.cons (L9 10 (by decide) _ (f10 trivial)) (.cons (L9 9 (by decide) _ (f9 trivial))
    (.cons (IPR.eq (L9 20 (by decide) _ (f20 trivial)) (by simp [L2wpCfg.sk]))
    (.cons (IPR.eq (IPR.addN (L9 18 (by decide) _ (f18 trivial)) (L9 9 (by decide) _ (f9 trivial)) (hsps _ (by omega)))
      (by simp [L2wpCfg.sk]))
    (.cons (IPR.eq (L9 17 (by decide) _ (f17 trivial)) (by simp [L2wpCfg.sk]))
    (.cons (IPR.eq (IPR.addN (L9 17 (by decide) _ (f17 trivial)) (IPR.mulN (IPR.const (n := 2)
      (hsps _ (by omega))) (L9 9 (by decide) _ (f9 trivial)) hk2) (hsps _ (by omega))) (by simp))
    .nil))))))) (by omega) (by dtg)
    fun ret μ10 r10 ⟨s1v,s1f,s1s,s1l⟩ σ10 _ o10 n10 => ?_
  rw [n9] at s1f
  have hM10 : c.Mem μ10 r10 := hM9.mono ok (fun y hy => by
    rw [s1f y (by rw [c.sgnW_false]; omega),n9]) s1s
  rw [← n10] at hM10
  have L10 : ∀ y < 24, ∀ z : ℤ, σ0.loc y = z → IPR lim σ10 r10 (v y) z := fun y hy z h =>
    IPR.var (by rw [o10 y (by omega),o9 y (by omega),o8 y (by omega),l7 y hy,h])
  -- the right signs
  refine IEnds.callI (l2wp_signs_imeets (d := d+1) hSigns c ok hM10 true
    (fun t => (c.G.cols (c.G.mask zr)).getD t 0) (fun t => l2wpBit (c.G.w2 zl) t)
    (fun t ht => ⟨by
        rw [n10,s1f _ (by rw [c.sgnW_false]; omega)]; simpa [hsk1] using d2c t ht,
      c.G.cols_getD_lt _ _ (by rw [hlen zr hzr']; exact ht),
      s1s (d2l _ (c.decW_C true rw _ (by omega) (by omega)))⟩)
    (fun t ht => ⟨by
        rw [n10,s1f _ (by rw [c.sgnW_false]; omega),d2f _ (by rw [c.decW_true]; omega)]
        simpa [hsk0] using d1b2 t ht,
      by unfold l2wpBit; split <;> omega,
      s1s (d2s (d1l _ (c.decW_B false rw _ (by omega) (by omega))))⟩))
    (.cons (L10 15 (by decide) _ (f15 trivial)) (.cons (L10 10 (by decide) _ (f10 trivial)) (.cons (L10 9 (by decide) _ (f9 trivial))
    (.cons (IPR.eq (IPR.addN (L10 20 (by decide) _ (f20 trivial)) (L10 9 (by decide) _ (f9 trivial)) (hsps _ (by omega)))
      (by simp [L2wpCfg.sk]))
    (.cons (IPR.eq (L10 18 (by decide) _ (f18 trivial)) (by simp [L2wpCfg.sk]))
    (.cons (IPR.eq (IPR.addN (L10 17 (by decide) _ (f17 trivial)) (L10 9 (by decide) _ (f9 trivial)) (hsps _ (by omega)))
      (by simp [L2wpCfg.sk]))
    (.cons (IPR.eq (IPR.addN (L10 17 (by decide) _ (f17 trivial)) (L10 9 (by decide) _ (f9 trivial)) (hsps _ (by omega)))
      (by simp))
    .nil))))))) (by omega) (by dtg)
    fun ret μ11 r11 ⟨s2v,s2f,s2s,s2l⟩ σ11 _ o11 n11 => ?_
  rw [n10] at s2f
  have L11 : ∀ y < 24, ∀ z : ℤ, σ0.loc y = z → IPR lim σ11 r11 (v y) z := fun y hy z h =>
    IPR.var (by rw [o11 y (by omega),o10 y (by omega),o9 y (by omega),o8 y (by omega),l7 y hy,h])
  -- the A1 and A2 arrays
  have mA : ∀ y, c.A1 ≤ y → y < c.A2 → μ11 y = μ9 y := fun y h1 h2 => by
    rw [s2f y (by rw [c.sgnW_true]; omega),s1f y (by rw [c.sgnW_false]; omega)]
  have hF : ∀ (sdd : Bool) t, t < 2*c.G.k → μ11 (c.A1+c.sk sdd+t) = (c.G.fst zl zr sdd t : ℤ) ∧
      c.G.fst zl zr sdd t ≤ 1 ∧ ((c.A1+c.sk sdd+t : ℕ) : ℤ) ∈ r11 := by
    intro sdd t ht
    have hb1 : ∀ v' u, l2wpBit v' u ≤ 1 := fun v' u => by unfold l2wpBit; split <;> omega
    refine ⟨?_,?_,?_⟩
    · rw [mA _ (by omega) (by cases sdd <;> simp [L2wpCfg.sk] <;> omega)]
      cases sdd
      · simp only [hsk0,L2wpGeo.fst,Bool.false_eq_true,if_false]
        split_ifs with h
        · rw [d2f _ (by rw [c.decW_true]; omega)]; simpa [hsk0] using (d1a t h).1
        · have := (d2a (t-c.G.k) (by omega)).1
          simp only [hsk1] at this
          rwa [show c.A1+c.G.k+(t-c.G.k) = c.A1+0+t by omega] at this
      · simp only [hsk1,L2wpGeo.fst,if_true]
        split_ifs with h
        · simpa [hsk1] using (d2a t h).1
        · rw [d2f _ (by rw [c.decW_true]; omega)]
          have := (d1a (t-c.G.k) (by omega)).2 rfl
          rwa [show c.A1+2*c.G.k+(t-c.G.k) = c.A1+c.G.k+t by omega] at this
    · cases sdd <;> simp only [L2wpGeo.fst] <;> split_ifs <;> exact hb1 _ _
    · refine s2s (s1s ?_)
      cases sdd
      · simp only [hsk0]
        by_cases h : t < c.G.k
        · exact d2s (d1l _ (c.decW_A false rw _ (by simp [hsk0]) (by simp [hsk0]; omega)))
        · exact d2l _ (c.decW_A true rw _ (by simp [hsk1]; omega) (by simp [hsk1]; omega))
      · simp only [hsk1]
        by_cases h : t < c.G.k
        · exact d2l _ (c.decW_A true rw _ (by simp [hsk1]) (by simp [hsk1]; omega))
        · exact d2s (d1l _ (c.decW_A' false rw _ (by simp; omega) (by simp; omega)))
  have hS : ∀ (sdd : Bool) t, t < 2*c.G.k → μ11 (c.A2+c.sk sdd+t) = (c.G.snd zl zr sdd t : ℤ) ∧
      c.G.snd zl zr sdd t ≤ 1 ∧ ((c.A2+c.sk sdd+t : ℕ) : ℤ) ∈ r11 := by
    intro sdd t ht
    have hsg : ∀ za zb u, c.G.sgn za zb u ≤ 1 := fun za zb u => by
      unfold L2wpGeo.sgn; omega
    refine ⟨?_,?_,?_⟩
    · cases sdd
      · simp only [hsk0,L2wpGeo.snd,Bool.false_eq_true,if_false]
        split_ifs with h
        · rw [s2f _ (by rw [c.sgnW_true]; omega)]; simpa [L2wpGeo.sgn,hsk0] using (s1v t h).1
        · have := (s2v (t-c.G.k) (by omega)).1
          simp only [hsk1] at this
          rw [show c.A2+0+t = c.A2+c.G.k+(t-c.G.k) by omega,this]; simp [L2wpGeo.sgn]
      · simp only [hsk1,L2wpGeo.snd,if_true]
        split_ifs with h
        · simpa [hsk1,L2wpGeo.sgn] using (s2v t h).1
        · rw [s2f _ (by rw [c.sgnW_true]; omega)]
          have := (s1v (t-c.G.k) (by omega)).2 rfl
          rw [show c.A2+c.G.k+t = c.A2+2*c.G.k+(t-c.G.k) by omega,this]; simp [L2wpGeo.sgn]
    · cases sdd <;> simp only [L2wpGeo.snd] <;> split_ifs <;> exact hsg _ _ _
    · cases sdd
      · simp only [hsk0]
        by_cases h : t < c.G.k
        · exact s2s (s1l _ (by rw [c.sgnW_false]; omega))
        · have := s2l (c.A2+0+t) (by rw [c.sgnW_true]; omega); exact this
      · simp only [hsk1]
        by_cases h : t < c.G.k
        · exact s2l _ (by rw [c.sgnW_true]; omega)
        · exact s2s (s1l _ (by rw [c.sgnW_false]; omega))
  -- the keys
  refine IEnds.callI (l2wp_keys_imeets (d := d+1) hKeys hKey' (by omega) c ok hq
    (fun sdd => c.G.fst zl zr sdd) (fun sdd => c.G.snd zl zr sdd) (by rw [← n11] at hF; exact hF)
    (by rw [← n11] at hS; exact hS))
    (.cons (L11 16 (by decide) _ (f16 trivial)) (.cons (L11 17 (by decide) _ (f17 trivial)) (.cons (L11 9 (by decide) _ (f9 trivial))
    (.cons (L11 11 (by decide) _ (f11 trivial))
    (.cons (IPR.eq (IPR.addN (IPR.var (by rw [o11 30 (by decide),o10 30 (by decide),
      o9 30 (by decide),o8 30 (by decide),(g30 trivial)])) (IPR.const (n := 4) (hsps _ (by omega)))
      (hsps _ (by omega))) (by simp [hrw,L2wpCfg.row]))
    .nil))))) (by omega) (by dtg)
    fun ret μ12 r12 ⟨kv,kf,ks,kl⟩ σ12 _ o12 n12 => ?_
  rw [n11] at kf
  refine IEnds.setLP (IPR.const (n := 0) (hsps 0 (by omega))) (by dtg) fun σf _ _ nf => ?_
  rw [nf,n12]
  -- the row values
  have rowv : ∀ y, rw ≤ y → y < rw+4 → μ12 y = μ9 y := fun y h1 h2 => by
    rw [kf y (by unfold Outside; omega),s2f y (by rw [c.sgnW_true]; omega),
      s1f y (by rw [c.sgnW_false]; omega)]
  refine ⟨⟨?_,?_,?_,?_,fun sdd opp st hst => ?_⟩,fun y hy => ?_,
    (((((hs.trans d1s).trans d2s).trans s1s).trans s2s).trans ks),fun t ht => ?_⟩
  · rw [rowv _ le_rfl (by omega),d2f _ (by rw [c.decW_true]; omega),hzlq]
    simpa [l2wpSn] using d1b
  · rw [rowv _ (by omega) (by omega),hzrq]; simpa [l2wpSn] using d2b
  · rw [rowv _ (by omega) (by omega),d2f _ (by rw [c.decW_true]; omega),hzlq]
    simpa [l2wpSn] using d1m
  · rw [rowv _ (by omega) (by omega),hzrq]
    have := d2m; simp only [l2wpSn,if_true] at this
    rwa [show rw+2+1 = rw+3 by omega] at this
  · rw [hzlq,hzrq]; exact kv sdd opp st hst
  · have hy' : y < c.E := by rcases hy with h|h <;> omega
    have hyr : y < rw ∨ rw+c.S ≤ y := by rcases hy with h|⟨-,-,h⟩ <;> [omega; exact h]
    rw [kf y (by unfold Outside; omega),s2f y (by rw [c.sgnW_true]; omega),
      s1f y (by rw [c.sgnW_false]; omega),d2f y (by rw [c.decW_true]; omega),
      d1f y (by rw [c.decW_false]; omega),]
    exact hk y hy'
  · by_cases h4 : t < 4
    · have : ((rw+t : ℕ) : ℤ) ∈ r9 := by
        interval_cases t
        · exact d2s (d1l _ (by rw [c.decW_false]; omega))
        · exact d2l _ (by rw [c.decW_true]; omega)
        · exact d2s (d1l _ (by rw [c.decW_false]; omega))
        · exact d2l _ (by rw [c.decW_true]; omega)
      exact ks (s2s (s1s this))
    · have := kl (t-4) (by omega)
      rwa [show rw+4+(t-4) = rw+t by omega] at this


set_option maxHeartbeats 8000000 in
/-- (part) One pair: row `q = i·n+j` of the table. -/
theorem l2wp_pair_imeets {b : ℕ} (hInst : Installed P b (l2wipLib b)) (hd : d+1 < lim.depth)
    (c : L2wpCfg) (ok : c.Ok lim) {μ : ℕ → ℤ} {r : Set ℤ} (hM : c.Mem μ r) {i j : ℕ}
    (hi : i < c.G.n) (hj : j < c.G.n) (hV : |μ (c.ab+(i*c.G.n+j))| ≤ (c.U : ℤ)) :
    IMeets lim P (b+13) d (c.pairVals i j) μ r (l2wpPairTime c.U c.LP c.G.k) (fun _ μ' r' =>
      c.RowOk μ' (i*c.G.n+j) ((μ (c.ab+(i*c.G.n+j))%(c.p : ℤ)).toNat) ∧
      (∀ y, (y < c.A1 ∨ (c.pt ≤ y ∧ y < c.E ∧ Outside (c.row (i*c.G.n+j)) c.S y)) → μ' y = μ y) ∧
      r ⊆ r' ∧ ∀ t < c.S, ((c.row (i*c.G.n+j)+t : ℕ) : ℤ) ∈ r') := by
  obtain ⟨-,-,-,-,-,hEmod,hDiv,-,-,hSigns,hKey',hKeys,hDec,hPair⟩ := l2wipLib_get hInst
  refine IMeets.of_body hPair ?_
  obtain ⟨e1,e2,e3,e4,e5,e6,e7,e8,e9⟩ := c.lay
  have hroom := ok.room
  have hsp := ok.sp
  have hbig := ok.big
  have hkW := ok.kW
  have hWL := ok.WL
  have hn1 := ok.n1
  have hs1 := ok.side1
  have hps := ok.pside
  have hp1 := ok.p1
  have hab := ok.ab
  set nn := c.G.n with hnn
  set sd := c.G.side with hsdd
  set kk := c.G.k with hkk
  set q := i*nn+j with hqd
  have hq : q < nn*nn := by
    have : (i+1)*nn ≤ nn*nn := Nat.mul_le_mul_right _ hi
    rw [Nat.add_mul,Nat.one_mul] at this; omega
  have hqn : q%nn = j := by
    rw [hqd,Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hj]
  have hqd' : q/nn = i := by
    rw [hqd,Nat.add_comm,Nat.add_mul_div_right _ _ (by omega),Nat.div_eq_of_lt hj,Nat.zero_add]
  set rw := c.row q with hrw
  have hrowS : rw+c.S ≤ c.rc := by
    have : (q+1)*c.S ≤ nn*nn*c.S := Nat.mul_le_mul_right _ hq
    rw [Nat.add_mul,Nat.one_mul] at this
    simp only [hrw,L2wpCfg.row]; omega
  have hptrw : c.pt ≤ rw := by simp only [hrw,L2wpCfg.row]; omega
  have hsps : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy => by
    have : ((y : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hy
    omega
  have h2LP : 1 ≤ 2^c.LP := Nat.one_le_two_pow
  have hns : nn*sd ≤ 2^c.LP := ok.nside
  have hsLP : sd ≤ 2^c.LP := le_trans (Nat.le_mul_of_pos_left _ (by omega)) hns
  have hwdW : ((sd*2^c.LP : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast Nat.mul_le_mul_right _ (Nat.le_add_left _ _)) ok.wDiv
  have hsL : ∀ y : ℕ, y ≤ sd*2^c.LP → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hwdW
  have hssL : sd*sd ≤ sd*2^c.LP := Nat.mul_le_mul_left _ hsLP
  have hLPs : 2^c.LP ≤ sd*2^c.LP := Nat.le_mul_of_pos_left _ (by omega)
  -- the frame
  set σ0 : State := ⟨frame (c.pairVals i j),μ⟩ with hσ0
  have f0 : True → σ0.loc 0 = ((i : ℕ) : ℤ) := fun _ => rfl
  have f1 : True → σ0.loc 1 = ((j : ℕ) : ℤ) := fun _ => rfl
  have f2 : True → σ0.loc 2 = ((nn : ℕ) : ℤ) := fun _ => rfl
  have f3 : True → σ0.loc 3 = ((c.ab : ℕ) : ℤ) := fun _ => rfl
  have f4 : True → σ0.loc 4 = ((c.p : ℕ) : ℤ) := fun _ => rfl
  have f5 : True → σ0.loc 5 = ((sd : ℕ) : ℤ) := fun _ => rfl
  have f6 : True → σ0.loc 6 = ((c.G.width : ℕ) : ℤ) := fun _ => rfl
  have f7 : True → σ0.loc 7 = ((c.G.K4 : ℕ) : ℤ) := fun _ => rfl
  have f8 : True → σ0.loc 8 = ((c.G.K2 : ℕ) : ℤ) := fun _ => rfl
  have f9 : True → σ0.loc 9 = ((kk : ℕ) : ℤ) := fun _ => rfl
  have f10 : True → σ0.loc 10 = ((c.G.W : ℕ) : ℤ) := fun _ => rfl
  have f11 : True → σ0.loc 11 = ((c.G.Win : ℕ) : ℤ) := fun _ => rfl
  have f12 : True → σ0.loc 12 = ((c.LP : ℕ) : ℤ) := fun _ => rfl
  have f13 : True → σ0.loc 13 = ((c.pw : ℕ) : ℤ) := fun _ => rfl
  have f14 : True → σ0.loc 14 = ((c.srt : ℕ) : ℤ) := fun _ => rfl
  have f15 : True → σ0.loc 15 = ((c.xi : ℕ) : ℤ) := fun _ => rfl
  have f16 : True → σ0.loc 16 = ((c.A1 : ℕ) : ℤ) := fun _ => rfl
  have f17 : True → σ0.loc 17 = ((c.A2 : ℕ) : ℤ) := fun _ => rfl
  have f18 : True → σ0.loc 18 = ((c.B2 : ℕ) : ℤ) := fun _ => rfl
  have f19 : True → σ0.loc 19 = ((c.MB : ℕ) : ℤ) := fun _ => rfl
  have f20 : True → σ0.loc 20 = ((c.CB : ℕ) : ℤ) := fun _ => rfl
  have f21 : True → σ0.loc 21 = ((c.pt : ℕ) : ℤ) := fun _ => rfl
  have f22 : True → σ0.loc 22 = ((c.S : ℕ) : ℤ) := fun _ => rfl
  have f23 : True → σ0.loc 23 = ((c.E : ℕ) : ℤ) := fun _ => rfl
  unfold l2wpPairBody
  -- q and the AB entry
  have eq : IPR lim σ0 r (v 0 *' v 2 +' v 1) ((q : ℕ) : ℤ) :=
    IPR.addN (IPR.mulN (IPR.var (f0 trivial)) (IPR.var (f2 trivial)) (hsps _ (by
      have : i*nn ≤ q := Nat.le_add_right _ _
      omega))) (IPR.var (f1 trivial)) (hsps _ (by omega))
  refine IEnds.setI eq (by dtp) fun σ1 a1 o1 n1 => ?_
  replace a1 : True → _ := fun _ => a1
  set xv := μ (c.ab+q) with hxv
  refine IEnds.setI (IPR.load (w := xv) (IPR.addN (IPR.var (by rw [o1 3 (by decide),(f3 trivial)]))
    (IPR.var (a1 trivial)) (hsps _ (by omega))) (by omega) (by rw [n1]) (hM.2.2.2 q hq)) (by dtp)
    fun σ2 a2 o2 n2 => ?_
  replace a2 : True → _ := fun _ => a2
  have l2 : ∀ y < 24, σ2.loc y = σ0.loc y := fun y hy => by rw [o2 y (by omega),o1 y (by omega)]
  -- the residue
  have F : Emod.Pre lim c.p c.U c.E := ⟨hp1,hsp,ok.wEmod,hroom⟩
  have hER : emodRounds xv.natAbs c.p ≤ Nat.log 2 (c.U+1)+1 :=
    emodRounds_le (Int.ofNat_le.mp (by rw [Int.natCast_natAbs]; exact hV))
  refine IEnds.callI (l2wp_emod_imeets (d := d+1) hEmod F hV)
    (.cons (IPR.var (a2 trivial)) (.cons (IPR.var (by rw [l2 4 (by decide),(f4 trivial)]))
      (.cons (IPR.var (by rw [l2 23 (by decide),(f23 trivial)])) .nil))) (by omega) (by dtp)
    fun ret μ3 r3 ⟨hret,hk3,hs3⟩ σ3 a3 o3 n3 => ?_
  replace a3 : True → _ := fun _ => a3
  rw [n2,n1] at hk3
  set res := (xv%(c.p : ℤ)).toNat with hres
  have hres' : xv%(c.p : ℤ) = (res : ℤ) := by
    rw [hres,Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
  have hresp : res < c.p := by
    have := Int.emod_lt_of_pos xv (show (0 : ℤ) < c.p by omega)
    omega
  have a3' : σ3.loc 26 = res := by rw [(a3 trivial),hret,hres']
  replace a3' : True → _ := fun _ => a3'
  have l3 : ∀ y < 24, σ3.loc y = σ0.loc y := fun y hy => by rw [o3 y (by omega),l2 y hy]
  have hM3 : c.Mem μ3 r3 := hM.mono ok (fun y hy => hk3 y (by omega)) hs3
  rw [← n3] at hM3
  -- the two positions
  refine IEnds.callI (l2wp_div_imeets (d := d+1) hDiv (a := res) (m := sd) (pw := c.pw)
    (L := c.LP) hs1 (by omega) hM3.2.2.1 (by omega) hsp hwdW)
    (.cons (IPR.var (a3' trivial)) (.cons (IPR.var (by rw [l3 5 (by decide),(f5 trivial)]))
      (.cons (IPR.var (by rw [l3 13 (by decide),(f13 trivial)]))
      (.cons (IPR.var (by rw [l3 12 (by decide),(f12 trivial)])) .nil)))) (by omega) (by dtp)
    fun ret μ4 r4 ⟨hret,hμ4,hr4⟩ σ4 a4 o4 n4 => ?_
  replace a4 : True → _ := fun _ => a4
  rw [hμ4] at n4; subst r4
  have a4' : σ4.loc 27 = (res/sd : ℕ) := by rw [(a4 trivial),hret]
  replace a4' : True → _ := fun _ => a4'
  have l4 : ∀ y < 24, σ4.loc y = σ0.loc y := fun y hy => by rw [o4 y (by omega),l3 y hy]
  have hrs : res/sd < sd := Nat.div_lt_of_lt_mul (by omega)
  set zl := res%sd+sd*j with hzl
  set zr := res/sd+sd*i with hzr
  have hzl' : zl < nn*sd := by
    have := Nat.mod_lt res (show 0 < sd by omega)
    have : sd*(j+1) ≤ sd*nn := Nat.mul_le_mul_left _ hj
    rw [Nat.mul_add,Nat.mul_one] at this; rw [Nat.mul_comm]; omega
  have hzr' : zr < nn*sd := by
    have : sd*(i+1) ≤ sd*nn := Nat.mul_le_mul_left _ hi
    rw [Nat.mul_add,Nat.mul_one] at this; rw [Nat.mul_comm]; omega
  have hsj : sd*j ≤ nn*sd := by
    have : sd*j ≤ sd*nn := Nat.mul_le_mul_left _ hj.le
    rw [Nat.mul_comm nn]; exact this
  have hsi : sd*i ≤ nn*sd := by
    have : sd*i ≤ sd*nn := Nat.mul_le_mul_left _ hi.le
    rw [Nat.mul_comm nn]; exact this
  have hzlv : res - sd*(res/sd) + sd*j = zl := by rw [hzl, Nat.mod_def]
  refine IEnds.setI (IPR.eq (IPR.addN (IPR.subN (IPR.var (by rw [o4 26 (by decide),(a3' trivial)]))
    (IPR.mulN (IPR.var (by rw [l4 5 (by decide),(f5 trivial)])) (IPR.var (a4' trivial)) (hsL _ (by
      have := Nat.mul_div_le res sd; omega))) (Nat.mul_div_le res sd) (hsL _ (by omega)))
    (IPR.mulN (IPR.var (by rw [l4 5 (by decide),(f5 trivial)])) (IPR.var (by rw [l4 1 (by decide),(f1 trivial)]))
      (hsL _ (by omega))) (hsL _ (by have := Nat.sub_le res (sd*(res/sd)); omega)))
    (show (((res-sd*(res/sd))+sd*j : ℕ) : ℤ) = (zl : ℤ) by rw [hzl,Nat.mod_def]))
    (by dtp) fun σ5 a5 o5 n5 => ?_
  replace a5 : True → _ := fun _ => a5
  refine IEnds.setI (IPR.addN (IPR.var (by rw [o5 27 (by decide),(a4' trivial)]))
    (IPR.mulN (IPR.var (by rw [o5 5 (by decide),l4 5 (by decide),(f5 trivial)]))
      (IPR.var (by rw [o5 0 (by decide),l4 0 (by decide),(f0 trivial)])) (hsL _ (by omega)))
    (hsL _ (by omega))) (by dtp) fun σ6 a6 o6 n6 => ?_
  replace a6 : True → _ := fun _ => a6
  have l6 : ∀ y < 24, σ6.loc y = σ0.loc y := fun y hy => by
    rw [o6 y (by omega),o5 y (by omega),l4 y hy]
  have hqS : q*c.S ≤ nn*nn*c.S := Nat.mul_le_mul_right _ hq.le
  refine IEnds.setI (IPR.addN (IPR.var (by rw [l6 21 (by decide),(f21 trivial)]))
    (IPR.mulN (IPR.var (by rw [o6 24 (by decide),o5 24 (by decide),o4 24 (by decide),
      o3 24 (by decide),o2 24 (by decide),(a1 trivial)])) (IPR.var (by rw [l6 22 (by decide),(f22 trivial)]))
      (hsps _ (by omega))) (hsps _ (by omega))) (by dtp) fun σ7 a7 o7 n7 => ?_
  replace a7 : True → _ := fun _ => a7
  have l7 : ∀ y < 24, σ7.loc y = σ0.loc y := fun y hy => by rw [o7 y (by omega),l6 y hy]
  have g28 : σ7.loc 28 = zl := by rw [o7 28 (by decide),o6 28 (by decide),(a5 trivial)]
  replace g28 : True → _ := fun _ => g28
  have g29 : σ7.loc 29 = zr := by rw [o7 29 (by decide),(a6 trivial)]
  replace g29 : True → _ := fun _ => g29
  have g30 : σ7.loc 30 = ((c.pt+q*c.S : ℕ) : ℤ) := (a7 trivial)
  replace g30 : True → _ := fun _ => g30
  have hmem7 : σ7.mem = σ3.mem := by rw [n7,n6,n5,n4]
  have hA1rw : c.A1 ≤ rw := by omega
  have hM7 : c.Mem σ7.mem r3 := by rw [hmem7]; exact hM3
  have L7 : ∀ y < 24, ∀ z : ℤ, σ0.loc y = z → IPR lim σ7 r3 (v y) z := fun y hy z h =>
    IPR.var (by rw [l7 y hy,h])
  have hzlq : c.G.zl res q = zl := by show res%sd+sd*(q%nn) = zl; rw [hqn,hzl]
  have hzrq : c.G.zr res q = zr := by show res/sd+sd*(q/nn) = zr; rw [hqd',hzr]
  exact l2wp_pair_tail hInst hd c ok hi hj hM7 l7 (g28 trivial) (g29 trivial) (g30 trivial) hzlq hzrq hzl' hzr'
    (fun y hy => by rw [hmem7,n3]; exact hk3 y hy) hs3 (by rw [← hkk]; dtp)

end Procs

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, index stage, pairs: the entry loops

`l2wp_powers`: the powers table `2^t` at `pw`. `l2wp_pairs`: the `n²` pair calls.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem L2wpCfg.RowOk.frame {c : L2wpCfg} {μ μ' : ℕ → ℤ} {q res : ℕ} (h : c.RowOk μ q res)
    (hf : ∀ t < c.S, μ' (c.row q+t) = μ (c.row q+t)) : c.RowOk μ' q res := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := h
  have hS : c.S = 4+4*c.G.k := rfl
  have e0 : μ' (c.row q) = μ (c.row q) := by simpa using hf 0 (by omega)
  refine ⟨by rw [e0]; exact h0,by rw [hf 1 (by omega)]; exact h1,by rw [hf 2 (by omega)]; exact h2,
    by rw [hf 3 (by omega)]; exact h3,fun sd opp st hst => ?_⟩
  have ht := l2wp_tau_lt c.G.k sd opp st hst
  have := hf (4+l2wTau c.G.k sd opp st) (by omega)
  rw [show c.row q+4+l2wTau c.G.k sd opp st = c.row q+(4+l2wTau c.G.k sd opp st) by ring,this,
    show c.row q+(4+l2wTau c.G.k sd opp st) = c.row q+4+l2wTau c.G.k sd opp st by ring]
  exact h4 sd opp st hst

section Loops

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 2000000 in
/-- The powers table: `mem (pw+t) = 2^t` for `t < LP`. -/
theorem l2wp_powers {c : L2wpCfg} {vals : List ℕ} {σ : State} {r0 : Set ℤ} {rest : Stmt}
    {Q : State → Set ℤ → Prop} {T : ℕ} (hR : L2wpRegsAt vals 34 σ.loc)
    (h22 : vals.getD 22 0 = c.LP) (h23 : vals.getD 23 0 = c.pw)
    (hroom : c.pw+c.LP ≤ lim.space) (hsp : (lim.space : ℤ) ≤ lim.word)
    (hwP : ((2^c.LP : ℕ) : ℤ) ≤ lim.word) (hT : 17*c.LP+20 ≤ T)
    (h : ∀ (σ' : State) (r' : Set ℤ), L2wpRegsAt vals 34 σ'.loc →
      (∀ t < c.LP, σ'.mem (c.pw+t) = ((2^t : ℕ) : ℤ) ∧ ((c.pw+t : ℕ) : ℤ) ∈ r') →
      (∀ y, (y < c.pw ∨ c.pw+c.LP ≤ y) → σ'.mem y = σ.mem y) → r0 ⊆ r' →
      IEnds lim P d rest σ' r' (T-(17*c.LP+20)) Q) :
    IEnds lim P d (.set 34 (k 1) ;;
      .for 35 (v 22) (.store (v 23 +' v 35) (v 34) ;; .set 34 (v 34 +' v 34)) ;; rest) σ r0 T Q := by
  have hLP2 : c.LP < 2^c.LP := Nat.lt_two_pow_self
  have hw2 : ∀ y : ℕ, y ≤ 2^c.LP → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hwP
  have hws : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hsp
  refine IEnds.setI (IPR.const (n := 1) (hw2 1 Nat.one_le_two_pow)) (by pcost)
    fun σ1 a1 o1 n1 => ?_
  have R1 : L2wpRegsAt vals 34 σ1.loc := hR.frame fun y hy => o1 y (by omega)
  refine IEnds.thenI (17*c.LP+6) (IEnds.for (i := 35) (hi := v 22) (n := c.LP) (b := 9)
    (Q := fun σ' r' => L2wpRegsAt vals 34 σ'.loc ∧
      (∀ t < c.LP, σ'.mem (c.pw+t) = ((2^t : ℕ) : ℤ) ∧ ((c.pw+t : ℕ) : ℤ) ∈ r') ∧
      (∀ y, (y < c.pw ∨ c.pw+c.LP ≤ y) → σ'.mem y = σ.mem y) ∧ r0 ⊆ r')
    (fun j σ' r' => L2wpRegsAt vals 34 σ'.loc ∧ σ'.loc 34 = ((2^j : ℕ) : ℤ) ∧
      (∀ t < j, σ'.mem (c.pw+t) = ((2^t : ℕ) : ℤ) ∧ ((c.pw+t : ℕ) : ℤ) ∈ r') ∧
      (∀ y, (y < c.pw ∨ c.pw+j ≤ y) → σ'.mem y = σ.mem y) ∧ r0 ⊆ r') ?_ ?_ ?_ ?_
    (hw2 _ hLP2.le) (by pcost)) (by pcost) ?_
  · refine ⟨R1.frame fun y hy => ?_,?_,fun t ht => absurd ht (by omega),
      fun y _ => by simp only; rw [n1],subset_rfl⟩
    · simp only [Function.update_apply,if_neg (show y ≠ 35 by omega)]
    · simp only [Function.update_apply,if_neg (show (34 : ℕ) ≠ 35 by decide),a1]; norm_num
  · rintro j σ' r' hj h35 ⟨Rj,l34,hv,hf,hs⟩
    refine IEnds.storeI (b := c.pw+j) (IPR.addN (Rj.ipr 23 (by decide) (by decide) h23)
      (IPR.var h35) (hws _ (by omega))) (IPR.var l34) (by omega) (by pcost)
      fun σa la ma fa => ?_
    have l34' : σa.loc 34 = ((2^j : ℕ) : ℤ) := by rw [la]; exact l34
    have h2j : 2^(j+1) ≤ 2^c.LP := Nat.pow_le_pow_right (by norm_num) hj
    refine IEnds.setLP (IPR.eq (IPR.addN (IPR.var l34') (IPR.var l34') (hw2 _ (by
      rw [pow_succ] at h2j; omega))) (z' := ((2^(j+1) : ℕ) : ℤ)) (by rw [pow_succ]; push_cast; ring)) (by pcost)
      fun σb lb ob mb => ?_
    refine ⟨by rw [ob 35 (by decide),la]; exact h35,Rj.frame fun y hy => ?_,?_,
      fun t ht => ?_,fun y hy => ?_,hs.trans (Set.subset_insert _ _)⟩
    · simp only [Function.update_apply,if_neg (show y ≠ 35 by omega)]
      rw [ob y (by omega),la]
    · simp only [Function.update_apply,if_neg (show (34 : ℕ) ≠ 35 by decide)]; exact lb
    · simp only
      rw [mb]
      by_cases htj : t = j
      · subst htj; exact ⟨ma,Set.mem_insert _ _⟩
      · rw [fa _ (by omega)]
        exact ⟨(hv t (by omega)).1,Set.mem_insert_of_mem _ (hv t (by omega)).2⟩
    · simp only
      rw [mb,fa _ (by omega)]
      exact hf y (by omega)
  · rintro σ' r' - ⟨Rj,-,hv,hf,hs⟩
    exact ⟨Rj,hv,hf,hs⟩
  · rintro j σ' r' hj h35 ⟨Rj,-⟩
    exact Rj.ipr 22 (by decide) (by decide) h22
  · rintro σ' r' ⟨Rq,hv,hf,hs⟩
    refine (h σ' r' Rq hv (fun y hy => by rw [hf y hy]) hs).mono (by pcost) (fun _ _ h => h)

theorem L2wpCfg.row_lt (c : L2wpCfg) {q q' t : ℕ} (hq : q < q') (ht : t < c.S) :
    c.row q+t < c.row q' := by
  have : (q+1)*c.S ≤ q'*c.S := Nat.mul_le_mul_right _ hq
  simp only [L2wpCfg.row]; rw [Nat.succ_mul] at this; omega

theorem L2wpCfg.row_E (c : L2wpCfg) {q t : ℕ} (hq : q < c.G.n*c.G.n) (ht : t < c.S) :
    c.pt ≤ c.row q+t ∧ c.row q+t < c.E := by
  have := c.row_lt hq ht
  simp only [L2wpCfg.row, L2wpCfg.E, L2wpCfg.rc] at this ⊢; omega

theorem L2wpCfg.Mem.frame {c : L2wpCfg} (ok : c.Ok lim) {μ μ' : ℕ → ℤ} {r r' : Set ℤ}
    (h : c.Mem μ r) (hf : ∀ y < c.A1, μ' y = μ y) (hr : r ⊆ r') : c.Mem μ' r' := by
  obtain ⟨h1,h2,h3,h4⟩ := h
  have hsrt := ok.srt
  have hxi := ok.xi
  have hab := ok.ab
  have hA : c.A1 = c.pw+c.LP := rfl
  refine ⟨fun t ht => ?_,fun i hi j hj => ?_,fun b hb => ?_,fun q hq => hr (h4 q hq)⟩
  · rw [hf _ (by omega)]; exact ⟨(h1 t ht).1,hr (h1 t ht).2⟩
  · have : i*c.G.W+j < c.G.k*c.G.W := by
      have := Nat.mul_le_mul_right c.G.W (show i+1 ≤ c.G.k by omega)
      rw [Nat.succ_mul] at this; omega
    rw [hf _ (by omega)]; exact ⟨(h2 i hi j hj).1,hr (h2 i hi j hj).2⟩
  · rw [hf _ (by omega)]; exact ⟨(h3 b hb).1,hr (h3 b hb).2⟩

/-- The time of the pair loops. -/
def l2wpLoopTime (c : L2wpCfg) : ℕ :=
  c.G.n*(1+(c.G.n*(1+(l2wpPairTime c.U c.LP c.G.k+26)+7)+1+5)+7)+1+5

set_option maxHeartbeats 4000000 in
/-- The pair loops: row `q` of the table for every `q < n²`. -/
theorem l2wp_pairs {b : ℕ} (hInst : Installed P b (l2wipLib b)) (hd : d+2 < lim.depth)
    {c : L2wpCfg} (ok : c.Ok lim) {rr lay stop s Mm a L : ℕ} {σ : State} {r0 : Set ℤ}
    {rest : Stmt} {Q : State → Set ℤ → Prop} {T : ℕ}
    (hR : L2wpRegsAt (l2wpRegs c rr lay stop s Mm a L) 34 σ.loc) (hM : c.Mem σ.mem r0)
    (hV : ∀ q < c.G.n*c.G.n, |σ.mem (c.ab+q)| ≤ (c.U : ℤ)) (hT : l2wpLoopTime c ≤ T)
    (h : ∀ (σ' : State) (r' : Set ℤ), L2wpRegsAt (l2wpRegs c rr lay stop s Mm a L) 34 σ'.loc →
      (∀ y < c.A1, σ'.mem y = σ.mem y) → r0 ⊆ r' →
      (∀ q < c.G.n*c.G.n, c.RowOk σ'.mem q ((σ.mem (c.ab+q)%(c.p : ℤ)).toNat)) →
      (∀ q < c.G.n*c.G.n, ∀ t < c.S, ((c.row q+t : ℕ) : ℤ) ∈ r') →
      IEnds lim P d rest σ' r' (T-l2wpLoopTime c) Q) :
    IEnds lim P d (.for 36 (v 8) (.for 37 (v 8) (.call (b+13) l2wpPairArgs 38)) ;; rest)
      σ r0 T Q := by
  have hroom := ok.room
  have hsp := ok.sp
  have hab := ok.ab
  have hn1 := ok.n1
  have hA : c.A1 = c.pw+c.LP := rfl
  have hnn : c.G.n ≤ c.G.n*c.G.n := Nat.le_mul_of_pos_left _ (by omega)
  have hpwE : c.pw ≤ c.E := by
    simp only [L2wpCfg.E,L2wpCfg.rc,L2wpCfg.pt,L2wpCfg.CB,L2wpCfg.MB,L2wpCfg.B2,L2wpCfg.A2,
      L2wpCfg.A1]; omega
  have hnw : ((c.G.n : ℕ) : ℤ) ≤ lim.word := by
    have : ((c.G.n : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show c.G.n ≤ lim.space by omega)
    omega
  have hd' : d+1+1 < lim.depth := by omega
  -- the invariant shared by both loops: rows `q < m` are done
  let I : ℕ → State → Set ℤ → Prop := fun m σ' r' =>
    L2wpRegsAt (l2wpRegs c rr lay stop s Mm a L) 34 σ'.loc ∧ (∀ y < c.A1, σ'.mem y = σ.mem y) ∧
      r0 ⊆ r' ∧ (∀ q < m, c.RowOk σ'.mem q ((σ.mem (c.ab+q)%(c.p : ℤ)).toNat)) ∧
      (∀ q < m, ∀ t < c.S, ((c.row q+t : ℕ) : ℤ) ∈ r')
  refine IEnds.thenI (l2wpLoopTime c) (IEnds.for (i := 36) (hi := v 8) (n := c.G.n)
    (b := c.G.n*(1+(l2wpPairTime c.U c.LP c.G.k+26)+7)+1+5)
    (Q := fun σ' r' => I (c.G.n*c.G.n) σ' r')
    (fun i σ' r' => I (i*c.G.n) σ' r') ?_ ?_ ?_ ?_ hnw (by simp only [l2wpLoopTime,Expr.cost]; omega))
    hT ?_
  · refine ⟨hR.frame fun y hy => ?_,fun y _ => rfl,subset_rfl,fun q hq => absurd hq (by omega),
      fun q hq => absurd hq (by omega)⟩
    simp only [Function.update_apply,if_neg (show y ≠ 36 by omega)]
  · rintro i σi ri hi l36 Ii
    refine (IEnds.for (i := 37) (hi := v 8) (n := c.G.n)
      (b := l2wpPairTime c.U c.LP c.G.k+26)
      (Q := fun σ' r' => σ'.loc 36 = i ∧
        I ((i+1)*c.G.n) { σ' with loc := Function.update σ'.loc 36 ((i : ℤ)+1) } r')
      (fun j σ' r' => σ'.loc 36 = i ∧ I (i*c.G.n+j) σ' r') ?_ ?_ ?_ ?_ hnw
      (by simp only [Expr.cost]; omega))
    · obtain ⟨Rq,hf,hs,hok,hlv⟩ := Ii
      refine ⟨by simp only [Function.update_apply,if_neg (show (36 : ℕ) ≠ 37 by decide)]; exact l36,
        Rq.frame fun y hy => ?_,hf,hs,fun q hq => hok q (by omega),fun q hq => hlv q (by omega)⟩
      simp only [Function.update_apply,if_neg (show y ≠ 37 by omega)]
    · rintro j σj rj hj l37 ⟨l36',Rq,hf,hs,hok,hlv⟩
      have hq : i*c.G.n+j < c.G.n*c.G.n := by
        have := Nat.mul_le_mul_right c.G.n (show i+1 ≤ c.G.n by omega)
        rw [Nat.succ_mul] at this; omega
      have hab' : c.ab+(i*c.G.n+j) < c.A1 := by omega
      have hM' : c.Mem σj.mem rj := hM.frame ok hf hs
      have hV' : |σj.mem (c.ab+(i*c.G.n+j))| ≤ (c.U : ℤ) := by rw [hf _ hab']; exact hV _ hq
      have hargs := IPR.args (lim := lim) (σ := σj) (r := rj) (es := l2wpPairArgs)
        (zs := c.pairVals i j) (.cons (IPR.var l36') (.cons (IPR.var l37) (.cons (Rq.ipr 8 (by decide) (by decide) (w := c.G.n) rfl) (.cons (Rq.ipr 9 (by decide) (by decide) (w := c.ab) rfl) (.cons (Rq.ipr 11 (by decide) (by decide) (w := c.p) rfl) (.cons (Rq.ipr 16 (by decide) (by decide) (w := c.G.side) rfl) (.cons (Rq.ipr 19 (by decide) (by decide) (w := c.G.width) rfl) (.cons (Rq.ipr 18 (by decide) (by decide) (w := c.G.K4) rfl) (.cons (Rq.ipr 17 (by decide) (by decide) (w := c.G.K2) rfl) (.cons (Rq.ipr 14 (by decide) (by decide) (w := c.G.k) rfl) (.cons (Rq.ipr 13 (by decide) (by decide) (w := c.G.W) rfl) (.cons (Rq.ipr 20 (by decide) (by decide) (w := c.G.Win) rfl) (.cons (Rq.ipr 22 (by decide) (by decide) (w := c.LP) rfl) (.cons (Rq.ipr 23 (by decide) (by decide) (w := c.pw) rfl) (.cons (Rq.ipr 5 (by decide) (by decide) (w := c.srt) rfl) (.cons (Rq.ipr 6 (by decide) (by decide) (w := c.xi) rfl) (.cons (Rq.ipr 24 (by decide) (by decide) (w := c.A1) rfl) (.cons (Rq.ipr 25 (by decide) (by decide) (w := c.A2) rfl) (.cons (Rq.ipr 26 (by decide) (by decide) (w := c.B2) rfl) (.cons (Rq.ipr 27 (by decide) (by decide) (w := c.MB) rfl) (.cons (Rq.ipr 28 (by decide) (by decide) (w := c.CB) rfl) (.cons (Rq.ipr 29 (by decide) (by decide) (w := c.pt) rfl) (.cons (Rq.ipr 30 (by decide) (by decide) (w := c.S) rfl) (.cons (Rq.ipr 33 (by decide) (by decide) (w := c.E) rfl) .nil))))))))))))))))))))))))
      refine IEnds.call (l2wp_pair_imeets (d := d+1) hInst hd' c ok hM' hi hj hV') hargs.1
        hargs.2.1 hargs.2.2 (by omega) (by simp only [l2wpPairArgs,Expr.cost,List.map_cons,
          List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
      rintro ret μ' r' ⟨hrow,hfr,hsr,hlr⟩
      have e38 : ∀ y, y ≠ 38 → Function.update σj.loc 38 ret y = σj.loc y := fun y hy => by
        simp only [Function.update_apply,if_neg hy]
      refine ⟨by simp only; rw [e38 _ (by decide)]; exact l37,?_,Rq.frame fun y hy => ?_,
        fun y hy => ?_,hs.trans hsr,fun q hq => ?_,fun q hq t ht => ?_⟩
      · simp only [Function.update_apply,if_neg (show (36 : ℕ) ≠ 37 by decide)]
        simpa using l36'
      · simp only [Function.update_apply,if_neg (show y ≠ 37 by omega),if_neg (show y ≠ 38 by omega)]
      · simp only; rw [hfr y (Or.inl hy),hf y hy]
      · simp only
        by_cases hqe : q = i*c.G.n+j
        · subst hqe; rw [← hf _ hab']; exact hrow
        · refine (hok q (by omega)).frame fun t ht => ?_
          have h1 := c.row_lt (show q < i*c.G.n+j by omega) ht
          have h2 := c.row_E (show q < c.G.n*c.G.n by omega) ht
          exact hfr _ (Or.inr ⟨h2.1,h2.2,Or.inl h1⟩)
      · by_cases hqe : q = i*c.G.n+j
        · subst hqe; exact hlr t ht
        · exact hsr (hlv q (by omega) t ht)
    · rintro σj rj l37 ⟨l36',Rq,hf,hs,hok,hlv⟩
      refine ⟨l36',Rq.frame fun y hy => ?_,hf,hs,fun q hq => hok q (by rw [Nat.succ_mul] at hq; omega),
        fun q hq => hlv q (by rw [Nat.succ_mul] at hq; omega)⟩
      simp only [Function.update_apply,if_neg (show y ≠ 36 by omega)]
    · rintro j σj rj - - ⟨-,Rq,-⟩
      exact Rq.ipr 8 (by decide) (by decide) rfl
  · rintro σi ri - Ii
    exact Ii
  · rintro i σi ri - - ⟨Rq,-⟩
    exact Rq.ipr 8 (by decide) (by decide) rfl
  · rintro σ' r' ⟨Rq,hf,hs,hok,hlv⟩
    exact h σ' r' Rq hf hs hok hlv

set_option maxHeartbeats 2000000 in
/-- The record `[E, srt, xi, lay, B, pt]` at `rc`, and `loc 0 = rc`. -/
theorem l2wp_emit {c : L2wpCfg} {rr lay stop s Mm a L : ℕ} {σ : State} {r0 : Set ℤ}
    (hR : L2wpRegsAt (l2wpRegs c rr lay stop s Mm a L) 34 σ.loc) (hE : c.E ≤ lim.space)
    (hsp : (lim.space : ℤ) ≤ lim.word) :
    IEnds lim P d (selectorArenaEmit (v 32) 0 l2wpRecExprs ;; .set 0 (v 32)) σ r0 60
      (fun σ' r' => σ'.loc 0 = (c.rc : ℤ) ∧ (∀ y < c.rc, σ'.mem y = σ.mem y) ∧ r0 ⊆ r' ∧
        Seg σ'.mem c.rc [(c.E : ℤ),(c.srt : ℤ),(c.xi : ℤ),(lay : ℤ),(c.Bc : ℤ),(c.pt : ℤ)] ∧
        oracleLightDenseSpan r' c.rc 6) := by
  have hw : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hsp
  have hE6 : c.E = c.rc+6 := rfl
  simp only [selectorArenaEmit,l2wpRecExprs,Nat.reduceAdd]
  refine IEnds.thenI 50 (Q₁ := fun σ' r' => L2wpRegsAt (l2wpRegs c rr lay stop s Mm a L) 34 σ'.loc ∧
    (∀ y < c.rc, σ'.mem y = σ.mem y) ∧ r0 ⊆ r' ∧
    Seg σ'.mem c.rc [(c.E : ℤ),(c.srt : ℤ),(c.xi : ℤ),(lay : ℤ),(c.Bc : ℤ),(c.pt : ℤ)] ∧
    oracleLightDenseSpan r' c.rc 6) ?_ (by norm_num) ?_
  refine IEnds.storeI (b := c.rc+0) (IPR.addN (hR.ipr 32 (by decide) (by decide) (w := c.rc) rfl)
    (IPR.const (hw 0 (by omega))) (hw _ (by omega))) (hR.ipr 33 (by decide) (by decide) (w := c.E) rfl)
    (by omega) (by simp only [Expr.cost]; omega) fun σ1 l1 m1 f1 => ?_
  have R1 : L2wpRegsAt (l2wpRegs c rr lay stop s Mm a L) 34 σ1.loc := by rw [l1]; exact hR
  refine IEnds.storeI (b := c.rc+1) (IPR.addN (R1.ipr 32 (by decide) (by decide) (w := c.rc) rfl)
    (IPR.const (hw 1 (by omega))) (hw _ (by omega))) (R1.ipr 5 (by decide) (by decide) (w := c.srt) rfl)
    (by omega) (by simp only [Expr.cost]; omega) fun σ2 l2 m2 f2 => ?_
  have R2 : L2wpRegsAt (l2wpRegs c rr lay stop s Mm a L) 34 σ2.loc := by rw [l2]; exact R1
  refine IEnds.storeI (b := c.rc+2) (IPR.addN (R2.ipr 32 (by decide) (by decide) (w := c.rc) rfl)
    (IPR.const (hw 2 (by omega))) (hw _ (by omega))) (R2.ipr 6 (by decide) (by decide) (w := c.xi) rfl)
    (by omega) (by simp only [Expr.cost]; omega) fun σ3 l3 m3 f3 => ?_
  have R3 : L2wpRegsAt (l2wpRegs c rr lay stop s Mm a L) 34 σ3.loc := by rw [l3]; exact R2
  refine IEnds.storeI (b := c.rc+3) (IPR.addN (R3.ipr 32 (by decide) (by decide) (w := c.rc) rfl)
    (IPR.const (hw 3 (by omega))) (hw _ (by omega))) (R3.ipr 3 (by decide) (by decide) (w := lay) rfl)
    (by omega) (by simp only [Expr.cost]; omega) fun σ4 l4 m4 f4 => ?_
  have R4 : L2wpRegsAt (l2wpRegs c rr lay stop s Mm a L) 34 σ4.loc := by rw [l4]; exact R3
  refine IEnds.storeI (b := c.rc+4) (IPR.addN (R4.ipr 32 (by decide) (by decide) (w := c.rc) rfl)
    (IPR.const (hw 4 (by omega))) (hw _ (by omega))) (R4.ipr 7 (by decide) (by decide) (w := c.Bc) rfl)
    (by omega) (by simp only [Expr.cost]; omega) fun σ5 l5 m5 f5 => ?_
  have R5 : L2wpRegsAt (l2wpRegs c rr lay stop s Mm a L) 34 σ5.loc := by rw [l5]; exact R4
  refine IEnds.storeI (b := c.rc+5) (IPR.addN (R5.ipr 32 (by decide) (by decide) (w := c.rc) rfl)
    (IPR.const (hw 5 (by omega))) (hw _ (by omega))) (R5.ipr 29 (by decide) (by decide) (w := c.pt) rfl)
    (by omega) (by simp only [Expr.cost]; omega) fun σ6 l6 m6 f6 => ?_
  have R6 : L2wpRegsAt (l2wpRegs c rr lay stop s Mm a L) 34 σ6.loc := by rw [l6]; exact R5
  refine IEnds.setLP (IPR.const (n := 0) (hw 0 (by omega))) (by simp only [Expr.cost]; omega)
    fun σ7 a7 o7 n7 => ⟨fun y h1 h2 => by rw [o7 y (by omega)]; exact R6 y h1 h2,fun y hy => ?_,?_,
      fun i hi => ?_,fun i h0 h1 => ?_⟩
  · rw [n7,f6 _ (by omega),f5 _ (by omega),f4 _ (by omega),f3 _ (by omega),f2 _ (by omega),
      f1 _ (by omega)]
  · intro z hz
    simp only [Set.mem_insert_iff]; tauto
  · rw [n7]
    simp only [List.length_cons,List.length_nil] at hi
    interval_cases i
    · show σ6.mem (c.rc+0) = _; rw [f6 _ (by omega),f5 _ (by omega),f4 _ (by omega),f3 _ (by omega),f2 _ (by omega),m1]; rfl
    · show σ6.mem (c.rc+1) = _; rw [f6 _ (by omega),f5 _ (by omega),f4 _ (by omega),f3 _ (by omega),m2]; rfl
    · show σ6.mem (c.rc+2) = _; rw [f6 _ (by omega),f5 _ (by omega),f4 _ (by omega),m3]; rfl
    · show σ6.mem (c.rc+3) = _; rw [f6 _ (by omega),f5 _ (by omega),m4]; rfl
    · show σ6.mem (c.rc+4) = _; rw [f6 _ (by omega),m5]; rfl
    · show σ6.mem (c.rc+5) = _; rw [m6]; rfl
  · have : i.toNat < 6 := by omega
    rw [show c.rc+i = ((c.rc+i.toNat : ℕ) : ℤ) by push_cast; omega]
    simp only [Set.mem_insert_iff]
    interval_cases h : i.toNat <;> simp
  rintro σ' r' ⟨R',hf,hs,hseg,hsp'⟩
  refine IEnds.setLP (R'.ipr 32 (by decide) (by decide) (w := c.rc) rfl)
    (by simp only [Expr.cost]; omega) fun σ8 a8 o8 n8 => ⟨a8,fun y hy => by rw [n8,hf y hy],hs,
      by rw [n8]; exact hseg,hsp'⟩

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
# L2 index stage, buckets: the stage `frontierL2WI_buckets`

For each `(side, opp, start)` (round `τ = l2wTau k side opp start < 4k`) the body codes every
pair `q < n²` by `l2wSigCode R (l2wPairSig q side opp start)` (`R = 2^{16b}`, `b = ⌈log₂ 2n⌉`),
writes the `T = 80b` bits of the codes, sorts `[0,n²)` by them with the binary radix sort, and
scans the sorted codes for the bucket breaks. The need is `2¹²·(n+1)³` cells and depth 2; the
clock is `10⁷·l2LayEnv 2`, inside the envelope by `l2LayEnv_le 2`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- Need of the buckets stage: `2¹²·(n+1)³` cells, depth 2. -/
def l2wbkNeed (pars : List ℕ) : Need := ⟨0,2^12*(parN pars+1)^3,2⟩

theorem l2wbkNeed_poly : PolyNeedN l2wbkNeed := by
  refine ⟨12,3,fun pars => ⟨Nat.zero_le _,?_,?_⟩⟩
  · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (oracleParam_le_prod pars 0) 3)
  · have : 1 ≤ (pars.map (·+1)).prod := le_trans (by omega) (oracleParam_le_prod pars 0)
    have h1 : 1 ≤ (pars.map (·+1)).prod^3 := Nat.one_le_pow _ _ this
    show 2 ≤ 2^12*_
    have : 2 ≤ 2^12 := by norm_num
    exact le_trans this (Nat.le_mul_of_pos_right _ h1)

/-- Clock of the buckets stage off the regular set. -/
def l2wbkG (pars : List ℕ) : ℕ := 10^7*l2LayEnv 2 pars

theorem l2wbk_time_arith {N G b T M K k : ℕ} (hG : 1 ≤ G) (hb : b ≤ 2*G) (hT : T = 80*b)
    (hM : M ≤ G) (hK : K ≤ 11*G) (hk : k ≤ 10*G) :
    12*M+10*K+14*b+18*T+400+(4*k*((N*(160*T+400)+220*T+400)+10)+8)+200 ≤
      1500000*((N+1)*G^2) := by
  subst hT
  have hNG : N ≤ N*G := Nat.le_mul_of_pos_right _ hG
  have hR : N*(160*(80*b)+400)+220*(80*b)+400+10 ≤ (N+1)*(36010*G) := by
    have e1 : N*(160*(80*b)+400) = 12800*(N*b)+400*N := by ring
    have e2 : (N+1)*(36010*G) = 36010*(N*G)+36010*G := by ring
    have : N*b ≤ N*(2*G) := Nat.mul_le_mul_left _ hb
    have e3 : N*(2*G) = 2*(N*G) := by ring
    omega
  have h4 : 4*k*((N*(160*(80*b)+400)+220*(80*b)+400)+10) ≤ (40*G)*((N+1)*(36010*G)) :=
    Nat.mul_le_mul (by omega) hR
  have e4 : (40*G)*((N+1)*(36010*G)) = 1440400*((N+1)*G^2) := by ring
  have hG2 : G ≤ (N+1)*G^2 := by
    calc G ≤ G^2 := Nat.le_self_pow (by norm_num) G
      _ ≤ (N+1)*G^2 := Nat.le_mul_of_pos_left _ (by omega)
  have h1 : 1 ≤ (N+1)*G^2 := le_trans hG hG2
  omega

set_option maxHeartbeats 16000000 in
theorem l2wbk_main (ps : PlanStage) : Nonempty (L2Stage (L2WICols ps) (L2WIBuckets ps)) := by
  obtain ⟨Cenv,Nenv,hEnv⟩ := l2LayEnv_le 2
  refine ⟨{
    lib := l2wbkLib
    entry := 0
    K := 10^7*Cenv
    N := Nenv
    g := l2wbkG
    need := l2wbkNeed
    need_poly := l2wbkNeed_poly
    spec := ?_ }⟩
  intro base P hInst lim d x _ hp hn source plan gh mem live r fr hPre hOk
  obtain ⟨hb0,-⟩ := l2wbkLib_get hInst
  obtain ⟨hLaid,hlr,srt,xi,pt,ct,hseg,hspan,hrfr,hsrt,hxi,hpt,hct,hSorted,hGamma,hTab,hCols⟩ := hPre
  have hLaid' := hLaid
  obtain ⟨hIn,hCtx,hCtxL,hStopLay,hLayL,hdr,ragged,lengths,-,-,-,h10,-⟩ := hLaid'
  obtain ⟨hI,-,-,-⟩ := hIn
  obtain ⟨-,hs1,hsn,hp1⟩ := hI.pre
  have hFit := hI.guard.2
  have hn1 : 1 ≤ x.n := hn
  obtain ⟨-,hW11,hMW,h4Mx,h2W,-,-,-⟩ := pcLayout_size x hp hn hs1 hFit
  have hWord : ((2*x.n : ℕ) : ℤ)^132 ≤ lim.word := by push_cast; exact hI.word
  have hSW : (lim.space : ℤ) ≤ lim.word := hI.space
  have hcellsOk : fr+2^12*(x.n+1)^3 ≤ lim.space := hOk.cells
  have hdepthOk : d+2 ≤ lim.depth := hOk.depth
  -- word bounds
  have h2n : 2 ≤ 2*x.n := by omega
  have hPow : ∀ j, (2*x.n)^j ≤ (2*x.n)^132 → (((2*x.n)^j : ℕ) : ℤ) ≤ lim.word := fun j hj => by
    have : (((2*x.n)^j : ℕ) : ℤ) ≤ (((2*x.n)^132 : ℕ) : ℤ) := by exact_mod_cast hj
    push_cast at this hWord ⊢; linarith
  have hW20 : ∀ z, z ≤ 2^20*(x.n+1)^2 → (z : ℤ) ≤ lim.word := by
    intro z hz
    have h1 : 2^20*(x.n+1)^2 ≤ (2*x.n)^22 := by
      calc 2^20*(x.n+1)^2 ≤ (2*x.n)^20*(2*x.n)^2 :=
            Nat.mul_le_mul (Nat.pow_le_pow_left h2n 20) (Nat.pow_le_pow_left (by omega) 2)
        _ = (2*x.n)^22 := by rw [← pow_add]
    have h2 : (2*x.n)^22 ≤ (2*x.n)^132 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have := hPow 22 h2
    have : (z : ℤ) ≤ (((2*x.n)^22 : ℕ) : ℤ) := by exact_mod_cast hz.trans h1
    linarith
  -- the scalars
  set M := mid x hp with hMdef
  set k := outer x hp with hkdef
  set b := Nat.clog 2 (2*x.n) with hbdef
  have hpcW : pcW x hp = M+k := rfl
  obtain ⟨hKiff,hK11,hMK⟩ := pcCeil_facts M (pcW x hp) (pcW_eq x hp)
  have hb1 : 1 ≤ b := by
    rw [hbdef]; exact (Nat.lt_clog_iff_pow_lt (by norm_num)).mpr (by simp; omega)
  have h2b : 2*x.n ≤ 2^b := Nat.le_pow_clog (by norm_num) _
  have h2b' : 2^b ≤ 2*(2*x.n) := by
    rcases Nat.lt_or_ge 1 b with hb|hb
    · have := (Nat.lt_clog_iff_pow_lt (b := 2) (x := 2*x.n) (y := b-1) (by norm_num)).mp (by omega)
      have e : 2^b = 2*2^(b-1) := by rw [← pow_succ']; congr 1; omega
      omega
    · have : b = 1 := by omega
      rw [this]; omega
  have hbn : b ≤ 2*x.n := by
    rw [hbdef]; exact Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le
  have hblog : b ≤ Nat.log 2 x.n+2 := by
    rw [hbdef]; apply Nat.clog_le_of_le_pow
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) x.n
    rw [pow_succ] at this ⊢; rw [pow_succ]; omega
  have hMn : M ≤ 2*x.n := (Nat.lt_pow_self (by norm_num : 1 < 4)).le.trans h4Mx
  -- 2^T ≤ word
  have hTw : ((2^(80*b) : ℕ) : ℤ) ≤ lim.word := by
    rcases Nat.lt_or_ge x.n 2 with hn2|hn2
    · have hx1 : x.n = 1 := by omega
      have hb_1 : b = 1 := by
        rw [hbdef,hx1,show 2*1 = 2^1 by norm_num,Nat.clog_pow _ _ (by norm_num)]
      rw [hb_1]
      have h1 := hPow 132 le_rfl
      have h80 : ((2^(80*1) : ℕ) : ℤ) ≤ (((2*x.n)^132 : ℕ) : ℤ) := by rw [hx1]; norm_num
      linarith
    · have hle : 2^(80*b) ≤ (2*x.n)^132 := by
        rw [pow_mul']
        calc (2^b)^80 ≤ (2*(2*x.n))^80 := Nat.pow_le_pow_left h2b' 80
          _ = 2^80*(2*x.n)^80 := by rw [mul_pow]
          _ ≤ (2*x.n)^52*(2*x.n)^80 := by
              refine Nat.mul_le_mul_right _ ?_
              calc 2^80 ≤ 4^52 := by norm_num
                _ ≤ (2*x.n)^52 := Nat.pow_le_pow_left (by omega) 52
          _ = (2*x.n)^132 := by rw [← pow_add]
      have := hPow 132 le_rfl
      have : (((2^(80*b) : ℕ)) : ℤ) ≤ (((2*x.n)^132 : ℕ) : ℤ) := by exact_mod_cast hle
      linarith
  -- the configuration
  obtain ⟨c,hc⟩ : ∃ c : L2wbkCfg, c = ⟨r,fr,gh.lay,gh.stop,x.n,pt,M,k,b⟩ := ⟨_,rfl⟩
  have cr : c.r = r := by rw [hc]
  have cfr : c.fr = fr := by rw [hc]
  have clay : c.lay = gh.lay := by rw [hc]
  have cst : c.stop = gh.stop := by rw [hc]
  have cn : c.n = x.n := by rw [hc]
  have cpt : c.pt = pt := by rw [hc]
  have cM : c.M = M := by rw [hc]
  have ck : c.k = k := by rw [hc]
  have cb : c.b = b := by rw [hc]
  have cN : c.N = x.n*x.n := by simp only [L2wbkCfg.N,cn]
  have cT : c.T = 80*b := by simp only [L2wbkCfg.T,cb]
  have cS : c.S = l2wPairStride x hp := by
    show 4+4*c.k = 4+4*outer x hp; rw [ck]
  have cR : c.R = 2^(16*b) := by simp only [L2wbkCfg.R,cb]
  -- the cells
  have hk10 : k ≤ 10*M := by omega
  have htopE : c.top+8 ≤ fr+2^12*(x.n+1)^3 := by
    have e : c.top+8 = fr+80*b+12*k+(x.n*x.n)*(80*b)+4*k*(3*(x.n*x.n)+4)+8 := by
      simp only [L2wbkCfg.top,L2wbkCfg.P0,L2wbkCfg.dig,L2wbkCfg.bt,L2wbkCfg.Z,cN,cT,cfr,ck] <;> ring
    rw [e]
    set m := x.n+1
    have hm1 : x.n+1 = m := rfl
    have hbm : b ≤ 2*m := by omega
    have hkm : k ≤ 20*m := by omega
    have hnm : x.n ≤ m := by omega
    have a1 : (x.n*x.n)*(80*b) ≤ 160*m^3 := by
      calc (x.n*x.n)*(80*b) ≤ (m*m)*(80*(2*m)) := Nat.mul_le_mul (Nat.mul_le_mul hnm hnm) (by omega)
        _ = 160*m^3 := by ring
    have a2 : 4*k*(3*(x.n*x.n)+4) ≤ 560*m^3 := by
      calc 4*k*(3*(x.n*x.n)+4) ≤ (80*m)*(7*(m*m)) := Nat.mul_le_mul (by omega) (by
        have hmm : x.n*x.n ≤ m*m := Nat.mul_le_mul hnm hnm
        have hm0 : 1 ≤ m*m := Nat.mul_pos (by omega) (by omega)
        omega)
        _ = 560*m^3 := by ring
    have a3 : m ≤ m^3 := by
      calc m = m^1 := (pow_one m).symm
        _ ≤ m^3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have hroom : c.top+8 ≤ lim.space := htopE.trans hcellsOk
  have hTab' := hTab
  obtain ⟨-,hTabTop,-⟩ := hTab'
  have ok : c.Ok lim := by
    refine ⟨hSW,hroom,by rw [cT]; exact hTw,by rw [cn]; exact hn1,by rw [cb]; exact hb1,?_,?_⟩
    · rw [cpt,cN,cS,cfr]; omega
    · exact hW20 10000 (by
        calc 10000 ≤ 2^20*1 := by norm_num
          _ ≤ 2^20*(x.n+1)^2 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega)))
  -- the table facts
  have hR16 : (2*x.n)^16 ≤ c.R := by rw [cR,pow_mul']; exact Nat.pow_le_pow_left h2b 16
  have h2n16 : 2*x.n ≤ (2*x.n)^16 := Nat.le_self_pow (by norm_num) _
  obtain ⟨tab,hcode,-⟩ := l2wbk_tab_of (hn := hn) (source := source) c (by rw [ck]) cN
    (by
      have : x.n*x.p ≤ (2*x.n)*(2*x.n) := Nat.mul_le_mul (by omega) (by have := hI.guard.1.1.1; omega)
      have h2 : (2*x.n)*(2*x.n) ≤ (2*x.n)^16 := by
        rw [← pow_two]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
      omega)
    (by rw [← hpcW]; exact h2W.trans ((Nat.pow_le_pow_right (by omega) (by norm_num)).trans hR16))
    (by
      have : 4^(k+k) ≤ (2^pcW x hp)^4 := by
        rw [← pow_mul,show (4 : ℕ) = 2^2 by norm_num,← pow_mul,hpcW]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      calc 4^(k+k) ≤ (2^pcW x hp)^4 := this
        _ ≤ ((2*x.n)^4)^4 := Nat.pow_le_pow_left h2W 4
        _ = (2*x.n)^16 := by rw [← pow_mul]
        _ ≤ c.R := hR16)
    (by rw [cpt]; exact hTab)
  have hlt : ∀ q side opp start, L2wSigLt c.R (l2wPairSig x hp hn source q side opp start) := by
    intro q side opp start
    refine l2wPairSig_lt ?_ ?_ ?_ q side opp start
    · have : x.n*x.p ≤ (2*x.n)*(2*x.n) := Nat.mul_le_mul (by omega) (by have := hI.guard.1.1.1; omega)
      have h2 : (2*x.n)*(2*x.n) ≤ (2*x.n)^16 := by
        rw [← pow_two]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
      omega
    · rw [← hpcW]; exact h2W.trans ((Nat.pow_le_pow_right (by omega) (by norm_num)).trans hR16)
    · have : 4^(k+k) ≤ (2^pcW x hp)^4 := by
        rw [← pow_mul,show (4 : ℕ) = 2^2 by norm_num,← pow_mul,hpcW]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      calc 4^(k+k) ≤ (2^pcW x hp)^4 := this
        _ ≤ ((2*x.n)^4)^4 := Nat.pow_le_pow_left h2W 4
        _ = (2*x.n)^16 := by rw [← pow_mul]
        _ ≤ c.R := hR16
  -- the context words
  have ctxv : ∀ i (hi : i < 14), mem (gh.stop+i) = (passContext x hp gh.fr₀ gh.stop)[i]'(by
      simpa [passContext,slabArgVals,foldedScratchOracleTask] using hi) := fun i hi => hCtx i _
  have e0 : mem gh.stop = x.n := by
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using ctxv 0 (by norm_num)
  have e5 : mem (gh.stop+5) = x.s := by
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using ctxv 5 (by norm_num)
  have e6 : mem (gh.stop+6) = x.p := by
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using ctxv 6 (by norm_num)
  have lv (i : ℕ) (hi : i < 14) : ((gh.stop+i : ℕ) : ℤ) ∈ live := by
    have := hCtxL i (by omega) (by exact_mod_cast hi)
    push_cast; exact this
  have lr : ∀ i < 7, ((r+i : ℕ) : ℤ) ∈ live := fun i hi => by
    have := hspan i (by omega) (by exact_mod_cast hi); push_cast; exact this
  have hrec : ∀ i (hi : i < 7), mem (r+i) =
      [(fr : ℤ),(srt : ℤ),(xi : ℤ),(gh.lay : ℤ),(pcB x hp : ℤ),(pt : ℤ),(ct : ℤ)][i]'(by simpa using hi) :=
    fun i hi => hseg i _
  -- run
  have hRun := l2wbkBody_iends (P := P) (d := d)
    (σ := ⟨frame [0,(r : ℤ),(fr : ℤ)],mem⟩) (r := live) c (s := x.s) (p := x.p) (K := pcW x hp)
    hInst (by omega) ok tab (by rw [cr]; simp [frame]) (by rw [cfr]; simp [frame])
    (by rw [cr,clay]; simpa using hrec 3 (by norm_num))
    (by rw [clay,cst]; exact h10) (by rw [cst,cn]; exact e0) (by rw [cst]; exact e5)
    (by rw [cst]; exact e6) (by rw [cr,cpt]; simpa using hrec 5 (by norm_num))
    (by rw [cr]; exact lr) (by
      rw [clay]
      have := hLayL 10 (by omega) (by norm_num)
      push_cast; exact this)
    (by rw [cst]; simpa using lv 0 (by norm_num)) (by rw [cst]; exact lv 5 (by norm_num))
    (by rw [cst]; exact lv 6 (by norm_num)) (by rw [cr,cfr]; omega) (by rw [clay,cfr]; omega)
    (by rw [cst,cfr]; omega) (by rw [cM]; rfl) (by rw [cM,cn]; exact h4Mx)
    (by rw [cM]; exact hKiff) (by rw [cM]; omega) (by rw [ck,cM,hpcW]; omega)
    (by rw [cb,cn]) (by rw [cn]; exact hW20)
  obtain ⟨out,t,live',hExec,ht,f0,f1,f2,f3,f4,f5⟩ := hRun
  -- the clock
  have hLg : l2Lg (foldedScratchOracleTask.pars x) = Nat.log 2 x.n+M+1 := rfl
  have hG1 : 1 ≤ l2Lg (foldedScratchOracleTask.pars x) := by rw [hLg]; omega
  have hTime : t ≤ 1500000*((x.n*x.n+1)*l2Lg (foldedScratchOracleTask.pars x)^2) := by
    refine ht.trans (le_trans (le_of_eq ?_) (l2wbk_time_arith (N := x.n*x.n) (b := b) (T := 80*b)
      (M := M) (K := pcW x hp) (k := k) hG1 (by rw [hLg]; omega) rfl (by rw [hLg]; omega)
      (by rw [hLg]; omega) (by rw [hLg]; omega)))
    simp only [l2wbkTime,l2wbkPreTime,l2wbkRoundTime,cM,cb,cT,ck,cN]
  have hu1 : 1 ≤ (x.n+x.s-1)/x.s := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hEnvB : (x.n*x.n+1)*l2Lg (foldedScratchOracleTask.pars x)^2 ≤
      l2LayEnv 2 (foldedScratchOracleTask.pars x) := by
    unfold l2LayEnv
    have hreq : l2Req (foldedScratchOracleTask.pars x) = (x.n+x.s-1)/x.s*(x.n*x.n) := rfl
    have hch := lowChannelCount_pos (h2Mid (foldedScratchOracleTask.pars x))
    rw [hreq]
    have : x.n*x.n ≤ (x.n+x.s-1)/x.s*(x.n*x.n) := Nat.le_mul_of_pos_left _ hu1
    calc (x.n*x.n+1)*l2Lg (foldedScratchOracleTask.pars x)^2
        ≤ ((x.n+x.s-1)/x.s*(x.n*x.n)+1)*l2Lg (foldedScratchOracleTask.pars x)^2 :=
          Nat.mul_le_mul_right _ (by omega)
      _ ≤ ((x.n+x.s-1)/x.s*(x.n*x.n)+1)*(l2Lg (foldedScratchOracleTask.pars x)^2*
            lowChannelCount (h2Mid (foldedScratchOracleTask.pars x))) :=
          Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hch)
  have htime : t ≤ l2wbkG (foldedScratchOracleTask.pars x) := by
    unfold l2wbkG; omega
  have hrec' : Seg out.mem c.top (l2wbkRec c mem) := f2
  have hrv : ∀ i (hi : i < 8), out.mem (c.top+i) = (l2wbkRec c mem)[i]'(by simpa [l2wbkRec] using hi) :=
    fun i hi => hrec' i _
  refine ⟨_,hb0,out,t,live',c.top,c.top+8,?_,hExec,f0,?_,by omega,?_,?_,?_,?_,?_⟩
  · unfold h2Clock
    by_cases hreg : h2Regular Nenv (foldedScratchOracleTask.pars x)
    · rw [if_pos hreg]
      have hb := hEnv _ hreg
      have : l2wbkG (foldedScratchOracleTask.pars x) ≤ 10^7*Cenv*(h2Env (foldedScratchOracleTask.pars x)+1) := by
        unfold l2wbkG; rw [mul_assoc]; exact Nat.mul_le_mul_left _ hb
      omega
    · rw [if_neg hreg]; omega
  · simp only [L2wbkCfg.top,L2wbkCfg.P0,L2wbkCfg.dig,L2wbkCfg.bt,cfr]; omega
  · exact htopE
  · simpa [l2wbkRec] using hrv 0 (by norm_num)
  · simpa using f3 0 (by norm_num)
  · intro z hz; rw [f1 z (by rw [cfr]; exact hz)]
  -- the post
  have hkeep : ∀ z < fr, out.mem z = mem z := fun z hz => by
    rw [f1 z (by rw [cfr]; exact hz)]
  have hfrtop : fr ≤ c.top := by simp only [L2wbkCfg.top,L2wbkCfg.P0,L2wbkCfg.dig,L2wbkCfg.bt,cfr]; omega
  have hkr : ∀ z < r, out.mem z = mem z := fun z hz => hkeep z (by omega)
  refine ⟨l2LaidAt_transport' hLaid (fun z hz _ => hkeep z (by omega)) f5,by omega,srt,xi,pt,ct,c.bt,
    ?_,?_,le_rfl,by omega,by omega,by omega,by omega,
    by simp only [L2wbkCfg.bt,cfr]; omega,
    hSorted.transport (fun z hz => hkr z hz) f5 (by omega),
    hGamma.transport (fun z hz => hkr z hz) f5 (by omega),
    hTab.transport (fun z hz => hkr z hz) f5 (by omega),
    hCols.transport (fun z hz => hkr z hz) f5 (by omega),?_⟩
  · intro i hi
    simp only [List.length_cons,List.length_nil] at hi
    have h := hrv i hi
    interval_cases i
    · simpa [l2wbkRec] using h
    · rw [h]; simp only [l2wbkRec,cr,List.getElem_cons_succ,List.getElem_cons_zero]
      simpa using hrec 1 (by norm_num)
    · rw [h]; simp only [l2wbkRec,cr,List.getElem_cons_succ,List.getElem_cons_zero]
      simpa using hrec 2 (by norm_num)
    · simpa [l2wbkRec,clay] using h
    · rw [h]; simp only [l2wbkRec,cr,List.getElem_cons_succ,List.getElem_cons_zero]
      simpa using hrec 4 (by norm_num)
    · simpa [l2wbkRec,cpt] using h
    · rw [h]; simp only [l2wbkRec,cr,List.getElem_cons_succ,List.getElem_cons_zero]
      simpa using hrec 6 (by norm_num)
    · simpa [l2wbkRec] using h
  · intro i h0 h1
    obtain ⟨j,rfl⟩ : ∃ j : ℕ, i = j := ⟨i.toNat,by omega⟩
    have := f3 j (by omega); push_cast at this; exact this
  · have hN1 : 1 ≤ c.N := by rw [cN]; exact Nat.mul_pos (by omega) (by omega)
    exact l2wbk_bucketsAt (hn := hn) (source := source) c mem (by rw [ck]) cN hN1
      (by rw [ck] at hcode ⊢; exact hcode) hlt f4 le_rfl

/-- The buckets stage. -/
theorem frontierL2WI_buckets_done : stub_pi% @APSPResearch.Frontier.frontierL2WI_buckets.stmt := l2wbk_main

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, panel fit (3/4): wide groups (`l2w_cols_wide`)

`a.cols^d = (a.inner^d)^{11} ≤ (a.inner·2^W)^{11}`, and `(2^W)^{25} ≤ 2^{24}·(4^M)^{18} ≤
2^{24}·(4sp)^{18}`. So `(a.inner·2^W)^{275} ≤ c·(sp)^{198} ≤ c'·n^{198(2b+10⁻¹⁴)}`, while
`⌈n/s⌉^{25} ≥ n^{25(1-b)}/2^{25}`; the exponent gap is `25(1-b)-198(2b+10⁻¹⁴) > 6`. Every group
has all `⌈n/s⌉` slabs among its columns (`l2wp_slabs_le_cols`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open Classical

noncomputable section

/-- `(a.inner·2^W)^{11} ≤ ⌈n/s⌉` on the regular set. -/
theorem l2wp_T_le : ∃ N : ℕ, ∀ (x : OracleInst) (hp : 0 < x.p),
    h2Regular N (foldedScratchOracleTask.pars x) →
    (l2wAction.inner*2^(l2Win x hp))^11 ≤ (x.n+x.s-1)/x.s := by
  let b := fullFoldWitnessBlockExponent
  let e1 : ℝ := 2*b+1/10^14
  let δ : ℝ := 25*(1-b)-198*e1
  let Kc : ℝ := (l2wAction.inner : ℝ)^275*(2^24)^11*8^198*2^25
  have hδ : 0 < δ := by simp only [δ,e1,b]; unfold fullFoldWitnessBlockExponent; norm_num
  have hb0 : 0 < b := by simp only [b]; unfold fullFoldWitnessBlockExponent; norm_num
  have hEv : ∀ᶠ n : ℕ in atTop, Kc ≤ (n : ℝ)^δ :=
    ((tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp (hEv.and (eventually_ge_atTop 2))
  refine ⟨N₀,fun x hp hReg => ?_⟩
  obtain ⟨hN,hs,hp2,hpb⟩ := hReg
  change N₀ ≤ x.n at hN
  change x.s = fullFoldWitnessBlock x.n at hs
  change 2 ≤ x.p at hp2
  change (x.p : ℝ) ≤ (x.n : ℝ)^(fullFoldWitnessBlockExponent+1/10^14) at hpb
  obtain ⟨hK,hn2⟩ := hN₀ x.n hN
  set n := x.n with hndef
  set sv := x.s with hsdef
  set pv := x.p with hpdef
  set A := l2wAction.inner with hAdef
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨-,hsHi,hs1,-⟩ := fullFoldWitnessBlock_bounds hn1
  rw [← hs] at hsHi hs1
  -- the integer side
  set M := mid x hp with hMdef
  set W := l2Win x hp with hWdef
  have hMc : M = Nat.clog 4 (sv*pv) := rfl
  have hWc : W = (36*M+24)/25 := rfl
  have hsp : 1 ≤ sv*pv := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hM4 : 4^M ≤ 4*(sv*pv) := hMc ▸ four_pow_clog_le _ hsp
  have hW25 : (2^W)^25 ≤ 2^24*(4^M)^18 := by
    have h1 : W*25 ≤ 36*M+24 := by rw [hWc]; exact Nat.div_mul_le_self _ _
    calc (2^W)^25 = 2^(W*25) := by rw [← pow_mul]
      _ ≤ 2^(36*M+24) := Nat.pow_le_pow_right (by norm_num) h1
      _ = 2^24*(4^M)^18 := by
          rw [show (4 : ℕ) = 2^2 by norm_num,← pow_mul,← pow_mul,← pow_add]; ring_nf
  have hNat : ((A*2^W)^11)^25 ≤ A^275*(2^24)^11*(4*(sv*pv))^198 := by
    calc ((A*2^W)^11)^25 = A^275*((2^W)^25)^11 := by ring
      _ ≤ A^275*(2^24*(4^M)^18)^11 := by gcongr
      _ = A^275*(2^24)^11*(4^M)^198 := by ring
      _ ≤ _ := by gcongr
  have hslab : n ≤ (n+sv-1)/sv*sv := by
    have h1 := Nat.div_add_mod (n+sv-1) sv
    have h2 := Nat.mod_lt (n+sv-1) (show 0 < sv by omega)
    generalize (n+sv-1)/sv = q at *
    generalize (n+sv-1)%sv = r at *
    rw [mul_comm]; omega
  -- the real side
  set slabs := (n+sv-1)/sv with hslabs
  have hspR : (4*(sv*pv) : ℝ) ≤ 8*(n : ℝ)^e1 := by
    have hsv : (sv : ℝ) ≤ 2*(n : ℝ)^b := hsHi
    have hpv : (pv : ℝ) ≤ (n : ℝ)^(b+1/10^14) := hpb
    have e : (n : ℝ)^e1 = (n : ℝ)^b*(n : ℝ)^(b+1/10^14) := by
      rw [← Real.rpow_add hn0]; congr 1; simp only [e1]; ring
    rw [e]
    have h0 : (0 : ℝ) ≤ sv := Nat.cast_nonneg _
    have h0' : (0 : ℝ) ≤ pv := Nat.cast_nonneg _
    calc (4*(sv*pv) : ℝ) ≤ 4*((2*(n : ℝ)^b)*(n : ℝ)^(b+1/10^14)) := by gcongr
      _ = _ := by ring
  have hX : ((((A*2^W)^11)^25 : ℕ) : ℝ) ≤ (A : ℝ)^275*(2^24)^11*8^198*(n : ℝ)^(198*e1) := by
    have h1 : ((((A*2^W)^11)^25 : ℕ) : ℝ) ≤ ((A^275*(2^24)^11*(4*(sv*pv))^198 : ℕ) : ℝ) :=
      Nat.cast_le.mpr hNat
    have e : ((A^275*(2^24)^11*(4*(sv*pv))^198 : ℕ) : ℝ) =
        (A : ℝ)^275*(2^24)^11*((4 : ℝ)*(sv*pv))^198 := by push_cast; ring
    rw [e] at h1
    have h2 : ((4 : ℝ)*(sv*pv))^198 ≤ (8*(n : ℝ)^e1)^198 :=
      pow_le_pow_left₀ (by positivity) hspR _
    have h3' : ((n : ℝ)^e1)^(198 : ℕ) = (n : ℝ)^(198*e1) := by
      rw [← Real.rpow_natCast,← Real.rpow_mul hn0.le]; congr 1; push_cast; ring
    have h3 : (8*(n : ℝ)^e1)^198 = 8^198*(n : ℝ)^(198*e1) := by rw [mul_pow,h3']
    calc _ ≤ (A : ℝ)^275*(2^24)^11*((4 : ℝ)*(sv*pv))^198 := h1
      _ ≤ (A : ℝ)^275*(2^24)^11*(8*(n : ℝ)^e1)^198 := mul_le_mul_of_nonneg_left h2
          (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (pow_nonneg zero_le_two _) _))
      _ = _ := by rw [h3]; ring
  have hsl : (n : ℝ)^(1-b) ≤ 2*(slabs : ℝ) := by
    have h1 : (n : ℝ) ≤ (slabs : ℝ)*sv := by exact_mod_cast hslab
    have h2 : (n : ℝ) ≤ 2*(slabs : ℝ)*(n : ℝ)^b := by
      calc (n : ℝ) ≤ (slabs : ℝ)*sv := h1
        _ ≤ (slabs : ℝ)*(2*(n : ℝ)^b) := by gcongr
        _ = _ := by ring
    rw [Real.rpow_sub hn0,Real.rpow_one,div_le_iff₀ (by positivity)]
    exact h2
  have hsplit : ((n : ℝ)^(1-b))^25 = (n : ℝ)^(198*e1)*(n : ℝ)^δ := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hn0.le,← Real.rpow_add hn0]
    congr 1; simp only [δ]; push_cast; ring
  have hfin : ((((A*2^W)^11)^25 : ℕ) : ℝ)*2^25 ≤ (2^25 : ℝ)*(slabs : ℝ)^25 := by
    calc ((((A*2^W)^11)^25 : ℕ) : ℝ)*2^25 ≤
          ((A : ℝ)^275*(2^24)^11*8^198*(n : ℝ)^(198*e1))*2^25 := by gcongr
      _ = Kc*(n : ℝ)^(198*e1) := by simp only [Kc]; ring
      _ ≤ (n : ℝ)^δ*(n : ℝ)^(198*e1) := by gcongr
      _ = ((n : ℝ)^(1-b))^25 := by rw [hsplit]; ring
      _ ≤ (2*(slabs : ℝ))^25 := pow_le_pow_left₀ (by positivity) hsl _
      _ = _ := by ring
  have hfin' : ((((A*2^W)^11)^25 : ℕ) : ℝ) ≤ ((slabs^25 : ℕ) : ℝ) := by
    push_cast
    push_cast at hfin
    nlinarith
  have hfinN : ((A*2^W)^11)^25 ≤ slabs^25 := by exact_mod_cast hfin'
  exact (Nat.pow_le_pow_iff_left (by norm_num)).mp hfinN

theorem l2w_cols_wide_done : stub_pi% @l2w_cols_wide.stmt := by
  obtain ⟨N,hT⟩ := l2wp_T_le
  refine ⟨N,fun x _ hp hn source plan _ hW D hReg h g hg => ?_⟩
  have h1 : l2wAction.cols^(l2wDepth x hp hW g) ≤ (l2wAction.inner*2^(l2Win x hp))^11 := by
    obtain ⟨t,-,-,h2,h3⟩ := l2wp_shape
    have hc : l2wAction.cols^(l2wDepth x hp hW g) = (l2wAction.inner^(l2wDepth x hp hW g))^11 := by
      rw [h3,h2,← pow_mul,← pow_mul,← pow_mul]; congr 1; ring
    rw [hc]
    apply Nat.pow_le_pow_left
    exact (l2wp_innerPow_le g).trans (Nat.mul_le_mul_left _ (l2wp_inner_le g))
  exact h1.trans ((hT x hp hReg).trans (l2wp_slabs_le_cols h hg))

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F1b `dict`, seed: the reader job as an `IMeets`

`h2q3k1bs_readjob`: the job `walshWeightedReadJobBody` from an `IMeets` of the operand reader.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam H2QT

noncomputable section

theorem h2q3k1bs_readjob {lim : Limits} {P : Program} {d p pOp rows i target fuel : ℕ}
    {μ : ℕ → ℤ} {r : Set ℤ} {value : ℤ} {Rd : (ℕ → ℤ) → Set ℤ → Prop}
    (hp : P[p]? = some (walshWeightedReadJobBody pOp))
    (hRd : IMeets lim P pOp (d+1) ((List.range 7).map fun j => μ (rows+7*i+j)) μ r fuel
      (fun ret out r' => ret = value ∧ Rd out r'))
    (hw : ∀ j < 7, ((rows+7*i+j : ℕ) : ℤ) ∈ r)
    (hsp : (lim.space : ℤ) ≤ lim.word) (hrow : rows+7*i+7 ≤ lim.space)
    (htg : target < lim.space) (h7 : 7 ≤ lim.word) (hv : |value| ≤ lim.word)
    (hd : d < lim.depth) :
    IMeets lim P p d [(rows : ℤ), (i : ℤ), (target : ℤ)] μ r (fuel+65)
      (fun ret μ' r' => ret = 0 ∧ ∃ out r1, Rd out r1 ∧
        μ' = Function.update out target value ∧ r' = insert (target : ℤ) r1) := by
  refine IMeets.of_body hp ?_
  unfold walshWeightedReadJobBody
  have hrw : ((rows+7*i : ℕ) : ℤ) ≤ lim.word := by omega
  have hcost : (7 : ℤ) * i ≤ lim.word := by
    have : ((rows+7*i : ℕ) : ℤ) = rows + 7*i := by push_cast; ring
    omega

  refine IEnds.setToThen ((rows+7*i : ℕ) : ℤ)
    (by simp [Expr.Gives, Expr.Safe, Expr.val, Op.eval, frame, abs_le] <;> omega)
    (reads_reg rfl) (by simp [Expr.cost]) ?_
  simp only [setLocal]
  have hsum : (((List.range 7).map fun j : ℕ => M (v 3 +' k j)).map Expr.cost).sum = 28 := by
    decide
  refine IEnds.callToThen (args := (List.range 7).map fun j : ℕ => M (v 3 +' k j)) hRd ?_ ?_
    (by omega) ?_ ?_
  · refine ⟨?_, ?_⟩
    · intro e he
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
      have hj' := List.mem_range.mp hj
      simp [Expr.Safe, Limits.Addr, frame, Expr.val, Op.eval, abs_le]
      omega
    · rw [List.map_map]
      refine List.map_congr_left fun j hj => ?_
      have hj' := List.mem_range.mp hj
      simp [Function.comp, Expr.val, Op.eval, frame]
      rw [show ((rows : ℤ) + 7 * (i : ℤ) + (j : ℤ)).toNat = rows + 7 * i + j by omega]
  · intro e he
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
    have hj' := List.mem_range.mp hj
    have := hw j hj'
    simp only [OracleNativeExpressionReads, Expr.val, Op.eval, frame] at this ⊢
    simp [OracleNativeExpressionReads, Expr.val, Op.eval, frame]
    convert this using 1
    push_cast
    ring
  · rw [hsum]
    simp [Expr.cost]
    omega
  · rintro ret μ' r' ⟨rfl, hR⟩
    simp only [setLocal]
    refine IEnds.storeToThen target ret
      (by simp [Expr.Gives, Expr.Safe, Expr.val, Op.eval, frame, abs_le] <;> omega)
      (reads_reg rfl) (reads_reg rfl) (by simp only [hsum, Expr.cost]; omega) ?_
    refine IEnds.setTo 0 (by simp [Expr.Gives, Expr.Safe, Expr.val, frame]; omega)
      (reads_reg rfl) (by simp only [hsum, Expr.cost]; omega) ?_
    exact ⟨by simp [setLocal, frame], μ', r', hR, rfl, rfl⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F1b `dict`, seed: the scatter loop as an `IMeets`

`h2q3k1bs_scatter`: fill the arena with zeros, then run the reader job for each raw row. The reader
is an `IMeets` for every memory that agrees with the start memory outside the arena and the
reader scratch.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam H2QT

noncomputable section

theorem h2q3k1bs_scatter {lim : Limits} {P : Program}
    {d p pFill pRead pOp dst capLen cnt rows mp fr RW fuel : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    (addr : Fin cnt ↪ Fin capLen) (value : Fin cnt → ℤ)
    (hp : P[p]? = some (selectorHighDictionarySeedScatterBody pFill pRead))
    (hFill : P[pFill]? = some fillBody)
    (hRead : P[pRead]? = some (walshWeightedReadJobBody pOp))
    (hDepth : d+1 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 7 ≤ lim.word)
    (hDst : dst+capLen ≤ fr) (hRows : rows+7*cnt ≤ fr) (hMap : mp+cnt ≤ fr)
    (hfr : fr+RW ≤ lim.space)
    (hDisjMap : Apart dst capLen mp cnt) (hDisjRows : Apart dst capLen rows (7*cnt))
    (hRank : ∀ i : Fin cnt, μ (mp+i.val) = ((addr i).val : ℤ))
    (hFit : ∀ i, |value i| ≤ lim.word)
    (rM : oracleLightDenseSpan r mp cnt)
    (rW : ∀ j : ℤ, 0 ≤ j → j < cnt → oracleLightDenseSpan r (rows+7*j) 7)
    (hRd : ∀ (i : Fin cnt) (mem : ℕ → ℤ) (r' : Set ℤ),
      (∀ z, Outside dst capLen z → (z < fr ∨ fr+RW ≤ z) → mem z = μ z) → r ⊆ r' →
      IMeets lim P pOp (d+2) ((List.range 7).map fun j => mem (rows+7*i.val+j)) mem r' fuel
        (fun ret out r'' => ret = value i ∧ ((∀ z, (z < fr ∨ fr+RW ≤ z) → out z = mem z) ∧
          r' ⊆ r''))) :
    IMeets lim P p d [(dst : ℤ), capLen, cnt, rows, mp] μ r
      (fillTime capLen+cnt*(fuel+100)+40)
      (fun ret out r' => ret = 0 ∧ (∀ i, out (dst+(addr i).val) = value i) ∧
        (∀ j : Fin capLen, j ∉ Set.range addr → out (dst+j.val) = 0) ∧
        (∀ z, Outside dst capLen z → (z < fr ∨ fr+RW ≤ z) → out z = μ z) ∧
        r ⊆ r' ∧ oracleLightDenseSpan r' dst capLen) := by
  refine IMeets.of_body hp ?_
  unfold selectorHighDictionarySeedScatterBody
  have hfit : ((cnt : ℕ) : ℤ) ≤ lim.word := by omega
  refine IEnds.callToThen (fill_imeets (d := d+1) (dst := dst) (n := capLen) (x := 0) hFill hSpace (by omega)) ?_ ?_ (by omega) ?_ ?_
  · refine ⟨?_, ?_⟩
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> simp [Expr.Safe, frame] <;> omega
    · simp [frame, Expr.val]
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> simp [OracleNativeExpressionReads]
  · simp [Expr.cost, fillTime]
    omega
  · rintro ret μ1 r1 ⟨hz, hsame, hk, hspan⟩
    simp only [setLocal]
    set Inv : ℕ → (ℕ → ℤ) → Set ℤ → Prop := fun seen mem rr =>
      (∀ k : Fin cnt, k.val < seen → mem (dst+(addr k).val) = value k) ∧
      (∀ j : Fin capLen, (∀ k : Fin cnt, k.val < seen → addr k ≠ j) → mem (dst+j.val) = 0) ∧
      (∀ z, Outside dst capLen z → (z < fr ∨ fr+RW ≤ z) → mem z = μ z) ∧ r ⊆ rr ∧
      oracleLightDenseSpan rr dst capLen with hInv
    set I : ℕ → State → Set ℤ → Prop := fun seen σ rr =>
      σ.loc 0 = dst ∧ σ.loc 1 = capLen ∧ σ.loc 2 = cnt ∧ σ.loc 3 = rows ∧ σ.loc 4 = mp ∧
      Inv seen σ.mem rr with hI
    refine IEnds.seq (cnt*(1+(fuel+75)+7)+6) (Q₁ := fun σ' r' => σ'.loc 5 = cnt ∧ I cnt σ' r')
      (IEnds.for I cnt (fuel+75) ?_ ?_ ?_ ?_ hfit ?_) ?_ ?_
    · refine ⟨by simp [frame], by simp [frame], by simp [frame], by simp [frame], by simp [frame],
        ?_, ?_, ?_, hk, hspan⟩
      · intro k hk'
        omega
      · intro j _
        simpa using hz j j.isLt
      · intro z hzz hzr
        exact hsame z hzz
    · rintro j σ rr hj hloc ⟨h0, h1, h2, h3, h4, hA, hB, hC, hD, hE⟩
      let jj : Fin cnt := ⟨j, hj⟩
      have hap := (addr jj).isLt
      have hmo : Outside dst capLen (mp+j) := by
        rcases hDisjMap with h | h
        · exact Or.inr (by omega)
        · exact Or.inl (by omega)
      have hmapval : σ.mem (mp+j) = ((addr jj).val : ℤ) := by
        rw [hC (mp+j) hmo (Or.inl (by omega))]
        exact hRank jj
      have hw : ∀ j' < 7, ((rows+7*j+j' : ℕ) : ℤ) ∈ rr := by
        intro j' hj'
        have := rW j (by positivity) (by exact_mod_cast hj) j' (by positivity) (by exact_mod_cast hj')
        have h' := hD this
        push_cast
        convert h' using 1
      have hIM := h2q3k1bs_readjob (d := d+1) (p := pRead) (pOp := pOp) (rows := rows) (i := j)
        (target := dst+(addr jj).val) (μ := σ.mem) (r := rr) (value := value jj)
        (Rd := fun out r'' => (∀ z, (z < fr ∨ fr+RW ≤ z) → out z = σ.mem z) ∧ rr ⊆ r'')
        hRead (hRd jj σ.mem rr hC hD) hw hSpace (by omega) (by omega) hSmall (hFit jj) (by omega)
      refine IEnds.call hIM ?_ ?_ ?_ (by omega) (by simp [Expr.cost]; omega) ?_
      · intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl
        · simp [Expr.Safe, h3]
        · simp [Expr.Safe, hloc]
        · simp [Expr.Safe, Limits.Addr, Expr.val, Op.eval, h0, h4, hloc, hmapval, abs_le]
          refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> omega
      · simp [Expr.val, Op.eval, h0, h3, h4, hloc, hmapval]
      · intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl
        · simp [OracleNativeExpressionReads]
        · simp [OracleNativeExpressionReads]
        · simp [OracleNativeExpressionReads, Expr.val, Op.eval, h4, hloc]
          exact hD (rM j (by positivity) (by exact_mod_cast hj))
      · rintro ret μ' r'' ⟨rfl, out, r2, ⟨hF, hK⟩, rfl, rfl⟩
        have hin : ∀ z, dst ≤ z → z < dst+capLen → Outside dst capLen z → False := by
          intro z h1 h2 h3
          rcases h3 with h | h <;> omega
        refine ⟨by simp [hloc], ?_⟩
        refine ⟨by simp [h0], by simp [h1], by simp [h2], by simp [h3], by simp [h4], ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only
          intro k hk
          by_cases hkj : k = jj
          · subst hkj
            simp
          · have hkl : k.val < j := by
              have : k.val ≠ j := fun h => hkj (Fin.ext h)
              omega
            have hne : (addr k).val ≠ (addr jj).val := fun h => hkj (addr.injective (Fin.ext h))
            have := (addr k).isLt
            rw [Function.update_of_ne (by omega), hF _ (Or.inl (by omega))]
            exact hA k hkl
        · dsimp only
          intro j' hj'
          have hne : (addr jj) ≠ j' := hj' jj (by simp [jj])
          have hne' : (addr jj).val ≠ j'.val := fun h => hne (Fin.ext h)
          have := j'.isLt
          rw [Function.update_of_ne (by omega), hF _ (Or.inl (by omega))]
          exact hB j' (fun k hk => hj' k (by omega))
        · dsimp only
          intro z hz hzr
          have hne : z ≠ dst+(addr jj).val := by
            intro h; subst h; exact hin _ (by omega) (by omega) hz
          rw [Function.update_of_ne hne, hF z hzr]
          exact hC z hz hzr
        · exact hD.trans (hK.trans (Set.subset_insert _ _))
        · intro i hi hl
          exact Set.mem_insert_of_mem _ (hK (hE i hi hl))
    · rintro σ rr hloc ⟨h0, h1, h2, h3, h4, hA, hB, hC, hD, hE⟩
      exact ⟨hloc, h0, h1, h2, h3, h4, hA, hB, hC, hD, hE⟩
    · rintro j σ rr hj hloc ⟨h0, h1, h2, h3, h4, hA, hB, hC, hD, hE⟩
      refine ⟨by simp [Expr.Safe], by simp [Expr.val, h2], by simp [OracleNativeExpressionReads]⟩
    · simp [Expr.cost]
    · rintro σ rr ⟨hloc, h0, h1, h2, h3, h4, hA, hB, hC, hD, hE⟩
      refine IEnds.set (by simp [Expr.Safe]; omega) (by simp [OracleNativeExpressionReads])
        (by
          simp [Expr.cost, fillTime]
          have : cnt*(1+(fuel+75)+7) ≤ cnt*(fuel+100) := Nat.mul_le_mul_left _ (by omega)
          omega) ?_
      refine ⟨by simp, ?_, ?_, hC, hD, hE⟩
      · intro i
        exact hA i (by omega)
      · intro j hj
        exact hB j (fun k hk hkj => hj ⟨k, hkj⟩)
    · simp [Expr.cost, fillTime]
      have : cnt*(1+(fuel+75)+7) ≤ cnt*(fuel+100) := Nat.mul_le_mul_left _ (by omega)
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
# H2 / Q3, bank fill F1b `dict`, seed: the scatter loop gives the canonical stage-zero values

`h2q3k1bs_canon`: `h2q3k1bs_scatter` for `addr = rank ∘ encoding ∘ order`, `value = raw ∘ order`,
and the stage-zero value at every cell of the table (padding included).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam H2QT

noncomputable section

theorem h2q3k1bs_canon {lim : Limits} {P : Program}
    {d p pFill pRead pOp dst cnt rows mp fr RW fuel n : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    {G : Type*} (sites : G → Finset (Fin n)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin n) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    (normal : Fin n → Bool)
    (raw : (∀ i, Fin (selectorHighDictionaryRawRadix (normal i))) → ℤ)
    (order : Fin cnt ≃ (∀ i, Fin (selectorHighDictionaryRawRadix (normal i))))
    (hp : P[p]? = some (selectorHighDictionarySeedScatterBody pFill pRead))
    (hFill : P[pFill]? = some fillBody)
    (hRead : P[pRead]? = some (walshWeightedReadJobBody pOp))
    (hDepth : d+1 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 7 ≤ lim.word)
    (hDst : dst+(∑ code, alignedMaskBlockSize sites cap code) ≤ fr) (hRows : rows+7*cnt ≤ fr)
    (hMap : mp+cnt ≤ fr) (hfr : fr+RW ≤ lim.space)
    (hDisjMap : Apart dst (∑ code, alignedMaskBlockSize sites cap code) mp cnt)
    (hDisjRows : Apart dst (∑ code, alignedMaskBlockSize sites cap code) rows (7*cnt))
    (hRank : ∀ i : Fin cnt, μ (mp+i.val) =
      ((alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
        (selectorHighDictionaryRawEncoding sites cap normal (order i))).val : ℤ))
    (hFit : ∀ i, |raw (order i)| ≤ lim.word)
    (rM : oracleLightDenseSpan r mp cnt)
    (rW : ∀ j : ℤ, 0 ≤ j → j < cnt → oracleLightDenseSpan r (rows+7*j) 7)
    (hRd : ∀ (i : Fin cnt) (mem : ℕ → ℤ) (r' : Set ℤ),
      (∀ z, Outside dst (∑ code, alignedMaskBlockSize sites cap code) z →
        (z < fr ∨ fr+RW ≤ z) → mem z = μ z) → r ⊆ r' →
      IMeets lim P pOp (d+2) ((List.range 7).map fun j => mem (rows+7*i.val+j)) mem r' fuel
        (fun ret out r'' => ret = raw (order i) ∧ ((∀ z, (z < fr ∨ fr+RW ≤ z) → out z = mem z) ∧
          r' ⊆ r''))) :
    IMeets lim P p d [(dst : ℤ), ((∑ code, alignedMaskBlockSize sites cap code : ℕ) : ℤ), cnt,
        rows, mp] μ r
      (fillTime (∑ code, alignedMaskBlockSize sites cap code)+cnt*(fuel+100)+40)
      (fun ret out r' => ret = 0 ∧
        (∀ j : Fin (∑ code, alignedMaskBlockSize sites cap code), out (dst+j.val) =
          selectorHighDictionaryStageValue sites cap normal raw 0
            ((alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl).symm j)) ∧
        (∀ z, Outside dst (∑ code, alignedMaskBlockSize sites cap code) z →
          (z < fr ∨ fr+RW ≤ z) → out z = μ z) ∧
        r ⊆ r' ∧ oracleLightDenseSpan r' dst ((∑ code, alignedMaskBlockSize sites cap code : ℕ) : ℤ)) := by
  let rank := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
  let addr : Fin cnt ↪ Fin (∑ code, alignedMaskBlockSize sites cap code) :=
    (order.toEmbedding.trans (selectorHighDictionaryRawEncoding sites cap normal)).trans
      rank.toEmbedding
  refine (h2q3k1bs_scatter addr (raw ∘ order) hp hFill hRead hDepth hSpace hSmall hDst hRows hMap hfr
    hDisjMap hDisjRows (fun i => hRank i) hFit rM rW hRd).mono le_rfl ?_
  rintro ret out r1 ⟨hRet, hWrite, hPad, hKeep, hr, hspan⟩
  refine ⟨hRet, ?_, hKeep, hr, hspan⟩
  have hOut := selectorHighDictionaryStageZeroTable_of_scatter sites cap normal raw
    (fun j => out (dst+j.val)) ?_ ?_
  · intro j
    rw [selectorHighDictionaryStageValue_zero]
    exact congrFun hOut j
  · intro w
    have hAt := hWrite (order.symm w)
    simpa [addr] using hAt
  · intro j hj
    apply hPad j
    rintro ⟨i, hi⟩
    apply hj
    exact ⟨order i, by simpa [addr] using congrArg rank.symm hi⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank `tabs`: sub-skeleton of `frontierH2Q3K_tabs` (formats)

`tabs : H2Q3DWords → H2Q3KTabs` is four sequential native stages (`H2QStage.seq`), so each stage
has its own small loop and record. Every record starts `[fr, rw, …]` with the words record at
`rw` (below `frw ≤ r`), and every table lies below the record that points to it.

| stage | Pre → Post | new record | work |
|---|---|---|---|
| `pow` | `H2Q3DWords → TabP` | `[fr,rw,powT,mid,cut,reqs]` | `mid` (`pcClog4Body`, as `h2q3wc_partB_iends`), `cut = 2·mid·8024864471460624/10^17+1`, `reqs = len·(2·pcW+1)`, `powT = powList 2 (10·(2·mid)+3)` by doubling |
| `rep` | `TabP → TabR` | `[fr,rw,powT,mid,cut,repT]` | `repT`: `tags·cols` cells `-1`, then `repT[req z·cols+job z] := z` for `z < reqs` (last writer wins; no multiplication of unbounded words, `req z·cols` by `mul`, bounded by the volume cap) |
| `off` | `TabR → TabO` | `[fr,rw,powT,mid,cut,repT,offT,count]` | `offT`: masks by an odometer over the site bits, group counts against `capTab` through `siteTab`, `4^(sites-|mask|)` or `0`, prefix sums; `count = offT[2^sites]` |
| `ord` | `TabO → H2Q3KTabs` | `[fr,rw,repT,ordT,offT,powT,count,mid,cut,b]` | `ordT`: per mask block `[offT[c],offT[c+1])`, the cell is `sites - |mask| - 2·outer` (truncated), `b` from frame local 0 |

Clocks: `c·(reqs+tags·cols+2^sites·(sites+1)·(nG+1)+count·(sites+1)+mid+1+n)` (the `n` is the
`x.len` loop of `pow`); on the regular set `h2Q3K_fillCost` bounds all of it (`nG ≤ sites+1`,
`2^sites ≤ count`, `n ≤ h2EnvU`); off it every term is below `polyBound s k pars`
(`count ≤ 5^sites ≤ W`, `tags·cols ≤ polyBound` from the volume cap since `count ≥ 1`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The words part shared by every intermediate record: the record `rec` at `r`, the words record
at `rw` below it. -/
def H2Q3KTabHead (Q : H2MDictReq) (ps : PlanStage) (lim : Limits) (x : OracleInst) [NeZero x.p]
    (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
    (r fr : ℕ) (rec : List ℤ) (D : H2ADict x hp) (e : D.I ≃ Fin (h2QSites x hp))
    (rw frw r₁ fr₁ dsc : ℕ) : Prop :=
  Seg mem r rec ∧ oracleLightDenseSpan live r rec.length ∧ frw ≤ r ∧ r+rec.length ≤ fr ∧
    H2Q3KWordsAt Q ps lim x hp hn source plan b hb mem live D e r₁ fr₁ dsc rw frw

/-- The powers of two table. -/
def H2Q3KPowAt (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (mem : ℕ → ℤ) (live : Set ℤ)
    (powT fr : ℕ) : Prop :=
  powT+walshRedistributionWeightBits (2*mid x hp) ≤ fr ∧
  oracleLightDenseSpan live powT (walshRedistributionWeightBits (2*mid x hp)) ∧
  Seg mem powT (powList 2 (walshRedistributionWeightBits (2*mid x hp)))

open Classical in
/-- The mask-block offsets. -/
def H2Q3KOffAt {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp) (mem : ℕ → ℤ)
    (live : Set ℤ) (offT fr : ℕ) : Prop :=
  letI := D.fin
  letI := D.ord
  offT+(2^h2QSites x hp+1) ≤ fr ∧ oracleLightDenseSpan live offT (2^h2QSites x hp+1) ∧
  (∀ m < 2^h2QSites x hp+1, mem (offT+m) =
    (((alignedBlockOffsets (alignedMaskBlockSize D.sites D.cap)).toList.getD m 0 : ℕ) : ℤ))

open Classical in
/-- The orders. -/
def H2Q3KOrdAt {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp) (mem : ℕ → ℤ)
    (live : Set ℤ) (ordT fr : ℕ) : Prop :=
  letI := D.fin
  letI := D.ord
  ordT+D.count ≤ fr ∧ oracleLightDenseSpan live ordT D.count ∧
  (∀ j : Fin D.count, mem (ordT+j.val) =
    (((ordinaryLeafSites (h2Q3KLeaf D j)).card-2*outer x hp : ℕ) : ℤ))

open Classical in
/-- The static tables are the three pieces. -/
theorem H2Q3KStaticAt_iff {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp)
    (mem : ℕ → ℤ) (live : Set ℤ) (ordT offT powT fr : ℕ) :
    H2Q3KStaticAt D mem live ordT offT powT fr ↔
      H2Q3KOrdAt D mem live ordT fr ∧ H2Q3KOffAt D mem live offT fr ∧
        H2Q3KPowAt x hp mem live powT fr := by
  unfold H2Q3KStaticAt H2Q3KOrdAt H2Q3KOffAt H2Q3KPowAt
  constructor
  · rintro ⟨a1, a2, a3, b1, b2, b3, c1, c2, c3⟩
    exact ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, c1, c2, c3⟩
  · rintro ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, c1, c2, c3⟩
    exact ⟨a1, a2, a3, b1, b2, b3, c1, c2, c3⟩

/-- After `pow`: `[fr,rw,powT,mid,cut,reqs]`. -/
def H2Q3KTabP (Q : H2MDictReq) (ps : PlanStage) : H2QPred :=
  fun lim x _ hp hn source plan b hb mem live r fr =>
  ∃ (rw frw r₁ fr₁ dsc powT : ℕ) (D : H2ADict x hp) (e : D.I ≃ Fin (h2QSites x hp)),
    H2Q3KTabHead Q ps lim x hp hn source plan b hb mem live r fr
      [(fr : ℤ),(rw : ℤ),(powT : ℤ),(mid x hp : ℤ),(selectorLowFullFoldCutoff (mid x hp) : ℤ),
        (h2QReqs x hp : ℤ)] D e rw frw r₁ fr₁ dsc ∧
    H2Q3KPowAt x hp mem live powT r

/-- After `rep`: `[fr,rw,powT,mid,cut,repT]`. -/
def H2Q3KTabR (Q : H2MDictReq) (ps : PlanStage) : H2QPred :=
  fun lim x _ hp hn source plan b hb mem live r fr =>
  ∃ (rw frw r₁ fr₁ dsc powT repT : ℕ) (D : H2ADict x hp) (e : D.I ≃ Fin (h2QSites x hp)),
    H2Q3KTabHead Q ps lim x hp hn source plan b hb mem live r fr
      [(fr : ℤ),(rw : ℤ),(powT : ℤ),(mid x hp : ℤ),(selectorLowFullFoldCutoff (mid x hp) : ℤ),
        (repT : ℤ)] D e rw frw r₁ fr₁ dsc ∧
    H2Q3KPowAt x hp mem live powT r ∧ H2Q3KRepAt D mem live repT r

/-- After `off`: `[fr,rw,powT,mid,cut,repT,offT,count]`. -/
def H2Q3KTabO (Q : H2MDictReq) (ps : PlanStage) : H2QPred :=
  fun lim x _ hp hn source plan b hb mem live r fr =>
  ∃ (rw frw r₁ fr₁ dsc powT repT offT : ℕ) (D : H2ADict x hp) (e : D.I ≃ Fin (h2QSites x hp)),
    H2Q3KTabHead Q ps lim x hp hn source plan b hb mem live r fr
      [(fr : ℤ),(rw : ℤ),(powT : ℤ),(mid x hp : ℤ),(selectorLowFullFoldCutoff (mid x hp) : ℤ),
        (repT : ℤ),(offT : ℤ),(D.count : ℤ)] D e rw frw r₁ fr₁ dsc ∧
    H2Q3KPowAt x hp mem live powT r ∧ H2Q3KRepAt D mem live repT r ∧ H2Q3KOffAt D mem live offT r

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank `tabs`: the four stages and the composition

Sizes: `pow` M (reuses `h2q3wc_partB_iends`), `rep` S, `off` M, `ord` M. Math inputs:
`h2Q3KT_*_done`, `h2q3km_pow_le_W`, `h2q3kc_count_le/pos`,
`h2q3km_log_le`, `h2Q3K_fillCost_done`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

set_option linter.unusedVariables false in
/-- (pow, native M) -/
def frontierH2Q3KT_pow.stmt (Q : H2MDictReq) (ps : PlanStage) (hη : 0 < Q.η)
    (hηM : Q.η ≤ h2MEtaMax) (_ :
    Nonempty (H2QStage (H2Q3DWords Q ps) (H2Q3KTabP Q ps))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (rep, native S) -/
def frontierH2Q3KT_rep.stmt (Q : H2MDictReq) (ps : PlanStage) (hη : 0 < Q.η)
    (hηM : Q.η ≤ h2MEtaMax) (_ :
    Nonempty (H2QStage (H2Q3KTabP Q ps) (H2Q3KTabR Q ps))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (off, native M) -/
def frontierH2Q3KT_off.stmt (Q : H2MDictReq) (ps : PlanStage) (hη : 0 < Q.η)
    (hηM : Q.η ≤ h2MEtaMax) (_ :
    Nonempty (H2QStage (H2Q3KTabR Q ps) (H2Q3KTabO Q ps))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (ord, native M) -/
def frontierH2Q3KT_ord.stmt (Q : H2MDictReq) (ps : PlanStage) (hη : 0 < Q.η)
    (hηM : Q.η ≤ h2MEtaMax) (_ :
    Nonempty (H2QStage (H2Q3KTabO Q ps) (H2Q3KTabs Q ps))) :
    Prop := True


end

end Frontier
end APSPResearch

end
