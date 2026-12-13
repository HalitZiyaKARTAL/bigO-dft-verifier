import Submission.M113
import Submission.M120
import Submission.M122
import Submission.M123
import Submission.M124
import Submission.M128
import Submission.M134
import Submission.M135
import Submission.M4
import Submission.M6
import Submission.M72
import Submission.M73
import Submission.M76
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
# H2 / Q3, samples P6 (`complete`): the candidate search
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem s6FindStore {accP alen wc : ℕ} {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} (hS : Std lim)
    (l8 : frame l 8 = accP) (l9 : frame l 9 = alen) (l15 : frame l 15 = wc)
    (hsp : accP + alen < lim.space) :
    IEnds lim P d (.set 17 (k 1) ;; .store (v 8 +' v 9) (v 15) ;; .set 9 (v 9 +' k 1))
      ⟨frame l, μ⟩ r 40 fun σ' r' =>
      ∃ l', σ' = ⟨frame l', Function.update μ (accP+alen) (wc : ℤ)⟩ ∧
        (∀ x, x ≠ 9 → x ≠ 17 → frame l' x = frame l x) ∧ frame l' 17 = 1 ∧
        frame l' 9 = ((alen+1 : ℕ) : ℤ) ∧ r' = insert ((accP+alen : ℕ) : ℤ) r := by
  have h100 := hS.const_le
  have hsw := hS.space_le
  have e8 : l.getD 8 0 = accP := l8
  have e9 : l.getD 9 0 = alen := l9
  have e15 : l.getD 15 0 = wc := l15
  refine IEnds.setToThen (l := l) 1 ⟨by simp [Expr.Safe]; omega, by simp [Expr.val]⟩ (reads_reg rfl)
    (by simp [Expr.cost]) ?_
  have ha : (v 8 +' v 9).Gives lim ⟨frame (setLocal l 17 1), μ⟩ ((accP+alen : ℕ) : ℤ) := by
    refine ⟨?_, ?_⟩
    · simp only [Expr.Safe, Expr.val, Op.eval, s6_frame_set, if_neg (show (8:ℕ) ≠ 17 by omega),
        if_neg (show (9:ℕ) ≠ 17 by omega), l8, l9]
      refine ⟨trivial, trivial, ?_⟩
      rw [← Nat.cast_add, abs_of_nonneg (by positivity)]
      have : accP + alen ≤ lim.space := by omega
      exact le_trans (by exact_mod_cast this) hsw
    · simp only [Expr.val, Op.eval, s6_frame_set, if_neg (show (8:ℕ) ≠ 17 by omega),
        if_neg (show (9:ℕ) ≠ 17 by omega), l8, l9]
      push_cast; ring
  have hv : (v 15).Gives lim ⟨frame (setLocal l 17 1), μ⟩ (wc : ℤ) :=
    ⟨trivial, by
      show frame (setLocal l 17 1) 15 = _
      rw [s6_frame_set, if_neg (by omega), l15]⟩
  refine IEnds.storeToThen (l := setLocal l 17 1) (accP+alen) (wc : ℤ) ⟨ha, hv, hsp⟩
    (reads_reg rfl) (reads_reg rfl) (by simp [Expr.cost]) ?_
  refine IEnds.setTo (l := setLocal l 17 1) ((alen+1 : ℕ) : ℤ) ⟨?_, ?_⟩ (reads_reg rfl)
    (by simp [Expr.cost]) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, s6_frame_set, if_neg (show (9:ℕ) ≠ 17 by omega), l9]
    refine ⟨trivial, by simp; omega, ?_⟩
    rw [show (alen:ℤ) + ((1:ℕ):ℤ) = ((alen+1:ℕ):ℤ) by push_cast; ring, abs_of_nonneg (by positivity)]
    have : alen + 1 ≤ lim.space := by omega
    exact le_trans (by exact_mod_cast this) hsw
  · simp only [Expr.val, Op.eval, s6_frame_set, if_neg (show (9:ℕ) ≠ 17 by omega), l9]
    push_cast; ring
  refine ⟨setLocal (setLocal l 17 1) 9 ((alen+1 : ℕ) : ℤ), rfl, ?_, ?_, ?_, rfl⟩
  · intro x hx hx'
    show frame (setLocal (setLocal l 17 1) 9 _) x = frame l x
    rw [s6_frame_set, s6_frame_set]; simp [hx, hx']
  · show frame (setLocal (setLocal l 17 1) 9 _) 17 = 1
    rw [s6_frame_set, s6_frame_set]; simp
  · show frame (setLocal (setLocal l 17 1) 9 _) 9 = _
    rw [s6_frame_set]; simp

theorem s6FindRound {el Tc u wi p accP candP j alen ωa : ℕ} {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ}
    (hS : Std lim) (hd : d < lim.depth)
    (l0 : frame l 0 = u) (l1 : frame l 1 = wi) (l2 : frame l 2 = p) (l4 : frame l 4 = candP)
    (l8 : frame l 8 = accP) (l9 : frame l 9 = alen)
    {qa ba : ℕ} (l11 : frame l 11 = qa) (l12 : frame l 12 = ba) (l14 : frame l 14 = j)
    {fnd ev : Bool} (l17 : frame l 17 = if fnd then 1 else 0)
    (hcand : μ (candP+j) = ωa) (hlc : ((candP+j : ℕ) : ℤ) ∈ r) (hspc : candP + j < lim.space)
    (hsp : fnd = false → accP + alen < lim.space)
    (hcall : IMeets lim P el (d+1) [(u : ℤ),(wi : ℤ),(p : ℤ),(qa : ℤ),(ba : ℤ),(ωa : ℤ)] μ r Tc
      (fun ret μ' r' => ret = (if ev then 1 else 0) ∧ μ' = μ ∧ r ⊆ r')) :
    IEnds lim P d (h2q3s6Find el) ⟨frame l, μ⟩ r (Tc+120) fun σ' r' =>
      ∃ l' μ', σ' = ⟨frame l', μ'⟩ ∧
        (∀ x, x ≠ 9 → x ≠ 15 → x ≠ 16 → x ≠ 17 → frame l' x = frame l x) ∧
        frame l' 17 = (if (fnd || ev) then 1 else 0) ∧
        frame l' 9 = ((alen + (if (!fnd && ev) then 1 else 0) : ℕ) : ℤ) ∧
        μ' = (if (!fnd && ev) then Function.update μ (accP+alen) (ωa : ℤ) else μ) ∧
        r ⊆ r' ∧ ((!fnd && ev) = true → ((accP+alen : ℕ) : ℤ) ∈ r') := by
  have h100 := hS.const_le
  have hsw := hS.space_le
  unfold h2q3s6Find
  refine IEnds.ite (c := v 17 =' k 0) ⟨trivial, by simp [Expr.Safe]; omega⟩
    ⟨reads_reg rfl, reads_reg rfl⟩ (fun hc => ?_) (fun hc => ?_) (by simp [Cond.cost, Expr.cost] <;> omega)
  · have hf : fnd = false := by
      have : frame l 17 = 0 := by simpa [Cond.Holds, Expr.val, frame] using hc
      rw [l17] at this
      cases fnd <;> simp_all
    subst hf
    have ha : (v 4 +' v 14).Gives lim ⟨frame l, μ⟩ ((candP+j : ℕ) : ℤ) := by
      refine ⟨?_, ?_⟩
      · have e4 : l.getD 4 0 = candP := l4
        have e14 : l.getD 14 0 = j := l14
        simp only [Expr.Safe, Expr.val, Op.eval, frame, e4, e14]
        refine ⟨trivial, trivial, ?_⟩
        rw [← Nat.cast_add, abs_of_nonneg (by positivity)]
        have : candP + j ≤ lim.space := by omega
        exact le_trans (by exact_mod_cast this) hsw
      · have e4 : l.getD 4 0 = candP := l4
        have e14 : l.getD 14 0 = j := l14
        simp only [Expr.val, Op.eval, frame, e4, e14]; push_cast; ring
    have hg : (M (v 4 +' v 14)).Gives lim ⟨frame l, μ⟩ (ωa : ℤ) :=
      lp_load_gives ha hspc (by simpa using hcand)
    refine IEnds.setToThen (l := l) (ωa : ℤ) hg (lp_load_reads (reads_reg rfl) ha.2 hlc)
      (by simp [Expr.cost]) ?_
    have g : ∀ x, x ≠ 15 → frame (setLocal l 15 (ωa : ℤ)) x = frame l x := fun x hx => by
      rw [s6_frame_set]; simp [hx]
    have g15 : frame (setLocal l 15 (ωa : ℤ)) 15 = ωa := by rw [s6_frame_set]; simp
    have e0 : (setLocal l 15 (ωa : ℤ)).getD 0 0 = u := by have := g 0 (by omega); rw [l0] at this; exact this
    have e1 : (setLocal l 15 (ωa : ℤ)).getD 1 0 = wi := by have := g 1 (by omega); rw [l1] at this; exact this
    have e2 : (setLocal l 15 (ωa : ℤ)).getD 2 0 = p := by have := g 2 (by omega); rw [l2] at this; exact this
    have e11 : (setLocal l 15 (ωa : ℤ)).getD 11 0 = qa := by have := g 11 (by omega); rw [l11] at this; exact this
    have e12 : (setLocal l 15 (ωa : ℤ)).getD 12 0 = ba := by have := g 12 (by omega); rw [l12] at this; exact this
    have e15 : (setLocal l 15 (ωa : ℤ)).getD 15 0 = ωa := g15
    refine IEnds.callToThen (l := setLocal l 15 (ωa : ℤ)) hcall ⟨?_, ?_⟩ ?_ hd ?_ ?_
    · intro e he
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
    · simp only [List.map_cons, List.map_nil, Expr.val, frame, e0, e1, e2, e11, e12, e15]
    · intro e he
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> exact reads_reg rfl
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost, Cond.cost]; omega
    · rintro ret μ' r' ⟨hret, rfl, hr⟩
      have g2 : ∀ x, x ≠ 15 → x ≠ 16 → frame (setLocal (setLocal l 15 (ωa : ℤ)) 16 ret) x =
          frame l x := fun x hx hx' => by
        rw [s6_frame_set, if_neg hx', g x hx]
      have g16 : frame (setLocal (setLocal l 15 (ωa : ℤ)) 16 ret) 16 = ret := by
        rw [s6_frame_set]; simp
      have g15' : frame (setLocal (setLocal l 15 (ωa : ℤ)) 16 ret) 15 = ωa := by
        rw [s6_frame_set, if_neg (by omega), g15]
      refine IEnds.ite (c := v 16 =' k 1) ⟨trivial, by simp [Expr.Safe]; omega⟩
        ⟨reads_reg rfl, reads_reg rfl⟩ (fun hc2 => ?_) (fun hc2 => ?_)
        (by simp [Cond.cost, Expr.cost] <;> omega)
      · have hev : ev = true := by
          have : ret = 1 := by
            have h1 := hc2
            simp only [Cond.Holds, Expr.val] at h1
            have g16' := g16
            simp only [frame] at g16'
            simp only [frame] at h1
            rw [g16'] at h1
            simpa using h1
          rw [hret] at this
          cases ev <;> simp_all
        subst hev
        refine (s6FindStore (l := setLocal (setLocal l 15 (ωa : ℤ)) 16 ret) (μ := μ') (r := r')
          (accP := accP) (alen := alen) (wc := ωa) hS (by rw [g2 8 (by omega) (by omega), l8])
          (by rw [g2 9 (by omega) (by omega), l9]) g15' (hsp rfl)).mono (by simp [Cond.cost, Expr.cost] <;> omega) ?_
        rintro σ' r'' ⟨l', rfl, hf, h17, h9, rfl⟩
        refine ⟨l', _, rfl, ?_, by simpa using h17, by simpa using h9, by simp, hr.trans ?_, ?_⟩
        · intro x hx hx' hx'' hx4
          rw [hf x hx hx4, g2 x hx' hx'']
        · exact Set.subset_insert _ _
        · intro _; exact Set.mem_insert _ _
      · have hev : ev = false := by
          have : ret ≠ 1 := by
            intro h1
            apply hc2
            simp only [Cond.Holds, Expr.val]
            have g16' := g16
            simp only [frame] at g16' ⊢
            rw [g16', h1]; simp
          rw [hret] at this
          cases ev <;> simp_all
        subst hev
        refine IEnds.skip ⟨setLocal (setLocal l 15 (ωa : ℤ)) 16 ret, μ', rfl, ?_, ?_, ?_, by simp, hr, by simp⟩
        · intro x hx hx' hx'' hx4
          exact g2 x hx' hx''
        · rw [s6_frame_set, if_neg (by omega), s6_frame_set, if_neg (by omega), l17]; simp
        · rw [s6_frame_set, if_neg (by omega), s6_frame_set, if_neg (by omega), l9]; simp
  · have hf : fnd = true := by
      have : frame l 17 ≠ 0 := by simpa [Cond.Holds, Expr.val, frame] using hc
      rw [l17] at this
      cases fnd <;> simp_all
    subst hf
    refine IEnds.skip ⟨l, μ, rfl, fun _ _ _ _ _ => rfl, by simpa using l17, by simpa using l9, by simp,
      subset_rfl, by simp⟩

/-- The memory after a found candidate was stored. -/
def s6Upd {n : ℕ} (μ : ℕ → ℤ) (pos : ℕ) : Option (Word n) → (ℕ → ℤ)
  | none => μ
  | some x => Function.update μ pos (h2Q3SC x)

theorem s6_find_succ {α : Type} (xs : List α) (f : α → Bool) (j : ℕ) (hj : j < xs.length) :
    (xs.take (j+1)).find? f = match (xs.take j).find? f with
      | some y => some y
      | none => if f xs[j] then some xs[j] else none := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, List.find?_append]
  cases h : (xs.take j).find? f <;> simp

theorem s6FindLoop {el Tc u wi p accP candP : ℕ} {l0 : List ℤ} {μ : ℕ → ℤ} {r0 : Set ℤ}
    {n : ℕ} (hS : Std lim) (hd : d < lim.depth) (T xs : List (Word n)) (qw bw : Word n)
    (cv : Word n → Word n → Word n → Bool)
    (l0_0 : frame l0 0 = u) (l0_1 : frame l0 1 = wi) (l0_2 : frame l0 2 = p)
    (l0_4 : frame l0 4 = candP) (l0_5 : frame l0 5 = xs.length)
    (l0_8 : frame l0 8 = accP) (l0_9 : frame l0 9 = T.length)
    (l0_11 : frame l0 11 = h2Q3SC qw) (l0_12 : frame l0 12 = h2Q3SC bw) (l0_17 : frame l0 17 = 0)
    (hsp : accP + T.length < lim.space) (hcsp : candP + xs.length ≤ lim.space)
    (hdisj : candP + xs.length ≤ accP + T.length)
    (hcm : ∀ j (hj : j < xs.length), μ (candP+j) = h2Q3SC xs[j])
    (hcl : ∀ j < xs.length, ((candP+j : ℕ) : ℤ) ∈ r0)
    (hcall : ∀ μ' r', (∀ z, z ≠ accP + T.length → μ' z = μ z) → r0 ⊆ r' → ∀ ω : Word n,
      IMeets lim P el (d+1) [(u : ℤ),(wi : ℤ),(p : ℤ),h2Q3SC qw,h2Q3SC bw,h2Q3SC ω] μ' r' Tc
        (fun ret μ'' r'' => ret = (if cv qw bw ω then 1 else 0) ∧ μ'' = μ' ∧ r' ⊆ r'')) :
    IEnds lim P d (Stmt.for 14 (v 5) (h2q3s6Find el)) ⟨frame l0, μ⟩ r0
      (xs.length*(Tc+130)+10) fun σ' r' =>
      ∃ l' μ', σ' = ⟨frame l', μ'⟩ ∧
        (∀ x, x ≠ 9 → x ≠ 14 → x ≠ 15 → x ≠ 16 → x ≠ 17 → frame l' x = frame l0 x) ∧
        frame l' 17 = (if ((xs.find? (cv qw bw)).isSome) then 1 else 0) ∧
        frame l' 9 = ((T.length + (if ((xs.find? (cv qw bw)).isSome) then 1 else 0) : ℕ) : ℤ) ∧
        μ' = s6Upd μ (accP + T.length) (xs.find? (cv qw bw)) ∧ r0 ⊆ r' ∧
        ((xs.find? (cv qw bw)).isSome = true → ((accP+T.length : ℕ) : ℤ) ∈ r') := by
  have h100 := hS.const_le
  have hsw := hS.space_le
  have hnw : ((xs.length : ℕ) : ℤ) ≤ lim.word := by
    have : xs.length ≤ lim.space := by omega
    exact le_trans (by exact_mod_cast this) hsw
  refine IEnds.forFrame (fun j l μ' r' =>
      (∀ x, x ≠ 9 → x ≠ 14 → x ≠ 15 → x ≠ 16 → x ≠ 17 → frame l x = frame l0 x) ∧
      frame l 17 = (if (((xs.take j).find? (cv qw bw)).isSome) then 1 else 0) ∧
      frame l 9 = ((T.length + (if (((xs.take j).find? (cv qw bw)).isSome) then 1 else 0) : ℕ) : ℤ) ∧
      μ' = s6Upd μ (accP + T.length) ((xs.take j).find? (cv qw bw)) ∧ r0 ⊆ r' ∧
      (((xs.take j).find? (cv qw bw)).isSome = true → ((accP+T.length : ℕ) : ℤ) ∈ r'))
    xs.length (Tc+120) ⟨?_, ?_, ?_, rfl, subset_rfl, by simp⟩ ?_ ?_ ?_ hnw
    (by simp [Expr.cost]; nlinarith)
  · intro x hx hx' hx'' hx''' hx4
    rw [s6_frame_set, if_neg hx']
  · rw [s6_frame_set, if_neg (by omega)]; simpa using l0_17
  · rw [s6_frame_set, if_neg (by omega)]; simpa using l0_9
  · rintro j l μ' r' hj hlj ⟨gf, g17, g9, gm, gr, glive⟩
    have f0 := gf 0 (by omega) (by omega) (by omega) (by omega) (by omega)
    have f1 := gf 1 (by omega) (by omega) (by omega) (by omega) (by omega)
    have f2 := gf 2 (by omega) (by omega) (by omega) (by omega) (by omega)
    have f4 := gf 4 (by omega) (by omega) (by omega) (by omega) (by omega)
    have f8 := gf 8 (by omega) (by omega) (by omega) (by omega) (by omega)
    have f11 := gf 11 (by omega) (by omega) (by omega) (by omega) (by omega)
    have f12 := gf 12 (by omega) (by omega) (by omega) (by omega) (by omega)
    have hagree : ∀ z, z ≠ accP + T.length → μ' z = μ z := by
      intro z hz
      rw [gm]
      cases (xs.take j).find? (cv qw bw) <;> simp [s6Upd, Function.update_of_ne hz]
    have hcj : μ' (candP + j) = h2Q3SC xs[j] := by
      rw [hagree _ (by omega)]; exact hcm j hj
    have key := s6FindRound (lim := lim) (P := P) (d := d) (el := el) (Tc := Tc) (u := u) (wi := wi)
      (p := p) (accP := accP) (candP := candP) (j := j)
      (alen := T.length + (if (((xs.take j).find? (cv qw bw)).isSome) then 1 else 0))
      (ωa := h2Q3WordCode xs[j]) (l := l) (μ := μ') (r := r') hS hd (by rw [f0, l0_0])
      (by rw [f1, l0_1]) (by rw [f2, l0_2]) (by rw [f4, l0_4]) (by rw [f8, l0_8]) g9
      (qa := h2Q3WordCode qw) (ba := h2Q3WordCode bw) (by rw [f11, l0_11]) (by rw [f12, l0_12])
      hlj (fnd := ((xs.take j).find? (cv qw bw)).isSome) (ev := cv qw bw xs[j]) g17 hcj
      (gr (hcl j hj)) (by omega)
      (fun hf => by
        have : ((xs.take j).find? (cv qw bw)).isSome = false := hf
        simp [this]; omega)
      (hcall μ' r' hagree gr xs[j])
    refine key.mono (by omega) ?_
    rintro σ' r'' ⟨l', μ'', rfl, hf, h17, h9, hm, hr, hlv⟩
    have hl14 : frame l' 14 = j := by rw [hf 14 (by omega) (by omega) (by omega) (by omega)]; exact hlj
    refine ⟨l', μ'', rfl, hl14, ?_, ?_, ?_, ?_, gr.trans hr, ?_⟩
    · intro x hx hx' hx'' hx''' hx4
      rw [s6_frame_set, if_neg hx', hf x hx hx'' hx''' hx4, gf x hx hx' hx'' hx''' hx4]
    · rw [s6_frame_set, if_neg (by omega), h17, s6_find_succ xs _ j hj]
      cases h : (xs.take j).find? (cv qw bw) <;> cases hc : cv qw bw xs[j] <;> simp [h, hc]
    · rw [s6_frame_set, if_neg (by omega), h9, s6_find_succ xs _ j hj]
      cases h : (xs.take j).find? (cv qw bw) <;> cases hc : cv qw bw xs[j] <;> simp [h, hc]
    · rw [hm, gm, s6_find_succ xs _ j hj]
      cases h : (xs.take j).find? (cv qw bw) <;> cases hc : cv qw bw xs[j] <;>
        simp [h, hc, s6Upd]
    · intro hs
      rw [s6_find_succ xs _ j hj] at hs
      cases h : (xs.take j).find? (cv qw bw) <;> cases hc : cv qw bw xs[j]
      · simp [h, hc] at hs
      · have := hlv (by simp [h, hc])
        simpa [h] using this
      · have := hr (glive (by simp [h]))
        simpa using this
      · have := hr (glive (by simp [h]))
        simpa using this
  · rintro l μ' r' ⟨gf, g17, g9, gm, gr, glive⟩
    rw [List.take_length] at g17 g9 gm glive
    exact ⟨l, μ', rfl, gf, g17, g9, gm, gr, glive⟩
  · rintro j l μ' r' hj ⟨gf, -⟩
    refine ⟨trivial, ?_, reads_reg rfl⟩
    show frame l 5 = _
    rw [gf 5 (by omega) (by omega) (by omega) (by omega) (by omega), l0_5]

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
# H2 / Q3, samples P6 (`complete`): one cover pair
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}


theorem s6_gives_k {σ : State} (c : ℕ) (h : (c : ℤ) ≤ lim.word) :
    (k c).Gives lim σ (c : ℤ) := ⟨h, rfl⟩

theorem s6_gives_add {σ : State} {a b : Expr} {A B : ℤ} (ha : a.Gives lim σ A)
    (hb : b.Gives lim σ B) (h : |A+B| ≤ lim.word) : (a +' b).Gives lim σ (A+B) := by
  refine ⟨?_, ?_⟩
  · simp only [Expr.Safe, Expr.val, Op.eval]
    refine ⟨ha.1, hb.1, ?_⟩
    rw [ha.2, hb.2]; exact h
  · simp only [Expr.val, Op.eval]; rw [ha.2, hb.2]

theorem s6_gives_mul {σ : State} {a b : Expr} {A B : ℤ} (ha : a.Gives lim σ A)
    (hb : b.Gives lim σ B) (h : |A*B| ≤ lim.word) : (a *' b).Gives lim σ (A*B) := by
  refine ⟨?_, ?_⟩
  · simp only [Expr.Safe, Expr.val, Op.eval]
    refine ⟨ha.1, hb.1, ?_⟩
    rw [ha.2, hb.2]; exact h
  · simp only [Expr.val, Op.eval]; rw [ha.2, hb.2]

/-- The result of one pair, as a statement on the memory. -/
def S6PairPost {n : ℕ} (T : List (Word n)) (accP : ℕ) (μ μ' : ℕ → ℤ) (r r' : Set ℤ)
    (T' : List (Word n)) : Prop :=
  (∀ z, z ≠ accP + T.length → μ' z = μ z) ∧
  (∀ t (ht : t < T'.length), μ' (accP+t) = h2Q3SC T'[t]) ∧
  r ⊆ r' ∧ (∀ t < T'.length, ((accP+t : ℕ) : ℤ) ∈ r')

/-- The accumulator after a search. -/
def s6Nxt {n : ℕ} (T : List (Word n)) : Option (Word n) → List (Word n)
  | some x => T ++ [x]
  | none => T

theorem s6PairPost_hit {n : ℕ} {T : List (Word n)} {accP : ℕ} {μ : ℕ → ℤ} {r r' : Set ℤ}
    (hacm : ∀ t (ht : t < T.length), μ (accP+t) = h2Q3SC T[t])
    (hacl : ∀ t < T.length, ((accP+t : ℕ) : ℤ) ∈ r) (hr : r ⊆ r') :
    S6PairPost T accP μ μ r r' T :=
  ⟨fun _ _ => rfl, hacm, hr, fun t ht => hr (hacl t ht)⟩

theorem s6PairPost_find {n : ℕ} {T : List (Word n)} {accP : ℕ} {μ : ℕ → ℤ} {r r' : Set ℤ}
    (fx : Option (Word n))
    (hacm : ∀ t (ht : t < T.length), μ (accP+t) = h2Q3SC T[t])
    (hacl : ∀ t < T.length, ((accP+t : ℕ) : ℤ) ∈ r) (hr : r ⊆ r')
    (hl : fx.isSome = true → ((accP+T.length : ℕ) : ℤ) ∈ r') :
    S6PairPost T accP μ (s6Upd μ (accP+T.length) fx) r r'
      (s6Nxt T fx) := by
  cases fx with
  | none => exact (s6PairPost_hit hacm hacl hr : _)
  | some x =>
    simp only [s6Nxt]
    refine ⟨fun z hz => ?_, fun t ht => ?_, hr, fun t ht => ?_⟩
    · simp [s6Upd, Function.update_of_ne hz]
    · simp only [List.length_append, List.length_singleton] at ht
      by_cases ht' : t < T.length
      · simp only [s6Upd]
        rw [Function.update_of_ne (by omega), hacm t ht']
        simp [List.getElem_append_left ht']
      · obtain rfl : t = T.length := by omega
        simp [s6Upd]
    · simp only [List.length_append, List.length_singleton] at ht
      by_cases ht' : t < T.length
      · exact hr (hacl t ht')
      · obtain rfl : t = T.length := by omega
        exact hl rfl

theorem s6PairRound {el Tc u wi p accP candP covP i : ℕ} {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ}
    {n : ℕ} (hS : Std lim) (hd : d < lim.depth) (T xs : List (Word n)) (qw bw : Word n)
    (cv : Word n → Word n → Word n → Bool)
    (l0 : frame l 0 = u) (l1 : frame l 1 = wi) (l2 : frame l 2 = p) (l4 : frame l 4 = candP)
    (l5 : frame l 5 = xs.length) (l6 : frame l 6 = covP) (l8 : frame l 8 = accP)
    (l9 : frame l 9 = T.length) (l10 : frame l 10 = i)
    (hq : μ (covP+2*i) = h2Q3SC qw) (hb : μ (covP+2*i+1) = h2Q3SC bw)
    (hlq : ((covP+2*i : ℕ) : ℤ) ∈ r) (hlb : ((covP+2*i+1 : ℕ) : ℤ) ∈ r)
    (hcov : covP + 2*i + 1 < lim.space)
    (hsp : accP + T.length < lim.space) (hcsp : candP + xs.length ≤ lim.space)
    (hdisj : candP + xs.length ≤ accP)
    (hcm : ∀ j (hj : j < xs.length), μ (candP+j) = h2Q3SC xs[j])
    (hcl : ∀ j < xs.length, ((candP+j : ℕ) : ℤ) ∈ r)
    (hacm : ∀ t (ht : t < T.length), μ (accP+t) = h2Q3SC T[t])
    (hacl : ∀ t < T.length, ((accP+t : ℕ) : ℤ) ∈ r)
    (hcall : ∀ μ' r', (∀ z, z ≠ accP + T.length → μ' z = μ z) → r ⊆ r' → ∀ ω : Word n,
      IMeets lim P el (d+1) [(u : ℤ),(wi : ℤ),(p : ℤ),h2Q3SC qw,h2Q3SC bw,h2Q3SC ω] μ' r' Tc
        (fun ret μ'' r'' => ret = (if cv qw bw ω then 1 else 0) ∧ μ'' = μ' ∧ r' ⊆ r''))
    {TA TB : ℕ} (hTA : T.length*(Tc+40)+10 ≤ TA) (hTB : xs.length*(Tc+130)+10 ≤ TB) :
    IEnds lim P d (h2q3s6Pair el) ⟨frame l, μ⟩ r (TA+TB+120) fun σ' r' =>
      ∃ l' μ', σ' = ⟨frame l', μ'⟩ ∧
        (∀ x, x ≠ 9 → x ≠ 11 → x ≠ 12 → x ≠ 13 → x ≠ 14 → x ≠ 15 → x ≠ 16 → x ≠ 17 →
          frame l' x = frame l x) ∧
        frame l' 9 = ((h2q3s6Step xs (cv qw bw) T).length : ℕ) ∧
        S6PairPost T accP μ μ' r r' (h2q3s6Step xs (cv qw bw) T) := by
  have h100 := hS.const_le
  have hsw := hS.space_le
  have hw : ∀ m : ℕ, m ≤ lim.space → ((m : ℕ) : ℤ) ≤ lim.word := fun m hm =>
    le_trans (by exact_mod_cast hm) hsw
  have hk2 : ((2 : ℕ) : ℤ) ≤ lim.word := by push_cast; omega
  have hk1 : ((1 : ℕ) : ℤ) ≤ lim.word := by push_cast; omega
  unfold h2q3s6Pair
  -- the address of the pair
  have hv6 : (v 6).Gives lim ⟨frame l, μ⟩ (covP : ℤ) := ⟨trivial, l6⟩
  have hv10 : (v 10).Gives lim ⟨frame l, μ⟩ (i : ℤ) := ⟨trivial, l10⟩
  have hm2 : (k 2 *' v 10).Gives lim ⟨frame l, μ⟩ (((2 : ℕ) : ℤ) * (i : ℤ)) :=
    s6_gives_mul (s6_gives_k 2 hk2) hv10 (by
      rw [← Nat.cast_mul, abs_of_nonneg (Int.natCast_nonneg _)]; exact hw _ (by omega))
  have ha1 : (v 6 +' (k 2 *' v 10)).Gives lim ⟨frame l, μ⟩ ((covP+2*i : ℕ) : ℤ) := by
    have h := s6_gives_add hv6 hm2 (by
      rw [show (covP : ℤ) + ((2 : ℕ) : ℤ) * (i : ℤ) = ((covP+2*i : ℕ) : ℤ) by push_cast; ring,
        abs_of_nonneg (Int.natCast_nonneg _)]; exact hw _ (by omega))
    rwa [show (covP : ℤ) + ((2 : ℕ) : ℤ) * (i : ℤ) = ((covP+2*i : ℕ) : ℤ) by push_cast; ring] at h
  have ha2 : ((v 6 +' (k 2 *' v 10)) +' k 1).Gives lim ⟨frame l, μ⟩ ((covP+2*i+1 : ℕ) : ℤ) := by
    have h := s6_gives_add ha1 (s6_gives_k 1 hk1) (by
      rw [show ((covP+2*i : ℕ) : ℤ) + ((1 : ℕ) : ℤ) = ((covP+2*i+1 : ℕ) : ℤ) by push_cast; ring,
        abs_of_nonneg (Int.natCast_nonneg _)]; exact hw _ (by omega))
    rwa [show ((covP+2*i : ℕ) : ℤ) + ((1 : ℕ) : ℤ) = ((covP+2*i+1 : ℕ) : ℤ) by push_cast; ring] at h
  have hg1 : (M (v 6 +' (k 2 *' v 10))).Gives lim ⟨frame l, μ⟩ (h2Q3SC qw) :=
    lp_load_gives ha1 (by omega) hq
  have hg2 : (M ((v 6 +' (k 2 *' v 10)) +' k 1)).Gives lim ⟨frame l, μ⟩ (h2Q3SC bw) :=
    lp_load_gives ha2 (by omega) hb
  refine IEnds.setToThen (l := l) (h2Q3SC qw) hg1 (lp_load_reads (reads_reg rfl) ha1.2 hlq)
    (by simp [Expr.cost]) ?_
  have g1 : ∀ x, x ≠ 11 → frame (setLocal l 11 (h2Q3SC qw)) x = frame l x := fun x hx => by
    rw [s6_frame_set, if_neg hx]
  -- second load: the address expression in the new frame
  have ha2' : ((v 6 +' (k 2 *' v 10)) +' k 1).Gives lim ⟨frame (setLocal l 11 (h2Q3SC qw)), μ⟩
      ((covP+2*i+1 : ℕ) : ℤ) := by
    have hv6' : (v 6).Gives lim ⟨frame (setLocal l 11 (h2Q3SC qw)), μ⟩ (covP : ℤ) :=
      ⟨trivial, by show frame (setLocal l 11 (h2Q3SC qw)) 6 = _; rw [g1 6 (by omega), l6]⟩
    have hv10' : (v 10).Gives lim ⟨frame (setLocal l 11 (h2Q3SC qw)), μ⟩ (i : ℤ) :=
      ⟨trivial, by show frame (setLocal l 11 (h2Q3SC qw)) 10 = _; rw [g1 10 (by omega), l10]⟩
    have hm2' : (k 2 *' v 10).Gives lim ⟨frame (setLocal l 11 (h2Q3SC qw)), μ⟩
        (((2 : ℕ) : ℤ) * (i : ℤ)) :=
      s6_gives_mul (s6_gives_k 2 hk2) hv10' (by
        rw [← Nat.cast_mul, abs_of_nonneg (Int.natCast_nonneg _)]; exact hw _ (by omega))
    have h1 := s6_gives_add hv6' hm2' (by
      rw [show (covP : ℤ) + ((2 : ℕ) : ℤ) * (i : ℤ) = ((covP+2*i : ℕ) : ℤ) by push_cast; ring,
        abs_of_nonneg (Int.natCast_nonneg _)]; exact hw _ (by omega))
    have h := s6_gives_add h1 (s6_gives_k 1 hk1) (by
      rw [show (covP : ℤ) + ((2 : ℕ) : ℤ) * (i : ℤ) + ((1 : ℕ) : ℤ) = ((covP+2*i+1 : ℕ) : ℤ) by
        push_cast; ring, abs_of_nonneg (Int.natCast_nonneg _)]; exact hw _ (by omega))
    rwa [show (covP : ℤ) + ((2 : ℕ) : ℤ) * (i : ℤ) + ((1 : ℕ) : ℤ) = ((covP+2*i+1 : ℕ) : ℤ) by
        push_cast; ring] at h
  have hg2' : (M ((v 6 +' (k 2 *' v 10)) +' k 1)).Gives lim
      ⟨frame (setLocal l 11 (h2Q3SC qw)), μ⟩ (h2Q3SC bw) :=
    lp_load_gives ha2' (by omega) hb
  refine IEnds.setToThen (l := setLocal l 11 (h2Q3SC qw)) (h2Q3SC bw) hg2'
    (lp_load_reads (reads_reg rfl) ha2'.2 hlb) (by simp [Expr.cost]) ?_
  refine IEnds.setToThen (l := setLocal (setLocal l 11 (h2Q3SC qw)) 12 (h2Q3SC bw)) 0
    ⟨by simp [Expr.Safe]; omega, by simp [Expr.val]⟩ (reads_reg rfl) (by simp [Expr.cost]) ?_
  obtain ⟨l3, hl3⟩ : ∃ l3, l3 = setLocal (setLocal (setLocal l 11 (h2Q3SC qw)) 12 (h2Q3SC bw)) 13 0 :=
    ⟨_, rfl⟩
  rw [← hl3]
  have f3 : ∀ x, x ≠ 11 → x ≠ 12 → x ≠ 13 → frame l3 x = frame l x := by
    intro x h1 h2 h3
    rw [hl3, s6_frame_set, if_neg h3, s6_frame_set, if_neg h2, s6_frame_set, if_neg h1]
  have f3_11 : frame l3 11 = h2Q3SC qw := by
    rw [hl3, s6_frame_set, if_neg (by omega), s6_frame_set, if_neg (by omega), s6_frame_set, if_pos rfl]
  have f3_12 : frame l3 12 = h2Q3SC bw := by
    rw [hl3, s6_frame_set, if_neg (by omega), s6_frame_set, if_pos rfl]
  have f3_13 : frame l3 13 = 0 := by
    rw [hl3, s6_frame_set, if_pos rfl]
  refine IEnds.seq TA ((s6ScanLoop (P := P) (d := d) (el := el) (Tc := Tc) (u := u) (wi := wi)
    (p := p) (accP := accP) (l0 := l3) (μ := μ) (r0 := r) hS hd T qw bw cv
    (by rw [f3 0 (by omega) (by omega) (by omega), l0]) (by rw [f3 1 (by omega) (by omega) (by omega), l1])
    (by rw [f3 2 (by omega) (by omega) (by omega), l2]) (by rw [f3 8 (by omega) (by omega) (by omega), l8])
    (by rw [f3 9 (by omega) (by omega) (by omega), l9]) f3_11 f3_12 f3_13 (by omega) hacm hacl
    (fun r' hr ω => hcall μ r' (fun _ _ => rfl) hr ω)).mono hTA (fun _ _ h => h)) ?_ (by simp only [Expr.cost, Cond.cost]; omega)
  rintro σ1 r1 ⟨lm, rfl, hf4, h13, hr1⟩
  have f4 : ∀ x, x ≠ 11 → x ≠ 12 → x ≠ 13 → x ≠ 14 → x ≠ 16 → frame lm x = frame l x := by
    intro x h1 h2 h3 h4 h5
    rw [hf4 x h3 h4 h5, f3 x h1 h2 h3]
  refine IEnds.ite (c := v 13 =' k 0) ⟨trivial, by simp [Expr.Safe]; omega⟩
    ⟨reads_reg rfl, reads_reg rfl⟩ (fun hc => ?_) (fun hc => ?_) (by simp [Cond.cost, Expr.cost] <;> omega)
  · -- no hit
    have hany : T.any (cv qw bw) = false := by
      have : frame lm 13 = 0 := by simpa [Cond.Holds, Expr.val, frame] using hc
      rw [h13] at this
      cases h : T.any (cv qw bw) <;> simp_all
    refine IEnds.setToThen (l := lm) 0 ⟨by simp [Expr.Safe]; omega, by simp [Expr.val]⟩
      (reads_reg rfl) (by simp [Expr.cost] <;> omega) ?_
    have g5 : ∀ x, x ≠ 17 → frame (setLocal lm 17 0) x = frame lm x := fun x hx => by
      rw [s6_frame_set, if_neg hx]
    have key := s6FindLoop (P := P) (d := d) (el := el) (Tc := Tc) (u := u) (wi := wi) (p := p)
      (accP := accP) (candP := candP) (l0 := setLocal lm 17 0) (μ := μ) (r0 := r1) hS hd T xs qw bw cv
      (by rw [g5 0 (by omega), f4 0 (by omega) (by omega) (by omega) (by omega) (by omega), l0])
      (by rw [g5 1 (by omega), f4 1 (by omega) (by omega) (by omega) (by omega) (by omega), l1])
      (by rw [g5 2 (by omega), f4 2 (by omega) (by omega) (by omega) (by omega) (by omega), l2])
      (by rw [g5 4 (by omega), f4 4 (by omega) (by omega) (by omega) (by omega) (by omega), l4])
      (by rw [g5 5 (by omega), f4 5 (by omega) (by omega) (by omega) (by omega) (by omega), l5])
      (by rw [g5 8 (by omega), f4 8 (by omega) (by omega) (by omega) (by omega) (by omega), l8])
      (by rw [g5 9 (by omega), f4 9 (by omega) (by omega) (by omega) (by omega) (by omega), l9])
      (by rw [g5 11 (by omega), hf4 11 (by omega) (by omega) (by omega), f3_11])
      (by rw [g5 12 (by omega), hf4 12 (by omega) (by omega) (by omega), f3_12])
      (by rw [s6_frame_set, if_pos rfl]) hsp hcsp (by omega) hcm
      (fun j hj => hr1 (hcl j hj))
      (fun μ' r' hag hr => hcall μ' r' hag (hr1.trans hr))
    refine key.mono (by simp only [Cond.cost, Expr.cost]; omega) ?_
    rintro σ' r' ⟨l', μ', rfl, hf, h17, h9, hm, hr, hlv⟩
    have hstep : h2q3s6Step xs (cv qw bw) T = s6Nxt T (xs.find? (cv qw bw)) := by
      unfold h2q3s6Step; rw [if_neg (by simp [hany])]; cases xs.find? (cv qw bw) <;> rfl
    refine ⟨l', μ', rfl, ?_, ?_, ?_⟩
    · intro x h9' h11 h12 h13' h14 h15 h16 h17'
      rw [hf x h9' h14 h15 h16 h17', g5 x h17', f4 x h11 h12 h13' h14 h16]
    · rw [hstep, h9]
      cases xs.find? (cv qw bw) <;> simp [s6Nxt]
    · rw [hstep, hm]
      exact s6PairPost_find _ hacm hacl (hr1.trans hr) hlv
  · -- hit
    have hany : T.any (cv qw bw) = true := by
      have : frame lm 13 ≠ 0 := by simpa [Cond.Holds, Expr.val, frame] using hc
      rw [h13] at this
      cases h : T.any (cv qw bw) <;> simp_all
    have hstep : h2q3s6Step xs (cv qw bw) T = T := by unfold h2q3s6Step; simp [hany]
    refine IEnds.skip ⟨lm, μ, rfl, ?_, ?_, ?_⟩
    · intro x h9' h11 h12 h13' h14 h15 h16 h17'
      exact f4 x h11 h12 h13' h14 h16
    · rw [hstep, f4 9 (by omega) (by omega) (by omega) (by omega) (by omega), l9]
    · rw [hstep]; exact s6PairPost_hit hacm hacl (hr1)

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
# H2 / Q3, samples P6 (`complete`): the loop over the cover pairs
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The accumulator after the first `i` pairs. -/
def s6Acc {n : ℕ} (xs : List (Word n)) (cv : Word n → Word n → Word n → Bool)
    (pairs : List (Word n × Word n)) (T0 : List (Word n)) (i : ℕ) : List (Word n) :=
  (pairs.take i).foldl (fun T qb => h2q3s6Step xs (cv qb.1 qb.2) T) T0

theorem s6Acc_succ {n : ℕ} (xs : List (Word n)) (cv : Word n → Word n → Word n → Bool)
    (pairs : List (Word n × Word n)) (T0 : List (Word n)) (i : ℕ) (hi : i < pairs.length) :
    s6Acc xs cv pairs T0 (i+1) = h2q3s6Step xs (cv pairs[i].1 pairs[i].2) (s6Acc xs cv pairs T0 i) := by
  unfold s6Acc
  rw [List.take_add_one, List.getElem?_eq_getElem hi]
  simp only [List.foldl_append, Option.toList_some, List.foldl_cons, List.foldl_nil]

theorem s6Acc_len_pairs {n : ℕ} (xs : List (Word n)) (cv : Word n → Word n → Word n → Bool)
    (pairs : List (Word n × Word n)) (T0 : List (Word n)) (i : ℕ) :
    (s6Acc xs cv pairs T0 i).length ≤ T0.length + i := by
  unfold s6Acc
  have := h2q3s6_fold_len_pairs xs (fun (qb : Word n × Word n) => cv qb.1 qb.2) (pairs.take i) T0
  have h2 : (pairs.take i).length ≤ i := List.length_take_le _ _
  omega

theorem s6Acc_len_xs {n : ℕ} (xs : List (Word n)) (cv : Word n → Word n → Word n → Bool)
    (pairs : List (Word n × Word n)) (T0 : List (Word n)) (i : ℕ) :
    (s6Acc xs cv pairs T0 i).length ≤ T0.length + xs.length :=
  h2q3s6_fold_len_xs xs (fun (qb : Word n × Word n) => cv qb.1 qb.2) (pairs.take i) T0

theorem s6PairLoop {el Tc u wi p accP candP covP : ℕ} {l0 : List ℤ} {μ : ℕ → ℤ} {r0 : Set ℤ}
    {n : ℕ} (hS : Std lim) (hd : d < lim.depth) (T0 xs : List (Word n))
    (pairs : List (Word n × Word n)) (cv : Word n → Word n → Word n → Bool)
    (l0_0 : frame l0 0 = u) (l0_1 : frame l0 1 = wi) (l0_2 : frame l0 2 = p)
    (l0_4 : frame l0 4 = candP) (l0_5 : frame l0 5 = xs.length) (l0_6 : frame l0 6 = covP)
    (l0_7 : frame l0 7 = pairs.length) (l0_8 : frame l0 8 = accP) (l0_9 : frame l0 9 = T0.length)
    (hT0 : T0.length ≤ xs.length) (hcap : accP + xs.length + pairs.length ≤ lim.space)
    (hd1 : candP + xs.length ≤ accP) (hd2 : covP + 2*pairs.length ≤ accP)
    (hcm : ∀ j (hj : j < xs.length), μ (candP+j) = h2Q3SC xs[j])
    (hcl : ∀ j < xs.length, ((candP+j : ℕ) : ℤ) ∈ r0)
    (hpq : ∀ i (hi : i < pairs.length), μ (covP+2*i) = h2Q3SC pairs[i].1)
    (hpb : ∀ i (hi : i < pairs.length), μ (covP+2*i+1) = h2Q3SC pairs[i].2)
    (hpl : ∀ i < pairs.length, ((covP+2*i : ℕ) : ℤ) ∈ r0 ∧ ((covP+2*i+1 : ℕ) : ℤ) ∈ r0)
    (hT0m : ∀ t (ht : t < T0.length), μ (accP+t) = h2Q3SC T0[t])
    (hT0l : ∀ t < T0.length, ((accP+t : ℕ) : ℤ) ∈ r0)
    (hel : ∀ μ' r', (∀ z, z < accP → μ' z = μ z) → r0 ⊆ r' → ∀ q b ω : Word n,
      IMeets lim P el (d+1) [(u : ℤ),(wi : ℤ),(p : ℤ),h2Q3SC q,h2Q3SC b,h2Q3SC ω] μ' r' Tc
        (fun ret μ'' r'' => ret = (if cv q b ω then 1 else 0) ∧ μ'' = μ' ∧ r' ⊆ r''))
    {TA TB : ℕ} (hTA : (T0.length+xs.length)*(Tc+40)+10 ≤ TA) (hTB : xs.length*(Tc+130)+10 ≤ TB) :
    IEnds lim P d (Stmt.for 10 (v 7) (h2q3s6Pair el)) ⟨frame l0, μ⟩ r0
      (pairs.length*(TA+TB+130)+10) fun σ' r' =>
      ∃ l' μ', σ' = ⟨frame l', μ'⟩ ∧
        (∀ x, x ≠ 9 → x ≠ 10 → x ≠ 11 → x ≠ 12 → x ≠ 13 → x ≠ 14 → x ≠ 15 → x ≠ 16 → x ≠ 17 →
          frame l' x = frame l0 x) ∧
        frame l' 9 = (s6Acc xs cv pairs T0 pairs.length).length ∧
        (∀ z, (z < accP ∨ accP + xs.length + pairs.length ≤ z) → μ' z = μ z) ∧
        (∀ t (ht : t < (s6Acc xs cv pairs T0 pairs.length).length),
          μ' (accP+t) = h2Q3SC (s6Acc xs cv pairs T0 pairs.length)[t]) ∧
        r0 ⊆ r' ∧ (∀ t < (s6Acc xs cv pairs T0 pairs.length).length, ((accP+t : ℕ) : ℤ) ∈ r') := by
  have h100 := hS.const_le
  have hsw := hS.space_le
  have hnw : ((pairs.length : ℕ) : ℤ) ≤ lim.word := by
    have : pairs.length ≤ lim.space := by omega
    exact le_trans (by exact_mod_cast this) hsw
  refine IEnds.forFrame (fun i l μ' r' =>
      (∀ x, x ≠ 9 → x ≠ 10 → x ≠ 11 → x ≠ 12 → x ≠ 13 → x ≠ 14 → x ≠ 15 → x ≠ 16 → x ≠ 17 →
        frame l x = frame l0 x) ∧
      frame l 9 = (s6Acc xs cv pairs T0 i).length ∧
      (∀ z, (z < accP ∨ accP + xs.length + pairs.length ≤ z) → μ' z = μ z) ∧
      (∀ t (ht : t < (s6Acc xs cv pairs T0 i).length),
        μ' (accP+t) = h2Q3SC (s6Acc xs cv pairs T0 i)[t]) ∧
      r0 ⊆ r' ∧ (∀ t < (s6Acc xs cv pairs T0 i).length, ((accP+t : ℕ) : ℤ) ∈ r'))
    pairs.length (TA+TB+120) ⟨?_, ?_, fun _ _ => rfl, ?_, subset_rfl, ?_⟩ ?_ ?_ ?_ hnw
    (by simp [Expr.cost]; nlinarith)
  · intro x h9 h10 h11 h12 h13 h14 h15 h16 h17
    rw [s6_frame_set, if_neg h10]
  · rw [s6_frame_set, if_neg (by omega)]; simpa [s6Acc] using l0_9
  · intro t ht; exact hT0m t (by simpa [s6Acc] using ht)
  · intro t ht; exact hT0l t (by simpa [s6Acc] using ht)
  · rintro i l μ' r' hi hli ⟨gf, g9, gz, gm, gr, gl⟩
    have f0 := gf 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have f1 := gf 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have f2 := gf 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have f4 := gf 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have f5 := gf 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have f6 := gf 6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have f8 := gf 8 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hlenA := s6Acc_len_pairs xs cv pairs T0 i
    have hlenB := s6Acc_len_xs xs cv pairs T0 i
    have hz : ∀ z, z < accP → μ' z = μ z := fun z hz => gz z (Or.inl hz)
    have key := s6PairRound (lim := lim) (P := P) (d := d) (el := el) (Tc := Tc) (u := u) (wi := wi)
      (p := p) (accP := accP) (candP := candP) (covP := covP) (i := i) (l := l) (μ := μ') (r := r')
      (TA := TA) (TB := TB) hS hd (s6Acc xs cv pairs T0 i) xs pairs[i].1 pairs[i].2 cv
      (by rw [f0, l0_0]) (by rw [f1, l0_1]) (by rw [f2, l0_2]) (by rw [f4, l0_4])
      (by rw [f5, l0_5]) (by rw [f6, l0_6]) (by rw [f8, l0_8]) g9 hli
      (by rw [hz (covP+2*i) (by omega)]; exact hpq i hi) (by rw [hz (covP+2*i+1) (by omega)]; exact hpb i hi)
      (gr (hpl i hi).1) (gr (hpl i hi).2) (by omega) (by omega) (by omega) hd1
      (fun j hj => by rw [hz (candP+j) (by omega)]; exact hcm j hj) (fun j hj => gr (hcl j hj)) gm gl
      (fun μ'' r'' hag hr => hel μ'' r'' (fun z hzz => by
        rw [hag z (by omega)]; exact hz z hzz) (gr.trans hr) _ _)
      (le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hlenB) _) hTA) hTB
    refine key.mono (by omega) ?_
    rintro σ' r'' ⟨l', μ'', rfl, hf, h9', hpost⟩
    obtain ⟨hp1, hp2, hp3, hp4⟩ := hpost
    have hl10 : frame l' 10 = i := by
      rw [hf 10 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact hli
    refine ⟨l', μ'', rfl, hl10, ?_, ?_, ?_, ?_, gr.trans hp3, ?_⟩
    · intro x h9 h10 h11 h12 h13 h14 h15 h16 h17
      rw [s6_frame_set, if_neg h10, hf x h9 h11 h12 h13 h14 h15 h16 h17, gf x h9 h10 h11 h12 h13 h14 h15 h16 h17]
    · rw [s6_frame_set, if_neg (by omega), h9', s6Acc_succ xs cv pairs T0 i hi]
    · intro z hzz
      rw [hp1 z (by omega)]; exact gz z hzz
    · rw [s6Acc_succ xs cv pairs T0 i hi]; exact hp2
    · rw [s6Acc_succ xs cv pairs T0 i hi]; exact hp4
  · rintro l μ' r' ⟨gf, g9, gz, gm, gr, gl⟩
    exact ⟨l, μ', rfl, gf, g9, gz, gm, gr, gl⟩
  · rintro j l μ' r' hj ⟨gf, -⟩
    refine ⟨trivial, ?_, reads_reg rfl⟩
    show frame l 7 = _
    rw [gf 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), l0_7]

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
# H2 / Q3, samples P6 (`complete`): the body
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem s6LoadK {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {s val T x : ℕ} {st : Stmt}
    {Q : State → Set ℤ → Prop} (c : ℕ) (hS : Std lim) (l3 : frame l 3 = s) (hv : μ (s+c) = val)
    (hl : ((s+c : ℕ) : ℤ) ∈ r) (hsp : s + c < lim.space)
    (hT : (M (v 3 +' k c)).cost + 1 ≤ T)
    (h : IEnds lim P d st ⟨frame (setLocal l x (val : ℤ)), μ⟩ r (T-((M (v 3 +' k c)).cost+1)) Q) :
    IEnds lim P d (.set x (M (v 3 +' k c)) ;; st) ⟨frame l, μ⟩ r T Q := by
  have h100 := hS.const_le
  have hsw := hS.space_le
  have hc : (c : ℤ) ≤ lim.word := by
    have : c ≤ lim.space := by omega
    exact le_trans (by exact_mod_cast this) hsw
  have ha : (v 3 +' k c).Gives lim ⟨frame l, μ⟩ ((s+c : ℕ) : ℤ) := by
    have h := s6_gives_add (σ := ⟨frame l, μ⟩) (a := v 3) (b := k c) (A := (s : ℤ)) (B := (c : ℤ))
      ⟨trivial, l3⟩ (s6_gives_k c hc) (by
        rw [← Nat.cast_add, abs_of_nonneg (Int.natCast_nonneg _)]
        exact le_trans (by exact_mod_cast (by omega : s + c ≤ lim.space)) hsw)
    rwa [← Nat.cast_add] at h
  exact IEnds.setToThen (l := l) (val : ℤ) (lp_load_gives ha hsp hv)
    (lp_load_reads (reads_reg rfl) ha.2 hl) hT h

theorem s6Load0 {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {s val T x : ℕ} {st : Stmt}
    {Q : State → Set ℤ → Prop} (hS : Std lim) (l3 : frame l 3 = s) (hv : μ s = val)
    (hl : ((s : ℕ) : ℤ) ∈ r) (hsp : s < lim.space)
    (hT : (M (v 3)).cost + 1 ≤ T)
    (h : IEnds lim P d st ⟨frame (setLocal l x (val : ℤ)), μ⟩ r (T-((M (v 3)).cost+1)) Q) :
    IEnds lim P d (.set x (M (v 3)) ;; st) ⟨frame l, μ⟩ r T Q := by
  have ha : (v 3).Gives lim ⟨frame l, μ⟩ (s : ℤ) := ⟨trivial, l3⟩
  exact IEnds.setToThen (l := l) (val : ℤ) (lp_load_gives (addr := s) ha hsp hv)
    (lp_load_reads (reads_reg rfl) ha.2 hl) hT h

theorem s6BodyIEnds {el Tc u wi p s accP candP covP : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    {n : ℕ} (hS : Std lim) (hd : d < lim.depth) (T0 xs : List (Word n))
    (pairs : List (Word n × Word n)) (cv : Word n → Word n → Word n → Bool)
    (hh0 : μ s = candP) (hh1 : μ (s+1) = xs.length) (hh2 : μ (s+2) = covP)
    (hh3 : μ (s+3) = pairs.length) (hh12 : μ (s+12) = accP) (hh13 : μ (s+13) = T0.length)
    (hhl : ∀ c, c ≤ 13 → ((s+c : ℕ) : ℤ) ∈ r) (hs14 : s + 14 ≤ candP)
    (hT0 : T0.length ≤ xs.length) (hcap : accP + xs.length + pairs.length ≤ lim.space)
    (hd1 : candP + xs.length ≤ accP) (hd2 : covP + 2*pairs.length ≤ accP)
    (hcm : ∀ j (hj : j < xs.length), μ (candP+j) = h2Q3SC xs[j])
    (hcl : ∀ j < xs.length, ((candP+j : ℕ) : ℤ) ∈ r)
    (hpq : ∀ i (hi : i < pairs.length), μ (covP+2*i) = h2Q3SC pairs[i].1)
    (hpb : ∀ i (hi : i < pairs.length), μ (covP+2*i+1) = h2Q3SC pairs[i].2)
    (hpl : ∀ i < pairs.length, ((covP+2*i : ℕ) : ℤ) ∈ r ∧ ((covP+2*i+1 : ℕ) : ℤ) ∈ r)
    (hT0m : ∀ t (ht : t < T0.length), μ (accP+t) = h2Q3SC T0[t])
    (hT0l : ∀ t < T0.length, ((accP+t : ℕ) : ℤ) ∈ r)
    (hel : ∀ μ' r', (∀ z, z < accP → μ' z = μ z) → r ⊆ r' → ∀ q b ω : Word n,
      IMeets lim P el (d+1) [(u : ℤ),(wi : ℤ),(p : ℤ),h2Q3SC q,h2Q3SC b,h2Q3SC ω] μ' r' Tc
        (fun ret μ'' r'' => ret = (if cv q b ω then 1 else 0) ∧ μ'' = μ' ∧ r' ⊆ r''))
    {TA TB : ℕ} (hTA : (T0.length+xs.length)*(Tc+40)+10 ≤ TA) (hTB : xs.length*(Tc+130)+10 ≤ TB) :
    IEnds lim P d (h2q3s6Body el) ⟨frame [(u : ℤ),(wi : ℤ),(p : ℤ),(s : ℤ)], μ⟩ r
      (pairs.length*(TA+TB+130)+100) fun σ' r' =>
      (∀ z, ((z < accP ∧ z ≠ s+13) ∨ accP + xs.length + pairs.length ≤ z) → σ'.mem z = μ z) ∧
      σ'.mem (s+13) = ((s6Acc xs cv pairs T0 pairs.length).length : ℤ) ∧
      (∀ t (ht : t < (s6Acc xs cv pairs T0 pairs.length).length),
        σ'.mem (accP+t) = h2Q3SC (s6Acc xs cv pairs T0 pairs.length)[t]) ∧
      r ⊆ r' ∧ ((s+13 : ℕ) : ℤ) ∈ r' ∧
      (∀ t < (s6Acc xs cv pairs T0 pairs.length).length, ((accP+t : ℕ) : ℤ) ∈ r') := by
  have h100 := hS.const_le
  have hsw := hS.space_le
  unfold h2q3s6Body
  have hsp : ∀ c, c ≤ 13 → s + c < lim.space := fun c hc => by omega
  have s0 : frame [(u : ℤ),(wi : ℤ),(p : ℤ),(s : ℤ)] 3 = s := by simp [frame]
  have fs : ∀ (l : List ℤ) (x y : ℕ) (z : ℤ), y ≠ x → frame (setLocal l x z) y = frame l y :=
    fun l x y z h => by rw [s6_frame_set, if_neg h]
  refine s6Load0 hS s0 hh0 (by simpa using hhl 0 (by omega)) (hsp 0 (by omega))
    (by simp [Expr.cost] <;> omega) ?_
  have a1 : frame (setLocal [(u : ℤ),(wi : ℤ),(p : ℤ),(s : ℤ)] 4 (candP : ℤ)) 3 = s := by
    rw [fs _ _ _ _ (by omega)]; exact s0
  refine s6LoadK 1 hS a1 hh1 (hhl 1 (by omega)) (hsp 1 (by omega)) (by simp [Expr.cost] <;> omega) ?_
  have a2 : frame (setLocal (setLocal [(u : ℤ),(wi : ℤ),(p : ℤ),(s : ℤ)] 4 (candP : ℤ)) 5
      (xs.length : ℤ)) 3 = s := by rw [fs _ _ _ _ (by omega)]; exact a1
  refine s6LoadK 2 hS a2 hh2 (hhl 2 (by omega)) (hsp 2 (by omega)) (by simp [Expr.cost] <;> omega) ?_
  have a3 : frame (setLocal (setLocal (setLocal [(u : ℤ),(wi : ℤ),(p : ℤ),(s : ℤ)] 4 (candP : ℤ)) 5
      (xs.length : ℤ)) 6 (covP : ℤ)) 3 = s := by rw [fs _ _ _ _ (by omega)]; exact a2
  refine s6LoadK 3 hS a3 hh3 (hhl 3 (by omega)) (hsp 3 (by omega)) (by simp [Expr.cost] <;> omega) ?_
  have a4 : frame (setLocal (setLocal (setLocal (setLocal [(u : ℤ),(wi : ℤ),(p : ℤ),(s : ℤ)] 4
      (candP : ℤ)) 5 (xs.length : ℤ)) 6 (covP : ℤ)) 7 (pairs.length : ℤ)) 3 = s := by
    rw [fs _ _ _ _ (by omega)]; exact a3
  refine s6LoadK 12 hS a4 hh12 (hhl 12 (by omega)) (hsp 12 (by omega)) (by simp [Expr.cost] <;> omega) ?_
  have a5 : frame (setLocal (setLocal (setLocal (setLocal (setLocal [(u : ℤ),(wi : ℤ),(p : ℤ),(s : ℤ)]
      4 (candP : ℤ)) 5 (xs.length : ℤ)) 6 (covP : ℤ)) 7 (pairs.length : ℤ)) 8 (accP : ℤ)) 3 = s := by
    rw [fs _ _ _ _ (by omega)]; exact a4
  refine s6LoadK 13 hS a5 hh13 (hhl 13 (by omega)) (hsp 13 (by omega)) (by simp [Expr.cost] <;> omega) ?_
  obtain ⟨L6, hL6⟩ : ∃ L6, L6 = setLocal (setLocal (setLocal (setLocal (setLocal (setLocal
      [(u : ℤ),(wi : ℤ),(p : ℤ),(s : ℤ)] 4 (candP : ℤ)) 5 (xs.length : ℤ)) 6 (covP : ℤ)) 7
      (pairs.length : ℤ)) 8 (accP : ℤ)) 9 (T0.length : ℤ) := ⟨_, rfl⟩
  rw [← hL6]
  have q0 : frame L6 0 = u := by rw [hL6]; simp [s6_frame_set, frame]
  have q1 : frame L6 1 = wi := by rw [hL6]; simp [s6_frame_set, frame]
  have q2 : frame L6 2 = p := by rw [hL6]; simp [s6_frame_set, frame]
  have q3 : frame L6 3 = s := by rw [hL6]; simp [s6_frame_set, frame]
  have q4 : frame L6 4 = candP := by rw [hL6]; simp [s6_frame_set, frame]
  have q5 : frame L6 5 = xs.length := by rw [hL6]; simp [s6_frame_set, frame]
  have q6 : frame L6 6 = covP := by rw [hL6]; simp [s6_frame_set, frame]
  have q7 : frame L6 7 = pairs.length := by rw [hL6]; simp [s6_frame_set, frame]
  have q8 : frame L6 8 = accP := by rw [hL6]; simp [s6_frame_set, frame]
  have q9 : frame L6 9 = T0.length := by rw [hL6]; simp [s6_frame_set, frame]
  have hloop := s6PairLoop (lim := lim) (P := P) (d := d) (el := el) (Tc := Tc) (u := u) (wi := wi)
    (p := p) (accP := accP) (candP := candP) (covP := covP) (l0 := L6) (μ := μ) (r0 := r)
    (TA := TA) (TB := TB) hS hd T0 xs pairs cv q0 q1 q2 q4 q5 q6 q7 q8 q9 hT0 hcap hd1 hd2 hcm hcl
    hpq hpb hpl hT0m hT0l hel hTA hTB
  refine IEnds.seq (pairs.length*(TA+TB+130)+10) hloop ?_ (by simp only [Expr.cost]; omega)
  rintro σ' r' ⟨l', μ', rfl, hf, h9, hz, hm, hr, hl⟩
  have l3' : frame l' 3 = s := by
    rw [hf 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega), q3]
  have hs13 : s + 13 < lim.space := hsp 13 (by omega)
  have hsw13 : ((s+13 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hs13.le) hsw
  have hk13 : ((13 : ℕ) : ℤ) ≤ lim.word := by push_cast; omega
  have hgA : (v 3 +' k 13).Gives lim ⟨frame l', μ'⟩ ((s+13 : ℕ) : ℤ) := by
    have h := s6_gives_add (σ := ⟨frame l', μ'⟩) (a := v 3) (b := k 13) (A := (s : ℤ)) (B := ((13 : ℕ) : ℤ))
      ⟨trivial, l3'⟩ (s6_gives_k 13 hk13) (by
        rw [← Nat.cast_add, abs_of_nonneg (Int.natCast_nonneg _)]; exact hsw13)
    rwa [← Nat.cast_add] at h
  have hgV : (v 9).Gives lim ⟨frame l', μ'⟩ (((s6Acc xs cv pairs T0 pairs.length).length : ℕ) : ℤ) :=
    ⟨trivial, h9⟩
  refine IEnds.storeTo (l := l') (μ := μ') (s+13) (((s6Acc xs cv pairs T0 pairs.length).length : ℕ) : ℤ)
    ⟨hgA, hgV, hs13⟩ (reads_reg rfl) (reads_reg rfl) (by simp [Expr.cost] <;> omega) ?_
  refine ⟨fun z hzz => ?_, ?_, fun t ht => ?_, hr.trans (Set.subset_insert _ _),
    Set.mem_insert _ _, fun t ht => Set.mem_insert_of_mem _ (hl t ht)⟩
  · have hne : z ≠ s+13 := by rcases hzz with h | h <;> omega
    show Function.update μ' (s+13) _ z = μ z
    rw [Function.update_of_ne hne]
    exact hz z (by rcases hzz with h | h
                   · exact Or.inl h.1
                   · exact Or.inr h)
  · show Function.update μ' (s+13) _ (s+13) = _
    rw [Function.update_self]
  · show Function.update μ' (s+13) _ (accP+t) = _
    rw [Function.update_of_ne (by omega)]
    exact hm t ht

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
# H2 / Q3, samples P6 (`complete`): the part

`complete(u,wi,p,s)` appends to the accepted array, for every cover pair whose cover set is
missed, the first eligible candidate. The proof: pure layer `P6Math`, program `P6Code`, rounds
`P6Scan`/`P6Find`/`P6Pair`, pair loop `P6Loop`, body `P6Body`, and this file (clock, unpacking of
the workspace, the part).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

/-! ## Transport of the context and the word table (the memory below the workspace is kept) -/

theorem h2q3s6t_seg_trans {μ μ' : ℕ → ℤ} {a : ℕ} {l : List ℤ} (h : Seg μ a l)
    (hμ : ∀ i < l.length, μ' (a+i) = μ (a+i)) : Seg μ' a l := fun i hi => by
  rw [hμ i hi]; exact h i hi

theorem h2q3s6t_span_mono {r r' : Set ℤ} {a l : ℤ} (h : oracleLightDenseSpan r a l) (hr : r ⊆ r') :
    oracleLightDenseSpan r' a l := fun i h1 h2 => hr (h i h1 h2)

theorem h2q3s6t_in_mono {r r' : Set ℤ} {lo hi a l : ℕ} (h : H2Q3SIn r lo hi a l) (hr : r ⊆ r') :
    H2Q3SIn r' lo hi a l := ⟨h.1, h.2.1, h2q3s6t_span_mono h.2.2 hr⟩

theorem h2q3s6t_ctxWords_length (U : UnitSpec) (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ)
    (a b c d e : ℕ) : (h2Q3SCtxWords U A ρ a b c d e).length = h2Q3SCtxW U.L := by
  simp [h2Q3SCtxWords, h2Q3SCtxW]; ring

theorem h2q3s6t_hist_length {n : ℕ} (L : ℕ) (h : Hist n) : (h2Q3HistWords L h).length = L+2 := by
  simp [h2Q3HistWords]

theorem h2q3s6t_cat_length {n : ℕ} (L : ℕ) (l : List (Hist n)) :
    (l.flatMap (h2Q3HistWords L)).length = (L+2)*l.length := by
  induction l with
  | nil => simp
  | cons h t ih =>
    rw [List.flatMap_cons, List.length_append, ih, h2q3s6t_hist_length]
    simp [Nat.mul_succ]; ring

theorem h2q3s6t_ctx_trans {U : UnitSpec} {Ac : UnitAct U} {ρ : Fin (U.L+1) → ℕ} {μ μ' : ℕ → ℤ}
    {r r' : Set ℤ} {u top : ℕ} (h : H2Q3SCtxAt U Ac ρ μ r u top) (hμ : ∀ z < top, μ' z = μ z)
    (hr : r ⊆ r') : H2Q3SCtxAt U Ac ρ μ' r' u top := by
  obtain ⟨catJ, catL, s1, i1, s2, i2, dj, s3, i3, dl⟩ := h
  refine ⟨catJ, catL, ?_, h2q3s6t_in_mono i1 hr, ?_, h2q3s6t_in_mono i2 hr, dj, ?_,
    h2q3s6t_in_mono i3 hr, dl⟩
  · refine h2q3s6t_seg_trans s1 fun i hi => hμ _ ?_
    rw [h2q3s6t_ctxWords_length] at hi; have := i1.2.1; omega
  · refine h2q3s6t_seg_trans s2 fun i hi => hμ _ ?_
    rw [h2q3s6t_cat_length] at hi; have := i2.2.1; omega
  · refine h2q3s6t_seg_trans s3 fun i hi => hμ _ ?_
    rw [h2q3s6t_cat_length] at hi; have := i3.2.1; omega

theorem h2q3s6t_wi_trans {U : UnitSpec} {Ac : UnitAct U} {μ μ' : ℕ → ℤ} {r r' : Set ℤ} {wi : ℕ}
    (h : H2Q3SWiAt U Ac μ r wi) (hμ : ∀ z < wi+5^U.n*(U.L+3), μ' z = μ z) (hr : r ⊆ r') :
    H2Q3SWiAt U Ac μ' r' wi := by
  intro q
  obtain ⟨h1, h2⟩ := h q
  have hq := h2q3s6_code_lt q
  have hlen : (h2Q3SWiWords U Ac q).length = U.L+3 := by simp [h2Q3SWiWords]
  refine ⟨h2q3s6t_seg_trans h1 fun i hi => hμ _ ?_, h2q3s6t_span_mono h2 hr⟩
  rw [hlen] at hi
  have : (h2Q3WordCode q+1)*(U.L+3) ≤ 5^U.n*(U.L+3) := Nat.mul_le_mul_right _ hq
  nlinarith

/-! ## The clock -/

theorem s6_clock (E np Tc Z c2 : ℕ) (hE : 1 ≤ E) (hnp : np ≤ E*E) (hZ : 2 ≤ Z) (hTc : Tc = c2*Z) :
    np*((2*E*(Tc+40)+10)+(E*(Tc+130)+10)+130)+100 ≤ (3*c2+300)*(Z*(E*E*E)) := by
  subst hTc
  obtain ⟨W, hW⟩ : ∃ W, W = c2*Z := ⟨_, rfl⟩
  rw [← hW]
  have hB : (2*E*(W+40)+10)+(E*(W+130)+10)+130 ≤ E*(3*W+360) := by
    have e : (2*E*(W+40)+10)+(E*(W+130)+10)+130 = 3*(E*W)+210*E+150 := by ring
    have e' : E*(3*W+360) = 3*(E*W)+360*E := by ring
    omega
  have h1 : np*((2*E*(W+40)+10)+(E*(W+130)+10)+130) ≤ (E*E)*(E*(3*W+360)) :=
    Nat.mul_le_mul hnp hB
  obtain ⟨G, hG⟩ : ∃ G, G = E*E*E := ⟨_, rfl⟩
  have hG1 : 1 ≤ G := by rw [hG]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hZG : 2*G ≤ Z*G := Nat.mul_le_mul_right G hZ
  have e1 : (E*E)*(E*(3*W+360)) = 3*(W*G) + 360*G := by rw [hG]; ring
  have e2 : (3*c2+300)*(Z*G) = 3*(W*G) + 300*(Z*G) := by rw [hW]; ring
  rw [← hG, e2]
  rw [e1] at h1
  generalize np * ((2*E*(W+40)+10)+(E*(W+130)+10)+130) = X at h1 ⊢
  generalize W*G = Y at h1 ⊢
  generalize Z*G = Y2 at hZG ⊢
  omega

/-! ## Reading the pair array -/

theorem s6_flat_get {α : Type} (l : List α) (f g : α → ℤ) (i : ℕ) (hi : i < l.length) :
    (l.flatMap fun x => [f x, g x])[2*i]? = some (f l[i]) ∧
    (l.flatMap fun x => [f x, g x])[2*i+1]? = some (g l[i]) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    rw [List.flatMap_cons]
    cases i with
    | zero => simp
    | succ k =>
      obtain ⟨h1, h2⟩ := ih k (by simpa using hi)
      have e : 2*(k+1) = 2 + 2*k := by ring
      have e' : 2*(k+1)+1 = 2 + (2*k+1) := by ring
      refine ⟨?_, ?_⟩
      · rw [e, List.getElem?_append_right (by simp)]
        simpa using h1
      · rw [e', List.getElem?_append_right (by simp)]
        simpa using h2

theorem s6_seg_get {μ : ℕ → ℤ} {a : ℕ} {l : List ℤ} (h : Seg μ a l) {j : ℕ} {v : ℤ}
    (hj : l[j]? = some v) : μ (a+j) = v := by
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hj
  exact h j hlt

/-! ## The specification -/

theorem h2q3s6_spec (c2 : ℕ) (A : H2Q3SAddr) (P : Program) (hneed : H2Q3SPredSpec c2 A P)
    (hP : P[A.complete]? = some (h2q3s6Body A.elig)) : H2Q3SCompleteSpec (3*c2+300) A P := by
  intro lim d U Ac ρ μ r u top wi s p S hlim hctx hbnd hwi htop hws hcells hSlen hW
  refine ⟨_, hP, ?_⟩
  obtain ⟨candP, covP, rteP, hitP, crP, kxP, krP, rxP, rrP, accP, hH, hHi, c3, c4, c5, c6, c7, c8,
    c9, c10, c11, c12, sC, iC, sP, iP, sR, iR, sHt, iHt, sCr, iCr, sKx, iKx, sKr, iKr, sRx, iRx,
    sRr, iRr, sA, iA, hend⟩ := hW
  have hS : Std lim := hlim.1
  have hdep : d + 3 ≤ lim.depth := hlim.2.1
  set xs := Ac.cands ρ p with hxs
  set pairs := h2Q3SCovPairs Ac ρ p with hpairs
  set cv : Word U.n → Word U.n → Word U.n → Bool :=
    fun q b ω => decide (Ac.Eligible p q (Ac.rawKey p b).1 ω) with hcv
  have hn5 : 1 ≤ 5^U.n := Nat.one_le_pow _ _ (by norm_num)
  -- the header
  have hh0 : μ s = candP := by simpa using hH 0 (by simp)
  have hh1 : μ (s+1) = xs.length := by simpa using hH 1 (by simp)
  have hh2 : μ (s+2) = covP := by simpa using hH 2 (by simp)
  have hh3 : μ (s+3) = pairs.length := by simpa using hH 3 (by simp)
  have hh12 : μ (s+12) = accP := by simpa using hH 12 (by simp)
  have hh13 : μ (s+13) = S.reverse.length := by simpa using hH 13 (by simp)
  have hhl : ∀ c, c ≤ 13 → ((s+c : ℕ) : ℤ) ∈ r := fun c hc => by
    have := hHi.2.2 (c : ℤ) (by positivity) (by push_cast; omega)
    exact_mod_cast this
  -- candidates, pairs, accepted words
  have hcm : ∀ j (hj : j < xs.length), μ (candP+j) = h2Q3SC xs[j] := fun j hj => by
    have := sC j (by simpa using hj)
    rw [List.getElem_map] at this
    exact this
  have hcl : ∀ j < xs.length, ((candP+j : ℕ) : ℤ) ∈ r := fun j hj => by
    have := iC.2.2 (j : ℤ) (by positivity) (by exact_mod_cast hj)
    exact_mod_cast this
  have hpq : ∀ i (hi : i < pairs.length), μ (covP+2*i) = h2Q3SC pairs[i].1 := fun i hi =>
    s6_seg_get sP (s6_flat_get pairs (fun qb => h2Q3SC qb.1) (fun qb => h2Q3SC qb.2) i hi).1
  have hpb : ∀ i (hi : i < pairs.length), μ (covP+2*i+1) = h2Q3SC pairs[i].2 := fun i hi =>
    s6_seg_get sP (s6_flat_get pairs (fun qb => h2Q3SC qb.1) (fun qb => h2Q3SC qb.2) i hi).2
  have hpl : ∀ i < pairs.length, ((covP+2*i : ℕ) : ℤ) ∈ r ∧ ((covP+2*i+1 : ℕ) : ℤ) ∈ r := fun i hi => by
    have h1 := iP.2.2 ((2*i : ℕ) : ℤ) (by positivity) (by push_cast; omega)
    have h2 := iP.2.2 ((2*i+1 : ℕ) : ℤ) (by positivity) (by push_cast; omega)
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have hT0m : ∀ t (ht : t < S.reverse.length), μ (accP+t) = h2Q3SC S.reverse[t] := fun t ht => by
    have := sA t (by simpa using ht)
    rw [List.getElem_map] at this
    exact this
  have hT0l : ∀ t < S.reverse.length, ((accP+t : ℕ) : ℤ) ∈ r := fun t ht => by
    have := iA.2.2 (t : ℤ) (by positivity) (by simpa using ht)
    exact_mod_cast this
  -- the predicates
  have hel : ∀ μ' r', (∀ z, z < accP → μ' z = μ z) → r ⊆ r' → ∀ q b ω : Word U.n,
      IMeets lim P A.elig (d+1) [(u : ℤ),(wi : ℤ),(p.val : ℤ),h2Q3SC q,h2Q3SC b,h2Q3SC ω] μ' r'
        (c2*((U.n+1)*(U.L+2)))
        (fun ret μ'' r'' => ret = (if cv q b ω then 1 else 0) ∧ μ'' = μ' ∧ r' ⊆ r'') := by
    intro μ' r' hz hr q b ω
    have hlim' : H2Q3SUnitLim U lim (d+1) 2 := ⟨hlim.1, by omega, hlim.2.2⟩
    have hctx' := h2q3s6t_ctx_trans hctx (fun z hz' => hz z (by omega)) hr
    have hwi' := h2q3s6t_wi_trans hwi (fun z hz' => hz z (by omega)) hr
    have := ((hneed lim (d+1) U Ac ρ μ' r' u top wi hlim' hctx' hbnd hwi' htop
      (by omega)).2.2.1 p q b ω)
    refine this.mono le_rfl ?_
    rintro ret μ'' r'' ⟨h1, h2, h3⟩
    exact ⟨by rw [h1]; simp [hcv], h2, h3⟩
  -- sizes
  have hxsE : xs.length ≤ 5^U.n := h2q3s6_cands_len Ac ρ p
  have hpairsE : pairs.length ≤ 5^U.n * 5^U.n := by
    have := h2q3s6_covPairs_len Ac ρ p
    calc pairs.length ≤ 25^U.n := this
      _ = 5^U.n * 5^U.n := by rw [← mul_pow]; norm_num
  have hT0len : S.reverse.length ≤ xs.length := by simpa using hSlen
  have hZ : 2 ≤ (U.n+1)*(U.L+2) := by
    have := Nat.mul_le_mul (show 1 ≤ U.n+1 by omega) (show 2 ≤ U.L+2 by omega)
    simpa using this
  obtain ⟨E, hE⟩ : ∃ E, E = 5^U.n := ⟨_, rfl⟩
  rw [← hE] at hxsE hpairsE hn5
  have hbody := s6BodyIEnds (lim := lim) (P := P) (d := d) (el := A.elig)
    (Tc := c2*((U.n+1)*(U.L+2))) (u := u) (wi := wi) (p := p.val) (s := s) (accP := accP)
    (candP := candP) (covP := covP) (μ := μ) (r := r) hS (by omega) S.reverse xs pairs cv
    hh0 hh1 hh2 hh3 hh12 hh13 hhl c3 hT0len (by omega) (by omega) (by omega) hcm hcl hpq hpb hpl
    hT0m hT0l hel (TA := 2*E*(c2*((U.n+1)*(U.L+2))+40)+10)
    (TB := E*(c2*((U.n+1)*(U.L+2))+130)+10)
    (by
      have : (S.reverse.length + xs.length) ≤ 2*E := by omega
      have := Nat.mul_le_mul_right (c2*((U.n+1)*(U.L+2))+40) this
      omega)
    (by
      have := Nat.mul_le_mul_right (c2*((U.n+1)*(U.L+2))+130) hxsE
      omega)
  refine hbody.mono ?_ ?_
  · have hc := s6_clock E pairs.length (c2*((U.n+1)*(U.L+2))) ((U.n+1)*(U.L+2)) c2 hn5 hpairsE hZ rfl
    have h125 : 125^U.n = E*E*E := by
      rw [hE, ← mul_pow, ← mul_pow]; norm_num
    rw [h125]
    exact hc
  · rintro σ' r' ⟨hz, h13, harr, hr, h13l, harl⟩
    have hTfin : s6Acc xs cv pairs S.reverse pairs.length =
        (Greedy.complete (Ac.coverList ρ p) xs S).reverse := by
      unfold s6Acc
      rw [List.take_length, h2Q3S_coverList_eq]
      exact (h2q3s6_complete_eq xs (fun qb => h2Q3SCovSet Ac p qb) pairs S).symm
    have hlenF := s6Acc_len_pairs xs cv pairs S.reverse pairs.length
    rw [hTfin] at h13 harr harl hlenF
    refine ⟨?_, hr, accP, ?_, ?_, ?_, ?_, ?_⟩
    · intro b hb
      rcases hb with hb | hb
      · exact hz b (Or.inl ⟨by omega, by omega⟩)
      · exact hz b (Or.inr (by omega))
    · rw [hz (s+12) (Or.inl ⟨by omega, by omega⟩), hh12]
    · exact h13
    · exact h2q3s6t_span_mono hHi.2.2 hr
    · intro i hi
      rw [List.getElem_map]
      exact harr i (by simpa using hi)
    · refine ⟨by omega, by omega, fun i h1 h2 => ?_⟩
      obtain ⟨t, rfl⟩ := Int.eq_ofNat_of_zero_le h1
      have := harl t (by exact_mod_cast h2)
      exact_mod_cast this

/-! ## The part -/

/-- The part: a one-procedure library, calling the eligibility predicate. -/
def h2q3s6Part (c2 : ℕ) : H2Q3SPart 1 (fun A _ => A.complete)
    (fun A P => H2Q3SPredSpec c2 A P) (H2Q3SCompleteSpec (3*c2+300)) where
  lib := fun A => [h2q3s6Body A.elig]
  len := 1
  hlen := fun _ => rfl
  ent := fun _ => 0
  spec := by
    intro A P base hown hinst hneed
    have hA : A.complete = base := by simpa using hown 0
    have hP : P[A.complete]? = some (h2q3s6Body A.elig) := by
      rw [hA]
      have := hinst 0 (by simp)
      simpa using this
    exact h2q3s6_spec c2 A P hneed hP

/-- (P6, S) Cover completion. -/
theorem h2Q3S_p6_complete_done : stub_pi% @h2Q3S_p6_complete.stmt :=
  fun c2 => ⟨3*c2+300, ⟨h2q3s6Part c2⟩⟩

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, b2' `samples`: the final wiring
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

theorem h2Q3SF_kit (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) :
    Nonempty (H2Q3SKit C Q ps) := by
  obtain ⟨c1, ⟨X1⟩⟩ := h2Q3S_p1_rank_done
  obtain ⟨c2a, ⟨X2a⟩⟩ := h2Q3S_p2a_wi_done
  obtain ⟨c2b, ⟨X2b⟩⟩ := h2Q3S_p2b_pred_done
  obtain ⟨c3, ⟨X3⟩⟩ := h2Q3S_p3_num_done
  obtain ⟨c3b, ⟨X3b⟩⟩ := h2Q3S_p3b_consts_done
  obtain ⟨c4, ⟨X4⟩⟩ := h2Q3S_p4_sets_done c1 c2b
  obtain ⟨c5, ⟨X5⟩⟩ := h2Q3S_p5_greedy_done c2b c3
  obtain ⟨c6, ⟨X6⟩⟩ := h2Q3S_p6_complete_done c2b
  obtain ⟨c7a, ⟨X7a⟩⟩ := h2Q3S_p7a_class_done C c3b
  obtain ⟨c7b, ⟨X7b⟩⟩ := h2Q3S_p7b_unitRun_done c2a c4 c5 c6
  obtain ⟨c7c, ⟨X7c⟩⟩ := h2Q3S_p7c_driver_done C Q ps c7a c7b
  exact ⟨⟨c1,c2a,c2b,c3,c3b,c4,c5,c6,c7a,c7b,c7c,X1,X2a,X2b,X3,X3b,X4,X5,X6,X7a,X7b,X7c⟩⟩

theorem frontierH2Q3O_samples_final : stub_pi% @frontierH2Q3O_samples.stmt :=
  fun C ps M ε F hε hε1 hFε => by
  obtain ⟨KS, N₀, hcost⟩ := h2Q3S_cost_done C ε F hε hε1 hFε
  obtain ⟨s, k, hcap⟩ := h2Q3S_caps_done C
  refine ⟨0, fun Q Nb hQF _ => ?_⟩
  obtain ⟨K⟩ := h2Q3SF_kit C Q ps
  exact ⟨h2Q3SStage C Q Nb M ε ps F hQF K KS N₀ (s+h2Q3SOwnW C) k hcost
    (h2Q3S_caps_own C s k hcap)⟩

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, bank keys, dir: the dedup scan

The sorted records are scanned once: a record whose 13 key words differ from its predecessor's
starts a new distinct key (copied to `dk+15m`, `m := m+1`); every record gets the rank `m-1`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable {lim : Limits} {P : Program} {d : ℕ}

/-! ## The scan: comparison and copy loops -/

theorem l2bkCmps_iends {σ : State} {r : Set ℤ} {a b : ℕ} (h15 : σ.loc 15 = a) (h17 : σ.loc 17 = b)
    (h16 : σ.loc 16 = 0) (hla : ∀ t < 13, ((a+t : ℕ) : ℤ) ∈ r ∧ a+t < lim.space)
    (hlb : ∀ t < 13, ((b+t : ℕ) : ℤ) ∈ r ∧ b+t < lim.space) (hW : (lim.space : ℤ) ≤ lim.word)
    (hbig : (100 : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for 19 (k 13) l2bkCmp) σ r 300 fun σ' r' =>
      r' = r ∧ σ'.mem = σ.mem ∧ (∀ y, y ≠ 16 → y ≠ 19 → σ'.loc y = σ.loc y) ∧
      (σ'.loc 16 = 0 ∨ σ'.loc 16 = 1) ∧ (σ'.loc 16 = 1 ↔ ∃ t < 13, σ.mem (a+t) ≠ σ.mem (b+t)) := by
  refine IEnds.for (fun t σ' r' => r' = r ∧ σ'.mem = σ.mem ∧ (∀ y, y ≠ 16 → y ≠ 19 → σ'.loc y = σ.loc y) ∧
      (σ'.loc 16 = 0 ∨ σ'.loc 16 = 1) ∧ (σ'.loc 16 = 1 ↔ ∃ t' < t, σ.mem (a+t') ≠ σ.mem (b+t')))
    13 12 ?_ ?_ ?_ ?_ (by omega) (by simp only [Expr.cost]; omega)
  · refine ⟨rfl,rfl,fun y _ hy => by simp [Function.update_apply,hy],by simp [Function.update_apply,h16],?_⟩
    simp [Function.update_apply,h16]
  · rintro t σ' r' ht h19 ⟨rfl,hm,hl,h01,hiff⟩
    have a15 : σ'.loc 15 = a := by rw [hl 15 (by omega) (by omega)]; exact h15
    have a17 : σ'.loc 17 = b := by rw [hl 17 (by omega) (by omega)]; exact h17
    obtain ⟨la,sa⟩ := hla t ht
    obtain ⟨lb,sb⟩ := hlb t ht
    have ea := ESR.load (lim := lim) (r := r') (w := σ.mem (a+t))
      (ESR.addN (ESR.var a15) (ESR.var h19) (by push_cast; omega)) sa (by rw [hm]) la
    have eb := ESR.load (lim := lim) (r := r') (w := σ.mem (b+t))
      (ESR.addN (ESR.var a17) (ESR.var h19) (by push_cast; omega)) sb (by rw [hm]) lb
    refine IEnds.iteEq ea eb (fun heq => IEnds.skip ⟨h19,rfl,by simpa using hm,fun y a1 a2 => ?_,?_,?_⟩)
      (fun hne => IEnds.setL (ESR.const (by omega)) (by simp only [Expr.cost]; omega)
        fun σ2 h16' hl2 hm2 => ⟨by rw [hl2 19 (by omega)]; exact h19,rfl,by simpa [hm2] using hm,
          fun y a1 a2 => ?_,?_,?_⟩) (by simp only [Expr.cost]; omega)
    · simp only [Function.update_apply,if_neg a2]; exact hl y a1 a2
    · simp only [Function.update_apply,if_neg (show (16 : ℕ) ≠ 19 by omega)]; exact h01
    · simp only [Function.update_apply,if_neg (show (16 : ℕ) ≠ 19 by omega)]
      rw [hiff]
      constructor
      · rintro ⟨t',h1,h2⟩; exact ⟨t',by omega,h2⟩
      · rintro ⟨t',h1,h2⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h|rfl
        · exact ⟨t',h,h2⟩
        · exact absurd heq h2
    · simp only [Function.update_apply,if_neg a2]; rw [hl2 y a1]; exact hl y a1 a2
    · simp only [Function.update_apply,if_neg (show (16 : ℕ) ≠ 19 by omega)]; right; rw [h16']; rfl
    · simp only [Function.update_apply,if_neg (show (16 : ℕ) ≠ 19 by omega)]
      rw [h16']
      exact ⟨fun _ => ⟨t,by omega,hne⟩,fun _ => rfl⟩
  · rintro σ' r' _ h; exact h
  · intro t σ' r' _ _ _; exact ⟨(by omega : ((13 : ℕ) : ℤ) ≤ lim.word),rfl,trivial⟩

theorem l2bkCopy_iends {σ : State} {r : Set ℤ} {a b : ℕ} (h15 : σ.loc 15 = a) (h18 : σ.loc 18 = b)
    (hla : ∀ t < 15, ((a+t : ℕ) : ℤ) ∈ r ∧ a+t < lim.space) (hb : b+15 ≤ lim.space)
    (hdisj : a+15 ≤ b ∨ b+15 ≤ a) (hW : (lim.space : ℤ) ≤ lim.word) (hbig : (100 : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for 19 (k 15) (.store (v 18 +' v 19) (M (v 15 +' v 19)))) σ r 300 fun σ' r' =>
      (∀ y, y ≠ 19 → σ'.loc y = σ.loc y) ∧ (∀ t < 15, σ'.mem (b+t) = σ.mem (a+t)) ∧
      (∀ z, (z < b ∨ b+15 ≤ z) → σ'.mem z = σ.mem z) ∧ r ⊆ r' ∧ ∀ t < 15, ((b+t : ℕ) : ℤ) ∈ r' := by
  refine IEnds.for (fun t σ' r' => (∀ y, y ≠ 19 → σ'.loc y = σ.loc y) ∧
      (∀ t' < t, σ'.mem (b+t') = σ.mem (a+t')) ∧ (∀ z, (z < b ∨ b+t ≤ z) → σ'.mem z = σ.mem z) ∧
      r ⊆ r' ∧ ∀ t' < t, ((b+t' : ℕ) : ℤ) ∈ r')
    15 9 ?_ ?_ ?_ ?_ (by omega) (by simp only [Expr.cost]; omega)
  · exact ⟨fun y hy => by simp [Function.update_apply,hy],fun t h => absurd h (by omega),fun z _ => rfl,
      subset_rfl,fun t h => absurd h (by omega)⟩
  · rintro t σ' r' ht h19 ⟨i1,i2,i3,i4,i5⟩
    have a15 : σ'.loc 15 = a := by rw [i1 15 (by omega)]; exact h15
    have a18 : σ'.loc 18 = b := by rw [i1 18 (by omega)]; exact h18
    obtain ⟨la,sa⟩ := hla t ht
    have ea := ESR.load (lim := lim) (r := r') (w := σ.mem (a+t))
      (ESR.addN (ESR.var a15) (ESR.var h19) (by push_cast; omega)) sa
      (by rw [i3 _ (by omega)]) (i4 la)
    refine IEnds.storeL (b := b+t) (ESR.addN (ESR.var a18) (ESR.var h19) (by push_cast; omega)) ea (by omega)
      (by simp only [Expr.cost]; omega) fun σ2 hl2 hm2 ho2 => ?_
    refine ⟨by rw [hl2]; exact h19,fun y hy => ?_,fun t' ht' => ?_,fun z hz => ?_,
      i4.trans (Set.subset_insert _ _),fun t' ht' => ?_⟩
    · simp only [Function.update_apply,if_neg hy]; rw [hl2]; exact i1 y hy
    · simp only
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht' with h|rfl
      · rw [ho2 _ (by omega)]; exact i2 t' h
      · exact hm2
    · simp only; rw [ho2 _ (by omega)]; exact i3 z (by omega)
    · rcases Nat.lt_succ_iff_lt_or_eq.mp ht' with h|rfl
      · exact Set.mem_insert_of_mem _ (i5 t' h)
      · exact Set.mem_insert _ _
  · rintro σ' r' _ h; exact h
  · intro t σ' r' _ _ _; exact ⟨(by omega : ((15 : ℕ) : ℤ) ≤ lim.word),rfl,trivial⟩

/-! ## The scan configuration -/

/-- The scan: `T` sorted records at `kt` (15 words), the sorted list `π` at `perm`, ranks to
`rnk`, distinct keys to `dk`, and `f i` the code of `π i`. -/
structure L2bkScan where
  T : ℕ
  rnk : ℕ
  kt : ℕ
  perm : ℕ
  dk : ℕ
  π : List ℕ
  f : ℕ → ℕ

namespace L2bkScan

variable (s : L2bkScan)

def New (i : ℕ) : ℕ := l2bkNew s.f i
def pi (i : ℕ) : ℕ := s.π.getD i 0

structure Ok (lim : Limits) (μ : ℕ → ℤ) (live : Set ℤ) : Prop where
  space : (lim.space : ℤ) ≤ lim.word
  big : (100 : ℤ) ≤ lim.word
  perm' : s.π.Perm (List.range s.T)
  seg : ∀ i < s.T, μ (s.perm+i) = (s.pi i : ℤ)
  l1 : s.rnk+s.T ≤ s.kt
  l2 : s.kt+15*s.T ≤ s.perm
  l3 : s.perm+s.T ≤ s.dk
  l4 : s.dk+15*s.T ≤ lim.space
  lp : ∀ i < s.T, ((s.perm+i : ℕ) : ℤ) ∈ live
  lk : ∀ g < s.T, ∀ t < 15, ((s.kt+15*g+t : ℕ) : ℤ) ∈ live
  keq : ∀ i < s.T, ∀ i' < s.T,
    (∀ t < 13, μ (s.kt+15*s.pi i+t) = μ (s.kt+15*s.pi i'+t)) ↔ s.f i = s.f i'

variable {s}

theorem Ok.len {lim : Limits} {μ : ℕ → ℤ} {live : Set ℤ} (ok : s.Ok lim μ live) : s.π.length = s.T := by
  simpa using ok.perm'.length_eq

theorem Ok.pi_lt {lim : Limits} {μ : ℕ → ℤ} {live : Set ℤ} (ok : s.Ok lim μ live) {i : ℕ}
    (hi : i < s.T) : s.pi i < s.T := by
  have hl := ok.len
  have : s.π[i]'(by omega) ∈ s.π := List.getElem_mem _
  rw [ok.perm'.mem_iff,List.mem_range] at this
  unfold pi; rw [List.getD_eq_getElem _ _ (by omega)]; exact this

theorem Ok.pi_inj {lim : Limits} {μ : ℕ → ℤ} {live : Set ℤ} (ok : s.Ok lim μ live) {i i' : ℕ}
    (hi : i < s.T) (hi' : i' < s.T) (h : s.pi i = s.pi i') : i = i' := by
  have hl := ok.len
  have hnd : s.π.Nodup := ok.perm'.nodup_iff.mpr (List.nodup_range)
  unfold pi at h
  rw [List.getD_eq_getElem _ _ (by omega),List.getD_eq_getElem _ _ (by omega)] at h
  exact (hnd.getElem_inj_iff).mp h

theorem Ok.pi_surj {lim : Limits} {μ : ℕ → ℤ} {live : Set ℤ} (ok : s.Ok lim μ live) {g : ℕ}
    (hg : g < s.T) : ∃ i < s.T, s.pi i = g := by
  have hl := ok.len
  have : g ∈ s.π := by rw [ok.perm'.mem_iff,List.mem_range]; exact hg
  obtain ⟨i,hi,e⟩ := List.getElem_of_mem this
  exact ⟨i,by omega,by unfold pi; rw [List.getD_eq_getElem _ _ hi]; exact e⟩

theorem New_succ (i : ℕ) : s.New (i+1) = s.New i+(if i = 0 ∨ s.f i ≠ s.f (i-1) then 1 else 0) :=
  l2bkNew_succ _ _

theorem New_le (i : ℕ) : s.New i ≤ i := by
  unfold New l2bkNew; exact Nat.count_le _

end L2bkScan

/-! ## One scan step -/

theorem l2bkScan_iends {s : L2bkScan} {μR : ℕ → ℤ} {rR : Set ℤ} (ok : s.Ok lim μR rR) {σ : State}
    {r : Set ℤ} {i : ℕ} (hi : i < s.T)
    (h5 : σ.loc 5 = s.perm) (h8 : σ.loc 8 = s.rnk) (h9 : σ.loc 9 = s.kt) (h12 : σ.loc 12 = s.dk)
    (h13 : σ.loc 13 = s.New i) (h14 : σ.loc 14 = i)
    (hm : ∀ z, (z < s.rnk ∨ (s.rnk+s.T ≤ z ∧ z < s.dk) ∨ s.dk+15*s.New i ≤ z) → σ.mem z = μR z)
    (hr : rR ⊆ r) :
    IEnds lim P d l2bkScan σ r 700 fun σ' r' =>
      (∀ y, y ≠ 13 → y ≠ 15 → y ≠ 16 → y ≠ 17 → y ≠ 18 → y ≠ 19 → σ'.loc y = σ.loc y) ∧
      σ'.loc 13 = s.New (i+1) ∧ σ'.mem (s.rnk+s.pi i) = ((s.New (i+1)-1 : ℕ) : ℤ) ∧
      (s.New (i+1) = s.New i+1 → ∀ t < 15, σ'.mem (s.dk+15*s.New i+t) = μR (s.kt+15*s.pi i+t)) ∧
      (∀ z, z ≠ s.rnk+s.pi i → (z < s.dk+15*s.New i ∨ s.dk+15*s.New (i+1) ≤ z) → σ'.mem z = σ.mem z) ∧
      r ⊆ r' ∧ ((s.rnk+s.pi i : ℕ) : ℤ) ∈ r' ∧
      (∀ q, s.dk+15*s.New i ≤ q → q < s.dk+15*s.New (i+1) → (q : ℤ) ∈ r') := by
  have hW := ok.space
  have hbig := ok.big
  have l1 := ok.l1
  have l2 := ok.l2
  have l3 := ok.l3
  have l4 := ok.l4
  have hpi := ok.pi_lt hi
  have hNi := s.New_le i
  have hN1 := s.New_le (i+1)
  have hNs := L2bkScan.New_succ (s := s) i
  have hNi' : s.New i ≤ s.New (i+1) := by rw [hNs]; omega
  have hpos : 1 ≤ s.New (i+1) := l2bkNew_pos _ (by omega)
  -- the record of `π i` and the list
  have hli : ESR lim σ r (M (v 5 +' v 14)) ((s.pi i : ℕ) : ℤ) :=
    ESR.load (ESR.addN (ESR.var h5) (ESR.var h14) (by push_cast; omega)) (by omega)
      (by rw [hm _ (Or.inr (Or.inl ⟨by omega,by omega⟩))]; exact ok.seg i hi) (hr (ok.lp i hi))
  unfold l2bkScan
  refine IEnds.setG (z := ((s.kt+15*s.pi i : ℕ) : ℤ)) (ESR.addN (ESR.var h9)
    (ESR.mulN (ESR.const (by omega)) hli (by push_cast; omega)) (by push_cast; omega))
    (by simp only [Expr.cost]; omega) fun σ1 h15 hl1 hm1 => ?_
  refine IEnds.setG (z := ((0 : ℕ) : ℤ)) (ESR.const (by omega)) (by simp only [Expr.cost]; omega)
    fun σ2 h16 hl2 hm2 => ?_
  have g14 : σ2.loc 14 = i := by rw [hl2 14 (by omega),hl1 14 (by omega)]; exact h14
  have g15 : σ2.loc 15 = s.kt+15*s.pi i := by rw [hl2 15 (by omega)]; exact h15
  have g5 : σ2.loc 5 = s.perm := by rw [hl2 5 (by omega),hl1 5 (by omega)]; exact h5
  have g9 : σ2.loc 9 = s.kt := by rw [hl2 9 (by omega),hl1 9 (by omega)]; exact h9
  have gm : σ2.mem = σ.mem := by rw [hm2,hm1]
  have hkt : ∀ g < s.T, ∀ t < 15, σ.mem (s.kt+15*g+t) = μR (s.kt+15*g+t) := fun g hg t ht =>
    hm _ (Or.inr (Or.inl ⟨by omega,by omega⟩))
  -- the flag
  refine IEnds.seq 330 (Q₁ := fun σ3 r3 => r3 = r ∧ σ3.mem = σ.mem ∧
      (∀ y, y ≠ 16 → y ≠ 17 → y ≠ 19 → σ3.loc y = σ2.loc y) ∧ (σ3.loc 16 = 0 ∨ σ3.loc 16 = 1) ∧
      (σ3.loc 16 = 1 ↔ (i = 0 ∨ s.f i ≠ s.f (i-1)))) ?_ ?_ (by simp only [Expr.cost]; omega)
  · refine IEnds.iteEq (ESR.var g14) (ESR.const (n := 0) (by omega)) (fun h0 => ?_) (fun h0 => ?_)
      (by simp only [Expr.cost]; omega)
    · refine IEnds.setL (z := ((1 : ℕ) : ℤ)) (ESR.const (by omega)) (by simp only [Expr.cost]; omega)
        fun σ3 h16' hl3 hm3 => ⟨rfl,by rw [hm3,gm],fun y a1 a2 a3 => hl3 y a1,Or.inr (by rw [h16']; rfl),?_⟩
      constructor
      · intro _; left; exact_mod_cast h0
      · intro _; rw [h16']; rfl
    · have hi0 : i ≠ 0 := fun h => h0 (by rw [h])
      have hli' : ESR lim σ2 r (M (v 5 +' (v 14 -' k 1))) ((s.pi (i-1) : ℕ) : ℤ) :=
        ESR.load (ESR.addN (ESR.var g5) (ESR.subN (ESR.var g14) (ESR.const (by omega)) (by omega)
          (by push_cast; omega)) (by push_cast; omega)) (by omega)
          (by rw [gm,hm _ (Or.inr (Or.inl ⟨by omega,by omega⟩))]; exact ok.seg (i-1) (by omega))
          (hr (ok.lp (i-1) (by omega)))
      have hpi' := ok.pi_lt (show i-1 < s.T by omega)
      refine IEnds.setG (z := ((s.kt+15*s.pi (i-1) : ℕ) : ℤ)) (ESR.addN (ESR.var g9)
        (ESR.mulN (ESR.const (by omega)) hli' (by push_cast; omega)) (by push_cast; omega))
        (by simp only [Expr.cost]; omega) fun σ3 h17 hl3 hm3 => ?_
      refine (l2bkCmps_iends (P := P) (d := d) (a := s.kt+15*s.pi i) (b := s.kt+15*s.pi (i-1))
        (by rw [hl3 15 (by omega)]; exact g15) h17 (by rw [hl3 16 (by omega)]; exact h16)
        (fun t ht => ⟨hr (ok.lk _ hpi t (by omega)),by omega⟩)
        (fun t ht => ⟨hr (ok.lk _ hpi' t (by omega)),by omega⟩) hW hbig).mono (by simp only [Expr.cost]; omega) ?_
      rintro σ4 r4 ⟨rfl,hm4,hl4,h01,hiff⟩
      refine ⟨rfl,by rw [hm4,hm3,gm],fun y a1 a2 a3 => by rw [hl4 y a1 a3,hl3 y a2],h01,?_⟩
      rw [hiff]
      have hk := ok.keq i hi (i-1) (by omega)
      simp only [hm3,gm]
      constructor
      · rintro ⟨t,ht,hne⟩; right; intro hf
        exact hne (by rw [hkt _ hpi t (by omega),hkt _ hpi' t (by omega)]; exact hk.mpr hf t ht)
      · rintro (h|hf)
        · exact absurd h hi0
        · by_contra hc
          push_neg at hc
          exact hf (hk.mp fun t ht => by
            rw [← hkt _ hpi t (by omega),← hkt _ hpi' t (by omega)]; exact hc t ht)
  rintro σ3 r3 ⟨rfl,hm3,hl3,h01,hiff⟩
  have f13 : σ3.loc 13 = s.New i := by
    rw [hl3 13 (by omega) (by omega) (by omega),hl2 13 (by omega),hl1 13 (by omega)]; exact h13
  have f12 : σ3.loc 12 = s.dk := by
    rw [hl3 12 (by omega) (by omega) (by omega),hl2 12 (by omega),hl1 12 (by omega)]; exact h12
  have f15 : σ3.loc 15 = s.kt+15*s.pi i := by rw [hl3 15 (by omega) (by omega) (by omega)]; exact g15
  -- the copy
  refine IEnds.seq 330 (Q₁ := fun σ4 r4 => σ4.loc 13 = s.New (i+1) ∧
      (∀ y, y ≠ 13 → y ≠ 18 → y ≠ 19 → σ4.loc y = σ3.loc y) ∧
      (s.New (i+1) = s.New i+1 → ∀ t < 15, σ4.mem (s.dk+15*s.New i+t) = μR (s.kt+15*s.pi i+t)) ∧
      (∀ z, (z < s.dk+15*s.New i ∨ s.dk+15*s.New (i+1) ≤ z) → σ4.mem z = σ3.mem z) ∧
      r3 ⊆ r4 ∧ (∀ q, s.dk+15*s.New i ≤ q → q < s.dk+15*s.New (i+1) → (q : ℤ) ∈ r4)) ?_ ?_
    (by simp only [Expr.cost]; omega)
  · refine IEnds.iteEq (ESR.var rfl) (ESR.const (n := 1) (by omega)) (fun h1 => ?_) (fun h1 => ?_)
      (by simp only [Expr.cost]; omega)
    · have hnew : s.New (i+1) = s.New i+1 := by
        rw [hNs,if_pos (hiff.mp (by rw [h1]; rfl))]
      have hroom : s.dk+15*s.New i+15 ≤ lim.space := by omega
      refine IEnds.setG (z := ((s.dk+15*s.New i : ℕ) : ℤ)) (ESR.addN (ESR.var f12)
        (ESR.mulN (ESR.const (by omega)) (ESR.var f13) (by push_cast; omega)) (by push_cast; omega))
        (by simp only [Expr.cost]; omega) fun σ4 h18 hl4 hm4 => ?_
      refine IEnds.seq 300 (l2bkCopy_iends (P := P) (d := d) (a := s.kt+15*s.pi i) (b := s.dk+15*s.New i)
        (by rw [hl4 15 (by omega)]; exact f15) h18
        (fun t ht => ⟨hr (ok.lk _ hpi t ht),by omega⟩) hroom (Or.inl (by omega)) hW hbig) ?_
        (by simp only [Expr.cost]; omega)
      rintro σ5 r5 ⟨c1,c2,c3,c4,c5⟩
      have e13 : σ5.loc 13 = s.New i := by rw [c1 13 (by omega),hl4 13 (by omega)]; exact f13
      refine IEnds.setL (z := ((s.New i+1 : ℕ) : ℤ)) (ESR.addN (ESR.var e13) (ESR.const (by omega))
        (by push_cast; omega)) (by simp only [Expr.cost]; omega) fun σ6 h13' hl6 hm6 => ?_
      refine ⟨by rw [h13',hnew],fun y a1 a2 a3 => by rw [hl6 y a1,c1 y a3,hl4 y a2],fun _ t ht => ?_,
        fun z hz => ?_,c4,fun q hq1 hq2 => ?_⟩
      · rw [hm6,c2 t ht,hm4,hm3,hkt _ hpi t ht]
      · rw [hm6,c3 z (by rw [hnew] at hz; omega),hm4]
      · have := c5 (q-(s.dk+15*s.New i)) (by rw [hnew] at hq2; omega)
        rwa [show s.dk+15*s.New i+(q-(s.dk+15*s.New i)) = q by omega] at this
    · have hold : s.New (i+1) = s.New i := by
        rw [hNs,if_neg]; · rfl
        intro h; apply h1; rcases h01 with h'|h'
        · exact absurd (hiff.mpr h) (by rw [h']; decide)
        · rw [h']; rfl
      refine IEnds.skip ⟨by rw [hold]; exact f13,fun y _ _ _ => rfl,fun h => by omega,fun z _ => rfl,
        subset_rfl,fun q h1 h2 => by omega⟩
  rintro σ4 r4 ⟨e13,hl4,hnew,hfr,hr4,hq⟩
  have e8 : σ4.loc 8 = s.rnk := by
    rw [hl4 8 (by omega) (by omega) (by omega),hl3 8 (by omega) (by omega) (by omega),hl2 8 (by omega),
      hl1 8 (by omega)]; exact h8
  have e5 : σ4.loc 5 = s.perm := by
    rw [hl4 5 (by omega) (by omega) (by omega),hl3 5 (by omega) (by omega) (by omega)]; exact g5
  have e14 : σ4.loc 14 = i := by
    rw [hl4 14 (by omega) (by omega) (by omega),hl3 14 (by omega) (by omega) (by omega)]; exact g14
  have hli4 : ESR lim σ4 r4 (M (v 5 +' v 14)) ((s.pi i : ℕ) : ℤ) :=
    ESR.load (ESR.addN (ESR.var e5) (ESR.var e14) (by push_cast; omega)) (by omega)
      (by rw [hfr _ (Or.inl (by omega)),hm3,hm _ (Or.inr (Or.inl ⟨by omega,by omega⟩))]; exact ok.seg i hi)
      (hr4 (hr (ok.lp i hi)))
  refine IEnds.storeL (b := s.rnk+s.pi i) (ESR.addN (ESR.var e8) hli4 (by push_cast; omega))
    (ESR.subN (ESR.var e13) (ESR.const (by omega)) hpos (by omega)) (by omega)
    (by simp only [Expr.cost]; omega) fun σ5 hl5 hm5 ho5 => ?_
  refine ⟨fun y a1 a2 a3 a4 a5 a6 => ?_,by rw [hl5]; exact e13,hm5,fun hn t ht => ?_,fun z hz1 hz2 => ?_,
    fun x hx => Set.mem_insert_of_mem _ (hr4 hx),Set.mem_insert _ _,fun q h1 h2 => Set.mem_insert_of_mem _ (hq q h1 h2)⟩
  · rw [hl5,hl4 y a1 a5 a6,hl3 y a3 a4 a6,hl2 y a3,hl1 y a2]
  · rw [ho5 _ (by omega)]; exact hnew hn t ht
  · rw [ho5 z hz1,hfr z hz2,hm3]

/-! ## The scan loop -/

/-- The state of the scan after `i` steps. -/
def L2bkScanInv (s : L2bkScan) (μR : ℕ → ℤ) (rR : Set ℤ) (σ0 : State) (i : ℕ) (σ : State) (r : Set ℤ) :
    Prop :=
  (∀ y, y ≠ 13 → y ≠ 14 → y ≠ 15 → y ≠ 16 → y ≠ 17 → y ≠ 18 → y ≠ 19 → σ.loc y = σ0.loc y) ∧
  σ.loc 13 = s.New i ∧
  (∀ z, (z < s.rnk ∨ (s.rnk+s.T ≤ z ∧ z < s.dk) ∨ s.dk+15*s.New i ≤ z) → σ.mem z = μR z) ∧
  (∀ i' < i, σ.mem (s.rnk+s.pi i') = ((s.New (i'+1)-1 : ℕ) : ℤ)) ∧
  (∀ e < s.New i, ∃ i' < i, s.New (i'+1) = e+1 ∧
    ∀ t < 15, σ.mem (s.dk+15*e+t) = μR (s.kt+15*s.pi i'+t)) ∧
  rR ⊆ r ∧ (∀ i' < i, ((s.rnk+s.pi i' : ℕ) : ℤ) ∈ r) ∧ (∀ q < 15*s.New i, ((s.dk+q : ℕ) : ℤ) ∈ r)

theorem l2bkScans_iends {s : L2bkScan} {μR : ℕ → ℤ} {rR : Set ℤ} (ok : s.Ok lim μR rR) {σ : State}
    (h0 : σ.loc 0 = s.T) (h5 : σ.loc 5 = s.perm) (h8 : σ.loc 8 = s.rnk) (h9 : σ.loc 9 = s.kt)
    (h12 : σ.loc 12 = s.dk) (h13 : σ.loc 13 = 0) (hm : σ.mem = μR) :
    IEnds lim P d (Stmt.for 14 (v 0) l2bkScan) σ rR (710*s.T+10) fun σ' r' =>
      L2bkScanInv s μR rR σ s.T σ' r' := by
  have hW := ok.space
  have l1 := ok.l1
  have l2 := ok.l2
  have l3 := ok.l3
  have l4 := ok.l4
  have hNz : s.New 0 = 0 := by simp [L2bkScan.New,l2bkNew]
  refine IEnds.for (fun i σ' r' => L2bkScanInv s μR rR σ i σ' r') s.T 700 ?_ ?_ ?_ ?_ (by omega)
    (by simp only [Expr.cost]; omega)
  · refine ⟨fun y _ a2 _ _ _ _ _ => by simp [Function.update_apply,a2],by simp [Function.update_apply,h13,hNz],
      fun z _ => by simp [hm],fun i h => absurd h (by omega),fun e h => absurd h (by omega),subset_rfl,
      fun i h => absurd h (by omega),fun q h => absurd h (by omega)⟩
  · rintro i σ' r' hi h14 ⟨i1,i2,i3,i4,i5,i6,i7,i8⟩
    have lo : ∀ y, y ≠ 13 → y ≠ 14 → y ≠ 15 → y ≠ 16 → y ≠ 17 → y ≠ 18 → y ≠ 19 → σ'.loc y = σ.loc y := i1
    have hpi := ok.pi_lt hi
    have hNi := L2bkScan.New_le (s := s) i
    have hNs := L2bkScan.New_succ (s := s) i
    refine (l2bkScan_iends (P := P) (d := d) ok hi
      (by rw [lo 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h5)
      (by rw [lo 8 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h8)
      (by rw [lo 9 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h9)
      (by rw [lo 12 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h12)
      i2 h14 i3 i6).mono le_rfl ?_
    rintro σ'' r'' ⟨c1,c2,c3,c4,c5,c6,c7,c8⟩
    have hN1 : s.New (i+1) ≤ s.New i+1 := by rw [hNs]; split_ifs <;> omega
    have hN0 : s.New i ≤ s.New (i+1) := by rw [hNs]; omega
    refine ⟨(c1 14 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans h14,
      fun y a1 a2 a3 a4 a5 a6 a7 => ?_,?_,fun z hz => ?_,fun i' hi' => ?_,fun e he => ?_,i6.trans c6,
      fun i' hi' => ?_,fun q hq => ?_⟩
    · simp only [Function.update_apply,if_neg a2]; rw [c1 y a1 a3 a4 a5 a6 a7]; exact i1 y a1 a2 a3 a4 a5 a6 a7
    · simp only [Function.update_apply,if_neg (show (13 : ℕ) ≠ 14 by omega)]; exact c2
    · simp only; rw [c5 z (by omega) (by omega)]; exact i3 z (by omega)
    · simp only
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with h|rfl
      · have hpi' := ok.pi_lt (show i' < s.T by omega)
        have hne : s.pi i' ≠ s.pi i := fun h' => by have := ok.pi_inj (by omega) hi h'; omega
        rw [c5 _ (by omega) (Or.inl (by omega))]; exact i4 i' h
      · exact c3
    · simp only
      rcases (show e < s.New i ∨ e = s.New i by omega) with h|rfl
      · obtain ⟨i',hi',a,b⟩ := i5 e h
        refine ⟨i',by omega,a,fun t ht => ?_⟩
        rw [c5 _ (by omega) (Or.inl (by omega))]; exact b t ht
      · have hn : s.New (i+1) = s.New i+1 := by omega
        exact ⟨i,by omega,hn,c4 hn⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with h|rfl
      · exact c6 (i7 i' h)
      · exact c7
    · rcases (show q < 15*s.New i ∨ 15*s.New i ≤ q by omega) with h|h
      · exact c6 (i8 q h)
      · exact c8 _ (by omega) (by omega)
  · intro σ' r' _ h; exact h
  · rintro i σ' r' hi h14 ⟨i1,-⟩
    refine ⟨trivial,?_,trivial⟩
    rw [Expr.val,i1 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),h0]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, bank keys, dir: the procedure on a configuration

`l2bkDir_imeets`: from `[r, e]`, with the plan table of a configuration `c` in memory, the
procedure writes the record `[f₁, m, dk, rk]` at `e`, the row pointers `rk[j] = rnk+S_j`, the
`m` distinct records at `dk` and the ranks at `rnk`, within `3000·(T+nj+K+2)` steps.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The result of the procedure on a configuration. -/
def L2bkPost (c : L2bkCfg) (μ0 : ℕ → ℤ) (r0 : Set ℤ) (μ : ℕ → ℤ) (r : Set ℤ) : Prop :=
  ∃ nb m : ℕ, nb ≤ c.K+1 ∧ m ≤ c.T ∧
    Seg μ c.e [((c.cnt+nb+1+15*m : ℕ) : ℤ),(m : ℤ),((c.cnt+nb+1 : ℕ) : ℤ),((c.e+4 : ℕ) : ℤ)] ∧
    (∀ t < 4, ((c.e+t : ℕ) : ℤ) ∈ r) ∧ r0 ⊆ r ∧
    (∀ z, (z < c.e ∨ c.cnt+nb+1+15*m ≤ z) → μ z = μ0 z) ∧
    (∀ j < c.nj, μ (c.e+4+j) = ((c.rnk+c.S j : ℕ) : ℤ) ∧ ((c.e+4+j : ℕ) : ℤ) ∈ r) ∧
    (∀ q < 15*m, ((c.cnt+nb+1+q : ℕ) : ℤ) ∈ r) ∧
    (∀ i < m, ∃ j < c.nj, ∃ v < c.cols j, ∀ t < 15, μ (c.cnt+nb+1+15*i+t) = c.rw μ0 j v t) ∧
    (∀ i < m, ∀ i' < m, (∀ t < 13, μ (c.cnt+nb+1+15*i+t) = μ (c.cnt+nb+1+15*i'+t)) → i = i') ∧
    (∀ j < c.nj, ∀ v < c.cols j, ∃ i < m, μ (c.rnk+c.S j+v) = (i : ℤ) ∧
      ((c.rnk+c.S j+v : ℕ) : ℤ) ∈ r ∧ ∀ t < 13, μ (c.cnt+nb+1+15*i+t) = c.kw μ0 j v t)

/-- The sum loop: `L0 = Σ_j cols j`. -/
theorem l2bkSum_iends (c : L2bkCfg) {μ0 : ℕ → ℤ} {r0 : Set ℤ} (ok : c.Ok lim μ0 r0) {σ : State}
    {r : Set ℤ} (h0 : σ.loc 0 = 0) (h3 : σ.loc 3 = c.tab) (h4 : σ.loc 4 = c.nj) (hm : σ.mem = μ0)
    (hr : r0 ⊆ r) :
    IEnds lim P d l2bkSum σ r (20*c.nj+10) fun σ' r' =>
      r' = r ∧ σ'.mem = σ.mem ∧ σ'.loc 0 = c.T ∧ ∀ y, y ≠ 0 → y ≠ 6 → σ'.loc y = σ.loc y := by
  have hW := ok.space
  have hbig := ok.big
  have hroom := ok.room
  have hT : c.T ≤ c.perm := by unfold L2bkCfg.perm L2bkCfg.kt; omega
  have hnj : c.e+4+c.nj ≤ c.kt := by unfold L2bkCfg.kt L2bkCfg.rnk; omega
  have hpt := c.perm_le_top
  obtain ⟨lk1,lk2,lk3,lk4⟩ := c.lay_le
  have hre := ok.re
  refine IEnds.for (fun j σ' r' => r' = r ∧ σ'.mem = σ.mem ∧ σ'.loc 0 = c.S j ∧
      ∀ y, y ≠ 0 → y ≠ 6 → σ'.loc y = σ.loc y) c.nj 12 ?_ ?_ ?_ ?_ (by first | omega_lite | omega)
    (by simp only [Expr.cost]; omega)
  · exact ⟨rfl,rfl,by simp [Function.update_apply,h0,c.S_zero],fun y _ hy => by simp [Function.update_apply,hy]⟩
  · rintro j σ' r' hj h6 ⟨rfl,hm',h0',hl⟩
    obtain ⟨t2,t3,t5,l2,l3,l5,t8⟩ := ok.tab j hj
    have hS := c.S_succ_le hj
    have hS' := c.S_succ j
    have a3 : σ'.loc 3 = c.tab := by rw [hl 3 (by first | omega_lite | omega) (by first | omega_lite | omega)]; exact h3
    refine IEnds.setL (z := ((c.S j+c.cols j : ℕ) : ℤ)) (ESR.addN (ESR.var h0')
      (ESR.load (ESR.addN (ESR.addN (ESR.var a3) (ESR.mulN (ESR.const (by first | omega_lite | omega)) (ESR.var h6)
        (by push_cast; omega)) (by push_cast; omega)) (ESR.const (by first | omega_lite | omega)) (by push_cast; omega))
        (by first | omega_lite | omega) (by rw [hm',hm]; exact t3) (hr l3)) (by push_cast; omega))
      (by simp only [Expr.cost]; omega) fun σ2 h0'' hl2 hm2 => ?_
    refine ⟨by rw [hl2 6 (by first | omega_lite | omega)]; exact h6,rfl,by rw [hm2]; exact hm',?_,fun y a1 a2 => ?_⟩
    · simp only [Function.update_apply,if_neg (show (0 : ℕ) ≠ 6 by omega)]; rw [h0'',hS']
    · simp only [Function.update_apply,if_neg a2]; rw [hl2 y a1]; exact hl y a1 a2
  · rintro σ' r' _ ⟨a,b,c',e⟩; exact ⟨a,b,c',e⟩
  · rintro j σ' r' _ _ ⟨-,-,-,hl⟩
    exact ⟨trivial,by rw [Expr.val,hl 4 (by first | omega_lite | omega) (by first | omega_lite | omega),h4],trivial⟩

/-! ## The tail: radix sort, scan, record -/

theorem l2bk_code_congr {dig : ℕ → ℕ → ℕ} {nb g g' : ℕ} (h : ∀ t < 13, dig g t = dig g' t) :
    l2bkCode (fun i t => if t < 13 then dig i t else 0) nb 13 g =
      l2bkCode (fun i t => if t < 13 then dig i t else 0) nb 13 g' := by
  unfold l2bkCode
  exact Finset.sum_congr rfl fun t ht => by
    rw [Finset.mem_range] at ht; simp only [if_pos ht,h t ht]

/-- The record `[dk+15m, m, dk, e+4]` at `e`, and the return value `e`. -/
theorem l2bkRecord_iends {σ : State} {r : Set ℤ} {e dk m : ℕ} (h1 : σ.loc 1 = e) (h12 : σ.loc 12 = dk)
    (h13 : σ.loc 13 = m) (hroom : dk+15*m ≤ lim.space) (he : e+4 ≤ dk) (hW : (lim.space : ℤ) ≤ lim.word)
    (hbig : (100 : ℤ) ≤ lim.word) :
    IEnds lim P d (.store (v 1) (v 12 +' k 15 *' v 13) ;; .store (v 1 +' k 1) (v 13) ;;
      .store (v 1 +' k 2) (v 12) ;; .store (v 1 +' k 3) (v 1 +' k 4) ;; .set 0 (v 1)) σ r 60 fun σ' r' =>
      σ'.loc 0 = e ∧ (∀ z, (z < e ∨ e+4 ≤ z) → σ'.mem z = σ.mem z) ∧
      Seg σ'.mem e [((dk+15*m : ℕ) : ℤ),(m : ℤ),((dk : ℕ) : ℤ),((e+4 : ℕ) : ℤ)] ∧ r ⊆ r' ∧
      ∀ t < 4, ((e+t : ℕ) : ℤ) ∈ r' := by
  refine IEnds.storeG (b := e) (z := ((dk+15*m : ℕ) : ℤ)) (ESR.var h1) (ESR.addN (ESR.var h12)
    (ESR.mulN (ESR.const (by first | omega_lite | omega)) (ESR.var h13) (by push_cast; omega)) (by push_cast; omega))
    (by first | omega_lite | omega) (by simp only [Expr.cost]; omega) fun σ6 hl6 hm6 ho6 => ?_
  have w1 : σ6.loc 1 = e := by rw [hl6]; exact h1
  refine IEnds.storeG (b := e+1) (z := ((m : ℕ) : ℤ)) (ESR.addN (ESR.var w1) (ESR.const (by first | omega_lite | omega))
    (by push_cast; omega)) (ESR.var (by rw [hl6]; exact h13)) (by first | omega_lite | omega) (by simp only [Expr.cost]; omega)
    fun σ7 hl7 hm7 ho7 => ?_
  have w2 : σ7.loc 1 = e := by rw [hl7]; exact w1
  refine IEnds.storeG (b := e+2) (z := ((dk : ℕ) : ℤ)) (ESR.addN (ESR.var w2) (ESR.const (by first | omega_lite | omega))
    (by push_cast; omega)) (ESR.var (by rw [hl7,hl6]; exact h12)) (by first | omega_lite | omega) (by simp only [Expr.cost]; omega)
    fun σ8 hl8 hm8 ho8 => ?_
  have w3 : σ8.loc 1 = e := by rw [hl8]; exact w2
  refine IEnds.storeG (b := e+3) (z := ((e+4 : ℕ) : ℤ)) (ESR.addN (ESR.var w3) (ESR.const (by first | omega_lite | omega))
    (by push_cast; omega)) (ESR.addN (ESR.var w3) (ESR.const (by first | omega_lite | omega)) (by push_cast; omega)) (by first | omega_lite | omega)
    (by simp only [Expr.cost]; omega) fun σ9 hl9 hm9 ho9 => ?_
  have w4 : σ9.loc 1 = e := by rw [hl9]; exact w3
  refine IEnds.setL (z := ((e : ℕ) : ℤ)) (ESR.var w4) (by simp only [Expr.cost]; omega)
    fun σF hF0 hlF hmF => ⟨hF0,fun z hz => ?_,fun t ht => ?_,fun x hx => ?_,fun t ht => ?_⟩
  · rw [hmF,ho9 z (by first | omega_lite | omega),ho8 z (by first | omega_lite | omega),ho7 z (by first | omega_lite | omega),ho6 z (by first | omega_lite | omega)]
  · simp only [List.length_cons,List.length_nil] at ht
    rw [hmF]
    interval_cases t
    · simp only [Nat.add_zero,List.getElem_cons_zero]
      rw [ho9 _ (by first | omega_lite | omega),ho8 _ (by first | omega_lite | omega),ho7 _ (by first | omega_lite | omega),hm6]
    · simp only [List.getElem_cons_succ,List.getElem_cons_zero]
      rw [ho9 _ (by first | omega_lite | omega),ho8 _ (by first | omega_lite | omega),hm7]
    · simp only [List.getElem_cons_succ,List.getElem_cons_zero]
      rw [ho9 _ (by first | omega_lite | omega),hm8]
    · simp only [List.getElem_cons_succ,List.getElem_cons_zero]
      rw [hm9]
  · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hx)))
  · interval_cases t
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    · exact Set.mem_insert _ _

set_option maxHeartbeats 4000000 in
theorem l2bkTail_iends (c : L2bkCfg) {μ0 : ℕ → ℤ} {r0 : Set ℤ} (ok : c.Ok lim μ0 r0) {base : ℕ}
    (g1 : P[base+1]? = some (l2bkRadixBody 13 (base+2) (base+3)))
    (g2 : P[base+2]? = some countSortBody) (g3 : P[base+3]? = some copyBody) (hd : d+2 ≤ lim.depth)
    {σ : State} {r : Set ℤ} {mx : ℕ}
    (h0 : σ.loc 0 = c.T) (h1 : σ.loc 1 = c.e) (h5 : σ.loc 5 = c.perm) (h8 : σ.loc 8 = c.rnk)
    (h9 : σ.loc 9 = c.kt) (h10 : σ.loc 10 = c.cnt) (h11 : σ.loc 11 = mx) (hmx : mx ≤ c.K)
    (hwd : ∀ j < c.nj, ∀ v < c.cols j, ∀ t < 13, c.kw μ0 j v t ≤ mx)
    (b1 : ∀ j < c.nj, σ.mem (c.e+4+j) = ((c.rnk+c.S j : ℕ) : ℤ))
    (b2 : ∀ j < c.nj, ∀ v < c.cols j, ∀ t < 15, σ.mem (c.recA j v+t) = c.rw μ0 j v t)
    (b3 : ∀ z, (z < c.e+4 ∨ (c.rnk ≤ z ∧ z < c.kt) ∨ c.kt+15*c.T ≤ z) → σ.mem z = μ0 z)
    (b4 : r0 ⊆ r) (b5 : ∀ j < c.nj, ((c.e+4+j : ℕ) : ℤ) ∈ r)
    (b6 : ∀ j < c.nj, ∀ v < c.cols j, ∀ t < 15, ((c.recA j v+t : ℕ) : ℤ) ∈ r) :
    IEnds lim P d (l2bkTail (base+1)) σ r (1900*c.T+760*c.K+4000) fun σ' r' =>
      σ'.loc 0 = c.e ∧ L2bkPost c μ0 r0 σ'.mem r' := by
  have hW := ok.space
  have hbig := ok.big
  have hroom := ok.room
  have hpt := c.perm_le_top
  obtain ⟨lk1,lk2,lk3,lk4⟩ := c.lay_le
  have htop : c.top = c.cnt+c.K+2+15*c.T := rfl
  -- the record words
  have hrec : ∀ g < c.T, ∃ j < c.nj, ∃ v < c.cols j, c.kt+15*g = c.recA j v := fun g hg => by
    obtain ⟨j,hj,v,hv,rfl⟩ := c.S_dec hg; exact ⟨j,hj,v,hv,rfl⟩
  have hword : ∀ g < c.T, ∀ t < 13, 0 ≤ σ.mem (c.kt+15*g+t) ∧ σ.mem (c.kt+15*g+t) ≤ mx := by
    intro g hg t ht
    obtain ⟨j,hj,v,hv,e⟩ := hrec g hg
    rw [e,b2 j hj v hv t (by first | omega_lite | omega)]
    unfold L2bkCfg.rw; rw [if_pos ht]
    exact ⟨(ok.word j hj v hv t ht).1,hwd j hj v hv t ht⟩
  unfold l2bkTail
  refine IEnds.setG (z := ((mx+1 : ℕ) : ℤ)) (ESR.addN (ESR.var h11) (ESR.const (by first | omega_lite | omega))
    (by push_cast; omega)) (by simp only [Expr.cost,l2bkRadixTime,List.map,List.sum_cons,List.sum_nil]; omega) fun σ1 g11 hl1 hm1 => ?_
  set nb := mx+1 with hnb
  set dig : ℕ → ℕ → ℕ := fun g t => (σ.mem (c.kt+15*g+t)).toNat with hdig
  have hdigv : ∀ g < c.T, ∀ t < 13, σ.mem (c.kt+15*g+t) = (dig g t : ℤ) := fun g hg t ht => by
    simp only [hdig]; rw [Int.toNat_of_nonneg (hword g hg t ht).1]
  have hR := l2bkRadix_imeets (lim := lim) (P := P) (d := d+1) (p := base+1) (pCount := base+2)
    (pCopy := base+3) (np := 13) (n := c.T) (key := c.kt) (stride := 15) (cnt := c.cnt) (nb := nb)
    (perm := c.perm) (μ := σ1.mem) (r := r) dig g1 g2 g3 (by first | omega_lite | omega) hW (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega)
    (by unfold L2bkCfg.perm at *; omega) lk3 (by first | omega_lite | omega)
    (fun i hi t ht => by rw [hm1,show c.kt+i*15+t = c.kt+15*i+t by ring]; exact hdigv i hi t ht)
    (fun i hi t ht => by
      have := hword i hi t ht; have := hdigv i hi t ht; simp only [hnb]; omega)
    (fun i hi t ht => by
      obtain ⟨j,hj,v,hv,e⟩ := hrec i hi
      rw [show c.kt+i*15+t = c.kt+15*i+t by ring,e]; exact b6 j hj v hv t (by first | omega_lite | omega))
  have a0 : σ1.loc 0 = c.T := by rw [hl1 0 (by first | omega_lite | omega)]; exact h0
  have a9 : σ1.loc 9 = c.kt := by rw [hl1 9 (by first | omega_lite | omega)]; exact h9
  have a10 : σ1.loc 10 = c.cnt := by rw [hl1 10 (by first | omega_lite | omega)]; exact h10
  have a5 : σ1.loc 5 = c.perm := by rw [hl1 5 (by first | omega_lite | omega)]; exact h5
  refine IEnds.callG hR (.cons (ESR.var a0) (.cons (ESR.var a9) (.cons (ESR.const (by first | omega_lite | omega))
    (.cons (ESR.var a10) (.cons (ESR.var g11) (.cons (ESR.var a5) .nil)))))) (by first | omega_lite | omega)
    (by simp only [List.map,Expr.cost,List.sum_cons,List.sum_nil,l2bkRadixTime]; omega) ?_
  rintro ret μR rR ⟨-,⟨π,hπ,hseg,hpw⟩,fR1,fR2,rR1,rR2⟩ σ2 h7 hl2 hm2
  have e10 : σ2.loc 10 = c.cnt := by rw [hl2 10 (by first | omega_lite | omega)]; exact a10
  have e11 : σ2.loc 11 = nb := by rw [hl2 11 (by first | omega_lite | omega)]; exact g11
  refine IEnds.setG (z := ((c.cnt+nb+1 : ℕ) : ℤ)) (ESR.addN (ESR.addN (ESR.var e10) (ESR.var e11)
    (by push_cast; omega)) (ESR.const (by first | omega_lite | omega)) (by push_cast; omega)) (by simp only [Expr.cost,l2bkRadixTime,List.map,List.sum_cons,List.sum_nil]; omega)
    fun σ3 h12 hl3 hm3 => ?_
  refine IEnds.setG (z := ((0 : ℕ) : ℤ)) (ESR.const (by first | omega_lite | omega)) (by simp only [Expr.cost,l2bkRadixTime,List.map,List.sum_cons,List.sum_nil]; omega)
    fun σ4 h13 hl4 hm4 => ?_
  -- the scan
  set f : ℕ → ℕ := fun i => l2bkCode (fun i t => if t < 13 then dig i t else 0) nb 13 (π.getD i 0) with hf
  set s : L2bkScan := ⟨c.T,c.rnk,c.kt,c.perm,c.cnt+nb+1,π,f⟩ with hs
  have sT : s.T = c.T := rfl
  have skt : s.kt = c.kt := rfl
  have srnk : s.rnk = c.rnk := rfl
  have sdk : s.dk = c.cnt+nb+1 := rfl
  have spi : ∀ a, s.pi a = π.getD a 0 := fun a => rfl
  have hlen : π.length = c.T := by simpa using hπ.length_eq
  have hpi_lt : ∀ i < c.T, π.getD i 0 < c.T := fun i hi => by
    have : π[i]'(by first | omega_lite | omega) ∈ π := List.getElem_mem _
    rw [hπ.mem_iff,List.mem_range] at this
    rw [List.getD_eq_getElem _ _ (by first | omega_lite | omega)]; exact this
  have hμR : ∀ g < c.T, ∀ t < 15, μR (c.kt+15*g+t) = σ.mem (c.kt+15*g+t) := fun g hg t ht => by
    rw [fR1 _ (by unfold L2bkCfg.perm; omega),hm1]
  have sok : s.Ok lim σ4.mem rR := by
    refine ⟨hW,hbig,hπ,fun i hi => ?_,by simp [hs]; unfold L2bkCfg.kt; omega,lk2,by simp [hs]; omega,
      by simp [hs]; omega,fun i hi => ?_,fun g hg t ht => ?_,fun i hi i' hi' => ?_⟩
    · simp only [hs,L2bkScan.pi]; rw [hm4,hm3,hm2]; exact hseg.read (by rw [hlen]; exact hi)
    · have := rR2 i (by first | omega_lite | omega) (by simpa using hi); simpa using this
    · obtain ⟨j,hj,v,hv,e⟩ := hrec g hg
      have := rR1 (b6 j hj v hv t ht); rwa [← e] at this
    · simp only [hs,L2bkScan.pi]
      rw [hm4,hm3,hm2]
      have a := hpi_lt i hi
      have b := hpi_lt i' hi'
      constructor
      · intro hw
        apply l2bk_code_congr
        intro t ht
        have := hw t ht
        rw [hμR _ a t (by first | omega_lite | omega),hμR _ b t (by first | omega_lite | omega),hdigv _ a t ht,hdigv _ b t ht] at this
        exact_mod_cast this
      · intro hc t ht
        have := l2bkCode_inj (dig := dig) (nb := nb) (p := 13)
          (fun t ht => by have := hword _ a t ht; have := hdigv _ a t ht; simp only [hnb]; omega)
          (fun t ht => by have := hword _ b t ht; have := hdigv _ b t ht; simp only [hnb]; omega) hc t ht
        rw [hμR _ a t (by first | omega_lite | omega),hμR _ b t (by first | omega_lite | omega),hdigv _ a t ht,hdigv _ b t ht,this]
  have hmono : ∀ a b, a ≤ b → b < c.T → f a ≤ f b := fun a b hab hb =>
    l2bk_pairwise_mono hpw hab (by first | omega_lite | omega)
  have q0 : σ4.loc 0 = c.T := by rw [hl4 0 (by first | omega_lite | omega),hl3 0 (by first | omega_lite | omega),hl2 0 (by first | omega_lite | omega)]; exact a0
  have q5 : σ4.loc 5 = c.perm := by rw [hl4 5 (by first | omega_lite | omega),hl3 5 (by first | omega_lite | omega),hl2 5 (by first | omega_lite | omega)]; exact a5
  have q8 : σ4.loc 8 = c.rnk := by
    rw [hl4 8 (by first | omega_lite | omega),hl3 8 (by first | omega_lite | omega),hl2 8 (by first | omega_lite | omega),hl1 8 (by first | omega_lite | omega)]; exact h8
  have q9 : σ4.loc 9 = c.kt := by rw [hl4 9 (by first | omega_lite | omega),hl3 9 (by first | omega_lite | omega),hl2 9 (by first | omega_lite | omega)]; exact a9
  have q12 : σ4.loc 12 = c.cnt+nb+1 := by rw [hl4 12 (by first | omega_lite | omega)]; exact h12
  refine IEnds.seq (710*c.T+10) (l2bkScans_iends (P := P) (d := d) (s := s) sok q0 q5 q8 q9 q12 h13 rfl) ?_
    (by simp only [Expr.cost,l2bkRadixTime,List.map,List.sum_cons,List.sum_nil]; omega)
  rintro σ5 r5 ⟨i1,i2,i3,i4,i5,i6,i7,i8⟩
  set m := s.New c.T with hmdef
  set dk := c.cnt+nb+1 with hdk
  have hmT : m ≤ c.T := L2bkScan.New_le c.T
  have heq : ∀ a < c.T, ∀ a' < c.T, (s.New (a+1) = s.New (a'+1) ↔ f a = f a') := by
    intro a ha a' ha'
    rcases le_total a a' with h|h
    · have := l2bkNew_eq_iff f h (fun b b' h1 h2 h3 => hmono b b' h2 (by first | omega_lite | omega))
      change l2bkNew f (a+1) = l2bkNew f (a'+1) ↔ _
      rw [eq_comm,this,eq_comm]
    · have := l2bkNew_eq_iff f h (fun b b' h1 h2 h3 => hmono b b' h2 (by first | omega_lite | omega))
      change l2bkNew f (a+1) = l2bkNew f (a'+1) ↔ _
      exact this
  have hNmono : ∀ a b, a ≤ b → s.New a ≤ s.New b := fun a b h => l2bkNew_mono f h
  have hkeq := sok.keq
  have hσ4 : σ4.mem = μR := by rw [hm4,hm3,hm2]
  have v1 : σ5.loc 1 = c.e := by
    rw [i1 1 (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega),hl4 1 (by first | omega_lite | omega),
      hl3 1 (by first | omega_lite | omega),hl2 1 (by first | omega_lite | omega),hl1 1 (by first | omega_lite | omega)]; exact h1
  have v12 : σ5.loc 12 = dk := by
    rw [i1 12 (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega)]; exact q12
  have hdkm : dk+15*m ≤ lim.space := by
    have : dk+15*m ≤ c.top := by rw [htop,hdk]; omega
    omega
  have hek : c.e+4+c.nj = c.rnk := rfl
  have hrk : c.rnk+c.T ≤ c.kt := by unfold L2bkCfg.kt; omega
  have hktp : c.kt+15*c.T ≤ c.perm := lk2
  have hdke : c.e+4 ≤ dk := by
    have : c.e+4 ≤ c.cnt := by unfold L2bkCfg.cnt L2bkCfg.perm L2bkCfg.kt L2bkCfg.rnk; omega
    omega
  refine (l2bkRecord_iends (P := P) (d := d) v1 v12 i2 hdkm hdke hW hbig).mono
    (by simp only [Expr.cost,l2bkRadixTime,List.map,List.sum_cons,List.sum_nil]; omega) ?_
  rintro σF rF ⟨hF0,hfr,hS,hsub,hl4⟩
  refine ⟨hF0,?_⟩
  -- the final memory
  have hfin : ∀ z, c.e+4 ≤ z → σF.mem z = σ5.mem z := fun z hz => hfr z (Or.inr hz)
  have hfinR : ∀ z, (c.e+4 ≤ z ∧ z < c.rnk) ∨ (c.rnk+c.T ≤ z ∧ z < dk) ∨ dk+15*m ≤ z → σF.mem z = μR z :=
    fun z hz => by
      rw [hfin z (by first | omega_lite | omega),i3 z (by simp only [hs]; omega),hσ4]
  have hRσ : ∀ z, z < c.perm ∨ dk ≤ z → μR z = σ.mem z := fun z hz => by
    rcases hz with h|h
    · rw [fR1 z h,hm1]
    · rw [fR2 z (by first | omega_lite | omega),hm1]
  have hwit : ∀ a < c.T, ∀ t < 15, μR (s.kt+15*s.pi a+t) = σ.mem (c.kt+15*s.pi a+t) := fun a ha t ht =>
    hμR _ (hpi_lt a ha) t ht
  refine ⟨nb,m,by omega,hmT,fun t ht => ?_,fun t ht => ?_,?_,fun z hz => ?_,fun j hj => ⟨?_,?_⟩,
    fun q hq => ?_,fun i hi => ?_,fun i hi i' hi' hw => ?_,fun j hj v hv => ?_⟩
  · exact hS t ht
  · exact hl4 t ht
  · intro x hx
    exact hsub (i6 (rR1 (b4 hx)))
  · rcases hz with h|h
    · rw [hfr z (Or.inl h),
        i3 z (Or.inl (by simp only [hs]; omega)),hσ4,hRσ z (Or.inl (by first | omega_lite | omega)),b3 z (Or.inl (by first | omega_lite | omega))]
    · rw [hfinR z (Or.inr (Or.inr h)),hRσ z (Or.inr (by first | omega_lite | omega)),b3 z (Or.inr (Or.inr (by first | omega_lite | omega)))]
  · rw [hfin _ (by first | omega_lite | omega),i3 _ (Or.inl (by simp only [hs]; omega)),hσ4,hRσ _ (Or.inl (by first | omega_lite | omega))]
    exact b1 j hj
  · exact hsub (i6 (rR1 (b5 j hj)))
  · exact hsub (i8 q hq)
  · obtain ⟨a,ha,-,hwa⟩ := i5 i hi
    obtain ⟨j,hj,v,hv,e⟩ := hrec (s.pi a) (hpi_lt a ha)
    refine ⟨j,hj,v,hv,fun t ht => ?_⟩
    rw [hfin _ (by first | omega_lite | omega),hwa t ht,hσ4,hwit a ha t ht]
    change σ.mem (c.kt+15*s.pi a+t) = _
    rw [e]; exact b2 j hj v hv t ht
  · obtain ⟨a,ha,na,hwa⟩ := i5 i hi
    obtain ⟨a',ha',na',hwa'⟩ := i5 i' hi'
    have hfa : f a = f a' := by
      apply (hkeq a ha a' ha').mp
      intro t ht
      have := hw t ht
      rw [hfin _ (by first | omega_lite | omega),hfin _ (by first | omega_lite | omega),hwa t (by first | omega_lite | omega),hwa' t (by first | omega_lite | omega)] at this
      exact this
    have := (heq a ha a' ha').mpr hfa
    omega
  · have hg := c.S_col_lt hj hv
    obtain ⟨a,ha,hpa⟩ := sok.pi_surj (show c.S j+v < s.T from hg)
    have hpos := l2bkNew_pos f (show 0 < a+1 by omega)
    have hle := hNmono (a+1) c.T (by rw [sT] at ha; omega)
    have ha' : a < c.T := by rw [sT] at ha; exact ha
    have e' : s.rnk+s.pi a = c.rnk+c.S j+v := by rw [hpa,srnk]; ring
    obtain ⟨a₁,ha₁,n₁,hw₁⟩ := i5 (s.New (a+1)-1) (by change _ < s.New c.T; change 1 ≤ s.New (a+1) at hpos; omega)
    have hf₁ : f a₁ = f a := (heq a₁ ha₁ a ha).mp (by change 1 ≤ s.New (a+1) at hpos; omega)
    have hk := (hkeq a₁ ha₁ a ha).mpr hf₁
    refine ⟨s.New (a+1)-1,by change _ < s.New c.T; change 1 ≤ s.New (a+1) at hpos; omega,?_,?_,fun t ht => ?_⟩
    · rw [hfin _ (by first | omega_lite | omega),← e']
      exact i4 a ha
    · have := i7 a ha
      rw [e'] at this
      exact hsub this
    · rw [hfin _ (by first | omega_lite | omega),hw₁ t (by first | omega_lite | omega)]
      rw [hk t ht,hσ4,hpa,skt,hμR _ hg t (by first | omega_lite | omega)]
      change σ.mem (c.recA j v+t) = _
      rw [b2 j hj v hv t (by first | omega_lite | omega)]
      unfold L2bkCfg.rw; rw [if_pos ht]

/-! ## The procedure -/

/-- The clock of the procedure on a configuration. -/
def l2bkTime (c : L2bkCfg) : ℕ := 3000*(c.T+c.nj+c.K+2)

theorem l2bkDir_imeets (c : L2bkCfg) {μ0 : ℕ → ℤ} {r0 : Set ℤ} (ok : c.Ok lim μ0 r0) {base : ℕ}
    (hlib : Installed P base (l2bkDirLib base)) (hd : d+2 ≤ lim.depth) :
    IMeets lim P base d [(c.r : ℤ),(c.e : ℤ)] μ0 r0 (l2bkTime c) fun ret μ' r' =>
      ret = c.e ∧ L2bkPost c μ0 r0 μ' r' := by
  obtain ⟨g0,g1,g2,g3⟩ := l2bkDirLib_get hlib
  have hW := ok.space
  have hbig := ok.big
  have hroom := ok.room
  have hpt := c.perm_le_top
  obtain ⟨lk1,lk2,lk3,lk4⟩ := c.lay_le
  have hre := ok.re
  have hT : c.T ≤ c.perm := by unfold L2bkCfg.perm L2bkCfg.kt; omega
  have hnj : c.e+4+c.nj ≤ c.kt := by unfold L2bkCfg.kt L2bkCfg.rnk; omega
  have hrnk : c.rnk = c.e+4+c.nj := rfl
  have hkt : c.kt = c.rnk+c.T := rfl
  have hperm : c.perm = c.kt+15*c.T := rfl
  have hcnt : c.cnt = c.perm+2*c.T := rfl
  refine IMeets.of_body g0 ?_
  unfold l2bkDirBody
  have f0 : (State.mk (frame [(c.r : ℤ),(c.e : ℤ)]) μ0).loc 0 = c.r := rfl
  have f1 : (State.mk (frame [(c.r : ℤ),(c.e : ℤ)]) μ0).loc 1 = c.e := rfl
  refine IEnds.setG (ESR.var f0) (by simp only [Expr.cost,l2bkTime]; omega) fun σ1 h2 hl1 hm1 => ?_
  have ld : ∀ (σ' : State) (u : ℕ) (w : ℤ), σ'.loc 2 = c.r → σ'.mem = μ0 → u ≤ 2 → μ0 (c.r+u) = w →
      ((c.r+u : ℕ) : ℤ) ∈ r0 → ESR lim σ' r0 (M (v 2 +' k u)) w := fun σ' u w a2 am au aw al =>
    ESR.load (ESR.addN (ESR.var a2) (ESR.const (by first | omega_lite | omega)) (by push_cast; omega)) (by first | omega_lite | omega)
      (by rw [am]; exact aw) al
  refine IEnds.setG (ld σ1 1 _ h2 hm1 (by first | omega_lite | omega) ok.r1 ok.rl1) (by simp only [Expr.cost,l2bkTime]; omega)
    fun σ2 h3 hl2 hm2 => ?_
  refine IEnds.setG (ld σ2 2 _ (by rw [hl2 2 (by first | omega_lite | omega)]; exact h2) (by rw [hm2]; exact hm1) (by first | omega_lite | omega)
    ok.r2 ok.rl2) (by simp only [Expr.cost,l2bkTime]; omega) fun σ3 h4 hl3 hm3 => ?_
  refine IEnds.setG (z := ((0 : ℕ) : ℤ)) (ESR.const (by first | omega_lite | omega)) (by simp only [Expr.cost,l2bkTime]; omega)
    fun σ4 h0 hl4 hm4 => ?_
  have m4 : σ4.mem = μ0 := by rw [hm4,hm3,hm2,hm1]
  have a3 : σ4.loc 3 = c.tab := by rw [hl4 3 (by first | omega_lite | omega),hl3 3 (by first | omega_lite | omega)]; exact h3
  have a4 : σ4.loc 4 = c.nj := by rw [hl4 4 (by first | omega_lite | omega)]; exact h4
  have a1 : σ4.loc 1 = c.e := by
    rw [hl4 1 (by first | omega_lite | omega),hl3 1 (by first | omega_lite | omega),hl2 1 (by first | omega_lite | omega),hl1 1 (by first | omega_lite | omega)]; exact f1
  refine IEnds.seq (20*c.nj+10) (l2bkSum_iends (P := P) (d := d) c ok h0 a3 a4 m4 subset_rfl) ?_
    (by unfold l2bkTime; simp only [Expr.cost]; omega)
  rintro σ5 r5 ⟨hr5,m5,h0',hl5⟩
  rw [hr5]
  have b1 : σ5.loc 1 = c.e := by rw [hl5 1 (by first | omega_lite | omega) (by first | omega_lite | omega)]; exact a1
  have b4 : σ5.loc 4 = c.nj := by rw [hl5 4 (by first | omega_lite | omega) (by first | omega_lite | omega)]; exact a4
  -- the layout
  refine IEnds.seq 40 (Q₁ := fun σ6 r6 => r6 = r0 ∧ σ6.mem = μ0 ∧ σ6.loc 0 = c.T ∧ σ6.loc 1 = c.e ∧
      σ6.loc 3 = c.tab ∧ σ6.loc 4 = c.nj ∧ σ6.loc 5 = c.perm ∧ σ6.loc 8 = c.rnk ∧ σ6.loc 9 = c.kt ∧
      σ6.loc 10 = c.cnt ∧ σ6.loc 11 = 0 ∧ σ6.loc 13 = 0) ?_ ?_ (by unfold l2bkTime; simp only [Expr.cost]; omega)
  · unfold l2bkLay
    refine IEnds.setG (z := ((c.rnk : ℕ) : ℤ)) (ESR.addN (ESR.addN (ESR.var b1) (ESR.const (by first | omega_lite | omega))
      (by push_cast; omega)) (ESR.var b4) (by push_cast; omega))
      (by simp only [Expr.cost,l2bkTime]; omega) fun s1 e8 sl1 sm1 => ?_
    refine IEnds.setG (z := ((c.kt : ℕ) : ℤ)) (ESR.addN (ESR.var e8) (ESR.var (by rw [sl1 0 (by first | omega_lite | omega)]; exact h0'))
      (by push_cast; omega)) (by simp only [Expr.cost,l2bkTime]; omega) fun s2 e9 sl2 sm2 => ?_
    have s0 : s2.loc 0 = c.T := by rw [sl2 0 (by first | omega_lite | omega),sl1 0 (by first | omega_lite | omega)]; exact h0'
    refine IEnds.setG (z := ((c.perm : ℕ) : ℤ)) (ESR.addN (ESR.var e9) (ESR.mulN (ESR.const (by first | omega_lite | omega))
      (ESR.var s0) (by push_cast; omega)) (by push_cast; omega))
      (by simp only [Expr.cost,l2bkTime]; omega) fun s3 e5 sl3 sm3 => ?_
    refine IEnds.setG (z := ((c.cnt : ℕ) : ℤ)) (ESR.addN (ESR.var e5) (ESR.mulN (ESR.const (by first | omega_lite | omega))
      (ESR.var (by rw [sl3 0 (by first | omega_lite | omega)]; exact s0)) (by push_cast; omega)) (by push_cast; omega))
      (by simp only [Expr.cost,l2bkTime]; omega) fun s4 e10 sl4 sm4 => ?_
    refine IEnds.setG (z := ((0 : ℕ) : ℤ)) (ESR.const (by first | omega_lite | omega)) (by simp only [Expr.cost,l2bkTime]; omega)
      fun s5 e11 sl5 sm5 => ?_
    refine IEnds.setL (z := ((0 : ℕ) : ℤ)) (ESR.const (by first | omega_lite | omega)) (by simp only [Expr.cost,l2bkTime]; omega)
      fun s6 e13 sl6 sm6 => ⟨rfl,by rw [sm6,sm5,sm4,sm3,sm2,sm1,m5,m4],?_,?_,?_,?_,?_,?_,?_,?_,?_,e13⟩
    · rw [sl6 0 (by first | omega_lite | omega),sl5 0 (by first | omega_lite | omega),sl4 0 (by first | omega_lite | omega),sl3 0 (by first | omega_lite | omega)]; exact s0
    · rw [sl6 1 (by first | omega_lite | omega),sl5 1 (by first | omega_lite | omega),sl4 1 (by first | omega_lite | omega),sl3 1 (by first | omega_lite | omega),sl2 1 (by first | omega_lite | omega),
        sl1 1 (by first | omega_lite | omega)]; exact b1
    · rw [sl6 3 (by first | omega_lite | omega),sl5 3 (by first | omega_lite | omega),sl4 3 (by first | omega_lite | omega),sl3 3 (by first | omega_lite | omega),sl2 3 (by first | omega_lite | omega),
        sl1 3 (by first | omega_lite | omega),hl5 3 (by first | omega_lite | omega) (by first | omega_lite | omega)]; exact a3
    · rw [sl6 4 (by first | omega_lite | omega),sl5 4 (by first | omega_lite | omega),sl4 4 (by first | omega_lite | omega),sl3 4 (by first | omega_lite | omega),sl2 4 (by first | omega_lite | omega),
        sl1 4 (by first | omega_lite | omega)]; exact b4
    · rw [sl6 5 (by first | omega_lite | omega),sl5 5 (by first | omega_lite | omega),sl4 5 (by first | omega_lite | omega)]; exact e5
    · rw [sl6 8 (by first | omega_lite | omega),sl5 8 (by first | omega_lite | omega),sl4 8 (by first | omega_lite | omega),sl3 8 (by first | omega_lite | omega),sl2 8 (by first | omega_lite | omega)]; exact e8
    · rw [sl6 9 (by first | omega_lite | omega),sl5 9 (by first | omega_lite | omega),sl4 9 (by first | omega_lite | omega),sl3 9 (by first | omega_lite | omega)]; exact e9
    · rw [sl6 10 (by first | omega_lite | omega),sl5 10 (by first | omega_lite | omega)]; exact e10
    · rw [sl6 11 (by first | omega_lite | omega)]; exact e11
  rintro σ6 r6 ⟨hr6,m6,c0,c1,c3,c4,c5,c8,c9,c10,c11,c13⟩
  rw [hr6]
  -- the build
  refine IEnds.seq (520*c.T+60*c.nj+10) (l2bkBuild_iends (P := P) (d := d) c ok c1 c3 c4 c8 c9 c11 c13
    (fun z _ => by rw [m6]) subset_rfl) ?_ (by unfold l2bkTime; simp only [Expr.cost]; omega)
  rintro σ7 r7 ⟨i1,i2,i3,i4,i5,i6,i7,i8,i9,i10⟩
  obtain ⟨mx,hmx⟩ : ∃ mx : ℕ, σ7.loc 11 = mx := ⟨(σ7.loc 11).toNat,(Int.toNat_of_nonneg i8).symm⟩
  have lo : ∀ y, y ≠ 6 → y ≠ 11 → y ≠ 12 → y ≠ 13 → y ≠ 14 → y ≠ 15 → y ≠ 16 → y ≠ 17 → y ≠ 18 →
      y ≠ 19 → σ7.loc y = σ6.loc y := i1
  refine (l2bkTail_iends (P := P) (d := d) c ok (base := base) g1 g2 g3 hd (mx := mx)
    (by rw [lo 0 (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega)]; exact c0)
    (by rw [lo 1 (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega)]; exact c1)
    (by rw [lo 5 (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega)]; exact c5)
    (by rw [lo 8 (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega)]; exact c8)
    (by rw [lo 9 (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega)]; exact c9)
    (by rw [lo 10 (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega)]; exact c10)
    hmx (by rw [hmx] at i9; exact_mod_cast i9) (fun j hj v hv t ht => by rw [← hmx]; exact i10 j hj v hv t ht)
    i2 i3 (fun z hz => by rw [i4 z hz,m6]) i5 i6 i7).mono (by unfold l2bkTime; simp only [Expr.cost]; omega) ?_
  rintro σ8 r8 ⟨h0'',hpost⟩
  exact ⟨h0'',hpost⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, bank keys, dir: `frontierL2WBK_dir`

The procedure `l2bkDirBody` on the configuration read from the plan record: `cols j = |D[j].cols|`,
the column and group pointers from the table, and the key bound `K = l2bkKmax` (`0` for an empty
plan). The clock is `3000·(T+nj+K+2) ≤ 120000·(bankWork+ΣpW+1)` (`T+nj ≤ 2ΣpW`,
`K ≤ 40·bankWork`), the scratch `33T+nj+K+6 ≤ 64·poly`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- The column counts of a plan. -/
def l2bkCols {M k : ℕ} (D : List (L2WJob M k)) (j : ℕ) : ℕ :=
  if h : j < D.length then D[j].cols.length else 0

theorem l2bk_sum_cols {M k : ℕ} (D : List (L2WJob M k)) :
    ∑ j ∈ Finset.range D.length, l2bkCols D j = (D.map fun J => J.cols.length).sum := by
  induction D with
  | nil => simp
  | cons J D ih =>
    rw [List.length_cons,Finset.sum_range_succ']
    simp only [List.map_cons,List.sum_cons]
    have : ∀ j ∈ Finset.range D.length, l2bkCols (J :: D) (j+1) = l2bkCols D j := by
      intro j hj; rw [Finset.mem_range] at hj; unfold l2bkCols; simp [hj]
    rw [Finset.sum_congr rfl this,ih]
    unfold l2bkCols; simp; ring

/-- The configuration of a plan in memory. -/
def l2bkCfgOf {M k : ℕ} (D : List (L2WJob M k)) (mem : ℕ → ℤ) (r e tab K : ℕ) : L2bkCfg :=
  ⟨r,e,tab,D.length,l2bkCols D,fun j => (mem (tab+8*j+2)).toNat,fun j => (mem (tab+8*j+5)).toNat,K⟩

theorem l2bk_kw_key {M k : ℕ} {J : L2WJob M k} {μ : ℕ → ℤ} {cp gp v : ℕ} (hv : v < J.cols.length)
    (hg : Seg μ gp (l2wGroupWords J.grp))
    (hc : Seg μ (cp+3*v) [(J.cols[v].1 : ℤ),(J.cols[v].2.1 : ℤ),(J.cols[v].2.2 : ℤ)]) {t : ℕ} (ht : t < 13) :
    (if t < 10 then μ (gp+t) else μ (cp+3*v+(t-10))) = (l2wbColKey J v)[t]'(by
      unfold l2wbColKey; simp [l2wGroupWords]; omega) := by
  have hl : (l2wGroupWords J.grp).length = 10 := by simp [l2wGroupWords]
  have hk : l2wbColKey J v = l2wGroupWords J.grp ++
      [(J.cols[v].1 : ℤ),(J.cols[v].2.1 : ℤ),(J.cols[v].2.2 : ℤ)] := by
    unfold l2wbColKey; rw [List.getD_eq_getElem _ _ hv]
  simp only [hk]
  rcases (show t < 10 ∨ 10 ≤ t by omega) with h|h
  · rw [if_pos h,hg t (by omega),List.getElem_append_left]
  · rw [if_neg (by omega),hc (t-10) (by simp; omega),List.getElem_append_right (by omega)]
    simp [hl]

theorem l2bk_key_len {M k : ℕ} (J : L2WJob M k) (v : ℕ) : (l2wbColKey J v).length = 13 := by
  unfold l2wbColKey; simp [l2wGroupWords]

theorem l2bk_cols_le_size (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (D : List (L2WJob (mid x hp) (outer x hp)))
    (hOut : L2WPlanOut x hp hn source plan D) :
    (D.map fun J => J.cols.length).sum ≤ (D.map l2wbSize).sum := by
  rcases hOut with ⟨-,rfl⟩|⟨_,hW,hG⟩
  · simp
  apply List.sum_le_sum
  intro J hJ
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hJ
  have h := (hG.2.2.1 ⟨j,hj⟩).2.2.2.2
  obtain ⟨t,-,-,hi,-⟩ := l2wAction_spec
  have hi1 : 1 ≤ l2wAction.inner := by rw [hi]; exact Nat.one_le_pow _ _ (by positivity)
  unfold l2wbSize
  exact h.trans (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ hi1) _)

theorem l2bk_span_of {r : Set ℤ} {a n : ℕ} (h : ∀ t < n, ((a+t : ℕ) : ℤ) ∈ r) :
    oracleLightDenseSpan r a n := by
  intro i h0 hn
  obtain ⟨t,rfl⟩ := Int.eq_ofNat_of_zero_le h0
  have := h t (by omega)
  push_cast at this; exact this

theorem l2bk_span_at {r : Set ℤ} {a n : ℕ} (h : oracleLightDenseSpan r a n) {t : ℕ} (ht : t < n) :
    ((a+t : ℕ) : ℤ) ∈ r := by
  have := h t (by omega) (by omega); push_cast; exact this

/-- The job facts of a plan in memory. -/
theorem l2bk_kw_of {M k : ℕ} {D : List (L2WJob M k)} {mem : ℕ → ℤ} {r e tab K : ℕ} {j : ℕ}
    (hj : j < D.length) {rp cp gp : ℕ}
    (hs8 : Seg mem (tab+8*j) [(rp : ℤ),(D[j].rows.length : ℤ),(cp : ℤ),(D[j].cols.length : ℤ),
      (D[j].depth : ℤ),(gp : ℤ),0,0])
    (hcols : ∀ b : Fin D[j].cols.length, Seg mem (cp+3*b.val)
      [(D[j].cols[b].1 : ℤ),(D[j].cols[b].2.1 : ℤ),(D[j].cols[b].2.2 : ℤ)])
    (hgrp : Seg mem gp (l2wGroupWords D[j].grp)) {v t : ℕ} (hv : v < D[j].cols.length) (ht : t < 13) :
    (l2bkCfgOf D mem r e tab K).kw mem j v t = (l2wbColKey D[j] v)[t]'(by rw [l2bk_key_len]; exact ht) := by
  have h2 : (l2bkCfgOf D mem r e tab K).cp j = cp := by
    show (mem (tab+8*j+2)).toNat = cp; rw [hs8 2 (by simp)]; simp
  have h5 : (l2bkCfgOf D mem r e tab K).gp j = gp := by
    show (mem (tab+8*j+5)).toNat = gp; rw [hs8 5 (by simp)]; simp
  unfold L2bkCfg.kw; rw [h2,h5]
  exact l2bk_kw_key hv hgrp (hcols ⟨v,hv⟩) ht

theorem l2bk_rw_of {M k : ℕ} {D : List (L2WJob M k)} {mem : ℕ → ℤ} {r e tab K : ℕ} {j : ℕ}
    (hj : j < D.length) {rp cp gp : ℕ}
    (hs8 : Seg mem (tab+8*j) [(rp : ℤ),(D[j].rows.length : ℤ),(cp : ℤ),(D[j].cols.length : ℤ),
      (D[j].depth : ℤ),(gp : ℤ),0,0])
    (hcols : ∀ b : Fin D[j].cols.length, Seg mem (cp+3*b.val)
      [(D[j].cols[b].1 : ℤ),(D[j].cols[b].2.1 : ℤ),(D[j].cols[b].2.2 : ℤ)])
    (hgrp : Seg mem gp (l2wGroupWords D[j].grp)) {v t : ℕ} (hv : v < D[j].cols.length) (ht : t < 15) :
    (l2bkCfgOf D mem r e tab K).rw mem j v t =
      (l2wbColKey D[j] v ++ [(j : ℤ),(v : ℤ)])[t]'(by simp [l2bk_key_len]; exact ht) := by
  unfold L2bkCfg.rw
  rcases (show t < 13 ∨ t = 13 ∨ t = 14 by omega) with h|rfl|rfl
  · rw [if_pos h,l2bk_kw_of hj hs8 hcols hgrp hv h,List.getElem_append_left]
  · rw [if_neg (by omega),if_pos rfl,List.getElem_append_right (by rw [l2bk_key_len])]
    simp [l2bk_key_len]
  · rw [if_neg (by omega),if_neg (by omega),List.getElem_append_right (by rw [l2bk_key_len]; omega)]
    simp [l2bk_key_len]

theorem l2bk_polyBound_six (s k : ℕ) (pars : List ℕ) : polyBound (s+6) k pars = 64*polyBound s k pars := by
  unfold polyBound; rw [pow_add]; ring


end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, vec cells, math: the mass bound
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- A job's `B` panel pays for its columns times `inner+1`. -/
theorem l2bkv_job_le {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} [NeZero (outer x hp)]
    {hW : l2Win x hp ≤ outer x hp} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp}
    {D : List (L2WJob (mid x hp) (outer x hp))} (hG : L2WPlanGood x hp hn source plan hW D)
    (j : Fin D.length) :
    D[j].cols.length*(l2wInner x hp hW D[j].grp+1) ≤ l2wPanelWork D[j] := by
  obtain ⟨hd,-,-,-,hc⟩ := hG.2.2.1 j
  have hI : l2wInner x hp hW D[j].grp ≤ l2wAction.inner^D[j].depth := by
    rw [hd]
    refine (Nat.le_pow_clog (b := l2wAction.inner) l2wp_inner_two _).trans ?_
    unfold l2wDepth
    exact Nat.pow_le_pow_right (by have := l2wp_inner_two; omega) (le_max_right _ _)
  have h1 : D[j].cols.length*l2wInner x hp hW D[j].grp ≤ (l2wAction.inner*l2wAction.cols)^D[j].depth := by
    rw [mul_pow]
    calc _ ≤ l2wAction.cols^D[j].depth*l2wAction.inner^D[j].depth :=
          Nat.mul_le_mul hc hI
      _ = _ := Nat.mul_comm _ _
  unfold l2wPanelWork
  rw [Nat.mul_add, Nat.mul_one]
  omega

theorem l2bkv_mass {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {mem : ℕ → ℤ} {live : Set ℤ}
    {e₀ d₁ f₁ m dk rk : ℕ} {D : List (L2WJob (mid x hp) (outer x hp))}
    (hOut : L2WPlanOut x hp hn source plan D) (hDir : L2WBDirAt D mem live d₁ e₀ f₁)
    (hSeg : Seg mem d₁ [(f₁ : ℤ),(m : ℤ),(dk : ℤ),(rk : ℤ)]) :
    ∑ i ∈ Finset.range m, (l2wbvInnerAt x hp mem dk i+1) ≤ (D.map l2wPanelWork).sum := by
  obtain ⟨hex,hinj⟩ := l2bkv_dir hDir hSeg
  rcases hOut with ⟨-,hD⟩ | ⟨hne,hW,hG⟩
  · subst hD
    have : m = 0 := by
      by_contra h
      obtain ⟨jw,-⟩ := hex 0 (by omega)
      exact jw.elim0
    subst this
    simp
  · classical
    have hex' : ∀ i : Fin m, ∃ (jw : Fin D.length) (vw : ℕ), vw < D[jw].cols.length ∧
        Seg mem (dk+15*i.val) (l2wbColKey D[jw] vw ++ [(jw.val : ℤ),(vw : ℤ)]) :=
      fun i => hex i.val i.isLt
    choose J V hV hS using hex'
    have hin : ∀ i : Fin m, l2wbvInnerAt x hp mem dk i.val = l2wInner x hp hW D[J i].grp := by
      intro i
      obtain ⟨-,-,-,-,-,-,h7,-⟩ := l2bkv_words (hS i)
      unfold l2wbvInnerAt
      rw [h7, Int.toNat_natCast, l2wInner_eq_bv hW]
    let φ : Fin m → (Σ j : Fin D.length, ℕ) := fun i => ⟨J i, V i⟩
    have hφ : Function.Injective φ := by
      intro i i' h
      have h1 : J i = J i' := congrArg Sigma.fst h
      have h2 : V i = V i' := by
        have := h
        simp only [φ, Sigma.mk.injEq] at this
        obtain ⟨-,h3⟩ := this
        exact eq_of_heq h3
      have := hinj i.val i.isLt i'.val i'.isLt (J i) (J i') (V i) (V i') (hS i) (hS i')
        (by rw [h1, h2])
      exact Fin.ext this
    set S : Finset (Σ j : Fin D.length, ℕ) :=
      Finset.univ.sigma (fun j : Fin D.length => Finset.range D[j].cols.length) with hSdef
    have hsub : Finset.univ.image φ ⊆ S := by
      intro σ hσ
      obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hσ
      exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr (hV i)⟩
    rw [Finset.sum_range]
    calc ∑ i : Fin m, (l2wbvInnerAt x hp mem dk i.val+1)
        = ∑ i : Fin m, (l2wInner x hp hW D[(φ i).1].grp+1) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hin i]
      _ = ∑ σ ∈ Finset.univ.image φ, (l2wInner x hp hW D[σ.1].grp+1) := by
          rw [Finset.sum_image (fun a _ b _ h => hφ h)]
      _ ≤ ∑ σ ∈ S, (l2wInner x hp hW D[σ.1].grp+1) :=
          Finset.sum_le_sum_of_subset hsub
      _ = ∑ j : Fin D.length, D[j].cols.length*(l2wInner x hp hW D[j].grp+1) := by
          rw [hSdef, Finset.sum_sigma]
          refine Finset.sum_congr rfl fun j _ => ?_
          change ∑ _s ∈ Finset.range D[j].cols.length, (l2wInner x hp hW D[j].grp+1) = _
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ ∑ j : Fin D.length, l2wPanelWork D[j] :=
          Finset.sum_le_sum fun j _ => l2bkv_job_le hG j
      _ = (D.map l2wPanelWork).sum := (l2wp_sum_map D _).symm

theorem frontierL2WBV_mass_done : stub_pi% @frontierL2WBV_mass.stmt := by
  intro x _ hp hn source plan mem live e₀ d₁ f₁ m dk rk D hOut hDir hSeg
  have := l2bkv_mass hOut hDir hSeg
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
# L2 writer, vec cells, math: the space bound
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem frontierL2WBV_space_done : stub_pi% @frontierL2WBV_space.stmt := by
  intro pairC
  obtain ⟨s,k,hsk⟩ := l2wb_sizePoly_done pairC
  refine ⟨2*s+2,2*k,fun x _ hp hn source plan mem live e₀ d₁ f₁ m dk rk D hGood hOut hDir hSeg => ?_⟩
  have hmass := l2bkv_mass hOut hDir hSeg
  have hsum : ∑ i ∈ Finset.range m, (l2wbvInnerAt x hp mem dk i+1) =
      m+∑ i ∈ Finset.range m, l2wbvInnerAt x hp mem dk i := by
    rw [Finset.sum_add_distrib]; simp [add_comm]
  rw [← hsum]
  refine hmass.trans ?_
  rcases hOut with ⟨-,hD⟩ | ⟨hne,hW,hG⟩
  · subst hD; simp
  · obtain ⟨h1,h2⟩ := hsk x hp plan hGood
    set B := polyBound s k (foldedScratchOracleTask.pars x) with hB
    have hE : l2wEntries D ≤ B := (l2wp_entries_le hG).trans h1
    have hcr := l2wp_panel_crude hG
    have e : polyBound (2*s+2) (2*k) (foldedScratchOracleTask.pars x) = 4*(B*B) := by
      rw [hB]; unfold polyBound; ring
    rw [e]
    calc (D.map l2wPanelWork).sum
        ≤ l2wEntries D*(2*(l2wAction.rows*l2wAction.inner*l2wAction.cols)^(l2Win x hp+1)+
            2*l2wEntries D) := hcr
      _ ≤ B*(2*B+2*B) := Nat.mul_le_mul hE (by omega)
      _ = 4*(B*B) := by ring

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, vec cells, math: the bucket count
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The cell of a tuple. -/
def l2bkvCl (t : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : List ℤ :=
  [(t.1 : ℤ),(t.2.1 : ℤ),(t.2.2.1 : ℤ),(t.2.2.2.1 : ℤ),(t.2.2.2.2.1 : ℤ),(t.2.2.2.2.2.1 : ℤ),
    (t.2.2.2.2.2.2.1 : ℤ),(t.2.2.2.2.2.2.2 : ℤ)]


/-- The box of cells. -/
def l2bkvBox (x : OracleInst) (hp : 0 < x.p) (plan : Plan x hp) :
    Finset (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  Finset.range (l2bkBands x hp) ×ˢ Finset.range (l2bkBands x hp) ×ˢ
    (((selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).image Subtype.val).image siteMask) ×ˢ
    (((selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).image Subtype.val).image siteMask) ×ˢ
    Finset.range ((x.n+x.s-1)/x.s) ×ˢ Finset.range (runs x hp) ×ˢ
    Finset.range (plan.shiftsL.length*plan.shiftsR.length) ×ˢ Finset.range 2

theorem l2bkvBox_card_le (x : OracleInst) (hp : 0 < x.p) (plan : Plan x hp) :
    (l2bkvBox x hp plan).card ≤ l2wbvCellCount x hp plan := by
  have h1 : (((selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).image Subtype.val).image
      siteMask).card ≤ (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card :=
    Finset.card_image_le.trans Finset.card_image_le
  unfold l2bkvBox
  simp only [Finset.card_product, Finset.card_range]
  calc _ ≤ l2bkBands x hp*(l2bkBands x hp*((selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card*
        ((selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card*(((x.n+x.s-1)/x.s)*
        (runs x hp*((plan.shiftsL.length*plan.shiftsR.length)*2)))))) := by gcongr
    _ = l2wbvCellCount x hp plan := by unfold l2wbvCellCount l2bkBands; ring

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
  {plan : Plan x hp}

/-- Every key of a good plan has its cell in the box. -/
theorem l2bkv_cell_box {mem : ℕ → ℤ} {dk : ℕ} {D : List (L2WJob (mid x hp) (outer x hp))}
    (hG : ∃ (_ : NeZero (outer x hp)) (hW : l2Win x hp ≤ outer x hp), L2WPlanGood x hp hn source plan hW D)
    {i : ℕ} {jw : Fin D.length} {vw : ℕ} (hv : vw < D[jw].cols.length)
    (hS : Seg mem (dk+15*i) (l2wbColKey D[jw] vw ++ [(jw.val : ℤ),(vw : ℤ)])) :
    ∃ t ∈ l2bkvBox x hp plan,
      l2wbvCellAt (plan.shiftsL.length*plan.shiftsR.length) mem dk i = l2bkvCl t := by
  obtain ⟨hne,hW,hG⟩ := hG
  have hr0 : 0 < D[jw].rows.length := (hG.2.2.1 jw).2.1
  obtain ⟨ρ,s,-,e2,-,e4⟩ := hG.2.1 ⟨jw,(⟨0,hr0⟩,⟨vw,hv⟩)⟩
  dsimp only at e2 e4
  simp only [Fin.getElem_fin] at e2 e4
  obtain ⟨w0,w1,w2,w3,w4,w5,-,w10,w11⟩ := l2bkv_words hS
  rw [List.getD_eq_getElem _ _ hv] at w10 w11
  simp only [Fin.getElem_fin] at w0 w1 w2 w3 w4 w5 w10 w11
  rw [e4] at w10 w11
  simp only [e2] at w0 w1 w2 w3 w4 w5
  simp only [l2wGroupOf] at w0 w1 w2 w3 w4 w5
  have hcp := ρ.copies_pos
  rw [l2bk_copies_eq] at hcp
  have hsh : 0 < plan.shiftsL.length*plan.shiftsR.length :=
    Nat.pos_of_mul_pos_left hcp |> fun h => by
      rcases Nat.eq_zero_or_pos (plan.shiftsL.length*plan.shiftsR.length) with h0|h0
      · rw [h0] at hcp; simp at hcp
      · exact h0
  obtain ⟨b1,b2,b3,b4⟩ := l2wp_geom_bounds (hn := hn) (source := source) ρ
  obtain ⟨c1,c2,c3⟩ := l2bk_col_lt ρ
  have hrun := l2wp_run_lt ρ
  refine ⟨((l2wGeom x hp hn source plan ρ).1,(l2wGeom x hp hn source plan ρ).2.1,
    siteMask (l2wGeom x hp hn source plan ρ).2.2.1,siteMask (l2wGeom x hp hn source plan ρ).2.2.2,
    ρ.col.1,ρ.run,ρ.col.2.1%(plan.shiftsL.length*plan.shiftsR.length),
    if ρ.1.2.1 then 1 else 0),?_,?_⟩
  · unfold l2bkvBox
    simp only [Finset.mem_product, Finset.mem_range]
    refine ⟨b1,b2,Finset.mem_image_of_mem siteMask b3,Finset.mem_image_of_mem siteMask b4,c1,hrun,Nat.mod_lt _ hsh,?_⟩
    split_ifs <;> omega
  · unfold l2wbvCellAt l2bkvCl
    simp only [w0,w1,w2,w3,w4,w5,w10,w11]
    have hrun : ρ.run = ((finProdFinEquiv (m := x.len) (n := runs x hp)).symm ρ.endpoint).2.val := rfl
    rw [← hrun]
    push_cast
    rfl

theorem l2bkv_count {mem : ℕ → ℤ} {live : Set ℤ}
    {e₀ d₁ f₁ m dk rk so e₁ e ns ord sb : ℕ} {π bd : ℕ → ℕ}
    {D : List (L2WJob (mid x hp) (outer x hp))}
    (hOut : L2WPlanOut x hp hn source plan D) (hDir : L2WBDirAt D mem live d₁ e₀ f₁)
    (hSeg : Seg mem d₁ [(f₁ : ℤ),(m : ℤ),(dk : ℤ),(rk : ℤ)])
    (hB : L2WBVBuckets (plan.shiftsL.length*plan.shiftsR.length) mem live dk m so e₁ e ns ord sb π bd) :
    ns ≤ l2wbvCellCount x hp plan := by
  classical
  obtain ⟨hex,-⟩ := l2bkv_dir hDir hSeg
  obtain ⟨-,-,-,-,-,-,-,-,-,-,hπ,-,-,hbd0,hbdm,hlt,-,hdist⟩ := hB
  -- the bucket starts are below `m`
  have hmono : ∀ d s, s+d ≤ ns → bd s ≤ bd (s+d) := by
    intro d
    induction d with
    | zero => intro s _; exact le_rfl
    | succ d ih =>
      intro s hs
      exact (ih s (by omega)).trans (hlt (s+d) (by omega)).le
  have hbdm' : ∀ s < ns, bd s < m := by
    intro s hs
    have h1 := hmono (ns-(s+1)) (s+1) (by omega)
    have h2 := hlt s hs
    rw [show s+1+(ns-(s+1)) = ns by omega, hbdm] at h1
    omega
  have hG : ∀ s : Fin ns, ∃ t ∈ l2bkvBox x hp plan,
      l2wbvCellAt (plan.shiftsL.length*plan.shiftsR.length) mem dk (π (bd s.val)) = l2bkvCl t := by
    intro s
    have hs := hbdm' s.val s.isLt
    obtain ⟨-,hlt'⟩ := hπ _ hs
    obtain ⟨jw,vw,hv,hS⟩ := hex _ hlt'
    rcases hOut with ⟨-,hD⟩ | hG
    · subst hD; exact jw.elim0
    · exact l2bkv_cell_box hG hv hS
  choose G hGm hGe using hG
  have hinj : Set.InjOn G (Finset.univ : Finset (Fin ns)) := by
    intro s _ s' _ h
    have := hdist s.val s.isLt s'.val s'.isLt (by rw [hGe s, hGe s', h])
    exact Fin.ext this
  have := Finset.card_le_card_of_injOn G (fun s _ => hGm s) hinj
  simp only [Finset.card_univ, Fintype.card_fin] at this
  exact this.trans (l2bkvBox_card_le x hp plan)

theorem frontierL2WBV_count_done : stub_pi% @frontierL2WBV_count.stmt := by
  intro ps x _ hp hn source plan lim gh mem live e₀ d₁ f₁ m dk rk so e₁ e ns ord sb π bd D hLaid hOut hDir hSeg hB
  exact l2bkv_count hOut hDir hSeg hB


end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-! # L2 writer, B2 outer: the channel-root coefficients of a raw table are polynomially bounded -/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem l2wbvo_raw_abs_le (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (source : ℕ → ℤ)
    (plan : Plan x hp) (side : Bool) (q run : ℕ) (i : Fin plan.shiftsL.length)
    (j : Fin plan.shiftsR.length) (bandL bandR : ℕ) (blockL blockR : WalshBandBlock (mid x hp) (outer x hp))
    (a : AlignedRawHalf (mid x hp) (outer x hp)) :
    |l2bkRawAt x hp source plan side q run i j bandL bandR blockL blockR a| ≤ evRawB x hp := by
  have key : ∀ w, |(walshRegionalSourceGatedOperands (selectorPhysicalGoodCatalog (mid x hp) (outer x hp))
      (deterministicBinaryLocatorMatrices (mid x hp) (outer x hp) Finset.univ).1
      (deterministicBinaryLocatorMatrices (mid x hp) (outer x hp) Finset.univ).2
      (l2bkBand x hp source q false bandL) (l2bkBand x hp source q true bandR)
      plan.shiftsL plan.shiftsR plan.regions plan.sites plan.capL plan.capR i j
      ((run : ℤ)-((mid x hp+outer x hp : ℕ) : ℤ))).1 w| ≤ evRawB x hp ∧
    |(walshRegionalSourceGatedOperands (selectorPhysicalGoodCatalog (mid x hp) (outer x hp))
      (deterministicBinaryLocatorMatrices (mid x hp) (outer x hp) Finset.univ).1
      (deterministicBinaryLocatorMatrices (mid x hp) (outer x hp) Finset.univ).2
      (l2bkBand x hp source q false bandL) (l2bkBand x hp source q true bandR)
      plan.shiftsL plan.shiftsR plan.regions plan.sites plan.capL plan.capR i j
      ((run : ℤ)-((mid x hp+outer x hp : ℕ) : ℤ))).2 w| ≤ evRawB x hp := by
    intro w
    exact ev_gated_layout (oracleUnitPackedLayout x q hp) source _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ w
  unfold l2bkRawAt
  cases side
  · exact (key _).1
  · exact (key _).2

theorem frontierL2WBVO_rootBound_done : stub_pi% @frontierL2WBVO_rootBound.stmt := by
  intro ps
  obtain ⟨s, k, hpoly⟩ := frontierL2WBV_rawPoly_done
  refine ⟨s+s, k+k, ?_⟩
  intro lim x _ hp source plan gh mem live _ side q run i j bandL bandR blockL blockR ch o deg
  have h1 := ev_root_abs_le side (l2bkRawAt x hp source plan side q run i j bandL bandR blockL blockR)
    ch o deg (evRawB x hp) (l2wbvo_raw_abs_le x hp source plan side q run i j bandL bandR blockL blockR)
  refine h1.trans ?_
  have h2 := hpoly x hp
  rw [← l2wbv_polyBound_mul]
  push_cast
  set W := mid x hp+outer x hp with hW
  have hk : outer x hp ≤ W := by omega
  have hm : mid x hp ≤ W := by omega
  have e1 : (12 : ℤ)^W*evRawB x hp*2^(2*mid x hp) ≤ ((16^W : ℕ) : ℤ)*((16^W : ℕ) : ℤ) := by
    unfold evRawB
    rw [← hW]
    have a1 : (2 : ℤ)^(outer x hp) ≤ 2^W := pow_le_pow_right₀ (by norm_num) hk
    have a2 : (2 : ℤ)^(2*mid x hp) ≤ 2^(2*W) := pow_le_pow_right₀ (by norm_num) (by omega)
    have a3 : (12 : ℤ)^W*(2^W*2^(outer x hp))*2^(2*mid x hp) ≤ 12^W*(2^W*2^W)*2^(2*W) := by
      gcongr
    refine a3.trans ?_
    have a4 : (12 : ℤ)^W*(2^W*2^W)*2^(2*W) = (192 : ℤ)^W := by
      rw [pow_mul, show (192 : ℤ) = 12*(2*2*(2^2)) by norm_num]
      simp only [mul_pow]
      ring
    have a5 : ((16^W : ℕ) : ℤ)*((16^W : ℕ) : ℤ) = (256 : ℤ)^W := by
      push_cast; rw [← mul_pow]; norm_num
    rw [a4, a5]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) W
  refine e1.trans ?_
  have h3 : ((16^W : ℕ) : ℤ) ≤ (polyBound s k (foldedScratchOracleTask.pars x) : ℤ) := by
    exact_mod_cast h2
  have h4 : (0 : ℤ) ≤ ((16^W : ℕ) : ℤ) := by positivity
  calc ((16^W : ℕ) : ℤ)*((16^W : ℕ) : ℤ) ≤ (polyBound s k (foldedScratchOracleTask.pars x) : ℤ)*
      (polyBound s k (foldedScratchOracleTask.pars x) : ℤ) := mul_le_mul h3 h3 h4 (h4.trans h3)
    _ = _ := rfl

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables, D1: the window count loops
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam Finset

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
theorem wbD1_inner_round {μ : ℕ → ℤ} {r : Set ℤ} {st n k W t rem cap off rl rbase mul dg out : ℕ}
    {rr lo ω : ℕ → ℕ} {N jx x15 sp ls tot bad x21 a24 a25 ptr : ℤ} {j s0 i : ℕ}
    (hT : WBD1Tab μ r st n rr lo ω)
    (hD : ∀ p < n, μ (dg+p) = wbDig rr j p ∧ ((dg+p : ℕ) : ℤ) ∈ r) (hi : i < W) (hWk : W ≤ k) (hk1 : 1 ≤ k)
    (hok : off+k ≤ n) (hdg : st+16*n ≤ dg) (hsp : dg+n ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hw16 : (16 : ℤ) ≤ lim.word) (hrl : (rl : ℤ) ≤ lim.word) (hk : (k : ℤ) ≤ lim.word) :
    IEnds lim P d wbD1Inner ⟨frame (wbD1Fr st n k W t rem cap off rl rbase mul dg out N jx x15 sp ls tot bad
        (s0 : ℕ) x21 (((s0+i) % k : ℕ) : ℤ) (wbD1Cnt k (wbD1Rho rr lo j off rl) s0 i : ℕ) a24 a25 ptr), μ⟩ r 120
      fun σ' r' => r' = r ∧ σ'.mem = μ ∧ ∃ b24 b25 : ℤ, σ'.loc = frame (wbD1Fr st n k W t rem cap off rl rbase
        mul dg out N jx x15 sp ls tot bad (s0 : ℕ) x21 (((s0+(i+1)) % k : ℕ) : ℤ)
        (wbD1Cnt k (wbD1Rho rr lo j off rl) s0 (i+1) : ℕ) b24 b25 ptr) := by
  have hqlt0 : (s0+i) % k < k := Nat.mod_lt _ (by omega)
  generalize hqv : (s0+i) % k = qv at hqlt0 ⊢
  have hqlt : qv < k := hqlt0
  obtain ⟨t0, t3, t4, l0, l3, l4, hr1, hr4, hlo⟩ := hT (qv + off) (by omega)
  obtain ⟨d1, d2⟩ := hD (qv + off) (by omega)
  have hdl : wbDig rr j (qv + off) < rr (qv + off) := wbD3_dig_lt rr j _ hr1
  have hcn : wbD1Cnt k (wbD1Rho rr lo j off rl) s0 i ≤ i := by
    unfold wbD1Cnt
    calc _ ≤ ∑ q ∈ range i, 1 := Finset.sum_le_sum (fun _ _ => by split <;> simp)
      _ = i := by simp
  have hz1 : (1 : ℤ) ≤ lim.word := by omega
  have hcw : ((wbD1Cnt k (wbD1Rho rr lo j off rl) s0 i : ℕ) : ℤ) + 1 ≤ lim.word := by
    have : ((wbD1Cnt k (wbD1Rho rr lo j off rl) s0 i + 1 : ℕ) : ℤ) ≤ k := by exact_mod_cast (by omega)
    push_cast at this; omega
  have hkw1 : (k : ℤ) + 1 ≤ lim.word ∨ True := Or.inr trivial
  have hspw : ((st+16*(qv+off) : ℕ) : ℤ) ≤ lim.word := by
    have : ((st+16*(qv+off) : ℕ) : ℤ) ≤ lim.space := by
      exact_mod_cast (show st+16*(qv+off) ≤ lim.space by omega)
    omega
  have h16w : (16 * (qv + off) : ℤ) ≤ lim.word := by
    have : ((16*(qv+off) : ℕ) : ℤ) ≤ lim.space := by
      exact_mod_cast (show 16*(qv+off) ≤ lim.space by omega)
    push_cast at this; omega
  have hqk : ((qv : ℕ) : ℤ) + 1 ≤ lim.word := by
    have : ((qv + 1 : ℕ) : ℤ) ≤ k := by exact_mod_cast hqlt
    push_cast at this; omega
  have h8 : ((lo (qv+off) : ℤ) + (wbDig rr j (qv+off) : ℤ)) ≤ lim.word := by
    have h1 : lo (qv+off) + wbDig rr j (qv+off) ≤ 8 := by omega
    have h2 : ((lo (qv+off) + wbDig rr j (qv+off) : ℕ) : ℤ) ≤ 8 := by exact_mod_cast h1
    push_cast at h2; omega
  have hqo : ((qv : ℕ) : ℤ) + (off : ℤ) ≤ lim.word := by
    have : (((qv+off : ℕ)) : ℤ) ≤ lim.space := by
      exact_mod_cast (show qv+off ≤ lim.space by omega)
    push_cast at this; omega
  unfold wbD1Inner wbD1Fr
  d0set (((qv + off : ℕ)) : ℤ)
  d0set (((16*(qv + off) : ℕ)) : ℤ)
  d0set (((st+16*(qv + off) : ℕ)) : ℤ)
  refine IEnds.d3ldThen (A := st+16*(qv+off)) (x := 24) (c := 3) _ (by simp) (by omega) hsw l3 t3 (by norm_num) ?_
  simp only [setLocal]
  refine IEnds.d3ld2Then (A := dg) (B := qv+off) (x := 25) _ (by simp) (by simp) (by omega) hsw
    (by simpa using d2) d1 (by norm_num) ?_
  simp only [setLocal]
  d0set (((lo (qv+off)+wbDig rr j (qv+off) : ℕ)) : ℤ)
  have hsuc := wbD1_cnt_succ k (wbD1Rho rr lo j off rl) s0 i
  rw [hqv] at hsuc
  have hwrap := wbD1_wrap (k := k) (s := s0) (jj := i) (qq := qv) (by omega) hqv.symm
  have hsi : s0+(i+1) = s0+i+1 := by omega
  refine IEnds.d0iteThen (T₁ := 30) (Q₁ := fun σ' r' => σ' = ⟨frame (wbD1Fr st n k W t rem cap off rl rbase mul dg out N jx x15
      sp ls tot bad (s0 : ℕ) x21 (qv : ℕ)
      (wbD1Cnt k (wbD1Rho rr lo j off rl) s0 (i+1) : ℕ) ((lo (qv+off)+wbDig rr j (qv+off) : ℕ) : ℤ)
      ((wbDig rr j (qv+off) : ℕ) : ℤ) ptr), μ⟩ ∧ r' = r)
    (by simp [Cond.Safe, Expr.Safe, frame]) ⟨trivial, trivial⟩ ?_ ?_ (by simp [Cond.cost, Expr.cost]) ?_ (by simp [Expr.cost])
  · intro h1
    have hρ : wbD1Rho rr lo j off rl qv = true := by
      simp [Cond.Holds, Expr.val, frame] at h1
      simp [wbD1Rho]; exact_mod_cast h1
    have e1 : ((wbD1Cnt k (wbD1Rho rr lo j off rl) s0 (i+1) : ℕ) : ℤ) =
        ((wbD1Cnt k (wbD1Rho rr lo j off rl) s0 i : ℕ) : ℤ) + 1 := by
      rw [hsuc, hρ]; push_cast; simp
    d0set (((wbD1Cnt k (wbD1Rho rr lo j off rl) s0 (i+1) : ℕ)) : ℤ)
    exact IEnds.skip ⟨rfl, rfl⟩
  · intro h1
    have hρ : wbD1Rho rr lo j off rl qv = false := by
      simp [Cond.Holds, Expr.val, frame] at h1
      simp [wbD1Rho]; intro h; apply h1; exact_mod_cast h
    have e1 : wbD1Cnt k (wbD1Rho rr lo j off rl) s0 (i+1) = wbD1Cnt k (wbD1Rho rr lo j off rl) s0 i := by
      rw [hsuc, hρ]; simp
    rw [e1]
    exact IEnds.skip ⟨rfl, rfl⟩
  · rintro σ' r' ⟨rfl, rfl⟩
    simp only [wbD1Fr]
    d0set (((qv+1 : ℕ)) : ℤ)
    refine IEnds.d0iteThen (T₁ := 30) (Q₁ := fun σ' r'' => σ' = ⟨frame (wbD1Fr st n k W t rem cap off rl rbase mul dg out N jx x15
      sp ls tot bad (s0 : ℕ) x21 (((s0+(i+1)) % k : ℕ) : ℤ)
      (wbD1Cnt k (wbD1Rho rr lo j off rl) s0 (i+1) : ℕ) ((lo (qv+off)+wbDig rr j (qv+off) : ℕ) : ℤ)
      ((wbDig rr j (qv+off) : ℕ) : ℤ) ptr), μ⟩ ∧ r'' = r')
      (by simp [Cond.Safe, Expr.Safe, frame]) ⟨trivial, trivial⟩ ?_ ?_ (by simp [Cond.cost, Expr.cost]) ?_ (by simp [Expr.cost])
    · intro h1
      have hq : qv+1 = k := by simp [Cond.Holds, Expr.val, frame] at h1; exact_mod_cast h1
      have hw0 : (s0+(i+1)) % k = 0 := by rw [hsi, ← hwrap]; simp [hq]
      d0set (0 : ℤ)
      rw [hw0]
      exact IEnds.skip ⟨rfl, rfl⟩
    · intro h1
      have hq : ¬ qv+1 = k := by
        intro h; apply h1; simp [Cond.Holds, Expr.val, frame]; exact_mod_cast h
      have hw0 : (s0+(i+1)) % k = qv+1 := by rw [hsi, ← hwrap]; simp [hq]
      rw [hw0]
      exact IEnds.skip ⟨rfl, rfl⟩
    · rintro σ'' r'' ⟨rfl, rfl⟩
      exact IEnds.skip ⟨rfl, rfl, _, _, rfl⟩

set_option maxHeartbeats 8000000 in
theorem wbD1_inner_iends {μ : ℕ → ℤ} {r : Set ℤ} {st n k W t rem cap off rl rbase mul dg out : ℕ}
    {rr lo ω : ℕ → ℕ} {N jx x15 sp ls tot bad x21 cn a24 a25 ptr : ℤ} {j s0 : ℕ}
    (hT : WBD1Tab μ r st n rr lo ω)
    (hD : ∀ p < n, μ (dg+p) = wbDig rr j p ∧ ((dg+p : ℕ) : ℤ) ∈ r) (hWk : W ≤ k) (hk1 : 1 ≤ k)
    (hs0 : s0 < k) (hok : off+k ≤ n) (hdg : st+16*n ≤ dg) (hsp : dg+n ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw16 : (16 : ℤ) ≤ lim.word) (hrl : (rl : ℤ) ≤ lim.word)
    (hk : (k : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for 21 (v 3) wbD1Inner) ⟨frame (wbD1Fr st n k W t rem cap off rl rbase mul dg out N jx x15
        sp ls tot bad (s0 : ℕ) x21 (s0 : ℕ) 0 a24 a25 ptr), μ⟩ r (130*W+20)
      fun σ' r' => r' = r ∧ σ'.mem = μ ∧ ∃ y21 q b24 b25 : ℤ, σ'.loc = frame (wbD1Fr st n k W t rem cap off rl rbase
        mul dg out N jx x15 sp ls tot bad (s0 : ℕ) y21 q (wbWinCnt k W (wbD1Rho rr lo j off rl) s0 : ℕ) b24 b25 ptr) := by
  have hWw : (W : ℤ) ≤ lim.word := by have : (W : ℤ) ≤ k := by exact_mod_cast hWk
                                      omega
  refine IEnds.for (fun i σ' r' => (∃ y21 b24 b25 : ℤ, σ'.loc = frame (wbD1Fr st n k W t rem cap off rl rbase
        mul dg out N jx x15 sp ls tot bad (s0 : ℕ) y21 (((s0+i) % k : ℕ) : ℤ)
        (wbD1Cnt k (wbD1Rho rr lo j off rl) s0 i : ℕ) b24 b25 ptr)) ∧ r' = r ∧ σ'.mem = μ) W 120 ?_ ?_ ?_ ?_ hWw
    (by simp [Expr.cost]; omega)
  · refine ⟨⟨0, a24, a25, ?_⟩, rfl, rfl⟩
    simp [wbD1Fr, wbD1Cnt, update_frame_setLocal, Nat.mod_eq_of_lt hs0]
  · rintro i σ' r' hi hc ⟨⟨y21, b24, b25, hloc⟩, hr, hm⟩
    obtain ⟨loc, mem⟩ := σ'
    simp only at hloc hm hc
    subst hloc hm hr
    simp [frame, wbD1Fr] at hc
    subst hc
    refine (wbD1_inner_round (lim := lim) (P := P) (d := d) hT hD hi hWk hk1 hok hdg hsp hsw hw16 hrl hk).mono le_rfl ?_
    rintro σ'' r'' ⟨rfl, hm2, z24, z25, hl2⟩
    refine ⟨?_, ⟨((i+1 : ℕ) : ℤ), z24, z25, ?_⟩, rfl, hm2⟩
    · rw [hl2]; simp [wbD1Fr, frame]
    · show Function.update _ 21 _ = _
      rw [hl2, update_frame_setLocal]
      simp [wbD1Fr]
  · intro σ' r' _ h
    obtain ⟨⟨y21, b24, b25, hl⟩, hr, hm⟩ := h
    exact ⟨hr, hm, y21, _, b24, b25, hl⟩
  · rintro i σ' r' hi hc ⟨⟨y21, b24, b25, hl⟩, -, -⟩
    exact ⟨trivial, by simp [Expr.val, hl, wbD1Fr, frame], trivial⟩

/-- The window violation step on the flag. -/
def wbD1BadStep (t cap s0 c : ℕ) (bad : ℤ) : ℤ :=
  if (s0 < t ∧ c ≤ cap) ∨ (¬ s0 < t ∧ cap < c) then 1 else bad

set_option maxHeartbeats 8000000 in
theorem wbD1_win_round {μ : ℕ → ℤ} {r : Set ℤ} {st n k W t rem cap off rl rbase mul dg out : ℕ}
    {rr lo ω : ℕ → ℕ} {N jx x15 sp ls tot bad x21 q cn a24 a25 ptr : ℤ} {j s0 : ℕ}
    (hT : WBD1Tab μ r st n rr lo ω)
    (hD : ∀ p < n, μ (dg+p) = wbDig rr j p ∧ ((dg+p : ℕ) : ℤ) ∈ r) (hWk : W ≤ k) (hk1 : 1 ≤ k)
    (hs0 : s0 < k) (hok : off+k ≤ n) (hdg : st+16*n ≤ dg) (hsp : dg+n ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw16 : (16 : ℤ) ≤ lim.word) (hrl : (rl : ℤ) ≤ lim.word)
    (hk : (k : ℤ) ≤ lim.word) :
    IEnds lim P d wbD1Win ⟨frame (wbD1Fr st n k W t rem cap off rl rbase mul dg out N jx x15
        sp ls tot bad (s0 : ℕ) x21 q cn a24 a25 ptr), μ⟩ r (130*W+80)
      fun σ' r' => r' = r ∧ σ'.mem = μ ∧ ∃ y21 q' c' b24 b25 : ℤ, σ'.loc = frame (wbD1Fr st n k W t rem cap off rl rbase
        mul dg out N jx x15 sp ls tot (wbD1BadStep t cap s0 (wbWinCnt k W (wbD1Rho rr lo j off rl) s0) bad) (s0 : ℕ)
        y21 q' c' b24 b25 ptr) := by
  have hz1 : (1 : ℤ) ≤ lim.word := by omega
  unfold wbD1Win wbD1Fr
  d0set (0 : ℤ)
  d0set ((s0 : ℕ) : ℤ)
  refine IEnds.seq (130*W+20) (wbD1_inner_iends (lim := lim) (P := P) (d := d) (cn := 0) hT hD hWk hk1 hs0 hok hdg hsp hsw hw16 hrl hk) ?_
    (by simp [Expr.cost] <;> omega)
  rintro σ' r' ⟨rfl, hm, y21, q', b24, b25, hl⟩
  obtain ⟨loc, m'⟩ := σ'
  change m' = μ at hm
  subst hl hm
  have hcw : ((wbWinCnt k W (wbD1Rho rr lo j off rl) s0 : ℕ) : ℤ) ≤ lim.word := by
    have : wbWinCnt k W (wbD1Rho rr lo j off rl) s0 ≤ W := by
      unfold wbWinCnt
      calc _ ≤ ∑ q ∈ range W, 1 := Finset.sum_le_sum (fun _ _ => by split <;> simp)
        _ = W := by simp
    have h2 : ((wbWinCnt k W (wbD1Rho rr lo j off rl) s0 : ℕ) : ℤ) ≤ k := by exact_mod_cast (by omega)
    omega
  refine IEnds.d0iteThen (T₁ := 40) (Q₁ := fun σ' r2 => σ' = ⟨frame [(st : ℤ), n, k, W, t, rem, cap, off, rl, rbase, mul, dg, out,
      N, jx, x15, sp, ls, tot, wbD1BadStep t cap s0 (wbWinCnt k W (wbD1Rho rr lo j off rl) s0) bad, (s0 : ℕ), y21, q',
      ((wbWinCnt k W (wbD1Rho rr lo j off rl) s0 : ℕ) : ℤ), b24, b25, ptr], m'⟩ ∧ r2 = r')
    (by simp [Cond.Safe, Expr.Safe, frame]) ⟨trivial, trivial⟩ ?_ ?_ (by simp [Cond.cost, Expr.cost]) ?_ (by simp [Expr.cost])
  · intro h1
    have hlt : s0 < t := by simp [Cond.Holds, Expr.val, frame, wbD1Fr] at h1; exact_mod_cast h1
    refine IEnds.ite (by simp [Cond.Safe, Expr.Safe, frame, wbD1Fr]) ⟨trivial, trivial⟩ ?_ ?_ (by simp [Cond.cost, Expr.cost])
    · intro h2
      have h2' : cap < wbWinCnt k W (wbD1Rho rr lo j off rl) s0 := by
        simp [Cond.Holds, Expr.val, frame, wbD1Fr] at h2; exact_mod_cast h2
      have : wbD1BadStep t cap s0 (wbWinCnt k W (wbD1Rho rr lo j off rl) s0) bad = bad := by
        simp [wbD1BadStep, hlt]; omega
      rw [this]
      exact IEnds.skip ⟨rfl, rfl⟩
    · intro h2
      have h2' : ¬ cap < wbWinCnt k W (wbD1Rho rr lo j off rl) s0 := by
        intro h; apply h2; simp [Cond.Holds, Expr.val, frame, wbD1Fr]; exact_mod_cast h
      have : wbD1BadStep t cap s0 (wbWinCnt k W (wbD1Rho rr lo j off rl) s0) bad = 1 := by
        simp [wbD1BadStep, hlt]; omega
      rw [this]
      simp only [wbD1Fr]
      d0set (1 : ℤ)
      exact IEnds.skip ⟨rfl, rfl⟩
  · intro h1
    have hlt : ¬ s0 < t := by
      intro h; apply h1; simp [Cond.Holds, Expr.val, frame, wbD1Fr]; exact_mod_cast h
    refine IEnds.ite (by simp [Cond.Safe, Expr.Safe, frame, wbD1Fr]) ⟨trivial, trivial⟩ ?_ ?_ (by simp [Cond.cost, Expr.cost])
    · intro h2
      have h2' : cap < wbWinCnt k W (wbD1Rho rr lo j off rl) s0 := by
        simp [Cond.Holds, Expr.val, frame, wbD1Fr] at h2; exact_mod_cast h2
      have : wbD1BadStep t cap s0 (wbWinCnt k W (wbD1Rho rr lo j off rl) s0) bad = 1 := by
        simp [wbD1BadStep, hlt]; omega
      rw [this]
      simp only [wbD1Fr]
      d0set (1 : ℤ)
      exact IEnds.skip ⟨rfl, rfl⟩
    · intro h2
      have h2' : ¬ cap < wbWinCnt k W (wbD1Rho rr lo j off rl) s0 := by
        intro h; apply h2; simp [Cond.Holds, Expr.val, frame, wbD1Fr]; exact_mod_cast h
      have : wbD1BadStep t cap s0 (wbWinCnt k W (wbD1Rho rr lo j off rl) s0) bad = bad := by
        simp [wbD1BadStep, hlt]; omega
      rw [this]
      exact IEnds.skip ⟨rfl, rfl⟩
  · rintro σ' r'' ⟨hs, hr⟩
    subst hs
    exact IEnds.skip ⟨hr, rfl, _, _, _, _, _, rfl⟩

end

/-- The flag after the starts `< i`. -/
def wbD1BadSeq (cnt : ℕ → ℕ) (t cap : ℕ) (bad0 : ℤ) : ℕ → ℤ
  | 0 => bad0
  | i+1 => wbD1BadStep t cap i (cnt i) (wbD1BadSeq cnt t cap bad0 i)


theorem wbD1_badseq_iff (k t cap : ℕ) (cnt : ℕ → ℕ) {bad0 : ℤ} (h : bad0 = 0 ∨ bad0 = 1) (i : ℕ) :
    wbD1BadSeq cnt t cap bad0 i = 0 ↔ bad0 = 0 ∧ ¬ wbD1Viol k t cap cnt i := by
  induction i with
  | zero => simp [wbD1BadSeq, wbD1Viol]
  | succ i ih =>
    rw [wbD1_viol_succ]
    unfold wbD1BadSeq wbD1BadStep
    split
    · rename_i hc
      constructor
      · intro h; norm_num at h
      · rintro ⟨-, h⟩; exact absurd (Or.inr hc) h
    · rename_i hc
      rw [ih]
      constructor
      · rintro ⟨h0, h1⟩
        refine ⟨h0, ?_⟩
        rintro (hv | hv)
        · exact h1 hv
        · exact hc hv
      · rintro ⟨h0, h1⟩
        exact ⟨h0, fun hv => h1 (Or.inl hv)⟩

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
theorem wbD1_win_iends {μ : ℕ → ℤ} {r : Set ℤ} {st n k W t rem cap off rl rbase mul dg out : ℕ}
    {rr lo ω : ℕ → ℕ} {N jx x15 sp ls tot x20 x21 q cn a24 a25 ptr : ℤ} {j : ℕ} {bad0 : ℤ}
    (hT : WBD1Tab μ r st n rr lo ω)
    (hD : ∀ p < n, μ (dg+p) = wbDig rr j p ∧ ((dg+p : ℕ) : ℤ) ∈ r) (hWk : W ≤ k) (hk1 : 1 ≤ k)
    (ht : t < k) (hok : off+k ≤ n) (hdg : st+16*n ≤ dg) (hsp : dg+n ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw16 : (16 : ℤ) ≤ lim.word) (hrl : (rl : ℤ) ≤ lim.word)
    (hk : (k : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for 20 (v 4 +' Light.k 1) wbD1Win) ⟨frame (wbD1Fr st n k W t rem cap off rl rbase mul dg out N jx x15
        sp ls tot bad0 x20 x21 q cn a24 a25 ptr), μ⟩ r (150*((t+1)*(W+1))+20)
      fun σ' r' => r' = r ∧ σ'.mem = μ ∧ ∃ y20 y21 q' c' b24 b25 : ℤ, σ'.loc = frame (wbD1Fr st n k W t rem cap off rl rbase
        mul dg out N jx x15 sp ls tot
        (wbD1BadSeq (fun s => wbWinCnt k W (wbD1Rho rr lo j off rl) s) t cap bad0 (t+1))
        y20 y21 q' c' b24 b25 ptr) := by
  have htw : ((t+1 : ℕ) : ℤ) ≤ lim.word := by
    have : ((t+1 : ℕ) : ℤ) ≤ k := by exact_mod_cast ht
    omega
  refine IEnds.for (fun i σ' r' => (∃ y20 y21 q' c' b24 b25 : ℤ, σ'.loc = frame (wbD1Fr st n k W t rem cap off rl rbase
        mul dg out N jx x15 sp ls tot
        (wbD1BadSeq (fun s => wbWinCnt k W (wbD1Rho rr lo j off rl) s) t cap bad0 i)
        y20 y21 q' c' b24 b25 ptr)) ∧ r' = r ∧ σ'.mem = μ) (t+1) (130*W+80) ?_ ?_ ?_ ?_ htw
    (by simp [Expr.cost]; nlinarith)
  · refine ⟨⟨0, x21, q, cn, a24, a25, ?_⟩, rfl, rfl⟩
    simp [wbD1Fr, wbD1BadSeq, update_frame_setLocal]
  · rintro i σ' r' hi hc ⟨⟨y20, y21, q', c', b24, b25, hloc⟩, hr, hm⟩
    obtain ⟨loc, mem⟩ := σ'
    simp only at hloc hm hc
    subst hloc hm hr
    simp [frame, wbD1Fr] at hc
    subst hc
    refine (wbD1_win_round (lim := lim) (P := P) (d := d) (s0 := i) hT hD hWk hk1 (by omega) hok hdg hsp hsw hw16 hrl hk).mono (by omega) ?_
    rintro σ'' r'' ⟨rfl, hm2, z20, z21, z22, z23, z24, hl2⟩
    refine ⟨?_, ⟨((i+1 : ℕ) : ℤ), z20, z21, z22, z23, z24, ?_⟩, rfl, hm2⟩
    · rw [hl2]; simp [wbD1Fr, frame]
    · show Function.update _ 20 _ = _
      rw [hl2, update_frame_setLocal]
      simp [wbD1Fr, wbD1BadSeq]
  · intro σ' r' _ h
    obtain ⟨⟨y20, y21, q', c', b24, b25, hl⟩, hr, hm⟩ := h
    exact ⟨hr, hm, y20, y21, q', c', b24, b25, hl⟩
  · rintro i σ' r' hi hc ⟨⟨y20, y21, q', c', b24, b25, hl⟩, -, -⟩
    have htw' : (t : ℤ) + 1 ≤ lim.word := by push_cast at htw; exact htw
    have hz1 : (1 : ℤ) ≤ lim.word := by omega
    refine ⟨?_, ?_, by simp [OracleNativeExpressionReads]⟩
    · simp [Expr.Safe, hl, wbD1Fr, frame, abs_le]
      omega
    · simp [Expr.val, hl, wbD1Fr, frame]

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
# L2 writer, outer tables, D1: the size and the digit reset
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam Finset

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
theorem wbD1_prod_iends {μ : ℕ → ℤ} {r : Set ℤ} {st n k W t rem cap off rl rbase mul dg out : ℕ}
    {rr lo ω : ℕ → ℕ} {jx x15 ls tot bad x20 x21 q cn a24 a25 ptr x16 : ℤ}
    (hT : WBD1Tab μ r st n rr lo ω) (hdg : st+16*n ≤ dg) (hsp : dg+n ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hNw : ((wbPre rr n : ℕ) : ℤ) ≤ lim.word) (hw16 : (16 : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for 15 (v 1) wbD1Prod) ⟨frame (wbD1Fr st n k W t rem cap off rl rbase mul dg out 1 jx x15
        st ls tot bad x20 x21 q cn a24 a25 ptr), μ⟩ r (40*n+20)
      fun σ' r' => r' = r ∧ σ'.mem = μ ∧ ∃ y15 b24 : ℤ, σ'.loc = frame (wbD1Fr st n k W t rem cap off rl rbase mul dg out
        (wbPre rr n : ℕ) jx y15 ((st+16*n : ℕ) : ℤ) ls tot bad x20 x21 q cn b24 a25 ptr) := by
  have hnw : (n : ℤ) ≤ lim.word := by
    have : (n : ℤ) ≤ lim.space := by exact_mod_cast (show n ≤ lim.space by omega)
    omega
  have hpos : ∀ q < n, 1 ≤ rr q := fun q hq => (hT q hq).2.2.2.2.2.2.1
  refine IEnds.for (fun j σ' r' => (∃ y15 b24 : ℤ, σ'.loc = frame (wbD1Fr st n k W t rem cap off rl rbase mul dg out
        (wbPre rr j : ℕ) jx y15 ((st+16*j : ℕ) : ℤ) ls tot bad x20 x21 q cn b24 a25 ptr)) ∧ r' = r ∧ σ'.mem = μ)
      n 13 ?_ ?_ ?_ ?_ hnw (by simp [Expr.cost]; omega)
  · refine ⟨⟨0, a24, ?_⟩, rfl, rfl⟩
    simp [wbD1Fr, wbPre, update_frame_setLocal]
  · rintro j σ' r' hj hc ⟨⟨y15, b24, hloc⟩, hr, hm⟩
    obtain ⟨loc, mem⟩ := σ'
    simp only at hloc hm hc
    subst hloc hm hr
    simp [frame, wbD1Fr] at hc
    subst hc
    obtain ⟨t0, t3, t4, l0, l3, l4, hr1, hr4, hlo⟩ := hT j hj
    have hN1 : wbPre rr (j+1) ≤ wbPre rr n := wbD3_pre_mono rr hpos (by omega)
    have hN4 : (wbPre rr (j+1) : ℤ) = (wbPre rr j : ℤ) * (rr j : ℤ) := by rw [wbD0_pre_succ]; push_cast; ring
    have hN2 : (wbPre rr j : ℤ) * (rr j : ℤ) ≤ lim.word := by
      have : ((wbPre rr (j+1) : ℕ) : ℤ) ≤ ((wbPre rr n : ℕ) : ℤ) := by exact_mod_cast hN1
      omega
    have hN3 : 0 ≤ (wbPre rr j : ℤ) * (rr j : ℤ) := by positivity
    have hspj : ((st+16*j+16 : ℕ) : ℤ) ≤ lim.word := by
      have : ((st+16*j+16 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show st+16*j+16 ≤ lim.space by omega)
      omega
    unfold wbD1Prod wbD1Fr
    refine IEnds.d3ldThen (A := st+16*j) (x := 24) (c := 0) _ (by simp) (by omega) hsw (by simpa using l0) (by simpa using t0) (by norm_num) ?_
    simp only [setLocal]
    d0set (((wbPre rr (j+1) : ℕ)) : ℤ)
    d0set (((st+16*(j+1) : ℕ)) : ℤ)
    refine IEnds.skip ⟨?_, ⟨((j+1 : ℕ) : ℤ), ((rr j : ℕ) : ℤ), ?_⟩, rfl, rfl⟩
    · simpa using hc
    · show Function.update _ 15 _ = _
      rw [update_frame_setLocal]
      simp [wbD1Fr]
  · intro σ' r' _ h
    obtain ⟨⟨y15, b24, hl⟩, hr, hm⟩ := h
    exact ⟨hr, hm, y15, b24, hl⟩
  · rintro j σ' r' hj hc ⟨⟨y15, b24, hl⟩, -, -⟩
    exact ⟨trivial, by simp [Expr.val, hl, wbD1Fr, frame], trivial⟩

set_option maxHeartbeats 8000000 in
theorem wbD1_zero_iends {μ : ℕ → ℤ} {r : Set ℤ} {st n k W t rem cap off rl rbase mul dg out : ℕ}
    {N jx x15 sp ls tot bad x20 x21 q cn a24 a25 ptr : ℤ} (hsp : dg+n ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw16 : (16 : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for 15 (v 1) wbD1Zero) ⟨frame (wbD1Fr st n k W t rem cap off rl rbase mul dg out N jx x15
        sp ls tot bad x20 x21 q cn a24 a25 ptr), μ⟩ r (40*n+20)
      fun σ' r' => (∃ y15 : ℤ, σ'.loc = frame (wbD1Fr st n k W t rem cap off rl rbase mul dg out N jx y15
        sp ls tot bad x20 x21 q cn a24 a25 ptr)) ∧ WrR dg (fun _ => 0) 0 n μ σ'.mem r r' := by
  have hnw : (n : ℤ) ≤ lim.word := by
    have : (n : ℤ) ≤ lim.space := by exact_mod_cast (show n ≤ lim.space by omega)
    omega
  refine IEnds.for (fun j σ' r' => (∃ y15 : ℤ, σ'.loc = frame (wbD1Fr st n k W t rem cap off rl rbase mul dg out N jx y15
        sp ls tot bad x20 x21 q cn a24 a25 ptr)) ∧ WrR dg (fun _ => 0) 0 j μ σ'.mem r r') n 13 ?_ ?_ ?_ ?_ hnw
    (by simp [Expr.cost]; omega)
  · refine ⟨⟨0, ?_⟩, WrR.zero⟩
    simp [wbD1Fr, update_frame_setLocal]
  · rintro j σ' r' hj hc ⟨⟨y15, hloc⟩, hW⟩
    obtain ⟨loc, mem⟩ := σ'
    simp only at hloc hc
    subst hloc
    simp [frame, wbD1Fr] at hc
    subst hc
    unfold wbD1Zero wbD1Fr
    have hdj : ((dg+j : ℕ) : ℤ) ≤ lim.word := by
      have : ((dg+j : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show dg+j ≤ lim.space by omega)
      omega
    d0store (dg+j) (0 : ℤ)
    refine IEnds.skip ⟨rfl, ⟨j+1, ?_⟩, ?_⟩
    · show Function.update _ 15 _ = _
      rw [update_frame_setLocal]
      simp [wbD1Fr]
    · exact wbD3_wr_step 0 rfl hW
  · intro σ' r' _ h
    exact h
  · rintro j σ' r' hj hc ⟨⟨y15, hl⟩, -⟩
    exact ⟨trivial, by simp [Expr.val, hl, wbD1Fr, frame], trivial⟩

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
# L2 writer, outer tables, D1: the odometer step
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam Finset

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
theorem wbD1_carry_round {μ : ℕ → ℤ} {r : Set ℤ} {st n k W t rem cap off rl rbase mul dg out : ℕ}
    {rr lo ω : ℕ → ℕ} {N jx ls bad x20 x21 q cn ptr : ℤ} {j c D : ℕ}
    (hT : WBD1Tab μ r st n rr lo ω) (hj : j < n)
    (hD : μ (dg+j) = (D : ℕ) ∧ ((dg+j : ℕ) : ℤ) ∈ r) (hDl : D < rr j) (hc : c = 0 ∨ c = 1)
    (hdg : st+16*n ≤ dg) (hsp : dg+n ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hw16 : (16 : ℤ) ≤ lim.word) (a24 a25 : ℤ) :
    IEnds lim P d wbD1Carry ⟨frame (wbD1Fr st n k W t rem cap off rl rbase mul dg out N jx j
        ((st+16*j : ℕ) : ℤ) ls c bad x20 x21 q cn a24 a25 ptr), μ⟩ r 120
      fun σ' r' => r' = r ∧ σ'.mem = Function.update μ (dg+j) (wbD3Nd c D (rr j)) ∧
        ∃ b24 b25 : ℤ, σ'.loc = frame (wbD1Fr st n k W t rem cap off rl rbase mul dg out N jx j
          ((st+16*(j+1) : ℕ) : ℤ) ls (wbD3Nc c D (rr j) : ℕ) bad x20 x21 q cn b24 b25 ptr) := by
  obtain ⟨t0, t3, t4, l0, l3, l4, hr1, hr4, hlo⟩ := hT j hj
  have hz1 : (1 : ℤ) ≤ lim.word := by omega
  have hspj : ((st+16*j+16 : ℕ) : ℤ) ≤ lim.word := by
    have : ((st+16*j+16 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show st+16*j+16 ≤ lim.space by omega)
    omega
  have hD1 : ((D : ℤ) + 1) ≤ lim.word := by
    have : (D : ℤ) + 1 ≤ 4 := by omega
    omega
  have hdj : ((dg+j : ℕ) : ℤ) ≤ lim.word := by
    have : ((dg+j : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show dg+j ≤ lim.space by omega)
    omega
  have hrd : (dg + j : ℕ) < lim.space := by omega
  unfold wbD1Carry wbD1Fr
  refine IEnds.d0iteThen (T₁ := 100) (Q₁ := fun σ' r' => r' = r ∧
      σ'.mem = Function.update μ (dg+j) (wbD3Nd c D (rr j)) ∧
      ∃ b24 b25 : ℤ, σ'.loc = frame [(st : ℤ), n, k, W, t, rem, cap, off, rl, rbase, mul, dg, out, N, jx, (j : ℤ),
        ((st+16*j : ℕ) : ℤ), ls, (wbD3Nc c D (rr j) : ℕ), bad, x20, x21, q, cn, b24, b25, ptr])
    ⟨by simp [Cond.Safe, Expr.Safe, frame], hz1⟩ ⟨trivial, trivial⟩ ?_ ?_ (by simp [Cond.cost, Expr.cost]) ?_ (by simp [Expr.cost])
  · intro h1
    have hc1 : c = 1 := by
      simp [Cond.Holds, Expr.val, frame] at h1
      exact_mod_cast h1
    subst hc1
    refine IEnds.d3ld2Then (A := dg) (B := j) (x := 24) _ (by simp) (by simp) (by omega) hsw hD.2 hD.1 (by norm_num) ?_
    simp only [setLocal]
    d0set (((D+1 : ℕ)) : ℤ)
    refine IEnds.d3ldThen (A := st+16*j) (x := 25) (c := 0) _ (by simp) (by omega) hsw (by simpa using l0) (by simpa using t0) (by norm_num) ?_
    simp only [setLocal]
    refine IEnds.ite (by simp [Cond.Safe, Expr.Safe, frame]) ⟨trivial, trivial⟩ ?_ ?_ (by simp [Cond.cost, Expr.cost])
    · intro h2
      have h2' : D+1 = rr j := by simp [Cond.Holds, Expr.val, frame] at h2; exact_mod_cast h2
      refine IEnds.storeToThen (dg+j) 0 ⟨⟨(by d0safe), (by d0val)⟩, ⟨(by d0safe), (by d0val)⟩, hrd⟩ (by d0reads) (by d0reads) (by simp [Expr.cost]) ?_
      rw [Set.insert_eq_of_mem (by exact_mod_cast hD.2)]
      refine IEnds.skip ⟨rfl, ?_, ((D+1 : ℕ) : ℤ), ((rr j : ℕ) : ℤ), by simp [wbD3Nc, h2']⟩
      simp [wbD3Nd, h2']
    · intro h2
      have h2' : ¬ D+1 = rr j := by
        intro h; apply h2; simp [Cond.Holds, Expr.val, frame]; exact_mod_cast h
      refine IEnds.storeToThen (dg+j) ((D+1 : ℕ) : ℤ) ⟨⟨(by d0safe), (by d0val)⟩, ⟨(by d0safe), (by d0val)⟩, hrd⟩ (by d0reads) (by d0reads) (by simp [Expr.cost]) ?_
      rw [Set.insert_eq_of_mem (by exact_mod_cast hD.2)]
      d0set (0 : ℤ)
      refine IEnds.skip ⟨rfl, ?_, ((D+1 : ℕ) : ℤ), ((rr j : ℕ) : ℤ), by simp [wbD3Nc, h2']⟩
      simp [wbD3Nd, h2']
  · intro h1
    have hc0 : c = 0 := by
      rcases hc with h | h
      · exact h
      · exfalso; apply h1; simp [Cond.Holds, Expr.val, frame, h]
    subst hc0
    refine IEnds.skip ⟨rfl, ?_, a24, a25, by simp [wbD3Nc]⟩
    simp only [wbD3Nd]
    simp only [if_neg (by omega : ¬ (0 = 1))]
    rw [← hD.1]; simp
  · rintro σ' r' ⟨rfl, hm, z24, z25, hl⟩
    obtain ⟨loc, m'⟩ := σ'
    simp only at hl hm
    subst hl hm
    d0set (((st+16*(j+1) : ℕ)) : ℤ)
    refine IEnds.skip ⟨rfl, rfl, z24, z25, ?_⟩
    simp

theorem wbD1_tab_of_eq {μ μ' : ℕ → ℤ} {r r' : Set ℤ} {st n dg : ℕ} {rr lo ω : ℕ → ℕ}
    (hT : WBD1Tab μ r st n rr lo ω) (hdg : st+16*n ≤ dg) (hr : r ⊆ r')
    (h : ∀ z, st ≤ z → z < dg → μ' z = μ z) : WBD1Tab μ' r' st n rr lo ω := by
  intro p hp
  obtain ⟨a, b, c, d, f, g, h1, h2, h3⟩ := hT p hp
  refine ⟨?_, ?_, ?_, hr d, hr f, hr g, h1, h2, h3⟩
  · rw [h _ (by omega) (by omega)]; exact a
  · rw [h _ (by omega) (by omega)]; exact b
  · rw [h _ (by omega) (by omega)]; exact c

set_option maxHeartbeats 8000000 in
theorem wbD1_carry_iends {μ : ℕ → ℤ} {r : Set ℤ} {st n k W t rem cap off rl rbase mul dg out : ℕ}
    {rr lo ω : ℕ → ℕ} {N jx x15 ls bad x20 x21 q cn a24 a25 ptr : ℤ} {j : ℕ}
    (hT : WBD1Tab μ r st n rr lo ω)
    (hD : ∀ p < n, μ (dg+p) = wbDig rr j p ∧ ((dg+p : ℕ) : ℤ) ∈ r) (hdg : st+16*n ≤ dg)
    (hsp : dg+n ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hw16 : (16 : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for 15 (v 1) wbD1Carry) ⟨frame (wbD1Fr st n k W t rem cap off rl rbase mul dg out N jx x15
        st ls 1 bad x20 x21 q cn a24 a25 ptr), μ⟩ r (130*n+20)
      fun σ' r' => r' = r ∧ (∀ z, ¬ (dg ≤ z ∧ z < dg+n) → σ'.mem z = μ z) ∧
        (∀ p < n, σ'.mem (dg+p) = wbDig rr (j+1) p) ∧
        ∃ y15 c' b24 b25 : ℤ, σ'.loc = frame (wbD1Fr st n k W t rem cap off rl rbase mul dg out N jx y15
          ((st+16*n : ℕ) : ℤ) ls c' bad x20 x21 q cn b24 b25 ptr) := by
  have hnw : (n : ℤ) ≤ lim.word := by
    have : (n : ℤ) ≤ lim.space := by exact_mod_cast (show n ≤ lim.space by omega)
    omega
  have hpos : ∀ q < n, 1 ≤ rr q := fun q hq => (hT q hq).2.2.2.2.2.2.1
  refine IEnds.for (fun i σ' r' => (∃ y15 b24 b25 : ℤ, σ'.loc = frame (wbD1Fr st n k W t rem cap off rl rbase mul dg out
        N jx y15 ((st+16*i : ℕ) : ℤ) ls ((wbD3Cin rr j i : ℕ) : ℤ) bad x20 x21 q cn b24 b25 ptr)) ∧ r' = r ∧
        (∀ z, ¬ (dg ≤ z ∧ z < dg+n) → σ'.mem z = μ z) ∧
        (∀ p < n, σ'.mem (dg+p) = if p < i then (wbDig rr (j+1) p : ℤ) else (wbDig rr j p : ℤ))) n 120 ?_ ?_ ?_ ?_ hnw
    (by simp [Expr.cost]; omega)
  · refine ⟨⟨0, a24, a25, ?_⟩, rfl, fun z _ => rfl, fun p hp => by simpa using (hD p hp).1⟩
    simp [wbD1Fr, wbD3_cin_zero, update_frame_setLocal]
  · rintro i σ' r' hi hc ⟨⟨y15, b24, b25, hloc⟩, hr, hout, hdig⟩
    obtain ⟨loc, mem'⟩ := σ'
    simp only at hloc hout hdig hc
    subst hloc hr
    simp [frame, wbD1Fr] at hc
    subst hc
    have hT' : WBD1Tab mem' r' st n rr lo ω :=
      wbD1_tab_of_eq hT hdg subset_rfl (fun z h1 h2 => by rw [hout z (by omega)])
    have hDj : mem' (dg+i) = (wbDig rr j i : ℕ) ∧ ((dg+i : ℕ) : ℤ) ∈ r' := by
      refine ⟨?_, (hD i hi).2⟩
      have := hdig i hi
      simpa using this
    have hR := wbD1_carry_round (lim := lim) (P := P) (d := d) (N := N) (jx := jx) (ls := ls) (bad := bad)
      (x20 := x20) (x21 := x21) (q := q) (cn := cn) (ptr := ptr) (j := i) (c := wbD3Cin rr j i) (k := k) (W := W) (t := t) (rem := rem) (cap := cap) (off := off) (rl := rl) (rbase := rbase) (mul := mul) (out := out)
      hT' hi hDj (wbD3_dig_lt rr j i (hpos i hi)) (wbD3_cin_le rr j i) hdg hsp hsw hw16 b24 b25
    have hodo := wbD3_odo (e := rr) (u := j) (p := i) (fun q hq => hpos q (by omega)) (hpos i hi)
    refine hR.mono (by omega) ?_
    rintro σ'' r'' ⟨rfl, hm2, z24, z25, hl2⟩
    refine ⟨?_, ⟨((i+1 : ℕ) : ℤ), z24, z25, ?_⟩, rfl, ?_, ?_⟩
    · rw [hl2]; simp [wbD1Fr, frame]
    · show Function.update _ 15 _ = _
      rw [hl2, update_frame_setLocal]
      simp [wbD1Fr, hodo.2]
    · intro z hz
      rw [hm2, Function.update_of_ne (by omega)]
      exact hout z hz
    · intro p hp
      rw [hm2]
      by_cases hpj : p = i
      · subst hpj
        simp [hodo.1]
      · rw [Function.update_of_ne (by omega), hdig p hp]
        have : (p < i+1) ↔ p < i := by omega
        simp [this]
  · intro σ' r' _ h
    obtain ⟨⟨y15, b24, b25, hl⟩, hr, hm, hdg'⟩ := h
    refine ⟨hr, hm, fun p hp => ?_, y15, _, b24, b25, hl⟩
    simpa [hp] using hdg' p hp
  · rintro i σ' r' hi hc ⟨⟨y15, b24, b25, hl⟩, -⟩
    exact ⟨trivial, by simp [Expr.val, hl, wbD1Fr, frame], trivial⟩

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
# L2 writer, outer tables, D1: one outer round
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam Finset

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 16000000 in
theorem wbD1_body_iends {μ : ℕ → ℤ} {r : Set ℤ} {st n k W t rem cap off rl rbase mul dg out : ℕ}
    {rr lo ω : ℕ → ℕ} {N a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 : ℤ} {j : ℕ}
    (hT : WBD1Tab μ r st n rr lo ω)
    (hD : ∀ p < n, μ (dg+p) = wbDig rr j p ∧ ((dg+p : ℕ) : ℤ) ∈ r)
    (hk1 : 1 ≤ k) (hWk : W ≤ k) (ht : t < k) (hok : off+k ≤ n) (hcap : cap = rem*W/k)
    (hmul : 1 ≤ mul) (hdg : st+16*n ≤ dg) (hsp : dg+n ≤ lim.space) (hdo : dg+n ≤ out)
    (hoj : out+j < lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw16 : (16 : ℤ) ≤ lim.word) (hrl : (rl : ℤ) ≤ lim.word)
    (hk : (k : ℤ) ≤ lim.word)
    (hroot : ((rbase+wbLsum n rr lo ω j*mul : ℕ) : ℤ) ∈ r ∧ rbase+wbLsum n rr lo ω j*mul < dg) :
    IEnds lim P d wbD1Body ⟨frame (wbD1Fr st n k W t rem cap off rl rbase mul dg out N j a15 a16 a17 a18 a19 a20 a21
        a22 a23 a24 a25 a26), μ⟩ r (500*((n+1)*(W+1)))
      fun σ' r' => r' = insert ((out+j : ℕ) : ℤ) r ∧
        (∀ z, ¬ (dg ≤ z ∧ z < dg+n) → σ'.mem z = Function.update μ (out+j)
          (wbFillG n k W t rem off rl rr lo ω (fun L => μ (rbase+L*mul)) j) z) ∧
        (∀ p < n, σ'.mem (dg+p) = wbDig rr (j+1) p) ∧
        ∃ b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 : ℤ, σ'.loc = frame (wbD1Fr st n k W t rem cap off rl rbase
          mul dg out N j b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26) := by
  have hz1 : (1 : ℤ) ≤ lim.word := by omega
  have hroot' : rbase + wbLsum n rr lo ω j * mul < dg := hroot.2
  have hX1 : n+1 ≤ (n+1)*(W+1) := Nat.le_mul_of_pos_right _ (by omega)
  have hX2 : (t+1)*(W+1) ≤ (n+1)*(W+1) := Nat.mul_le_mul_right _ (by omega)
  have hcost : 100*n+20 + (100*k+20) + (150*((t+1)*(W+1))+20) + (100*n+20) + 120 ≤ 500*((n+1)*(W+1)) := by omega
  unfold wbD1Body wbD1Fr
  d0set (0 : ℤ)
  d0set ((st : ℕ) : ℤ)
  refine IEnds.seq (100*n+20) (wbD1_lsum_iends (lim := lim) (P := P) (d := d) (rbase := rbase) (mul := mul) (j := j) (sp := 0)
    hT hD hdg hsp hsw hw16 hmul hroot') ?_ (by simp [Expr.cost]; omega)
  rintro σ' r' ⟨rfl, hm, y15, b24, b25, hl⟩
  obtain ⟨loc, m'⟩ := σ'
  change m' = μ at hm
  subst hl hm
  simp only [wbD1Fr]
  have hoffw : ((off * 16 : ℕ) : ℤ) ≤ lim.word := by
    have : ((off * 16 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show off*16 ≤ lim.space by omega)
    omega
  have hstoff : ((st + 16 * off : ℕ) : ℤ) ≤ lim.word := by
    have : ((st + 16 * off : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show st+16*off ≤ lim.space by omega)
    omega
  have hdgoff : ((dg + off : ℕ) : ℤ) ≤ lim.word := by
    have : ((dg + off : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show dg+off ≤ lim.space by omega)
    omega
  have hoffw' : (off : ℤ) * 16 ≤ lim.word := by push_cast at hoffw; exact hoffw
  have hstoff' : (st : ℤ) + 16 * off ≤ lim.word := by push_cast at hstoff; linarith
  have hdgoff' : (dg : ℤ) + off ≤ lim.word := by push_cast at hdgoff; exact hdgoff
  d0set (0 : ℤ)
  d0set (((off * 16 : ℕ)) : ℤ)
  d0set (((st + 16 * off : ℕ)) : ℤ)
  d0set (((dg + off : ℕ)) : ℤ)
  refine IEnds.seq (100*k+20) (wbD1_tot_iends (lim := lim) (P := P) (d := d) (j := j) (sp := 0) (ptr := ((dg+off : ℕ) : ℤ))
    hT hD hok hdg hsp hsw hw16 hrl hk) ?_ (by simp [Expr.cost]; omega)
  rintro σ' r'' ⟨rfl, hm, y15', b24', b25', sp', ptr', hl⟩
  obtain ⟨loc, m''⟩ := σ'
  change m'' = m' at hm
  subst hl hm
  simp only [wbD1Fr]
  have htotle : wbD1TotN (wbD1Rho rr lo j off rl) k ≤ k := by
    unfold wbD1TotN
    calc _ ≤ ∑ q ∈ range k, 1 := Finset.sum_le_sum (fun _ _ => by split <;> simp)
      _ = k := by simp
  have htotw : ((wbD1TotN (wbD1Rho rr lo j off rl) k : ℕ) : ℤ) ≤ lim.word := by
    have : ((wbD1TotN (wbD1Rho rr lo j off rl) k : ℕ) : ℤ) ≤ k := by exact_mod_cast htotle
    omega
  refine IEnds.d0iteThen (T₁ := 20) (Q₁ := fun σ' r2 => σ' = ⟨frame [(st : ℤ), n, k, W, t, rem, cap, off, rl, rbase, mul, dg, out,
      N, (j : ℕ), y15', sp', ((wbLsum n rr lo ω j * mul : ℕ) : ℤ), ((wbD1TotN (wbD1Rho rr lo j off rl) k : ℕ) : ℤ),
      (if rem < wbD1TotN (wbD1Rho rr lo j off rl) k then (1 : ℤ) else 0), a20, a21, a22, a23, b24', b25', ptr'], m''⟩ ∧ r2 = r'')
    (by simp [Cond.Safe, Expr.Safe, frame]) ⟨trivial, trivial⟩ ?_ ?_ (by simp [Cond.cost, Expr.cost]) ?_ (by simp [Expr.cost]; omega)
  · intro h1
    have hlt : rem < wbD1TotN (wbD1Rho rr lo j off rl) k := by
      simp [Cond.Holds, Expr.val, frame] at h1; exact_mod_cast h1
    d0set (1 : ℤ)
    simp only [hlt, if_true]
    exact IEnds.skip ⟨rfl, rfl⟩
  · intro h1
    have hlt : ¬ rem < wbD1TotN (wbD1Rho rr lo j off rl) k := by
      intro h; apply h1; simp [Cond.Holds, Expr.val, frame]; exact_mod_cast h
    d0set (0 : ℤ)
    simp only [hlt, if_false]
    exact IEnds.skip ⟨rfl, rfl⟩
  · rintro σ' r2 ⟨rfl, rfl⟩
    refine IEnds.seq (150*((t+1)*(W+1))+20) (wbD1_win_iends (lim := lim) (P := P) (d := d) (j := j) (bad0 := (if rem < wbD1TotN (wbD1Rho rr lo j off rl) k then (1 : ℤ) else 0))
      hT hD hWk hk1 ht hok hdg hsp hsw hw16 hrl hk) ?_ (by simp [Expr.cost]; omega)
    rintro σ' r3 ⟨rfl, hm, y20, y21, q', c', b24'', b25'', hl⟩
    obtain ⟨loc, m3⟩ := σ'
    change m3 = m'' at hm
    subst hl hm
    simp only [wbD1Fr]
    have hb0 : (if rem < wbD1TotN (wbD1Rho rr lo j off rl) k then (1 : ℤ) else 0) = 0 ∨
        (if rem < wbD1TotN (wbD1Rho rr lo j off rl) k then (1 : ℤ) else 0) = 1 := by split <;> simp
    have hiff : wbD1BadSeq (fun s => wbWinCnt k W (wbD1Rho rr lo j off rl) s) t cap
        (if rem < wbD1TotN (wbD1Rho rr lo j off rl) k then (1 : ℤ) else 0) (t+1) = 0 ↔
        wbOwnerOk k W t rem (wbD1Rho rr lo j off rl) = true := by
      rw [wbD1_badseq_iff k t cap _ hb0, wbD1_owner_iff k W t rem _ ht, hcap]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h2⟩
        by_contra hc; rw [if_pos (by omega)] at h1; omega
      · rintro ⟨h1, h2⟩
        exact ⟨by rw [if_neg h1], h2⟩
    have hojw : (out : ℤ) + j ≤ lim.word := by
      have : ((out + j : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show out+j ≤ lim.space by omega)
      push_cast at this; omega
    have hrootw : ((rbase + wbLsum n rr lo ω j * mul : ℕ) : ℤ) ≤ lim.word := by
      have : ((rbase + wbLsum n rr lo ω j * mul : ℕ) : ℤ) ≤ lim.space := by
        exact_mod_cast (show rbase + wbLsum n rr lo ω j * mul ≤ lim.space by omega)
      omega
    refine IEnds.d0iteThen (T₁ := 100) (Q₁ := fun σ' r4 => (∃ z24 : ℤ, σ'.loc = frame [(st : ℤ), n, k, W, t, rem, cap, off, rl,
        rbase, mul, dg, out, N, (j : ℕ), y15', sp', ((wbLsum n rr lo ω j * mul : ℕ) : ℤ),
        ((wbD1TotN (wbD1Rho rr lo j off rl) k : ℕ) : ℤ),
        wbD1BadSeq (fun s => wbWinCnt k W (wbD1Rho rr lo j off rl) s) t cap
          (if rem < wbD1TotN (wbD1Rho rr lo j off rl) k then (1 : ℤ) else 0) (t+1), y20, y21, q', c', z24, b25'', ptr']) ∧
        σ'.mem = Function.update m3 (out+j) (wbFillG n k W t rem off rl rr lo ω (fun L => m3 (rbase+L*mul)) j) ∧
        r4 = insert ((out+j : ℕ) : ℤ) r3)
      (by simp [Cond.Safe, Expr.Safe, frame]; omega) ⟨trivial, trivial⟩ ?_ ?_ (by simp [Cond.cost, Expr.cost]) ?_ (by simp [Expr.cost]; omega)
    · intro h1
      have hok0 : wbOwnerOk k W t rem (wbD1Rho rr lo j off rl) = true := by
        rw [← hiff]; simp [Cond.Holds, Expr.val, frame] at h1; exact h1
      have hV : wbFillG n k W t rem off rl rr lo ω (fun L => m3 (rbase+L*mul)) j =
          m3 (rbase + wbLsum n rr lo ω j * mul) := by
        have hok0' : (wbOwnerOk k W t rem fun q => decide (lo (q+off)+wbDig rr j (q+off) = rl)) = true := hok0
        unfold wbFillG; simp only [hok0', if_true]
      refine IEnds.d3ld2Then (A := rbase) (B := wbLsum n rr lo ω j * mul) (x := 24) (a := 9) (b := 17)
        (m3 (rbase + wbLsum n rr lo ω j * mul)) (by simp) (by simp) (by omega) hsw hroot.1 rfl (by norm_num) ?_
      simp only [setLocal]
      refine IEnds.storeToThen (out+j) (m3 (rbase + wbLsum n rr lo ω j * mul))
        ⟨⟨(by d0safe), (by d0val)⟩, ⟨(by d0safe), (by d0val)⟩, hoj⟩ (by d0reads) (by d0reads) (by simp [Expr.cost]) ?_
      refine IEnds.skip ⟨⟨_, rfl⟩, ?_, rfl⟩
      rw [hV]
    · intro h1
      have hnok : ¬ wbOwnerOk k W t rem (wbD1Rho rr lo j off rl) = true := by
        rw [← hiff]; intro h; apply h1; simp [Cond.Holds, Expr.val, frame, h]
      have hV : wbFillG n k W t rem off rl rr lo ω (fun L => m3 (rbase+L*mul)) j = 0 := by
        have hnok' : ¬ (wbOwnerOk k W t rem fun q => decide (lo (q+off)+wbDig rr j (q+off) = rl)) = true := hnok
        unfold wbFillG; rw [if_neg hnok']
      refine IEnds.storeToThen (out+j) 0
        ⟨⟨(by d0safe), (by d0val)⟩, ⟨(by d0safe), (by d0val)⟩, hoj⟩ (by d0reads) (by d0reads) (by simp [Expr.cost]) ?_
      refine IEnds.skip ⟨⟨_, rfl⟩, ?_, rfl⟩
      rw [hV]
    · rintro σ' r4 ⟨⟨z24, hl⟩, hm, rfl⟩
      obtain ⟨loc, m4⟩ := σ'
      simp only at hl hm
      subst hl hm
      have hT2 : WBD1Tab (Function.update m3 (out+j) (wbFillG n k W t rem off rl rr lo ω (fun L => m3 (rbase+L*mul)) j))
          (insert ((out+j : ℕ) : ℤ) r3) st n rr lo ω :=
        wbD1_tab_of_eq hT hdg (Set.subset_insert _ _) (fun z h1 h2 => Function.update_of_ne (by omega) _ _)
      have hD2 : ∀ p < n, Function.update m3 (out+j) (wbFillG n k W t rem off rl rr lo ω (fun L => m3 (rbase+L*mul)) j) (dg+p)
          = wbDig rr j p ∧ ((dg+p : ℕ) : ℤ) ∈ insert ((out+j : ℕ) : ℤ) r3 := by
        intro p hp
        refine ⟨?_, Set.mem_insert_of_mem _ (hD p hp).2⟩
        rw [Function.update_of_ne (by omega)]
        exact (hD p hp).1
      d0set (1 : ℤ)
      d0set ((st : ℕ) : ℤ)
      refine (wbD1_carry_iends (lim := lim) (P := P) (d := d) (j := j) hT2 hD2 hdg hsp hsw hw16).mono (by simp [Expr.cost]; omega) ?_
      rintro σ'' r5 ⟨rfl, hout, hdig, y15x, cx, b24x, b25x, hl2⟩
      refine ⟨rfl, hout, hdig, y15x, ((st+16*n : ℕ) : ℤ), ((wbLsum n rr lo ω j * mul : ℕ) : ℤ), cx,
        wbD1BadSeq (fun s => wbWinCnt k W (wbD1Rho rr lo j off rl) s) t cap
          (if rem < wbD1TotN (wbD1Rho rr lo j off rl) k then (1 : ℤ) else 0) (t+1), y20, y21, q', c', b24x, b25x, ptr', ?_⟩
      rw [hl2]; rfl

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
# L2 writer, outer tables, D1: the outer loop and the whole procedure
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam Finset

noncomputable section

/-- The fill entry depends on the read only at its own letter sum. -/
theorem wbD1_fill_congr {n k W t rem off rl : ℕ} {rr lo ω : ℕ → ℕ} {R R' : ℕ → ℤ} {j : ℕ}
    (h : R (wbLsum n rr lo ω j) = R' (wbLsum n rr lo ω j)) :
    wbFillG n k W t rem off rl rr lo ω R j = wbFillG n k W t rem off rl rr lo ω R' j := by
  unfold wbFillG; split <;> simp [h]

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 16000000 in
theorem wbD1_outer_iends {mem μ1 : ℕ → ℤ} {r0 r1 : Set ℤ} {st n k W t rem cap off rl rbase mul dg out : ℕ}
    {rr lo ω : ℕ → ℕ} {N a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 : ℤ}
    (hT : WBD1Tab mem r0 st n rr lo ω)
    (hmem : ∀ z, ¬ (dg ≤ z ∧ z < dg+n) → μ1 z = mem z)
    (hdig0 : ∀ p < n, μ1 (dg+p) = wbDig rr 0 p ∧ ((dg+p : ℕ) : ℤ) ∈ r1) (hr01 : r0 ⊆ r1)
    (hk1 : 1 ≤ k) (hWk : W ≤ k) (ht : t < k) (hok : off+k ≤ n) (hcap : cap = rem*W/k)
    (hmul : 1 ≤ mul) (hdg : st+16*n ≤ dg) (hsp : dg+n ≤ lim.space) (hdo : dg+n ≤ out)
    (hout : out+wbPre rr n ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw16 : (16 : ℤ) ≤ lim.word) (hrl : (rl : ℤ) ≤ lim.word)
    (hk : (k : ℤ) ≤ lim.word)
    (hroot : ∀ j < wbPre rr n, ((rbase+wbLsum n rr lo ω j*mul : ℕ) : ℤ) ∈ r0 ∧ rbase+wbLsum n rr lo ω j*mul < dg) :
    IEnds lim P d (Stmt.for 14 (v 13) wbD1Body)
      ⟨frame (wbD1Fr st n k W t rem cap off rl rbase mul dg out (wbPre rr n : ℕ) a14 a15 a16 a17 a18 a19 a20 a21 a22
        a23 a24 a25 a26), μ1⟩ r1 (600*((wbPre rr n+1)*(n+1)*(W+1)))
      fun σ' r' => r1 ⊆ r' ∧
        (∀ z, (z < dg ∨ out+wbPre rr n ≤ z) → σ'.mem z = mem z) ∧
        (∀ j < wbPre rr n, ((out+j : ℕ) : ℤ) ∈ r' ∧
          σ'.mem (out+j) = wbFillG n k W t rem off rl rr lo ω (fun L => mem (rbase+L*mul)) j) := by
  have hNw : ((wbPre rr n : ℕ) : ℤ) ≤ lim.word := by
    have : ((wbPre rr n : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show wbPre rr n ≤ lim.space by omega)
    omega
  have hX : 1 ≤ (n+1)*(W+1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  refine IEnds.for (fun j σ' r' => (∃ c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 c24 c25 c26 : ℤ,
      σ'.loc = frame (wbD1Fr st n k W t rem cap off rl rbase mul dg out (wbPre rr n : ℕ) c14 c15 c16 c17 c18 c19 c20
        c21 c22 c23 c24 c25 c26)) ∧ r1 ⊆ r' ∧
      (∀ z, (z < dg ∨ out+wbPre rr n ≤ z) → σ'.mem z = mem z) ∧
      (∀ j' < j, ((out+j' : ℕ) : ℤ) ∈ r' ∧
        σ'.mem (out+j') = wbFillG n k W t rem off rl rr lo ω (fun L => mem (rbase+L*mul)) j') ∧
      (∀ p < n, σ'.mem (dg+p) = wbDig rr j p ∧ ((dg+p : ℕ) : ℤ) ∈ r')) (wbPre rr n) (500*((n+1)*(W+1))) ?_ ?_ ?_ ?_ hNw
    (by simp [Expr.cost]; nlinarith)
  · refine ⟨⟨0, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, ?_⟩, subset_rfl, ?_,
      fun j' hj' => absurd hj' (by omega), hdig0⟩
    · simp [wbD1Fr, update_frame_setLocal]
    · intro z hz
      apply hmem
      rcases hz with h1 | h1 <;> omega
  · rintro j σ' r' hj hc ⟨⟨c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, hloc⟩, hr, ha, hb, hc'⟩
    obtain ⟨loc, m'⟩ := σ'
    simp only at hloc ha hb hc' hc
    subst hloc
    simp [frame, wbD1Fr] at hc
    subst hc
    have hT' : WBD1Tab m' r' st n rr lo ω :=
      wbD1_tab_of_eq hT hdg (hr01.trans hr) (fun z h1 h2 => ha z (Or.inl h2))
    have hR := wbD1_body_iends (lim := lim) (P := P) (d := d) (N := ((wbPre rr n : ℕ) : ℤ)) (j := j)
      (a15 := c15) (a16 := c16) (a17 := c17) (a18 := c18) (a19 := c19) (a20 := c20) (a21 := c21) (a22 := c22)
      (a23 := c23) (a24 := c24) (a25 := c25) (a26 := c26) hT' hc' hk1 hWk ht hok hcap hmul hdg hsp hdo
      (by omega) hsw hw16 hrl hk ⟨hr (hr01 (hroot j hj).1), (hroot j hj).2⟩
    have hVfix : wbFillG n k W t rem off rl rr lo ω (fun L => m' (rbase+L*mul)) j =
        wbFillG n k W t rem off rl rr lo ω (fun L => mem (rbase+L*mul)) j :=
      wbD1_fill_congr (show m' (rbase + wbLsum n rr lo ω j * mul) = mem (rbase + wbLsum n rr lo ω j * mul) from ha _ (Or.inl (hroot j hj).2))
    refine hR.mono le_rfl ?_
    rintro σ'' r'' ⟨rfl, hout2, hdig2, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, hl2⟩
    have hnr : ∀ z, (z < dg ∨ out+wbPre rr n ≤ z) → ¬ (dg ≤ z ∧ z < dg+n) := by
      intro z hz; rcases hz with h | h <;> omega
    refine ⟨?_, ⟨((j+1 : ℕ) : ℤ), b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, ?_⟩, ?_, ?_, ?_, ?_⟩
    · rw [hl2]; simp [wbD1Fr, frame]
    · show Function.update _ 14 _ = _
      rw [hl2, update_frame_setLocal]
      simp [wbD1Fr]
    · exact hr.trans (Set.subset_insert _ _)
    · intro z hz
      show σ''.mem z = mem z
      rw [hout2 z (hnr z hz), Function.update_of_ne (by omega)]
      exact ha z hz
    · intro j' hj'
      show ((out+j' : ℕ) : ℤ) ∈ insert _ r' ∧ σ''.mem (out+j') = _
      have hn2 : ¬ (dg ≤ out+j' ∧ out+j' < dg+n) := by omega
      by_cases hjj : j' = j
      · subst hjj
        refine ⟨Set.mem_insert _ _, ?_⟩
        rw [hout2 _ hn2, Function.update_self, hVfix]
      · refine ⟨Set.mem_insert_of_mem _ (hb j' (by omega)).1, ?_⟩
        rw [hout2 _ hn2, Function.update_of_ne (by omega)]
        exact (hb j' (by omega)).2
    · intro p hp
      exact ⟨hdig2 p hp, Set.mem_insert_of_mem _ (hc' p hp).2⟩
  · intro σ' r' _ h
    obtain ⟨-, hr, ha, hb, -⟩ := h
    exact ⟨hr, ha, fun j hj => hb j hj⟩
  · rintro j σ' r' hj hc ⟨⟨c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, hl⟩, -⟩
    exact ⟨trivial, by simp [Expr.val, hl, wbD1Fr, frame], trivial⟩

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
# L2 writer, outer tables, D1: the whole procedure
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam Finset

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 16000000 in
theorem wbD1_main_iends {mem : ℕ → ℤ} {r0 : Set ℤ} {st n k W t rem cap off rl rbase mul dg out : ℕ}
    {rr lo ω : ℕ → ℕ}
    (hT : WBD1Tab mem r0 st n rr lo ω)
    (hk1 : 1 ≤ k) (hWk : W ≤ k) (ht : t < k) (hok : off+k ≤ n) (hcap : cap = rem*W/k)
    (hmul : 1 ≤ mul) (hdg : st+16*n ≤ dg) (hsp : dg+n ≤ lim.space) (hdo : dg+n ≤ out)
    (hout : out+wbPre rr n ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw16 : (16 : ℤ) ≤ lim.word) (hrl : (rl : ℤ) ≤ lim.word)
    (hk : (k : ℤ) ≤ lim.word)
    (hroot : ∀ j < wbPre rr n, ((rbase+wbLsum n rr lo ω j*mul : ℕ) : ℤ) ∈ r0 ∧ rbase+wbLsum n rr lo ω j*mul < dg) :
    IEnds lim P d wbD1Main ⟨frame (wbD1Fr st n k W t rem cap off rl rbase mul dg out 0 0 0 0 0 0 0 0 0 0 0 0 0 0), mem⟩ r0
      (700*((wbPre rr n+1)*(n+1)*(W+1)))
      fun σ' r' => r0 ⊆ r' ∧
        (∀ z, (z < dg ∨ out+wbPre rr n ≤ z) → σ'.mem z = mem z) ∧
        oracleLightDenseSpan r' out (wbPre rr n) ∧
        ∀ j < wbPre rr n, σ'.mem (out+j) = wbFillG n k W t rem off rl rr lo ω (fun L => mem (rbase+L*mul)) j := by
  have hpos : ∀ q < n, 1 ≤ rr q := fun q hq => (hT q hq).2.2.2.2.2.2.1
  have hNp : 0 < wbPre rr n := wbD3_pre_pos rr hpos
  have hNw : ((wbPre rr n : ℕ) : ℤ) ≤ lim.word := by
    have : ((wbPre rr n : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show wbPre rr n ≤ lim.space by omega)
    omega
  have hX1 : n+1 ≤ (wbPre rr n+1)*(n+1)*(W+1) := by
    calc n+1 ≤ (wbPre rr n+1)*(n+1) := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)
  have hcost : 600*((wbPre rr n+1)*(n+1)*(W+1)) + (40*n+20) + (40*n+20) + 10 ≤ 700*((wbPre rr n+1)*(n+1)*(W+1)) := by
    have : 2*(n+1) ≤ (wbPre rr n+1)*(n+1)*(W+1) := by
      calc 2*(n+1) ≤ (wbPre rr n+1)*(n+1) := Nat.mul_le_mul_right _ (by omega)
        _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)
    omega
  unfold wbD1Main wbD1Fr
  d0set (1 : ℤ)
  d0set ((st : ℕ) : ℤ)
  refine IEnds.seq (40*n+20) (wbD1_prod_iends (lim := lim) (P := P) (d := d) (x16 := 0) hT hdg hsp hsw hNw hw16) ?_
    (by simp [Expr.cost]; omega)
  rintro σ' r' ⟨rfl, hm, y15, b24, hl⟩
  obtain ⟨loc, m'⟩ := σ'
  change m' = mem at hm
  subst hl hm
  simp only [wbD1Fr]
  refine IEnds.seq (40*n+20) (wbD1_zero_iends (lim := lim) (P := P) (d := d) hsp hsw hw16) ?_
    (by simp [Expr.cost]; omega)
  rintro σ' r1 ⟨⟨z15, hl⟩, hW⟩
  obtain ⟨loc, μ1⟩ := σ'
  simp only at hl hW
  subst hl
  obtain ⟨w1, w2, w3, w4⟩ := hW
  refine (wbD1_outer_iends (lim := lim) (P := P) (d := d) (N := 0) (mem := m') (μ1 := μ1) (r0 := r') (r1 := r1)
    hT (fun z hz => w1 z (by omega)) (fun p hp => ⟨by simpa [wbDig] using w2 p hp, by simpa using w4 p hp⟩) w3
    hk1 hWk ht hok hcap hmul hdg hsp hdo hout hsw hw16 hrl hk hroot).mono (by simp [Expr.cost]; omega) ?_
  rintro σ'' r'' ⟨h1, h2, h3⟩
  refine ⟨w3.trans h1, h2, ?_, fun j hj => (h3 j hj).2⟩
  intro i hi0 hi1
  have hin : i.toNat < wbPre rr n := by omega
  have := (h3 i.toNat hin).1
  have e : (out : ℤ) + i = ((out + i.toNat : ℕ) : ℤ) := by push_cast; omega
  rw [e]; exact this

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
# L2 writer, outer tables, D1: the part
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

theorem frontierL2WBVO_fill_done : stub_pi% @frontierL2WBVO_fill.stmt := by
  refine ⟨{ lib := wbD1Lib, entry := 0, C := 700, depth := 0, spec := ?_ }⟩
  intro base P hInst lim d mem live st n k W t rem cap off rl rbase mul dg out Bd rr lo ω hT hmul hlo hk1 hWk ht hok
    hrem hcap hroot hdg hdo hout hdep hsw hw
  have hb0 : P[base+0]? = some wbD1Main := by
    rw [hInst 0 (by simp [wbD1Lib])]; simp [wbD1Lib]
  refine IMeets.of_body hb0 ?_
  have hw16 : (16 : ℤ) ≤ lim.word := by
    have h1 : (16 : ℤ) ≤ ((Bd+rl+2^16*(n+1) : ℕ) : ℤ) := by
      have : 16 ≤ Bd+rl+2^16*(n+1) := by nlinarith [Nat.zero_le n, Nat.zero_le Bd, Nat.zero_le rl]
      exact_mod_cast this
    omega
  have hrlw : (rl : ℤ) ≤ lim.word := by
    have : ((rl : ℕ) : ℤ) ≤ ((Bd+rl+2^16*(n+1) : ℕ) : ℤ) := by exact_mod_cast (by omega)
    omega
  have hkw : (k : ℤ) ≤ lim.word := by
    have : ((k : ℕ) : ℤ) ≤ ((Bd+rl+2^16*(n+1) : ℕ) : ℤ) := by
      exact_mod_cast (show k ≤ Bd+rl+2^16*(n+1) by nlinarith [Nat.zero_le Bd, Nat.zero_le rl])
    omega
  have hTab : WBD1Tab mem live st n rr lo ω := fun p hp => by
    obtain ⟨a, b, c, d1, d2, d3, e1, e2⟩ := hT p hp
    exact ⟨a, b, c, d1, d2, d3, e1, e2, hlo p hp⟩
  have e0 : wbD1Fr st n k W t rem cap off rl rbase mul dg out 0 0 0 0 0 0 0 0 0 0 0 0 0 0 =
      [(st : ℤ), n, k, W, t, rem, cap, off, rl, rbase, mul, dg, out] ++ List.replicate 14 0 := by
    simp [wbD1Fr]
  have hM := wbD1_main_iends (lim := lim) (P := P) (d := d) (mem := mem) (r0 := live) hTab hk1 hWk ht hok hcap hmul hdg
    (by omega) hdo hout hsw hw16 hrlw hkw (fun j hj => ⟨(hroot j hj).1, (hroot j hj).2.1⟩)
  rw [e0, frame_append_zeros] at hM
  refine hM.mono (by omega) ?_
  rintro σ' r' ⟨h1, h2, h3, h4⟩
  exact ⟨h1, h2, h3, h4⟩

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables, D2: the code and the inner product loop

Frame `[st, n, inB]`. Registers: `v4 = L = pre s m`, `v5 = m`, `v6 = r_m`, `v7 = s_m`, `v8` the
matrix of site `m`, `v9 = H = Π_{m<p<n} r p`, `v10 = p`, `v11` the input of stage `m`, `v13 = b`,
`v14 = o`, `v15 = a`, `v16` the sum, `v17 = c`, `v18` scratch, `v19 = L·r_m`, `v21, v23` the
factors, `v22` the matrix pointer, `v24` the input pointer, `v25` the output pointer, `v26` the
input row, `v27` the matrix row, `v28 = st+16m`, `v29 = st+16p`, `v30` the stage input size.
```
v4 := 1 ; v11 := inB ; v28 := st
for v5 < n:
  v6 := M(v28) ; v7 := M(v28+1) ; v8 := M(v28+8)
  v9 := 1 ; v29 := st ; for v10 < n: (if v5 < v10 then v18 := M(v29) ; v9 := v9·v18) ; v29 += 16
  v19 := v4·v6 ; v30 := v19·v9 ; v26 := v11 ; v25 := v11+v30
  for v13 < v9: v27 := v8
    for v14 < v7:
      for v15 < v4: v16 := 0 ; v22 := v27 ; v24 := v26+v15
        for v17 < v6: v21 := M(v22) ; v23 := M(v24) ; v16 += v21·v23 ; v22 += 1 ; v24 += v4
        M(v25) := v16 ; v25 += 1
      v27 += 4
    v26 += v19
  v11 += v30 ; v4 := v4·v7 ; v28 += 16
v0 := v11
```
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam Finset

noncomputable section

/-! ## The code -/

def wbYcBody : Stmt :=
  .set 21 (M (v 22)) ;; .set 23 (M (v 24)) ;; .set 16 (v 16 +' v 21 *' v 23) ;;
  .set 22 (v 22 +' k 1) ;; .set 24 (v 24 +' v 4)

def wbYcLoop : Stmt := Stmt.for 17 (v 6) wbYcBody

def wbYaBody : Stmt :=
  .set 16 (k 0) ;; .set 22 (v 27) ;; .set 24 (v 26 +' v 15) ;; wbYcLoop ;;
  .store (v 25) (v 16) ;; .set 25 (v 25 +' k 1)

def wbYaLoop : Stmt := Stmt.for 15 (v 4) wbYaBody

def wbYoBody : Stmt := wbYaLoop ;; .set 27 (v 27 +' k 4)

def wbYoLoop : Stmt := Stmt.for 14 (v 7) wbYoBody

def wbYbBody : Stmt := .set 27 (v 8) ;; wbYoLoop ;; .set 26 (v 26 +' v 19)

def wbYbLoop : Stmt := Stmt.for 13 (v 9) wbYbBody

def wbYhBody : Stmt :=
  .ite (v 5 <' v 10) (.set 18 (M (v 29)) ;; .set 9 (v 9 *' v 18)) .skip ;; .set 29 (v 29 +' k 16)

def wbYhLoop : Stmt := Stmt.for 10 (v 1) wbYhBody

def wbYmBody : Stmt :=
  .set 6 (M (v 28)) ;; .set 7 (M (v 28 +' k 1)) ;; .set 8 (M (v 28 +' k 8)) ;;
  .set 9 (k 1) ;; .set 29 (v 0) ;; wbYhLoop ;;
  .set 19 (v 4 *' v 6) ;; .set 30 (v 19 *' v 9) ;; .set 26 (v 11) ;; .set 25 (v 11 +' v 30) ;;
  wbYbLoop ;;
  .set 11 (v 11 +' v 30) ;; .set 4 (v 4 *' v 7) ;; .set 28 (v 28 +' k 16)

def wbYBody : Stmt :=
  .set 4 (k 1) ;; .set 11 (v 2) ;; .set 28 (v 0) ;; Stmt.for 5 (v 1) wbYmBody ;; .set 0 (v 11)

def wbYLib (_ : ℕ) : Program := [wbYBody]

/-! ## Step tools -/

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- A last `x := e`. -/
theorem IEnds.setLast {σ : State} {r : Set ℤ} {T x : ℕ} {e : Expr} {Q : State → Set ℤ → Prop}
    (z : ℤ) (he : e.Safe lim σ) (hev : e.val σ = z) (hre : OracleNativeExpressionReads σ r e)
    (hT : e.cost+1 ≤ T) (h : Q ⟨Function.update σ.loc x z, σ.mem⟩ r) :
    IEnds lim P d (.set x e) σ r T Q :=
  IEnds.set he hre hT (by rw [hev]; exact h)

/-- `x := v a + v b ; s` with a value that fits. -/
theorem IEnds.addRegThen {σ : State} {r : Set ℤ} {T x a b : ℕ} {s : Stmt} {Q : State → Set ℤ → Prop}
    (z : ℤ) (hv : σ.loc a+σ.loc b = z) (hz : |z| ≤ lim.word) (hT : 4 ≤ T)
    (h : IEnds lim P d s ⟨Function.update σ.loc x z, σ.mem⟩ r (T-4) Q) :
    IEnds lim P d (.set x (v a +' v b) ;; s) σ r T Q :=
  IEnds.setAtThen' z ⟨trivial, trivial, by simpa [Expr.val, Op.eval, hv] using hz⟩
    (by simp [Expr.val, Op.eval, hv]) ⟨trivial, trivial⟩ (by simp [Expr.cost]; omega)
    (h.mono (by simp [Expr.cost]) fun _ _ h => h)

/-- `x := v a + k c ; s` with a value that fits. -/
theorem IEnds.addKThen {σ : State} {r : Set ℤ} {T x a c : ℕ} {s : Stmt} {Q : State → Set ℤ → Prop}
    (z : ℤ) (hv : σ.loc a+c = z) (hz : |z| ≤ lim.word) (hc : (c : ℤ) ≤ lim.word) (hT : 4 ≤ T)
    (h : IEnds lim P d s ⟨Function.update σ.loc x z, σ.mem⟩ r (T-4) Q) :
    IEnds lim P d (.set x (v a +' k c) ;; s) σ r T Q :=
  IEnds.setAtThen' z ⟨trivial, hc, by simpa [Expr.val, Op.eval, hv] using hz⟩
    (by simp [Expr.val, Op.eval, hv]) ⟨trivial, trivial⟩ (by simp [Expr.cost]; omega)
    (h.mono (by simp [Expr.cost]) fun _ _ h => h)

/-- `x := v a · v b ; s` with a value that fits. -/
theorem IEnds.mulRegThen {σ : State} {r : Set ℤ} {T x a b : ℕ} {s : Stmt} {Q : State → Set ℤ → Prop}
    (z : ℤ) (hv : σ.loc a*σ.loc b = z) (hz : |z| ≤ lim.word) (hT : 4 ≤ T)
    (h : IEnds lim P d s ⟨Function.update σ.loc x z, σ.mem⟩ r (T-4) Q) :
    IEnds lim P d (.set x (v a *' v b) ;; s) σ r T Q :=
  IEnds.setAtThen' z ⟨trivial, trivial, by simpa [Expr.val, Op.eval, hv] using hz⟩
    (by simp [Expr.val, Op.eval, hv]) ⟨trivial, trivial⟩ (by simp [Expr.cost]; omega)
    (h.mono (by simp [Expr.cost]) fun _ _ h => h)

/-- `x := v a ; s`. -/
theorem IEnds.movThen {σ : State} {r : Set ℤ} {T x a : ℕ} {s : Stmt} {Q : State → Set ℤ → Prop}
    (hT : 2 ≤ T) (h : IEnds lim P d s ⟨Function.update σ.loc x (σ.loc a), σ.mem⟩ r (T-2) Q) :
    IEnds lim P d (.set x (v a) ;; s) σ r T Q :=
  IEnds.setAtThen' (σ.loc a) trivial (by simp [Expr.val]) trivial (by simp [Expr.cost]; omega)
    (h.mono (by simp [Expr.cost]) fun _ _ h => h)

/-- `x := k c ; s`. -/
theorem IEnds.constThen {σ : State} {r : Set ℤ} {T x c : ℕ} {s : Stmt} {Q : State → Set ℤ → Prop}
    (hc : (c : ℤ) ≤ lim.word) (hT : 2 ≤ T)
    (h : IEnds lim P d s ⟨Function.update σ.loc x c, σ.mem⟩ r (T-2) Q) :
    IEnds lim P d (.set x (k c) ;; s) σ r T Q :=
  IEnds.setAtThen' (c : ℤ) hc (by simp [Expr.val]) trivial (by simp [Expr.cost]; omega)
    (h.mono (by simp [Expr.cost]) fun _ _ h => h)

/-- `x := M(v a) ; s`. -/
theorem IEnds.loadRegThen {σ : State} {r : Set ℤ} {T x a : ℕ} {s : Stmt} {Q : State → Set ℤ → Prop}
    (A : ℕ) (hav : σ.loc a = A) (hA : A < lim.space) (hl : (A : ℤ) ∈ r) (hT : 3 ≤ T)
    (h : IEnds lim P d s ⟨Function.update σ.loc x (σ.mem A), σ.mem⟩ r (T-3) Q) :
    IEnds lim P d (.set x (M (v a)) ;; s) σ r T Q :=
  IEnds.loadThen A (by simp [Expr.val, hav]) trivial hA trivial hl (by simp [Expr.cost]; omega)
    (h.mono (by simp [Expr.cost]) fun _ _ h => h)

/-- `x := M(v a + k c) ; s`. -/
theorem IEnds.loadRegKThen {σ : State} {r : Set ℤ} {T x a c : ℕ} {s : Stmt}
    {Q : State → Set ℤ → Prop} (A : ℕ) (hav : σ.loc a+c = A) (hA : A < lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hc : (c : ℤ) ≤ lim.word) (hl : (A : ℤ) ∈ r) (hT : 5 ≤ T)
    (h : IEnds lim P d s ⟨Function.update σ.loc x (σ.mem A), σ.mem⟩ r (T-5) Q) :
    IEnds lim P d (.set x (M (v a +' k c)) ;; s) σ r T Q := by
  have hA' : (A : ℤ) < lim.space := by exact_mod_cast hA
  refine IEnds.loadThen A (by simp [Expr.val, Op.eval, hav]) ⟨trivial, hc, ?_⟩ hA
    ⟨trivial, trivial⟩ hl (by simp [Expr.cost]; omega) (h.mono (by simp [Expr.cost]) fun _ _ h => h)
  simp only [Expr.val, Op.eval, hav, abs_le]
  constructor <;> omega

end

/-! ## The inner product loop -/

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The registers the inner product loop writes. -/
def wbYcW (y : ℕ) : Prop := y = 16 ∨ y = 17 ∨ y = 21 ∨ y = 22 ∨ y = 23 ∨ y = 24

theorem wbYc_bound {rm YB j : ℕ} {Am Ym : ℕ → ℤ} (hj : j ≤ rm)
    (hA : ∀ c < rm, |Am c| ≤ 1) (hY : ∀ c < rm, |Ym c| ≤ YB) :
    |∑ c ∈ range j, Am c*Ym c| ≤ ((j*YB : ℕ) : ℤ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ]
    have h1 := ih (by omega)
    have h2 : |Am j*Ym j| ≤ YB := by
      rw [abs_mul]
      have a1 := hA j (by omega)
      have a2 := hY j (by omega)
      have a3 := abs_nonneg (Ym j)
      nlinarith
    calc |∑ c ∈ range j, Am c*Ym c+Am j*Ym j| ≤ |∑ c ∈ range j, Am c*Ym c|+|Am j*Ym j| := abs_add_le _ _
      _ ≤ ((j*YB : ℕ) : ℤ)+YB := by linarith
      _ = (((j+1)*YB : ℕ) : ℤ) := by push_cast; ring

set_option maxHeartbeats 4000000 in
/-- The inner product `Σ_{c<r_m} A(mo+c)·Y(ip+L·c)` into `v16`. -/
theorem wbYc_iends {σ : State} {r : Set ℤ} {rm L mo ip YB : ℕ} {Am Ym : ℕ → ℤ}
    (l4 : σ.loc 4 = L) (l6 : σ.loc 6 = rm) (l16 : σ.loc 16 = 0) (l22 : σ.loc 22 = mo)
    (l24 : σ.loc 24 = ip)
    (hA : ∀ c < rm, σ.mem (mo+c) = Am c ∧ ((mo+c : ℕ) : ℤ) ∈ r ∧ |Am c| ≤ 1)
    (hY : ∀ c < rm, σ.mem (ip+L*c) = Ym c ∧ ((ip+L*c : ℕ) : ℤ) ∈ r ∧ |Ym c| ≤ YB)
    (hL : 1 ≤ L) (hmo : mo+rm ≤ lim.space) (hip : ip+L*rm ≤ lim.space)
    (hw : ((rm*YB : ℕ) : ℤ) ≤ lim.word) (hsw : (lim.space : ℤ) ≤ lim.word) :
    IEnds lim P d wbYcLoop σ r (28*rm+6) fun σ' r' => σ'.mem = σ.mem ∧ r' = r ∧
      σ'.loc 16 = ∑ c ∈ range rm, Am c*Ym c ∧ ∀ y, ¬ wbYcW y → σ'.loc y = σ.loc y := by
  have hrmw : (rm : ℤ) ≤ lim.word := by
    have : (rm : ℤ) ≤ lim.space := by exact_mod_cast (show rm ≤ lim.space by omega)
    omega
  refine IEnds.for (fun j σ' r' => σ'.mem = σ.mem ∧ r' = r ∧
      σ'.loc 16 = ∑ c ∈ range j, Am c*Ym c ∧ σ'.loc 22 = ((mo+j : ℕ) : ℤ) ∧
      σ'.loc 24 = ((ip+L*j : ℕ) : ℤ) ∧ ∀ y, ¬ wbYcW y → y ≠ 17 → σ'.loc y = σ.loc y) rm 20
    ⟨rfl, rfl, by simp [Function.update_apply, l16], by simp [Function.update_apply, l22],
      by simp [Function.update_apply, l24], fun y hy _ => by simp [Function.update_apply, *]⟩
    ?_ ?_ ?_ hrmw (by simp [Expr.cost]; omega)
  · rintro j σ' r' hj hc ⟨hm, rfl, h16, h22, h24, hk⟩
    obtain ⟨hA1, hA2, hA3⟩ := hA j hj
    obtain ⟨hY1, hY2, hY3⟩ := hY j hj
    have hLj : L*j+L ≤ L*rm := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj
    unfold wbYcBody
    refine IEnds.loadRegThen (mo+j) (by rw [h22]) (by omega) hA2 (by norm_num) ?_
    refine IEnds.loadRegThen (ip+L*j) (by simp [Function.update_apply, h24]) (by omega)
      hY2 (by norm_num) ?_
    have hprod : |Am j*Ym j| ≤ YB := by
      rw [abs_mul]; have := abs_nonneg (Ym j); nlinarith
    have hsum := wbYc_bound (j := j+1) (by omega) (fun c hc => (hA c hc).2.2) (fun c hc => (hY c hc).2.2)
    rw [Finset.sum_range_succ] at hsum
    have hjYB : (((j+1)*YB : ℕ) : ℤ) ≤ ((rm*YB : ℕ) : ℤ) := by
      exact_mod_cast Nat.mul_le_mul_right _ (show j+1 ≤ rm by omega)
    have hYBw : (YB : ℤ) ≤ ((rm*YB : ℕ) : ℤ) := by
      exact_mod_cast Nat.le_mul_of_pos_left YB (show 0 < rm by omega)
    refine IEnds.setAtThen' (∑ c ∈ range j, Am c*Ym c+Am j*Ym j) ?_ ?_ ⟨trivial, trivial, trivial⟩
      (by simp [Expr.cost]) ?_
    · refine ⟨trivial, ⟨trivial, trivial, ?_⟩, ?_⟩
      · simp only [Expr.val, Function.update_apply, hm, hA1, hY1]
        have := hprod; rw [abs_mul] at this
        simp; linarith
      · simp only [Expr.val, Op.eval, Function.update_apply, hm, hA1, hY1, h16]
        simp; linarith
    · simp only [Expr.val, Op.eval, Function.update_apply, hm, hA1, hY1, h16]
      simp
    refine IEnds.addKThen ((mo+(j+1) : ℕ) : ℤ) (by simp [Function.update_apply, h22]; ring) ?_
      (by norm_num; omega) (by norm_num) ?_
    · rw [abs_of_nonneg (by positivity)]
      have : ((mo+(j+1) : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show mo+(j+1) ≤ lim.space by omega)
      omega
    refine IEnds.setLast ((ip+L*(j+1) : ℕ) : ℤ) ⟨trivial, trivial, ?_⟩ ?_ ⟨trivial, trivial⟩
      (by simp [Expr.cost]) ?_
    · simp only [Expr.val, Op.eval, Function.update_apply]
      simp [h24, l4, hk 4 (by simp [wbYcW]) (by norm_num)]
      rw [abs_le]
      have : ((ip+L*(j+1) : ℕ) : ℤ) ≤ lim.space := by
        exact_mod_cast (show ip+L*(j+1) ≤ lim.space by rw [Nat.mul_succ]; omega)
      push_cast at this
      constructor <;> nlinarith
    · simp only [Expr.val, Op.eval, Function.update_apply]
      simp [h24, l4, hk 4 (by simp [wbYcW]) (by norm_num)]
      ring
    refine ⟨by simp [Function.update_apply, hc], hm, rfl, ?_, ?_, ?_, ?_⟩
    · simp [Function.update_apply]; rw [Finset.sum_range_succ]
    · simp [Function.update_apply]
    · simp [Function.update_apply]
    · intro y hy hy17
      simp only [wbYcW, not_or] at hy
      simp [Function.update_apply, hy.1, hy.2.2.1, hy.2.2.2.1, hy.2.2.2.2.1, hy.2.2.2.2.2, hy17,
        hk y (by simp [wbYcW]; omega) hy17]
  · rintro σ' r' hc ⟨hm, rfl, h16, -, -, hk⟩
    refine ⟨hm, rfl, h16, fun y hy => ?_⟩
    by_cases h17 : y = 17
    · exact absurd (Or.inr (Or.inl h17)) hy
    · exact hk y hy h17
  · rintro j σ' r' hj hc ⟨-, -, -, -, -, hk⟩
    exact ⟨trivial, by simp [Expr.val, hk 6 (by simp [wbYcW]) (by norm_num), l6], trivial⟩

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
# L2 writer, outer tables, D2: one row of outputs (`v15 < L`) and one block (`v14 < s_m`)

`wbYa_iends`: the `a` loop writes `F (ob+a) = Σ_c M(mrow+c)·M(row+a+L·c)` at `outB+ob+a`.
`wbYo_iends`: the `o` loop writes `F (ob+o·L+a) = Σ_c M(mp+4o+c)·M(row+a+L·c)`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam Finset

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The registers the `a` loop writes. -/
def wbYaW (y : ℕ) : Prop := wbYcW y ∨ y = 15 ∨ y = 25

set_option maxHeartbeats 4000000 in
theorem wbYa_iends {σ : State} {r : Set ℤ} {L rm mrow row outB ob YB : ℕ} {F : ℕ → ℤ}
    (l4 : σ.loc 4 = L) (l6 : σ.loc 6 = rm) (l25 : σ.loc 25 = ((outB+ob : ℕ) : ℤ))
    (l26 : σ.loc 26 = row) (l27 : σ.loc 27 = mrow)
    (hA : ∀ c < rm, ((mrow+c : ℕ) : ℤ) ∈ r ∧ |σ.mem (mrow+c)| ≤ 1)
    (hY : ∀ a < L, ∀ c < rm, ((row+a+L*c : ℕ) : ℤ) ∈ r ∧ |σ.mem (row+a+L*c)| ≤ YB)
    (hF : ∀ a < L, F (ob+a) = ∑ c ∈ range rm, σ.mem (mrow+c)*σ.mem (row+a+L*c))
    (hmo : mrow+rm ≤ outB+ob) (hrow : row+L*rm ≤ outB+ob) (hout : outB+ob+L ≤ lim.space)
    (hL : 1 ≤ L) (hw : ((rm*YB : ℕ) : ℤ) ≤ lim.word) (hsw : (lim.space : ℤ) ≤ lim.word) :
    IEnds lim P d wbYaLoop σ r (L*(28*rm+30)+6) fun σ' r' =>
      WrR outB F ob L σ.mem σ'.mem r r' ∧ σ'.loc 25 = ((outB+ob+L : ℕ) : ℤ) ∧
      ∀ y, ¬ wbYaW y → σ'.loc y = σ.loc y := by
  have hLw : (L : ℤ) ≤ lim.word := by
    have : (L : ℤ) ≤ lim.space := by exact_mod_cast (show L ≤ lim.space by omega)
    omega
  refine IEnds.for (fun j σ' r' => WrR outB F ob j σ.mem σ'.mem r r' ∧
      σ'.loc 25 = ((outB+ob+j : ℕ) : ℤ) ∧ ∀ y, ¬ wbYaW y → σ'.loc y = σ.loc y) L (28*rm+21)
    ⟨WrR.zero, by simp [Function.update_apply, l25], fun y hy => ?_⟩ ?_ ?_ ?_ hLw
    (by simp [Expr.cost]; nlinarith)
  · have : y ≠ 15 := fun h => hy (Or.inr (Or.inl h))
    simp [Function.update_apply, this]
  · rintro j σ' r' hj hc ⟨hW, h25, hk⟩
    obtain ⟨hW1, hW2, hW3, hW4⟩ := hW
    have k4 : σ'.loc 4 = L := by rw [hk 4 (by simp [wbYaW, wbYcW]), l4]
    have k6 : σ'.loc 6 = rm := by rw [hk 6 (by simp [wbYaW, wbYcW]), l6]
    have k26 : σ'.loc 26 = row := by rw [hk 26 (by simp [wbYaW, wbYcW]), l26]
    have k27 : σ'.loc 27 = mrow := by rw [hk 27 (by simp [wbYaW, wbYcW]), l27]
    have hrowj : row+j+L*rm ≤ outB+ob+j := by omega
    unfold wbYaBody
    refine IEnds.constThen (c := 0) (by omega) (by omega) ?_
    refine IEnds.movThen (by omega) ?_
    refine IEnds.addRegThen ((row+j : ℕ) : ℤ) (by simp [Function.update_apply, k26, hc]) ?_
      (by omega) ?_
    · rw [abs_of_nonneg (by positivity)]
      have : ((row+j : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show row+j ≤ lim.space by
        have : L*1 ≤ L*rm ∨ rm = 0 := by
          rcases Nat.eq_zero_or_pos rm with h|h
          · exact Or.inr h
          · exact Or.inl (Nat.mul_le_mul_left _ h)
        omega)
      omega
    have hC := wbYc_iends (lim := lim) (P := P) (d := d)
      (σ := ⟨Function.update (Function.update (Function.update σ'.loc 16 ((0 : ℕ) : ℤ)) 22
        (Function.update σ'.loc 16 ((0 : ℕ) : ℤ) 27)) 24 ((row+j : ℕ) : ℤ), σ'.mem⟩) (r := r')
      (rm := rm) (L := L) (mo := mrow) (ip := row+j) (YB := YB)
      (Am := fun c => σ.mem (mrow+c)) (Ym := fun c => σ.mem (row+j+L*c))
      (by simp [Function.update_apply, k4]) (by simp [Function.update_apply, k6])
      (by simp [Function.update_apply]) (by simp [Function.update_apply, k27])
      (by simp [Function.update_apply])
      (fun c hc' => ⟨hW1 _ (Or.inl (by omega)), hW3 (hA c hc').1, (hA c hc').2⟩)
      (fun c hc' => by
        have hlt : L*c+L ≤ L*rm := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hc'
        refine ⟨hW1 _ (Or.inl (by omega)), ?_, (hY j hj c hc').2⟩
        exact hW3 (hY j hj c hc').1)
      hL (by omega) (by omega) hw hsw
    refine IEnds.seq (28*rm+6) hC ?_ (by omega)
    rintro σc rc ⟨hcm, rfl, hc16, hck⟩
    have kc25 : σc.loc 25 = ((outB+ob+j : ℕ) : ℤ) := by
      rw [hck 25 (by simp [wbYcW])]; simp [Function.update_apply, h25]
    have hFj : F (ob+j) = ∑ c ∈ range rm, σ.mem (mrow+c)*σ.mem (row+j+L*c) := hF j hj
    refine IEnds.storeThen (outB+ob+j) (F (ob+j)) trivial (by simp [Expr.val, kc25]) trivial
      (by simp [Expr.val, hc16, hFj]) (by omega) trivial trivial (by simp [Expr.cost]) ?_
    have hwo : ((outB+ob+j+1 : ℕ) : ℤ) ≤ lim.word := by
      have : ((outB+ob+j+1 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show outB+ob+j+1 ≤ lim.space by omega)
      omega
    refine IEnds.setLast ((outB+ob+j+1 : ℕ) : ℤ) ⟨trivial, by simp; omega, ?_⟩ ?_ ⟨trivial, trivial⟩
      (by simp [Expr.cost]) ?_
    · simp only [Expr.val, Op.eval, kc25]
      rw [abs_le]; push_cast at hwo ⊢; constructor <;> omega
    · simp only [Expr.val, Op.eval, kc25]; push_cast; ring
    refine ⟨?_, ⟨?_, ?_, ?_⟩⟩
    · simp [Function.update_apply, hck 15 (by simp [wbYcW]), hc]
    · rw [hcm]
      exact WrR.snoc ⟨hW1, hW2, hW3, hW4⟩ rfl
    · simp [Function.update_apply]; ring
    · intro y hy
      simp only [wbYaW, not_or] at hy
      obtain ⟨hy1, hy2, hy3⟩ := hy
      simp only [Function.update_apply, hy2, hy3, ite_false]
      rw [hck y hy1]
      have h16 : y ≠ 16 := fun h => hy1 (Or.inl h)
      have h22 : y ≠ 22 := fun h => hy1 (Or.inr (Or.inr (Or.inr (Or.inl h))))
      have h24 : y ≠ 24 := fun h => hy1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
      simp only [Function.update_apply, h16, h22, h24, ite_false]
      exact hk y (by simp only [wbYaW, not_or]; exact ⟨hy1, hy2, hy3⟩)
  · rintro σ' r' hc ⟨hW, h25, hk⟩
    exact ⟨hW, h25, hk⟩
  · rintro j σ' r' hj hc ⟨-, -, hk⟩
    exact ⟨trivial, by simp [Expr.val, hk 4 (by simp [wbYaW, wbYcW]), l4], trivial⟩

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
# L2 writer, outer tables, D2: one block (`v14 < s_m`) and one stage's writes (`v13 < H`)

`wbYo_iends`: the `o` loop writes `F (ob+o·L+a) = Σ_c M(mp+4o+c)·M(row+a+L·c)`.
`wbYb_iends`: the `b` loop writes `F (b·(s_m·L)+o·L+a) = Σ_c M(mp+4o+c)·M(ib+L·r_m·b+a+L·c)`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam Finset

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The registers the `o` loop writes. -/
def wbYoW (y : ℕ) : Prop := wbYaW y ∨ y = 14 ∨ y = 27

/-- The registers the `b` loop writes. -/
def wbYbW (y : ℕ) : Prop := wbYoW y ∨ y = 13 ∨ y = 26


set_option maxHeartbeats 4000000 in
theorem wbYo_iends {σ : State} {r : Set ℤ} {L rm sm mp row outB ob YB : ℕ} {F : ℕ → ℤ}
    (l4 : σ.loc 4 = L) (l6 : σ.loc 6 = rm) (l7 : σ.loc 7 = sm)
    (l25 : σ.loc 25 = ((outB+ob : ℕ) : ℤ)) (l26 : σ.loc 26 = row) (l27 : σ.loc 27 = mp)
    (hA : ∀ o < sm, ∀ c < rm, ((mp+4*o+c : ℕ) : ℤ) ∈ r ∧ |σ.mem (mp+4*o+c)| ≤ 1)
    (hY : ∀ a < L, ∀ c < rm, ((row+a+L*c : ℕ) : ℤ) ∈ r ∧ |σ.mem (row+a+L*c)| ≤ YB)
    (hF : ∀ o < sm, ∀ a < L, F (ob+o*L+a) = ∑ c ∈ range rm, σ.mem (mp+4*o+c)*σ.mem (row+a+L*c))
    (hmo : mp+4*sm ≤ outB+ob) (hrow : row+L*rm ≤ outB+ob) (hout : outB+ob+sm*L ≤ lim.space)
    (hL : 1 ≤ L) (hrm4 : rm ≤ 4) (hw : ((rm*YB : ℕ) : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) :
    IEnds lim P d wbYoLoop σ r (sm*(L*(28*rm+30)+20)+6) fun σ' r' =>
      WrR outB F ob (sm*L) σ.mem σ'.mem r r' ∧ σ'.loc 25 = ((outB+ob+sm*L : ℕ) : ℤ) ∧
      ∀ y, ¬ wbYoW y → σ'.loc y = σ.loc y := by
  have hsmw : (sm : ℤ) ≤ lim.word := by
    have : sm ≤ sm*L := Nat.le_mul_of_pos_right _ hL
    have : (sm : ℤ) ≤ lim.space := by exact_mod_cast (show sm ≤ lim.space by omega)
    omega
  refine IEnds.for (fun j σ' r' => WrR outB F ob (j*L) σ.mem σ'.mem r r' ∧
      σ'.loc 25 = ((outB+ob+j*L : ℕ) : ℤ) ∧ σ'.loc 27 = ((mp+4*j : ℕ) : ℤ) ∧
      ∀ y, ¬ wbYoW y → σ'.loc y = σ.loc y) sm (L*(28*rm+30)+6+4)
    ⟨by simpa using WrR.zero, by simp [Function.update_apply, l25], by simp [Function.update_apply, l27],
      fun y hy => ?_⟩ ?_ ?_ ?_ hsmw (by simp [Expr.cost]; nlinarith)
  · have : y ≠ 14 := fun h => hy (Or.inr (Or.inl h))
    simp [Function.update_apply, this]
  · rintro j σ' r' hj hc ⟨hW, h25, h27, hk⟩
    have hW' := hW
    obtain ⟨hW1, hW2, hW3, hW4⟩ := hW'
    have hjL : j*L+L ≤ sm*L := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
    unfold wbYoBody
    have hAj : ∀ c < rm, ((mp+4*j+c : ℕ) : ℤ) ∈ r' ∧ |σ'.mem (mp+4*j+c)| ≤ 1 := by
      intro c hc'
      obtain ⟨a1, a2⟩ := hA j hj c hc'
      refine ⟨hW3 a1, ?_⟩
      rw [hW1 _ (Or.inl (by omega))]; exact a2
    have hYj : ∀ a < L, ∀ c < rm, ((row+a+L*c : ℕ) : ℤ) ∈ r' ∧ |σ'.mem (row+a+L*c)| ≤ YB := by
      intro a ha c hc'
      obtain ⟨a1, a2⟩ := hY a ha c hc'
      have hlt : L*c+L ≤ L*rm := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hc'
      refine ⟨hW3 a1, ?_⟩
      rw [hW1 _ (Or.inl (by omega))]; exact a2
    have hFj : ∀ a < L, F (ob+j*L+a) =
        ∑ c ∈ range rm, σ'.mem (mp+4*j+c)*σ'.mem (row+a+L*c) := by
      intro a ha
      rw [hF j hj a ha]
      refine Finset.sum_congr rfl fun c hc' => ?_
      rw [Finset.mem_range] at hc'
      have hlt : L*c+L ≤ L*rm := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hc'
      rw [hW1 (mp+4*j+c) (Or.inl (by omega)), hW1 (row+a+L*c) (Or.inl (by omega))]
    have hA' := wbYa_iends (lim := lim) (P := P) (d := d) (σ := σ') (r := r') (F := F)
      (L := L) (rm := rm) (mrow := mp+4*j) (row := row) (outB := outB) (ob := ob+j*L) (YB := YB)
      (by rw [hk 4 (by simp [wbYoW, wbYaW, wbYcW]), l4]) (by rw [hk 6 (by simp [wbYoW, wbYaW, wbYcW]), l6])
      (by rw [h25]; push_cast; ring) (by rw [hk 26 (by simp [wbYoW, wbYaW, wbYcW]), l26]) h27
      hAj hYj hFj (by omega) (by omega) (by omega) hL hw hsw
    refine IEnds.seq (L*(28*rm+30)+6) hA' ?_ (by omega)
    rintro σa ra ⟨hWa, ha25, hka⟩
    have ka27 : σa.loc 27 = ((mp+4*j : ℕ) : ℤ) := by rw [hka 27 (by simp [wbYaW, wbYcW]), h27]
    have hwo : ((mp+4*(j+1) : ℕ) : ℤ) ≤ lim.word := by
      have : ((mp+4*(j+1) : ℕ) : ℤ) ≤ lim.space := by
        exact_mod_cast (show mp+4*(j+1) ≤ lim.space by
          have : 4*(j+1) ≤ 4*sm := Nat.mul_le_mul_left _ hj
          omega)
      omega
    refine IEnds.setLast ((mp+4*(j+1) : ℕ) : ℤ) ⟨trivial, by simp; omega, ?_⟩ ?_ ⟨trivial, trivial⟩
      (by simp [Expr.cost]) ?_
    · simp only [Expr.val, Op.eval, ka27]
      rw [abs_le]; push_cast at hwo ⊢; constructor <;> omega
    · simp only [Expr.val, Op.eval, ka27]; push_cast; ring
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [Function.update_apply, hka 14 (by simp [wbYaW, wbYcW]), hc]
    · simp only []
      rw [Nat.succ_mul]
      exact hW.trans hWa
    · simp [Function.update_apply, ha25]; ring
    · simp [Function.update_apply]
    · intro y hy
      have hy' := hy
      simp only [wbYoW, not_or] at hy'
      obtain ⟨hy1, hy2, hy3⟩ := hy'
      simp only [Function.update_apply, hy2, hy3, ite_false]
      rw [hka y hy1]
      exact hk y hy
  · rintro σ' r' hc ⟨hW, h25, -, hk⟩
    exact ⟨hW, h25, hk⟩
  · rintro j σ' r' hj hc ⟨-, -, -, hk⟩
    exact ⟨trivial, by simp [Expr.val, hk 7 (by simp [wbYoW, wbYaW, wbYcW]), l7], trivial⟩

set_option maxHeartbeats 4000000 in
theorem wbYb_iends {σ : State} {r : Set ℤ} {L rm sm H mp ib outB YB : ℕ} {F : ℕ → ℤ}
    (l4 : σ.loc 4 = L) (l6 : σ.loc 6 = rm) (l7 : σ.loc 7 = sm) (l8 : σ.loc 8 = mp)
    (l9 : σ.loc 9 = H) (l19 : σ.loc 19 = ((L*rm : ℕ) : ℤ))
    (l25 : σ.loc 25 = outB) (l26 : σ.loc 26 = ib)
    (hA : ∀ o < sm, ∀ c < rm, ((mp+4*o+c : ℕ) : ℤ) ∈ r ∧ |σ.mem (mp+4*o+c)| ≤ 1)
    (hY : ∀ i < L*rm*H, ((ib+i : ℕ) : ℤ) ∈ r ∧ |σ.mem (ib+i)| ≤ YB)
    (hF : ∀ b < H, ∀ o < sm, ∀ a < L, F (b*(sm*L)+o*L+a) =
      ∑ c ∈ range rm, σ.mem (mp+4*o+c)*σ.mem (ib+L*rm*b+a+L*c))
    (hmo : mp+4*sm ≤ outB) (hin : ib+L*rm*H ≤ outB) (hout : outB+H*(sm*L) ≤ lim.space)
    (hL : 1 ≤ L) (hrm4 : rm ≤ 4) (hw : ((rm*YB : ℕ) : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hHw : (H : ℤ) ≤ lim.word) :
    IEnds lim P d wbYbLoop σ r (H*(sm*(L*(28*rm+30)+20)+20)+6) fun σ' r' =>
      WrR outB F 0 (H*(sm*L)) σ.mem σ'.mem r r' ∧ σ'.loc 25 = ((outB+H*(sm*L) : ℕ) : ℤ) ∧
      ∀ y, ¬ wbYbW y → σ'.loc y = σ.loc y := by
  refine IEnds.for (fun j σ' r' => WrR outB F 0 (j*(sm*L)) σ.mem σ'.mem r r' ∧
      σ'.loc 25 = ((outB+j*(sm*L) : ℕ) : ℤ) ∧ σ'.loc 26 = ((ib+L*rm*j : ℕ) : ℤ) ∧
      ∀ y, ¬ wbYbW y → σ'.loc y = σ.loc y) H (sm*(L*(28*rm+30)+20)+6+6)
    ⟨by simpa using WrR.zero, by simp [Function.update_apply, l25], by simp [Function.update_apply, l26],
      fun y hy => ?_⟩ ?_ ?_ ?_ hHw (by simp [Expr.cost]; nlinarith)
  · have : y ≠ 13 := fun h => hy (Or.inr (Or.inl h))
    simp [Function.update_apply, this]
  · rintro j σ' r' hj hc ⟨hW, h25, h26, hk⟩
    have hW' := hW
    obtain ⟨hW1, hW2, hW3, hW4⟩ := hW'
    have hjS : j*(sm*L)+sm*L ≤ H*(sm*L) := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
    have hjR : L*rm*j+L*rm ≤ L*rm*H := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj
    have k8 : σ'.loc 8 = mp := by rw [hk 8 (by simp [wbYbW, wbYoW, wbYaW, wbYcW]), l8]
    unfold wbYbBody
    refine IEnds.movThen (by omega) ?_
    have hAj : ∀ o < sm, ∀ c < rm, ((mp+4*o+c : ℕ) : ℤ) ∈ r' ∧ |σ'.mem (mp+4*o+c)| ≤ 1 := by
      intro o ho c hc'
      obtain ⟨a1, a2⟩ := hA o ho c hc'
      have : 4*o+4 ≤ 4*sm := by omega
      refine ⟨hW3 a1, ?_⟩
      rw [hW1 _ (Or.inl (by omega))]; exact a2
    have hidx : ∀ a < L, ∀ c < rm, L*rm*j+a+L*c < L*rm*H := by
      intro a ha c hc'
      have := wbYst_idx_lt (L := L) (rm := rm) (H := H) (a := a) (b := j) (c := c) ha hc' hj
      omega
    have hYj : ∀ a < L, ∀ c < rm, ((ib+L*rm*j+a+L*c : ℕ) : ℤ) ∈ r' ∧
        |σ'.mem (ib+L*rm*j+a+L*c)| ≤ YB := by
      intro a ha c hc'
      have hi := hidx a ha c hc'
      obtain ⟨a1, a2⟩ := hY _ hi
      rw [show ib+(L*rm*j+a+L*c) = ib+L*rm*j+a+L*c by omega] at a1 a2
      refine ⟨hW3 a1, ?_⟩
      rw [hW1 _ (Or.inl (by omega))]; exact a2
    have hFj : ∀ o < sm, ∀ a < L, F (j*(sm*L)+o*L+a) =
        ∑ c ∈ range rm, σ'.mem (mp+4*o+c)*σ'.mem (ib+L*rm*j+a+L*c) := by
      intro o ho a ha
      rw [hF j hj o ho a ha]
      refine Finset.sum_congr rfl fun c hc' => ?_
      rw [Finset.mem_range] at hc'
      have hi := hidx a ha c hc'
      have : 4*o+4 ≤ 4*sm := by omega
      rw [hW1 (mp+4*o+c) (Or.inl (by omega)), hW1 (ib+L*rm*j+a+L*c) (Or.inl (by omega))]
    have hO := wbYo_iends (lim := lim) (P := P) (d := d)
      (σ := ⟨Function.update σ'.loc 27 (σ'.loc 8), σ'.mem⟩) (r := r') (F := F)
      (L := L) (rm := rm) (sm := sm) (mp := mp) (row := ib+L*rm*j) (outB := outB) (ob := j*(sm*L))
      (YB := YB)
      (by simp [Function.update_apply, hk 4 (by simp [wbYbW, wbYoW, wbYaW, wbYcW]), l4])
      (by simp [Function.update_apply, hk 6 (by simp [wbYbW, wbYoW, wbYaW, wbYcW]), l6])
      (by simp [Function.update_apply, hk 7 (by simp [wbYbW, wbYoW, wbYaW, wbYcW]), l7])
      (by simp [Function.update_apply, h25]) (by simp [Function.update_apply, h26])
      (by simp [Function.update_apply, k8]) hAj hYj hFj (by omega) (by omega) (by omega) hL hrm4 hw hsw
    refine IEnds.seq (sm*(L*(28*rm+30)+20)+6) hO ?_ (by omega)
    rintro σo ro ⟨hWo, ho25, hko⟩
    have ko26 : σo.loc 26 = ((ib+L*rm*j : ℕ) : ℤ) := by
      rw [hko 26 (by simp [wbYoW, wbYaW, wbYcW])]; simp [Function.update_apply, h26]
    have ko19 : σo.loc 19 = ((L*rm : ℕ) : ℤ) := by
      rw [hko 19 (by simp [wbYoW, wbYaW, wbYcW])]
      simp [Function.update_apply, hk 19 (by simp [wbYbW, wbYoW, wbYaW, wbYcW]), l19]
    have hwo : ((ib+L*rm*(j+1) : ℕ) : ℤ) ≤ lim.word := by
      have : ((ib+L*rm*(j+1) : ℕ) : ℤ) ≤ lim.space := by
        exact_mod_cast (show ib+L*rm*(j+1) ≤ lim.space by rw [Nat.mul_succ]; omega)
      omega
    refine IEnds.setLast ((ib+L*rm*(j+1) : ℕ) : ℤ) ⟨trivial, trivial, ?_⟩ ?_ ⟨trivial, trivial⟩
      (by simp [Expr.cost]) ?_
    · simp only [Expr.val, Op.eval, ko26, ko19]
      have p1 : (0:ℤ) ≤ (L:ℤ)*rm*j := by positivity
      have p2 : (0:ℤ) ≤ (L:ℤ)*rm := by positivity
      have p3 : (0:ℤ) ≤ ib := by positivity
      rw [abs_le]; push_cast at hwo ⊢; constructor <;> nlinarith
    · simp only [Expr.val, Op.eval, ko26, ko19]; push_cast; ring
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [Function.update_apply, hko 13 (by simp [wbYoW, wbYaW, wbYcW]), hc]
    · simp only []
      rw [Nat.succ_mul]
      exact hW.trans (by rw [Nat.zero_add]; exact hWo)
    · simp [Function.update_apply, ho25]; ring
    · simp [Function.update_apply]
    · intro y hy
      have hy' := hy
      simp only [wbYbW, not_or] at hy'
      obtain ⟨hy1, hy2, hy3⟩ := hy'
      have hy27 : y ≠ 27 := fun h => hy1 (Or.inr (Or.inr h))
      simp only [Function.update_apply, hy2, hy3, ite_false]
      rw [hko y hy1]
      simp only [Function.update_apply, hy27, ite_false]
      exact hk y hy
  · rintro σ' r' hc ⟨hW, h25, -, hk⟩
    exact ⟨hW, h25, hk⟩
  · rintro j σ' r' hj hc ⟨-, -, -, hk⟩
    exact ⟨trivial, by simp [Expr.val, hk 9 (by simp [wbYbW, wbYoW, wbYaW, wbYcW]), l9], trivial⟩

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
# L2 writer, outer tables, D2: the upper size `H = Π_{m<p<n} r p` (`v10 < n`)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam Finset

noncomputable section

theorem wbYh_prod (r : ℕ → ℕ) (m n : ℕ) :
    ∏ p ∈ range n, (if m < p then r p else 1) = ∏ p ∈ Ico (m+1) n, r p := by
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
  congr 1
  ext p; simp; omega

theorem wbYh_prod_le {r : ℕ → ℕ} {m n j : ℕ} (hr : ∀ p < n, 1 ≤ r p) (hj : j ≤ n) :
    ∏ p ∈ range j, (if m < p then r p else 1) ≤ ∏ p ∈ range n, (if m < p then r p else 1) := by
  refine Finset.prod_le_prod_of_subset_of_one_le' (Finset.range_subset_range.mpr hj) ?_
  intro p hp _
  rw [Finset.mem_range] at hp
  split
  · exact hr p hp
  · exact le_rfl

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The registers the `H` loop writes. -/
def wbYhW (y : ℕ) : Prop := y = 9 ∨ y = 10 ∨ y = 18 ∨ y = 29

set_option maxHeartbeats 4000000 in
theorem wbYh_iends {σ : State} {r : Set ℤ} {n m st : ℕ} {rr : ℕ → ℕ}
    (l1 : σ.loc 1 = n) (l5 : σ.loc 5 = m) (l9 : σ.loc 9 = 1) (l29 : σ.loc 29 = st)
    (hR : ∀ p < n, σ.mem (st+16*p) = rr p ∧ ((st+16*p : ℕ) : ℤ) ∈ r ∧ 1 ≤ rr p)
    (hst : st+16*n ≤ lim.space) (hH : ((∏ p ∈ Ico (m+1) n, rr p : ℕ) : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) :
    IEnds lim P d wbYhLoop σ r (23*n+6) fun σ' r' => σ'.mem = σ.mem ∧ r' = r ∧
      σ'.loc 9 = ((∏ p ∈ Ico (m+1) n, rr p : ℕ) : ℤ) ∧ ∀ y, ¬ wbYhW y → σ'.loc y = σ.loc y := by
  have hnw : (n : ℤ) ≤ lim.word := by
    have : (n : ℤ) ≤ lim.space := by exact_mod_cast (show n ≤ lim.space by omega)
    omega
  have hle := fun j (hj : j ≤ n) => wbYh_prod_le (m := m) (fun p hp => (hR p hp).2.2) hj
  rw [← wbYh_prod] at hH ⊢
  refine IEnds.for (fun j σ' r' => σ'.mem = σ.mem ∧ r' = r ∧
      σ'.loc 9 = ((∏ p ∈ range j, (if m < p then rr p else 1) : ℕ) : ℤ) ∧
      σ'.loc 29 = ((st+16*j : ℕ) : ℤ) ∧ ∀ y, ¬ wbYhW y → y ≠ 10 → σ'.loc y = σ.loc y) n 15
    ⟨rfl, rfl, by simp [Function.update_apply, l9], by simp [Function.update_apply, l29],
      fun y hy h10 => by simp [Function.update_apply, h10]⟩ ?_ ?_ ?_ hnw (by simp [Expr.cost]; omega)
  · rintro j σ' r' hj hc ⟨hm, rfl, h9, h29, hk⟩
    obtain ⟨hR1, hR2, hR3⟩ := hR j hj
    have k5 : σ'.loc 5 = m := by rw [hk 5 (by simp [wbYhW]) (by norm_num), l5]
    have hpj := hle (j+1) (by omega)
    rw [Finset.prod_range_succ] at hpj
    have hw29 : ((st+16*(j+1) : ℕ) : ℤ) ≤ lim.word := by
      have : ((st+16*(j+1) : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show st+16*(j+1) ≤ lim.space by omega)
      omega
    unfold wbYhBody
    refine IEnds.seq 11 (Q₁ := fun σ'' r'' => σ''.mem = σ.mem ∧ r'' = r' ∧
        σ''.loc 9 = ((∏ p ∈ range (j+1), (if m < p then rr p else 1) : ℕ) : ℤ) ∧
        ∀ y, y ≠ 9 → y ≠ 18 → σ''.loc y = σ'.loc y) ?_ ?_ (by omega)
    · refine IEnds.ite ⟨trivial, trivial⟩ ⟨trivial, trivial⟩ ?_ ?_ (by simp [Cond.cost])
      · intro hlt
        have hmj : m < j := by
          simp only [Cond.Holds, Expr.val, k5, hc] at hlt; exact_mod_cast hlt
        refine IEnds.loadRegThen (st+16*j) (by rw [h29]) (by omega) hR2 (by simp [Cond.cost]) ?_
        refine IEnds.setLast (((∏ p ∈ range (j+1), (if m < p then rr p else 1) : ℕ) : ℤ))
          ⟨trivial, trivial, ?_⟩ ?_ ⟨trivial, trivial⟩ (by simp [Expr.cost, Cond.cost]) ?_
        · simp only [Expr.val, Op.eval, Function.update_apply, h9, hm, hR1]
          simp only [show (9 : ℕ) = 18 ↔ False by decide, ite_false, ite_true]
          rw [if_pos hmj] at hpj
          rw [abs_of_nonneg (by positivity)]
          have : (((∏ p ∈ range j, (if m < p then rr p else 1))*rr j : ℕ) : ℤ) ≤
              ((∏ p ∈ range n, (if m < p then rr p else 1) : ℕ) : ℤ) := by exact_mod_cast hpj
          push_cast at this hH ⊢
          linarith
        · simp only [Expr.val, Op.eval, Function.update_apply, h9, hm, hR1]
          simp only [show (9 : ℕ) = 18 ↔ False by decide, ite_false, ite_true]
          rw [Finset.prod_range_succ, if_pos hmj]; push_cast; ring
        · refine ⟨hm, rfl, by simp [Function.update_apply], fun y h9 h18 => ?_⟩
          simp [Function.update_apply, h9, h18]
      · intro hlt
        have hmj : ¬ m < j := by
          simp only [Cond.Holds, Expr.val, k5, hc] at hlt; exact_mod_cast hlt
        refine IEnds.skip ⟨hm, rfl, ?_, fun y _ _ => rfl⟩
        rw [Finset.prod_range_succ, if_neg hmj, mul_one, h9]
    · rintro σ'' r'' ⟨hm', rfl, h9', hk'⟩
      have k29 : σ''.loc 29 = ((st+16*j : ℕ) : ℤ) := by rw [hk' 29 (by norm_num) (by norm_num), h29]
      refine IEnds.setLast ((st+16*(j+1) : ℕ) : ℤ) ⟨trivial, by simp; omega, ?_⟩ ?_ ⟨trivial, trivial⟩
        (by simp [Expr.cost]) ?_
      · simp only [Expr.val, Op.eval, k29]
        rw [abs_le]; push_cast at hw29 ⊢; constructor <;> omega
      · simp only [Expr.val, Op.eval, k29]; push_cast; ring
      refine ⟨?_, hm', rfl, ?_, ?_, ?_⟩
      · simp [Function.update_apply, hk' 10 (by norm_num) (by norm_num), hc]
      · simp [Function.update_apply, h9']
      · simp [Function.update_apply]
      · intro y hy h10
        simp only [wbYhW, not_or] at hy
        simp [Function.update_apply, hy.2.2.2, h10, hk' y hy.1 hy.2.2.1, hk y (by simp [wbYhW]; omega) h10]
  · rintro σ' r' hc ⟨hm, rfl, h9, -, hk⟩
    refine ⟨hm, rfl, h9, fun y hy => ?_⟩
    exact hk y hy (fun h => hy (Or.inr (Or.inl h)))
  · rintro j σ' r' hj hc ⟨-, -, -, -, hk⟩
    exact ⟨trivial, by simp [Expr.val, hk 1 (by simp [wbYhW]) (by norm_num), l1], trivial⟩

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
# L2 writer, outer tables, D2: one Yates stage (`v5 = m`)

`wbYm_iends`: from the array of stage `m` at `inB+off m` the stage body writes the array of stage
`m+1` at `inB+off (m+1)`, `off m = Σ_{m'<m} wbYSz m'`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam Finset

noncomputable section

/-- Where the array of stage `m` starts. -/
def wbYOff (n : ℕ) (r s : ℕ → ℕ) (m : ℕ) : ℕ := ∑ m' ∈ range m, wbYSz n r s m'

theorem wbYOff_succ (n : ℕ) (r s : ℕ → ℕ) (m : ℕ) :
    wbYOff n r s (m+1) = wbYOff n r s m+wbYSz n r s m := Finset.sum_range_succ _ _

theorem wbYOff_mono (n : ℕ) (r s : ℕ → ℕ) {m m' : ℕ} (h : m ≤ m') : wbYOff n r s m ≤ wbYOff n r s m' :=
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr h)

theorem wbYOff_add_le {n : ℕ} (r s : ℕ → ℕ) {m : ℕ} (hm : m ≤ n) :
    wbYOff n r s m+wbYSz n r s m ≤ wbYSpan n r s := by
  unfold wbYSpan
  rcases Nat.lt_or_ge m n with h|h
  · rw [← wbYOff_succ]
    have := wbYOff_mono n r s (show m+1 ≤ n by omega)
    have : wbYOff n r s n = wbYOut n r s := rfl
    omega
  · obtain rfl : m = n := by omega
    rw [wbYSz_last]; rfl

theorem wbYH_pos {n : ℕ} {r : ℕ → ℕ} (hr : ∀ p < n, 1 ≤ r p) (m : ℕ) : 1 ≤ ∏ p ∈ Ico m n, r p := by
  refine Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p hp => ?_)
  rw [Finset.mem_Ico] at hp
  have := hr p hp.2; omega

/-- The hypotheses of D2. -/
structure WBYEnv (lim : Limits) (mem0 : ℕ → ℤ) (r0 : Set ℤ) (st n inB B : ℕ) (r s mp : ℕ → ℕ)
    (A : ℕ → ℕ → ℕ → ℤ) (X : ℕ → ℤ) : Prop where
  hst : ∀ p < n, mem0 (st+16*p) = r p ∧ mem0 (st+16*p+1) = s p ∧ mem0 (st+16*p+8) = mp p ∧
    ((st+16*p : ℕ) : ℤ) ∈ r0 ∧ ((st+16*p+1 : ℕ) : ℤ) ∈ r0 ∧ ((st+16*p+8 : ℕ) : ℤ) ∈ r0 ∧
    1 ≤ r p ∧ r p ≤ 4 ∧ 1 ≤ s p ∧ s p ≤ 4
  hA : ∀ p < n, mp p+16 ≤ inB ∧ ∀ o < s p, ∀ c < r p, mem0 (mp p+4*o+c) = A p o c ∧
    ((mp p+4*o+c : ℕ) : ℤ) ∈ r0 ∧ |A p o c| ≤ 1
  hX : ∀ j < wbPre r n, mem0 (inB+j) = X j ∧ |X j| ≤ B
  hXl : oracleLightDenseSpan r0 inB (wbPre r n)
  hsti : st+16*n ≤ inB
  hsp : inB+wbYSpan n r s ≤ lim.space
  hsw : (lim.space : ℤ) ≤ lim.word
  hw : ((4^n*B+64 : ℕ) : ℤ) ≤ lim.word

/-- The clock of stage `m`. -/
def wbYTm (n : ℕ) (r s : ℕ → ℕ) (m : ℕ) : ℕ :=
  23*n+50+((∏ p ∈ Ico (m+1) n, r p)*(s m*(wbPre s m*(28*r m+30)+20)+20)+6)

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 16000000 in
theorem wbYm_iends {σ : State} {rl : Set ℤ} {mem0 : ℕ → ℤ} {r0 : Set ℤ} {st n inB B m : ℕ}
    {r s mp : ℕ → ℕ} {A : ℕ → ℕ → ℕ → ℤ} {X : ℕ → ℤ}
    (E : WBYEnv lim mem0 r0 st n inB B r s mp A X) (hm : m < n)
    (l0 : σ.loc 0 = st) (l1 : σ.loc 1 = n) (l4 : σ.loc 4 = wbPre s m) (l5 : σ.loc 5 = m)
    (l11 : σ.loc 11 = ((inB+wbYOff n r s m : ℕ) : ℤ)) (l28 : σ.loc 28 = ((st+16*m : ℕ) : ℤ))
    (hr0 : r0 ⊆ rl) (hfr : ∀ z < inB, σ.mem z = mem0 z)
    (hY : ∀ i < wbYSz n r s m, σ.mem (inB+wbYOff n r s m+i) = wbYst r s A X m i ∧
      ((inB+wbYOff n r s m+i : ℕ) : ℤ) ∈ rl) :
    IEnds lim P d wbYmBody σ rl (wbYTm n r s m) fun σ' rl' => rl ⊆ rl' ∧
      σ'.loc 0 = σ.loc 0 ∧ σ'.loc 1 = σ.loc 1 ∧ σ'.loc 2 = σ.loc 2 ∧ σ'.loc 5 = σ.loc 5 ∧
      σ'.loc 4 = wbPre s (m+1) ∧ σ'.loc 11 = ((inB+wbYOff n r s (m+1) : ℕ) : ℤ) ∧
      σ'.loc 28 = ((st+16*(m+1) : ℕ) : ℤ) ∧
      (∀ z, (z < inB+wbYOff n r s (m+1) ∨ inB+wbYOff n r s (m+1)+wbYSz n r s (m+1) ≤ z) →
        σ'.mem z = σ.mem z) ∧
      ∀ i < wbYSz n r s (m+1), σ'.mem (inB+wbYOff n r s (m+1)+i) = wbYst r s A X (m+1) i ∧
        ((inB+wbYOff n r s (m+1)+i : ℕ) : ℤ) ∈ rl' := by
  obtain ⟨s1, s2, s3, s4, s5, s6, hr1, hr4, hs1, hs4⟩ := E.hst m hm
  obtain ⟨hmp, hAm⟩ := E.hA m hm
  have hsti := E.hsti
  have hsp := E.hsp
  have hsw := E.hsw
  have hrall : ∀ p < n, 1 ≤ r p := fun p hp => (E.hst p hp).2.2.2.2.2.2.1
  have hsall : ∀ p < n, 1 ≤ s p := fun p hp => (E.hst p hp).2.2.2.2.2.2.2.2.1
  -- the sizes
  obtain ⟨L, hLd⟩ : ∃ L, L = wbPre s m := ⟨_, rfl⟩
  obtain ⟨H, hHd⟩ : ∃ H, H = ∏ p ∈ Ico (m+1) n, r p := ⟨_, rfl⟩
  obtain ⟨O, hOd⟩ : ∃ O, O = wbYOff n r s m := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := by rw [hLd]; exact wbPre_pos hsall m hm.le
  have hH1 : 1 ≤ H := by rw [hHd]; exact wbYH_pos hrall (m+1)
  obtain ⟨hsz0, hsz1⟩ := wbYSz_split (n := n) r s hm
  rw [← hLd, ← hHd] at hsz0 hsz1
  have hoff1 : wbYOff n r s (m+1) = O+L*r m*H := by rw [wbYOff_succ, ← hOd, hsz0]
  have hspan1 := wbYOff_add_le (n := n) r s (show m+1 ≤ n by omega)
  rw [hoff1, hsz1] at hspan1
  have hLr1 : L ≤ L*r m := Nat.le_mul_of_pos_right _ (by omega)
  have hLr2 : L*r m ≤ L*r m*H := Nat.le_mul_of_pos_right _ (by omega)
  have hLs1 : L*s m ≤ L*s m*H := Nat.le_mul_of_pos_right _ (by omega)
  have hHle : H ≤ L*r m*H := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
  have hspw : ∀ z, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => by
    have : (z : ℤ) ≤ lim.space := by exact_mod_cast hz
    omega
  have hrmL : wbPre r m ≤ 4^m := wbPre_le_four (fun p hp => (E.hst p hp).2.2.2.2.2.2.2.1) m hm.le
  -- the bound of the stage-`m` values
  have hYB := wbYst_bound (A := A) (X := X) (B := B) hsall
    (fun p hp o ho c hc => ((E.hA p hp).2 o ho c hc).2.2) (fun j hj => (E.hX j hj).2) m hm.le
  have hwYB : ((r m*(wbPre r m*B) : ℕ) : ℤ) ≤ lim.word := by
    have h1 : r m*(wbPre r m*B) ≤ 4^n*B := by
      have : r m*wbPre r m ≤ 4^n := by
        calc r m*wbPre r m ≤ 4*4^m := Nat.mul_le_mul hr4 hrmL
          _ = 4^(m+1) := by ring
          _ ≤ 4^n := Nat.pow_le_pow_right (by norm_num) hm
      calc r m*(wbPre r m*B) = (r m*wbPre r m)*B := by ring
        _ ≤ 4^n*B := Nat.mul_le_mul_right _ this
    have := E.hw
    have : ((r m*(wbPre r m*B) : ℕ) : ℤ) ≤ ((4^n*B+64 : ℕ) : ℤ) := by exact_mod_cast (by omega)
    omega
  unfold wbYmBody
  -- the site words
  refine IEnds.loadRegThen (st+16*m) l28 (by omega) (hr0 s4) (by unfold wbYTm; omega) ?_
  refine IEnds.loadRegKThen (st+16*m+1) (by simp [Function.update_apply, l28]) (by omega) hsw
    (by norm_num; omega) (hr0 s5) (by unfold wbYTm; omega) ?_
  refine IEnds.loadRegKThen (st+16*m+8) (by simp [Function.update_apply, l28]) (by omega) hsw
    (by norm_num; omega) (hr0 s6) (by unfold wbYTm; omega) ?_
  have e6 : σ.mem (st+16*m) = r m := by rw [hfr _ (by omega), s1]
  have e7 : σ.mem (st+16*m+1) = s m := by rw [hfr _ (by omega), s2]
  have e8 : σ.mem (st+16*m+8) = mp m := by rw [hfr _ (by omega), s3]
  rw [e6, e7, e8]
  refine IEnds.constThen (c := 1) (by omega) (by unfold wbYTm; omega) ?_
  refine IEnds.movThen (by unfold wbYTm; omega) ?_
  -- the upper size
  have hHw : ((∏ p ∈ Ico (m+1) n, r p : ℕ) : ℤ) ≤ lim.word := by rw [← hHd]; exact hspw _ (by omega)
  have hHl := wbYh_iends (lim := lim) (P := P) (d := d) (r := rl) (n := n) (m := m) (st := st) (rr := r)
    (σ := ⟨Function.update (Function.update (Function.update (Function.update (Function.update σ.loc 6
        (r m : ℤ)) 7 (s m : ℤ)) 8 (mp m : ℤ)) 9 ((1 : ℕ) : ℤ)) 29
        (Function.update (Function.update (Function.update (Function.update σ.loc 6
        (r m : ℤ)) 7 (s m : ℤ)) 8 (mp m : ℤ)) 9 ((1 : ℕ) : ℤ) 0), σ.mem⟩)
    (by simp [Function.update_apply, l1]) (by simp [Function.update_apply, l5])
    (by simp [Function.update_apply]) (by simp [Function.update_apply, l0])
    (fun p hp => by
      obtain ⟨a1, -, -, a4, -, -, a7, -⟩ := E.hst p hp
      exact ⟨by rw [hfr _ (by omega)]; exact a1, hr0 a4, a7⟩)
    (by omega) hHw hsw
  refine IEnds.seq (23*n+6) hHl ?_ (by unfold wbYTm; omega)
  rintro σh rh ⟨hhm, rfl, hh9, hhk⟩
  rw [← hHd] at hh9
  have g : ∀ y, ¬ wbYhW y → σh.loc y = _ := hhk
  have h0 : σh.loc 0 = st := by rw [g 0 (by simp [wbYhW])]; simp [Function.update_apply, l0]
  have h4 : σh.loc 4 = L := by rw [g 4 (by simp [wbYhW])]; simp [Function.update_apply, l4, hLd]
  have h6 : σh.loc 6 = r m := by rw [g 6 (by simp [wbYhW])]; simp [Function.update_apply]
  have h7 : σh.loc 7 = s m := by rw [g 7 (by simp [wbYhW])]; simp [Function.update_apply]
  have h8 : σh.loc 8 = mp m := by rw [g 8 (by simp [wbYhW])]; simp [Function.update_apply]
  have h11 : σh.loc 11 = ((inB+O : ℕ) : ℤ) := by
    rw [g 11 (by simp [wbYhW])]; simp [Function.update_apply, l11, hOd]
  have h28 : σh.loc 28 = ((st+16*m : ℕ) : ℤ) := by
    rw [g 28 (by simp [wbYhW])]; simp [Function.update_apply, l28]
  have hl012 : ∀ y, y = 1 ∨ y = 2 ∨ y = 5 → σh.loc y = σ.loc y := by
    rintro y (rfl|rfl|rfl) <;> (rw [g _ (by simp [wbYhW])]; simp [Function.update_apply])
  -- the sizes into registers
  refine IEnds.mulRegThen ((L*r m : ℕ) : ℤ) (by rw [h4, h6]; push_cast; ring)
    (by rw [abs_of_nonneg (by positivity)]; exact hspw _ (by omega)) (by unfold wbYTm; omega) ?_
  refine IEnds.mulRegThen ((L*r m*H : ℕ) : ℤ)
    (by simp [Function.update_apply, hh9]) (by rw [abs_of_nonneg (by positivity)]; exact hspw _ (by omega))
    (by unfold wbYTm; omega) ?_
  refine IEnds.movThen (by unfold wbYTm; omega) ?_
  refine IEnds.addRegThen ((inB+O+L*r m*H : ℕ) : ℤ) (by simp [Function.update_apply, h11] <;> ring)
    (by rw [abs_of_nonneg (by positivity)]; exact hspw _ (by omega)) (by unfold wbYTm; omega) ?_
  -- the writes
  have hFm : ∀ b < H, ∀ o < s m, ∀ a < L, wbYst r s A X (m+1) (b*(s m*L)+o*L+a) =
      ∑ c ∈ range (r m), σh.mem (mp m+4*o+c)*σh.mem (inB+O+L*r m*b+a+L*c) := by
    intro b hb o ho a ha
    rw [show b*(s m*L)+o*L+a = a+wbPre s m*o+wbPre s m*s m*b by rw [← hLd]; ring,
      wbYst_succ (by omega) ho]
    unfold wbYStep
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [Finset.mem_range] at hc
    obtain ⟨a1, -, -⟩ := hAm o ho c hc
    have hi := wbYst_idx_lt (L := L) (rm := r m) (H := H) (a := a) (b := b) (c := c) ha hc hb
    obtain ⟨y1, -⟩ := hY (a+L*c+L*r m*b) (by rw [hsz0]; exact hi)
    rw [hhm, hfr _ (by omega), a1, ← hLd,
      show inB+O+L*r m*b+a+L*c = inB+wbYOff n r s m+(a+L*c+L*r m*b) by rw [← hOd]; ring, y1]
  have hBl := wbYb_iends (lim := lim) (P := P) (d := d) (r := rh) (F := wbYst r s A X (m+1))
    (L := L) (rm := r m) (sm := s m) (H := H) (mp := mp m) (ib := inB+O) (outB := inB+O+L*r m*H)
    (YB := wbPre r m*B)
    (σ := ⟨Function.update (Function.update (Function.update (Function.update σh.loc 19
        ((L*r m : ℕ) : ℤ)) 30 ((L*r m*H : ℕ) : ℤ)) 26
        (Function.update (Function.update σh.loc 19 ((L*r m : ℕ) : ℤ)) 30 ((L*r m*H : ℕ) : ℤ) 11)) 25
        ((inB+O+L*r m*H : ℕ) : ℤ), σh.mem⟩)
    (by simp [Function.update_apply, h4]) (by simp [Function.update_apply, h6])
    (by simp [Function.update_apply, h7]) (by simp [Function.update_apply, h8])
    (by simp [Function.update_apply, hh9]) (by simp [Function.update_apply])
    (by simp [Function.update_apply]) (by simp [Function.update_apply, h11])
    (fun o ho c hc => by
      obtain ⟨a1, a2, a3⟩ := hAm o ho c hc
      refine ⟨hr0 a2, ?_⟩
      show |σh.mem (mp m+4*o+c)| ≤ 1
      rw [hhm, hfr _ (by omega), a1]; exact a3)
    (fun i hi => by
      obtain ⟨y1, y2⟩ := hY i (by rw [hsz0]; exact hi)
      refine ⟨by rw [← hOd] at y2; exact y2, ?_⟩
      show |σh.mem (inB+O+i)| ≤ _
      rw [hhm, hOd, y1]
      exact hYB i (by rw [hsz0]; exact hi))
    hFm (by omega) (by omega) (by rw [show H*(s m*L) = L*s m*H by ring]; omega) hL1 hr4 hwYB hsw
    (hspw _ (by omega))
  refine IEnds.seq _ hBl ?_ (by unfold wbYTm; rw [← hHd, ← hLd]; omega)
  rintro σb rb ⟨hWb, hb25, hbk⟩
  have gb : ∀ y, ¬ wbYbW y → σb.loc y = _ := hbk
  have b11 : σb.loc 11 = ((inB+O : ℕ) : ℤ) := by
    rw [gb 11 (by simp [wbYbW, wbYoW, wbYaW, wbYcW])]; simp [Function.update_apply, h11]
  have b30 : σb.loc 30 = ((L*r m*H : ℕ) : ℤ) := by
    rw [gb 30 (by simp [wbYbW, wbYoW, wbYaW, wbYcW])]; simp [Function.update_apply]
  have b4 : σb.loc 4 = L := by
    rw [gb 4 (by simp [wbYbW, wbYoW, wbYaW, wbYcW])]; simp [Function.update_apply, h4]
  have b7 : σb.loc 7 = s m := by
    rw [gb 7 (by simp [wbYbW, wbYoW, wbYaW, wbYcW])]; simp [Function.update_apply, h7]
  have b28 : σb.loc 28 = ((st+16*m : ℕ) : ℤ) := by
    rw [gb 28 (by simp [wbYbW, wbYoW, wbYaW, wbYcW])]; simp [Function.update_apply, h28]
  have bk : ∀ y, y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 5 → σb.loc y = σ.loc y := by
    rintro y hy
    rw [gb y (by rcases hy with rfl|rfl|rfl|rfl <;> simp [wbYbW, wbYoW, wbYaW, wbYcW])]
    rcases hy with rfl|rfl|rfl|rfl
    · simp [Function.update_apply, h0, l0]
    all_goals simp [Function.update_apply, hl012]
  refine IEnds.addRegThen ((inB+O+L*r m*H : ℕ) : ℤ) (by rw [b11, b30]; push_cast; ring)
    (by rw [abs_of_nonneg (by positivity)]; exact hspw _ (by omega)) (by unfold wbYTm; rw [← hHd, ← hLd]; omega) ?_
  refine IEnds.mulRegThen ((wbPre s (m+1) : ℕ) : ℤ)
    (by simp [Function.update_apply, b4, b7, wbPre_succ, hLd])
    (by rw [abs_of_nonneg (by positivity), wbPre_succ, ← hLd]; exact hspw _ (by omega)) (by unfold wbYTm; rw [← hHd, ← hLd]; omega) ?_
  have hw28 : ((st+16*(m+1) : ℕ) : ℤ) ≤ lim.word := hspw _ (by omega)
  refine IEnds.setLast ((st+16*(m+1) : ℕ) : ℤ) ⟨trivial, by simp; omega, ?_⟩ ?_ ⟨trivial, trivial⟩
    (by simp only [Expr.cost]; unfold wbYTm; rw [← hHd, ← hLd]; omega) ?_
  · simp only [Expr.val, Op.eval, Function.update_apply]
    simp only [show (28 : ℕ) = 4 ↔ False by decide, show (28 : ℕ) = 11 ↔ False by decide, ite_false, b28]
    rw [abs_le]; push_cast at hw28 ⊢; constructor <;> omega
  · simp only [Expr.val, Op.eval, Function.update_apply]
    simp only [show (28 : ℕ) = 4 ↔ False by decide, show (28 : ℕ) = 11 ↔ False by decide, ite_false, b28]
    push_cast; ring
  obtain ⟨w1, w2, w3, w4⟩ := hWb
  refine ⟨w3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Function.update_apply, bk 0 (by simp)]
  · simp [Function.update_apply, bk 1 (by simp)]
  · simp [Function.update_apply, bk 2 (by simp)]
  · simp [Function.update_apply, bk 5 (by simp)]
  · simp [Function.update_apply]
  · simp [Function.update_apply, hoff1] <;> ring
  · simp [Function.update_apply]
  · intro z hz
    show σb.mem z = σ.mem z
    rw [hoff1, hsz1] at hz
    have e : H*(s m*L) = L*s m*H := by ring
    rw [w1 z (by rw [e]; omega), hhm]
  · intro i hi
    show σb.mem _ = _ ∧ _
    rw [hoff1, show inB+(O+L*r m*H)+i = inB+O+L*r m*H+0+i by ring]
    rw [hsz1] at hi
    have hi' : i < H*(s m*L) := by rw [show H*(s m*L) = L*s m*H by ring]; exact hi
    have := w2 i hi'
    rw [Nat.add_zero, Nat.zero_add] at this
    refine ⟨this, ?_⟩
    have := w4 i hi'
    rwa [Nat.add_zero] at this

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
# L2 writer, outer tables, D2: the procedure
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam Finset

noncomputable section

theorem wbYTm_le {n : ℕ} {r s : ℕ → ℕ} (hr : ∀ p < n, 1 ≤ r p) (hs : ∀ p < n, 1 ≤ s p) {m : ℕ}
    (hm : m < n) : wbYTm n r s m ≤ 23*n+56+98*(wbPre s (m+1)*∏ p ∈ Ico m n, r p) := by
  unfold wbYTm
  rw [wbPre_succ, Finset.prod_eq_prod_Ico_succ_bot hm]
  have hL : 1 ≤ wbPre s m := wbPre_pos hs m hm.le
  have hH : 1 ≤ ∏ p ∈ Ico (m+1) n, r p := wbYH_pos hr (m+1)
  have h1 := hr m hm
  have h2 := hs m hm
  generalize wbPre s m = L at *
  generalize ∏ p ∈ Ico (m+1) n, r p = H at *
  generalize r m = a at *
  generalize s m = b at *
  have e1 : 1 ≤ H*b := Nat.mul_le_mul h2 hH |>.trans' (by norm_num) |>.trans (by rw [Nat.mul_comm])
  have e2 : 1 ≤ H*b*L := by nlinarith
  have e3 : 1 ≤ H*b*L*a := by nlinarith
  nlinarith

theorem wbY_clock {n : ℕ} {r s : ℕ → ℕ} (hr : ∀ p < n, 1 ≤ r p) (hs : ∀ p < n, 1 ≤ s p) :
    (∑ j ∈ range n, (1+wbYTm n r s j+7))+1+5+2+2+2+2 ≤ 100*(wbYCost n r s+(n+1)^2) := by
  have h : ∑ j ∈ range n, (1+wbYTm n r s j+7) ≤
      ∑ j ∈ range n, (23*n+64+98*(wbPre s (j+1)*∏ p ∈ Ico j n, r p)) :=
    Finset.sum_le_sum fun j hj => by
      have := wbYTm_le hr hs (Finset.mem_range.mp hj); omega
  have h2 : ∑ j ∈ range n, (23*n+64+98*(wbPre s (j+1)*∏ p ∈ Ico j n, r p)) =
      n*(23*n+64)+98*wbYCost n r s := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, ← Finset.mul_sum]; rfl
  nlinarith

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
theorem frontierL2WBVO_yates_done : stub_pi% @frontierL2WBVO_yates.stmt := by
  refine ⟨{ lib := wbYLib, entry := 0, C := 100, depth := 0, spec := ?_ }⟩
  intro base P hInst lim d mem live st n inB B r s mp A X hst hA hX hXl hsti hsp hdep hsw hw
  have E : WBYEnv lim mem live st n inB B r s mp A X := ⟨hst, hA, hX, hXl, hsti, hsp, hsw, hw⟩
  have hb0 : P[base+0]? = some wbYBody := by
    rw [hInst 0 (by simp [wbYLib])]; simp [wbYLib]
  have hrall : ∀ p < n, 1 ≤ r p := fun p hp => (hst p hp).2.2.2.2.2.2.1
  have hsall : ∀ p < n, 1 ≤ s p := fun p hp => (hst p hp).2.2.2.2.2.2.2.2.1
  have hspw : ∀ z, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => by
    have : (z : ℤ) ≤ lim.space := by exact_mod_cast hz
    omega
  have hSz0 : wbYSz n r s 0 = wbPre r n := wbYSz_zero n r s
  have hOut : wbYOff n r s n = wbYOut n r s := rfl
  have hspan : wbYOut n r s+wbPre s n = wbYSpan n r s := rfl
  have hoff0 : ∀ j, 1 ≤ j → wbYSz n r s 0 ≤ wbYOff n r s j := fun j hj => by
    have := wbYOff_mono n r s hj
    have e : wbYOff n r s 1 = wbYSz n r s 0 := by simp [wbYOff]
    omega
  refine IMeets.of_body hb0 ?_
  unfold wbYBody
  have hcl := wbY_clock hrall hsall
  refine IEnds.constThen (c := 1) (by omega) (by omega) ?_
  refine IEnds.movThen (by omega) ?_
  refine IEnds.movThen (by omega) ?_
  refine IEnds.seq ((∑ j ∈ range n, (1+wbYTm n r s j+7))+1+5) (Q₁ := fun σ' r' =>
      live ⊆ r' ∧ σ'.loc 11 = ((inB+wbYOff n r s n : ℕ) : ℤ) ∧
      (∀ z, (z < inB+wbYSz n r s 0 ∨ inB+wbYOff n r s n+wbYSz n r s n ≤ z) → σ'.mem z = mem z) ∧
      ∀ i < wbYSz n r s n, σ'.mem (inB+wbYOff n r s n+i) = wbYst r s A X n i ∧
        ((inB+wbYOff n r s n+i : ℕ) : ℤ) ∈ r') ?_ ?_ (by omega)
  · refine IEnds.forVar (fun j σ' r' => live ⊆ r' ∧ σ'.loc 0 = st ∧ σ'.loc 1 = n ∧ σ'.loc 2 = inB ∧
        σ'.loc 4 = wbPre s j ∧ σ'.loc 11 = ((inB+wbYOff n r s j : ℕ) : ℤ) ∧
        σ'.loc 28 = ((st+16*j : ℕ) : ℤ) ∧
        (∀ z, (z < inB+wbYSz n r s 0 ∨ inB+wbYOff n r s j+wbYSz n r s j ≤ z) → σ'.mem z = mem z) ∧
        ∀ i < wbYSz n r s j, σ'.mem (inB+wbYOff n r s j+i) = wbYst r s A X j i ∧
          ((inB+wbYOff n r s j+i : ℕ) : ℤ) ∈ r') n (fun j => wbYTm n r s j) ?_ ?_ ?_ ?_
      (hspw n (by have h1 := E.hsp; have h2 := E.hsti; omega))
      (by simp [Expr.cost])
    · refine ⟨subset_rfl, by simp [Function.update_apply, frame], by simp [Function.update_apply, frame],
        by simp [Function.update_apply, frame], by simp [Function.update_apply, wbPre],
        by simp [Function.update_apply, frame, wbYOff], by simp [Function.update_apply, frame],
        fun z _ => rfl, fun i hi => ?_⟩
      rw [hSz0] at hi
      obtain ⟨x1, -⟩ := hX i hi
      refine ⟨by simp [wbYOff, wbYst, x1], ?_⟩
      have := hXl i (by omega) (by exact_mod_cast hi)
      simpa [wbYOff] using this
    · rintro j σ' r' hj hc ⟨hl, h0, h1, h2, h4, h11, h28, hfr, hY⟩
      have hS := wbYm_iends (P := P) (d := d) (σ := σ') (rl := r') E hj h0 h1 h4 hc h11 h28 hl
        (fun z hz => hfr z (Or.inl (by omega))) hY
      refine hS.mono le_rfl ?_
      rintro σ'' r'' ⟨hl', k0, k1, k2, k5, k4, k11, k28, hfr', hY'⟩
      refine ⟨by rw [k5, hc], ?_⟩
      refine ⟨hl.trans hl', by simp [Function.update_apply, k0, h0], by simp [Function.update_apply, k1, h1],
        by simp [Function.update_apply, k2, h2], by simp [Function.update_apply, k4],
        by simp [Function.update_apply, k11], by simp [Function.update_apply, k28], fun z hz => ?_, hY'⟩
      have e1 := wbYOff_succ n r s j
      have e2 := hoff0 (j+1) (by omega)
      show σ''.mem z = mem z
      rcases hz with hz|hz
      · rw [hfr' z (Or.inl (by omega))]; exact hfr z (Or.inl hz)
      · rw [hfr' z (Or.inr hz)]
        have := wbYOff_add_le (n := n) r s (show j+1 ≤ n by omega)
        exact hfr z (Or.inr (by omega))
    · rintro σ' r' hc ⟨hl, -, -, -, -, h11, -, hfr, hY⟩
      exact ⟨hl, h11, hfr, hY⟩
    · rintro j σ' r' hj hc ⟨-, -, h1, -⟩
      exact ⟨trivial, by simp [Expr.val, h1], trivial⟩
  · rintro σ' r' ⟨hl, h11, hfr, hY⟩
    refine IEnds.setLast ((inB+wbYOut n r s : ℕ) : ℤ) trivial (by simp [Expr.val, h11, hOut]) trivial
      (by simp only [Expr.cost]; omega) ?_
    refine ⟨by simp [Function.update_apply], hl, fun z hz => ?_, fun i h0 hi => ?_, fun i hi => ?_⟩
    · show σ'.mem z = mem z
      rw [← hspan] at hz
      exact hfr z (by rw [hSz0, hOut, wbYSz_last]; omega)
    · rw [wbYSz_last, hOut] at hY
      have := (hY i.toNat (by omega)).2
      convert this using 1
      push_cast; omega
    · rw [wbYSz_last, hOut] at hY
      show σ'.mem _ = _
      rw [(hY i hi).1]
      exact wbYst_eq_yates A X hrall hsall i hi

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
# L2 writer, outer tables: one rare set (`Dg`), the program

Body, frame `[k, W, of, t, rem, cap, jf, mt, rbase, mul, b0, stride, a]`:
```
v13 := 2k ; v14 := a+16·v13 (digits) ; v15 := v14+v13 (fill) ; v16 := of·k ; v17 := 3-of
v18 := D0 [k,W,of,t,jf,mt,a] ; v18 := D1 [a,v13,k,W,t,rem,cap,v16,v17,rbase,mul,v14,v15]
v18 := D2 [a,v13,v15] ; v18 := D3 [a,v13,v18,b0,stride,v14] ; v0 := 0
```
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

def wbJBody (p0 p1 p2 p3 : ℕ) : Stmt :=
  .set 13 (v 0 +' v 0) ;; .set 14 (v 12 +' k 16 *' v 13) ;; .set 15 (v 14 +' v 13) ;;
  .set 16 (v 2 *' v 0) ;; .set 17 (k 3 -' v 2) ;;
  .call p0 [v 0, v 1, v 2, v 3, v 6, v 7, v 12] 18 ;;
  .call p1 [v 12, v 13, v 0, v 1, v 3, v 4, v 5, v 16, v 17, v 8, v 9, v 14, v 15] 18 ;;
  .call p2 [v 12, v 13, v 15] 18 ;;
  .call p3 [v 12, v 13, v 18, v 10, v 11, v 14] 18 ;;
  .set 0 (k 0)

def wbJLib (D0 : WBSites) (D1 : WBFill) (D2 : WBYates) (D3 : WBEmit) (base : ℕ) : Program :=
  [wbJBody (base+1+D0.entry) (base+1+(D0.lib (base+1)).length+D1.entry)
    (base+1+(D0.lib (base+1)).length+(D1.lib (base+1+(D0.lib (base+1)).length)).length+D2.entry)
    (base+1+(D0.lib (base+1)).length+(D1.lib (base+1+(D0.lib (base+1)).length)).length+
      (D2.lib (base+1+(D0.lib (base+1)).length+(D1.lib (base+1+(D0.lib (base+1)).length)).length)).length+
      D3.entry)] ++
  D0.lib (base+1) ++ D1.lib (base+1+(D0.lib (base+1)).length) ++
  D2.lib (base+1+(D0.lib (base+1)).length+(D1.lib (base+1+(D0.lib (base+1)).length)).length) ++
  D3.lib (base+1+(D0.lib (base+1)).length+(D1.lib (base+1+(D0.lib (base+1)).length)).length+
    (D2.lib (base+1+(D0.lib (base+1)).length+(D1.lib (base+1+(D0.lib (base+1)).length)).length)).length)




theorem wbj_inst_seg {P : Program} {b : ℕ} {pre sub post : Program}
    (h : Installed P b (pre ++ sub ++ post)) : Installed P (b+pre.length) sub := by
  intro i hi
  have := h (pre.length+i) (by simp; omega)
  rw [show b+(pre.length+i) = b+pre.length+i by omega] at this
  rw [this, List.append_assoc, List.getElem?_append_right (by omega), List.getElem?_append_left
    (by simpa using hi)]
  simp

theorem wbJLib_installed (D0 : WBSites) (D1 : WBFill) (D2 : WBYates) (D3 : WBEmit) {P : Program} {base : ℕ}
    (h : Installed P base (wbJLib D0 D1 D2 D3 base)) :
    P[base+0]? = some (wbJBody (base+1+D0.entry) (base+1+(D0.lib (base+1)).length+D1.entry)
    (base+1+(D0.lib (base+1)).length+(D1.lib (base+1+(D0.lib (base+1)).length)).length+D2.entry)
    (base+1+(D0.lib (base+1)).length+(D1.lib (base+1+(D0.lib (base+1)).length)).length+
      (D2.lib (base+1+(D0.lib (base+1)).length+(D1.lib (base+1+(D0.lib (base+1)).length)).length)).length+
      D3.entry)) ∧
    Installed P (base+1) (D0.lib (base+1)) ∧
    Installed P (base+1+(D0.lib (base+1)).length) (D1.lib (base+1+(D0.lib (base+1)).length)) ∧
    Installed P (base+1+(D0.lib (base+1)).length+(D1.lib (base+1+(D0.lib (base+1)).length)).length)
      (D2.lib (base+1+(D0.lib (base+1)).length+(D1.lib (base+1+(D0.lib (base+1)).length)).length)) ∧
    Installed P (base+1+(D0.lib (base+1)).length+(D1.lib (base+1+(D0.lib (base+1)).length)).length+
        (D2.lib (base+1+(D0.lib (base+1)).length+(D1.lib (base+1+(D0.lib (base+1)).length)).length)).length)
      (D3.lib (base+1+(D0.lib (base+1)).length+(D1.lib (base+1+(D0.lib (base+1)).length)).length+
        (D2.lib (base+1+(D0.lib (base+1)).length+(D1.lib (base+1+(D0.lib (base+1)).length)).length)).length)) := by
  unfold wbJLib at h
  generalize wbJBody _ _ _ _ = s0 at h ⊢
  generalize D0.lib (base+1) = l0 at h ⊢
  generalize D1.lib (base+1+l0.length) = l1 at h ⊢
  generalize D2.lib (base+1+l0.length+l1.length) = l2 at h ⊢
  generalize D3.lib (base+1+l0.length+l1.length+l2.length) = l3 at h ⊢
  refine ⟨?_,?_,?_,?_,?_⟩
  · have := h 0 (by simp)
    simpa using this
  · have := wbj_inst_seg (pre := [s0]) (sub := l0) (post := l1 ++ l2 ++ l3) (by simpa using h)
    simpa using this
  · have := wbj_inst_seg (pre := [s0] ++ l0) (sub := l1) (post := l2 ++ l3) (by simpa using h)
    simp only [List.length_append, List.length_singleton] at this
    rw [show base+(1+l0.length) = base+1+l0.length by omega] at this
    exact this
  · have := wbj_inst_seg (pre := [s0] ++ l0 ++ l1) (sub := l2) (post := l3) (by simpa using h)
    simp only [List.length_append, List.length_singleton] at this
    rw [show base+(1+l0.length+l1.length) = base+1+l0.length+l1.length by omega] at this
    exact this
  · have := wbj_inst_seg (pre := [s0] ++ l0 ++ l1 ++ l2) (sub := l3) (post := []) (by simpa using h)
    simp only [List.length_append, List.length_singleton] at this
    rw [show base+(1+l0.length+l1.length+l2.length) = base+1+l0.length+l1.length+l2.length by omega] at this
    exact this

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables: one rare set (`Dg`), the proof
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

set_option maxHeartbeats 8000000 in
theorem frontierL2WBVO_J_of_done : stub_pi% @frontierL2WBVO_J_of.stmt := by
  intro D0 D1 D2 D3
  refine ⟨{
    lib := wbJLib D0 D1 D2 D3
    entry := 0
    C := D0.C+2*D1.C+8*D2.C+D3.C+200
    depth := max (max D0.depth D1.depth) (max D2.depth D3.depth)+1
    spec := ?_ }⟩
  intro base P hInst lim d mem live k W t rem cap jf mt rbase mul b0 stride a Bd opp J hk hW5 ht hrem
    hcap hJ hJL hMat hmul hR hstr hcode hjf hmt hsp hdep hsw hwd
  obtain ⟨hb0, hI0, hI1, hI2, hI3⟩ := wbJLib_installed D0 D1 D2 D3 hInst
  have hW : W ≤ k := by omega
  obtain ⟨hF1, hF2, hF3, hF4, hF5, hF6⟩ := wbm_siteFacts_done opp t J hk hW ht
  obtain ⟨hC1, hC2, hC3, hC4⟩ := wbm_costD_done opp t J hk hW5 ht
  obtain ⟨hw1, hw2, hw3, hw4, hw5⟩ := wbj_word k Bd hk
  have hdep' : d+(max (max D0.depth D1.depth) (max D2.depth D3.depth)+1) ≤ lim.depth := hdep
  have hdd : d < lim.depth := by omega
  have hArD : 70*k+8+16^k ≤ wbArD k := by
    unfold wbArD
    have : 16^k ≤ (2*k+1)*16^k := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hP12 : 12^k ≤ 16^k := Nat.pow_le_pow_left (by norm_num) k
  have hPr : wbPre (fun p => wbRin (wbCls k W opp t J p)) (2*k) ≤ 16^k := hF6.trans hP12
  have hE : wbPre (wbReS k W opp t) (2*k) = wbQ k W := hC3
  have h4k : (4:ℕ)^(2*k) = 16^k := by rw [pow_mul]; norm_num
  have hwc : ∀ x : ℕ, x ≤ wbWord k Bd → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hwd
  obtain ⟨Y0, hY0⟩ : ∃ Y0, Y0 = (wbQ k W+1)*(2*k+1) := ⟨_, rfl⟩
  have hY1 : 1 ≤ Y0 := by rw [hY0]; nlinarith
  have hkY : k+1 ≤ Y0 := by rw [hY0]; nlinarith
  refine IMeets.of_body hb0 ?_
  unfold wbJBody
  refine IEnds.mono (T := D0.C*Y0+2*(D1.C*Y0)+8*(D2.C*Y0)+D3.C*Y0+100) ?_ ?_ (fun _ _ h => h)
  swap
  · have : (D0.C+2*D1.C+8*D2.C+D3.C+200)*((wbQ k W+1)*(2*k+1)) =
      D0.C*Y0+2*(D1.C*Y0)+8*(D2.C*Y0)+D3.C*Y0+200*Y0 := by rw [hY0]; ring
    show _ ≤ (D0.C+2*D1.C+8*D2.C+D3.C+200)*((wbQ k W+1)*(2*k+1))
    rw [this] <;> omega
  set r : ℕ → ℕ := fun p => wbRin (wbCls k W opp t J p) with hr
  set s : ℕ → ℕ := fun p => wbRout (wbCls k W opp t J p) with hs
  set lo : ℕ → ℕ := fun p => wbLo (wbCls k W opp t J p) with hlo
  have hA1 : a+34*k+wbPre r (2*k) ≤ lim.space := by omega
  have hA0 : a+34*k ≤ lim.space := by omega
  have hA2 : (a:ℤ)+34*k ≤ lim.space := by exact_mod_cast hA0
  have hsw' : (lim.space : ℤ) ≤ lim.word := hsw
  have hspw : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  -- v13 := 2k
  refine IEnds.setToThen (((2*k : ℕ)) : ℤ) ⟨?_,?_⟩ (reads_reg rfl) ?_ ?_
  · simp [Expr.Safe, Expr.val, Op.eval, frame, abs_le] <;> omega
  · simp [Expr.val, frame] <;> omega
  · simp [Expr.cost] <;> omega
  -- v14 := a+16·v13
  refine IEnds.setToThen (((a+32*k : ℕ)) : ℤ) ⟨?_,?_⟩ (reads_reg rfl) ?_ ?_
  · simp [Expr.Safe, Expr.val, Op.eval, frame, setLocal, abs_le] <;> omega
  · simp [Expr.val, frame, setLocal] <;> omega
  · simp [Expr.cost] <;> omega
  -- v15 := v14+v13
  refine IEnds.setToThen (((a+34*k : ℕ)) : ℤ) ⟨?_,?_⟩ (reads_reg rfl) ?_ ?_
  · simp [Expr.Safe, Expr.val, Op.eval, frame, setLocal, abs_le] <;> omega
  · simp [Expr.val, frame, setLocal] <;> omega
  · simp [Expr.cost] <;> omega
  -- v16 := of·k
  refine IEnds.setToThen ((((if opp then k else 0 : ℕ)) : ℕ) : ℤ) ⟨?_,?_⟩ (reads_reg rfl) ?_ ?_
  · cases opp <;> simp [Expr.Safe, Expr.val, Op.eval, frame, setLocal, abs_le] <;> omega
  · cases opp <;> simp [Expr.val, frame, setLocal]
  · simp [Expr.cost] <;> omega
  -- v17 := 3-of
  refine IEnds.setToThen ((((if opp then 2 else 3 : ℕ)) : ℕ) : ℤ) ⟨?_,?_⟩ (reads_reg rfl) ?_ ?_
  · cases opp <;> simp [Expr.Safe, Expr.val, Op.eval, frame, setLocal, abs_le] <;> omega
  · cases opp <;> simp [Expr.val, frame, setLocal]
  · simp [Expr.cost] <;> omega
  -- D0
  have h0 := D0.spec (base+1) P hI0 lim (d+1) mem live k W t jf mt a opp J hk hW ht hJ hJL (by omega)
    (by omega) (by omega) (by omega) hsw (hwc _ hw1)
  have h0' := h0.mono (T' := D0.C*Y0) (Nat.mul_le_mul_left _ hkY) (fun _ _ _ h => h)
  refine IEnds.callToThen h0' ⟨?_,?_⟩ ?_ hdd ?_ ?_
  · intro y hy
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Expr.Safe]
  · simp [Expr.val, frame, setLocal]
  · intro y hy
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact reads_reg rfl
  · simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  rintro ret₀ μ₁ live₁ ⟨hL1, hF1m, hTab⟩
  -- the site table
  have hS : ∀ p < 2*k, μ₁ (a+16*p) = (r p : ℤ) ∧ μ₁ (a+16*p+1) = (s p : ℤ) ∧
      μ₁ (a+16*p+2) = (wbReS k W opp t p : ℤ) ∧ μ₁ (a+16*p+3) = (lo p : ℤ) ∧
      μ₁ (a+16*p+4) = (wbOmega k p : ℤ) ∧ μ₁ (a+16*p+5) = (wbCmS k W opp t p : ℤ) ∧
      μ₁ (a+16*p+6) = (wbYm k W opp t J p : ℤ) ∧ μ₁ (a+16*p+7) = (wbSg k W opp t J p : ℤ) ∧
      μ₁ (a+16*p+8) = ((mt+16*wbCls k W opp t J p : ℕ) : ℤ) ∧
      (∀ i < 9, ((a+16*p+i : ℕ) : ℤ) ∈ live₁) := by
    intro p hp
    obtain ⟨hl,m0,m1,m2,m3,m4,m5,m6,m7,m8⟩ := hTab p hp
    exact ⟨m0,m1,m2,m3,m4,m5,m6,m7,m8,hl⟩
  have hSr : ∀ p < 2*k, 1 ≤ r p ∧ r p ≤ 4 ∧ 1 ≤ s p ∧ s p ≤ 4 ∧ 1 ≤ wbReS k W opp t p ∧
      wbReS k W opp t p ≤ 4 ∧ wbCls k W opp t J p < 6 := by
    intro p hp
    obtain ⟨c0,c1,c2,c3,c4,c5,c6⟩ := hF1 p hp
    exact ⟨c1,c2,c3,c4,c5,c6,c0⟩
  have hRd : ∀ j < wbPre r (2*k), rbase+wbLsum (2*k) r lo (wbOmega k) j*mul < a ∧
      ((rbase+wbLsum (2*k) r lo (wbOmega k) j*mul : ℕ) : ℤ) ∈ live ∧
      |mem (rbase+wbLsum (2*k) r lo (wbOmega k) j*mul)| ≤ Bd := fun j hj =>
    let h := hR _ (hF2 j hj)
    ⟨h.2.2, h.1, h.2.1⟩
  have hw1D : Bd+(if opp then 2 else 3)+2^16*(2*k+1) ≤ wbWord k Bd := by
    have : (if opp then 2 else 3) ≤ 3 := by split_ifs <;> omega
    exact le_trans (Nat.add_le_add_right (Nat.add_le_add_left this Bd) _) hw2
  -- D1
  have h1 := D1.spec (base+1+(D0.lib (base+1)).length) P hI1 lim (d+1) μ₁ live₁ a (2*k) k W t rem cap
    (if opp then k else 0) (if opp then 2 else 3) rbase mul (a+32*k) (a+34*k) Bd r lo (wbOmega k)
    (fun p hp => by
      obtain ⟨m0,-,-,m3,m4,-,-,-,-,hl⟩ := hS p hp
      obtain ⟨c1,c2,-⟩ := hSr p hp
      exact ⟨m0,m3,m4,hl 0 (by norm_num),hl 3 (by norm_num),hl 4 (by norm_num),c1,c2⟩)
    hmul (fun p _ => by show wbLo (wbCls k W opp t J p) ≤ 4; unfold wbLo; split_ifs <;> omega)
    hk hW ht (by split_ifs <;> omega) hrem hcap
    (fun j hj => by
      obtain ⟨c1,c2,c3⟩ := hRd j hj
      refine ⟨hL1 c2,by omega,?_⟩
      rw [hF1m _ (Or.inl c1)]; exact c3)
    (by omega) (by omega) hA1 (by omega) hsw
    (hwc (Bd+(if opp then 2 else 3)+2^16*(2*k+1)) hw1D)
  have hT1 : (wbPre r (2*k)+1)*(2*k+1)*(W+1) ≤ 2*Y0 := by
    rw [hY0]; exact hC1.trans (le_of_eq (by ring))
  have h1' := h1.mono (T' := 2*(D1.C*Y0)) (by
      calc _ ≤ D1.C*(2*Y0) := Nat.mul_le_mul_left _ hT1
        _ = _ := by ring) (fun _ _ _ h => h)
  refine IEnds.callToThen h1' ⟨?_,?_⟩ ?_ hdd ?_ ?_
  · intro y hy
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Expr.Safe]
  · simp [Expr.val, frame, setLocal]
  · intro y hy
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact reads_reg rfl
  · simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  rintro ret₁ μ₂ live₂ ⟨hL2, hF2m, hD2s, hFill⟩
  have hM2 : ∀ z < a+32*k, μ₂ z = μ₁ z := fun z hz => hF2m z (Or.inl hz)
  have hRd1 : ∀ j < wbPre r (2*k), |μ₁ (rbase+wbLsum (2*k) r lo (wbOmega k) j*mul)| ≤ Bd := by
    intro j hj
    obtain ⟨c1,-,c3⟩ := hRd j hj
    rw [hF1m _ (Or.inl c1)]; exact c3
  have hXb : ∀ j < wbPre r (2*k), |wbFillG (2*k) k W t rem (if opp then k else 0)
      (if opp then 2 else 3) r lo (wbOmega k) (fun L => μ₁ (rbase+L*mul)) j| ≤ Bd := fun j hj =>
    wbj_fill_abs _ _ _ _ _ _ _ _ _ _ _ _ _ (hRd1 j hj)
  have hT2 : wbYCost (2*k) r s+(2*k+1)^2 ≤ 8*Y0 := by
    rw [hY0]; exact hC2.trans (le_of_eq (by ring))
  have hYS : a+34*k+wbYSpan (2*k) r s ≤ lim.space := by omega
  -- D2
  have h2 := D2.spec (base+1+(D0.lib (base+1)).length+(D1.lib (base+1+(D0.lib (base+1)).length)).length)
    P hI2 lim (d+1) μ₂ live₂ a (2*k) (a+34*k) Bd r s (fun p => mt+16*wbCls k W opp t J p)
    (fun p o c => wbMat (wbCls k W opp t J p) o c)
    (fun j => wbFillG (2*k) k W t rem (if opp then k else 0) (if opp then 2 else 3) r lo (wbOmega k)
      (fun L => μ₁ (rbase+L*mul)) j)
    (fun p hp => by
      obtain ⟨m0,m1,-,-,-,-,-,-,m8,hl⟩ := hS p hp
      obtain ⟨c1,c2,c3,c4,-⟩ := hSr p hp
      have e1 : a+16*p < a+32*k := by omega
      have e2 : a+16*p+1 < a+32*k := by omega
      have e3 : a+16*p+8 < a+32*k := by omega
      refine ⟨by rw [hM2 _ e1]; exact m0, by rw [hM2 _ e2]; exact m1, by rw [hM2 _ e3]; exact m8,
        ?_, ?_, ?_, c1, c2, c3, c4⟩
      · exact hL2 (hl 0 (by norm_num))
      · exact hL2 (hl 1 (by norm_num))
      · exact hL2 (hl 8 (by norm_num)))
    (fun p hp => by
      obtain ⟨c1,c2,c3,c4,-,-,c7⟩ := hSr p hp
      refine ⟨by omega, fun o ho c hc => ?_⟩
      have hlt : 16*wbCls k W opp t J p+4*o+c < 96 := by omega
      obtain ⟨hm1,hm2⟩ := hMat _ hlt
      have e : mt+16*wbCls k W opp t J p+4*o+c = mt+(16*wbCls k W opp t J p+4*o+c) := by omega
      rw [e]
      refine ⟨?_,?_,wbm_mat_abs_done _ _ _⟩
      · rw [hM2 _ (by omega), hF1m _ (Or.inl (by omega)), hm1]
        have := wbm_matList_done (wbCls k W opp t J p) o c c7 (by omega) (by omega)
        rw [← this]
      · exact hL2 (hL1 hm2))
    (fun j hj => ⟨by rw [hFill j hj], hXb j hj⟩) hD2s (by omega) hYS (by omega) hsw
    (hwc _ (by rw [h4k]; exact hw3))
  have h2' := h2.mono (T' := 8*(D2.C*Y0)) (by
      calc _ ≤ D2.C*(8*Y0) := Nat.mul_le_mul_left _ hT2
        _ = _ := by ring) (fun _ _ _ h => h)
  refine IEnds.callToThen h2' ⟨?_,?_⟩ ?_ hdd ?_ ?_
  · intro y hy
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
    rcases hy with rfl|rfl|rfl <;> simp [Expr.Safe]
  · simp [Expr.val, frame, setLocal]
  · intro y hy
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
    rcases hy with rfl|rfl|rfl <;> exact reads_reg rfl
  · simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  rintro ret₂ μ₃ live₃ ⟨hret, hL3, hF3m, hD3s, hY⟩
  subst hret
  have hM3 : ∀ z < a+32*k, μ₃ z = μ₁ z := fun z hz => by
    rw [hF3m z (Or.inl (by omega)), hM2 z hz]
  have hT3 : (wbPre (wbReS k W opp t) (2*k)+1)*(2*k+1) ≤ Y0 := by
    rw [hE, hY0]
  have hAb : ∀ p o d, |wbMat (wbCls k W opp t J p) o d| ≤ 1 := fun p o d => wbm_mat_abs_done _ _ _
  have hYSe : wbYSpan (2*k) r s = wbYOut (2*k) r s+wbPre s (2*k) := rfl
  -- D3
  have h3 := D3.spec (base+1+(D0.lib (base+1)).length+(D1.lib (base+1+(D0.lib (base+1)).length)).length+
      (D2.lib (base+1+(D0.lib (base+1)).length+(D1.lib (base+1+(D0.lib (base+1)).length)).length)).length)
    P hI3 lim (d+1) μ₃ live₃ a (2*k) (a+34*k+wbYOut (2*k) r s) b0 stride (a+32*k)
    (wbReS k W opp t) (wbCmS k W opp t) (wbYm k W opp t J) (wbSg k W opp t J)
    (fun p hp => by
      obtain ⟨-,-,m2,-,-,m5,m6,m7,-,hl⟩ := hS p hp
      obtain ⟨-,-,-,-,c5,c6,-⟩ := hSr p hp
      have e2 : a+16*p+2 < a+32*k := by omega
      have e5 : a+16*p+5 < a+32*k := by omega
      have e6 : a+16*p+6 < a+32*k := by omega
      have e7 : a+16*p+7 < a+32*k := by omega
      refine ⟨by rw [hM3 _ e2]; exact m2, by rw [hM3 _ e5]; exact m5, by rw [hM3 _ e6]; exact m6,
        by rw [hM3 _ e7]; exact m7, fun i hi _ => hL3 (hL2 (hl i (by omega))), c5, c6⟩)
    (fun u hu => hcode _ (hF3 u hu)) hstr (fun u hu u' hu' h => hF4 u hu u' hu' h)
    (fun u hu => by
      have hlt := hF5 u hu
      have hYb := hY _ hlt
      refine ⟨?_, by omega, by omega, ?_⟩
      · have := hD3s ((wbLin (2*k) (wbReS k W opp t) (wbYm k W opp t J) u : ℕ) : ℤ) (by positivity)
          (by exact_mod_cast hlt)
        push_cast at this ⊢
        exact this
      · rw [hYb]
        refine le_trans (wbm_yatesBound_done (2*k) r s (fun p o c => wbMat (wbCls k W opp t J p) o c) _ Bd
          hAb hXb _) ?_
        exact hwc _ (le_trans (Nat.mul_le_mul_right Bd hF6) hw4))
    (by omega) (by omega) (by omega) hsw (hwc _ (by simpa using hw5))
  have h3' := h3.mono (T' := D3.C*Y0) (Nat.mul_le_mul_left _ hT3) (fun _ _ _ h => h)
  refine IEnds.callToThen h3' ⟨?_,?_⟩ ?_ hdd ?_ ?_
  · intro y hy
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Expr.Safe]
  · simp [Expr.val, frame, setLocal]
  · intro y hy
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl <;> exact reads_reg rfl
  · simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  rintro ret₃ μ₄ live₄ ⟨hL4, hF4m, hE4⟩
  have hw0 : (0:ℤ) ≤ lim.word := le_trans (Int.natCast_nonneg _) hsw
  refine IEnds.setTo 0 ⟨by simpa [Expr.Safe] using hw0,by simp [Expr.val]⟩ (reads_reg rfl)
    (by simp [Expr.cost] <;> omega) ?_
  dsimp only
  refine ⟨hL1.trans (hL2.trans (hL3.trans hL4)),?_,?_⟩
  · intro z hz
    have h4 : μ₄ z = μ₃ z := by
      refine hF4m z ?_
      rcases hz with ⟨hz1,hz2⟩|hz
      · exact Or.inl ⟨by omega, fun u hu => hz2 _ (hF3 u hu)⟩
      · exact Or.inr (by omega)
    rw [h4]
    rcases hz with ⟨hz1,hz2⟩|hz
    · rw [hM3 z (by omega), hF1m z (Or.inl hz1)]
    · rw [hF3m z (Or.inr (by omega)), hF2m z (Or.inr (by omega)), hF1m z (Or.inr (by omega))]
  · intro u hu
    obtain ⟨hl,hv⟩ := hE4 u hu
    refine ⟨hl,?_⟩
    change μ₄ (b0+stride*wbLin (2*k) (wbReS k W opp t) (wbCmS k W opp t) u) = _
    rw [hv, hY _ (hF5 u hu)]
    unfold wbVal
    dsimp only
    congr 1
    refine wbj_yates_congr _ _ _ _ _ _ _ fun j hj => ?_
    refine wbj_fill_congr _ _ _ _ _ _ _ _ _ _ _ _ _ ?_
    rw [hF1m _ (Or.inl (hRd j hj).1)]

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables, C: the code of the graded rare-set visitor

Registers: `0 k, 1 W, 2 of, 3 t, 4 rem, 5 mt, 6 rbase, 7 mul, 8 b00, 9 stride, 10 a` (the frame),
`11 cap, 12 j, 13 jf (= a+W), 14 a' (= a+2W+4), 15 c, 16 more, 17 i, 18 tmp`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam Finset

noncomputable section

/-- The cap `rem*W/k` by counting. -/
def wbCCap : Stmt :=
  .set 11 (k 0) ;; .set 18 (v 4 *' v 1) ;;
  .while ((v 11 +' k 1) *' v 0 <' v 18 +' k 1) (.set 11 (v 11 +' k 1) ;; .skip)

/-- One rare set: flags, call, next subset. -/
def wbCInner (pStep pJ : ℕ) : Stmt :=
  Stmt.for 17 (v 1) (.store (v 13 +' v 17) (k 0) ;; .skip) ;;
  Stmt.for 17 (v 12) (.set 18 (M (v 10 +' v 17)) ;; .store (v 13 +' v 18) (k 1) ;; .skip) ;;
  .set 18 (v 8 +' v 15) ;;
  .call pJ [v 0, v 1, v 2, v 3, v 4, v 11, v 13, v 5, v 6, v 7, v 18, v 9, v 14] 18 ;;
  .set 15 (v 15 +' k 1) ;;
  .call pStep [v 12, v 1, v 10] 16

/-- One size. -/
def wbCOuter (pSuf pStep pJ : ℕ) : Stmt :=
  .call pSuf [v 12, v 10, k 0] 18 ;; .set 16 (k 1) ;;
  .while (k 0 <' v 16) (wbCInner pStep pJ) ;; .set 12 (v 12 +' k 1) ;; .skip

def wbCBody (pSuf pStep pJ : ℕ) : Stmt :=
  .set 13 (v 10 +' v 1) ;; .set 14 (v 13 +' (v 1 +' k 4)) ;; wbCCap ;;
  .set 12 (k 0) ;; .set 15 (k 0) ;;
  .while (v 12 <' v 11 +' k 1) (wbCOuter pSuf pStep pJ) ;; .set 0 (k 0)

def wbCLib (Dj : WBJ) (base : ℕ) : Program :=
  [wbCBody (base+1) (base+3) (base+4+Dj.entry), selectorSubsetSuffixBody, selectorSubsetPivotBody,
    selectorSubsetStepBody (base+2) (base+1)] ++ Dj.lib (base+4)

/-- The register list. -/
def wbCFr (k W ob t rem mt rb mul b00 stride a cap j jf ap c more i tmp : ℤ) : List ℤ :=
  [k, W, ob, t, rem, mt, rb, mul, b00, stride, a, cap, j, jf, ap, c, more, i, tmp]

theorem wbCLib_installed (Dj : WBJ) {P : Program} {base : ℕ} (h : Installed P base (wbCLib Dj base)) :
    P[base+0]? = some (wbCBody (base+1) (base+3) (base+4+Dj.entry)) ∧
    P[base+1]? = some selectorSubsetSuffixBody ∧ P[base+2]? = some selectorSubsetPivotBody ∧
    P[base+3]? = some (selectorSubsetStepBody (base+2) (base+1)) ∧
    Installed P (base+4) (Dj.lib (base+4)) := by
  unfold wbCLib at h
  refine ⟨?_,?_,?_,?_,?_⟩
  · have := h 0 (by simp); simpa using this
  · have := h 1 (by simp); simpa using this
  · have := h 2 (by simp); simpa using this
  · have := h 3 (by simp); simpa using this
  · intro i hi
    have := h (4+i) (by simp; omega)
    rw [show base+(4+i) = base+4+i by omega] at this
    rw [this, List.getElem?_append_right (by simp)]
    simp

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam Finset

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 4000000 in
theorem wbC_zero_iends {μ : ℕ → ℤ} {r : Set ℤ} {k W rem mt rb mul b00 stride a jf : ℕ}
    {ob t x11 x12 x14 x15 x16 x17 x18 : ℤ} (hsp : jf+W ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw16 : (16 : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for 17 (v 1) (.store (v 13 +' v 17) (Light.k 0) ;; .skip))
      ⟨frame (wbCFr k W ob t rem mt rb mul b00 stride a x11 x12 (jf : ℕ) x14 x15 x16 x17 x18), μ⟩ r
      (40*W+20)
      fun σ' r' => (∃ y17 : ℤ, σ'.loc = frame (wbCFr k W ob t rem mt rb mul b00 stride a x11 x12
          (jf : ℕ) x14 x15 x16 y17 x18)) ∧ WrR jf (fun _ => 0) 0 W μ σ'.mem r r' := by
  have hnw : (W : ℤ) ≤ lim.word := by
    have : (W : ℤ) ≤ lim.space := by exact_mod_cast (show W ≤ lim.space by omega)
    omega
  refine IEnds.for (fun j σ' r' => (∃ y17 : ℤ, σ'.loc = frame (wbCFr k W ob t rem mt rb mul b00 stride a
      x11 x12 (jf : ℕ) x14 x15 x16 y17 x18)) ∧ WrR jf (fun _ => 0) 0 j μ σ'.mem r r') W 13 ?_ ?_ ?_ ?_ hnw
    (by simp [Expr.cost]; omega)
  · refine ⟨⟨0, ?_⟩, WrR.zero⟩
    simp [wbCFr, update_frame_setLocal]
  · rintro j σ' r' hj hc ⟨⟨y17, hloc⟩, hW⟩
    obtain ⟨loc, mem⟩ := σ'
    simp only at hloc hc
    subst hloc
    simp [frame, wbCFr] at hc
    unfold wbCFr
    have hdj : ((jf+j : ℕ) : ℤ) ≤ lim.word := by
      have : ((jf+j : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show jf+j ≤ lim.space by omega)
      omega
    d0store (jf+j) (0 : ℤ)
    refine IEnds.skip ⟨hc, ⟨j+1, ?_⟩, ?_⟩
    · show Function.update _ 17 _ = _
      rw [update_frame_setLocal]
      simp [wbCFr]
    · exact wbD3_wr_step 0 rfl hW
  · intro σ' r' _ h
    exact h
  · rintro j σ' r' hj hc ⟨⟨y17, hl⟩, -⟩
    exact ⟨trivial, by simp [Expr.val, hl, wbCFr, frame], trivial⟩

theorem wbC_exists_succ (jf j : ℕ) (A : ℕ → ℕ) (z : ℕ) :
    (∃ i < j+1, z = jf + A i) ↔ (∃ i < j, z = jf + A i) ∨ z = jf + A j := by
  constructor
  · rintro ⟨i, hi, h⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h' | rfl
    · exact Or.inl ⟨i, h', h⟩
    · exact Or.inr h
  · rintro (⟨i, hi, h⟩ | h)
    · exact ⟨i, by omega, h⟩
    · exact ⟨j, by omega, h⟩

set_option maxHeartbeats 4000000 in
theorem wbC_setflags_iends {μ : ℕ → ℤ} {r : Set ℤ} {k W rem mt rb mul b00 stride a jf j : ℕ}
    {ob t x11 x14 x15 x16 x17 x18 : ℤ} (A : ℕ → ℕ) (hjf : jf = a+W) (hj : j ≤ W)
    (hA : ∀ i < j, μ (a+i) = A i ∧ A i < W ∧ ((a+i : ℕ) : ℤ) ∈ r) (hsp : jf+W ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw16 : (16 : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for 17 (v 12) (.set 18 (M (v 10 +' v 17)) ;; .store (v 13 +' v 18) (Light.k 1) ;; .skip))
      ⟨frame (wbCFr k W ob t rem mt rb mul b00 stride a x11 j (jf : ℕ) x14 x15 x16 x17 x18), μ⟩ r
      (40*j+20)
      fun σ' r' => (∃ y17 y18 : ℤ, σ'.loc = frame (wbCFr k W ob t rem mt rb mul b00 stride a x11 j
          (jf : ℕ) x14 x15 x16 y17 y18)) ∧
        (∀ z, σ'.mem z = if ∃ i < j, z = jf + A i then 1 else μ z) ∧ r ⊆ r' ∧
        ∀ i < j, ((jf + A i : ℕ) : ℤ) ∈ r' := by
  have hnw : (j : ℤ) ≤ lim.word := by
    have : (j : ℤ) ≤ lim.space := by exact_mod_cast (show j ≤ lim.space by omega)
    omega
  refine IEnds.for (fun n σ' r' => (∃ y17 y18 : ℤ, σ'.loc = frame (wbCFr k W ob t rem mt rb mul b00 stride a
      x11 j (jf : ℕ) x14 x15 x16 y17 y18)) ∧
        (∀ z, σ'.mem z = if ∃ i < n, z = jf + A i then 1 else μ z) ∧ r ⊆ r' ∧
        ∀ i < n, ((jf + A i : ℕ) : ℤ) ∈ r') j 20 ?_ ?_ ?_ ?_ hnw
    (by simp [Expr.cost]; omega)
  · refine ⟨⟨0, x18, ?_⟩, fun z => by simp, le_rfl, fun i hi => absurd hi (by omega)⟩
    simp [wbCFr, update_frame_setLocal]
  · rintro n σ' r' hn hc ⟨⟨y17, y18, hloc⟩, hmem, hr, hlive⟩
    obtain ⟨loc, mem⟩ := σ'
    simp only at hloc hc hmem
    subst hloc
    simp [frame, wbCFr] at hc
    subst hc
    obtain ⟨hAn, hAW, hAr⟩ := hA n hn
    have hmn : mem (a+n) = A n := by
      rw [hmem, if_neg, hAn]
      rintro ⟨i, hi, h⟩; omega
    have hl := wbD3_ld2 (lim := lim) (σ := ⟨frame (wbCFr k W ob t rem mt rb mul b00 stride a x11 j (jf : ℕ) x14 x15 x16 (n : ℕ) y18), mem⟩)
      (r := r') (a := 10) (b := 17) (A := a) (B := n) (by simp [wbCFr, frame]) (by simp [wbCFr, frame])
      (by omega) hsw (hr hAr)
    have hAj : ((jf + A n : ℕ) : ℤ) ≤ lim.word := by
      have : ((jf + A n : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show jf + A n ≤ lim.space by omega)
      omega
    unfold wbCFr at hl ⊢
    refine IEnds.setToThen ((A n : ℕ) : ℤ) ⟨hl.1, by rw [hl.2.1]; exact hmn⟩ hl.2.2 (by simp [Expr.cost]) ?_
    simp only [setLocal]
    d0store (jf + A n) (1 : ℤ)
    refine IEnds.skip ⟨by simp [frame], ⟨(n+1 : ℕ), ((A n : ℕ) : ℤ), ?_⟩, ?_, ?_, ?_⟩
    · show Function.update _ 17 _ = _
      rw [update_frame_setLocal]
      simp [wbCFr]
    · intro z
      show Function.update mem (jf + A n) 1 z = _
      by_cases hz : z = jf + A n
      · subst hz
        simp only [Function.update_self]
        rw [if_pos ⟨n, by omega, rfl⟩]
      · rw [Function.update_of_ne hz, hmem]
        simp only [wbC_exists_succ, hz, or_false]
    · exact hr.trans (Set.subset_insert _ _)
    · intro i hi
      by_cases h : i = n
      · subst h; exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (hlive i (by omega))
  · intro σ' r' _ h
    exact h
  · rintro n σ' r' hn hc ⟨⟨y17, y18, hl⟩, -⟩
    exact ⟨trivial, by simp [Expr.val, hl, wbCFr, frame], trivial⟩

set_option maxHeartbeats 4000000 in
theorem wbC_flags_then {μ : ℕ → ℤ} {r : Set ℤ} {k W rem mt rb mul b00 stride a jf j : ℕ}
    {ob t x11 x14 x15 x16 x17 x18 : ℤ} (A : ℕ → ℕ) (hjf : jf = a+W) (hj : j ≤ W)
    (hA : ∀ i < j, μ (a+i) = A i ∧ A i < W ∧ ((a+i : ℕ) : ℤ) ∈ r) (hsp : jf+W ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw16 : (16 : ℤ) ≤ lim.word) {s : Stmt}
    {Q : State → Set ℤ → Prop} {T : ℕ} (hT : 80*W+60 ≤ T)
    (hs : ∀ σ' r', ((∃ y17 y18 : ℤ, σ'.loc = frame (wbCFr k W ob t rem mt rb mul b00 stride a x11 j
          (jf : ℕ) x14 x15 x16 y17 y18)) ∧
        (∀ x < W, σ'.mem (jf+x) = if ∃ i < j, A i = x then 1 else 0) ∧
        (∀ z, (z < jf ∨ jf+W ≤ z) → σ'.mem z = μ z) ∧ r ⊆ r' ∧ ∀ x < W, ((jf + x : ℕ) : ℤ) ∈ r') →
        IEnds lim P d s σ' r' (T-(80*W+60)) Q) :
    IEnds lim P d (Stmt.for 17 (v 1) (.store (v 13 +' v 17) (Light.k 0) ;; .skip) ;;
        (Stmt.for 17 (v 12) (.set 18 (M (v 10 +' v 17)) ;; .store (v 13 +' v 18) (Light.k 1) ;; .skip) ;; s))
      ⟨frame (wbCFr k W ob t rem mt rb mul b00 stride a x11 j (jf : ℕ) x14 x15 x16 x17 x18), μ⟩ r T Q := by
  refine IEnds.seq (40*W+20) (wbC_zero_iends (k := k) (W := W) (rem := rem) (mt := mt) (rb := rb)
    (mul := mul) (b00 := b00) (stride := stride) (a := a) (jf := jf) (x12 := (j : ℤ)) (hsp := hsp) hsw hw16) ?_ (by omega)
  rintro σ1 r1 ⟨⟨y17, hl1⟩, hZ1, hZ2, hZ3, hZ4⟩
  obtain ⟨loc1, mem1⟩ := σ1
  simp only [Nat.add_zero] at hl1 hZ1 hZ2 hZ3 hZ4
  subst hl1
  refine IEnds.seq (40*j+20) (wbC_setflags_iends (μ := mem1) (r := r1) (k := k) (W := W) (rem := rem) (mt := mt)
    (rb := rb) (mul := mul) (b00 := b00) (stride := stride) (a := a) (jf := jf) (j := j) A hjf hj ?_ hsp hsw hw16) ?_ (by omega)
  · intro i hi
    obtain ⟨h1, h2, h3⟩ := hA i hi
    refine ⟨?_, h2, hZ3 h3⟩
    rw [hZ1 _ (Or.inl (by omega))]; exact h1
  · rintro σ' r' ⟨hl, hm, hr, hlv⟩
    refine IEnds.mono (hs σ' r' ⟨hl, fun x hx => ?_, fun z hz => ?_, hZ3.trans hr, fun x hx => ?_⟩) (by omega) (fun _ _ h => h)
    · rw [hm, hZ2 x hx]
      simp only [Nat.add_left_cancel_iff, eq_comm]
    · rw [hm, if_neg, hZ1 z hz]
      rintro ⟨i, hi, h⟩
      obtain ⟨-, h2, -⟩ := hA i hi
      omega
    · by_cases hx' : ∃ i < j, A i = x
      · obtain ⟨i, hi, h⟩ := hx'
        have := hlv i hi
        rwa [h] at this
      · exact hr (hZ4 x hx)

end

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam Finset

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 4000000 in
theorem wbC_cap_iends {μ : ℕ → ℤ} {r : Set ℤ} {k W rem mt rb mul b00 stride a : ℕ}
    {ob t : ℤ} {x11 x12 x13 x14 x15 x16 x17 x18 : ℤ} (hk : 1 ≤ k)
    (hKW : ((rem*W+k+2 : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d wbCCap
      ⟨frame (wbCFr k W ob t rem mt rb mul b00 stride a x11 x12 x13 x14 x15 x16 x17 x18), μ⟩ r
      (30*(rem*W/k)+60)
      fun σ' r' => σ'.loc = frame (wbCFr k W ob t rem mt rb mul b00 stride a ((rem*W/k : ℕ) : ℤ)
        x12 x13 x14 x15 x16 x17 ((rem*W : ℕ) : ℤ)) ∧ σ'.mem = μ ∧ r' = r := by
  have hw0 : (0 : ℤ) ≤ lim.word := le_trans (Int.natCast_nonneg _) hKW
  have hKW' : (rem : ℤ)*W + k + 2 ≤ lim.word := by exact_mod_cast hKW
  have hkw : (k : ℤ) ≤ lim.word := by omega
  have hrw : (rem : ℤ)*W ≤ lim.word := by
    have : (0 : ℤ) ≤ k := by positivity
    omega
  obtain ⟨n, hn⟩ : ∃ n, rem*W/k = n := ⟨_, rfl⟩
  have hlt : ∀ i, i < n → (i+1)*k ≤ rem*W := fun i hi =>
    (Nat.le_div_iff_mul_le (by omega)).mp (by omega)
  have hge : rem*W < (n+1)*k := by
    by_contra h
    have := (Nat.le_div_iff_mul_le (by omega : 0 < k)).mpr (not_lt.mp h)
    omega
  have hnk : n*k ≤ rem*W := by rw [← hn]; exact Nat.div_mul_le_self _ _
  rw [hn]
  unfold wbCCap wbCFr
  d0set (0 : ℤ)
  d0set (((rem*W : ℕ)) : ℤ)
  refine IEnds.mono (IEnds.while (c := (v 11 +' Light.k 1) *' v 0 <' v 18 +' Light.k 1)
    (fun i σ' r' => σ'.loc = frame (wbCFr k W ob t rem mt rb mul b00 stride a (i : ℤ)
        x12 x13 x14 x15 x16 x17 ((rem*W : ℕ) : ℤ)) ∧ σ'.mem = μ ∧ r' = r) n 12
    ⟨?_, rfl, rfl⟩ ?_ ?_) ?_ (fun _ _ h => h)
  · simp [wbCFr, frame]
  · rintro i σ' r' hi ⟨hl, hm, hr⟩
    obtain ⟨loc, mem⟩ := σ'
    simp only at hl hm hr
    subst hl hm hr
    have hle' : (((i+1)*k : ℕ) : ℤ) ≤ ((rem*W : ℕ) : ℤ) := by exact_mod_cast hlt i hi
    have hnn : (0 : ℤ) ≤ ((i+1)*k : ℕ) := by positivity
    push_cast at hle' hnn
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [Cond.Safe, Expr.Safe, Expr.val, Op.eval, wbCFr, frame, abs_le, -abs_mul]
      push_cast
      have hk1 : (1 : ℤ) ≤ k := by exact_mod_cast hk
      have hin : (i : ℤ) + 1 ≤ (rem : ℤ)*W := by nlinarith
      have hrw0 : (0 : ℤ) ≤ (rem : ℤ)*W := by positivity
      refine ⟨⟨⟨?_,?_,?_⟩,?_,?_⟩,?_,?_,?_⟩ <;> nlinarith
    · simp [Cond.Holds, Expr.val, Op.eval, wbCFr, frame]
      push_cast; nlinarith
    · simp [OracleNativeConditionReads, OracleNativeExpressionReads]
    · have hk1 : (1 : ℤ) ≤ k := by exact_mod_cast hk
      have hin : (i : ℤ) + 1 ≤ (rem : ℤ)*W := by nlinarith
      have hrw0 : (0 : ℤ) ≤ (rem : ℤ)*W := by positivity
      unfold wbCFr
      d0set ((i+1 : ℕ) : ℤ)
      refine IEnds.skip ⟨?_, rfl, rfl⟩
      simp [wbCFr]
  · rintro σ' r' ⟨hl, hm, hr⟩
    obtain ⟨loc, mem⟩ := σ'
    simp only at hl hm hr
    subst hl hm hr
    have hle' : ((rem*W : ℕ) : ℤ) < (((n+1)*k : ℕ) : ℤ) := by exact_mod_cast hge
    have hnn : (0 : ℤ) ≤ ((n+1)*k : ℕ) := by positivity
    have hdk' : ((n*k : ℕ) : ℤ) ≤ ((rem*W : ℕ) : ℤ) := by exact_mod_cast hnk
    push_cast at hle' hnn hdk'
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [Cond.Safe, Expr.Safe, Expr.val, Op.eval, wbCFr, frame, abs_le, -abs_mul]
      push_cast
      have hk1 : (1 : ℤ) ≤ k := by exact_mod_cast hk
      have hin : (n : ℤ) ≤ (rem : ℤ)*W := by nlinarith
      have hrw0 : (0 : ℤ) ≤ (rem : ℤ)*W := by positivity
      refine ⟨⟨⟨?_,?_,?_⟩,?_,?_⟩,?_,?_,?_⟩ <;> nlinarith
    · simp [Cond.Holds, Expr.val, Op.eval, wbCFr, frame]
      push_cast; nlinarith
    · simp [OracleNativeConditionReads, OracleNativeExpressionReads]
    · exact ⟨by simp [wbCFr], rfl, rfl⟩
  · simp [Cond.cost, Expr.cost]; omega

end

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam Finset

noncomputable section

/-- The hypotheses of the `WBTD` spec, bundled. -/
structure WBCCtx (lim : Limits) (mem : ℕ → ℤ) (live : Set ℤ)
    (k W t rem mt rbase mul b00 stride a Bd : ℕ) : Prop where
  hk : 1 ≤ k
  h5 : 5*W ≤ k
  ht : t < k
  hrem : rem ≤ k
  hmat : WBMatAt mem live mt
  hmul : 1 ≤ mul
  hdat : ∀ L < 12^k, ((rbase+L*mul : ℕ) : ℤ) ∈ live ∧ |mem (rbase+L*mul)| ≤ Bd ∧ rbase+L*mul < a
  hstr : 2^W ≤ stride
  hcode : ∀ code < 4^(2*k), ∀ c < 2^W, b00+c+stride*code < a
  hmt : mt+96 ≤ a
  hd1 : ∀ code < 4^(2*k), ∀ c < 2^W, ∀ i < 96, mt+i ≠ b00+c+stride*code
  hd2 : ∀ L < 12^k, ∀ code < 4^(2*k), ∀ c < 2^W, rbase+L*mul ≠ b00+c+stride*code
  hsp : a+wbArC k W ≤ lim.space
  hsw : (lim.space : ℤ) ≤ lim.word
  hword : ((wbWord k Bd : ℕ) : ℤ) ≤ lim.word

/-- One finished rare set. -/
def wbCDone (k W : ℕ) (opp : Bool) (t rem rbase mul b00 stride : ℕ) (mem0 μ : ℕ → ℤ) (r : Set ℤ)
    (j q : ℕ) : Prop :=
  ∀ u < wbE k W opp t, ((b00+(l2wcPre W j+q)+stride*wbCode k W opp t u : ℕ) : ℤ) ∈ r ∧
    μ (b00+(l2wcPre W j+q)+stride*wbCode k W opp t u) =
      wbVal k W opp t rem (wbJof W j q) (fun L => mem0 (rbase+L*mul)) u

/-- The scribbling frame. -/
def wbCMem (k W : ℕ) (b00 stride a : ℕ) (mem0 μ : ℕ → ℤ) : Prop :=
  ∀ z, ((z < a ∧ ∀ code < 4^(2*k), ∀ c < 2^W, z ≠ b00+c+stride*code) ∨ a+wbArC k W ≤ z) →
    μ z = mem0 z

theorem wbC_pre_le (W j : ℕ) (hj : j ≤ W) : l2wcPre W (j+1) ≤ 2^W := by
  unfold l2wcPre
  calc ∑ i ∈ Finset.range (j+1), W.choose i ≤ ∑ i ∈ Finset.range (W+1), W.choose i :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    _ = 2^W := Nat.sum_range_choose W

theorem wbC_pre_succ (W j : ℕ) : l2wcPre W (j+1) = l2wcPre W j + W.choose j := by
  unfold l2wcPre; rw [Finset.sum_range_succ]

theorem wbC_cell_ne {b00 stride c1 c2 x y W : ℕ} (hs : 2^W ≤ stride) (h1 : c1 < 2^W)
    (h2 : c2 < 2^W) (hne : c1 ≠ c2) : b00+c1+stride*x ≠ b00+c2+stride*y := by
  intro h
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · have : stride*(x+1) ≤ stride*y := Nat.mul_le_mul_left _ hxy
    nlinarith
  · subst hxy; omega
  · have : stride*(y+1) ≤ stride*x := Nat.mul_le_mul_left _ hxy
    nlinarith

theorem wbC_done_keep {k W : ℕ} {opp : Bool} {t rem rbase mul b00 stride : ℕ} {mem0 μ μ' : ℕ → ℤ}
    {r r' : Set ℤ} {j q : ℕ} (hr : r ⊆ r') (hD : wbCDone k W opp t rem rbase mul b00 stride mem0 μ r j q)
    (hm : ∀ u < wbE k W opp t,
      μ' (b00+(l2wcPre W j+q)+stride*wbCode k W opp t u) = μ (b00+(l2wcPre W j+q)+stride*wbCode k W opp t u)) :
    wbCDone k W opp t rem rbase mul b00 stride mem0 μ' r' j q := fun u hu =>
  ⟨hr (hD u hu).1, by rw [hm u hu]; exact (hD u hu).2⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam Finset

noncomputable section

theorem wbC_Jof_eq {W j : ℕ} (hj : j ≤ W) (q x : ℕ) :
    wbJof W j q x = decide (∃ i < j, (selectorSubsetSequence hj q).coords i = x) := by
  unfold wbJof wbChCo
  rw [dif_pos hj]
  simp [Finset.mem_range]

theorem wbC_pre_mono (W : ℕ) {a b : ℕ} (h : a ≤ b) : l2wcPre W a ≤ l2wcPre W b := by
  unfold l2wcPre
  exact Finset.sum_le_sum_of_subset (Finset.range_mono h)

theorem wbC_cnum_lt {W j q : ℕ} (hj : j ≤ W) (hq : q < W.choose j) : l2wcPre W j + q < 2^W := by
  have := wbC_pre_le W j hj
  rw [wbC_pre_succ] at this
  omega

theorem wbC_cnum_ne {W j q j' q' : ℕ} (hj : j' < j) (hq : q' < W.choose j') :
    l2wcPre W j' + q' < l2wcPre W j := by
  have := wbC_pre_mono W (show j'+1 ≤ j by omega)
  rw [wbC_pre_succ] at this
  omega

theorem wbC_seq_valid {W j : ℕ} (hj : j ≤ W) (t i : ℕ) (hi : i < j) :
    (selectorSubsetSequence hj t).coords i < W :=
  (selectorSubsetSequence hj t).coords_valid.1 i hi

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam Finset

noncomputable section

/-- The emitted value depends on the data only at the roots. -/
theorem wbC_val_congr {k W : ℕ} (opp : Bool) {t rem : ℕ} (J : ℕ → Bool) (R₁ R₂ : ℕ → ℤ) (u : ℕ)
    (hk : 1 ≤ k) (hW : W ≤ k) (ht : t < k) (h : ∀ L < 12^k, R₁ L = R₂ L) :
    wbVal k W opp t rem J R₁ u = wbVal k W opp t rem J R₂ u := by
  obtain ⟨-, hF2, -⟩ := wbm_siteFacts_done (W := W) opp t J hk hW ht
  unfold wbVal
  dsimp only
  congr 1
  refine wbj_yates_congr _ _ _ _ _ _ _ fun j hj => ?_
  exact wbj_fill_congr _ _ _ _ _ _ _ _ _ _ _ _ _ (h _ (hF2 j hj))

/-- The invariant of the inner loop, before subset `tt` of size `j`. -/
def wbCInv (k W t rem mt rb mul b00 stride a : ℕ) (opp : Bool) (mem0 : ℕ → ℤ) (live0 : Set ℤ)
    (j : ℕ) (hj : j ≤ W) (tt : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  (∃ y17 y18 : ℤ, σ.loc = frame (wbCFr k W (if opp then 1 else 0) t rem mt rb mul b00 stride a
      ((rem*W/k : ℕ) : ℤ) j ((a+W : ℕ) : ℤ) ((a+2*W+4 : ℕ) : ℤ) ((l2wcPre W j+tt : ℕ) : ℤ)
      (if tt < W.choose j then 1 else 0) y17 y18)) ∧
  (∀ i < j, σ.mem (a+i) = (((selectorSubsetSequence hj tt).coords i : ℕ) : ℤ)) ∧
  wbCMem k W b00 stride a mem0 σ.mem ∧ live0 ⊆ r ∧ oracleLightDenseSpan r a j ∧
  (∀ j' < j, ∀ q < W.choose j', wbCDone k W opp t rem rb mul b00 stride mem0 σ.mem r j' q) ∧
  (∀ q < tt, wbCDone k W opp t rem rb mul b00 stride mem0 σ.mem r j q)

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
theorem wbC_visit_iends (Dj : WBJ) {base : ℕ} (hJ : Installed P (base+4) (Dj.lib (base+4)))
    (hSuffix : P[base+1]? = some selectorSubsetSuffixBody)
    (hPivot : P[base+2]? = some selectorSubsetPivotBody)
    (hStep : P[base+3]? = some (selectorSubsetStepBody (base+2) (base+1)))
    {mem0 : ℕ → ℤ} {live0 : Set ℤ} {k W t rem mt rb mul b00 stride a Bd : ℕ} {opp : Bool}
    (hc : WBCCtx lim mem0 live0 k W t rem mt rb mul b00 stride a Bd)
    (hdep : d + Dj.depth + 3 ≤ lim.depth) {j : ℕ} (hj : j ≤ W) {tt : ℕ} (htt : tt < W.choose j)
    {σ : State} {r : Set ℤ} (hI : wbCInv k W t rem mt rb mul b00 stride a opp mem0 live0 j hj tt σ r) :
    IEnds lim P d (wbCInner (base+3) (base+4+Dj.entry)) σ r
      (Dj.C*((wbQ k W+1)*(2*k+1))+200*W+500)
      (wbCInv k W t rem mt rb mul b00 stride a opp mem0 live0 j hj (tt+1)) := by
  obtain ⟨⟨y17, y18, hloc⟩, hco, hmem, hlive, hdense, hdone1, hdone2⟩ := hI
  obtain ⟨loc, mem⟩ := σ
  simp only at hloc hco hmem hdone1 hdone2
  subst hloc
  have hk1 := hc.hk
  have hsw := hc.hsw
  have hkw : (k : ℤ) ≤ lim.word := by
    have h := hc.hword
    unfold wbWord at h
    push_cast at h
    have : (k : ℤ) < 16^(k+1) := by exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 16) : k+1 < 16^(k+1)).trans' (by omega)
    nlinarith [pow_pos (by norm_num : (0:ℤ) < 16) (k+1), (Nat.cast_nonneg (α := ℤ) Bd), (Nat.cast_nonneg (α := ℤ) k)]
  have hw16 : (16 : ℤ) ≤ lim.word := by
    have h := hc.hword
    unfold wbWord at h
    push_cast at h
    have h1 : (16 : ℤ) ≤ 16^(k+1) := by
      calc (16:ℤ) = 16^1 := by norm_num
        _ ≤ 16^(k+1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (0 : ℤ) ≤ Bd := Nat.cast_nonneg _
    have h3 : (0 : ℤ) ≤ 2^17*((k:ℤ)+1) := by positivity
    nlinarith
  have hsp2 : a+W+W ≤ lim.space := by have := hc.hsp; unfold wbArC wbArD at this; omega
  have hA : ∀ i < j, mem (a+i) = (((selectorSubsetSequence hj tt).coords i : ℕ) : ℤ) ∧
      (selectorSubsetSequence hj tt).coords i < W ∧ ((a+i : ℕ) : ℤ) ∈ r := fun i hi =>
    ⟨hco i hi, wbC_seq_valid hj tt i hi, by simpa using hdense i (by omega) (by exact_mod_cast hi)⟩
  unfold wbCInner
  refine wbC_flags_then (lim := lim) (P := P) (d := d) (μ := mem) (r := r) (k := k) (W := W)
    (rem := rem) (mt := mt) (rb := rb) (mul := mul) (b00 := b00) (stride := stride) (a := a)
    (jf := a+W) (j := j) (ob := (if opp then 1 else 0)) (t := t) (x11 := ((rem*W/k : ℕ) : ℤ))
    (x14 := ((a+2*W+4 : ℕ) : ℤ)) (x15 := ((l2wcPre W j+tt : ℕ) : ℤ))
    (x16 := (if tt < W.choose j then 1 else 0)) (x17 := y17) (x18 := y18)
    (fun i => (selectorSubsetSequence hj tt).coords i) rfl hj hA (by omega) hc.hsw hw16 (by omega) ?_
  rintro ⟨loc1, mem1⟩ r1 ⟨⟨z17, z18, hl1⟩, hfl, hF1, hr1, hlv1⟩
  simp only at hl1 hfl hF1
  subst hl1
  have hcn := wbC_cnum_lt hj htt
  have hcode0 := hc.hcode 0 (by positivity) (l2wcPre W j+tt) hcn
  have hb0 : b00+(l2wcPre W j+tt) < a := by simpa [add_assoc] using hcode0
  have haw : (a : ℤ) ≤ lim.word := by
    have : (a : ℤ) ≤ lim.space := by exact_mod_cast (show a ≤ lim.space by have := hc.hsp; omega)
    omega
  have hb0w : (b00 : ℤ) + ((l2wcPre W j : ℕ) : ℤ) + tt ≤ lim.word := by
    have : ((b00+(l2wcPre W j+tt) : ℕ) : ℤ) ≤ a := by exact_mod_cast hb0.le
    push_cast at this; omega
  have hread : ∀ z, z < a → (∀ code < 4^(2*k), ∀ c < 2^W, z ≠ b00+c+stride*code) → mem1 z = mem0 z := by
    intro z hz hne
    rw [hF1 z (Or.inl (by omega))]
    exact hmem z (Or.inl ⟨hz, hne⟩)
  unfold wbCFr
  have hflags : ∀ x < W, mem1 (a+W+x) = if wbJof W j tt x then 1 else 0 := by
    intro x hx
    rw [hfl x hx, wbC_Jof_eq hj]
    by_cases h : ∃ i < j, (selectorSubsetSequence hj tt).coords i = x <;> simp [h]
  have hspan : oracleLightDenseSpan r1 ((a+W : ℕ) : ℤ) (W : ℤ) := by
    intro i h0 h1
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have := hlv1 n (by omega)
    rw [← Nat.cast_add]; exact_mod_cast this
  have hmat : WBMatAt mem1 r1 mt := by
    intro i hi
    obtain ⟨h1, h2⟩ := hc.hmat i hi
    refine ⟨?_, hr1 (hlive (h2))⟩
    rw [hread (mt+i) (by have := hc.hmt; omega) (fun code hcd c hc' => hc.hd1 code hcd c hc' i hi), h1]
  have hdat : ∀ L < 12^k, ((rb+L*mul : ℕ) : ℤ) ∈ r1 ∧ |mem1 (rb+L*mul)| ≤ Bd ∧ rb+L*mul < a+2*W+4 := by
    intro L hL
    obtain ⟨h1, h2, h3⟩ := hc.hdat L hL
    refine ⟨hr1 (hlive h1), ?_, by omega⟩
    rw [hread _ h3 (fun code hcd c hc' => hc.hd2 L hL code hcd c hc')]
    exact h2
  have hcodeJ : ∀ code < 4^(2*k), (b00+(l2wcPre W j+tt))+stride*code < a+2*W+4 := fun code hcd => by
    have := hc.hcode code hcd (l2wcPre W j+tt) hcn
    omega
  have hstr1 : 1 ≤ stride := le_trans (Nat.one_le_two_pow) hc.hstr
  have hspJ := Dj.spec (base+4) P hJ lim (d+1) mem1 r1 k W t rem (rem*W/k) (a+W) mt rb mul
    (b00+(l2wcPre W j+tt)) stride (a+2*W+4) Bd opp (wbJof W j tt)
    hc.hk hc.h5 hc.ht hc.hrem rfl hflags hspan hmat hc.hmul hdat hstr1 hcodeJ (by omega)
    (by have := hc.hmt; omega) (by have := hc.hsp; unfold wbArC at this; omega) (by omega) hsw hc.hword
  d0set (((b00+(l2wcPre W j+tt) : ℕ)) : ℤ)
  refine IEnds.callToThen (hspJ.mono le_rfl (fun _ _ _ h => h)) ⟨?_, ?_⟩ ?_ (by omega) ?_ ?_
  · intro e he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial
  · simp [Expr.val, frame, setLocal]
  · intro e he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [OracleNativeExpressionReads]
  · simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  rintro ret μ2 r2 ⟨hr12, hF2, hE2⟩
  have hcellA : ∀ code < 4^(2*k), ∀ c < 2^W, b00+c+stride*code < a := hc.hcode
  have hm2c : ∀ z, a ≤ z → z < a+2*W+4 → μ2 z = mem1 z := by
    intro z h1 h2
    refine hF2 z (Or.inl ⟨h2, fun code hcd => ?_⟩)
    have := hcellA code hcd (l2wcPre W j+tt) hcn
    omega
  have hm2hi : ∀ z, a+wbArC k W ≤ z → μ2 z = mem1 z := by
    intro z h1
    refine hF2 z (Or.inr ?_)
    unfold wbArC at h1; omega
  have hm2cell : ∀ c1 < 2^W, c1 ≠ l2wcPre W j+tt → ∀ code < 4^(2*k),
      μ2 (b00+c1+stride*code) = mem1 (b00+c1+stride*code) := by
    intro c1 h1 hne code hcd
    refine hF2 _ (Or.inl ⟨by have := hcellA code hcd c1 h1; omega, fun code' hcd' => ?_⟩)
    have := wbC_cell_ne (b00 := b00) (stride := stride) (x := code) (y := code') hc.hstr h1 hcn hne
    omega
  have hm1cell : ∀ c1 < 2^W, ∀ code < 4^(2*k), mem1 (b00+c1+stride*code) = mem (b00+c1+stride*code) := by
    intro c1 h1 code hcd
    refine hF1 _ (Or.inl ?_)
    have := hcellA code hcd c1 h1
    omega
  have hstr_a : stride < a := by
    have := hc.hcode 1 (by have : 1 < 4^(2*k) := Nat.one_lt_pow (by omega) (by norm_num); exact this) 0 (Nat.one_le_two_pow)
    omega
  have hcw : ((l2wcPre W j : ℕ) : ℤ) + tt + 1 ≤ lim.word := by
    have h1 : l2wcPre W j + tt + 1 ≤ a := by have := hc.hstr; omega
    have : ((l2wcPre W j + tt + 1 : ℕ) : ℤ) ≤ a := by exact_mod_cast h1
    push_cast at this; omega
  -- the sequence facts
  have hav : ∀ i < j, (selectorSubsetSequence hj tt).coords i < W := fun i hi => wbC_seq_valid hj tt i hi
  have haS : ∀ i < j, (selectorSubsetSequence hj (tt+1)).coords i =
      if selectorSubsetPivot (selectorSubsetSequence hj tt).coords W j j = 0 ∨
          i < selectorSubsetPivot (selectorSubsetSequence hj tt).coords W j j-1
        then (selectorSubsetSequence hj tt).coords i
      else (selectorSubsetSequence hj tt).coords (selectorSubsetPivot (selectorSubsetSequence hj tt).coords W j j-1)+1+
        (i-(selectorSubsetPivot (selectorSubsetSequence hj tt).coords W j j-1)) :=
    fun i hi => selectorSubsetSequence_step hj htt hi
  have haE : selectorSubsetPivot (selectorSubsetSequence hj tt).coords W j j = 0 ↔ ¬ tt+1 < W.choose j :=
    selectorSubsetSequence_stop hj htt
  have hA2 : ∀ i < j, μ2 (a+i) = (((selectorSubsetSequence hj tt).coords i : ℕ) : ℤ) := by
    intro i hi
    rw [hm2c _ (by omega) (by omega), hF1 _ (Or.inl (by omega))]
    exact hco i hi
  have hspan2 : oracleLightDenseSpan r2 (a : ℤ) (j : ℤ) := fun i h0 h1 =>
    hr12 (hr1 (hdense i h0 h1))
  d0set (((l2wcPre W j+(tt+1) : ℕ)) : ℤ)
  have hone : (1 : ℤ) ≤ lim.word := by omega
  have hWw : (W : ℤ) ≤ lim.word := by
    have : (W : ℤ) ≤ lim.space := by exact_mod_cast (show W ≤ lim.space by have := hc.hsp; omega)
    omega
  refine IEnds.callTo (l2wc_step_imeets (d := d+1) (k := j) (n := W) (ptr := a) (μ := μ2) (r := r2)
    (fun i => (selectorSubsetSequence hj tt).coords i) hStep hPivot hSuffix hA2 hav hj
    (by have := hc.hsp; omega) hWw hsw hone (by omega) hspan2) ⟨?_, ?_⟩ ?_ (by omega) ?_ ?_
  · intro e he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl|rfl|rfl <;> trivial
  · simp [Expr.val, frame, setLocal]
  · intro e he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl|rfl|rfl <;> simp [OracleNativeExpressionReads]
  · simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  rintro ret3 μ3 r3 ⟨hst, hr23, hd3⟩
  dsimp only at hst
  have hcodeT : ∀ u < wbE k W opp t, wbCode k W opp t u < 4^(2*k) := fun u hu =>
    (wbm_siteFacts_done (W := W) opp t (fun _ => false) hk1 (by have := hc.h5; omega) hc.ht).2.2.1 u hu
  have hK3 : ∀ z, (z < a ∨ a+j ≤ z) → μ3 z = μ2 z := by
    intro z hz
    by_cases hq : selectorSubsetPivot (selectorSubsetSequence hj tt).coords W j j = 0
    · rw [if_pos hq] at hst; rw [hst.2]
    · rw [if_neg hq] at hst; exact hst.2.2 z (by simp only [Outside]; omega)
  have hret : ret3 = (if tt+1 < W.choose j then 1 else 0) := by
    by_cases hq : selectorSubsetPivot (selectorSubsetSequence hj tt).coords W j j = 0
    · rw [if_pos hq] at hst; rw [hst.1, if_neg (haE.1 hq)]
    · rw [if_neg hq] at hst; rw [hst.1, if_pos (by by_contra h; exact hq (haE.2 h))]
  have hcoord3 : ∀ i < j, μ3 (a+i) = (((selectorSubsetSequence hj (tt+1)).coords i : ℕ) : ℤ) := by
    intro i hi
    rw [haS i hi]
    by_cases hq : selectorSubsetPivot (selectorSubsetSequence hj tt).coords W j j = 0
    · rw [if_pos hq] at hst
      rw [hst.2, if_pos (Or.inl hq)]; exact hA2 i hi
    · rw [if_neg hq] at hst
      rw [hst.2.1 i hi]
      by_cases hi' : i < selectorSubsetPivot (selectorSubsetSequence hj tt).coords W j j-1
      · simp [hq, hi']
      · simp [hq, hi']
  have hmz : ∀ z, (z < a ∧ ∀ code < 4^(2*k), z ≠ b00+(l2wcPre W j+tt)+stride*code) → μ3 z = mem z := by
    intro z ⟨hza, hnc⟩
    rw [hK3 z (Or.inl hza), hF2 z (Or.inl ⟨by omega, hnc⟩), hF1 z (Or.inl (by omega))]
  have hcell3 : ∀ c1 < 2^W, c1 ≠ l2wcPre W j+tt → ∀ code < 4^(2*k),
      μ3 (b00+c1+stride*code) = mem (b00+c1+stride*code) := by
    intro c1 h1 hne code hcd
    have := hcellA code hcd c1 h1
    rw [hK3 _ (Or.inl this), hm2cell c1 h1 hne code hcd, hm1cell c1 h1 code hcd]
  have hr3 : r ⊆ r3 := hr1.trans (hr12.trans hr23)
  unfold wbCInv
  refine ⟨⟨z17, ret, ?_⟩, hcoord3, ?_, hlive.trans hr3, hd3, ?_, ?_⟩
  · rw [hret]; simp [wbCFr, frame, setLocal]
  · intro z hz
    show μ3 z = mem0 z
    rcases hz with hz | hz
    · rw [hmz z ⟨hz.1, fun code hcd => hz.2 code hcd _ hcn⟩, hmem z (Or.inl hz)]
    · have h2 : a+j ≤ z := by unfold wbArC at hz; omega
      rw [hK3 z (Or.inr h2), hm2hi z hz, hF1 z (Or.inr (by unfold wbArC at hz; omega))]
      exact hmem z (Or.inr hz)
  · intro j' hj' q hq
    refine wbC_done_keep hr3 (hdone1 j' hj' q hq) fun u hu => ?_
    exact hcell3 _ (wbC_cnum_lt (by omega) hq) (by have := wbC_cnum_ne (W := W) (j := j) (q := 0) hj' hq; omega) _ (hcodeT u hu)
  · intro q hq
    by_cases hqt : q = tt
    · subst hqt
      intro u hu
      obtain ⟨hl2, hv2⟩ := hE2 u hu
      refine ⟨hr23 hl2, ?_⟩
      show μ3 _ = _
      rw [hK3 _ (Or.inl (by have := hcellA _ (hcodeT u hu) (l2wcPre W j+q) hcn; omega)), hv2]
      refine wbC_val_congr opp _ _ _ u hk1 (by have := hc.h5; omega) hc.ht fun L hL => ?_
      obtain ⟨-, -, h3⟩ := hc.hdat L hL
      rw [hread _ h3 (fun code hcd c hc' => hc.hd2 L hL code hcd c hc')]
    · refine wbC_done_keep hr3 (hdone2 q (by omega)) fun u hu => ?_
      exact hcell3 _ (by have := wbC_cnum_lt hj (show q < W.choose j by omega); exact this) (by omega) _ (hcodeT u hu)

end

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam Finset

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem wbC_inner_iends (Dj : WBJ) {base : ℕ} (hJ : Installed P (base+4) (Dj.lib (base+4)))
    (hSuffix : P[base+1]? = some selectorSubsetSuffixBody)
    (hPivot : P[base+2]? = some selectorSubsetPivotBody)
    (hStep : P[base+3]? = some (selectorSubsetStepBody (base+2) (base+1)))
    {mem0 : ℕ → ℤ} {live0 : Set ℤ} {k W t rem mt rb mul b00 stride a Bd : ℕ} {opp : Bool}
    (hc : WBCCtx lim mem0 live0 k W t rem mt rb mul b00 stride a Bd)
    (hdep : d + Dj.depth + 3 ≤ lim.depth) {j : ℕ} (hj : j ≤ W)
    {σ : State} {r : Set ℤ} (hI : wbCInv k W t rem mt rb mul b00 stride a opp mem0 live0 j hj 0 σ r) :
    IEnds lim P d (.while (Light.k 0 <' v 16) (wbCInner (base+3) (base+4+Dj.entry))) σ r
      (W.choose j*(Dj.C*((wbQ k W+1)*(2*k+1))+200*W+510)+10)
      (wbCInv k W t rem mt rb mul b00 stride a opp mem0 live0 j hj (W.choose j)) := by
  have hCpos : 0 < W.choose j := Nat.choose_pos hj
  have hone : (1 : ℤ) ≤ lim.word := by
    have := hc.hword; unfold wbWord at this
    have : (1:ℤ) ≤ 16^(k+1)*((Bd:ℤ)+1) := by
      have h1 : (1:ℤ) ≤ 16^(k+1) := one_le_pow₀ (by norm_num)
      have h2 : (1:ℤ) ≤ (Bd:ℤ)+1 := by have : (0:ℤ) ≤ Bd := Nat.cast_nonneg _; omega
      nlinarith
    push_cast at *; nlinarith [(Nat.cast_nonneg (α := ℤ) k)]
  refine IEnds.mono (IEnds.while (c := Light.k 0 <' v 16)
    (wbCInv k W t rem mt rb mul b00 stride a opp mem0 live0 j hj) (W.choose j)
    (Dj.C*((wbQ k W+1)*(2*k+1))+200*W+500) hI ?_ ?_) ?_ (fun _ _ h => h)
  · intro i σ' r' hi hIi
    have hv16 : σ'.loc 16 = 1 := by
      obtain ⟨⟨y17, y18, hl⟩, -⟩ := hIi
      rw [hl]; simp [wbCFr, frame, hi]
    refine ⟨⟨by simp [Expr.Safe]; omega, trivial⟩, ?_, ⟨trivial, trivial⟩, ?_⟩
    · simp [Cond.Holds, Expr.val, hv16]
    · exact wbC_visit_iends Dj hJ hSuffix hPivot hStep hc hdep hj hi hIi
  · intro σ' r' hIn
    have hv16 : σ'.loc 16 = 0 := by
      obtain ⟨⟨y17, y18, hl⟩, -⟩ := hIn
      rw [hl]; simp [wbCFr, frame]
    refine ⟨⟨by simp [Expr.Safe]; omega, trivial⟩, ?_, ⟨trivial, trivial⟩, hIn⟩
    simp [Cond.Holds, Expr.val, hv16]
  · have hc3 : (Light.k 0 <' v 16).cost = 3 := by decide
    rw [hc3]
    obtain ⟨Y, hY⟩ : ∃ Y, Y = Dj.C*((wbQ k W+1)*(2*k+1))+200*W+500 := ⟨_, rfl⟩
    have e1 : Dj.C*((wbQ k W+1)*(2*k+1))+200*W+510 = Y+10 := by omega
    rw [← hY, e1]
    have h1 : W.choose j*(3+1+Y) ≤ W.choose j*(Y+10) := Nat.mul_le_mul_left _ (by omega)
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

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam Finset

noncomputable section

/-- The invariant of the outer loop, before size `j`. -/
def wbCOut (k W t rem mt rb mul b00 stride a : ℕ) (opp : Bool) (mem0 : ℕ → ℤ) (live0 : Set ℤ)
    (j : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  (∃ y16 y17 y18 : ℤ, σ.loc = frame (wbCFr k W (if opp then 1 else 0) t rem mt rb mul b00 stride a
      ((rem*W/k : ℕ) : ℤ) j ((a+W : ℕ) : ℤ) ((a+2*W+4 : ℕ) : ℤ) ((l2wcPre W j : ℕ) : ℤ) y16 y17 y18)) ∧
  wbCMem k W b00 stride a mem0 σ.mem ∧ live0 ⊆ r ∧
  (∀ j' < j, ∀ q < W.choose j', wbCDone k W opp t rem rb mul b00 stride mem0 σ.mem r j' q)

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
theorem wbC_outer_iends (Dj : WBJ) {base : ℕ} (hJ : Installed P (base+4) (Dj.lib (base+4)))
    (hSuffix : P[base+1]? = some selectorSubsetSuffixBody)
    (hPivot : P[base+2]? = some selectorSubsetPivotBody)
    (hStep : P[base+3]? = some (selectorSubsetStepBody (base+2) (base+1)))
    {mem0 : ℕ → ℤ} {live0 : Set ℤ} {k W t rem mt rb mul b00 stride a Bd : ℕ} {opp : Bool}
    (hc : WBCCtx lim mem0 live0 k W t rem mt rb mul b00 stride a Bd)
    (hdep : d + Dj.depth + 3 ≤ lim.depth) {j : ℕ} (hj : j ≤ W)
    {σ : State} {r : Set ℤ} (hI : wbCOut k W t rem mt rb mul b00 stride a opp mem0 live0 j σ r) :
    IEnds lim P d (wbCOuter (base+1) (base+3) (base+4+Dj.entry)) σ r
      (W.choose j*(Dj.C*((wbQ k W+1)*(2*k+1))+200*W+510)+100*W+300)
      (wbCOut k W t rem mt rb mul b00 stride a opp mem0 live0 (j+1)) := by
  obtain ⟨⟨y16, y17, y18, hloc⟩, hmem, hlive, hdone⟩ := hI
  obtain ⟨loc, mem⟩ := σ
  simp only at hloc hmem hdone
  subst hloc
  have hk1 := hc.hk
  have hsw := hc.hsw
  have hsp2 : a+W+W ≤ lim.space := by have := hc.hsp; unfold wbArC wbArD at this; omega
  have hone : (1 : ℤ) ≤ lim.word := by
    have := hc.hword; unfold wbWord at this
    have : (1:ℤ) ≤ 16^(k+1)*((Bd:ℤ)+1) := by
      have h1 : (1:ℤ) ≤ 16^(k+1) := one_le_pow₀ (by norm_num)
      have h2 : (1:ℤ) ≤ (Bd:ℤ)+1 := by have : (0:ℤ) ≤ Bd := Nat.cast_nonneg _; omega
      nlinarith
    push_cast at *; nlinarith [(Nat.cast_nonneg (α := ℤ) k)]
  have hjw : (j : ℤ) ≤ lim.word := by
    have : (j : ℤ) ≤ lim.space := by exact_mod_cast (show j ≤ lim.space by omega)
    omega
  have h0w : (0 : ℤ) ≤ lim.word := by omega
  unfold wbCOuter wbCFr
  refine IEnds.callToThen (l2wc_suffix_imeets (d := d+1) (len := j) (ptr := a) (first := 0)
    (μ := mem) (r := r) hSuffix (by omega) (by simpa using hjw) hsw hone) ⟨?_, ?_⟩ ?_ (by omega) ?_ ?_
  · intro e he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl|rfl|rfl
    · trivial
    · trivial
    · simpa [Expr.Safe] using h0w
  · simp [Expr.val, frame, setLocal]
  · intro e he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl|rfl|rfl <;> simp [OracleNativeExpressionReads]
  · simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  rintro ret μ1 r1 ⟨hv1, hso1, hr1, hd1⟩
  have hCpos : 0 < W.choose j := Nat.choose_pos hj
  have hcodeT : ∀ u < wbE k W opp t, wbCode k W opp t u < 4^(2*k) := fun u hu =>
    (wbm_siteFacts_done (W := W) opp t (fun _ => false) hk1 (by have := hc.h5; omega) hc.ht).2.2.1 u hu
  d0set (1 : ℤ)
  have hI0 : wbCInv k W t rem mt rb mul b00 stride a opp mem0 live0 j hj 0
      ⟨frame [(k : ℤ), W, (if opp then 1 else 0), t, rem, mt, rb, mul, b00, stride, a,
        ((rem*W/k : ℕ) : ℤ), j, ((a+W : ℕ) : ℤ), ((a+2*W+4 : ℕ) : ℤ), ((l2wcPre W j : ℕ) : ℤ), 1, y17, ret], μ1⟩ r1 := by
    refine ⟨⟨y17, ret, ?_⟩, ?_, ?_, ?_, hd1, ?_, fun q hq => absurd hq (by omega)⟩
    · simp [wbCFr, hCpos]
    · intro i hi
      show μ1 (a+i) = _
      rw [hv1 i hi, selectorSubsetSequence_first hj i hi]; simp
    · intro z hz
      show μ1 z = mem0 z
      rw [hso1 z (by simp only [Outside]; rcases hz with ⟨h,_⟩ | h
                     · omega
                     · unfold wbArC at h; omega)]
      exact hmem z hz
    · exact hlive.trans hr1
    · intro j' hj' q hq
      refine wbC_done_keep hr1 (hdone j' hj' q hq) fun u hu => ?_
      have := hc.hcode _ (hcodeT u hu) _ (wbC_cnum_lt (show j' ≤ W by omega) hq)
      exact hso1 _ (by simp only [Outside]; omega)
  refine IEnds.seq (W.choose j*(Dj.C*((wbQ k W+1)*(2*k+1))+200*W+510)+10)
    (wbC_inner_iends Dj hJ hSuffix hPivot hStep hc hdep hj hI0) ?_
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)
  rintro ⟨loc', mem'⟩ r' ⟨⟨y17', y18', hl'⟩, hco', hmem', hlive', hdense', hdone1', hdone2'⟩
  simp only at hl' hmem' hdone1' hdone2'
  subst hl'
  unfold wbCFr
  d0set ((j+1 : ℕ) : ℤ)
  refine IEnds.skip ⟨⟨0, y17', y18', ?_⟩, hmem', hlive', ?_⟩
  · rw [wbC_pre_succ]; simp [wbCFr]
  · intro j' hj' q hq
    by_cases hjj : j' = j
    · subst hjj; exact hdone2' q hq
    · exact hdone1' j' (by omega) q hq

end

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam Finset

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem wbC_whileSum {σ : State} {r : Set ℤ} {c : Cond} {s : Stmt} {Q : State → Set ℤ → Prop}
    (I : ℕ → State → Set ℤ → Prop) (n : ℕ) (b : ℕ → ℕ) (hI : I 0 σ r)
    (hs : ∀ i σ r, i < n → I i σ r → c.Safe lim σ ∧ c.Holds σ ∧
      OracleNativeConditionReads σ r c ∧ IEnds lim P d s σ r (b i) (I (i+1)))
    (hn : ∀ σ r, I n σ r → c.Safe lim σ ∧ ¬ c.Holds σ ∧ OracleNativeConditionReads σ r c ∧
      Q σ r) :
    IEnds lim P d (.while c s) σ r ((∑ i ∈ Finset.range n, (c.cost+1+b i))+(c.cost+1)) Q := by
  have aux : ∀ j i σ r, i+j = n → I i σ r →
      IEnds lim P d (.while c s) σ r ((∑ q ∈ Finset.range j, (c.cost+1+b (i+q)))+(c.cost+1)) Q := by
    intro j
    induction j with
    | zero =>
      intro i σ r hij hi
      obtain rfl : i = n := by omega
      obtain ⟨h1, h2, h3, h4⟩ := hn σ r hi
      exact ⟨σ, _, r, .whileFalse h1 h2 h3, by rw [Finset.sum_range_zero]; omega, h4⟩
    | succ j ih =>
      intro i σ r hij hi
      obtain ⟨h1, h2, h3, σ', k₁, r', he₁, hk₁, hi'⟩ := hs i σ r (by omega) hi
      obtain ⟨σ'', k₂, r'', he₂, hk₂, hq⟩ := ih (i+1) σ' r' (by omega) hi'
      refine ⟨σ'', _, r'', .whileTrue h1 h2 h3 he₁ he₂, ?_, hq⟩
      rw [Finset.sum_range_succ', Finset.sum_congr rfl (fun q _ => by rw [show i+(q+1) = i+1+q by omega] :
        ∀ q ∈ Finset.range j, (c.cost+1+b (i+(q+1))) = (c.cost+1+b (i+1+q)))]
      simp only [Nat.add_zero]
      omega
  have := aux n 0 σ r (by omega) hI
  simpa only [Nat.zero_add] using this

theorem wbC_cap_le {k W rem : ℕ} (hrem : rem ≤ k) : rem*W/k ≤ W :=
  Nat.div_le_of_le_mul (by nlinarith)

theorem wbC_sum_bound (W cap Y Z : ℕ) :
    ∑ i ∈ Finset.range (cap+1), (5+1+(W.choose i*Y+Z+300)) + 6 =
      wbBall W cap*Y + (cap+1)*(Z+306) + 6 := by
  unfold wbBall l2wcPre
  have : ∀ i ∈ Finset.range (cap+1), (5+1+(W.choose i*Y+Z+300)) = W.choose i*Y + (Z+306) := fun i _ => by ring
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.sum_mul]
  simp

set_option maxHeartbeats 8000000 in
theorem wbC_main_iends (Dj : WBJ) {base : ℕ} (hJ : Installed P (base+4) (Dj.lib (base+4)))
    (hSuffix : P[base+1]? = some selectorSubsetSuffixBody)
    (hPivot : P[base+2]? = some selectorSubsetPivotBody)
    (hStep : P[base+3]? = some (selectorSubsetStepBody (base+2) (base+1)))
    {mem : ℕ → ℤ} {live : Set ℤ} {k W t rem mt rb mul b00 stride a Bd : ℕ} {opp : Bool}
    (hc : WBCCtx lim mem live k W t rem mt rb mul b00 stride a Bd)
    (hdep : d + Dj.depth + 3 ≤ lim.depth) :
    IEnds lim P d (wbCBody (base+1) (base+3) (base+4+Dj.entry))
      ⟨frame (wbCFr k W (if opp then 1 else 0) t rem mt rb mul b00 stride a 0 0 0 0 0 0 0 0), mem⟩ live
      (wbBall W (rem*W/k)*(Dj.C*((wbQ k W+1)*(2*k+1))+200*W+520)+(rem*W/k+1)*(100*W+310)+
        30*(rem*W/k)+200)
      (fun σ' r' => live ⊆ r' ∧ wbCMem k W b00 stride a mem σ'.mem ∧
        ∀ j ≤ rem*W/k, ∀ q < W.choose j, wbCDone k W opp t rem rb mul b00 stride mem σ'.mem r' j q) := by
  have hk1 := hc.hk
  have hsw := hc.hsw
  have hW5 := hc.h5
  have hsp2 : a+W+W+4 ≤ lim.space := by have := hc.hsp; unfold wbArC wbArD at this; omega
  have hcapW := wbC_cap_le (k := k) (W := W) hc.hrem
  have hword := hc.hword
  have hKW : ((rem*W+k+2 : ℕ) : ℤ) ≤ lim.word := by
    have h1 : k < 4^k := Nat.lt_pow_self (by norm_num)
    have h2 : k*k ≤ 4^k*4^k := Nat.mul_le_mul h1.le h1.le
    have h3 : 4^k*4^k = 16^k := by rw [← mul_pow]; norm_num
    have h4 : 4^k ≤ 16^k := Nat.pow_le_pow_left (by norm_num) k
    have h5 : 1 ≤ 16^k := Nat.one_le_pow _ _ (by norm_num)
    have h6 : rem*W ≤ k*k := Nat.mul_le_mul hc.hrem (by omega)
    have h7 : 16^(k+1) = 16*16^k := by rw [pow_succ]; ring
    have h8 : 16^(k+1) ≤ wbWord k Bd := by
      unfold wbWord; nlinarith [Nat.zero_le (2^17*(k+1)), Nat.zero_le (16^(k+1)*Bd)]
    have : rem*W+k+2 ≤ wbWord k Bd := by omega
    exact le_trans (by exact_mod_cast this) hword
  have haw : (a : ℤ) ≤ lim.word := by
    have : (a : ℤ) ≤ lim.space := by exact_mod_cast (show a ≤ lim.space by have := hc.hsp; omega)
    omega
  have hW5 := hc.h5
  have hone : (1 : ℤ) ≤ lim.word := by
    have : (0 : ℤ) ≤ a := Nat.cast_nonneg _
    have h2 : 1 ≤ a := by have := hc.hmt; have := hc.hcode 0 (by positivity) 0 (Nat.one_le_two_pow.trans' (by omega)); omega
    have : (1 : ℤ) ≤ a := by exact_mod_cast h2
    omega
  obtain ⟨X, hX⟩ : ∃ X, X = Dj.C*((wbQ k W+1)*(2*k+1)) := ⟨_, rfl⟩
  obtain ⟨Bl, hBl⟩ : ∃ Bl, Bl = wbBall W (rem*W/k) := ⟨_, rfl⟩
  rw [← hX, ← hBl]
  unfold wbCBody
  unfold wbCFr
  d0set (((a+W : ℕ)) : ℤ)
  d0set (((a+2*W+4 : ℕ)) : ℤ)
  have hcapw : ((rem*W/k : ℕ) : ℤ) + 1 ≤ lim.word := by
    have : (W : ℤ) ≤ lim.space := by exact_mod_cast (show W ≤ lim.space by omega)
    have h2 : ((rem*W/k : ℕ) : ℤ) ≤ W := by exact_mod_cast hcapW
    omega
  refine IEnds.seq (30*(rem*W/k)+60) (wbC_cap_iends (lim := lim) (P := P) (d := d) (μ := mem)
    (r := live) (k := k) (W := W) (rem := rem) (mt := mt) (rb := rb) (mul := mul) (b00 := b00)
    (stride := stride) (a := a) (ob := (if opp then 1 else 0)) (t := t) (x11 := 0) (x12 := 0)
    (x13 := ((a+W : ℕ) : ℤ)) (x14 := ((a+2*W+4 : ℕ) : ℤ)) (x15 := 0) (x16 := 0) (x17 := 0) (x18 := 0)
    hk1 hKW) ?_ (by
      simp only [Expr.cost]
      omega)
  rintro ⟨loc1, mem1⟩ r1 ⟨hl1, hm1, hr1⟩
  simp only at hl1 hm1
  subst hl1
  subst mem1 r1
  unfold wbCFr
  d0set (0 : ℤ)
  d0set (0 : ℤ)
  have hO0 : wbCOut k W t rem mt rb mul b00 stride a opp mem live 0
      ⟨frame [(k : ℤ), W, (if opp then 1 else 0), t, rem, mt, rb, mul, b00, stride, a,
        ((rem*W/k : ℕ) : ℤ), 0, ((a+W : ℕ) : ℤ), ((a+2*W+4 : ℕ) : ℤ), 0, 0, 0, ((rem*W : ℕ) : ℤ)], mem⟩ live :=
    ⟨⟨0, 0, ((rem*W : ℕ) : ℤ), by simp [wbCFr, l2wcPre]⟩, fun z _ => rfl, subset_rfl,
      fun j' hj' => absurd hj' (by omega)⟩
  have hc5 : (v 12 <' v 11 +' Light.k 1).cost = 5 := by decide
  have e1 : Bl*(X+200*W+520) = Bl*(X+200*W+510)+10*Bl := by ring
  have e2 : (rem*W/k+1)*(100*W+310) = (rem*W/k+1)*(100*W+306)+4*(rem*W/k+1) := by ring
  refine IEnds.seq (Bl*(X+200*W+510)+(rem*W/k+1)*(100*W+306)+6)
    (IEnds.mono (wbC_whileSum (c := v 12 <' v 11 +' Light.k 1)
      (Q := wbCOut k W t rem mt rb mul b00 stride a opp mem live (rem*W/k+1))
      (wbCOut k W t rem mt rb mul b00 stride a opp mem live) (rem*W/k+1)
      (fun i => W.choose i*(X+200*W+510)+100*W+300) hO0 ?_ ?_) ?_ (fun _ _ h => h)) ?_ ?_
  · intro i σ' r' hi hO
    have hiW : i ≤ W := by omega
    have hv : σ'.loc 12 = i ∧ σ'.loc 11 = ((rem*W/k : ℕ) : ℤ) := by
      obtain ⟨⟨y16, y17, y18, hl⟩, -⟩ := hO
      rw [hl]; simp [wbCFr, frame]
    refine ⟨⟨trivial, by simp only [Expr.Safe, Expr.val, Op.eval, hv.2, abs_le]; refine ⟨trivial, ?_, ?_, ?_⟩ <;> omega⟩, ?_, ⟨trivial, ?_⟩, ?_⟩
    · simp only [Cond.Holds, Expr.val, Op.eval, hv.1, hv.2]
      have : i < rem*W/k+1 := hi
      exact_mod_cast this
    · simp [OracleNativeExpressionReads]
    · have := wbC_outer_iends Dj hJ hSuffix hPivot hStep hc hdep hiW hO
      rw [← hX] at this
      exact this
  · intro σ' r' hO
    have hv : σ'.loc 12 = ((rem*W/k+1 : ℕ) : ℤ) ∧ σ'.loc 11 = ((rem*W/k : ℕ) : ℤ) := by
      obtain ⟨⟨y16, y17, y18, hl⟩, -⟩ := hO
      rw [hl]; simp [wbCFr, frame]
    have hcn : (0 : ℤ) ≤ ((rem*W/k : ℕ) : ℤ) := Nat.cast_nonneg _
    refine ⟨⟨trivial, by
      simp only [Expr.Safe, Expr.val, Op.eval, hv.2, abs_le]
      generalize ((rem*W/k : ℕ) : ℤ) = cc at hcapw hcn ⊢
      refine ⟨trivial, ?_, ?_, ?_⟩ <;> omega⟩, ?_, ⟨trivial, ?_⟩, hO⟩
    · simp only [Cond.Holds, Expr.val, Op.eval, hv.1, hv.2]
      intro h
      have : rem*W/k+1 < rem*W/k+1 := by exact_mod_cast (by push_cast at h ⊢; omega : ((rem*W/k+1 : ℕ) : ℤ) < ((rem*W/k : ℕ) : ℤ) + 1)
      omega
    · simp [OracleNativeExpressionReads]
  · rw [hc5]
    have := wbC_sum_bound W (rem*W/k) (X+200*W+510) (100*W)
    have h3 : Bl = wbBall W (rem*W/k) := hBl
    rw [← h3] at this
    omega
  · rintro ⟨loc', mem'⟩ r' ⟨⟨y16, y17, y18, hl'⟩, hmem', hlive', hdone'⟩
    simp only at hl' hmem' hdone'
    subst hl'
    unfold wbCFr
    refine IEnds.set (by simp [Expr.Safe]; omega) trivial (by simp [Expr.cost]; omega) ?_
    refine ⟨hlive', hmem', fun j hj q hq => hdone' j (by omega) q hq⟩
  · simp only [Expr.cost]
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
# L2 writer, outer tables, C: the part
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam Finset

noncomputable section

theorem wbC_ball_ge {W cap : ℕ} (h : cap ≤ W) : cap+1 ≤ wbBall W cap := by
  unfold wbBall l2wcPre
  calc cap+1 = ∑ i ∈ Finset.range (cap+1), 1 := by simp
    _ ≤ ∑ i ∈ Finset.range (cap+1), W.choose i :=
        Finset.sum_le_sum fun i hi => Nat.choose_pos (by have := Finset.mem_range.mp hi; omega)

theorem wbC_time (Bl cap W Y0 DC : ℕ) (hcap : cap+1 ≤ Bl) (hcapW : cap ≤ W) (hY : W ≤ Y0)
    (hY1 : 1 ≤ Y0) :
    Bl*(DC*Y0+200*W+520)+(cap+1)*(100*W+310)+30*cap+200 ≤ (DC+1400)*(Bl*Y0) := by
  have h1 : (cap+1)*(100*W+310) ≤ Bl*(100*W+310) := Nat.mul_le_mul_right _ hcap
  have h2 : 30*cap+200 ≤ Bl*(30*W+200) := by
    have : 30*W+200 ≤ Bl*(30*W+200) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have h3 : 330*W+1030 ≤ 1360*Y0 := by omega
  have h4 : Bl*(330*W+1030) ≤ Bl*(1360*Y0) := Nat.mul_le_mul_left _ h3
  nlinarith

def wbCStr (Dj : WBJ) : WBTD where
  lib := wbCLib Dj
  entry := 0
  C := Dj.C+1400
  depth := Dj.depth+3
  spec := by
    intro base P hInst lim d mem live k W t rem mt rbase mul b00 stride a Bd opp hk h5 ht hrem hmat hmul
      hdat hstr hcode hmt hd1 hd2 hsp hdep hsw hword
    obtain ⟨hb, hs1, hp2, hs3, hJ⟩ := wbCLib_installed Dj hInst
    refine IMeets.of_body hb ?_
    have hc : WBCCtx lim mem live k W t rem mt rbase mul b00 stride a Bd :=
      ⟨hk, h5, ht, hrem, hmat, hmul, hdat, hstr, hcode, hmt, hd1, hd2, hsp, hsw, hword⟩
    have hM := wbC_main_iends (lim := lim) (P := P) (d := d) (opp := opp) Dj hJ hs1 hp2 hs3 hc (by omega)
    have e0 : wbCFr k W (if opp then 1 else 0) t rem mt rbase mul b00 stride a 0 0 0 0 0 0 0 0 =
        [(k : ℤ), W, (if opp then 1 else 0), t, rem, mt, rbase, mul, b00, stride, a] ++ List.replicate 8 0 := by
      simp [wbCFr]
    rw [e0, frame_append_zeros] at hM
    have hY0 : 1 ≤ (wbQ k W+1)*(2*k+1) := by nlinarith [Nat.zero_le (wbQ k W)]
    have hWY : W ≤ (wbQ k W+1)*(2*k+1) := by nlinarith [Nat.zero_le (wbQ k W)]
    have hcapW := wbC_cap_le (k := k) (W := W) hrem
    have hge := wbC_ball_ge hcapW
    refine hM.mono ?_ ?_
    · have := wbC_time (wbBall W (rem*W/k)) (rem*W/k) W ((wbQ k W+1)*(2*k+1)) Dj.C hge hcapW hWY hY0
      calc _ ≤ (Dj.C+1400)*(wbBall W (rem*W/k)*((wbQ k W+1)*(2*k+1))) := this
        _ = _ := by ring
    · rintro σ' r' ⟨h1, h2, h3⟩
      exact ⟨h1, h2, fun j hj q hq u hu => h3 j hj q hq u hu⟩

theorem frontierL2WBVO_TD_of_done : stub_pi% @frontierL2WBVO_TD_of.stmt :=
  fun Dj => ⟨wbCStr Dj⟩

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables: one channel (B), the program

Frame `[cx, co, nA, rank, a]`; `cx` is the context record `wbCxList` (matrices at `cx+32`).
```
v5 := M ; v6 := k ; v7 := W ; v8 := cut ; v9 := rb ; v10 := tbl ; v11 := 4^{2k} ; v12 := 2^W
v13 := 4^M ; v14 := M/2 ; v15 := 2M ; v23 := side ; v16 := mask := 0 ; v17 := nN := 0
for v18 < nA: v19 := M[co+v18] ; v20 := 1 ; for v21 < v19: v20 := 2·v20 ; v16 += v20 ; nN += [v19 < M]
v22 := nA-nN ; v24 := opp ; v25 := max nN nO ; v26 := rem
v27 := cx+32 ; v28 := 4^M(2M+1) ; v29 := cut·2^W ; v30 := rb+1+mask(2M+1)
for v31 < k: v32 := (rank·k+t)·4^{2k}·v29 ; for v33 < cut:
   v34 := tbl+v32+deg·2^W ; v35 := v30+deg ; v36 := Ct [k,W,opp,t,rem,mt,v35,v28,v34,v29,a]
```
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The doubling loop: `v20 := 2^{v19}`. -/
def wbChPow : Stmt :=
  .set 20 (k 1) ;; .for 21 (v 19) (.set 20 (v 20 +' v 20))

/-- The mask and the normal count. -/
def wbChMaskLoop : Stmt :=
  .set 16 (k 0) ;; .set 17 (k 0) ;;
  .for 18 (v 2) (
    .set 19 (M (v 1 +' v 18)) ;; wbChPow ;;
    .set 16 (v 16 +' v 20) ;;
    .ite (v 19 <' v 5) (.set 17 (v 17 +' k 1)) .skip)

/-- The `(t, deg)` loops. -/
def wbChTD (pC : ℕ) : Stmt :=
  .for 31 (v 6) (
    .set 32 ((v 3 *' v 6 +' v 31) *' v 11 *' v 29) ;;
    .for 33 (v 8) (
      .set 34 (v 10 +' v 32 +' v 33 *' v 12) ;;
      .set 35 (v 30 +' v 33) ;;
      .call pC [v 6, v 7, v 24, v 31, v 26, v 27, v 35, v 28, v 34, v 29, v 4] 36))

def wbChBody (pC : ℕ) : Stmt :=
  .set 5 (M (v 0)) ;; .set 6 (M (v 0 +' k 1)) ;; .set 7 (M (v 0 +' k 2)) ;;
  .set 8 (M (v 0 +' k 3)) ;; .set 9 (M (v 0 +' k 7)) ;; .set 10 (M (v 0 +' k 8)) ;;
  .set 11 (M (v 0 +' k 10)) ;; .set 12 (M (v 0 +' k 11)) ;; .set 13 (M (v 0 +' k 12)) ;;
  .set 14 (M (v 0 +' k 13)) ;; .set 15 (M (v 0 +' k 14)) ;; .set 23 (M (v 0 +' k 6)) ;;
  wbChMaskLoop ;;
  .set 22 (v 2 -' v 17) ;;
  .ite (v 23 =' k 1)
    (.ite (v 22 <' v 17) (.set 24 (k 1)) (.set 24 (k 0)))
    (.ite (v 17 <' v 22) (.set 24 (k 1)) (.set 24 (k 0))) ;;
  .ite (v 17 <' v 22) (.set 25 (v 22)) (.set 25 (v 17)) ;;
  .ite (v 25 <' v 14 +' k 1) (.set 26 (v 14 -' v 25)) (.set 26 (k 0)) ;;
  .set 27 (v 0 +' k 32) ;; .set 28 (v 13 *' (v 15 +' k 1)) ;; .set 29 (v 8 *' v 12) ;;
  .set 30 (v 9 +' k 1 +' v 16 *' (v 15 +' k 1)) ;;
  wbChTD pC ;;
  .set 0 (k 0)

def wbChLib (Ct : WBTD) (base : ℕ) : Program :=
  [wbChBody (base+1+Ct.entry)] ++ Ct.lib (base+1)

theorem wbChLib_installed (Ct : WBTD) {P : Program} {base : ℕ}
    (h : Installed P base (wbChLib Ct base)) :
    P[base+0]? = some (wbChBody (base+1+Ct.entry)) ∧ Installed P (base+1) (Ct.lib (base+1)) := by
  refine ⟨?_,?_⟩
  · have := h 0 (by simp [wbChLib])
    simpa [wbChLib] using this
  · intro i hi
    have := h (1+i) (by simp [wbChLib]; omega)
    rw [← Nat.add_assoc] at this
    rw [this, wbChLib, List.getElem?_append_right (by simp)]
    simp

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables: one channel (B), the arithmetic
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem wbb_mix {a b x y X : ℕ} (hx : x < X) (hy : y < X) (h : a*X+x = b*X+y) : a = b ∧ x = y := by
  have hX : 0 < X := by omega
  have e1 : (a*X+x)/X = a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hX, Nat.div_eq_of_lt hx, zero_add]
  have e2 : (b*X+y)/X = b := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hX, Nat.div_eq_of_lt hy, zero_add]
  have hab : a = b := by rw [← e1, ← e2, h]
  subst hab
  exact ⟨rfl, by omega⟩

/-- The cell of `(rank, t, code, deg, c)` in the form the `(t, deg)` call writes. -/
theorem wbb_cell_eq (tbl k cut W rank t code deg c : ℕ) :
    wbCell tbl k cut W rank t code deg c =
      (tbl+(rank*k+t)*4^(2*k)*(cut*2^W)+deg*2^W)+c+(cut*2^W)*code := by
  unfold wbCell l2wbvoIdx
  ring

theorem wbb_cell_inj {tbl k cut W rank t t' code code' deg deg' c c' : ℕ}
    (hc : c < 2^W) (hc' : c' < 2^W) (hd : deg < cut) (hd' : deg' < cut)
    (hcode : code < 4^(2*k)) (hcode' : code' < 4^(2*k))
    (h : wbCell tbl k cut W rank t code deg c = wbCell tbl k cut W rank t' code' deg' c') :
    t = t' ∧ deg = deg' ∧ code = code' ∧ c = c' := by
  unfold wbCell l2wbvoIdx at h
  have h1 : ((((rank*k+t)*4^(2*k)+code)*cut+deg))*2^W+c =
      ((((rank*k+t')*4^(2*k)+code')*cut+deg'))*2^W+c' := by omega
  obtain ⟨h2,h3⟩ := wbb_mix hc hc' h1
  obtain ⟨h4,h5⟩ := wbb_mix hd hd' h2
  obtain ⟨h6,h7⟩ := wbb_mix hcode hcode' h4
  refine ⟨?_,h5,h7,h3⟩
  have : rank*k+t = rank*k+t' := h6
  omega

theorem wbb_cell_lt {tbl k cut W rank t code deg c : ℕ} (ht : t < k) (hc : c < 2^W) (hd : deg < cut)
    (hcode : code < 4^(2*k)) :
    tbl+rank*(k*4^(2*k)*cut*2^W) ≤ wbCell tbl k cut W rank t code deg c ∧
    wbCell tbl k cut W rank t code deg c < tbl+(rank+1)*(k*4^(2*k)*cut*2^W) := by
  unfold wbCell l2wbvoIdx
  have hlow : ((code*cut+deg)*2^W+c) < 4^(2*k)*cut*2^W := by
    have h1 : code*cut+deg+1 ≤ 4^(2*k)*cut := by
      have : (code+1)*cut ≤ 4^(2*k)*cut := Nat.mul_le_mul_right _ hcode
      nlinarith
    have h2 : (code*cut+deg+1)*2^W ≤ 4^(2*k)*cut*2^W := Nat.mul_le_mul_right _ h1
    nlinarith
  have e : ((rank*k+t)*4^(2*k)+code)*cut+deg = (rank*k+t)*(4^(2*k)*cut)+(code*cut+deg) := by ring
  have hX : (rank*k+t)*(4^(2*k)*cut*2^W)+((code*cut+deg)*2^W+c) < tbl*0+(rank+1)*(k*4^(2*k)*cut*2^W) := by
    have h3 : (rank*k+t+1)*(4^(2*k)*cut*2^W) ≤ (rank+1)*(k*4^(2*k)*cut*2^W) := by
      have : rank*k+t+1 ≤ (rank+1)*k := by nlinarith
      calc (rank*k+t+1)*(4^(2*k)*cut*2^W) ≤ ((rank+1)*k)*(4^(2*k)*cut*2^W) :=
            Nat.mul_le_mul_right _ this
        _ = _ := by ring
    nlinarith
  constructor
  · have : rank*(k*4^(2*k)*cut*2^W) ≤ (rank*k+t)*(4^(2*k)*cut*2^W) := by
      have : rank*k ≤ rank*k+t := Nat.le_add_right _ _
      calc rank*(k*4^(2*k)*cut*2^W) = (rank*k)*(4^(2*k)*cut*2^W) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ this
    have e2 : (((rank*k+t)*4^(2*k)+code)*cut+deg)*2^W+c =
        (rank*k+t)*(4^(2*k)*cut*2^W)+((code*cut+deg)*2^W+c) := by rw [e]; ring
    omega
  · have e2 : (((rank*k+t)*4^(2*k)+code)*cut+deg)*2^W+c =
        (rank*k+t)*(4^(2*k)*cut*2^W)+((code*cut+deg)*2^W+c) := by rw [e]; ring
    omega

/-- The data cell read by the `(t, deg)` call. -/
theorem wbb_data_eq (rb M mask deg L mul : ℕ) (hmul : mul = 4^M*(2*M+1)) :
    rb+1+mask*(2*M+1)+deg+L*mul = rb+1+((L*4^M+mask)*(2*M+1)+deg) := by
  subst hmul; ring

theorem wbb_data_lt {k M cut mask deg L : ℕ} (hL : L < 12^k) (hmask : mask < 4^M)
    (hd : deg < cut) (hcut : cut ≤ 2*M+1) :
    (L*4^M+mask)*(2*M+1)+deg < 12^k*4^M*(2*M+1) := by
  have h1 : L*4^M+mask+1 ≤ 12^k*4^M := by
    have : (L+1)*4^M ≤ 12^k*4^M := Nat.mul_le_mul_right _ hL
    nlinarith
  have h2 : (L*4^M+mask+1)*(2*M+1) ≤ 12^k*4^M*(2*M+1) := Nat.mul_le_mul_right _ h1
  nlinarith

theorem wbb_mask_succ (cof : ℕ → ℕ) (i : ℕ) :
    wbChMask (i+1) cof = wbChMask i cof+2^cof i := by
  unfold wbChMask; rw [Finset.sum_range_succ]

theorem wbb_mask_mono (cof : ℕ → ℕ) {i n : ℕ} (h : i ≤ n) : wbChMask i cof ≤ wbChMask n cof := by
  unfold wbChMask
  exact Finset.sum_le_sum_of_subset (Finset.range_mono h)

theorem wbb_cnt_succ (M : ℕ) (cof : ℕ → ℕ) (i : ℕ) :
    wbCntN M (i+1) cof = wbCntN M i cof+(if cof i < M then 1 else 0) := by
  unfold wbCntN
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

theorem wbb_cnt_le (M : ℕ) (cof : ℕ → ℕ) (i : ℕ) : wbCntN M i cof ≤ i := by
  induction i with
  | zero => simp [wbCntN]
  | succ i ih => rw [wbb_cnt_succ]; split_ifs <;> omega

theorem wbb_pow_le (cof : ℕ → ℕ) {i n : ℕ} (h : i < n) : 2^cof i ≤ wbChMask n cof := by
  have := wbb_mask_mono cof (show i+1 ≤ n by omega)
  rw [wbb_mask_succ] at this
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
# L2 writer, outer tables: one channel (B), the mask and count loops
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

macro "fsimp" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (simp only [frame_setLocal] <;> simp [-frame, $ts,*]))

section Frame
variable {lim : Limits} {P : Program} {d : ℕ}

/-- A counted loop whose states keep their locals as a list (a copy of `IEnds.forFrame`). -/
theorem wbb_forFrame {l0 : List ℤ} {μ0 : ℕ → ℤ} {r0 : Set ℤ} {i : ℕ} {hi : Expr}
    {body : Stmt} {T : ℕ} {Q : State → Set ℤ → Prop}
    (I : ℕ → List ℤ → (ℕ → ℤ) → Set ℤ → Prop) (n b : ℕ)
    (start : I 0 (setLocal l0 i 0) μ0 r0)
    (round : ∀ j l μ r, j < n → frame l i = j → I j l μ r →
      IEnds lim P d body ⟨frame l, μ⟩ r b fun σ' r' => ∃ l' μ', σ' = ⟨frame l', μ'⟩ ∧
        frame l' i = j ∧ I (j+1) (setLocal l' i ((j : ℤ)+1)) μ' r')
    (done : ∀ l μ r, I n l μ r → Q ⟨frame l, μ⟩ r)
    (bound : ∀ j l μ r, j ≤ n → I j l μ r → hi.Safe lim ⟨frame l, μ⟩ ∧
      hi.val ⟨frame l, μ⟩ = n ∧ OracleNativeExpressionReads ⟨frame l, μ⟩ r hi)
    (hn : (n : ℤ) ≤ lim.word) (hT : n*(hi.cost+b+7)+hi.cost+5 ≤ T) :
    IEnds lim P d (Stmt.for i hi body) ⟨frame l0, μ0⟩ r0 T Q := by
  refine IEnds.for (fun j σ r => ∃ l μ, σ = ⟨frame l, μ⟩ ∧ I j l μ r) n b
    ⟨_, _, by simp only [update_frame_setLocal], start⟩ ?_ ?_ ?_ hn hT
  · rintro j σ r hj hσ ⟨l, μ, rfl, hI⟩
    refine (round j l μ r hj hσ hI).mono le_rfl ?_
    rintro σ' r' ⟨l', μ', rfl, h1, h2⟩
    exact ⟨h1, _, _, by simp only [update_frame_setLocal], h2⟩
  · rintro σ r - ⟨l, μ, rfl, hI⟩
    exact done l μ r hI
  · rintro j σ r hj - ⟨l, μ, rfl, hI⟩
    exact bound j l μ r hj hI

/-- The doubling loop leaves `v20 = 2^{v19}`. -/
theorem wbb_pow {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} (x : ℕ) (hx : frame l 19 = x)
    (hxw : (2:ℤ)^x ≤ lim.word) :
    IEnds lim P d wbChPow ⟨frame l, μ⟩ r (12*x+8) fun σ' r' => ∃ l', σ' = ⟨frame l', μ⟩ ∧ r' = r ∧
      frame l' 20 = 2^x ∧ frame l' 21 = x ∧ ∀ y, y ≠ 20 → y ≠ 21 → frame l' y = frame l y := by
  have hw1 : (1:ℤ) ≤ lim.word := le_trans (one_le_pow₀ (by norm_num)) hxw
  have hxl : (x:ℤ) ≤ lim.word := by
    refine le_trans ?_ hxw
    exact_mod_cast (Nat.lt_two_pow_self).le
  unfold wbChPow
  refine IEnds.seq 2 (Q₁ := fun σ' r' => σ' = ⟨frame (setLocal l 20 1), μ⟩ ∧ r' = r)
    (IEnds.setTo (l := l) 1 ⟨by simpa [Expr.Safe] using hw1, by simp [Expr.val]⟩ (by trivial)
      (by simp [Expr.cost]) ⟨rfl,rfl⟩) ?_ (by omega)
  rintro σ' r' ⟨rfl, rfl⟩
  refine wbb_forFrame (l0 := setLocal l 20 1) (i := 21) (hi := v 19) (b := 4)
    (fun j l' μ' r'' => frame l' 21 = j ∧ frame l' 20 = 2^j ∧ μ' = μ ∧ r'' = r' ∧
      ∀ y, y ≠ 20 → y ≠ 21 → frame l' y = frame l y) x ?_ ?_ ?_ ?_ hxl ?_
  · refine ⟨by fsimp [], by fsimp [], rfl, rfl, fun y h1 h2 => ?_⟩
    fsimp [h1, h2]
  · rintro j l' μ' r'' hj hc ⟨-, h20, rfl, rfl, hy⟩
    have hj2 : (2:ℤ)^(j+1) ≤ lim.word := le_trans (pow_le_pow_right₀ (by norm_num) (by omega)) hxw
    refine IEnds.setTo (l := l') (2^(j+1)) ⟨?_, ?_⟩ (by trivial) (by simp [Expr.cost]) ?_
    · have : |frame l' 20 + frame l' 20| ≤ lim.word := by
        rw [h20, ← two_mul, ← pow_succ']
        rw [abs_of_nonneg (by positivity)]; exact hj2
      simpa [Expr.Safe, Expr.val, Op.eval] using this
    · (simp [-frame, Expr.val, Op.eval, h20, pow_succ]) <;> ring
    · refine ⟨setLocal l' 20 (2^(j+1)), μ', rfl, by fsimp [hc], ?_⟩
      refine ⟨by fsimp [], by fsimp [], rfl, rfl, fun y h1 h2 => ?_⟩
      fsimp [h1, h2, hy]
  · rintro l' μ' r'' ⟨h21, h20, rfl, rfl, hy⟩
    exact ⟨l', rfl, rfl, h20, h21, hy⟩
  · rintro j l' μ' r'' hj ⟨-, -, rfl, rfl, hy⟩
    have h19 : frame l' 19 = x := by rw [hy 19 (by norm_num) (by norm_num), hx]
    refine ⟨by simp [Expr.Safe], by simp [-frame, Expr.val, h19], by trivial⟩
  · simp [Expr.cost] <;> omega

/-- The mask and normal count loop. -/
theorem wbb_maskLoop {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} (co nA M : ℕ) (cof : ℕ → ℕ)
    (h1 : frame l 1 = co) (h2 : frame l 2 = nA) (h5 : frame l 5 = M)
    (hco : ∀ i < nA, μ (co+i) = cof i ∧ cof i < 2*M ∧ ((co+i : ℕ) : ℤ) ∈ r)
    (hsp : co+nA ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hmask : wbChMask nA cof < 4^M) (hm4 : ((4^M : ℕ) : ℤ) ≤ lim.word) (hnA : nA ≤ 2*M) :
    IEnds lim P d wbChMaskLoop ⟨frame l, μ⟩ r (nA*(24*M+33)+16)
      fun σ' r' => ∃ l', σ' = ⟨frame l', μ⟩ ∧ r' = r ∧ frame l' 16 = wbChMask nA cof ∧
        frame l' 17 = wbCntN M nA cof ∧ ∀ y, (y < 16 ∨ 21 < y) → frame l' y = frame l y := by
  have hw0 : (0:ℤ) ≤ lim.word := le_trans (Int.natCast_nonneg _) hsw
  have hmw : (wbChMask nA cof : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hmask.le) hm4
  have hp2 : ∀ i < nA, (2:ℤ)^(cof i) ≤ lim.word := fun i hi =>
    le_trans (by exact_mod_cast wbb_pow_le cof hi) hmw
  unfold wbChMaskLoop
  refine IEnds.setToThen (l := l) 0 ⟨by simpa [Expr.Safe] using hw0, by simp [Expr.val]⟩ (by trivial)
    (by simp [Expr.cost] <;> omega) ?_
  refine IEnds.setToThen (l := setLocal l 16 0) 0 ⟨by simpa [Expr.Safe] using hw0, by simp [Expr.val]⟩
    (by trivial) (by simp [Expr.cost] <;> omega) ?_
  refine wbb_forFrame (l0 := setLocal (setLocal l 16 0) 17 0) (i := 18) (hi := v 2) (b := 24*M+25)
    (fun j l' μ' r'' => frame l' 18 = j ∧ frame l' 16 = wbChMask j cof ∧ frame l' 17 = wbCntN M j cof ∧
      μ' = μ ∧ r'' = r ∧ ∀ y, (y < 16 ∨ 21 < y) → frame l' y = frame l y) nA ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨by fsimp [], by fsimp [wbChMask], by fsimp [wbCntN],
      rfl, rfl, fun y hy => ?_⟩
    have n16 : y ≠ 16 := by omega
    have n17 : y ≠ 17 := by omega
    have n18 : y ≠ 18 := by omega
    fsimp [n16, n17, n18]
  · rintro j l1 μ1 r1 hj hc ⟨-, h16, h17, rfl, rfl, hy⟩
    have h1' : frame l1 1 = co := by rw [hy 1 (by omega), h1]
    have h5' : frame l1 5 = M := by rw [hy 5 (by omega), h5]
    obtain ⟨hv, hcM, hrl⟩ := hco j hj
    have hlt : co+j < lim.space := by omega
    have hlt' : ((co:ℤ)+j) < lim.space := by exact_mod_cast hlt
    refine IEnds.setToThen (l := l1) (cof j : ℤ) ⟨?_, ?_⟩ ⟨⟨trivial,trivial⟩, ?_⟩ ?_ ?_
    · simp only [Expr.Safe, Limits.Addr, Expr.val, Op.eval, h1', hc, abs_le, true_and]
      refine ⟨⟨by omega, by omega⟩, by omega, by omega⟩
    · simp only [Expr.val, Op.eval, h1', hc]
      rw [toNat_natCast_add_natCast, hv]
    · simp only [Expr.val, h1', hc]
      have := hrl
      push_cast at this
      exact this
    · simp [Expr.cost] <;> omega
    refine IEnds.seq (12*cof j+8) (wbb_pow (l := setLocal l1 19 (cof j)) (cof j)
      (by fsimp []) (hp2 j hj)) ?_ (by simp [Expr.cost] <;> omega)
    rintro σ' r' ⟨l2, rfl, rfl, h20, h21, hy2⟩
    have e2 : ∀ y, (y < 16 ∨ 21 < y) → frame l2 y = frame l y := fun y hy' => by
      rw [hy2 y (by omega) (by omega), frame_setLocal, if_neg (by omega), hy y hy']
    have f16 : frame l2 16 = wbChMask j cof := by
      rw [hy2 16 (by omega) (by omega), frame_setLocal, if_neg (by omega), h16]
    have f17 : frame l2 17 = wbCntN M j cof := by
      rw [hy2 17 (by omega) (by omega), frame_setLocal, if_neg (by omega), h17]
    have f18 : frame l2 18 = j := by
      rw [hy2 18 (by omega) (by omega), frame_setLocal, if_neg (by omega), hc]
    have f19 : frame l2 19 = cof j := by
      rw [hy2 19 (by omega) (by omega)]; fsimp []
    have f5 : frame l2 5 = M := by
      rw [hy2 5 (by omega) (by omega), frame_setLocal, if_neg (by omega), h5']
    have hmj : wbChMask (j+1) cof ≤ wbChMask nA cof := wbb_mask_mono cof (by omega)
    have hmj' : ((wbChMask (j+1) cof : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hmj) hmw
    refine IEnds.setToThen (l := l2) (wbChMask (j+1) cof : ℤ) ⟨?_, ?_⟩ (by trivial) ?_ ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, f16, h20, true_and]
      have hsum : ((wbChMask j cof : ℕ) : ℤ)+2^cof j = ((wbChMask (j+1) cof : ℕ) : ℤ) := by
        rw [wbb_mask_succ]; push_cast; ring
      rw [hsum, abs_of_nonneg (by positivity)]
      exact hmj'
    · simp only [Expr.val, Op.eval, f16, h20]
      rw [wbb_mask_succ]; push_cast; ring
    · simp [Expr.cost] <;> omega
    · have post : ∀ l3 : List ℤ, frame l3 16 = wbChMask (j+1) cof → frame l3 17 = wbCntN M (j+1) cof →
          frame l3 18 = j → (∀ y, (y < 16 ∨ 21 < y) → frame l3 y = frame l y) →
          ∃ l' μ', (⟨frame l3, μ1⟩ : State) = ⟨frame l', μ'⟩ ∧ frame l' 18 = j ∧
            (frame (setLocal l' 18 ((j:ℤ)+1)) 18 = ((j+1 : ℕ) : ℤ) ∧
             frame (setLocal l' 18 ((j:ℤ)+1)) 16 = wbChMask (j+1) cof ∧
             frame (setLocal l' 18 ((j:ℤ)+1)) 17 = wbCntN M (j+1) cof ∧ μ' = μ1 ∧ r' = r' ∧
             ∀ y, (y < 16 ∨ 21 < y) → frame (setLocal l' 18 ((j:ℤ)+1)) y = frame l y) := by
        intro l3 a b c e
        refine ⟨l3, μ1, rfl, c, by fsimp [], by fsimp [a],
          by fsimp [b], rfl, rfl, fun y hy' => ?_⟩
        have n18 : y ≠ 18 := by omega
        fsimp [n18, e y hy']
      have f19' : frame (setLocal l2 16 (wbChMask (j+1) cof)) 19 = cof j := by
        fsimp [f19]
      have f5' : frame (setLocal l2 16 (wbChMask (j+1) cof)) 5 = M := by
        fsimp [f5]
      refine IEnds.ite ⟨trivial,trivial⟩ ⟨trivial,trivial⟩ (fun hcnd => ?_) (fun hcnd => ?_)
        (by simp [Cond.cost]; omega)
      · have hlt : cof j < M := by
          simp only [Cond.Holds, Expr.val, f19', f5'] at hcnd
          exact_mod_cast hcnd
        have hcn : wbCntN M (j+1) cof = wbCntN M j cof+1 := by rw [wbb_cnt_succ, if_pos hlt]
        have hcl : wbCntN M (j+1) cof ≤ nA := (wbb_cnt_le M cof (j+1)).trans (by omega)
        have hnw : (nA:ℤ) ≤ lim.word := le_trans (by exact_mod_cast (show nA ≤ lim.space by omega)) hsw
        refine IEnds.setTo (l := setLocal l2 16 (wbChMask (j+1) cof)) (wbCntN M (j+1) cof : ℤ)
          ⟨?_, ?_⟩ (by trivial) (by simp [Expr.cost] <;> omega) ?_
        · simp only [Expr.Safe, Expr.val, Op.eval, true_and]
          have : frame (setLocal l2 16 (wbChMask (j+1) cof)) 17 = wbCntN M j cof := by
            fsimp [f17]
          rw [this, abs_of_nonneg (by positivity)]
          push_cast
          have : ((wbCntN M j cof : ℕ) : ℤ)+1 ≤ nA := by exact_mod_cast hcn ▸ hcl
          omega
        · simp only [Expr.val, Op.eval]
          have : frame (setLocal l2 16 (wbChMask (j+1) cof)) 17 = wbCntN M j cof := by
            fsimp [f17]
          rw [this, hcn]; push_cast; ring
        · refine post _ ?_ ?_ ?_ ?_
          · fsimp []
          · fsimp []
          · fsimp [f18]
          · intro y hy'
            have n16 : y ≠ 16 := by omega
            have n17 : y ≠ 17 := by omega
            have n18 : y ≠ 18 := by omega
            fsimp [n16, n17, n18, e2 y hy']
      · have hlt : ¬ cof j < M := by
          intro h
          apply hcnd
          simp only [Cond.Holds, Expr.val, f19', f5']
          exact_mod_cast h
        have hcn : wbCntN M (j+1) cof = wbCntN M j cof := by rw [wbb_cnt_succ, if_neg hlt]; rfl
        refine IEnds.skip (post _ ?_ ?_ ?_ ?_)
        · fsimp []
        · fsimp [f17, hcn]
        · fsimp [f18]
        · intro y hy'
          have n16 : y ≠ 16 := by omega
          have n17 : y ≠ 17 := by omega
          have n18 : y ≠ 18 := by omega
          fsimp [n16, n17, n18, e2 y hy']
  · rintro l' μ' r'' ⟨h18, h16, h17, rfl, rfl, hy⟩
    exact ⟨l', rfl, rfl, h16, h17, hy⟩
  · rintro j l' μ' r'' hj ⟨-, -, -, rfl, rfl, hy⟩
    have h2' : frame l' 2 = nA := by rw [hy 2 (by omega), h2]
    exact ⟨by simp [Expr.Safe], by simp [-frame, Expr.val, h2'], by trivial⟩
  · exact le_trans (by exact_mod_cast (show nA ≤ lim.space by omega)) hsw
  · simp only [Expr.cost]
    have e : nA*(1+(24*M+25)+7) = nA*(24*M+33) := by ring
    omega

end Frame

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables: one channel (B), the loop facts
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The memory is as at the start outside the table block of the rank and the scratch arena. -/
def wbbFrm (mem0 : ℕ → ℤ) (tbl rank blk a ar : ℕ) (μ : ℕ → ℤ) : Prop :=
  ∀ z, (z < tbl+rank*blk ∨ (tbl+(rank+1)*blk ≤ z ∧ z < a) ∨ a+ar ≤ z) → μ z = mem0 z

/-- The cells of `(t, deg)` hold the values of the channel. -/
def wbbFact (mem0 μ : ℕ → ℤ) (r : Set ℤ) (M k W cut rb tbl rank mask : ℕ) (opp : Bool) (rem : ℕ)
    (t deg : ℕ) : Prop :=
  ∀ j ≤ rem*W/k, ∀ q < W.choose j, ∀ u < wbE k W opp t,
    ((wbCell tbl k cut W rank t (wbCode k W opp t u) deg (l2wcPre W j+q) : ℕ) : ℤ) ∈ r ∧
    μ (wbCell tbl k cut W rank t (wbCode k W opp t u) deg (l2wcPre W j+q)) =
      wbVal k W opp t rem (wbJof W j q) (fun L => mem0 (rb+1+((L*4^M+mask)*(2*M+1)+deg))) u

/-- All the pairs below `n` (in the order `t·cut+deg`) are done. -/
def wbbDone (mem0 μ : ℕ → ℤ) (r : Set ℤ) (M k W cut rb tbl rank mask : ℕ) (opp : Bool) (rem n : ℕ) :
    Prop :=
  ∀ t < k, ∀ deg < cut, t*cut+deg < n → wbbFact mem0 μ r M k W cut rb tbl rank mask opp rem t deg

theorem wbb_pre_lt {W j q : ℕ} (hj : j ≤ W) (hq : q < W.choose j) : l2wcPre W j+q < 2^W := by
  have h1 : l2wcPre W j+q < l2wcPre W (j+1) := by
    unfold l2wcPre; rw [Finset.sum_range_succ]; omega
  have h2 : l2wcPre W (j+1) ≤ l2wcPre W (W+1) := by
    unfold l2wcPre
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  have h3 : l2wcPre W (W+1) = 2^W := by
    unfold l2wcPre; exact Nat.sum_range_choose W
  omega

theorem wbb_ratio_le {rem k W : ℕ} (hk : 1 ≤ k) (h : rem ≤ k) : rem*W/k ≤ W := by
  rw [Nat.div_le_iff_le_mul_add_pred hk]
  have : rem*W ≤ k*W := Nat.mul_le_mul_right _ h
  have : W*k ≤ W*k+(k-1) := Nat.le_add_right _ _
  nlinarith

/-- A done pair stays done when a later `(t, deg)` writes other cells. -/
theorem wbb_fact_keep {mem0 μ μ' : ℕ → ℤ} {r r' : Set ℤ} {M k W cut rb tbl rank mask : ℕ} {opp : Bool}
    {rem t deg t' deg' a ar : ℕ} (hk : 1 ≤ k) (hW : W ≤ k) (hrem : rem ≤ k) (ht' : t' < k) (hd' : deg' < cut)
    (hne : t' ≠ t ∨ deg' ≠ deg) (ht : t < k) (hd : deg < cut)
    (hcodeT : ∀ u < wbE k W opp t', wbCode k W opp t' u < 4^(2*k))
    (hblk : tbl+(rank+1)*wbBlk k cut W ≤ a)
    (hf : wbbFact mem0 μ r M k W cut rb tbl rank mask opp rem t' deg')
    (hrr : r ⊆ r')
    (hμ : ∀ z, (z < a ∧ ∀ code < 4^(2*k), ∀ c < 2^W,
      z ≠ (tbl+(rank*k+t)*4^(2*k)*(cut*2^W)+deg*2^W)+c+(cut*2^W)*code) → μ' z = μ z) :
    wbbFact mem0 μ' r' M k W cut rb tbl rank mask opp rem t' deg' := by
  intro j hj q hq u hu
  obtain ⟨hl, hv⟩ := hf j hj q hq u hu
  have hjW : j ≤ W := hj.trans (wbb_ratio_le hk hrem)
  have hc := wbb_pre_lt hjW hq
  have hcl := wbb_cell_lt (tbl := tbl) (k := k) (cut := cut) (W := W) (rank := rank) (t := t')
    (code := wbCode k W opp t' u) (deg := deg') (c := l2wcPre W j+q) ht' hc hd' (hcodeT u hu)
  have hbl : wbBlk k cut W = k*4^(2*k)*cut*2^W := rfl
  rw [hbl] at hblk
  refine ⟨hrr hl, ?_⟩
  rw [hμ _ ⟨by omega, fun code hcode c hc2 heq => ?_⟩]
  · exact hv
  · rw [← wbb_cell_eq] at heq
    obtain ⟨e1, e2, -, -⟩ := wbb_cell_inj hc hc2 hd' hd (hcodeT u hu) hcode heq
    rcases hne with h | h <;> exact h (by omega)

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables: one channel (B), one `(t, deg)` call
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The emitted value depends on the data only at the roots. -/
theorem wbb_val_congr {k W : ℕ} (opp : Bool) {t rem : ℕ} (J : ℕ → Bool) (R₁ R₂ : ℕ → ℤ) (u : ℕ)
    (hk : 1 ≤ k) (hW : W ≤ k) (ht : t < k) (h : ∀ L < 12^k, R₁ L = R₂ L) :
    wbVal k W opp t rem J R₁ u = wbVal k W opp t rem J R₂ u := by
  obtain ⟨-, hF2, -⟩ := wbm_siteFacts_done (W := W) opp t J hk hW ht
  unfold wbVal
  dsimp only
  congr 1
  refine wbj_yates_congr _ _ _ _ _ _ _ fun j hj => ?_
  exact wbj_fill_congr _ _ _ _ _ _ _ _ _ _ _ _ _ (h _ (hF2 j hj))

theorem wbb_round (Ct : WBTD) {base : ℕ} {P : Program} (hIC : Installed P (base+1) (Ct.lib (base+1)))
    {lim : Limits} {d : ℕ} (hdd : d < lim.depth) (hdepC : d+1+Ct.depth ≤ lim.depth)
    {mem0 μ : ℕ → ℤ} {live0 r : Set ℤ} {M k W cut rb tbl rank mask cx a Bd : ℕ} {opp : Bool}
    {rem t deg : ℕ} {l : List ℤ}
    (hk : 1 ≤ k) (hW5 : 5*W ≤ k) (ht : t < k) (hrem : rem ≤ k) (hd : deg < cut) (hcut1 : 1 ≤ cut)
    (hcut2 : cut ≤ 2*M+1) (hmask : mask < 4^M)
    (hMat : WBMatAt mem0 live0 (cx+32))
    (hroots : ∀ i < 12^k*4^M*(2*M+1), ((rb+1+i : ℕ) : ℤ) ∈ live0 ∧ |mem0 (rb+1+i)| ≤ Bd)
    (hrb : rb+1+12^k*4^M*(2*M+1) ≤ cx) (hcx : cx+128 ≤ tbl)
    (hblk : tbl+(rank+1)*wbBlk k cut W ≤ a) (hsp : a+wbArC k W ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hwd : ((wbWord k Bd : ℕ) : ℤ) ≤ lim.word)
    (hFrm : wbbFrm mem0 tbl rank (wbBlk k cut W) a (wbArC k W) μ) (hlr : live0 ⊆ r)
    (hcodeT : ∀ t' < k, ∀ u < wbE k W opp t', wbCode k W opp t' u < 4^(2*k))
    (f4 : frame l 4 = a) (f6 : frame l 6 = k) (f7 : frame l 7 = W) (f10 : frame l 10 = tbl)
    (f12 : frame l 12 = ((2^W : ℕ) : ℤ)) (f24 : frame l 24 = if opp then 1 else 0)
    (f26 : frame l 26 = rem) (f27 : frame l 27 = ((cx+32 : ℕ) : ℤ))
    (f28 : frame l 28 = ((4^M*(2*M+1) : ℕ) : ℤ)) (f29 : frame l 29 = ((cut*2^W : ℕ) : ℤ))
    (f30 : frame l 30 = ((rb+1+mask*(2*M+1) : ℕ) : ℤ)) (f31 : frame l 31 = t)
    (f32 : frame l 32 = (((rank*k+t)*4^(2*k)*(cut*2^W) : ℕ) : ℤ)) (f33 : frame l 33 = deg) :
    IEnds lim P d
      (.set 34 (v 10 +' v 32 +' v 33 *' v 12) ;; .set 35 (v 30 +' v 33) ;;
        .call (base+1+Ct.entry) [v 6, v 7, v 24, v 31, v 26, v 27, v 35, v 28, v 34, v 29, v 4] 36)
      ⟨frame l, μ⟩ r (Ct.C*(wbBall W (rem*W/k)*(wbQ k W+1)*(2*k+1))+60)
      fun σ' r' => ∃ l' μ', σ' = ⟨frame l', μ'⟩ ∧ (∀ y, y ≤ 33 → frame l' y = frame l y) ∧ r ⊆ r' ∧
        wbbFrm mem0 tbl rank (wbBlk k cut W) a (wbArC k W) μ' ∧
        wbbFact mem0 μ' r' M k W cut rb tbl rank mask opp rem t deg ∧
        ∀ t' < k, ∀ deg' < cut, (t' ≠ t ∨ deg' ≠ deg) →
          wbbFact mem0 μ r M k W cut rb tbl rank mask opp rem t' deg' →
          wbbFact mem0 μ' r' M k W cut rb tbl rank mask opp rem t' deg' := by
  have hW : W ≤ k := by omega
  have hblk' : wbBlk k cut W = k*4^(2*k)*cut*2^W := rfl
  have hspw : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  have hp2 : 0 < 2^W := by positivity
  have h4p : 0 < 4^(2*k) := by positivity
  obtain ⟨b00, hb00⟩ : ∃ b00, b00 = tbl+(rank*k+t)*4^(2*k)*(cut*2^W)+deg*2^W := ⟨_, rfl⟩
  have hce : ∀ code c, wbCell tbl k cut W rank t code deg c = b00+c+(cut*2^W)*code := fun code c => by
    rw [wbb_cell_eq, hb00]
  have hcr : ∀ code < 4^(2*k), ∀ c < 2^W, tbl+rank*wbBlk k cut W ≤ b00+c+(cut*2^W)*code ∧
      b00+c+(cut*2^W)*code < tbl+(rank+1)*wbBlk k cut W := fun code hc c hc2 => by
    have := wbb_cell_lt (tbl := tbl) (k := k) (cut := cut) (W := W) (rank := rank) (t := t)
      (deg := deg) (c := c) ht hc2 hd hc
    rw [hce] at this
    rw [hblk']; exact this
  have hb00a : b00 < a := by
    have := (hcr 0 h4p 0 hp2).2
    omega
  have hb00t : tbl ≤ b00 := by
    have := (hcr 0 h4p 0 hp2).1
    omega
  have hmul1 : 1 ≤ 4^M*(2*M+1) := Nat.mul_pos (by positivity) (by omega)
  have hl0 : ∀ z, z < tbl → μ z = mem0 z := fun z hz =>
    hFrm z (Or.inl (by omega))
  -- the matrices
  have hMatμ : WBMatAt μ r (cx+32) := fun i hi => by
    obtain ⟨m1, m2⟩ := hMat i hi
    refine ⟨?_, hlr m2⟩
    rw [hl0 _ (by omega)]; exact m1
  -- the roots
  have hrbase : ∀ L < 12^k, rb+1+mask*(2*M+1)+deg+L*(4^M*(2*M+1)) = rb+1+((L*4^M+mask)*(2*M+1)+deg) :=
    fun L _ => wbb_data_eq rb M mask deg L _ rfl
  have hdat : ∀ L < 12^k, ((rb+1+mask*(2*M+1)+deg+L*(4^M*(2*M+1)) : ℕ) : ℤ) ∈ r ∧
      |μ (rb+1+mask*(2*M+1)+deg+L*(4^M*(2*M+1)))| ≤ Bd ∧
      rb+1+mask*(2*M+1)+deg+L*(4^M*(2*M+1)) < a := fun L hL => by
    have hlt := wbb_data_lt (k := k) (M := M) (cut := cut) (mask := mask) (deg := deg) hL hmask hd hcut2
    have hI := hroots _ hlt
    rw [hrbase L hL]
    refine ⟨hlr hI.1, ?_, by omega⟩
    rw [hl0 _ (by omega)]; exact hI.2
  have hcodeA : ∀ code < 4^(2*k), ∀ c < 2^W, b00+c+(cut*2^W)*code < a := fun code hc c hc2 => by
    have := (hcr code hc c hc2).2; omega
  have h2W : 2^W ≤ cut*2^W := Nat.le_mul_of_pos_left _ (by omega)
  have hCall := Ct.spec (base+1) P hIC lim (d+1) μ r k W t rem (cx+32)
    (rb+1+mask*(2*M+1)+deg) (4^M*(2*M+1)) b00 (cut*2^W) a Bd opp hk hW5 ht hrem hMatμ hmul1 hdat h2W
    hcodeA (by omega)
    (fun code hc c hc2 i hi heq => by have := (hcr code hc c hc2).1; omega)
    (fun L hL code hc c hc2 heq => by
      have h1 := (hcr code hc c hc2).1
      have hlt := wbb_data_lt (k := k) (M := M) (cut := cut) (mask := mask) (deg := deg) hL hmask hd hcut2
      have := hrbase L hL
      omega)
    hsp (by omega) hsw hwd
  have hCall' := hCall.mono (T' := Ct.C*(wbBall W (rem*W/k)*(wbQ k W+1)*(2*k+1))) le_rfl
    (fun _ _ _ h => h)
  have hd0a : rb+1+mask*(2*M+1)+deg < a := by
    have := (hdat 0 (by positivity)).2.2
    simpa using this
  have hbw : (b00 : ℤ) ≤ lim.word := hspw _ (by omega)
  have hrw : ((rb+1+mask*(2*M+1)+deg : ℕ) : ℤ) ≤ lim.word := by
    exact hspw _ (by omega)
  have hw0 : (0:ℤ) ≤ lim.word := le_trans (Int.natCast_nonneg _) hsw
  have hrba : tbl+rank*wbBlk k cut W ≤ a := by
    have : rank*wbBlk k cut W ≤ (rank+1)*wbBlk k cut W := Nat.mul_le_mul_right _ (by omega)
    omega
  have hd0 : (0:ℤ) ≤ (deg:ℤ)*((2^W : ℕ) : ℤ) := by positivity
  have hv34 : (tbl : ℤ) + (((rank*k+t)*4^(2*k)*(cut*2^W) : ℕ) : ℤ) + (deg:ℤ)*((2^W : ℕ) : ℤ) = b00 := by
    rw [hb00]; push_cast; ring
  have hs32 : (((rank*k+t)*4^(2*k)*(cut*2^W) : ℕ) : ℤ) ≤ b00 := by
    rw [hb00]; push_cast; have : (0:ℤ) ≤ deg*2^W := by positivity
    have : (0:ℤ) ≤ tbl := by positivity
    linarith
  have hs33 : (deg:ℤ)*((2^W : ℕ) : ℤ) ≤ b00 := by
    rw [hb00]; push_cast; have : (0:ℤ) ≤ tbl := by positivity
    have : (0:ℤ) ≤ (((rank*k+t)*4^(2*k)*(cut*2^W) : ℕ) : ℤ) := by positivity
    push_cast at this; linarith
  refine IEnds.setToThen (l := l) (b00 : ℤ) ⟨?_, ?_⟩ ?_ (by simp [Expr.cost] <;> omega) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, f10, f32, f33, f12, true_and]
    refine ⟨?_, ?_, ?_⟩ <;> rw [abs_of_nonneg (by positivity)] <;> linarith
  · simp only [Expr.val, Op.eval, f10, f32, f33, f12]; exact hv34
  · trivial
  refine IEnds.setToThen (l := setLocal l 34 (b00:ℤ)) ((rb+1+mask*(2*M+1)+deg : ℕ) : ℤ) ⟨?_, ?_⟩ ?_
    (by simp [Expr.cost] <;> omega) ?_
  · have hr30 : ((rb+1+mask*(2*M+1) : ℕ) : ℤ) ≤ lim.word := by
      apply hspw; omega
    have hd33 : (deg : ℤ) ≤ lim.word := by apply hspw; omega
    simp only [Expr.Safe, Expr.val, Op.eval, frame_setLocal, f33, f30, true_and]
    simp [-frame]
    rw [abs_of_nonneg (by positivity)]
    have := hrw; push_cast at this; exact this
  · simp only [Expr.val, Op.eval, frame_setLocal, f33, f30]
    simp
  · trivial
  have hBlk1 : k ≤ wbBlk k cut W := by
    rw [hblk']
    have h1 : 1 ≤ 4^(2*k) := Nat.one_le_pow _ _ (by norm_num)
    have h2 : 1 ≤ cut*2^W := Nat.mul_pos (by omega) hp2
    calc k = k*1*1 := by ring
      _ ≤ k*4^(2*k)*(cut*2^W) := Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
      _ = _ := by ring
  have hBlk2 : cut*2^W ≤ wbBlk k cut W := by
    rw [hblk']
    have h1 : 1 ≤ k*4^(2*k) := Nat.mul_pos (by omega) h4p
    calc cut*2^W = 1*(cut*2^W) := by ring
      _ ≤ k*4^(2*k)*(cut*2^W) := Nat.mul_le_mul_right _ h1
      _ = _ := by ring
  have hmulc : 4^M*(2*M+1) ≤ cx := by
    have : 1 ≤ 12^k := Nat.one_le_pow _ _ (by norm_num)
    have : 4^M*(2*M+1) ≤ 12^k*4^M*(2*M+1) := by
      rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hblka : tbl+(rank+1)*wbBlk k cut W ≤ a := hblk
  have hblkb : wbBlk k cut W ≤ a := by
    have : wbBlk k cut W ≤ (rank+1)*wbBlk k cut W := Nat.le_mul_of_pos_left _ (by omega)
    omega
  refine IEnds.callTo (Q := ?_) hCall' ⟨?_, ?_⟩ ?_ hdd ?_ ?_
  · intro e he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    have hab : ∀ x : ℕ, x ≤ a → (x : ℤ) ≤ lim.word := fun x hx => hspw x (by omega)
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [-frame, Expr.Safe, Expr.val, frame_setLocal, f4, f6, f7, f10, f24, f26, f27, f28, f29, f31, hw0] <;>
      first
      | exact hab _ (by omega)
      | (split_ifs <;> simp [hw0] <;> omega)
      | exact le_trans (by exact_mod_cast (show rb+1+mask*(2*M+1)+deg ≤ a from by
          omega)) hsw
  · simp only [Expr.val, List.map_cons, List.map_nil, frame_setLocal] <;> simp [-frame, f4, f6, f7, f10, f24, f26, f27, f28, f29, f31]
  · intro e he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact reads_reg rfl
  · simp [Expr.cost] <;> omega
  · rintro ret μ' r' ⟨hL, hF, hFa⟩
    refine ⟨setLocal (setLocal (setLocal l 34 (b00:ℤ)) 35 ((rb+1+mask*(2*M+1)+deg : ℕ) : ℤ)) 36 ret, μ', rfl,
      fun y hy => ?_, hL, ?_, ?_, ?_⟩
    · have n34 : y ≠ 34 := by omega
      have n35 : y ≠ 35 := by omega
      have n36 : y ≠ 36 := by omega
      simp only [frame_setLocal] <;> simp [-frame, n34, n35, n36]
    · intro z hz
      have hz' : (z < a ∧ ∀ code < 4^(2*k), ∀ c < 2^W, z ≠ b00+c+(cut*2^W)*code) ∨ a+wbArC k W ≤ z := by
        rcases hz with hz|hz|hz
        · exact Or.inl ⟨by omega, fun code hc c hc2 heq => by have := (hcr code hc c hc2).1; omega⟩
        · exact Or.inl ⟨hz.2, fun code hc c hc2 heq => by have := (hcr code hc c hc2).2; omega⟩
        · exact Or.inr hz
      rw [hF z hz']
      exact hFrm z hz
    · intro j hj q hq u hu
      obtain ⟨hl, hv⟩ := hFa j hj q hq u hu
      rw [hce]
      refine ⟨hl, hv.trans (wbb_val_congr opp _ _ _ u hk hW ht fun L hL => ?_)⟩
      rw [hrbase L hL]
      exact hl0 _ (by
        have := wbb_data_lt (k := k) (M := M) (cut := cut) (mask := mask) (deg := deg) hL hmask hd hcut2
        omega)
    · intro t' ht' deg' hd' hne hf
      refine wbb_fact_keep (a := a) (ar := wbArC k W) hk hW hrem ht' hd' hne ht hd (hcodeT t' ht') hblk hf hL ?_
      intro z ⟨hza, hzn⟩
      refine hF z (Or.inl ⟨hza, fun code hc c hc2 heq => hzn code hc c hc2 ?_⟩)
      rw [heq, hb00]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables: one channel (B), the `(t, deg)` loops
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The global facts of one channel. -/
structure WbbEnv (Ct : WBTD) (base : ℕ) (P : Program) (lim : Limits) (d : ℕ) (mem0 : ℕ → ℤ)
    (live0 : Set ℤ) (M k W cut rb tbl rank mask cx a Bd : ℕ) (opp : Bool) (rem : ℕ) : Prop where
  hIC : Installed P (base+1) (Ct.lib (base+1))
  hdd : d < lim.depth
  hdepC : d+1+Ct.depth ≤ lim.depth
  hk : 1 ≤ k
  hW5 : 5*W ≤ k
  hrem : rem ≤ k
  hcut1 : 1 ≤ cut
  hcut2 : cut ≤ 2*M+1
  hmask : mask < 4^M
  hMat : WBMatAt mem0 live0 (cx+32)
  hroots : ∀ i < 12^k*4^M*(2*M+1), ((rb+1+i : ℕ) : ℤ) ∈ live0 ∧ |mem0 (rb+1+i)| ≤ Bd
  hrb : rb+1+12^k*4^M*(2*M+1) ≤ cx
  hcx : cx+128 ≤ tbl
  hblk : tbl+(rank+1)*wbBlk k cut W ≤ a
  hsp : a+wbArC k W ≤ lim.space
  hsw : (lim.space : ℤ) ≤ lim.word
  hwd : ((wbWord k Bd : ℕ) : ℤ) ≤ lim.word
  hcodeT : ∀ t' < k, ∀ u < wbE k W opp t', wbCode k W opp t' u < 4^(2*k)

/-- The registers of the loops. -/
def wbbRegs (l : List ℤ) (M k W cut rb tbl rank mask cx a : ℕ) (opp : Bool) (rem : ℕ) : Prop :=
  frame l 3 = rank ∧ frame l 4 = a ∧ frame l 6 = k ∧ frame l 7 = W ∧ frame l 8 = cut ∧
  frame l 10 = tbl ∧ frame l 11 = ((4^(2*k) : ℕ) : ℤ) ∧ frame l 12 = ((2^W : ℕ) : ℤ) ∧
  frame l 24 = (if opp then 1 else 0) ∧ frame l 26 = rem ∧ frame l 27 = ((cx+32 : ℕ) : ℤ) ∧
  frame l 28 = ((4^M*(2*M+1) : ℕ) : ℤ) ∧ frame l 29 = ((cut*2^W : ℕ) : ℤ) ∧
  frame l 30 = ((rb+1+mask*(2*M+1) : ℕ) : ℤ)

theorem wbbRegs_congr {l l' : List ℤ} {M k W cut rb tbl rank mask cx a : ℕ} {opp : Bool} {rem : ℕ}
    (h : ∀ y, y ≤ 30 → frame l' y = frame l y) (hR : wbbRegs l M k W cut rb tbl rank mask cx a opp rem) :
    wbbRegs l' M k W cut rb tbl rank mask cx a opp rem := by
  obtain ⟨r3,r4,r6,r7,r8,r10,r11,r12,r24,r26,r27,r28,r29,r30⟩ := hR
  exact ⟨by rw [h 3 (by omega)]; exact r3, by rw [h 4 (by omega)]; exact r4,
    by rw [h 6 (by omega)]; exact r6, by rw [h 7 (by omega)]; exact r7,
    by rw [h 8 (by omega)]; exact r8, by rw [h 10 (by omega)]; exact r10,
    by rw [h 11 (by omega)]; exact r11, by rw [h 12 (by omega)]; exact r12,
    by rw [h 24 (by omega)]; exact r24, by rw [h 26 (by omega)]; exact r26,
    by rw [h 27 (by omega)]; exact r27, by rw [h 28 (by omega)]; exact r28,
    by rw [h 29 (by omega)]; exact r29, by rw [h 30 (by omega)]; exact r30⟩

theorem wbb_idx {cut t t' deg deg' : ℕ} (hc : 0 < cut) (hd : deg < cut) (hd' : deg' < cut)
    (h : t'*cut+deg' < t*cut+deg+1) : t'*cut+deg' < t*cut+deg ∨ (t' = t ∧ deg' = deg) := by
  by_cases heq : t'*cut+deg' = t*cut+deg
  · right
    have e1 : (t'*cut+deg')/cut = t' := by
      rw [mul_comm t' cut, Nat.mul_add_div hc, Nat.div_eq_of_lt hd', add_zero]
    have e2 : (t*cut+deg)/cut = t := by
      rw [mul_comm t cut, Nat.mul_add_div hc, Nat.div_eq_of_lt hd, add_zero]
    have ht : t' = t := by rw [← e1, ← e2, heq]
    subst ht
    exact ⟨rfl, by omega⟩
  · left; omega

/-- The inner loop over `deg`. -/
theorem wbb_tdIn (Ct : WBTD) {base : ℕ} {P : Program} {lim : Limits} {d : ℕ} {mem0 : ℕ → ℤ}
    {live0 : Set ℤ} {M k W cut rb tbl rank mask cx a Bd : ℕ} {opp : Bool} {rem : ℕ}
    (E : WbbEnv Ct base P lim d mem0 live0 M k W cut rb tbl rank mask cx a Bd opp rem)
    {t : ℕ} (ht : t < k) {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {b : ℕ}
    (hb : Ct.C*(wbBall W (rem*W/k)*(wbQ k W+1)*(2*k+1))+60 ≤ b)
    (hR : wbbRegs l M k W cut rb tbl rank mask cx a opp rem) (f31 : frame l 31 = t)
    (f32 : frame l 32 = (((rank*k+t)*4^(2*k)*(cut*2^W) : ℕ) : ℤ)) (hlr : live0 ⊆ r)
    (hFrm : wbbFrm mem0 tbl rank (wbBlk k cut W) a (wbArC k W) μ)
    (hDone : wbbDone mem0 μ r M k W cut rb tbl rank mask opp rem (t*cut)) :
    IEnds lim P d
      (.for 33 (v 8) (
        .set 34 (v 10 +' v 32 +' v 33 *' v 12) ;;
        .set 35 (v 30 +' v 33) ;;
        .call (base+1+Ct.entry) [v 6, v 7, v 24, v 31, v 26, v 27, v 35, v 28, v 34, v 29, v 4] 36))
      ⟨frame l, μ⟩ r (cut*((v 8).cost+b+7)+(v 8).cost+5)
      fun σ' r' => ∃ l' μ', σ' = ⟨frame l', μ'⟩ ∧ (∀ y, y ≤ 32 → frame l' y = frame l y) ∧ r ⊆ r' ∧
        wbbFrm mem0 tbl rank (wbBlk k cut W) a (wbArC k W) μ' ∧
        wbbDone mem0 μ' r' M k W cut rb tbl rank mask opp rem (t*cut+cut) := by
  have hblk' : wbBlk k cut W = k*4^(2*k)*cut*2^W := rfl
  have hcb : cut ≤ a := by
    have h1 : cut ≤ wbBlk k cut W := by
      rw [hblk']
      have : 1 ≤ k*4^(2*k) := Nat.mul_pos (by have := E.hk; omega) (by positivity)
      calc cut = 1*cut*1 := by ring
        _ ≤ k*4^(2*k)*cut*2^W := Nat.mul_le_mul (Nat.mul_le_mul_right _ this) (Nat.one_le_two_pow)
    have h2 : wbBlk k cut W ≤ (rank+1)*wbBlk k cut W := Nat.le_mul_of_pos_left _ (by omega)
    have := E.hblk
    omega
  obtain ⟨r3,r4,r6,r7,r8,r10,r11,r12,r24,r26,r27,r28,r29,r30⟩ := hR
  refine wbb_forFrame (l0 := l) (i := 33) (hi := v 8) (b := b)
    (fun j l' μ' r' => frame l' 33 = j ∧ (∀ y, y ≤ 32 → frame l' y = frame l y) ∧ r ⊆ r' ∧
      wbbFrm mem0 tbl rank (wbBlk k cut W) a (wbArC k W) μ' ∧
      wbbDone mem0 μ' r' M k W cut rb tbl rank mask opp rem (t*cut+j)) cut ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨by fsimp [], fun y hy => ?_, subset_rfl, hFrm, by simpa using hDone⟩
    have : y ≠ 33 := by omega
    fsimp [this]
  · rintro j l' μ' r' hj hf33 ⟨-, hag, hr, hFrm', hDone'⟩
    have hlr' : live0 ⊆ r' := hlr.trans hr
    have hR4 : frame l' 4 = a := by rw [hag 4 (by omega)]; exact r4
    have := wbb_round Ct E.hIC E.hdd E.hdepC (mem0 := mem0) (μ := μ') (live0 := live0) (r := r')
      (M := M) (k := k) (W := W) (cut := cut) (rb := rb) (tbl := tbl) (rank := rank) (mask := mask)
      (cx := cx) (a := a) (Bd := Bd) (opp := opp) (rem := rem) (t := t) (deg := j) (l := l')
      E.hk E.hW5 ht E.hrem hj E.hcut1 E.hcut2 E.hmask E.hMat E.hroots E.hrb E.hcx E.hblk E.hsp E.hsw E.hwd
      hFrm' hlr' E.hcodeT hR4
      (by rw [hag 6 (by omega)]; exact r6) (by rw [hag 7 (by omega)]; exact r7)
      (by rw [hag 10 (by omega)]; exact r10) (by rw [hag 12 (by omega)]; exact r12)
      (by rw [hag 24 (by omega)]; exact r24) (by rw [hag 26 (by omega)]; exact r26)
      (by rw [hag 27 (by omega)]; exact r27) (by rw [hag 28 (by omega)]; exact r28)
      (by rw [hag 29 (by omega)]; exact r29) (by rw [hag 30 (by omega)]; exact r30)
      (by rw [hag 31 (by omega)]; exact f31) (by rw [hag 32 (by omega)]; exact f32) hf33
    refine this.mono hb ?_
    rintro σ' r'' ⟨l'', μ'', rfl, hy, hrr, hFrm'', hFact, hKeep⟩
    refine ⟨l'', μ'', rfl, by rw [hy 33 le_rfl]; exact hf33, ?_, ?_, ?_, ?_, ?_⟩
    · fsimp []
    · intro y hy'
      have : y ≠ 33 := by omega
      rw [frame_setLocal, if_neg (by omega), hy y (by omega), hag y hy']
    · exact hr.trans hrr
    · exact hFrm''
    · intro t' ht' deg' hd' hlt
      have hlt' : t'*cut+deg' < t*cut+j+1 := by omega
      rcases wbb_idx (by have := E.hcut1; omega) hj hd' hlt' with h | ⟨h1, h2⟩
      · refine hKeep t' ht' deg' hd' ?_ (hDone' t' ht' deg' hd' h)
        by_contra hcon
        push_neg at hcon
        rw [hcon.1, hcon.2] at h
        omega
      · subst h1; subst h2; exact hFact
  · rintro l' μ' r' ⟨-, hag, hr, hFrm', hDone'⟩
    exact ⟨l', μ', rfl, hag, hr, hFrm', by simpa using hDone'⟩
  · rintro j l' μ' r' hj ⟨-, hag, hr, -, -⟩
    refine ⟨?_, ?_, reads_reg rfl⟩
    · simp [Expr.Safe]
    · simp only [Expr.val]
      rw [hag 8 (by omega), r8]
  · exact le_trans (by exact_mod_cast (show cut ≤ lim.space by have := E.hsp; omega)) E.hsw
  · exact le_rfl

theorem wbb_blk_ge {k cut W : ℕ} (hk : 1 ≤ k) (hc : 1 ≤ cut) :
    k ≤ wbBlk k cut W ∧ 4^(2*k) ≤ wbBlk k cut W ∧ cut*2^W ≤ wbBlk k cut W := by
  have hblk' : wbBlk k cut W = k*4^(2*k)*cut*2^W := rfl
  have h4 : 1 ≤ 4^(2*k) := Nat.one_le_pow _ _ (by norm_num)
  have h2 : 1 ≤ 2^W := Nat.one_le_two_pow
  rw [hblk']
  refine ⟨?_, ?_, ?_⟩
  · calc k = k*1*1*1 := by ring
      _ ≤ k*4^(2*k)*cut*2^W := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h4) hc) h2
  · calc 4^(2*k) = 1*4^(2*k)*1*1 := by ring
      _ ≤ k*4^(2*k)*cut*2^W := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ hk) hc) h2
  · have h5 : 1 ≤ k*4^(2*k) := Nat.mul_pos (by omega) (by omega)
    calc cut*2^W = 1*cut*2^W := by ring
      _ ≤ k*4^(2*k)*cut*2^W := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h5)

/-- The two loops. -/
theorem wbb_tdOut (Ct : WBTD) {base : ℕ} {P : Program} {lim : Limits} {d : ℕ} {mem0 : ℕ → ℤ}
    {live0 : Set ℤ} {M k W cut rb tbl rank mask cx a Bd : ℕ} {opp : Bool} {rem : ℕ}
    (E : WbbEnv Ct base P lim d mem0 live0 M k W cut rb tbl rank mask cx a Bd opp rem)
    {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {b : ℕ}
    (hb : Ct.C*(wbBall W (rem*W/k)*(wbQ k W+1)*(2*k+1))+60 ≤ b)
    (hR : wbbRegs l M k W cut rb tbl rank mask cx a opp rem) (hlr : live0 ⊆ r)
    (hFrm : wbbFrm mem0 tbl rank (wbBlk k cut W) a (wbArC k W) μ) :
    IEnds lim P d (wbChTD (base+1+Ct.entry)) ⟨frame l, μ⟩ r
      (k*((v 6).cost+(((v 3 *' v 6 +' v 31) *' v 11 *' v 29).cost+1+
        (cut*((v 8).cost+b+7)+(v 8).cost+5))+7)+(v 6).cost+5)
      fun σ' r' => ∃ l' μ', σ' = ⟨frame l', μ'⟩ ∧ r ⊆ r' ∧
        wbbFrm mem0 tbl rank (wbBlk k cut W) a (wbArC k W) μ' ∧
        wbbDone mem0 μ' r' M k W cut rb tbl rank mask opp rem (k*cut) := by
  obtain ⟨hB1, hB2, hB3⟩ := wbb_blk_ge (W := W) E.hk E.hcut1
  have hblk2 : wbBlk k cut W ≤ (rank+1)*wbBlk k cut W := Nat.le_mul_of_pos_left _ (by omega)
  have hBa : wbBlk k cut W ≤ a := by have := E.hblk; omega
  have hspw : ∀ x : ℕ, x ≤ a → (x : ℤ) ≤ lim.word := by
    intro x hx
    have h1 : x ≤ lim.space := by have := E.hsp; omega
    have h2 : (x : ℤ) ≤ lim.space := by exact_mod_cast h1
    exact h2.trans E.hsw
  have hk0 : 0 < k := E.hk
  have hcw : 0 < cut*2^W := Nat.mul_pos (by have := E.hcut1; omega) (by positivity)
  have hdone0 : wbbDone mem0 μ r M k W cut rb tbl rank mask opp rem (0*cut) :=
    fun t ht deg hd h => by omega
  obtain ⟨r3,r4,r6,r7,r8,r10,r11,r12,r24,r26,r27,r28,r29,r30⟩ := id hR
  unfold wbChTD
  refine wbb_forFrame (l0 := l) (i := 31) (hi := v 6)
    (b := ((v 3 *' v 6 +' v 31) *' v 11 *' v 29).cost+1+(cut*((v 8).cost+b+7)+(v 8).cost+5))
    (fun j l' μ' r' => frame l' 31 = j ∧ (∀ y, y ≤ 30 → frame l' y = frame l y) ∧ r ⊆ r' ∧
      wbbFrm mem0 tbl rank (wbBlk k cut W) a (wbArC k W) μ' ∧
      wbbDone mem0 μ' r' M k W cut rb tbl rank mask opp rem (j*cut)) k ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨by fsimp [], fun y hy => ?_, subset_rfl, hFrm, hdone0⟩
    have : y ≠ 31 := by omega
    fsimp [this]
  · rintro j l' μ' r' hj hf31 ⟨-, hag, hr, hFrm', hDone'⟩
    have hR' := wbbRegs_congr (l := l) (l' := l') hag hR
    obtain ⟨q3,q4,q6,q7,q8,q10,q11,q12,q24,q26,q27,q28,q29,q30⟩ := hR'
    have hZa : (rank*k+j)*4^(2*k)*(cut*2^W) < a := by
      have := wbb_cell_lt (tbl := tbl) (k := k) (cut := cut) (W := W) (rank := rank) (t := j)
        (code := 0) (deg := 0) (c := 0) hj (by positivity) E.hcut1 (by positivity)
      rw [wbb_cell_eq] at this
      have h := this.2
      simp only [zero_mul, add_zero, mul_zero] at h
      have hbl := E.hblk
      rw [show wbBlk k cut W = k*4^(2*k)*cut*2^W from rfl] at hbl
      omega
    have h1 : rank*k+j ≤ (rank*k+j)*4^(2*k) := Nat.le_mul_of_pos_right _ (by positivity)
    have h2 : (rank*k+j)*4^(2*k) ≤ (rank*k+j)*4^(2*k)*(cut*2^W) := Nat.le_mul_of_pos_right _ hcw
    have h3 : rank ≤ rank*k := Nat.le_mul_of_pos_right _ hk0
    have h4 : rank*k ≤ rank*k+j := Nat.le_add_right _ _
    refine IEnds.setToThen (l := l') ((((rank*k+j)*4^(2*k)*(cut*2^W) : ℕ)) : ℤ) ⟨?_, ?_⟩ (by trivial)
      (by omega) ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, q3, q6, q11, q29, hf31]
      simp only [true_and]
      have c1 := hspw (rank*k) (by omega)
      have c2 := hspw (rank*k+j) (by omega)
      have c3 := hspw ((rank*k+j)*4^(2*k)) (by omega)
      have c4 := hspw ((rank*k+j)*4^(2*k)*(cut*2^W)) (by omega)
      push_cast at c1 c2 c3 c4
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> rw [abs_of_nonneg (by positivity)] <;> assumption
    · simp only [Expr.val, Op.eval, q3, q6, q11, q29, hf31]
      push_cast; ring
    · refine (wbb_tdIn Ct E hj (l := setLocal l' 32 _) (μ := μ') (r := r') (b := b) hb ?_ ?_ ?_ ?_ hFrm' ?_).mono
        (by omega) ?_
      · refine wbbRegs_congr (l := l') (fun y hy => ?_) ⟨q3,q4,q6,q7,q8,q10,q11,q12,q24,q26,q27,q28,q29,q30⟩
        have : y ≠ 32 := by omega
        fsimp [this]
      · fsimp [hf31]
      · fsimp []
      · exact hlr.trans hr
      · exact hDone'
      · rintro σ' r'' ⟨l'', μ'', rfl, hag2, hr2, hFrm2, hDone2⟩
        refine ⟨l'', μ'', rfl, ?_, ?_, ?_, hr.trans hr2, hFrm2, ?_⟩
        · rw [hag2 31 (by omega)]; fsimp [hf31]
        · fsimp []
        · intro y hy
          have : y ≠ 31 := by omega
          rw [frame_setLocal, if_neg (by omega), hag2 y (by omega), frame_setLocal, if_neg (by omega),
            hag y hy]
        · have : (j+1)*cut = j*cut+cut := by ring
          rw [this]; exact hDone2
  · rintro l' μ' r' ⟨-, hag, hr, hFrm', hDone'⟩
    exact ⟨l', μ', rfl, hr, hFrm', hDone'⟩
  · rintro j l' μ' r' hj ⟨-, hag, hr, -, -⟩
    refine ⟨by simp [Expr.Safe], ?_, reads_reg rfl⟩
    simp only [Expr.val]
    rw [hag 6 (by omega), r6]
  · exact hspw k (by omega)
  · exact le_rfl

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables: one channel (B)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

macro "gsimp" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| ((first | simp only [frame_setLocal] | skip) <;> simp [-frame, $ts,*]))

theorem wbb_ld {lim : Limits} {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {cx i : ℕ} {z : ℤ}
    (hc : frame l 0 = cx) (hi : cx+i < lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hz : μ (cx+i) = z) (hzw : |z| ≤ lim.word) (hr : ((cx+i : ℕ) : ℤ) ∈ r) :
    (M (v 0 +' k i)).Gives lim ⟨frame l, μ⟩ z ∧
      OracleNativeExpressionReads ⟨frame l, μ⟩ r (M (v 0 +' k i)) := by
  have hw : ((cx+i : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hi.le) hsw
  have hsp : ((cx+i : ℕ) : ℤ) < lim.space := by exact_mod_cast hi
  refine ⟨⟨?_, ?_⟩, ⟨⟨trivial, trivial⟩, ?_⟩⟩
  · simp only [Expr.Safe, Limits.Addr, Expr.val, Op.eval, hc, abs_le, true_and]
    push_cast at hw hsp
    have h1 : (0:ℤ) ≤ cx := Int.natCast_nonneg _
    have h2 : (0:ℤ) ≤ i := Int.natCast_nonneg _
    have h3 : (0:ℤ) ≤ lim.word := by linarith
    refine ⟨⟨by linarith, by linarith, hw⟩, by linarith, hsp⟩
  · simp only [Expr.val, Op.eval, hc]
    rw [toNat_natCast_add_natCast]; exact hz
  · simp only [Expr.val, Op.eval, hc]
    exact_mod_cast hr

theorem wbb_ld0 {lim : Limits} {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {cx : ℕ} {z : ℤ}
    (hc : frame l 0 = cx) (hi : cx < lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hz : μ cx = z) (hr : (cx : ℤ) ∈ r) :
    (M (v 0)).Gives lim ⟨frame l, μ⟩ z ∧
      OracleNativeExpressionReads ⟨frame l, μ⟩ r (M (v 0)) := by
  have hsp : (cx : ℤ) < lim.space := by exact_mod_cast hi
  refine ⟨⟨?_, ?_⟩, ⟨trivial, ?_⟩⟩
  · simp only [Expr.Safe, Limits.Addr, Expr.val, hc, abs_le, true_and]
    have h1 : (0:ℤ) ≤ cx := Int.natCast_nonneg _
    have h3 : (0:ℤ) ≤ lim.word := by linarith
    exact ⟨h1, hsp⟩
  · simp only [Expr.val, hc]
    rw [Int.toNat_natCast]; exact hz
  · simp only [Expr.val, hc]
    exact hr

def wbbR0 (l : List ℤ) (cx co nA rank a M k W cut rb tbl : ℕ) (side : Bool) : Prop :=
  frame l 0 = cx ∧ frame l 1 = co ∧ frame l 2 = nA ∧ frame l 3 = rank ∧ frame l 4 = a ∧
  frame l 5 = M ∧ frame l 6 = k ∧ frame l 7 = W ∧ frame l 8 = cut ∧ frame l 9 = rb ∧
  frame l 10 = tbl ∧ frame l 11 = ((4^(2*k) : ℕ) : ℤ) ∧ frame l 12 = ((2^W : ℕ) : ℤ) ∧
  frame l 13 = ((4^M : ℕ) : ℤ) ∧ frame l 14 = ((M/2 : ℕ) : ℤ) ∧ frame l 15 = ((2*M : ℕ) : ℤ) ∧
  frame l 23 = (if side then 1 else 0)

section Steps
variable {lim : Limits} {P : Program} {d : ℕ}

theorem wbb_oppStep {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} (side : Bool) (cnt nO : ℕ)
    (hw1 : (1:ℤ) ≤ lim.word) (h17 : frame l 17 = cnt) (h22 : frame l 22 = nO)
    (h23 : frame l 23 = if side then 1 else 0) :
    IEnds lim P d (.ite (v 23 =' k 1) (.ite (v 22 <' v 17) (.set 24 (k 1)) (.set 24 (k 0)))
      (.ite (v 17 <' v 22) (.set 24 (k 1)) (.set 24 (k 0)))) ⟨frame l, μ⟩ r 40
      (fun σ' r' => ∃ l', σ' = ⟨frame l', μ⟩ ∧ r' = r ∧
        frame l' 24 = (if wbOpp side cnt nO then 1 else 0) ∧ ∀ y, y ≠ 24 → frame l' y = frame l y) := by
  have hw0 : (0:ℤ) ≤ lim.word := by linarith
  have leaf : ∀ (n : ℕ), (n = 0 ∨ n = 1) → ∀ T : ℕ, 2 ≤ T →
      IEnds lim P d (.set 24 (k n)) ⟨frame l, μ⟩ r T
        (fun σ' r' => ∃ l', σ' = ⟨frame l', μ⟩ ∧ r' = r ∧ frame l' 24 = (n : ℤ) ∧
          ∀ y, y ≠ 24 → frame l' y = frame l y) := by
    intro n hn T hT
    refine IEnds.setTo (n : ℤ) ⟨?_, ?_⟩ (by trivial) (by simp [Expr.cost]; omega) ?_
    · rcases hn with rfl | rfl <;> simp [Expr.Safe, hw0, hw1]
    · simp [Expr.val]
    · refine ⟨_, rfl, rfl, by fsimp [], fun y hy => ?_⟩
      fsimp [hy]
  have c1 : ∀ T, 2 ≤ T → ∀ n : ℕ, (n = 0 ∨ n = 1) → IEnds lim P d (.set 24 (k n)) ⟨frame l, μ⟩ r T
        (fun σ' r' => ∃ l', σ' = ⟨frame l', μ⟩ ∧ r' = r ∧ frame l' 24 = (n : ℤ) ∧
          ∀ y, y ≠ 24 → frame l' y = frame l y) := fun T hT n hn => leaf n hn T hT
  cases side
  · have h23' : frame l 23 = 0 := by simpa using h23
    refine IEnds.ite (by simp [Cond.Safe, Expr.Safe, hw1]) ⟨trivial, trivial⟩ (fun hc => ?_) (fun hc => ?_) (by simp [Cond.cost])
    · exfalso
      simp [-frame, Cond.Holds, Expr.val, h23'] at hc
    · refine IEnds.ite ⟨trivial, trivial⟩ ⟨trivial, trivial⟩ (fun hc2 => ?_) (fun hc2 => ?_) (by simp [Cond.cost])
      · simp only [Cond.Holds, Expr.val, h17, h22] at hc2
        have hc2' : cnt < nO := by exact_mod_cast hc2
        refine (c1 _ (by simp [Cond.cost]) 1 (Or.inr rfl)).mono le_rfl ?_
        rintro σ' r' ⟨l', rfl, rfl, h24, hy⟩
        exact ⟨l', rfl, rfl, by simpa [wbOpp, hc2'] using h24, hy⟩
      · simp only [Cond.Holds, Expr.val, h17, h22] at hc2
        have hc2' : ¬ cnt < nO := by exact_mod_cast hc2
        refine (c1 _ (by simp [Cond.cost]) 0 (Or.inl rfl)).mono le_rfl ?_
        rintro σ' r' ⟨l', rfl, rfl, h24, hy⟩
        exact ⟨l', rfl, rfl, by simpa [wbOpp, hc2'] using h24, hy⟩
  · have h23' : frame l 23 = 1 := by simpa using h23
    refine IEnds.ite (by simp [Cond.Safe, Expr.Safe, hw1]) ⟨trivial, trivial⟩ (fun hc => ?_) (fun hc => ?_) (by simp [Cond.cost])
    · refine IEnds.ite ⟨trivial, trivial⟩ ⟨trivial, trivial⟩ (fun hc2 => ?_) (fun hc2 => ?_) (by simp [Cond.cost])
      · simp only [Cond.Holds, Expr.val, h17, h22] at hc2
        have hc2' : nO < cnt := by exact_mod_cast hc2
        refine (c1 _ (by simp [Cond.cost]) 1 (Or.inr rfl)).mono le_rfl ?_
        rintro σ' r' ⟨l', rfl, rfl, h24, hy⟩
        exact ⟨l', rfl, rfl, by simpa [wbOpp, hc2'] using h24, hy⟩
      · simp only [Cond.Holds, Expr.val, h17, h22] at hc2
        have hc2' : ¬ nO < cnt := by exact_mod_cast hc2
        refine (c1 _ (by simp [Cond.cost]) 0 (Or.inl rfl)).mono le_rfl ?_
        rintro σ' r' ⟨l', rfl, rfl, h24, hy⟩
        exact ⟨l', rfl, rfl, by simpa [wbOpp, hc2'] using h24, hy⟩
    · exfalso
      apply hc
      simp [-frame, Cond.Holds, Expr.val, h23']

theorem wbb_maxStep {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} (cnt nO : ℕ)
    (h17 : frame l 17 = cnt) (h22 : frame l 22 = nO) :
    IEnds lim P d (.ite (v 17 <' v 22) (.set 25 (v 22)) (.set 25 (v 17))) ⟨frame l, μ⟩ r 40
      (fun σ' r' => ∃ l', σ' = ⟨frame l', μ⟩ ∧ r' = r ∧ frame l' 25 = ((max cnt nO : ℕ) : ℤ) ∧
        ∀ y, y ≠ 25 → frame l' y = frame l y) := by
  refine IEnds.ite ⟨trivial, trivial⟩ ⟨trivial, trivial⟩ (fun hc => ?_) (fun hc => ?_) (by simp [Cond.cost])
  · simp only [Cond.Holds, Expr.val, h17, h22] at hc
    have hc' : cnt < nO := by exact_mod_cast hc
    refine IEnds.setTo (nO : ℤ) ⟨by simp [Expr.Safe], by simp only [Expr.val]; exact h22⟩ (by trivial)
      (by simp [Expr.cost, Cond.cost]) ⟨_, rfl, rfl, ?_, fun y hy => ?_⟩
    · simp [-frame, max_eq_right hc'.le, frame_setLocal]
    · fsimp [hy]
  · simp only [Cond.Holds, Expr.val, h17, h22] at hc
    have hc' : ¬ cnt < nO := by exact_mod_cast hc
    refine IEnds.setTo (cnt : ℤ) ⟨by simp [Expr.Safe], by simp only [Expr.val]; exact h17⟩ (by trivial)
      (by simp [Expr.cost, Cond.cost]) ⟨_, rfl, rfl, ?_, fun y hy => ?_⟩
    · simp [-frame, max_eq_left (not_lt.mp hc'), frame_setLocal]
    · fsimp [hy]

theorem wbb_remStep {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} (h mx : ℕ)
    (hw1 : (1:ℤ) ≤ lim.word) (hh : (h : ℤ)+1 ≤ lim.word)
    (h14 : frame l 14 = h) (h25 : frame l 25 = mx) :
    IEnds lim P d (.ite (v 25 <' v 14 +' k 1) (.set 26 (v 14 -' v 25)) (.set 26 (k 0)))
      ⟨frame l, μ⟩ r 40
      (fun σ' r' => ∃ l', σ' = ⟨frame l', μ⟩ ∧ r' = r ∧ frame l' 26 = ((h - mx : ℕ) : ℤ) ∧
        ∀ y, y ≠ 26 → frame l' y = frame l y) := by
  have hw0 : (0:ℤ) ≤ lim.word := by linarith
  refine IEnds.ite ⟨by simp [Expr.Safe], by simp only [Expr.Safe, Expr.val, Op.eval, h14, true_and]; exact ⟨hw1, by rw [abs_of_nonneg (by positivity)]; exact hh⟩⟩ ⟨trivial, trivial, trivial⟩
    (fun hc => ?_) (fun hc => ?_) (by simp [Cond.cost])
  · simp only [Cond.Holds, Expr.val, Op.eval, h14, h25] at hc
    have hc' : mx < h+1 := by exact_mod_cast hc
    refine IEnds.setTo ((h - mx : ℕ) : ℤ) ⟨?_, ?_⟩ (by trivial)
      (by simp [Expr.cost, Cond.cost]) ⟨_, rfl, rfl, ?_, fun y hy => ?_⟩
    · simp only [Expr.Safe, Expr.val, Op.eval, h14, h25, true_and]
      rw [abs_le]; constructor <;> push_cast [Nat.cast_sub (by omega : mx ≤ h)] <;> linarith [(Int.natCast_nonneg mx), (Int.natCast_nonneg h), (show (mx:ℤ) ≤ h by exact_mod_cast (by omega : mx ≤ h))]
    · simp only [Expr.val, Op.eval, h14, h25]
      push_cast [Nat.cast_sub (by omega : mx ≤ h)]; ring
    · simp [-frame, frame_setLocal]
    · fsimp [hy]
  · simp only [Cond.Holds, Expr.val, Op.eval, h14, h25] at hc
    have hc' : ¬ mx < h+1 := by exact_mod_cast hc
    refine IEnds.setTo (0 : ℤ) ⟨by simp [Expr.Safe, hw0], by simp [Expr.val]⟩ (by trivial)
      (by simp [Expr.cost, Cond.cost]) ⟨_, rfl, rfl, ?_, fun y hy => ?_⟩
    · simp [-frame, frame_setLocal, show h - mx = 0 by omega]
    · fsimp [hy]

end Steps

set_option maxHeartbeats 16000000 in
theorem frontierL2WBVO_ch_of_done : stub_pi% @frontierL2WBVO_ch_of.stmt := by
  intro Ct
  refine ⟨{ lib := wbChLib Ct, entry := 0, C := Ct.C+4000, depth := Ct.depth+1, spec := ?_ }⟩
  intro base P hInst lim d mem live cx co nA rank a M k W cut sh u0 rb tbl aA Bd side cof hSeg hDense hMat
    hM hMk hW5 hcut1 hcut2 hroots hrb hcx hblk hnA hmask hcoA hco hsp hdep hsw hwd
  obtain ⟨hb0, hIC⟩ := wbChLib_installed Ct hInst
  have hk : 1 ≤ k := by omega
  have hW : W ≤ k := by omega
  obtain ⟨hB1, hB2, hB3⟩ := wbb_blk_ge (W := W) hk hcut1
  have hblk2 : wbBlk k cut W ≤ (rank+1)*wbBlk k cut W := Nat.le_mul_of_pos_left _ (by omega)
  have hBa : wbBlk k cut W ≤ a := by omega
  have hta : tbl ≤ a := by omega
  have hspw : ∀ x : ℕ, x ≤ a → (x : ℤ) ≤ lim.word := by
    intro x hx
    have h1 : x ≤ lim.space := by omega
    have h2 : (x : ℤ) ≤ lim.space := by exact_mod_cast h1
    exact h2.trans hsw
  have hv : ∀ x : ℕ, x ≤ a → |(x : ℤ)| ≤ lim.word := fun x hx => by
    rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact hspw x hx
  have hw0 : (0:ℤ) ≤ lim.word := le_trans (Int.natCast_nonneg _) (hspw 0 (by omega))
  have hw1 : (1:ℤ) ≤ lim.word := by have := hspw 128 (by omega); push_cast at this; linarith
  have h4M : 4^M ≤ cx := by
    have : 1 ≤ 12^k := Nat.one_le_pow _ _ (by norm_num)
    have h : 4^M*(2*M+1) ≤ 12^k*4^M*(2*M+1) := by
      rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)
    have : 4^M ≤ 4^M*(2*M+1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have h2M : 2*M ≤ 4^M := by
    clear * -
    induction M with
    | zero => simp
    | succ n ih => rw [pow_succ]; have := Nat.one_le_pow n 4 (by norm_num); omega
  have hMa : M ≤ a := by omega
  have hka : k ≤ a := by omega
  have hWa : W ≤ a := by omega
  have hcuta : cut ≤ a := by omega
  have hrba : rb ≤ a := by omega
  have htbla : tbl ≤ a := hta
  have h4ka : 4^(2*k) ≤ a := by omega
  have h2Wa : 2^W ≤ a := by
    have : 2^W ≤ cut*2^W := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have h4Ma : 4^M ≤ a := by omega
  have hM2a : M/2 ≤ a := by omega
  have h2Ma : 2*M ≤ a := by omega
  have h00 : frame [(cx:ℤ),(co:ℤ),(nA:ℤ),(rank:ℤ),(a:ℤ)] 0 = cx := rfl
  have h01 : frame [(cx:ℤ),(co:ℤ),(nA:ℤ),(rank:ℤ),(a:ℤ)] 1 = co := rfl
  have h02 : frame [(cx:ℤ),(co:ℤ),(nA:ℤ),(rank:ℤ),(a:ℤ)] 2 = nA := rfl
  have h03 : frame [(cx:ℤ),(co:ℤ),(nA:ℤ),(rank:ℤ),(a:ℤ)] 3 = rank := rfl
  have h04 : frame [(cx:ℤ),(co:ℤ),(nA:ℤ),(rank:ℤ),(a:ℤ)] 4 = a := rfl
  refine IMeets.of_body hb0 ?_
  unfold wbChBody
  obtain ⟨Y, hY⟩ : ∃ Y, Y = wbBall W (wbChRem M nA cof*W/k)*(wbQ k W+1)*(2*k+1) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = Ct.C*Y+60 := ⟨_, rfl⟩
  obtain ⟨Tp, hTp⟩ : ∃ Tp, Tp = nA*(24*M+33)+16 := ⟨_, rfl⟩
  obtain ⟨Ttd, hTtd⟩ : ∃ Ttd, Ttd = k*(cut*(b+8)+30)+10 := ⟨_, rfl⟩
  refine IEnds.mono (T := Tp+Ttd+1000) ?_ ?_ (fun _ _ h => h)
  swap
  · have hball : 1 ≤ wbBall W (wbChRem M nA cof*W/k) := by
      unfold wbBall l2wcPre
      calc 1 = (W.choose 0) := by simp
        _ ≤ _ := Finset.single_le_sum (f := fun i => W.choose i) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr (Nat.succ_pos _))
    have hY1 : 1 ≤ Y := by
      rw [hY]
      have h2 : 1 ≤ wbQ k W+1 := Nat.succ_pos _
      have h3 : 1 ≤ 2*k+1 := Nat.succ_pos _
      calc 1 = 1*1*1 := rfl
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul hball h2) h3
    have hkc : 2 ≤ k*cut := (show 2 ≤ k by omega).trans (Nat.le_mul_of_pos_right _ hcut1)
    have hXk : k*cut ≤ k*cut*Y := Nat.le_mul_of_pos_right _ hY1
    have hTpb : Tp ≤ 4000*(M+1)^2 := by
      rw [hTp]; have := Nat.mul_le_mul_right (24*M+33) hnA; clear * - this hM; nlinarith
    have e1 : k*cut*wbBall W (wbChRem M nA cof*W/k)*(wbQ k W+1)*(2*k+1) = k*cut*Y := by rw [hY]; ring
    have e2 : Ttd = Ct.C*(k*cut*Y)+68*(k*cut)+30*k+10 := by rw [hTtd, hb]; ring
    show _ ≤ (Ct.C+4000)*(k*cut*wbBall W (wbChRem M nA cof*W/k)*(wbQ k W+1)*(2*k+1)+(M+1)^2)
    rw [e1, e2]
    have hk2 : k ≤ k*cut := Nat.le_mul_of_pos_right _ hcut1
    clear * - hTpb hXk hk2 hkc
    nlinarith [Nat.zero_le (Ct.C*(M+1)^2)]
  refine IEnds.setToThen (M:ℤ) ?_ ?_ (by simp [Expr.cost] <;> omega) ?_
  · exact (wbb_ld0 (cx := cx) (by gsimp [h00]) (by omega) hsw (by simpa [wbCxList] using hSeg 0 (by simp [wbCxList])) (by have := hDense 0 (by norm_num) (by norm_num); simpa using this)).1
  · exact (wbb_ld0 (cx := cx) (by gsimp [h00]) (by omega) hsw (by simpa [wbCxList] using hSeg 0 (by simp [wbCxList])) (by have := hDense 0 (by norm_num) (by norm_num); simpa using this)).2
  refine IEnds.setToThen (k:ℤ) ?_ ?_ (by simp [Expr.cost] <;> omega) ?_
  · exact (wbb_ld (cx := cx) (i := 1) (by gsimp [h00]) (by omega) hsw (by simpa [wbCxList] using hSeg 1 (by simp [wbCxList])) (hv _ hka) (by have := hDense 1 (by norm_num) (by norm_num); push_cast; exact_mod_cast this)).1
  · exact (wbb_ld (cx := cx) (i := 1) (by gsimp [h00]) (by omega) hsw (by simpa [wbCxList] using hSeg 1 (by simp [wbCxList])) (hv _ hka) (by have := hDense 1 (by norm_num) (by norm_num); push_cast; exact_mod_cast this)).2
  refine IEnds.setToThen (W:ℤ) ?_ ?_ (by simp [Expr.cost] <;> omega) ?_
  · exact (wbb_ld (cx := cx) (i := 2) (by gsimp [h00]) (by omega) hsw (by simpa [wbCxList] using hSeg 2 (by simp [wbCxList])) (hv _ hWa) (by have := hDense 2 (by norm_num) (by norm_num); push_cast; exact_mod_cast this)).1
  · exact (wbb_ld (cx := cx) (i := 2) (by gsimp [h00]) (by omega) hsw (by simpa [wbCxList] using hSeg 2 (by simp [wbCxList])) (hv _ hWa) (by have := hDense 2 (by norm_num) (by norm_num); push_cast; exact_mod_cast this)).2
  refine IEnds.setToThen (cut:ℤ) ?_ ?_ (by simp [Expr.cost] <;> omega) ?_
  · exact (wbb_ld (cx := cx) (i := 3) (by gsimp [h00]) (by omega) hsw (by simpa [wbCxList] using hSeg 3 (by simp [wbCxList])) (hv _ hcuta) (by have := hDense 3 (by norm_num) (by norm_num); push_cast; exact_mod_cast this)).1
  · exact (wbb_ld (cx := cx) (i := 3) (by gsimp [h00]) (by omega) hsw (by simpa [wbCxList] using hSeg 3 (by simp [wbCxList])) (hv _ hcuta) (by have := hDense 3 (by norm_num) (by norm_num); push_cast; exact_mod_cast this)).2
  refine IEnds.setToThen (rb:ℤ) ?_ ?_ (by simp [Expr.cost] <;> omega) ?_
  · exact (wbb_ld (cx := cx) (i := 7) (by gsimp [h00]) (by omega) hsw (by simpa [wbCxList] using hSeg 7 (by simp [wbCxList])) (hv _ hrba) (by have := hDense 7 (by norm_num) (by norm_num); push_cast; exact_mod_cast this)).1
  · exact (wbb_ld (cx := cx) (i := 7) (by gsimp [h00]) (by omega) hsw (by simpa [wbCxList] using hSeg 7 (by simp [wbCxList])) (hv _ hrba) (by have := hDense 7 (by norm_num) (by norm_num); push_cast; exact_mod_cast this)).2
  refine IEnds.setToThen (tbl:ℤ) ?_ ?_ (by simp [Expr.cost] <;> omega) ?_
  · exact (wbb_ld (cx := cx) (i := 8) (by gsimp [h00]) (by omega) hsw (by simpa [wbCxList] using hSeg 8 (by simp [wbCxList])) (hv _ htbla) (by have := hDense 8 (by norm_num) (by norm_num); push_cast; exact_mod_cast this)).1
  · exact (wbb_ld (cx := cx) (i := 8) (by gsimp [h00]) (by omega) hsw (by simpa [wbCxList] using hSeg 8 (by simp [wbCxList])) (hv _ htbla) (by have := hDense 8 (by norm_num) (by norm_num); push_cast; exact_mod_cast this)).2
  refine IEnds.setToThen ((4^(2*k):ℕ):ℤ) ?_ ?_ (by simp [Expr.cost] <;> omega) ?_
  · exact (wbb_ld (cx := cx) (i := 10) (by gsimp [h00]) (by omega) hsw (by simpa [wbCxList] using hSeg 10 (by simp [wbCxList])) (hv _ h4ka) (by have := hDense 10 (by norm_num) (by norm_num); push_cast; exact_mod_cast this)).1
  · exact (wbb_ld (cx := cx) (i := 10) (by gsimp [h00]) (by omega) hsw (by simpa [wbCxList] using hSeg 10 (by simp [wbCxList])) (hv _ h4ka) (by have := hDense 10 (by norm_num) (by norm_num); push_cast; exact_mod_cast this)).2
  refine IEnds.setToThen ((2^W:ℕ):ℤ) ?_ ?_ (by simp [Expr.cost] <;> omega) ?_
  · exact (wbb_ld (cx := cx) (i := 11) (by gsimp [h00]) (by omega) hsw (by simpa [wbCxList] using hSeg 11 (by simp [wbCxList])) (hv _ h2Wa) (by have := hDense 11 (by norm_num) (by norm_num); push_cast; exact_mod_cast this)).1
  · exact (wbb_ld (cx := cx) (i := 11) (by gsimp [h00]) (by omega) hsw (by simpa [wbCxList] using hSeg 11 (by simp [wbCxList])) (hv _ h2Wa) (by have := hDense 11 (by norm_num) (by norm_num); push_cast; exact_mod_cast this)).2
  refine IEnds.setToThen ((4^M:ℕ):ℤ) ?_ ?_ (by simp [Expr.cost] <;> omega) ?_
  · exact (wbb_ld (cx := cx) (i := 12) (by gsimp [h00]) (by omega) hsw (by simpa [wbCxList] using hSeg 12 (by simp [wbCxList])) (hv _ h4Ma) (by have := hDense 12 (by norm_num) (by norm_num); push_cast; exact_mod_cast this)).1
  · exact (wbb_ld (cx := cx) (i := 12) (by gsimp [h00]) (by omega) hsw (by simpa [wbCxList] using hSeg 12 (by simp [wbCxList])) (hv _ h4Ma) (by have := hDense 12 (by norm_num) (by norm_num); push_cast; exact_mod_cast this)).2
  refine IEnds.setToThen ((M/2:ℕ):ℤ) ?_ ?_ (by simp [Expr.cost] <;> omega) ?_
  · exact (wbb_ld (cx := cx) (i := 13) (by gsimp [h00]) (by omega) hsw (by simpa [wbCxList] using hSeg 13 (by simp [wbCxList])) (hv _ hM2a) (by have := hDense 13 (by norm_num) (by norm_num); push_cast; exact_mod_cast this)).1
  · exact (wbb_ld (cx := cx) (i := 13) (by gsimp [h00]) (by omega) hsw (by simpa [wbCxList] using hSeg 13 (by simp [wbCxList])) (hv _ hM2a) (by have := hDense 13 (by norm_num) (by norm_num); push_cast; exact_mod_cast this)).2
  refine IEnds.setToThen ((2*M:ℕ):ℤ) ?_ ?_ (by simp [Expr.cost] <;> omega) ?_
  · exact (wbb_ld (cx := cx) (i := 14) (by gsimp [h00]) (by omega) hsw (by simpa [wbCxList] using hSeg 14 (by simp [wbCxList])) (hv _ h2Ma) (by have := hDense 14 (by norm_num) (by norm_num); push_cast; exact_mod_cast this)).1
  · exact (wbb_ld (cx := cx) (i := 14) (by gsimp [h00]) (by omega) hsw (by simpa [wbCxList] using hSeg 14 (by simp [wbCxList])) (hv _ h2Ma) (by have := hDense 14 (by norm_num) (by norm_num); push_cast; exact_mod_cast this)).2
  refine IEnds.setToThen (if side then 1 else 0 : ℤ) ?_ ?_ (by simp [Expr.cost] <;> omega) ?_
  · exact (wbb_ld (cx := cx) (i := 6) (by gsimp [h00]) (by omega) hsw (by simpa [wbCxList] using hSeg 6 (by simp [wbCxList])) (by split_ifs <;> simp [hw1, hw0]) (by have := hDense 6 (by norm_num) (by norm_num); push_cast; exact_mod_cast this)).1
  · exact (wbb_ld (cx := cx) (i := 6) (by gsimp [h00]) (by omega) hsw (by simpa [wbCxList] using hSeg 6 (by simp [wbCxList])) (by split_ifs <;> simp [hw1, hw0]) (by have := hDense 6 (by norm_num) (by norm_num); push_cast; exact_mod_cast this)).2
  refine IEnds.seq Tp (Q₁ := fun σ' r' => ∃ l', σ' = ⟨frame l', mem⟩ ∧ r' = live ∧
      frame l' 16 = wbChMask nA cof ∧ frame l' 17 = wbCntN M nA cof ∧
      wbbR0 l' cx co nA rank a M k W cut rb tbl side) ?_ ?_ (by simp only [Expr.cost, Nat.add_zero] <;> omega)
  · refine (wbb_maskLoop co nA M cof ?_ ?_ ?_ hco (by omega) hsw hmask (by exact_mod_cast hspw _ h4Ma) hnA).mono
      (le_of_eq hTp.symm) ?_
    · gsimp [h00,h01,h02,h03,h04]
    · gsimp [h00,h01,h02,h03,h04]
    · gsimp [h00,h01,h02,h03,h04]
    · rintro σ' r' ⟨l', rfl, rfl, f16, f17, hy⟩
      refine ⟨l', rfl, rfl, f16, f17, ?_⟩
      unfold wbbR0
      refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> rw [hy _ (by omega)] <;>
        gsimp [h00,h01,h02,h03,h04]
  rintro σ' live ⟨l2, rfl, rfl, f16, f17, hR0⟩
  obtain ⟨g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13,g14,g15,g23⟩ := hR0
  have hcnt : wbCntN M nA cof ≤ nA := wbb_cnt_le M cof nA
  have hnAa : nA ≤ a := by omega
  refine IEnds.setToThen (((nA - wbCntN M nA cof : ℕ)) : ℤ) ⟨?_, ?_⟩ (by trivial)
    (by simp [Expr.cost] <;> omega) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, g2, f17, true_and]
    have h1 : (wbCntN M nA cof : ℤ) ≤ nA := by exact_mod_cast hcnt
    have h2 : (0:ℤ) ≤ wbCntN M nA cof := Int.natCast_nonneg _
    have h3 : (nA : ℤ) ≤ lim.word := hspw _ hnAa
    rw [abs_le]; constructor <;> linarith
  · simp only [Expr.val, Op.eval, g2, f17]
    push_cast [Nat.cast_sub hcnt]; ring
  set L1 := setLocal l2 22 (((nA - wbCntN M nA cof : ℕ)) : ℤ) with hL1
  have a17 : frame L1 17 = wbCntN M nA cof := by rw [hL1]; gsimp [f17]
  have a22 : frame L1 22 = ((nA - wbCntN M nA cof : ℕ) : ℤ) := by rw [hL1]; gsimp []
  have a23 : frame L1 23 = if side then 1 else 0 := by rw [hL1]; gsimp [g23]
  have a14 : frame L1 14 = ((M/2 : ℕ) : ℤ) := by rw [hL1]; gsimp [g14]
  refine IEnds.seq 40 (Q₁ := fun σ' r' => ∃ l', σ' = ⟨frame l', mem⟩ ∧ r' = live ∧
      frame l' 24 = (if wbChOpp M side nA cof then 1 else 0) ∧ ∀ y, y ≠ 24 → frame l' y = frame L1 y) ?_ ?_
    (by simp only [Expr.cost] <;> omega)
  · exact (wbb_oppStep (l := L1) side _ _ hw1 a17 a22 a23).mono le_rfl
      (fun σ' r' ⟨l', h1, h2, h3, h4⟩ => ⟨l', h1, h2, h3, h4⟩)
  rintro σ' live ⟨l3, rfl, rfl, f24, h3⟩
  have b17 : frame l3 17 = wbCntN M nA cof := by rw [h3 17 (by omega), a17]
  have b22 : frame l3 22 = ((nA - wbCntN M nA cof : ℕ) : ℤ) := by rw [h3 22 (by omega), a22]
  refine IEnds.seq 40 (Q₁ := fun σ' r' => ∃ l', σ' = ⟨frame l', mem⟩ ∧ r' = live ∧
      frame l' 25 = ((max (wbCntN M nA cof) (nA - wbCntN M nA cof) : ℕ) : ℤ) ∧
      ∀ y, y ≠ 25 → frame l' y = frame l3 y) ?_ ?_ (by simp only [Expr.cost] <;> omega)
  · exact (wbb_maxStep (l := l3) _ _ b17 b22).mono le_rfl
      (fun σ' r' ⟨l', h1, h2, h3, h4⟩ => ⟨l', h1, h2, h3, h4⟩)
  rintro σ' live ⟨l4, rfl, rfl, f25, h4⟩
  have c14 : frame l4 14 = ((M/2 : ℕ) : ℤ) := by rw [h4 14 (by omega), h3 14 (by omega), a14]
  have hM2w : ((M/2 : ℕ) : ℤ) + 1 ≤ lim.word := by
    have := hspw (M/2+1) (by omega); push_cast at this; exact this
  refine IEnds.seq 40 (Q₁ := fun σ' r' => ∃ l', σ' = ⟨frame l', mem⟩ ∧ r' = live ∧
      frame l' 26 = ((wbChRem M nA cof : ℕ) : ℤ) ∧ ∀ y, y ≠ 26 → frame l' y = frame l4 y) ?_ ?_
    (by simp only [Expr.cost] <;> omega)
  · exact (wbb_remStep (l := l4) (M/2) _ hw1 hM2w c14 f25).mono le_rfl
      (fun σ' r' ⟨l', h1, h2, h3, h4⟩ => ⟨l', h1, h2, h3, h4⟩)
  rintro σ' live ⟨l5, rfl, rfl, f26, h5⟩
  have key : ∀ y, y ≠ 22 → y ≠ 24 → y ≠ 25 → y ≠ 26 → frame l5 y = frame l2 y := fun y n22 n24 n25 n26 => by
    rw [h5 y n26, h4 y n25, h3 y n24, hL1]; gsimp [n22]
  have e0 : frame l5 0 = cx := by rw [key 0 (by omega) (by omega) (by omega) (by omega)]; exact g0
  have e3 : frame l5 3 = rank := by rw [key 3 (by omega) (by omega) (by omega) (by omega)]; exact g3
  have e4 : frame l5 4 = a := by rw [key 4 (by omega) (by omega) (by omega) (by omega)]; exact g4
  have e6 : frame l5 6 = k := by rw [key 6 (by omega) (by omega) (by omega) (by omega)]; exact g6
  have e7 : frame l5 7 = W := by rw [key 7 (by omega) (by omega) (by omega) (by omega)]; exact g7
  have e8 : frame l5 8 = cut := by rw [key 8 (by omega) (by omega) (by omega) (by omega)]; exact g8
  have e9 : frame l5 9 = rb := by rw [key 9 (by omega) (by omega) (by omega) (by omega)]; exact g9
  have e10 : frame l5 10 = tbl := by rw [key 10 (by omega) (by omega) (by omega) (by omega)]; exact g10
  have e11 : frame l5 11 = ((4^(2*k) : ℕ) : ℤ) := by rw [key 11 (by omega) (by omega) (by omega) (by omega)]; exact g11
  have e12 : frame l5 12 = ((2^W : ℕ) : ℤ) := by rw [key 12 (by omega) (by omega) (by omega) (by omega)]; exact g12
  have e13 : frame l5 13 = ((4^M : ℕ) : ℤ) := by rw [key 13 (by omega) (by omega) (by omega) (by omega)]; exact g13
  have e15 : frame l5 15 = ((2*M : ℕ) : ℤ) := by rw [key 15 (by omega) (by omega) (by omega) (by omega)]; exact g15
  have e16 : frame l5 16 = wbChMask nA cof := by rw [key 16 (by omega) (by omega) (by omega) (by omega)]; exact f16
  have e24 : frame l5 24 = (if wbChOpp M side nA cof then 1 else 0) := by
    rw [h5 24 (by omega), h4 24 (by omega), f24]
  have hm12 : 4^M*(2*M+1) ≤ 12^k*4^M*(2*M+1) := by
    have : 1 ≤ 12^k := Nat.one_le_pow _ _ (by norm_num)
    rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hmulc : 4^M*(2*M+1) ≤ cx := by omega
  have hmk2 : wbChMask nA cof*(2*M+1) ≤ 4^M*(2*M+1) := Nat.mul_le_mul_right _ hmask.le
  have hcw : cut*2^W ≤ a := by omega
  have hrb30 : rb+1+wbChMask nA cof*(2*M+1) ≤ a := by omega
  have hcx32 : cx+32 ≤ a := by omega
  have p32 : (32:ℤ) ≤ lim.word := by have := hspw 32 (by omega); push_cast at this; exact this
  have pcx : (cx:ℤ)+32 ≤ lim.word := by have := hspw (cx+32) (by omega); push_cast at this; exact this
  have p2M1 : 2*(M:ℤ)+1 ≤ lim.word := by have := hspw (2*M+1) (by omega); push_cast at this; exact this
  have pprod : (4:ℤ)^M*(2*M+1) ≤ lim.word := by
    have := hspw (4^M*(2*M+1)) (by omega); push_cast at this; exact this
  have pcw : (cut:ℤ)*2^W ≤ lim.word := by have := hspw (cut*2^W) (by omega); push_cast at this; exact this
  have prb1 : (rb:ℤ)+1 ≤ lim.word := by have := hspw (rb+1) (by omega); push_cast at this; exact this
  have pmk : (wbChMask nA cof:ℤ)*(2*M+1) ≤ lim.word := by
    have := hspw (wbChMask nA cof*(2*M+1)) (by omega); push_cast at this; exact this
  have ptot : (rb:ℤ)+1+(wbChMask nA cof:ℤ)*(2*M+1) ≤ lim.word := by
    have := hspw (rb+1+wbChMask nA cof*(2*M+1)) (by omega); push_cast at this; exact this
  -- set 27
  refine IEnds.setToThen (((cx+32 : ℕ)) : ℤ) ⟨?_, ?_⟩ (by trivial) (by simp [Expr.cost] <;> omega) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, e0, true_and]
    repeat' apply And.intro
    all_goals first | trivial | (push_cast; first | assumption | linarith) | (rw [abs_of_nonneg (by positivity)]; push_cast; first | assumption | linarith)
  · simp only [Expr.val, Op.eval, e0]; push_cast; ring
  refine IEnds.setToThen (((4^M*(2*M+1) : ℕ)) : ℤ) ⟨?_, ?_⟩ (by trivial) (by simp [Expr.cost] <;> omega) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, frame_setLocal]
    simp [-frame, e13, e15]
    repeat' apply And.intro
    all_goals first | trivial | (push_cast; first | assumption | linarith) | (rw [abs_of_nonneg (by positivity)]; push_cast; first | assumption | linarith)
  · simp only [Expr.val, Op.eval, frame_setLocal]
    simp [-frame, e13, e15]
  refine IEnds.setToThen (((cut*2^W : ℕ)) : ℤ) ⟨?_, ?_⟩ (by trivial) (by simp [Expr.cost] <;> omega) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, frame_setLocal]
    simp [-frame, e8, e12]
    repeat' apply And.intro
    all_goals first | trivial | (push_cast; first | assumption | linarith) | (rw [abs_of_nonneg (by positivity)]; push_cast; first | assumption | linarith)
  · simp only [Expr.val, Op.eval, frame_setLocal]
    simp [-frame, e8, e12]
  refine IEnds.setToThen (((rb+1+wbChMask nA cof*(2*M+1) : ℕ)) : ℤ) ⟨?_, ?_⟩ (by trivial)
    (by simp [Expr.cost] <;> omega) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, frame_setLocal]
    simp [-frame, e9, e15, e16]
    repeat' apply And.intro
    all_goals first | trivial | (push_cast; first | assumption | linarith) | (rw [abs_of_nonneg (by positivity)]; push_cast; first | assumption | linarith)
  · simp only [Expr.val, Op.eval, frame_setLocal]
    simp [-frame, e9, e15, e16]
  have E : WbbEnv Ct base P lim d mem live M k W cut rb tbl rank (wbChMask nA cof) cx a Bd
      (wbChOpp M side nA cof) (wbChRem M nA cof) :=
    { hIC := hIC, hdd := by omega, hdepC := by omega, hk := hk, hW5 := hW5
      hrem := (wbm_rem_le M nA cof).trans (by omega), hcut1 := hcut1, hcut2 := hcut2, hmask := hmask
      hMat := hMat, hroots := hroots, hrb := hrb, hcx := hcx, hblk := by omega, hsp := hsp
      hsw := hsw, hwd := hwd
      hcodeT := fun t ht u hu => (wbm_siteFacts_done (wbChOpp M side nA cof) t (fun _ => false) hk hW ht).2.2.1 u hu }
  have hRg : ∀ L : List ℤ, frame L 3 = rank → frame L 4 = a → frame L 6 = k → frame L 7 = W → frame L 8 = cut →
      frame L 10 = tbl → frame L 11 = ((4^(2*k) : ℕ) : ℤ) → frame L 12 = ((2^W : ℕ) : ℤ) →
      frame L 24 = (if wbChOpp M side nA cof then 1 else 0) → frame L 26 = (wbChRem M nA cof : ℕ) →
      frame L 27 = ((cx+32 : ℕ) : ℤ) → frame L 28 = ((4^M*(2*M+1) : ℕ) : ℤ) →
      frame L 29 = ((cut*2^W : ℕ) : ℤ) → frame L 30 = ((rb+1+wbChMask nA cof*(2*M+1) : ℕ) : ℤ) →
      wbbRegs L M k W cut rb tbl rank (wbChMask nA cof) cx a (wbChOpp M side nA cof) (wbChRem M nA cof) :=
    fun L h3 h4 h6 h7 h8 h10 h11 h12 h24 h26 h27 h28 h29 h30 =>
      ⟨h3, h4, h6, h7, h8, h10, h11, h12, h24, h26, h27, h28, h29, h30⟩
  refine IEnds.seq Ttd (Q₁ := fun σ' r' => ∃ l' μ', σ' = ⟨frame l', μ'⟩ ∧ live ⊆ r' ∧
      wbbFrm mem tbl rank (wbBlk k cut W) a (wbArC k W) μ' ∧
      wbbDone mem μ' r' M k W cut rb tbl rank (wbChMask nA cof) (wbChOpp M side nA cof)
        (wbChRem M nA cof) (k*cut)) ?_ ?_ (by simp only [Expr.cost] <;> omega)
  · refine (wbb_tdOut Ct E (b := b) (le_of_eq (by rw [hb, hY])) (hRg _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      subset_rfl (fun z _ => rfl)).mono ?_ (fun σ' r' h => h)
    · gsimp [e3]
    · gsimp [e4]
    · gsimp [e6]
    · gsimp [e7]
    · gsimp [e8]
    · gsimp [e10]
    · gsimp [e11]
    · gsimp [e12]
    · gsimp [e24]
    · gsimp [f26]
    · gsimp []
    · gsimp []
    · gsimp []
    · gsimp []
    · rw [hTtd]
      simp only [Expr.cost]
      ring_nf
      omega
  · rintro σ' live ⟨l8, μ8, rfl, hlr8, hFrm8, hDone8⟩
    refine IEnds.setTo (0:ℤ) ⟨by simp [Expr.Safe, hw0], by simp [Expr.val]⟩ (by trivial)
      (by simp [Expr.cost] <;> omega) ?_
    refine ⟨hlr8, hFrm8, fun t ht deg hd j hj q hq u hu => ?_⟩
    have hidx : t*cut+deg < k*cut := by
      have := Nat.mul_le_mul_right cut (Nat.succ_le_of_lt ht); rw [Nat.succ_mul] at this; omega
    exact hDone8 t ht deg hd hidx j hj q hq u hu

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables, A2: the code of the graded channel visitor

Frame `[cx]`, then `1 cut, 2 sh, 3 u0, 4 aA (the coordinates), 5 S = 2M, 6 a = aA+S+4 (the arena
of a channel), 7 j (the size), 8 c (the channel counter `pre j+g`), 9 more, 10 tmp`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam Finset

noncomputable section

/-- One channel: its rank, the call, the next subset. -/
def wbA2Inner (pStep pB : ℕ) : Stmt :=
  .set 10 (v 8 *' v 2 +' v 3) ;;
  .call pB [v 0, v 4, v 7, v 10, v 6] 10 ;;
  .set 8 (v 8 +' k 1) ;;
  .call pStep [v 7, v 5, v 4] 9 ;; .skip

/-- One size. -/
def wbA2Outer (pSuf pStep pB : ℕ) : Stmt :=
  .call pSuf [v 7, v 4, k 0] 10 ;; .set 9 (k 1) ;;
  .while (k 0 <' v 9) (wbA2Inner pStep pB) ;; .set 7 (v 7 +' k 1) ;; .skip

def wbA2Body (pSuf pStep pB : ℕ) : Stmt :=
  .set 1 (M (v 0 +' k 3)) ;; .set 2 (M (v 0 +' k 4)) ;; .set 3 (M (v 0 +' k 5)) ;;
  .set 4 (M (v 0 +' k 9)) ;; .set 5 (M (v 0 +' k 14)) ;; .set 6 (v 4 +' v 5 +' k 4) ;;
  .set 7 (k 0) ;; .set 8 (k 0) ;;
  .while (v 7 <' v 1) (wbA2Outer pSuf pStep pB) ;; .set 0 (k 0)

def wbA2Lib (B : WBCh) (base : ℕ) : Program :=
  [wbA2Body (base+1) (base+3) (base+4+B.entry), selectorSubsetSuffixBody, selectorSubsetPivotBody,
    selectorSubsetStepBody (base+2) (base+1)] ++ B.lib (base+4)

/-- The register list. -/
def wbA2Fr (cx cut sh u0 aA S a j c more tmp : ℤ) : List ℤ :=
  [cx, cut, sh, u0, aA, S, a, j, c, more, tmp]

theorem wbA2Lib_installed (B : WBCh) {P : Program} {base : ℕ} (h : Installed P base (wbA2Lib B base)) :
    P[base+0]? = some (wbA2Body (base+1) (base+3) (base+4+B.entry)) ∧
    P[base+1]? = some selectorSubsetSuffixBody ∧ P[base+2]? = some selectorSubsetPivotBody ∧
    P[base+3]? = some (selectorSubsetStepBody (base+2) (base+1)) ∧
    Installed P (base+4) (B.lib (base+4)) := by
  unfold wbA2Lib at h
  refine ⟨?_,?_,?_,?_,?_⟩
  · have := h 0 (by simp); simpa using this
  · have := h 1 (by simp); simpa using this
  · have := h 2 (by simp); simpa using this
  · have := h 3 (by simp); simpa using this
  · intro i hi
    have := h (4+i) (by simp; omega)
    rw [show base+(4+i) = base+4+i by omega] at this
    rw [this, List.getElem?_append_right (by simp)]
    simp

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

set_option linter.unusedSimpArgs false
namespace APSPResearch
namespace Frontier
open Light
noncomputable section

theorem wbA1_ceil_iff (M j : ℕ) : j < ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊ ↔ 1000*j < 10107*M := by
  rw [Nat.lt_ceil]
  constructor <;> intro h
  · have : ((1000*j : ℕ) : ℝ) < ((10107*M : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · have : ((1000*j : ℕ) : ℝ) < ((10107*M : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at this; linarith

theorem wbA1_ceil_ge (M : ℕ) : 10*M ≤ ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊ := by
  have h1 : ((10*M : ℕ) : ℝ) ≤ (10107/1000 : ℝ)*(M : ℝ) := by
    push_cast; have : (0:ℝ) ≤ M := Nat.cast_nonneg _; linarith
  exact_mod_cast h1.trans (Nat.le_ceil _)

theorem wbA1_pre_le (M cut : ℕ) (hc : cut ≤ 2*M+1) : l2wcPre (2*M) cut ≤ 4^M := by
  unfold l2wcPre
  calc ∑ i ∈ Finset.range cut, (2*M).choose i ≤ ∑ i ∈ Finset.range (2*M+1), (2*M).choose i :=
        Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr hc)
    _ = 2^(2*M) := Nat.sum_range_choose _
    _ = 4^M := by rw [pow_mul]; norm_num

theorem wbA1_win_le (M : ℕ) : (36*M+24)/25 ≤ 2*M := by
  rcases Nat.eq_zero_or_pos M with rfl | h
  · norm_num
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
# L2 writer, raw bands: `frontierL2WBV_rawBands`
-/

namespace APSPResearch
namespace Frontier

noncomputable section

theorem frontierL2WBV_rawBands_done : stub_pi% @frontierL2WBV_rawBands.stmt :=
  fun ps => frontierL2WBV_rawBands_of ps (l2wbvBandSrc ps) (l2wbvBandFwht ps)


end

end Frontier
end APSPResearch

end
