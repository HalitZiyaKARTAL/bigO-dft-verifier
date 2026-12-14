import Submission.M31
import Submission.M32
import Submission.M37
import Submission.M4
import Submission.M41
import Submission.M58
import Submission.M6
import Submission.M64
import Submission.M71
import Submission.M72
import Submission.M73
import Submission.M75
import Submission.M77

set_option autoImplicit true
set_option maxHeartbeats 800000

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 builder, B1 code: initialized runs of the two length loops and the record emission
-/

namespace APSPResearch
namespace Frontier

open Light

section Loops

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 1000000 in
/-- `lengths[i] := cut - lengths[i]` for `i < cop`. -/
theorem l2_trans_iends {σ : State} {r : Set ℤ} {Lb cut cop : ℕ} (f : ℕ → ℕ)
    (h15 : σ.loc 15 = Lb) (h11 : σ.loc 11 = cut) (h12 : σ.loc 12 = cop)
    (hf : ∀ i < cop, f i ≤ cut) (hmem : ∀ i < cop, σ.mem (Lb+i) = f i)
    (hspan : oracleLightDenseSpan r Lb cop) (hRoom : Lb+cop ≤ lim.space)
    (hW : (lim.space : ℤ) ≤ lim.word) (hcut : (cut : ℤ) ≤ lim.word) :
    IEnds lim P d l2LayTrans σ r (cop*20+10) (fun σ' r' => (∀ i, i ≠ 21 → σ'.loc i = σ.loc i) ∧
      (∀ i < cop, σ'.mem (Lb+i) = (cut : ℤ)-f i) ∧ (∀ z, Outside Lb cop z → σ'.mem z = σ.mem z) ∧
      oracleLightDenseSpan r' Lb cop ∧ r ⊆ r') := by
  unfold l2LayTrans
  refine IEnds.for (fun j σ' r' => (∀ i, i ≠ 21 → σ'.loc i = σ.loc i) ∧
      (∀ i < j, σ'.mem (Lb+i) = (cut : ℤ)-f i) ∧ (∀ i, j ≤ i → i < cop → σ'.mem (Lb+i) = f i) ∧
      (∀ z, Outside Lb cop z → σ'.mem z = σ.mem z) ∧ oracleLightDenseSpan r' Lb cop ∧ r ⊆ r')
    cop 12 ?_ ?_ ?_ ?_ (by omega) (by simp [Expr.cost])
  · exact ⟨fun i hi => by simp [Function.update_of_ne hi],fun i hi => absurd hi (by omega),
      fun i _ hi => hmem i hi,fun z _ => rfl,hspan,subset_rfl⟩
  · intro j σ' r' hj hc ⟨hl,hlo,hhi,hout,hsp,hsub⟩
    have hL15 : σ'.loc 15 = Lb := by rw [hl 15 (by omega),h15]
    have hL11 : σ'.loc 11 = cut := by rw [hl 11 (by omega),h11]
    have hread : σ'.mem (Lb+j) = f j := hhi j le_rfl hj
    have hfj := hf j hj
    have hA : (v 15 +' v 21).val σ' = ((Lb+j : ℕ) : ℤ) := by
      simp [Expr.val,Op.eval,hL15,hc]
    have hLive : ((Lb+j : ℕ) : ℤ) ∈ r' := by
      have := hsp j (by omega) (by omega)
      simpa using this
    have hRoomZ : ((Lb+cop : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hRoom
    push_cast at hRoomZ
    have hE : (v 11 -' M (v 15 +' v 21)).val σ' = (cut : ℤ)-f j := by
      simp only [Expr.val,Op.eval] at hA ⊢
      rw [hA,Int.toNat_natCast,hread,hL11]
    refine IEnds.store ?_ ?_ ?_ ?_ ?_ (by simp [Expr.cost]) ?_
    · refine ⟨trivial,trivial,?_⟩
      change |(v 15 +' v 21).val σ'| ≤ lim.word
      rw [hA,abs_le]; constructor <;> omega
    · refine ⟨trivial,⟨⟨trivial,trivial,?_⟩,?_⟩,?_⟩
      · change |(v 15 +' v 21).val σ'| ≤ lim.word
        rw [hA,abs_le]; constructor <;> omega
      · rw [hA]; constructor <;> omega
      · change |(v 11 -' M (v 15 +' v 21)).val σ'| ≤ lim.word
        rw [hE,abs_le]; constructor <;> omega
    · rw [hA]; constructor <;> omega
    · exact ⟨trivial,trivial⟩
    · refine ⟨trivial,⟨trivial,trivial⟩,?_⟩
      rw [hA]; exact hLive
    · rw [hA,hE,Int.toNat_natCast]
      refine ⟨by simp [hc],fun i hi => ?_,fun i hi => ?_,fun i hi hic => ?_,fun z hz => ?_,?_,?_⟩
      · change Function.update σ'.loc 21 _ i = _
        rw [Function.update_of_ne hi]
        exact hl i hi
      · change Function.update σ'.mem (Lb+j) _ (Lb+i) = _
        by_cases h : i = j
        · subst h; rw [Function.update_self]
        · rw [Function.update_of_ne (by omega)]; exact hlo i (by omega)
      · change Function.update σ'.mem (Lb+j) _ (Lb+i) = _
        rw [Function.update_of_ne (by omega)]
        exact hhi i (by omega) hic
      · change Function.update σ'.mem (Lb+j) _ z = _
        rw [Function.update_of_ne (by unfold Outside at hz; omega)]
        exact hout z hz
      · intro i hi0 hi1
        exact Set.mem_insert_of_mem _ (hsp i hi0 hi1)
      · exact hsub.trans (Set.subset_insert _ _)
  · intro σ' r' hc ⟨hl,hlo,_,hout,hsp,hsub⟩
    exact ⟨hl,hlo,hout,hsp,hsub⟩
  · intro j σ' r' _ _ ⟨hl,_⟩
    refine ⟨trivial,?_,trivial⟩
    simp [Expr.val,hl 12 (by omega),h12]

set_option maxHeartbeats 1000000 in
/-- `lengths[cop+i] := lengths[i]` for `i < jobs-cop`: the first `cop` cells repeat. -/
theorem l2_repl_iends {σ : State} {r : Set ℤ} {Lb cop jobs : ℕ} (f : ℕ → ℤ)
    (h15 : σ.loc 15 = Lb) (h12 : σ.loc 12 = cop) (h13 : σ.loc 13 = jobs)
    (hcj : cop ≤ jobs) (hz : cop = 0 → jobs = 0)
    (hmem : ∀ i < cop, σ.mem (Lb+i) = f i)
    (hspan : oracleLightDenseSpan r Lb cop) (hRoom : Lb+jobs ≤ lim.space)
    (hW : (lim.space : ℤ) ≤ lim.word) :
    IEnds lim P d l2LayRepl σ r ((jobs-cop)*22+10) (fun σ' r' =>
      (∀ i, i ≠ 22 → σ'.loc i = σ.loc i) ∧
      (∀ i < jobs, σ'.mem (Lb+i) = f (i%cop)) ∧
      (∀ z, Outside (Lb+cop) (jobs-cop) z → σ'.mem z = σ.mem z) ∧
      oracleLightDenseSpan r' Lb jobs ∧ r ⊆ r') := by
  unfold l2LayRepl
  have hRoomZ : ((Lb+jobs : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hRoom
  push_cast at hRoomZ
  refine IEnds.for (fun j σ' r' => (∀ i, i ≠ 22 → σ'.loc i = σ.loc i) ∧
      (∀ i < cop+j, σ'.mem (Lb+i) = f (i%cop)) ∧
      (∀ z, Outside (Lb+cop) (jobs-cop) z → σ'.mem z = σ.mem z) ∧
      oracleLightDenseSpan r' Lb (cop+j) ∧ r ⊆ r')
    (jobs-cop) 12 ?_ ?_ ?_ ?_ (by omega) (by simp [Expr.cost])
  · refine ⟨fun i hi => by simp [Function.update_of_ne hi],fun i hi => ?_,fun z _ => rfl,
      by simpa using hspan,subset_rfl⟩
    rw [Nat.mod_eq_of_lt (by omega)]
    exact hmem i (by omega)
  · intro j σ' r' hj hc ⟨hl,hval,hout,hsp,hsub⟩
    have hc0 : 0 < cop := by
      rcases Nat.eq_zero_or_pos cop with h | h
      · have := hz h; omega
      · exact h
    have hL15 : σ'.loc 15 = Lb := by rw [hl 15 (by omega),h15]
    have hL12 : σ'.loc 12 = cop := by rw [hl 12 (by omega),h12]
    have hA : ((v 15 +' v 12) +' v 22).val σ' = ((Lb+(cop+j) : ℕ) : ℤ) := by
      simp [Expr.val,Op.eval,hL15,hL12,hc]; ring
    have hB : (v 15 +' v 22).val σ' = ((Lb+j : ℕ) : ℤ) := by
      simp [Expr.val,Op.eval,hL15,hc]
    have hread : σ'.mem (Lb+j) = f (j%cop) := hval j (by omega)
    have hLive : ((Lb+j : ℕ) : ℤ) ∈ r' := by
      have := hsp j (by omega) (by omega)
      simpa using this
    have hE : (M (v 15 +' v 22)).val σ' = f (j%cop) := by
      simp only [Expr.val] at hB ⊢
      rw [hB,Int.toNat_natCast,hread]
    refine IEnds.store ?_ ?_ ?_ ?_ ?_ (by simp [Expr.cost]) ?_
    · have hA1 : (v 15 +' v 12).val σ' = ((Lb+cop : ℕ) : ℤ) := by
        simp [Expr.val,Op.eval,hL15,hL12]
      refine ⟨⟨trivial,trivial,?_⟩,trivial,?_⟩
      · change |(v 15 +' v 12).val σ'| ≤ lim.word
        rw [hA1,abs_le]; constructor <;> omega
      · change |((v 15 +' v 12) +' v 22).val σ'| ≤ lim.word
        rw [hA,abs_le]; constructor <;> omega
    · refine ⟨⟨trivial,trivial,?_⟩,?_⟩
      · change |(v 15 +' v 22).val σ'| ≤ lim.word
        rw [hB,abs_le]; constructor <;> omega
      · rw [hB]; constructor <;> omega
    · rw [hA]; constructor <;> omega
    · exact ⟨⟨trivial,trivial⟩,trivial⟩
    · refine ⟨⟨trivial,trivial⟩,?_⟩
      rw [hB]; exact hLive
    · rw [hA,hE,Int.toNat_natCast]
      refine ⟨by simp [hc],fun i hi => ?_,fun i hi => ?_,fun z hz => ?_,?_,?_⟩
      · change Function.update σ'.loc 22 _ i = _
        rw [Function.update_of_ne hi]
        exact hl i hi
      · change Function.update σ'.mem (Lb+(cop+j)) _ (Lb+i) = _
        by_cases h : i = cop+j
        · subst h; rw [Function.update_self,Nat.add_mod_left]
        · rw [Function.update_of_ne (by omega)]; exact hval i (by omega)
      · change Function.update σ'.mem (Lb+(cop+j)) _ z = _
        rw [Function.update_of_ne (by unfold Outside at hz; omega)]
        exact hout z hz
      · intro i hi0 hi1
        by_cases h : i = ((cop+j : ℕ) : ℤ)
        · subst h; exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (hsp i hi0 (by push_cast at h hi1 ⊢; omega))
      · exact hsub.trans (Set.subset_insert _ _)
  · intro σ' r' hc ⟨hl,hval,hout,hsp,hsub⟩
    refine ⟨hl,fun i hi => hval i (by omega),hout,?_,hsub⟩
    convert hsp using 2
    omega
  · intro j σ' r' _ _ ⟨hl,_⟩
    refine ⟨⟨trivial,trivial,?_⟩,?_,⟨trivial,trivial⟩⟩
    · simp only [Expr.val,Op.eval,hl 12 (by omega),hl 13 (by omega),h12,h13,abs_le]
      constructor <;> omega
    · simp [Expr.val,Op.eval,hl 12 (by omega),hl 13 (by omega),h12,h13]; omega

set_option maxHeartbeats 1000000 in
/-- The record emission from register values. -/
theorem l2_emit_iends {a : ℕ} {base : ℕ} {loc : ℕ → ℤ} (hA : loc a = base)
    (hW : (lim.space : ℤ) ≤ lim.word) :
    ∀ {es : List Expr} {vals : List ℤ} {off : ℕ} {μ : ℕ → ℤ} {r : Set ℤ},
    List.Forall₂ (fun e z => oracleNativeRegisterExpr e = true ∧
      ∀ mem, e.Gives lim ⟨loc,mem⟩ z) es vals →
    base+off+es.length ≤ lim.space →
    IEnds lim P d (selectorArenaEmit (v a) off es) ⟨loc,μ⟩ r (selectorArenaEmitTime (v a) es)
      (fun σ' r' => σ'.loc = Function.update loc 0 0 ∧ Seg σ'.mem (base+off) vals ∧
        (∀ z, Outside (base+off) vals.length z → σ'.mem z = μ z) ∧
        oracleLightDenseSpan r' (base+off) vals.length ∧ r ⊆ r')
  | [],[],off,μ,r,.nil,_ => by
    refine IEnds.set (by simp [Expr.Safe]; omega) trivial (by simp [selectorArenaEmitTime,Expr.cost]) ?_
    refine ⟨by simp [Expr.val],fun i hi => by simp at hi,fun z _ => rfl,
      fun i h0 h1 => by simp at h1; omega,subset_rfl⟩
  | e::es,z::zs,off,μ,r,.cons ⟨hreg,hgv⟩ hrest,hRoom => by
    simp only [selectorArenaEmit,selectorArenaEmitTime]
    have hRoom' : base+off+1 ≤ lim.space := by simp at hRoom; omega
    have hRoomZ : ((base+off+1 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hRoom'
    push_cast at hRoomZ
    have hAv : (v a +' k off).val ⟨loc,μ⟩ = ((base+off : ℕ) : ℤ) := by
      simp [Expr.val,Op.eval,hA]
    obtain ⟨hgs,hgv'⟩ := hgv μ
    refine IEnds.seq ((v a +' k off).cost+e.cost+1) (IEnds.store (Q := fun σ' r' =>
        σ' = ⟨loc,Function.update μ (base+off) z⟩ ∧ r' = insert ((base+off : ℕ) : ℤ) r) ?_ hgs ?_
        ?_ (reads_reg hreg) le_rfl ?_) ?_ (by simp [Expr.cost]; omega)
    · simp only [Expr.Safe,Expr.val,Op.eval,hA,abs_le]
      refine ⟨trivial,?_,?_⟩ <;> omega
    · rw [hAv]; constructor <;> omega
    · exact ⟨trivial,trivial⟩
    · rw [hAv,hgv',Int.toNat_natCast]; exact ⟨rfl,rfl⟩
    · rintro σ' r' ⟨rfl,rfl⟩
      have ih := l2_emit_iends hA hW (μ := Function.update μ (base+off) z)
        (r := insert ((base+off : ℕ) : ℤ) r) (off := off+1) hrest (by simp at hRoom; omega)
      refine ih.mono (by simp [Expr.cost]; omega) ?_
      rintro σ'' r'' ⟨hl,hseg,hout,hsp,hsub⟩
      refine ⟨hl,fun i hi => ?_,fun y hy => ?_,fun i h0 h1 => ?_,
        (Set.subset_insert _ _).trans hsub⟩
      · rcases i with _ | i
        · simp only [List.getElem_cons_zero,Nat.add_zero]
          rw [hout (base+off) (by unfold Outside; omega)]
          simp
        · simp only [List.getElem_cons_succ]
          rw [show base+off+(i+1) = base+(off+1)+i by omega]
          exact hseg i (by simpa using hi)
      · simp only [List.length_cons] at hy
        rw [hout y (by unfold Outside at hy ⊢; omega)]
        rw [Function.update_of_ne (by unfold Outside at hy; omega)]
      · by_cases h : i = 0
        · subst h
          apply hsub
          simp
        · have := hsp (i-1) (by omega) (by simp at h1; omega)
          push_cast at this ⊢
          convert this using 1
          ring

end Loops

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, index setup: sorting the catalog masks by a presence table

The catalog phase leaves the `B` good masks in an arbitrary order. Every mask is below
`N = 2^W ≤ 65536·n²`, so the setup sorts them with a presence table of `N` cells:
* `l2wsMark`: `tbl[m_j] := 1` for `j < B` (the table is zero-filled before);
* `l2wsScan`: for `v < N`, if `tbl[v] ≠ 0` then `srt[cnt++] := v`.
The scan writes the list `(range N).filter (· ∈ S)`, which is the ascending list of `S`
(`l2ws_filter_range_eq_sort`). Work `O(N+B)`.
-/

namespace APSPResearch
namespace Frontier

open Light

/-! ## The math -/

/-- The prefix `[0,j)` of the presence scan. -/
def l2wsF (S : Finset ℕ) (j : ℕ) : List ℕ := (List.range j).filter fun v => decide (v ∈ S)

theorem l2wsF_succ (S : Finset ℕ) (j : ℕ) :
    l2wsF S (j+1) = l2wsF S j ++ (if j ∈ S then [j] else []) := by
  unfold l2wsF
  rw [List.range_succ,List.filter_append]
  congr 1
  by_cases h : j ∈ S <;> simp [h]

theorem l2wsF_length_le (S : Finset ℕ) (j : ℕ) : (l2wsF S j).length ≤ j := by
  unfold l2wsF
  exact (List.length_filter_le _ _).trans (by simp)

theorem l2ws_filter_range_eq_sort (S : Finset ℕ) (N : ℕ) (h : ∀ m ∈ S, m < N) :
    l2wsF S N = S.sort (· ≤ ·) := by
  refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) ((List.pairwise_le_range (n := N)).filter _)
    (Finset.pairwise_sort _ _) ?_
  unfold l2wsF
  rw [List.perm_ext_iff_of_nodup ((List.nodup_range).filter _) (Finset.sort_nodup _ _)]
  intro a
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, Finset.mem_sort]
  exact ⟨fun h => h.2, fun ha => ⟨h a ha, ha⟩⟩

/-! ## Code -/

/-- `tbl[m_j] := 1` for `j < B` (registers: `20 = cat`, `21 = tbl`, `24 = B`, counter `28`). -/
def l2wsMark : Stmt := .for 28 (v 24) (.store (v 21 +' M ((v 20 +' k 1) +' v 28)) (k 1))

/-- `cnt := 0`; for `v < N`: if `0 < tbl[v]` then `srt[cnt] := v; cnt++` (registers:
`21 = tbl`, `23 = N`, `26 = srt`, counter `28`, `cnt = 29`). -/
def l2wsScan : Stmt :=
  .set 29 (k 0) ;;
  .for 28 (v 23) (.ite (k 0 <' M (v 21 +' v 28)) (.store (v 26 +' v 29) (v 28) ;; .set 29 (v 29 +' k 1))
    .skip)

section Loops

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 2000000 in
theorem l2ws_mark_iends {σ : State} {r : Set ℤ} {cat tbl B N : ℕ} (m : ℕ → ℕ)
    (h20 : σ.loc 20 = cat) (h21 : σ.loc 21 = tbl) (h24 : σ.loc 24 = B)
    (hm : ∀ j < B, σ.mem (cat+1+j) = m j) (hmN : ∀ j < B, m j < N)
    (hcatL : oracleLightDenseSpan r ((cat+1 : ℕ) : ℤ) B)
    (hzero : ∀ u < N, σ.mem (tbl+u) = 0) (htblL : oracleLightDenseSpan r tbl N)
    (hsep : cat+1+B ≤ tbl) (hRoom : tbl+N ≤ lim.space) (hW : (lim.space : ℤ) ≤ lim.word)
    (hC : (100 : ℤ) ≤ lim.word) :
    IEnds lim P d l2wsMark σ r (B*30+10) (fun σ' r' => (∀ i, i ≠ 28 → σ'.loc i = σ.loc i) ∧
      (∀ u < N, σ'.mem (tbl+u) = if ∃ j < B, m j = u then 1 else 0) ∧
      (∀ z, Outside tbl N z → σ'.mem z = σ.mem z) ∧ oracleLightDenseSpan r' tbl N ∧ r ⊆ r') := by
  unfold l2wsMark
  have hRoomZ : ((tbl+N : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hRoom
  push_cast at hRoomZ
  refine IEnds.for (fun j σ' r' => (∀ i, i ≠ 28 → σ'.loc i = σ.loc i) ∧
      (∀ u < N, σ'.mem (tbl+u) = if ∃ i < j, m i = u then 1 else 0) ∧
      (∀ z, Outside tbl N z → σ'.mem z = σ.mem z) ∧ oracleLightDenseSpan r' tbl N ∧ r ⊆ r')
    B 22 ?_ ?_ ?_ ?_ (by omega) (by simp [Expr.cost] <;> omega)
  · refine ⟨fun i hi => by simp [Function.update_of_ne hi],fun u hu => ?_,fun z _ => rfl,
      htblL,subset_rfl⟩
    simp only [Nat.not_lt_zero,false_and,exists_false,if_false]
    exact hzero u hu
  · intro j σ' r' hj hc ⟨hl,htab,hout,hsp,hsub⟩
    have hL20 : σ'.loc 20 = cat := by rw [hl 20 (by omega),h20]
    have hL21 : σ'.loc 21 = tbl := by rw [hl 21 (by omega),h21]
    have hmj := hmN j hj
    have hread : σ'.mem (cat+1+j) = m j := by
      rw [hout _ (by unfold Outside; omega)]; exact hm j hj
    have hB : ((v 20 +' k 1) +' v 28).val σ' = ((cat+1+j : ℕ) : ℤ) := by
      simp [Expr.val,Op.eval,hL20,hc]
    have hLive : ((cat+1+j : ℕ) : ℤ) ∈ r' := by
      have := hsub (hcatL j (by omega) (by exact_mod_cast hj))
      push_cast at this ⊢; exact this
    have hA : (v 21 +' M ((v 20 +' k 1) +' v 28)).val σ' = ((tbl+m j : ℕ) : ℤ) := by
      simp only [Expr.val,Op.eval] at hB ⊢
      rw [hB,Int.toNat_natCast,hread,hL21]; push_cast; ring
    refine IEnds.store ?_ ?_ ?_ ?_ ?_ (by simp [Expr.cost]) ?_
    · refine ⟨trivial,⟨⟨⟨trivial,?_,?_⟩,trivial,?_⟩,?_⟩,?_⟩
      · change ((1 : ℕ) : ℤ) ≤ lim.word; push_cast; omega
      · change |(v 20 +' k 1).val σ'| ≤ lim.word
        simp only [Expr.val,Op.eval,hL20,abs_le]; constructor <;> omega
      · change |((v 20 +' k 1) +' v 28).val σ'| ≤ lim.word
        rw [hB,abs_le]; constructor <;> omega
      · rw [hB]; constructor <;> omega
      · change |(v 21 +' M ((v 20 +' k 1) +' v 28)).val σ'| ≤ lim.word
        rw [hA,abs_le]; constructor <;> omega
    · change ((1 : ℕ) : ℤ) ≤ lim.word; push_cast; omega
    · rw [hA]; constructor <;> omega
    · exact ⟨trivial,⟨⟨trivial,trivial⟩,trivial⟩,by rw [hB]; exact hLive⟩
    · trivial
    · rw [hA,Int.toNat_natCast]
      refine ⟨by simp [hc],fun i hi => ?_,fun u hu => ?_,fun z hz => ?_,?_,?_⟩
      · change Function.update σ'.loc 28 _ i = _
        rw [Function.update_of_ne hi]
        exact hl i hi
      · change Function.update σ'.mem (tbl+m j) _ (tbl+u) = _
        by_cases h : u = m j
        · subst h
          rw [Function.update_self,if_pos ⟨j,by omega,rfl⟩]
          simp [Expr.val]
        · rw [Function.update_of_ne (by omega),htab u hu]
          have : (∃ i < j, m i = u) ↔ (∃ i < j+1, m i = u) := by
            constructor
            · rintro ⟨i,hi,he⟩; exact ⟨i,by omega,he⟩
            · rintro ⟨i,hi,he⟩
              refine ⟨i,?_,he⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h'|h'
              · exact h'
              · subst h'; exact absurd he.symm h
          simp only [this]
      · change Function.update σ'.mem (tbl+m j) _ z = _
        rw [Function.update_of_ne (by unfold Outside at hz; omega)]
        exact hout z hz
      · intro i hi0 hi1
        exact Set.mem_insert_of_mem _ (hsp i hi0 hi1)
      · exact hsub.trans (Set.subset_insert _ _)
  · intro σ' r' hc ⟨hl,htab,hout,hsp,hsub⟩
    exact ⟨hl,htab,hout,hsp,hsub⟩
  · intro j σ' r' _ _ ⟨hl,_⟩
    refine ⟨trivial,?_,trivial⟩
    simp [Expr.val,hl 24 (by omega),h24]

set_option maxHeartbeats 4000000 in
theorem l2ws_scan_iends {σ : State} {r : Set ℤ} {tbl srt N : ℕ} (S : Finset ℕ)
    (h21 : σ.loc 21 = tbl) (h23 : σ.loc 23 = N) (h26 : σ.loc 26 = srt)
    (htab : ∀ u < N, σ.mem (tbl+u) = if u ∈ S then 1 else 0)
    (htblL : oracleLightDenseSpan r tbl N)
    (hsep : tbl+N ≤ srt) (hRoom : srt+N ≤ lim.space) (hW : (lim.space : ℤ) ≤ lim.word) :
    IEnds lim P d l2wsScan σ r (N*40+20) (fun σ' r' =>
      (∀ i, i ≠ 28 → i ≠ 29 → σ'.loc i = σ.loc i) ∧
      (∀ t (ht : t < (l2wsF S N).length), σ'.mem (srt+t) = (l2wsF S N)[t]) ∧
      (∀ z, Outside srt N z → σ'.mem z = σ.mem z) ∧
      oracleLightDenseSpan r' srt (l2wsF S N).length ∧ r ⊆ r') := by
  unfold l2wsScan
  have hRoomZ : ((srt+N : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hRoom
  push_cast at hRoomZ
  refine IEnds.seq 2 (IEnds.set (e := k 0) (by simp [Expr.Safe]; omega) trivial (by simp [Expr.cost])
    (Q := fun σ' r' => σ' = { σ with loc := Function.update σ.loc 29 0 } ∧ r' = r)
    ⟨by simp [Expr.val],rfl⟩) ?_ (by omega)
  rintro σ₀ r₀ ⟨rfl,rfl⟩
  refine IEnds.for (fun j σ' r' => (∀ i, i ≠ 28 → i ≠ 29 → σ'.loc i = σ.loc i) ∧
      σ'.loc 29 = ((l2wsF S j).length : ℤ) ∧
      (∀ t (ht : t < (l2wsF S j).length), σ'.mem (srt+t) = (l2wsF S j)[t]) ∧
      (∀ z, Outside srt N z → σ'.mem z = σ.mem z) ∧
      oracleLightDenseSpan r' srt (l2wsF S j).length ∧ r₀ ⊆ r')
    N 30 ?_ ?_ ?_ ?_ (by omega) (by simp [Expr.cost] <;> omega)
  · refine ⟨fun i h1 h2 => by simp [Function.update_of_ne h1,Function.update_of_ne h2],
      by simp [l2wsF],fun t ht => by simp [l2wsF] at ht,fun z _ => rfl,
      fun i h0 h1 => by simp [l2wsF] at h1; omega,subset_rfl⟩
  · intro j σ' r' hj hc ⟨hl,h29,hval,hout,hsp,hsub⟩
    have hL21 : σ'.loc 21 = tbl := by rw [hl 21 (by omega) (by omega),h21]
    have hL26 : σ'.loc 26 = srt := by rw [hl 26 (by omega) (by omega),h26]
    have hlen := l2wsF_length_le S j
    have hread : σ'.mem (tbl+j) = if j ∈ S then 1 else 0 := by
      rw [hout _ (by unfold Outside; omega)]; exact htab j hj
    have hB : (v 21 +' v 28).val σ' = ((tbl+j : ℕ) : ℤ) := by
      simp [Expr.val,Op.eval,hL21,hc]
    have hLive : ((tbl+j : ℕ) : ℤ) ∈ r' := by
      have := hsub (htblL j (by omega) (by exact_mod_cast hj))
      push_cast at this ⊢; exact this
    have hMv : (M (v 21 +' v 28)).val σ' = if j ∈ S then 1 else 0 := by
      simp only [Expr.val] at hB ⊢
      rw [hB,Int.toNat_natCast,hread]
    have hcs : (k 0 <' M (v 21 +' v 28)).Safe lim σ' := by
      refine ⟨by simp [Expr.Safe]; omega,⟨trivial,trivial,?_⟩,?_⟩
      · change |(v 21 +' v 28).val σ'| ≤ lim.word
        rw [hB,abs_le]; constructor <;> omega
      · rw [hB]; constructor <;> omega
    have hcr : OracleNativeConditionReads σ' r' (k 0 <' M (v 21 +' v 28)) :=
      ⟨trivial,⟨trivial,trivial⟩,by rw [hB]; exact hLive⟩
    refine IEnds.ite hcs hcr ?_ ?_ (by simp [Cond.cost,Expr.cost])
    · intro hH
      have hjS : j ∈ S := by
        by_contra hn
        change (k 0).val σ' < (M (v 21 +' v 28)).val σ' at hH
        rw [hMv,if_neg hn] at hH; simp [Expr.val] at hH
      have hF : l2wsF S (j+1) = l2wsF S j ++ [j] := by rw [l2wsF_succ,if_pos hjS]
      have hS : (v 26 +' v 29).val σ' = ((srt+(l2wsF S j).length : ℕ) : ℤ) := by
        simp [Expr.val,Op.eval,hL26,h29]
      refine IEnds.seq ((v 26 +' v 29).cost+(v 28).cost+1) (IEnds.store (Q := fun σ'' r'' =>
          σ'' = { σ' with mem := Function.update σ'.mem (srt+(l2wsF S j).length) (j : ℤ) } ∧
          r'' = insert ((srt+(l2wsF S j).length : ℕ) : ℤ) r') ?_ ?_ ?_ ?_ ?_ le_rfl ?_)
        ?_ (by simp [Cond.cost,Expr.cost] <;> omega)
      · refine ⟨trivial,trivial,?_⟩
        change |(v 26 +' v 29).val σ'| ≤ lim.word
        rw [hS,abs_le]; constructor <;> omega
      · trivial
      · rw [hS]; constructor <;> omega
      · exact ⟨trivial,trivial⟩
      · trivial
      · rw [hS,Int.toNat_natCast]; exact ⟨by simp [Expr.val,hc],rfl⟩
      rintro σ'' r'' ⟨rfl,rfl⟩
      refine IEnds.set ⟨trivial,?_,?_⟩ ⟨trivial,trivial⟩ (by simp [Expr.cost]) ?_
      · change ((1 : ℕ) : ℤ) ≤ lim.word; push_cast; omega
      · change |(v 29 +' k 1).val _| ≤ lim.word
        simp only [Expr.val,Op.eval,h29,abs_le]; constructor <;> omega
      refine ⟨by simp [hc],fun i h1 h2 => ?_,?_,
        fun t ht => ?_,fun z hz => ?_,fun i h0 h1 => ?_,hsub.trans (Set.subset_insert _ _)⟩
      · dsimp only
        rw [Function.update_of_ne h1,Function.update_of_ne h2]
        exact hl i h1 h2
      · dsimp only
        rw [Function.update_of_ne (by omega),Function.update_self,hF]
        simp [Expr.val,Op.eval,h29]
      · change Function.update σ'.mem (srt+(l2wsF S j).length) (j : ℤ) (srt+t) = _
        simp only [hF,List.length_append,List.length_singleton] at ht
        by_cases h : t = (l2wsF S j).length
        · subst h
          rw [Function.update_self]
          simp [hF]
        · rw [Function.update_of_ne (by omega),hval t (by omega)]
          simp only [hF]
          rw [List.getElem_append_left]
      · change Function.update σ'.mem (srt+(l2wsF S j).length) (j : ℤ) z = _
        rw [Function.update_of_ne (by unfold Outside at hz; omega)]
        exact hout z hz
      · simp only [hF,List.length_append,List.length_singleton] at h1
        by_cases h : i = ((l2wsF S j).length : ℤ)
        · subst h; push_cast; exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (hsp i h0 (by push_cast at h1; omega))
    · intro hH
      have hjS : j ∉ S := by
        intro hn; apply hH
        change (k 0).val σ' < (M (v 21 +' v 28)).val σ'
        rw [hMv,if_pos hn]; simp [Expr.val]
      have hF : l2wsF S (j+1) = l2wsF S j := by rw [l2wsF_succ,if_neg hjS,List.append_nil]
      refine IEnds.skip ⟨by simp [hc],fun i h1 h2 => ?_,?_,fun t ht => ?_,hout,?_,hsub⟩
      · dsimp only
        rw [Function.update_of_ne h1]; exact hl i h1 h2
      · dsimp only
        rw [Function.update_of_ne (by omega),h29,hF]
      · simp only [hF] at ht ⊢; exact hval t ht
      · rw [hF]; exact hsp
  · intro σ' r' _ ⟨hl,_,hval,hout,hsp,hsub⟩
    exact ⟨hl,hval,hout,hsp,hsub⟩
  · intro j σ' r' _ _ ⟨hl,_⟩
    refine ⟨trivial,?_,trivial⟩
    simp [Expr.val,hl 23 (by omega) (by omega),h23]

end Loops

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, index setup: the part after the two cover phases

From the layout registers of `pcLayoutPre` (`13 = M`, `14 = W`, `19 = matBase`, `20 = catBase`,
`21 = tabBase`): `N = 2^W`, `B = mem catBase`, `xi = matBase+M·W`,
`srt = tabBase+N`, `rec = srt+B`; zero the presence table `[tabBase, tabBase+N)`, mark, scan, and
write the record `[rec+5, srt, xi, 0, B]` at `rec` (the caller stores `lay` in word 3). Every write is at or above `tabBase`.
-/

namespace APSPResearch
namespace Frontier

open Light

/-- The record words. -/
def l2wsRecExprs : List Expr := [v 27 +' k 5,v 26,v 25,k 0,v 24]

def l2wsTail (b : ℕ) : Stmt :=
  .call (b+4) [v 14] 23 ;;
  .set 24 (M (v 20)) ;;
  .set 25 (v 19 +' v 13 *' v 14) ;;
  .set 26 (v 21 +' v 23) ;;
  .set 27 (v 26 +' v 24) ;;
  .call (b+7) [v 21,v 23,k 0] 28 ;;
  l2wsMark ;;
  l2wsScan ;;
  selectorArenaEmit (v 27) 0 l2wsRecExprs ;;
  .set 0 (v 27)

/-- The step budget of the tail. -/
def l2wsTailTime (W B : ℕ) : ℕ := 2^W*60+B*30+12*W+400

theorem l2wsF_length_le_card (S : Finset ℕ) (N : ℕ) : (l2wsF S N).length ≤ S.card := by
  have hnd : (l2wsF S N).Nodup := (List.nodup_range).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_le_card fun a ha => ?_
  simp only [l2wsF,List.mem_toFinset,List.mem_filter,decide_eq_true_eq] at ha
  exact ha.2

section Tail

variable {lim : Limits} {P : Program} {d : ℕ}

theorem l2ws_set_then {σ : State} {r : Set ℤ} {T x : ℕ} {e : Expr} {s : Stmt}
    {Q : State → Set ℤ → Prop} (val : ℤ) (hs : e.Safe lim σ) (hr : OracleNativeExpressionReads σ r e)
    (hv : e.val σ = val) (hT : e.cost+1 ≤ T)
    (h : IEnds lim P d s ⟨Function.update σ.loc x val,σ.mem⟩ r (T-(e.cost+1)) Q) :
    IEnds lim P d (.set x e ;; s) σ r T Q := by
  refine IEnds.seq (e.cost+1) (IEnds.set (Q := fun σ' r' =>
    σ' = ⟨Function.update σ.loc x val,σ.mem⟩ ∧ r' = r) hs hr le_rfl ⟨by rw [hv],rfl⟩) ?_ hT
  rintro _ _ ⟨rfl,rfl⟩
  exact h

set_option maxHeartbeats 8000000 in
theorem l2ws_tail_iends {b : ℕ} (hPow : P[b+4]? = some pcPow2Body)
    (hFill : P[b+7]? = some fillBody) (std : Std lim) (hDepth : d < lim.depth)
    {loc μ : ℕ → ℤ} {r : Set ℤ} {Mm W mat cat tab B : ℕ} (m : ℕ → ℕ) (S : Finset ℕ)
    (h13 : loc 13 = Mm) (h14 : loc 14 = W) (h19 : loc 19 = mat) (h20 : loc 20 = cat)
    (h21 : loc 21 = tab)
    (hB : μ cat = B) (hm : ∀ j < B, μ (cat+1+j) = m j) (hmN : ∀ j < B, m j < 2^W)
    (hS : ∀ u, (∃ j < B, m j = u) ↔ u ∈ S) (hSB : S.card ≤ B)
    (hcatL : oracleLightDenseSpan r cat (1+B))
    (hsep : cat+1+B ≤ tab) (hBN : B ≤ 2^W) (hRoom : tab+2^W+2^W+5 ≤ lim.space)
    (hNW : ((2^W+2 : ℕ) : ℤ) ≤ lim.word) (hxi : mat+Mm*W ≤ lim.space) :
    IEnds lim P d (l2wsTail b) ⟨loc,μ⟩ r (l2wsTailTime W B) (fun σ' r' =>
      σ'.loc 0 = ((tab+2^W+B : ℕ) : ℤ) ∧ (∀ z < tab, σ'.mem z = μ z) ∧
      Seg σ'.mem (tab+2^W+B) [((tab+2^W+B+5 : ℕ) : ℤ),((tab+2^W : ℕ) : ℤ),((mat+Mm*W : ℕ) : ℤ),
        0,(B : ℤ)] ∧
      (∀ t (ht : t < (l2wsF S (2^W)).length), σ'.mem (tab+2^W+t) = (l2wsF S (2^W))[t]) ∧
      oracleLightDenseSpan r' ((tab+2^W : ℕ) : ℤ) (l2wsF S (2^W)).length ∧
      oracleLightDenseSpan r' ((tab+2^W+B : ℕ) : ℤ) 5 ∧ r ⊆ r') := by
  have hSW := std.space_le
  have hC := std.const_le
  have hRoomZ : ((tab+2^W+2^W+5 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hRoom
  have hxiZ : ((mat+Mm*W : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hxi
  push_cast at hRoomZ hxiZ hNW
  have hMW0 : (0 : ℤ) ≤ (Mm : ℤ)*(W : ℤ) := by positivity
  set N := 2^W with hN
  unfold l2wsTail
  -- N := 2^W
  obtain ⟨t1,r1,ht1,e1⟩ := pc_regcall (loc := loc) (mem := μ) (x := 23) (live := r)
    (res := ((N : ℕ) : ℤ)) (vals := [(W : ℤ)]) (args := [v 14]) hPow pcLayout_noHeap.2.2.1 hDepth
    (by intro e he; simp at he; subst he; simp [Expr.Safe,oracleNativeRegisterExpr])
    (by simp [Expr.val,h14])
    (pcPow2_ends (B := N+2) (by exact_mod_cast hNW) (by omega) (by omega))
  have hk1 := e1.keeps
  have ht1' : t1 ≤ 12*W+23 := by simp [Expr.cost] at ht1; omega
  refine IEnds.seq t1 (Q₁ := fun σ' r' => σ' = ⟨Function.update loc 23 ((N : ℕ) : ℤ),μ⟩ ∧ r' = r1)
    ⟨_,_,_,e1,le_rfl,rfl,rfl⟩ ?_ (by simp [Expr.cost] at ht1; unfold l2wsTailTime; omega)
  have hcat : ((cat : ℕ) : ℤ) ∈ r1 := hk1 (by simpa using hcatL 0 le_rfl (by omega))
  have hF := fill_imeets (d := d+1) (μ := μ) (r := r1) (x := 0) hFill std.space_le
    (show tab+N ≤ lim.space by omega)
  rintro _ _ ⟨rfl,rfl⟩
  -- the four registers
  refine l2ws_set_then (B : ℤ) ⟨trivial,?_⟩ ⟨trivial,?_⟩ ?_ (by unfold l2wsTailTime; simp [Expr.cost]; omega) ?_
  · simp only [Expr.val,Function.update_apply,h20]; norm_num; constructor <;> omega
  · simpa [Expr.val,Function.update_apply,h20] using hcat
  · simp [Expr.val,Function.update_apply,h20,hB]
  refine l2ws_set_then ((mat+Mm*W : ℕ) : ℤ) ⟨trivial,⟨trivial,trivial,?_⟩,?_⟩
    (reads_reg (by decide)) ?_ (by unfold l2wsTailTime; simp [Expr.cost]; omega) ?_
  · simp only [Expr.val,Op.eval,Function.update_apply,h13,h14]; norm_num
    first | (rw [abs_le]; constructor <;> nlinarith [Int.natCast_nonneg mat]) |
      nlinarith [Int.natCast_nonneg mat]
  · simp only [Expr.val,Op.eval,Function.update_apply,h13,h14,h19]; norm_num
    first | (rw [abs_le]; constructor <;> nlinarith [Int.natCast_nonneg mat]) |
      nlinarith [Int.natCast_nonneg mat]
  · simp [Expr.val,Op.eval,Function.update_apply,h13,h14,h19]
  refine l2ws_set_then ((tab+N : ℕ) : ℤ) ⟨trivial,trivial,?_⟩
    (reads_reg (by decide)) ?_ (by unfold l2wsTailTime; simp [Expr.cost]; omega) ?_
  · simp only [Expr.val,Op.eval,Function.update_apply,h21]; norm_num
    rw [abs_le]; constructor <;> omega
  · simp [Expr.val,Op.eval,Function.update_apply,h21]
  refine l2ws_set_then ((tab+N+B : ℕ) : ℤ) ⟨trivial,trivial,?_⟩
    (reads_reg (by decide)) ?_ (by unfold l2wsTailTime; simp [Expr.cost]; omega) ?_
  · simp only [Expr.val,Op.eval,Function.update_apply]; norm_num
    rw [abs_le]; constructor <;> omega
  · simp [Expr.val,Op.eval,Function.update_apply]
  -- register file
  set L := Function.update (Function.update (Function.update (Function.update
    (Function.update loc 23 ((N : ℕ) : ℤ)) 24 (B : ℤ)) 25 ((mat+Mm*W : ℕ) : ℤ))
    26 ((tab+N : ℕ) : ℤ)) 27 ((tab+N+B : ℕ) : ℤ) with hL
  have L20 : L 20 = cat := by simp [hL,Function.update_apply,h20]
  have L21 : L 21 = tab := by simp [hL,Function.update_apply,h21]
  have L23 : L 23 = N := by simp [hL,Function.update_apply]
  have L24 : L 24 = B := by simp [hL,Function.update_apply]
  have L25 : L 25 = ((mat+Mm*W : ℕ) : ℤ) := by simp [hL,Function.update_apply]
  have L26 : L 26 = ((tab+N : ℕ) : ℤ) := by simp [hL,Function.update_apply]
  have L27 : L 27 = ((tab+N+B : ℕ) : ℤ) := by simp [hL,Function.update_apply]
  -- fill the table
  refine IEnds.seq (3+2+fillTime N) (IEnds.call (x := 28) (Q := fun σ' r' =>
      (∀ i, i ≠ 28 → σ'.loc i = L i) ∧ (∀ i < N, σ'.mem (tab+i) = 0) ∧
      SameOutside μ σ'.mem tab N ∧ r ⊆ r' ∧ oracleLightDenseSpan r' tab N) hF ?_ ?_ ?_ hDepth
    (by simp [Expr.cost]) ?_) ?_ (by unfold l2wsTailTime; simp only [Expr.cost,fillTime]; omega)
  · intro e he
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl|rfl|rfl <;> simp [Expr.Safe,L21,L23] <;> omega
  · simp [Expr.val,L21,L23]
  · intro e he
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl|rfl|rfl <;> trivial
  · rintro ret μ' r' ⟨h1,h2,h3,h4⟩
    exact ⟨fun i hi => by simp [Function.update_of_ne hi],h1,h2,hk1.trans h3,h4⟩
  rintro ⟨loc1,μ1⟩ r1' ⟨hl1,hz1,hso1,hs1,hsp1⟩
  simp only at hl1 hz1 hso1 hsp1
  have hkeep1 : ∀ z, Outside tab N z → μ1 z = μ z := fun z hz => hso1 z hz
  -- mark
  have hMark := l2ws_mark_iends (lim := lim) (P := P) (d := d)
    (σ := ⟨loc1,μ1⟩) (r := r1') (cat := cat) (tbl := tab) (B := B) (N := N) m
    (by show loc1 20 = _; rw [hl1 20 (by omega),L20]) (by show loc1 21 = _; rw [hl1 21 (by omega),L21])
    (by show loc1 24 = _; rw [hl1 24 (by omega),L24])
    (fun j hj => by simp only; rw [hkeep1 _ (by unfold Outside; omega)]; exact hm j hj)
    hmN (fun i h0 h1 => hs1 (by
      have := hcatL (i+1) (by omega) (by omega)
      push_cast at this ⊢
      rwa [show (cat : ℤ)+1+i = cat+(i+1) by ring]))
    hz1 hsp1 hsep (by omega) hSW hC
  refine IEnds.seq (B*30+10) hMark ?_ (by unfold l2wsTailTime; simp only [Expr.cost,fillTime]; omega)
  rintro ⟨loc2,μ2⟩ r2 ⟨hl2,htab2,hout2,hsp2,hs2⟩
  simp only at hl2 htab2 hout2
  -- scan
  have hScan := l2ws_scan_iends (lim := lim) (P := P) (d := d) (σ := ⟨loc2,μ2⟩) (r := r2)
    (tbl := tab) (srt := tab+N) (N := N) S
    (by show loc2 21 = _; rw [hl2 21 (by omega),hl1 21 (by omega),L21])
    (by show loc2 23 = _; rw [hl2 23 (by omega),hl1 23 (by omega),L23])
    (by show loc2 26 = _; rw [hl2 26 (by omega),hl1 26 (by omega),L26])
    (fun u hu => by
      simp only
      rw [htab2 u hu]
      by_cases h : u ∈ S
      · rw [if_pos ((hS u).mpr h),if_pos h]
      · rw [if_neg (fun h' => h ((hS u).mp h')),if_neg h])
    hsp2 le_rfl (by omega) hSW
  refine IEnds.seq (N*40+20) hScan ?_ (by unfold l2wsTailTime; simp only [Expr.cost,fillTime]; omega)
  rintro ⟨loc3,μ3⟩ r3 ⟨hl3,hval3,hout3,hsp3,hs3⟩
  simp only at hl3 hval3 hout3
  have R (i : ℕ) (h28 : i ≠ 28) (h29 : i ≠ 29) : loc3 i = L i := by
    rw [hl3 i h28 h29,hl2 i h28,hl1 i h28]
  -- the record
  have hEmit := l2_emit_iends (lim := lim) (P := P) (d := d) (a := 27) (base := tab+N+B)
    (loc := loc3) (by rw [R 27 (by omega) (by omega),L27]) hSW (off := 0) (μ := μ3) (r := r3)
    (es := l2wsRecExprs)
    (vals := [((tab+N+B+5 : ℕ) : ℤ),((tab+N : ℕ) : ℤ),((mat+Mm*W : ℕ) : ℤ),0,(B : ℤ)]) ?_
    (by simp [l2wsRecExprs]; omega)
  rotate_left
  · have R27 := R 27 (by omega) (by omega)
    have R26 := R 26 (by omega) (by omega)
    have R25 := R 25 (by omega) (by omega)
    have R24 := R 24 (by omega) (by omega)
    simp only [l2wsRecExprs,List.forall₂_cons,List.Forall₂.nil,and_true]
    refine ⟨⟨by decide,fun mem => ⟨⟨trivial,?_,?_⟩,?_⟩⟩,⟨by decide,fun mem => ⟨trivial,?_⟩⟩,
      ⟨by decide,fun mem => ⟨trivial,?_⟩⟩,⟨by decide,fun mem => ⟨?_,?_⟩⟩,
      ⟨by decide,fun mem => ⟨trivial,?_⟩⟩⟩
    · change ((5 : ℕ) : ℤ) ≤ lim.word; push_cast; omega
    · simp only [Expr.val,Op.eval,R27,L27]; push_cast; rw [abs_le]; constructor <;> omega
    · simp only [Expr.val,Op.eval,R27,L27]; push_cast; ring
    · simp only [Expr.val,R26,L26]
    · simp only [Expr.val,R25,L25]
    · change ((0 : ℕ) : ℤ) ≤ lim.word; push_cast; omega
    · simp [Expr.val]
    · simp only [Expr.val,R24,L24]
  refine IEnds.seq _ hEmit ?_ (by
    unfold l2wsTailTime; simp only [selectorArenaEmitTime,l2wsRecExprs,Expr.cost,fillTime]; omega)
  rintro ⟨loc4,μ4⟩ r4 ⟨hl4,hseg4,hout4,hsp4,hs4⟩
  simp only at hl4 hseg4 hout4
  subst hl4
  refine IEnds.set (by simp [Expr.Safe]) trivial (by
    unfold l2wsTailTime; simp only [selectorArenaEmitTime,l2wsRecExprs,Expr.cost,fillTime]; omega) ?_
  have hlen := l2wsF_length_le_card S N
  refine ⟨?_,fun z hz => ?_,?_,fun t ht => ?_,fun i h0 h1 => hs4 (hsp3 i h0 h1),?_,
    hs1.trans (hs2.trans (hs3.trans hs4))⟩
  · simp [Expr.val,Function.update_apply,R 27 (by omega) (by omega),L27]
  · simp only
    rw [hout4 z (by unfold Outside; omega),hout3 z (by unfold Outside; omega),
      hout2 z (by unfold Outside; omega),hkeep1 z (by unfold Outside; omega)]
  · simpa using hseg4
  · simp only
    rw [hout4 _ (by unfold Outside; left; omega)]
    exact hval3 t ht
  · simpa using hsp4

end Tail

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 builder, B1 code: the register prelude

`l2LayPre` loads the pass context and the plan header, computes `M`, the cutoff and the copy
count, and the layout addresses. It reads only live cells and writes only the Pascal workspace
`[stop+14, stop+14+2M+2)`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Sec2

set_option linter.unusedSimpArgs false

/-! ## The layout configuration -/

/-- The values of one layout call. -/
structure L2Cfg where
  stop : ℕ
  s : ℕ
  p : ℕ
  E : ℕ
  free : ℕ
  tL : ℕ
  tR : ℕ
  M : ℕ
  cut : ℕ
  cop : ℕ

namespace L2Cfg

variable (c : L2Cfg)

abbrev fr : ℕ := c.stop+14
abbrev tr : ℕ := c.tL*c.tR
abbrev sites : ℕ := 2*c.M
abbrev jobs : ℕ := c.E*c.cop
abbrev lengths : ℕ := c.fr+(c.sites+2)
abbrev ragged : ℕ := c.lengths+c.jobs
abbrev R : ℕ := (c.cut+c.cut)*c.jobs
abbrev hdr : ℕ := c.ragged+c.R
abbrev lay : ℕ := c.hdr+7
abbrev frEnd : ℕ := c.lay+11

end L2Cfg

/-- The registers `1..20` after the prelude. -/
def L2Regs (c : L2Cfg) (loc : ℕ → ℤ) : Prop :=
  loc 1 = c.stop ∧ loc 2 = c.fr ∧ loc 4 = c.s ∧ loc 5 = c.p ∧ loc 6 = c.E ∧ loc 7 = c.free ∧
  loc 8 = c.tr ∧ loc 9 = c.M ∧ loc 10 = c.sites ∧ loc 11 = c.cut ∧ loc 12 = c.cop ∧
  loc 13 = c.jobs ∧ loc 14 = c.fr ∧ loc 15 = c.lengths ∧ loc 16 = c.ragged ∧ loc 17 = c.R ∧
  loc 18 = c.hdr ∧ loc 19 = c.lay ∧ loc 20 = c.frEnd

theorem L2Regs.of_eq {c : L2Cfg} {loc loc' : ℕ → ℤ} (h : L2Regs c loc)
    (h' : ∀ i, 1 ≤ i → i ≤ 20 → loc' i = loc i) : L2Regs c loc' := by
  obtain ⟨h1,h2,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20⟩ := h
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    (rw [h' _ (by norm_num) (by norm_num)]; assumption)

/-- The cutoff, as the loop computes it. -/
theorem l2_cutoff_eq (M : ℕ) :
    selectorLowFullFoldCutoff M = 16049728942921248*M/100000000000000000+1 := by
  unfold selectorLowFullFoldCutoff
  congr 2
  ring

section Pre

variable {lim : Limits} {P : Program} {d : ℕ}

theorem IEnds.setThenLay {σ : State} {r : Set ℤ} {T x : ℕ} {e : Expr} {s : Stmt}
    {Q : State → Set ℤ → Prop} (hs : e.Safe lim σ) (hr : OracleNativeExpressionReads σ r e)
    (hT : e.cost+1 ≤ T)
    (h : IEnds lim P d s ⟨Function.update σ.loc x (e.val σ),σ.mem⟩ r (T-(e.cost+1)) Q) :
    IEnds lim P d (.set x e ;; s) σ r T Q :=
  IEnds.seq _ (IEnds.set (Q := fun σ' r' => σ' = ⟨Function.update σ.loc x (e.val σ),σ.mem⟩ ∧
    r' = r) hs hr le_rfl ⟨rfl,rfl⟩) (by rintro _ _ ⟨rfl,rfl⟩; exact h) hT

set_option maxHeartbeats 2000000 in
/-- The cutoff loop. -/
theorem l2_cut_iends {σ : State} {r : Set ℤ} {M : ℕ} (h9 : σ.loc 9 = M)
    (hW : ((16049728942921248*M+200000000000000000 : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d l2LayCutLoop σ r (16*selectorLowFullFoldCutoff M+20) (fun σ' r' =>
      (∀ i, i ≠ 11 → σ'.loc i = σ.loc i) ∧ σ'.loc 11 = selectorLowFullFoldCutoff M ∧
      σ'.mem = σ.mem ∧ r' = r) := by
  set T := 16049728942921248*M/100000000000000000 with hT
  have hcut : selectorLowFullFoldCutoff M = T+1 := l2_cutoff_eq M
  have hTle : T*100000000000000000 ≤ 16049728942921248*M := Nat.div_mul_le_self _ _
  have hTlt : 16049728942921248*M < (T+1)*100000000000000000 := by
    have h1 := Nat.div_add_mod (16049728942921248*M) 100000000000000000
    have h2 := Nat.mod_lt (16049728942921248*M) (show 100000000000000000 > 0 by norm_num)
    rw [← hT] at h1
    nlinarith
  push_cast at hW
  unfold l2LayCutLoop
  refine IEnds.setThenLay (by simp [Expr.Safe]; omega) trivial (by simp [Expr.cost]) ?_
  refine IEnds.seq (T*16+12) (Q₁ := fun σ' r' => σ' = ⟨Function.update σ.loc 11 T,σ.mem⟩ ∧ r' = r)
    (IEnds.while (Q := fun σ' r' => σ' = ⟨Function.update σ.loc 11 T,σ.mem⟩ ∧ r' = r)
      (fun j σ' r' => σ' = ⟨Function.update σ.loc 11 j,σ.mem⟩ ∧
      r' = r) T 4 (by simp [Expr.val]) ?_ ?_ |>.mono (by simp [Cond.cost,Expr.cost])
      (fun _ _ h => h)) ?_ (by simp only [Expr.cost]; rw [hcut]; omega)
  · rintro j σ' r' hj ⟨rfl,rfl⟩
    have hj1 : (j+1)*100000000000000000 ≤ 16049728942921248*M := by
      have : j+1 ≤ T := hj
      rw [hT] at this
      exact (Nat.le_div_iff_mul_le (by norm_num)).mp this
    have hj1Z : ((j : ℤ)+1)*100000000000000000 ≤ 16049728942921248*(M : ℤ) := by exact_mod_cast hj1
    refine ⟨?_,?_,(condReads_reg rfl rfl).1,?_⟩
    · simp only [Cond.Safe,Expr.Safe,Expr.val,Op.eval,Function.update_apply,h9,abs_le]
      simp
      refine ⟨⟨by omega,by omega,by omega⟩,⟨by omega,by omega,by omega⟩,by omega,by omega⟩
    · simp only [Cond.Holds,Expr.val,Op.eval,Function.update_apply,h9]
      simp
      omega
    · refine IEnds.set ?_ (reads_reg rfl) (by simp [Expr.cost]) ⟨?_,rfl⟩
      · simp only [Expr.Safe,Expr.val,Op.eval,Function.update_apply,abs_le]
        simp
        omega
      · simp [Expr.val,Op.eval]
  · rintro σ' r' ⟨rfl,rfl⟩
    refine ⟨?_,?_,(condReads_reg rfl rfl).1,?_⟩
    · simp only [Cond.Safe,Expr.Safe,Expr.val,Op.eval,Function.update_apply,h9,abs_le]
      simp
      refine ⟨⟨by omega,by omega,by omega⟩,⟨by omega,by omega,by omega⟩,by omega,by omega⟩
    · simp only [Cond.Holds,Expr.val,Op.eval,Function.update_apply,h9]
      simp
      have : ((T : ℤ)+1)*100000000000000000 > 16049728942921248*(M : ℤ) := by exact_mod_cast hTlt
      omega
    · exact ⟨rfl,rfl⟩
  · rintro σ' r' ⟨rfl,rfl⟩
    refine IEnds.set ?_ (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
    · simp only [Expr.Safe,Expr.val,Op.eval,Function.update_apply,abs_le]
      simp
      constructor <;> omega
    · refine ⟨fun i hi => ?_,?_,rfl,rfl⟩
      · simp [hi]
      · simp [Expr.val,Op.eval,hcut]

theorem l2_choose_partial_le (n j : ℕ) (hj : j ≤ n+1) :
    ∑ i ∈ Finset.range j, n.choose i ≤ 2^n := by
  rw [← Nat.sum_range_choose n]
  exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr hj)

set_option maxHeartbeats 2000000 in
/-- The copy count loop: `Σ_{k<cut} C(sites,k)` by Pascal rows, times `tr`. -/
theorem l2_copies_iends {b : ℕ} {σ : State} {r : Set ℤ} {sites cut tr pas : ℕ}
    (hb4 : P[b+4]? = some binomBody) (std : Std lim) (hDepth : d < lim.depth)
    (h10 : σ.loc 10 = sites) (h11 : σ.loc 11 = cut) (h8 : σ.loc 8 = tr) (h2 : σ.loc 2 = pas)
    (hPas : pas+(sites+2) ≤ lim.space) (hcut : cut ≤ sites+1)
    (hW : ((2^sites : ℕ) : ℤ) ≤ lim.word)
    (hWc : ((selectorLowChannelCardPrefix sites tr cut : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d (l2LayCopiesLoop b) σ r (cut*(30*(sites+1)^2+20)+20) (fun σ' r' =>
      (∀ i, i ≠ 12 → i ≠ 23 → i ≠ 24 → σ'.loc i = σ.loc i) ∧
      σ'.loc 12 = selectorLowChannelCardPrefix sites tr cut ∧
      (∀ z, Outside pas (sites+2) z → σ'.mem z = σ.mem z) ∧ r ⊆ r') := by
  have hSp := std.space_le
  have hPasZ : ((pas+(sites+2) : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hPas
  push_cast at hPasZ
  have hcutW : (cut : ℤ) ≤ lim.word := by omega
  unfold l2LayCopiesLoop
  refine IEnds.setThenLay (by simp [Expr.Safe]; omega) trivial (by simp [Expr.cost]) ?_
  let I : ℕ → State → Set ℤ → Prop := fun j σ' r' =>
    (∀ i, i ≠ 12 → i ≠ 23 → i ≠ 24 → σ'.loc i = σ.loc i) ∧
    σ'.loc 12 = ((∑ i ∈ Finset.range j, sites.choose i : ℕ) : ℤ) ∧
    (∀ z, Outside pas (sites+2) z → σ'.mem z = σ.mem z) ∧ r ⊆ r'
  refine IEnds.seq (cut*(30*(sites+1)^2+17)+6) (Q₁ := fun σ' r' => I cut σ' r')
    (IEnds.for I cut (30*(sites+1)^2+9) ?_ ?_ (fun _ _ _ h => h) ?_ hcutW
      (by simp [Expr.cost]; nlinarith)) ?_ (by simp [Expr.cost]; nlinarith)
  · refine ⟨fun i h12 h23 _ => ?_,by simp,fun z _ => rfl,subset_rfl⟩
    simp [Function.update_apply,h12,h23]
  · rintro j σ' r' hj hc ⟨hl,hacc,hout,hsub⟩
    have hL10 : σ'.loc 10 = sites := by rw [hl 10 (by omega) (by omega) (by omega),h10]
    have hL2 : σ'.loc 2 = pas := by rw [hl 2 (by omega) (by omega) (by omega),h2]
    have hj' : j ≤ sites := by omega
    have hP := l2_binom_imeets (d := d+1) (μ := σ'.mem) (r := r') hb4 std hPas hj' hW
    have hpart : ∑ i ∈ Finset.range (j+1), sites.choose i ≤ 2^sites :=
      l2_choose_partial_le sites (j+1) (by omega)
    refine IEnds.seq (3+2+30*(sites+1)^2) (IEnds.call (x := 24) (args := [v 10,v 23,v 2]) hP ?_ ?_
      ?_ hDepth (by simp [Expr.cost]) (Q := fun σ'' r'' => σ''.loc = Function.update σ'.loc 24
        (sites.choose j : ℤ) ∧ (∀ z, Outside pas (sites+2) z → σ''.mem z = σ'.mem z) ∧ r' ⊆ r'')
      (fun ret μ' r'' ⟨h1,h2',h3⟩ => ⟨by rw [h1],fun z hz => h2' z hz,h3⟩)) ?_ (by simp [Expr.cost]; omega)
    · intro e he; simp at he; rcases he with rfl|rfl|rfl <;> simp [Expr.Safe]
    · simp [Expr.val,hL10,hc,hL2]
    · intro e he; simp at he; rcases he with rfl|rfl|rfl <;> exact reads_reg rfl
    · rintro σ'' r'' ⟨hl'',hout'',hsub''⟩
      have hv : (v 12 +' v 24).val σ'' = ((∑ i ∈ Finset.range (j+1), sites.choose i : ℕ) : ℤ) := by
        simp only [Expr.val,Op.eval,hl'',Function.update_apply]
        simp [hacc,Finset.sum_range_succ]
      have hbZ : ((∑ i ∈ Finset.range (j+1), sites.choose i : ℕ) : ℤ) ≤ ((2^sites : ℕ) : ℤ) := by
        exact_mod_cast hpart
      refine IEnds.set ⟨trivial,trivial,?_⟩ (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
      · change |(v 12 +' v 24).val σ''| ≤ lim.word
        rw [hv,abs_le]; constructor <;> omega
      · refine ⟨?_,?_⟩
        · simp [hl'',Function.update_apply,hc]
        · refine ⟨fun i h12 h23 h24 => ?_,?_,fun z hz => ?_,hsub.trans hsub''⟩
          · simp only [Function.update_apply,h12,h23,ite_false]
            rw [hl'']; simp only [Function.update_apply,h24,ite_false]
            exact hl i h12 h23 h24
          · simp only [Function.update_apply,ite_true,show (12 : ℕ) ≠ 23 by omega,ite_false]
            rw [hv]
          · exact (hout'' z hz).trans (hout z hz)
  · rintro j σ' r' hj hc ⟨hl,_⟩
    refine ⟨trivial,?_,reads_reg rfl⟩
    simp [Expr.val,hl 11 (by omega) (by omega) (by omega),h11]
  · rintro σ' r' ⟨hl,hacc,hout,hsub⟩
    have hv : (v 12 *' v 8).val σ' = ((selectorLowChannelCardPrefix sites tr cut : ℕ) : ℤ) := by
      show σ'.loc 12 * σ'.loc 8 = _
      rw [hacc,hl 8 (by omega) (by omega) (by omega),h8]
      simp [selectorLowChannelCardPrefix]
    have hmul := Nat.mul_le_mul_left cut
      (show 30*(sites+1)^2+17 ≤ 30*(sites+1)^2+20 by omega)
    refine IEnds.set ⟨trivial,trivial,?_⟩ (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
    · change |(v 12 *' v 8).val σ'| ≤ lim.word
      rw [hv,abs_le]; constructor <;> omega
    · refine ⟨fun i h12 h23 h24 => ?_,by show Function.update σ'.loc 12 _ 12 = _; rw [Function.update_self]; exact hv,hout,hsub⟩
      simp only [Function.update_apply,h12,ite_false]
      exact hl i h12 h23 h24

theorem IEnds.setValThen {σ : State} {r : Set ℤ} {T x : ℕ} {e : Expr} {s : Stmt}
    {Q : State → Set ℤ → Prop} (z : ℤ) (hv : e.val σ = z) (hs : e.Safe lim σ)
    (hr : OracleNativeExpressionReads σ r e) (hT : e.cost+1 ≤ T)
    (h : IEnds lim P d s ⟨Function.update σ.loc x z,σ.mem⟩ r (T-(e.cost+1)) Q) :
    IEnds lim P d (.set x e ;; s) σ r T Q := by
  subst hv; exact IEnds.setThenLay hs hr hT h

theorem l2_vload {σ : State} {i c a : ℕ} (h : σ.loc i = a) :
    (M (v i +' k c)).val σ = σ.mem (a+c) := by
  show σ.mem ((σ.loc i+c).toNat) = _
  rw [h]; congr 1

theorem l2_vload0 {σ : State} {i a : ℕ} (h : σ.loc i = a) : (M (v i)).val σ = σ.mem a := by
  show σ.mem (σ.loc i).toNat = _
  rw [h]; rfl

theorem l2_load_safe {σ : State} {i c a : ℕ} (h : σ.loc i = a) (hc : a+c < lim.space)
    (hW : (lim.space : ℤ) ≤ lim.word) : (M (v i +' k c)).Safe lim σ := by
  have : ((a+c : ℕ) : ℤ) < lim.space := by exact_mod_cast hc
  push_cast at this
  refine ⟨⟨trivial,?_,?_⟩,?_⟩
  · change (c : ℤ) ≤ lim.word; omega
  · change |σ.loc i+c| ≤ lim.word; rw [h,abs_le]; constructor <;> omega
  · change 0 ≤ σ.loc i+c ∧ σ.loc i+c < lim.space; rw [h]; constructor <;> omega

theorem l2_load0_safe {σ : State} {i a : ℕ} (h : σ.loc i = a) (hc : a < lim.space) :
    (M (v i)).Safe lim σ := by
  have : (a : ℤ) < lim.space := by exact_mod_cast hc
  refine ⟨trivial,?_⟩
  change 0 ≤ σ.loc i ∧ σ.loc i < lim.space; rw [h]; constructor <;> omega

theorem l2_load_reads {σ : State} {r : Set ℤ} {i c a : ℕ} (h : σ.loc i = a)
    (hr : ((a+c : ℕ) : ℤ) ∈ r) : OracleNativeExpressionReads σ r (M (v i +' k c)) := by
  refine ⟨⟨trivial,trivial⟩,?_⟩
  change σ.loc i+c ∈ r; rw [h]; exact_mod_cast hr

theorem l2_load0_reads {σ : State} {r : Set ℤ} {i a : ℕ} (h : σ.loc i = a)
    (hr : (a : ℤ) ∈ r) : OracleNativeExpressionReads σ r (M (v i)) := by
  refine ⟨trivial,?_⟩
  change σ.loc i ∈ r; rw [h]; exact hr

set_option maxHeartbeats 2000000 in
/-- The loads and `M`. -/
theorem l2_loads_iends {b : ℕ} {σ : State} {r : Set ℤ} {stop fr s p lo hi free tL tR : ℕ}
    (hb1 : P[b+1]? = some pcClog4Body) (hDepth : d < lim.depth)
    (h1 : σ.loc 1 = stop) (h2 : σ.loc 2 = fr)
    (hs : σ.mem (stop+5) = s) (hp : σ.mem (stop+6) = p) (hlo : σ.mem (stop+9) = lo)
    (hhi : σ.mem (stop+10) = hi) (hfree : σ.mem (stop+12) = free)
    (hL : σ.mem free = tL) (hR : σ.mem (free+1) = tR)
    (r5 : ((stop+5 : ℕ) : ℤ) ∈ r) (r6 : ((stop+6 : ℕ) : ℤ) ∈ r) (r9 : ((stop+9 : ℕ) : ℤ) ∈ r)
    (r10 : ((stop+10 : ℕ) : ℤ) ∈ r) (r12 : ((stop+12 : ℕ) : ℤ) ∈ r)
    (rL : (free : ℤ) ∈ r) (rR : ((free+1 : ℕ) : ℤ) ∈ r)
    (hroom : stop+13 ≤ lim.space) (hroomF : free+2 ≤ lim.space) (hlohi : lo ≤ hi)
    (hW : (lim.space : ℤ) ≤ lim.word) (hWE : (hi : ℤ) ≤ lim.word)
    (hWtr : ((tL*tR : ℕ) : ℤ) ≤ lim.word)
    (hB : ((4^Nat.clog 4 (s*p)+4 : ℕ) : ℤ) ≤ lim.word)
    (hB2 : ((2*Nat.clog 4 (s*p) : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d (l2LayLoads b) σ r (12*Nat.clog 4 (s*p)+80) (fun σ' r' =>
      σ'.loc 1 = stop ∧ σ'.loc 2 = fr ∧ σ'.loc 4 = s ∧ σ'.loc 5 = p ∧
      σ'.loc 6 = ((hi-lo : ℕ) : ℤ) ∧ σ'.loc 7 = free ∧ σ'.loc 8 = ((tL*tR : ℕ) : ℤ) ∧
      σ'.loc 9 = (Nat.clog 4 (s*p) : ℤ) ∧ σ'.loc 10 = ((2*Nat.clog 4 (s*p) : ℕ) : ℤ) ∧
      σ'.mem = σ.mem ∧ r ⊆ r') := by
  set Mc := Nat.clog 4 (s*p) with hMc
  have hBZ := hB
  push_cast at hBZ
  have h4M : (0 : ℤ) ≤ 4^Mc := by positivity
  have hMle : Mc < 4^Mc := Nat.lt_pow_self (by norm_num)
  have hMZ : ((Mc : ℕ) : ℤ) < ((4^Mc : ℕ) : ℤ) := by exact_mod_cast hMle
  push_cast at hMZ
  unfold l2LayLoads
  -- 4
  refine IEnds.setValThen s (by rw [l2_vload h1,hs]) (l2_load_safe h1 (by omega) hW)
    (l2_load_reads h1 r5) (by simp [Expr.cost]) ?_
  -- 5
  have g1 : (⟨Function.update σ.loc 4 s,σ.mem⟩ : State).loc 1 = stop := by simp [h1]
  refine IEnds.setValThen p (by rw [l2_vload g1]; exact hp) (l2_load_safe g1 (by omega) hW)
    (l2_load_reads g1 r6) (by simp [Expr.cost]) ?_
  -- 6
  set l5 := Function.update (Function.update σ.loc 4 s) 5 p with hl5
  have g2 : (⟨l5,σ.mem⟩ : State).loc 1 = stop := by simp [hl5,h1]
  have hE : (M (v 1 +' k 10) -' M (v 1 +' k 9)).val ⟨l5,σ.mem⟩ = ((hi-lo : ℕ) : ℤ) := by
    show (M (v 1 +' k 10)).val ⟨l5,σ.mem⟩-(M (v 1 +' k 9)).val ⟨l5,σ.mem⟩ = _
    rw [l2_vload g2,l2_vload g2]
    simp only [hhi,hlo]
    push_cast [hlohi]; ring
  refine IEnds.setValThen ((hi-lo : ℕ) : ℤ) hE ⟨l2_load_safe g2 (by omega) hW,
      l2_load_safe g2 (by omega) hW,?_⟩
    ⟨l2_load_reads g2 r10,l2_load_reads g2 r9⟩ (by simp [Expr.cost]) ?_
  · change |(M (v 1 +' k 10) -' M (v 1 +' k 9)).val ⟨l5,σ.mem⟩| ≤ lim.word
    rw [hE,abs_le]; push_cast [hlohi]; constructor <;> omega
  -- 7
  set l6 := Function.update l5 6 ((hi-lo : ℕ) : ℤ) with hl6
  have g3 : (⟨l6,σ.mem⟩ : State).loc 1 = stop := by simp [hl6,hl5,h1]
  refine IEnds.setValThen free (by rw [l2_vload g3]; exact hfree) (l2_load_safe g3 (by omega) hW)
    (l2_load_reads g3 r12) (by simp [Expr.cost]) ?_
  -- 8
  set l7 := Function.update l6 7 (free : ℤ) with hl7
  have g7 : (⟨l7,σ.mem⟩ : State).loc 7 = free := by simp [hl7]
  have hT : (M (v 7) *' M (v 7 +' k 1)).val ⟨l7,σ.mem⟩ = ((tL*tR : ℕ) : ℤ) := by
    show (M (v 7)).val ⟨l7,σ.mem⟩*(M (v 7 +' k 1)).val ⟨l7,σ.mem⟩ = _
    rw [l2_vload0 g7,l2_vload g7]
    simp only [hL,hR]
    push_cast; ring
  refine IEnds.setValThen ((tL*tR : ℕ) : ℤ) hT ⟨l2_load0_safe g7 (by omega),
      l2_load_safe g7 (by omega) hW,?_⟩
    ⟨l2_load0_reads g7 rL,l2_load_reads g7 rR⟩ (by simp [Expr.cost]) ?_
  · change |(M (v 7) *' M (v 7 +' k 1)).val ⟨l7,σ.mem⟩| ≤ lim.word
    rw [hT,abs_le]; constructor <;> omega
  -- 9
  set l8 := Function.update l7 8 ((tL*tR : ℕ) : ℤ) with hl8
  have g4 : l8 4 = s := by simp [hl8,hl7,hl6,hl5]
  have g5 : l8 5 = p := by simp [hl8,hl7,hl6,hl5]
  have hP := l2_clog_imeets (d := d+1) (μ := σ.mem) (r := r) (s := s) (q := p) (B := 4^Mc+4) hb1
    hB (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  refine IEnds.seq (2+2+(12*Mc+20)) (IEnds.call (x := 9) (args := [v 4,v 5]) hP
    (by intro e he; simp at he; rcases he with rfl|rfl <;> trivial)
    (by show [l8 4,l8 5] = _; rw [g4,g5]) (by intro e he; simp at he; rcases he with rfl|rfl <;> exact reads_reg rfl)
    hDepth (by simp [Expr.cost,hMc])
    (Q := fun σ' r' => σ' = ⟨Function.update l8 9 (Mc : ℤ),σ.mem⟩ ∧ r ⊆ r')
    (fun ret μ' r' ⟨e1,e2,e3⟩ => by subst e1; subst e2; exact ⟨rfl,e3⟩)) ?_
    (by simp [Expr.cost]; omega)
  rintro σ' r' ⟨rfl,hsub⟩
  have hv : (v 9 +' v 9).val ⟨Function.update l8 9 (Mc : ℤ),σ.mem⟩ = ((2*Mc : ℕ) : ℤ) := by
    simp [Expr.val,Op.eval]; ring
  refine IEnds.set ⟨trivial,trivial,?_⟩ (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
  · change |(v 9 +' v 9).val ⟨Function.update l8 9 (Mc : ℤ),σ.mem⟩| ≤ lim.word
    rw [hv,abs_le]; push_cast; constructor <;> omega
  · rw [hv]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,rfl,hsub⟩ <;> simp [hl8,hl7,hl6,hl5,h1,h2]

macro "l2_safe" " [" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (simp [Limits.Addr, abs_le, -abs_mul, Expr.Safe, Expr.val, Op.eval,
    Function.update_apply, $ts,*] <;> (try constructorm* _ ∧ _) <;> nlinarith))

set_option maxHeartbeats 4000000 in
/-- The layout addresses. -/
theorem l2_addrs_iends {σ : State} {r : Set ℤ} (c : L2Cfg)
    (h1 : σ.loc 1 = c.stop) (h2 : σ.loc 2 = c.fr) (h4 : σ.loc 4 = c.s) (h5 : σ.loc 5 = c.p)
    (h6 : σ.loc 6 = c.E) (h7 : σ.loc 7 = c.free) (h8 : σ.loc 8 = c.tr) (h9 : σ.loc 9 = c.M)
    (h10 : σ.loc 10 = c.sites) (h11 : σ.loc 11 = c.cut) (h12 : σ.loc 12 = c.cop)
    (hroom : c.frEnd ≤ lim.space) (hW : (lim.space : ℤ) ≤ lim.word)
    (hcut : ((c.cut+c.cut : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d l2LayAddrs σ r 40 (fun σ' r' => L2Regs c σ'.loc ∧ σ'.mem = σ.mem ∧ r' = r) := by
  have hR : ((c.frEnd : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hroom
  simp only [L2Cfg.frEnd,L2Cfg.lay,L2Cfg.hdr,L2Cfg.ragged,L2Cfg.R,L2Cfg.lengths,L2Cfg.jobs,
    L2Cfg.sites,L2Cfg.fr] at hR
  push_cast at hR hcut
  have hj0 : (0 : ℤ) ≤ (c.E : ℤ)*c.cop := by positivity
  have hR0 : (0 : ℤ) ≤ ((c.cut : ℤ)+c.cut)*((c.E : ℤ)*c.cop) := by positivity
  have hM0 : (0 : ℤ) ≤ c.M := by positivity
  have hs0 : (0 : ℤ) ≤ c.stop := by positivity
  have hc0 : (0 : ℤ) ≤ c.cut := by positivity
  unfold l2LayAddrs
  refine IEnds.setValThen ((c.jobs : ℕ) : ℤ) (by simp [Expr.val,Op.eval,h6,h12])
    (by l2_safe [h6,h12]) (reads_reg rfl) (by simp [Expr.cost]) ?_
  refine IEnds.setValThen ((c.fr : ℕ) : ℤ) (by simp [Expr.val,Function.update_apply,h2]) trivial
    (reads_reg rfl) (by simp [Expr.cost]) ?_
  refine IEnds.setValThen ((c.lengths : ℕ) : ℤ)
    (by simp [Expr.val,Op.eval,Function.update_apply,h10])
    (by l2_safe [h10,h2]) (reads_reg rfl) (by simp [Expr.cost]) ?_
  refine IEnds.setValThen ((c.ragged : ℕ) : ℤ) (by simp [Expr.val,Op.eval,Function.update_apply])
    (by l2_safe [h10,h2]) (reads_reg rfl) (by simp [Expr.cost]) ?_
  refine IEnds.setValThen ((c.R : ℕ) : ℤ) (by simp [Expr.val,Op.eval,Function.update_apply,h11])
    (by l2_safe [h11]) (reads_reg rfl) (by simp [Expr.cost]) ?_
  refine IEnds.setValThen ((c.hdr : ℕ) : ℤ) (by simp [Expr.val,Op.eval,Function.update_apply])
    (by l2_safe []) (reads_reg rfl) (by simp [Expr.cost]) ?_
  refine IEnds.setValThen ((c.lay : ℕ) : ℤ) (by simp [Expr.val,Op.eval,Function.update_apply])
    (by l2_safe []) (reads_reg rfl) (by simp [Expr.cost]) ?_
  refine IEnds.set (by l2_safe []) (reads_reg rfl) (by simp [Expr.cost]) ⟨?_,rfl,rfl⟩
  simp only [Expr.val,Op.eval]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp [Function.update_apply,h1,h2,h4,h5,h6,h7,h8,h9,h10,h11,h12]

/-- The prelude's clock. -/
def l2PreTime (c : L2Cfg) : ℕ :=
  (12*c.M+80)+((16*c.cut+20)+((c.cut*(30*(c.sites+1)^2+20)+20)+40))

set_option maxHeartbeats 4000000 in
/-- The whole prelude. -/
theorem l2LayPre_iends {b : ℕ} (hb1 : P[b+1]? = some pcClog4Body) (hb4 : P[b+4]? = some binomBody)
    (std : Std lim) (hDepth : d < lim.depth) {σ : State} {r : Set ℤ} (c : L2Cfg) (lo hi : ℕ)
    (h1 : σ.loc 1 = c.stop) (h2 : σ.loc 2 = c.fr)
    (hs : σ.mem (c.stop+5) = c.s) (hp : σ.mem (c.stop+6) = c.p) (hlo : σ.mem (c.stop+9) = lo)
    (hhi : σ.mem (c.stop+10) = hi) (hfree : σ.mem (c.stop+12) = c.free)
    (hL : σ.mem c.free = c.tL) (hR : σ.mem (c.free+1) = c.tR)
    (r5 : ((c.stop+5 : ℕ) : ℤ) ∈ r) (r6 : ((c.stop+6 : ℕ) : ℤ) ∈ r)
    (r9 : ((c.stop+9 : ℕ) : ℤ) ∈ r) (r10 : ((c.stop+10 : ℕ) : ℤ) ∈ r)
    (r12 : ((c.stop+12 : ℕ) : ℤ) ∈ r) (rL : (c.free : ℤ) ∈ r) (rR : ((c.free+1 : ℕ) : ℤ) ∈ r)
    (hE : c.E = hi-lo) (hlohi : lo ≤ hi) (hM : c.M = Nat.clog 4 (c.s*c.p))
    (hcut : c.cut = selectorLowFullFoldCutoff c.M)
    (hcop : c.cop = selectorLowChannelCardPrefix c.sites c.tr c.cut)
    (hroom : c.frEnd ≤ lim.space) (hroomF : c.free+2 ≤ lim.space)
    (hWE : (hi : ℤ) ≤ lim.word) (hWtr : ((c.tr : ℕ) : ℤ) ≤ lim.word)
    (hB : ((4^c.M+4 : ℕ) : ℤ) ≤ lim.word) (hB2 : ((2*c.M : ℕ) : ℤ) ≤ lim.word)
    (hWcut : ((16049728942921248*c.M+200000000000000000 : ℕ) : ℤ) ≤ lim.word)
    (hWpow : ((2^c.sites : ℕ) : ℤ) ≤ lim.word) (hWcop : ((c.cop : ℕ) : ℤ) ≤ lim.word)
    (hcut2 : ((c.cut+c.cut : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d (l2LayPre b) σ r (l2PreTime c) (fun σ' r' => L2Regs c σ'.loc ∧
      (∀ z, Outside c.fr (c.sites+2) z → σ'.mem z = σ.mem z) ∧ r ⊆ r') := by
  have hW := std.space_le
  have hroomZ : ((c.frEnd : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hroom
  simp only [L2Cfg.frEnd,L2Cfg.lay,L2Cfg.hdr,L2Cfg.ragged,L2Cfg.R,L2Cfg.lengths,L2Cfg.jobs,
    L2Cfg.sites,L2Cfg.fr] at hroomZ
  push_cast at hroomZ
  have hcutle : c.cut ≤ c.sites+1 := by
    have := selectorLowFullFoldCutoff_le c.M
    simp only [L2Cfg.sites]; omega
  have hpas : c.fr+(c.sites+2) ≤ lim.space := by
    simp only [L2Cfg.frEnd,L2Cfg.lay,L2Cfg.hdr,L2Cfg.ragged,L2Cfg.R,L2Cfg.lengths] at hroom
    omega
  unfold l2LayPre
  rw [hM] at hB hB2
  refine IEnds.seq (12*c.M+80) (l2_loads_iends (stop := c.stop) (fr := c.fr) hb1 hDepth h1 h2 hs hp
    hlo hhi hfree hL hR r5 r6 r9 r10 r12 rL rR (by simp only [L2Cfg.fr] at hpas; omega) hroomF hlohi hW hWE hWtr hB hB2
    |>.mono (by rw [hM]) (fun _ _ h => h)) ?_ (by unfold l2PreTime; omega)
  rintro σ₁ r₁ ⟨g1,g2,g4,g5,g6,g7,g8,g9,g10,hm1,hr1⟩
  rw [← hM] at g9 g10
  refine IEnds.seq (16*c.cut+20) (by rw [hcut]; exact l2_cut_iends g9 hWcut) ?_
    (by unfold l2PreTime; omega)
  rintro σ₂ r₂ ⟨hl2,g11,hm2,rfl⟩
  rw [← hcut] at g11
  have k2 : σ₂.loc 2 = c.fr := by rw [hl2 2 (by omega),g2]
  have k8 : σ₂.loc 8 = c.tr := by rw [hl2 8 (by omega),g8]
  have k10 : σ₂.loc 10 = c.sites := by rw [hl2 10 (by omega),g10]
  refine IEnds.seq (c.cut*(30*(c.sites+1)^2+20)+20) (l2_copies_iends (b := b) hb4 std hDepth k10 g11
    k8 k2 hpas hcutle hWpow (by rw [← hcop]; exact hWcop)) ?_ (by unfold l2PreTime; omega)
  rintro σ₃ r₃ ⟨hl3,g12,hm3,hr3⟩
  rw [← hcop] at g12
  have e (i : ℕ) (hi : i ≠ 11) (hi2 : i ≠ 12) (hi3 : i ≠ 23) (hi4 : i ≠ 24) : σ₃.loc i = σ₁.loc i := by
    rw [hl3 i hi2 hi3 hi4,hl2 i hi]
  refine (l2_addrs_iends c (by rw [e 1 (by omega) (by omega) (by omega) (by omega),g1])
    (by rw [e 2 (by omega) (by omega) (by omega) (by omega),g2])
    (by rw [e 4 (by omega) (by omega) (by omega) (by omega),g4])
    (by rw [e 5 (by omega) (by omega) (by omega) (by omega),g5])
    (by rw [e 6 (by omega) (by omega) (by omega) (by omega),g6,hE])
    (by rw [e 7 (by omega) (by omega) (by omega) (by omega),g7])
    (by rw [e 8 (by omega) (by omega) (by omega) (by omega),g8])
    (by rw [e 9 (by omega) (by omega) (by omega) (by omega),g9])
    (by rw [e 10 (by omega) (by omega) (by omega) (by omega),g10])
    (by rw [hl3 11 (by omega) (by omega) (by omega),g11]) g12 hroom hW hcut2).mono
    (by unfold l2PreTime; omega) ?_
  rintro σ₄ r₄ ⟨hR4,hm4,rfl⟩
  refine ⟨hR4,fun z hz => ?_,hr1.trans hr3⟩
  rw [hm4,hm3 z hz,hm2,hm1]

end Pre

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 builder, B1 code: the writer part of the layout body

From the prelude registers `L2Regs c`: the channel cards into `lengths[0,copies)`, the two length
loops, the ragged zero fill, the workspace header and the 11-word record.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Sec2

set_option linter.unusedSimpArgs false

/-- The card of copy `i` in the graded rank (`0` past the copies). -/
noncomputable def l2CardOf (c : L2Cfg) (i : ℕ) : ℕ :=
  if h : i < selectorLowChannelCardPrefix (Fintype.card (LowRunSite c.M)) (c.tL*c.tR) c.cut then
    ((selectorLowGradedCopyRank c.M c.cut c.tL c.tR).symm ⟨i,h⟩).1.val.card
  else 0

theorem l2CardOf_lt (c : L2Cfg) (i : ℕ)
    (hi : i < selectorLowChannelCardPrefix (Fintype.card (LowRunSite c.M)) (c.tL*c.tR) c.cut) :
    l2CardOf c i < c.cut := by
  unfold l2CardOf
  rw [dif_pos hi]
  exact (Finset.mem_filter.mp ((selectorLowGradedCopyRank c.M c.cut c.tL c.tR).symm ⟨i,hi⟩).1.property).2

/-- The writer's clock. -/
def l2PostTime (c : L2Cfg) : ℕ :=
  (7+selectorLowChannelCardinalityTime c.sites c.tr c.cut)+((c.cop*20+10)+
    (((c.jobs-c.cop)*22+10)+((5+fillTime c.R)+(47+(selectorArenaEmitTime (v 19) l2LayRecExprs+2)))))

/-- The record values. -/
def l2LayRecVals (c : L2Cfg) : List ℤ :=
  [(c.frEnd : ℤ),c.hdr,c.ragged,0,0,0,0,0,0,c.lengths,c.stop]

section Post

macro "l2u" : tactic => `(tactic| (simp only [L2Cfg.frEnd,L2Cfg.lay,L2Cfg.hdr,L2Cfg.ragged,L2Cfg.R,
  L2Cfg.lengths,L2Cfg.fr,L2Cfg.jobs,L2Cfg.sites,Outside] at hroom' ⊢))

variable {lim : Limits} {P : Program} {d : ℕ}

theorem l2_rec_forall {loc : ℕ → ℤ} {c : L2Cfg} (hR : L2Regs c loc) (hW : (0 : ℤ) ≤ lim.word) :
    List.Forall₂ (fun e z => oracleNativeRegisterExpr e = true ∧
      ∀ mem, e.Gives lim ⟨loc,mem⟩ z) l2LayRecExprs (l2LayRecVals c) := by
  obtain ⟨h1,_,_,_,_,_,_,_,_,_,_,_,_,h15,h16,_,h18,_,h20⟩ := hR
  have hk : ∀ mem, (k 0).Gives lim ⟨loc,mem⟩ 0 := fun _ => ⟨by simpa [Expr.Safe] using hW,rfl⟩
  have hv : ∀ (i : ℕ) (z : ℤ), loc i = z → ∀ mem, (v i).Gives lim ⟨loc,mem⟩ z :=
    fun i z h _ => ⟨trivial,h⟩
  refine .cons ⟨rfl,hv _ _ h20⟩ (.cons ⟨rfl,hv _ _ h18⟩ (.cons ⟨rfl,hv _ _ h16⟩
    (.cons ⟨rfl,hk⟩ (.cons ⟨rfl,hk⟩ (.cons ⟨rfl,hk⟩ (.cons ⟨rfl,hk⟩ (.cons ⟨rfl,hk⟩
    (.cons ⟨rfl,hk⟩ (.cons ⟨rfl,hv _ _ h15⟩ (.cons ⟨rfl,hv _ _ h1⟩ .nil))))))))))

set_option maxHeartbeats 8000000 in
theorem l2LayPost_iends {b : ℕ} (hb3 : P[b+3]? = some (selectorLowChannelCardinalityBody (b+4) (b+5)))
    (hb4 : P[b+4]? = some binomBody) (hb5 : P[b+5]? = some fillBody)
    (hb6 : P[b+6]? = some oracleLightLowWorkspaceHeaderBody)
    (std : Std lim) (hDepth : d+1 < lim.depth) {σ : State} {r : Set ℤ} (c : L2Cfg)
    (hR : L2Regs c σ.loc)
    (hcop : c.cop = selectorLowChannelCardPrefix (Fintype.card (LowRunSite c.M)) (c.tL*c.tR) c.cut)
    (hcut : c.cut ≤ c.sites+1) (hE1 : 1 ≤ c.E) (hroom : c.frEnd ≤ lim.space)
    (hWpow : ((2^c.sites : ℕ) : ℤ) ≤ lim.word) (hWtr : ((c.tr : ℕ) : ℤ) ≤ lim.word)
    (hWE : ((c.E : ℕ) : ℤ) ≤ lim.word) (hWc : ((c.cut+c.sites : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d (l2LayPost b) σ r (l2PostTime c) (fun σ' r' =>
      σ'.loc 0 = c.lay ∧
      (∀ z, z < c.fr ∨ c.frEnd ≤ z → σ'.mem z = σ.mem z) ∧
      (∀ j < c.jobs, σ'.mem (c.lengths+j) = (c.cut : ℤ)-l2CardOf c (j%c.cop)) ∧
      (∀ i < c.R, σ'.mem (c.ragged+i) = 0) ∧
      Seg σ'.mem c.hdr (oracleLightLowWorkspaceHeader c.E c.cop c.cut c.sites c.tr c.ragged c.lengths) ∧
      Seg σ'.mem c.lay (l2LayRecVals c) ∧
      oracleLightDenseSpan r' c.lengths c.jobs ∧ oracleLightDenseSpan r' c.ragged c.R ∧
      oracleLightDenseSpan r' c.hdr 7 ∧ oracleLightDenseSpan r' c.lay 11 ∧ r ⊆ r') := by
  have hW := std.space_le
  have hW0 : (0 : ℤ) ≤ lim.word := by have := std.const_le; omega
  have hsites : Fintype.card (LowRunSite c.M) = c.sites := lowRunSite_card c.M
  have hcopL : c.cop ≤ c.jobs := by
    simp only [L2Cfg.jobs]; exact Nat.le_mul_of_pos_left _ hE1
  have hcopL' : c.cop ≤ c.E*c.cop := hcopL
  have hroom' := hroom
  simp only [L2Cfg.frEnd,L2Cfg.lay,L2Cfg.hdr,L2Cfg.ragged,L2Cfg.R,L2Cfg.lengths,L2Cfg.fr,
    L2Cfg.jobs,L2Cfg.sites] at hroom'
  have hroomZ : ((c.frEnd : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hroom
  simp only [L2Cfg.frEnd,L2Cfg.lay,L2Cfg.hdr,L2Cfg.ragged,L2Cfg.R,L2Cfg.lengths,L2Cfg.fr,
    L2Cfg.jobs,L2Cfg.sites] at hroomZ
  push_cast at hroomZ hWc
  obtain ⟨h1,h2,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20⟩ := hR
  unfold l2LayPost
  -- the cards
  have hpre : c.lengths+c.cop ≤ lim.space := by
    simp only [L2Cfg.frEnd,L2Cfg.lay,L2Cfg.hdr,L2Cfg.ragged,L2Cfg.R,L2Cfg.lengths,L2Cfg.fr,L2Cfg.jobs,L2Cfg.sites,Outside] at hroom' ⊢; clear * - hroom' hcopL'; omega
  have hCard0 := l2_card_imeets (d := d+1) (μ := σ.mem) (r := r) (dst := c.lengths) (pas := c.fr)
    (M := c.M) (cutoff := c.cut) (shiftsL := c.tL) (shiftsR := c.tR) hb3 hb4 hb5 std hDepth
    (by simp only [lowRunSite_card]; exact hcut) (by rw [← hcop]; exact hpre)
    (by simp only [lowRunSite_card]; simp only [L2Cfg.frEnd,L2Cfg.lay,L2Cfg.hdr,L2Cfg.ragged,L2Cfg.R,L2Cfg.lengths,L2Cfg.fr,L2Cfg.jobs,L2Cfg.sites,Outside] at hroom' ⊢; omega) hWtr
    (by rw [← hcop]; right; simp only [lowRunSite_card,L2Cfg.lengths,L2Cfg.sites]; omega)
    (by simp only [lowRunSite_card]; exact hWpow)
  have hCard := hCard0.mono le_rfl (R' := fun _ μ' r' =>
      oracleLightDenseSpan r' c.lengths c.cop ∧
      (∀ i < c.cop, μ' (c.lengths+i) = (l2CardOf c i : ℤ)) ∧
      (∀ z, Outside c.lengths c.cop z → Outside c.fr (c.sites+2) z → μ' z = σ.mem z) ∧ r ⊆ r')
    (fun ret μ' r' ⟨hsp,hval,hsame,hsub⟩ => by
      refine ⟨by rw [hcop]; exact hsp,fun i hi => ?_,fun z hz1 hz2 => ?_,hsub⟩
      · have hi' : i < selectorLowChannelCardPrefix (Fintype.card (LowRunSite c.M)) (c.tL*c.tR) c.cut := by
          rw [← hcop]; exact hi
        rw [hval ⟨i,hi'⟩]
        unfold l2CardOf
        rw [dif_pos hi']
      · exact hsame z ⟨by rw [← hcop]; exact hz1,by simp only [lowRunSite_card]; exact hz2⟩)
  simp only [lowRunSite_card] at hCard
  refine IEnds.seq (7+selectorLowChannelCardinalityTime c.sites c.tr c.cut)
    (IEnds.call (x := 21) (args := [v 15,v 10,v 11,v 8,v 14]) hCard
      (by intro e he; simp at he; rcases he with rfl|rfl|rfl|rfl|rfl <;> trivial)
      (by simp [Expr.val,h15,h10,h11,h8,h14])
      (by intro e he; simp at he; rcases he with rfl|rfl|rfl|rfl|rfl <;> exact reads_reg rfl)
      (by omega) (by simp [Expr.cost])
      (Q := fun σ₁ r₁ => L2Regs c σ₁.loc ∧
        (∀ i < c.cop, σ₁.mem (c.lengths+i) = (l2CardOf c i : ℤ)) ∧
        (∀ z, z < c.fr ∨ c.frEnd ≤ z → σ₁.mem z = σ.mem z) ∧
        (∀ z, Outside c.lengths c.cop z → Outside c.fr (c.sites+2) z → σ₁.mem z = σ.mem z) ∧
        oracleLightDenseSpan r₁ c.lengths c.cop ∧ r ⊆ r₁)
      (fun ret μ' r' ⟨hsp,hval,hsame,hsub⟩ => by
        refine ⟨L2Regs.of_eq ⟨h1,h2,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20⟩
          (fun i hi1 hi2 => by simp [Function.update_apply,show i ≠ 21 by omega]),
          hval,fun z hz => ?_,hsame,hsp,hsub⟩
        refine hsame z ?_ ?_ <;> unfold Outside <;>
          simp only [L2Cfg.frEnd,L2Cfg.lay,L2Cfg.hdr,L2Cfg.ragged,L2Cfg.R,L2Cfg.lengths,
            L2Cfg.fr,L2Cfg.jobs,L2Cfg.sites] at hz ⊢ <;> omega))
    ?_ (by unfold l2PostTime; omega)
  rintro σ₁ r₁ ⟨R1,v1,f1,o1,s1,u1⟩
  have R1' := R1
  obtain ⟨_,_,_,_,_,_,_,_,_,g11,g12,g13,_,g15,_,_,_,_,_⟩ := R1'
  -- cut - card
  refine IEnds.seq (c.cop*20+10) (l2_trans_iends (l2CardOf c) g15 g11 g12
    (fun i hi => (l2CardOf_lt c i (by rw [← hcop]; exact hi)).le) v1 s1
    (by simp only [L2Cfg.frEnd,L2Cfg.lay,L2Cfg.hdr,L2Cfg.ragged,L2Cfg.R,L2Cfg.lengths,L2Cfg.fr,L2Cfg.jobs,L2Cfg.sites,Outside] at hroom' ⊢; clear * - hroom' hcopL'; omega) hW (by omega)) ?_
    (by unfold l2PostTime; omega)
  rintro σ₂ r₂ ⟨l2,v2,o2,s2,u2⟩
  have R2 : L2Regs c σ₂.loc := R1.of_eq (fun i hi1 hi2 => l2 i (by omega))
  -- replicate
  refine IEnds.seq ((c.jobs-c.cop)*22+10) (l2_repl_iends (fun i => (c.cut : ℤ)-l2CardOf c i)
    (by rw [l2 15 (by omega)]; exact g15) (by rw [l2 12 (by omega)]; exact g12)
    (by rw [l2 13 (by omega)]; exact g13) hcopL
    (by intro h; simp only [L2Cfg.jobs]; rw [h]; simp) v2 s2
    (by simp only [L2Cfg.frEnd,L2Cfg.lay,L2Cfg.hdr,L2Cfg.ragged,L2Cfg.R,L2Cfg.lengths,L2Cfg.fr,L2Cfg.jobs,L2Cfg.sites,Outside] at hroom' ⊢; omega) hW) ?_
    (by unfold l2PostTime; omega)
  rintro σ₃ r₃ ⟨l3,v3,o3,s3,u3⟩
  have R3 : L2Regs c σ₃.loc := R2.of_eq (fun i hi1 hi2 => l3 i (by omega))
  have R3' := R3
  obtain ⟨_,_,_,_,k6,_,k8,_,k10,k11,k12,_,_,k15,k16,k17,k18,k19,_⟩ := R3'
  -- zero fill
  have hFill := fill_imeets (d := d+1) (μ := σ₃.mem) (r := r₃) (dst := c.ragged) (n := c.R) (x := 0)
    hb5 hW (by simp only [L2Cfg.frEnd,L2Cfg.lay,L2Cfg.hdr,L2Cfg.ragged,L2Cfg.R,L2Cfg.lengths,L2Cfg.fr,L2Cfg.jobs,L2Cfg.sites,Outside] at hroom' ⊢; omega)
  refine IEnds.seq (5+fillTime c.R)
    (IEnds.call (x := 21) (args := [v 16,v 17,k 0]) hFill
      (by intro e he; simp at he; rcases he with rfl|rfl|rfl <;> simp [Expr.Safe,hW0])
      (by simp [Expr.val,k16,k17])
      (by intro e he; simp at he; rcases he with rfl|rfl|rfl <;> exact reads_reg rfl)
      (by omega) (by simp [Expr.cost])
      (Q := fun σ₄ r₄ => L2Regs c σ₄.loc ∧ (∀ i < c.R, σ₄.mem (c.ragged+i) = 0) ∧
        SameOutside σ₃.mem σ₄.mem c.ragged c.R ∧ r₃ ⊆ r₄ ∧ oracleLightDenseSpan r₄ c.ragged c.R)
      (fun ret μ' r' ⟨hz,hso,hsub,hsp⟩ => ⟨R3.of_eq (fun i hi1 hi2 => by
        simp [Function.update_apply,show i ≠ 21 by omega]),hz,hso,hsub,hsp⟩))
    ?_ (by unfold l2PostTime; omega)
  rintro σ₄ r₄ ⟨R4,z4,o4,u4,s4⟩
  -- header
  have hHdr := l2_header_imeets (d := d+1) (μ := σ₄.mem) (r := r₄) (free := c.hdr)
    (endpoints := c.E) (copies := c.cop) (width := c.cut) (sites := c.sites) (translations := c.tr)
    (ragged := c.ragged) (lengths := c.lengths) hb6
    (by simp only [L2Cfg.frEnd,L2Cfg.lay,L2Cfg.hdr,L2Cfg.ragged,L2Cfg.R,L2Cfg.lengths,L2Cfg.fr,L2Cfg.jobs,L2Cfg.sites,Outside] at hroom' ⊢; omega) hW
    (by
      intro i hi
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hi
      have hcopW : ((c.cop : ℕ) : ℤ) ≤ lim.word := by
        have : c.cop ≤ c.frEnd := by
          simp only [L2Cfg.frEnd,L2Cfg.lay,L2Cfg.hdr,L2Cfg.ragged,L2Cfg.R,L2Cfg.lengths,
            L2Cfg.fr]; omega
        have : ((c.cop : ℕ) : ℤ) ≤ c.frEnd := by exact_mod_cast this
        omega
      have hrW : ((c.ragged : ℕ) : ℤ) ≤ lim.word := by
        have : c.ragged ≤ c.frEnd := by
          simp only [L2Cfg.frEnd,L2Cfg.lay,L2Cfg.hdr,L2Cfg.ragged,L2Cfg.R]; omega
        have : ((c.ragged : ℕ) : ℤ) ≤ c.frEnd := by exact_mod_cast this
        omega
      have hlW : ((c.lengths : ℕ) : ℤ) ≤ lim.word := by
        have : c.lengths ≤ c.frEnd := by
          simp only [L2Cfg.frEnd,L2Cfg.lay,L2Cfg.hdr,L2Cfg.ragged,L2Cfg.R]; omega
        have : ((c.lengths : ℕ) : ℤ) ≤ c.frEnd := by exact_mod_cast this
        omega
      have hsW : ((c.sites : ℕ) : ℤ) ≤ lim.word := by push_cast; omega
      have hcW : ((c.cut : ℕ) : ℤ) ≤ lim.word := by push_cast; omega
      rcases hi with h|h|h|h|h|h|h <;> rw [h] <;> assumption)
  have R4' := R4
  obtain ⟨_,_,_,_,m6,_,m8,_,m10,m11,m12,_,_,m15,m16,_,m18,m19,_⟩ := R4'
  refine IEnds.seq (47)
    (IEnds.call (x := 21) (args := [v 18,v 6,v 12,v 11,v 10,v 8,v 16,v 15]) hHdr
      (by intro e he; simp at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial)
      (by simp [Expr.val,m18,m6,m12,m11,m10,m8,m16,m15])
      (by intro e he; simp at he
          rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact reads_reg rfl)
      (by omega) (by simp [Expr.cost])
      (Q := fun σ₅ r₅ => L2Regs c σ₅.loc ∧
        Seg σ₅.mem c.hdr (oracleLightLowWorkspaceHeader c.E c.cop c.cut c.sites c.tr c.ragged c.lengths) ∧
        oracleLightDenseSpan r₅ c.hdr 7 ∧ SameOutside σ₄.mem σ₅.mem c.hdr 7 ∧ r₄ ⊆ r₅)
      (fun ret μ' r' ⟨hseg,hsp,hso,hsub⟩ => ⟨R4.of_eq (fun i hi1 hi2 => by
        simp [Function.update_apply,show i ≠ 21 by omega]),hseg,hsp,hso,hsub⟩))
    ?_ (by unfold l2PostTime; omega)
  rintro σ₅ r₅ ⟨R5,g5,p5,o5,u5⟩
  have R5' := R5
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,n19,_⟩ := R5'
  obtain ⟨loc5,mem5⟩ := σ₅
  dsimp only at o5 g5
  refine IEnds.seq (selectorArenaEmitTime (v 19) l2LayRecExprs)
    (l2_emit_iends (base := c.lay) n19 hW (l2_rec_forall R5 hW0)
      (by simp only [l2LayRecExprs,List.length]; simp only [L2Cfg.frEnd,L2Cfg.lay,L2Cfg.hdr,L2Cfg.ragged,L2Cfg.R,L2Cfg.lengths,L2Cfg.fr,L2Cfg.jobs,L2Cfg.sites,Outside] at hroom' ⊢; omega)) ?_
    (by unfold l2PostTime; omega)
  rintro σ₆ r₆ ⟨l6,g6,o6,p6,u6⟩
  refine IEnds.set trivial trivial (by simp only [Expr.cost]; unfold l2PostTime fillTime; omega) ?_
  have hlen : (l2LayRecVals c).length = 11 := rfl
  simp only [Nat.add_zero,hlen] at g6 o6 p6
  have sp {a n : ℤ} {r r' : Set ℤ} (h : oracleLightDenseSpan r a n) (hs : r ⊆ r') :
      oracleLightDenseSpan r' a n := fun i h1 h2 => hs (h i h1 h2)
  have k456 (z : ℕ) (hz : z < c.ragged ∨ c.frEnd ≤ z) : σ₆.mem z = σ₃.mem z := by
    simp only [L2Cfg.frEnd,L2Cfg.lay,L2Cfg.hdr] at hz
    rw [o6 z (by unfold Outside; simp only [L2Cfg.lay,L2Cfg.hdr]; omega),
      o5 z (by unfold Outside; simp only [L2Cfg.hdr]; omega),
      o4 z (by unfold Outside; omega)]
  refine ⟨?_,fun z hz => ?_,fun j hj => ?_,fun i hi => ?_,?_,g6,?_,?_,?_,p6,?_⟩
  · show Function.update σ₆.loc 0 ((v 19).val σ₆) 0 = _
    rw [Function.update_self]
    show σ₆.loc 19 = _
    rw [l6,Function.update_of_ne (by omega)]; exact n19
  · have hz' := hz
    simp only [L2Cfg.frEnd,L2Cfg.lay,L2Cfg.hdr,L2Cfg.ragged,L2Cfg.lengths] at hz'
    rw [k456 z (by simp only [L2Cfg.frEnd,L2Cfg.lay,L2Cfg.hdr,L2Cfg.ragged,L2Cfg.lengths]; omega)]
    rw [o3 z (by unfold Outside; simp only [L2Cfg.lengths]; omega),
      o2 z (by unfold Outside; simp only [L2Cfg.lengths]; omega)]
    exact f1 z hz
  · show σ₆.mem _ = _
    rw [k456 _ (by simp only [L2Cfg.ragged] at hj ⊢; omega)]
    exact v3 j hj
  · show σ₆.mem _ = _
    rw [o6 _ (by unfold Outside; simp only [L2Cfg.lay,L2Cfg.hdr]; omega),
      o5 _ (by unfold Outside; simp only [L2Cfg.hdr]; omega)]
    exact z4 i hi
  · exact g5.of_sameOn o6 (fun i hi => by
      have : i < 7 := by simpa [oracleLightLowWorkspaceHeader] using hi
      unfold Outside; simp only [L2Cfg.lay]; omega)
  · exact sp s3 (u4.trans (u5.trans u6))
  · exact sp s4 (u5.trans u6)
  · exact sp p5 u6
  · exact u1.trans (u2.trans (u3.trans (u4.trans (u5.trans u6))))

end Post

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 builder, B1: the layout stage `frontierL2Bd_lay`

The body `l2LayBody` (prelude + writer) from `[0,stop,stop+14]`: the sizes, the Pascal scratch
`[fr,fr+sites+2)`, the lengths `[lengths,lengths+jobs)` (`l2Active`), the zeroed ragged region
`[ragged,ragged+2·cut·jobs)`, the workspace header (7 words at `hdr`) and the 11-word record at
`lay = hdr+7`. The need is `2¹⁶·(n+1)⁸` cells and depth 2; the clock is
`4000·(pairC+1)·l2LayEnv 4 + 4000`, inside the envelope by `l2LayEnv_le 4`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

set_option linter.unusedSimpArgs false

section Body

variable {lim : Limits} {P : Program} {d : ℕ}

/-- Prelude then writer. -/
theorem l2LayBody_iends {b : ℕ} (hb1 : P[b+1]? = some pcClog4Body)
    (hb3 : P[b+3]? = some (selectorLowChannelCardinalityBody (b+4) (b+5)))
    (hb4 : P[b+4]? = some Sec2.binomBody) (hb5 : P[b+5]? = some fillBody)
    (hb6 : P[b+6]? = some oracleLightLowWorkspaceHeaderBody)
    (std : Std lim) (hDepth : d+1 < lim.depth) {σ : State} {r : Set ℤ} (c : L2Cfg) (lo hi : ℕ)
    (h1 : σ.loc 1 = c.stop) (h2 : σ.loc 2 = c.fr)
    (hs : σ.mem (c.stop+5) = c.s) (hp : σ.mem (c.stop+6) = c.p) (hlo : σ.mem (c.stop+9) = lo)
    (hhi : σ.mem (c.stop+10) = hi) (hfree : σ.mem (c.stop+12) = c.free)
    (hL : σ.mem c.free = c.tL) (hR : σ.mem (c.free+1) = c.tR)
    (r5 : ((c.stop+5 : ℕ) : ℤ) ∈ r) (r6 : ((c.stop+6 : ℕ) : ℤ) ∈ r)
    (r9 : ((c.stop+9 : ℕ) : ℤ) ∈ r) (r10 : ((c.stop+10 : ℕ) : ℤ) ∈ r)
    (r12 : ((c.stop+12 : ℕ) : ℤ) ∈ r) (rL : (c.free : ℤ) ∈ r) (rR : ((c.free+1 : ℕ) : ℤ) ∈ r)
    (hE : c.E = hi-lo) (hlohi : lo ≤ hi) (hM : c.M = Nat.clog 4 (c.s*c.p))
    (hcut : c.cut = selectorLowFullFoldCutoff c.M)
    (hcopF : c.cop = selectorLowChannelCardPrefix (Fintype.card (LowRunSite c.M)) (c.tL*c.tR) c.cut)
    (hE1 : 1 ≤ c.E)
    (hroom : c.frEnd ≤ lim.space) (hroomF : c.free+2 ≤ lim.space)
    (hWE : (hi : ℤ) ≤ lim.word) (hWtr : ((c.tr : ℕ) : ℤ) ≤ lim.word)
    (hB : ((4^c.M+4 : ℕ) : ℤ) ≤ lim.word) (hB2 : ((2*c.M : ℕ) : ℤ) ≤ lim.word)
    (hWcut : ((16049728942921248*c.M+200000000000000000 : ℕ) : ℤ) ≤ lim.word)
    (hWpow : ((2^c.sites : ℕ) : ℤ) ≤ lim.word) (hWcop : ((c.cop : ℕ) : ℤ) ≤ lim.word)
    (hcut2 : ((c.cut+c.cut : ℕ) : ℤ) ≤ lim.word) (hWEw : ((c.E : ℕ) : ℤ) ≤ lim.word)
    (hWc : ((c.cut+c.sites : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d (l2LayBody b) σ r (l2PreTime c+l2PostTime c) (fun σ' r' =>
      σ'.loc 0 = c.lay ∧
      (∀ z, z < c.fr ∨ c.frEnd ≤ z → σ'.mem z = σ.mem z) ∧
      (∀ j < c.jobs, σ'.mem (c.lengths+j) = (c.cut : ℤ)-l2CardOf c (j%c.cop)) ∧
      (∀ i < c.R, σ'.mem (c.ragged+i) = 0) ∧
      Seg σ'.mem c.hdr (oracleLightLowWorkspaceHeader c.E c.cop c.cut c.sites c.tr c.ragged c.lengths) ∧
      Seg σ'.mem c.lay (l2LayRecVals c) ∧
      oracleLightDenseSpan r' c.lengths c.jobs ∧ oracleLightDenseSpan r' c.ragged c.R ∧
      oracleLightDenseSpan r' c.hdr 7 ∧ oracleLightDenseSpan r' c.lay 11 ∧ r ⊆ r') := by
  have hcop : c.cop = selectorLowChannelCardPrefix c.sites c.tr c.cut := by
    rw [hcopF,lowRunSite_card]
  have hcutle : c.cut ≤ c.sites+1 := by
    have := selectorLowFullFoldCutoff_le c.M
    simp only [L2Cfg.sites]; omega
  unfold l2LayBody
  refine IEnds.seq (l2PreTime c) (l2LayPre_iends hb1 hb4 std (by omega) c lo hi h1 h2 hs hp hlo hhi
    hfree hL hR r5 r6 r9 r10 r12 rL rR hE hlohi hM hcut hcop hroom hroomF hWE hWtr hB hB2 hWcut
    hWpow hWcop hcut2) ?_ (by omega)
  rintro σ₁ r₁ ⟨R1,o1,u1⟩
  refine (l2LayPost_iends hb3 hb4 hb5 hb6 std hDepth c R1 hcopF hcutle hE1 hroom hWpow hWtr hWEw
    hWc).mono (by omega) ?_
  rintro σ₂ r₂ ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11⟩
  refine ⟨a1,fun z hz => ?_,a3,a4,a5,a6,a7,a8,a9,a10,u1.trans a11⟩
  rw [a2 z hz,o1 z (by
    unfold Outside
    simp only [L2Cfg.frEnd,L2Cfg.lay,L2Cfg.hdr,L2Cfg.ragged,L2Cfg.lengths] at hz ⊢; omega)]

end Body

/-! ## Arithmetic of the sizes -/

theorem l2_cells_arith {n M cut tr chan cop u E jobs R : ℕ} (hn : 1 ≤ n) (hM : M ≤ 2*n)
    (hcut : cut ≤ M+1) (htr : tr ≤ 2*n) (hchan : chan ≤ 2*n) (hcop : cop = chan*tr)
    (hu : u ≤ n*n*n) (hE : E ≤ u*(22*M+3)) (hjobs : jobs = E*cop) (hR : R = (cut+cut)*jobs) :
    (2*M+2)+jobs+R+18+R+12*E+cop+cut+2*M+2 ≤ 2^16*(n+1)^8 := by
  set m := n+1 with hm
  have hm1 : 1 ≤ m := by omega
  have hp : ∀ i j, i ≤ j → m^i ≤ m^j := fun i j h => Nat.pow_le_pow_right hm1 h
  have hcopB : cop ≤ 4*m^2 := by
    rw [hcop]
    calc chan*tr ≤ (2*m)*(2*m) := Nat.mul_le_mul (by omega) (by omega)
      _ = 4*m^2 := by ring
  have huB : u ≤ m^3 := by
    calc u ≤ n*n*n := hu
      _ ≤ m*m*m := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
      _ = m^3 := by ring
  have hEB : E ≤ 47*m^4 := by
    calc E ≤ m^3*(47*m) := hE.trans (Nat.mul_le_mul huB (by omega))
      _ = 47*m^4 := by ring
  have hjB : jobs ≤ 188*m^6 := by
    rw [hjobs]
    calc E*cop ≤ (47*m^4)*(4*m^2) := Nat.mul_le_mul hEB hcopB
      _ = 188*m^6 := by ring
  have hRB : R ≤ 1128*m^7 := by
    rw [hR]
    calc (cut+cut)*jobs ≤ (6*m)*(188*m^6) := Nat.mul_le_mul (by omega) hjB
      _ = 1128*m^7 := by ring
  have h1 : m ≤ m^7 := by simpa using hp 1 7 (by norm_num)
  have h2 : m^2 ≤ m^7 := hp 2 7 (by norm_num)
  have h4 : m^4 ≤ m^7 := hp 4 7 (by norm_num)
  have h6 : m^6 ≤ m^7 := hp 6 7 (by norm_num)
  have h0 : 1 ≤ m^7 := Nat.one_le_pow _ _ hm1
  have h78 : 2^16*m^7 ≤ 2^16*m^8 := Nat.mul_le_mul_left _ (hp 7 8 (by norm_num))
  omega

/-! ## The stage -/

/-- Need of B1: `2¹⁶·(n+1)⁸` cells, depth 2. -/
def l2LayNeed (pars : List ℕ) : Need := ⟨0,2^16*(parN pars+1)^8,2⟩

theorem l2LayNeed_poly : PolyNeedN l2LayNeed := by
  refine ⟨16,8,fun pars => ⟨Nat.zero_le _,?_,?_⟩⟩
  · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (oracleParam_le_prod pars 0) 8)
  · have : 1 ≤ (pars.map (·+1)).prod := le_trans (by omega) (oracleParam_le_prod pars 0)
    have h1 : 1 ≤ (pars.map (·+1)).prod^8 := Nat.one_le_pow _ _ this
    show 2 ≤ 2^16*_
    have : 2 ≤ 2^16 := by norm_num
    nlinarith

/-- Clock of B1 off the regular set. -/
def l2LayG (pairC : ℕ) (pars : List ℕ) : ℕ := 4000*((pairC+1)*l2LayEnv 4 pars)+4000

theorem l2Lay_word_le {x : OracleInst} {lim : Limits} (hn : 1 ≤ x.n)
    (hW : ((2*x.n : ℕ) : ℤ)^132 ≤ lim.word) (v : ℕ) (hv : v ≤ 2^100*(2*x.n)^2) :
    (v : ℤ) ≤ lim.word := by
  have h2n : 2 ≤ 2*x.n := by omega
  have hb : 2^100*(2*x.n)^2 ≤ (2*x.n)^132 := by
    calc 2^100*(2*x.n)^2 ≤ (2*x.n)^130*(2*x.n)^2 :=
          Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left h2n 100).trans
            (Nat.pow_le_pow_right (by omega) (by norm_num)))
      _ = (2*x.n)^132 := by rw [← pow_add]
  have : ((v : ℕ) : ℤ) ≤ (((2*x.n)^132 : ℕ) : ℤ) := by exact_mod_cast hv.trans hb
  push_cast at this hW ⊢
  linarith

set_option maxHeartbeats 8000000 in
theorem l2Lay_main (ps : PlanStage) : Nonempty (L2Stage (l2Start ps) (L2Laid ps)) := by
  obtain ⟨Cenv,Nenv,hEnv⟩ := l2LayEnv_le 4
  refine ⟨{
    lib := l2LayLib
    entry := 0
    K := 4000*((ps.pairC+1)*Cenv)+4000
    N := Nenv
    g := l2LayG ps.pairC
    need := l2LayNeed
    need_poly := l2LayNeed_poly
    spec := ?_ }⟩
  intro base P hInst lim d x _ hp hn source plan gh mem live r fr hPre hOk
  obtain ⟨hb0,hb1,hb3,hb4,hb5,hb6⟩ := l2LayLib_get hInst
  obtain ⟨rfl,rfl,hIn,hCtx,hCtxL⟩ := hPre
  have hIn' := hIn
  obtain ⟨hI,hPS,hGood,hFree⟩ := hIn'
  obtain ⟨lp,rp,rc,rgp,hseg,-,-,-,-,p6,p7,p8,p9,hsp⟩ := hPS
  obtain ⟨-,hs1,hsn,hp1⟩ := hI.pre
  have hpn : x.p ≤ x.n := hI.guard.1.1.1
  have hFit := hI.guard.2
  have hn1 : 1 ≤ x.n := hn
  obtain ⟨-,-,-,h4Mx,-,-,-,-⟩ := pcLayout_size x hp hn hs1 hFit
  have hWord : ((2*x.n : ℕ) : ℤ)^132 ≤ lim.word := by push_cast; exact hI.word
  have hWB := l2Lay_word_le hn1 hWord
  have hSW : (lim.space : ℤ) ≤ lim.word := hI.space
  have h2n : 2*x.n ≤ (2*x.n)^2 := by nlinarith
  have hWB1 : ∀ v, v ≤ 1237940039285380274899124224*(2*x.n) → (v : ℤ) ≤ lim.word := by
    intro v hv
    refine hWB v (hv.trans ?_)
    calc 1237940039285380274899124224*(2*x.n) ≤ 2^100*(2*x.n) :=
          Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ 2^100*(2*x.n)^2 := Nat.mul_le_mul_left _ h2n
  have hWB2 : ∀ v, v ≤ 4*x.n*x.n → (v : ℤ) ≤ lim.word := by
    intro v hv
    refine hWB v (hv.trans ?_)
    calc 4*x.n*x.n = 1*(2*x.n)^2 := by ring
      _ ≤ 2^100*(2*x.n)^2 := Nat.mul_le_mul_right _ (by norm_num)
  have std : Std lim := ⟨hSW,hWB1 100 (by omega)⟩
  have hcellsOk : gh.stop+14+2^16*(x.n+1)^8 ≤ lim.space := hOk.cells
  have hdepthOk : d+2 ≤ lim.depth := hOk.depth
  -- the configuration
  obtain ⟨c,hc⟩ : ∃ c : L2Cfg, c = ⟨gh.stop,x.s,x.p,slabWidth x hp,freeBase x hp gh.fr₀,
      plan.shiftsL.length,plan.shiftsR.length,mid x hp,selectorLowFullFoldCutoff (mid x hp),
      l2Copies x hp plan⟩ := ⟨_,rfl⟩
  have cst : c.stop = gh.stop := by rw [hc]
  have cs : c.s = x.s := by rw [hc]
  have cp : c.p = x.p := by rw [hc]
  have cE : c.E = slabWidth x hp := by rw [hc]
  have cF : c.free = freeBase x hp gh.fr₀ := by rw [hc]
  have cL : c.tL = plan.shiftsL.length := by rw [hc]
  have cR : c.tR = plan.shiftsR.length := by rw [hc]
  have cM : c.M = mid x hp := by rw [hc]
  have cC : c.cut = selectorLowFullFoldCutoff c.M := by rw [hc]
  have cCF : c.cop = selectorLowChannelCardPrefix (Fintype.card (LowRunSite c.M)) (c.tL*c.tR) c.cut := by
    rw [hc]; rfl
  have cA : ∀ j, l2Active x hp plan j = c.cut-l2CardOf c (j%c.cop) := by intro j; rw [hc]; rfl
  have cJ : l2Jobs x hp plan = c.jobs := by rw [hc]; rfl
  have cCx : selectorLowFullFoldCutoff (mid x hp) = c.cut := by rw [cC,cM]
  have cSx : Fintype.card (LowRunSite (mid x hp)) = c.sites := by
    rw [lowRunSite_card]; simp only [L2Cfg.sites,cM]
  have cTx : plan.shiftsL.length*plan.shiftsR.length = c.tr := by simp only [L2Cfg.tr,cL,cR]
  have cOx : l2Copies x hp plan = c.cop := by rw [hc]
  -- size bounds
  have h4M : 4^c.M ≤ 2*x.n := by rw [cM]; exact h4Mx
  have hMle : c.M ≤ 2*x.n := (Nat.lt_pow_self (by norm_num : 1 < 4)).le.trans h4M
  have hcutM : c.cut ≤ c.M+1 := by rw [cC]; exact selectorLowFullFoldCutoff_le _
  have htr : c.tL*c.tR ≤ 2*x.n := by
    rw [cL,cR]
    calc plan.shiftsL.length*plan.shiftsR.length ≤ 2^mid x hp*2^mid x hp :=
          Nat.mul_le_mul hGood.1 hGood.2.1
      _ = 4^mid x hp := by rw [← mul_pow]; norm_num
      _ ≤ 2*x.n := h4Mx
  have h4pow : 2^(2*c.M) = 4^c.M := by rw [pow_mul]; norm_num
  have hchan : lowChannelCount c.M ≤ 2*x.n := by
    show ∑ k ∈ Finset.range (selectorLowFullFoldCutoff c.M), (2*c.M).choose k ≤ _
    calc ∑ k ∈ Finset.range (selectorLowFullFoldCutoff c.M), (2*c.M).choose k
        ≤ ∑ k ∈ Finset.range (2*c.M+1), (2*c.M).choose k :=
          Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (by rw [← cC]; omega))
      _ = 2^(2*c.M) := Nat.sum_range_choose (2*c.M)
      _ ≤ 2*x.n := by rw [h4pow]; exact h4M
  have hcopS : c.cop = selectorLowChannelCardPrefix c.sites c.tr c.cut := by
    rw [cCF,lowRunSite_card]
  have hcopEq : c.cop = lowChannelCount c.M*(c.tL*c.tR) := by
    rw [hcopS]; show _ = (∑ k ∈ Finset.range (selectorLowFullFoldCutoff c.M), (2*c.M).choose k)*_
    rw [← cC]; rfl
  have hcopB : c.cop ≤ 4*x.n*x.n := by
    rw [hcopEq]
    calc lowChannelCount c.M*(c.tL*c.tR) ≤ (2*x.n)*(2*x.n) := Nat.mul_le_mul hchan htr
      _ = 4*x.n*x.n := by ring
  obtain ⟨u,hu⟩ : ∃ u, u = l2Req (foldedScratchOracleTask.pars x) := ⟨_,rfl⟩
  have huEq : u = (x.n+x.s-1)/x.s*(x.n*x.n) := by rw [hu]; rfl
  have hns : x.n+x.s-1 ≤ x.s*x.n := by
    obtain ⟨a,ha⟩ : ∃ a, x.s = a+1 := ⟨x.s-1,by omega⟩
    obtain ⟨e,he⟩ : ∃ e, x.n = e+1 := ⟨x.n-1,by omega⟩
    rw [ha,he]; ring_nf; omega
  have hun : (x.n+x.s-1)/x.s ≤ x.n := Nat.div_le_of_le_mul hns
  have hu1' : 1 ≤ (x.n+x.s-1)/x.s := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have huB : u ≤ x.n*x.n*x.n := by
    rw [huEq]
    calc (x.n+x.s-1)/x.s*(x.n*x.n) ≤ x.n*(x.n*x.n) := Nat.mul_le_mul_right _ hun
      _ = _ := by ring
  have hu1 : 1 ≤ u := by
    rw [huEq]; exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega)
      (Nat.mul_ne_zero (by omega) (by omega)))
  have hEeq : c.E = u*(2*(c.M+(⌈(10107/1000 : ℝ)*((c.M : ℕ) : ℝ)⌉₊-c.M))+1) := by
    rw [hu,hc]; rfl
  have hout := outer_le c.M
  have hEle : c.E ≤ u*(22*c.M+3) := by
    rw [hEeq]; exact Nat.mul_le_mul_left _ (by omega)
  have hE1 : 1 ≤ c.E := by
    rw [hEeq]; exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hcells := l2_cells_arith (n := x.n) (M := c.M) (cut := c.cut) (tr := c.tL*c.tR)
    (chan := lowChannelCount c.M) (cop := c.cop) (u := u) (E := c.E) (jobs := c.jobs) (R := c.R)
    hn1 hMle hcutM htr hchan hcopEq huB hEle rfl rfl
  have hroom : c.frEnd ≤ lim.space := by
    have h := hcells
    simp only [L2Cfg.frEnd,L2Cfg.lay,L2Cfg.hdr,L2Cfg.ragged,L2Cfg.lengths,L2Cfg.fr,L2Cfg.sites,
      L2Cfg.R,L2Cfg.jobs] at h ⊢
    omega
  -- the context words
  have ctxv : ∀ i (hi : i < 14), mem (gh.stop+i) = (passContext x hp gh.fr₀ gh.stop)[i]'(by
      simpa [passContext,slabArgVals,foldedScratchOracleTask] using hi) := fun i hi => hCtx i _
  have e5 : mem (c.stop+5) = c.s := by
    rw [cst,cs]; simpa [passContext,slabArgVals,foldedScratchOracleTask] using ctxv 5 (by norm_num)
  have e6 : mem (c.stop+6) = c.p := by
    rw [cst,cp]; simpa [passContext,slabArgVals,foldedScratchOracleTask] using ctxv 6 (by norm_num)
  have e9 : mem (c.stop+9) = loBase x gh.fr₀ := by
    rw [cst]; simpa [passContext,slabArgVals,foldedScratchOracleTask] using ctxv 9 (by norm_num)
  have e10 : mem (c.stop+10) = hiBase x hp gh.fr₀ := by
    rw [cst]; simpa [passContext,slabArgVals,foldedScratchOracleTask] using ctxv 10 (by norm_num)
  have e12 : mem (c.stop+12) = c.free := by
    rw [cst,cF]; simpa [passContext,slabArgVals,foldedScratchOracleTask] using ctxv 12 (by norm_num)
  have eL : mem c.free = c.tL := by
    rw [cF,cL]; simpa using hseg 0 (by simp)
  have eR : mem (c.free+1) = c.tR := by
    rw [cF,cR]; simpa using hseg 1 (by simp)
  have lv (i : ℕ) (hi : i < 14) : ((c.stop+i : ℕ) : ℤ) ∈ live := by
    have := hCtxL i (by omega) (by exact_mod_cast hi)
    rw [cst]; push_cast; exact this
  have lvF (i : ℕ) (hi : i < 2) : ((c.free+i : ℕ) : ℤ) ∈ live := by
    have := hsp i (by omega) (by
      have : freeBase x hp gh.fr₀+6 ≤ gh.stop := by omega
      exact_mod_cast (show i < gh.stop-freeBase x hp gh.fr₀ by omega))
    rw [cF]; push_cast; exact this
  obtain ⟨hL1,hL2,hL3⟩ := h1_layout x hp gh.fr₀
  -- word bounds
  have hWE : ((hiBase x hp gh.fr₀ : ℕ) : ℤ) ≤ lim.word := by
    have : ((hiBase x hp gh.fr₀ : ℕ) : ℤ) ≤ lim.space := by
      exact_mod_cast (show hiBase x hp gh.fr₀ ≤ lim.space by omega)
    omega
  have hWEw : ((c.E : ℕ) : ℤ) ≤ lim.word := by
    have : ((c.E : ℕ) : ℤ) ≤ lim.space := by
      exact_mod_cast (show c.E ≤ lim.space by rw [cE]; omega)
    omega
  have hfr : (⟨frame [0,(gh.stop : ℤ),((gh.stop+14 : ℕ) : ℤ)],mem⟩ : State).loc 1 = c.stop := by
    rw [cst]; simp [frame]
  have hfr2 : (⟨frame [0,(gh.stop : ℤ),((gh.stop+14 : ℕ) : ℤ)],mem⟩ : State).loc 2 = c.fr := by
    simp only [L2Cfg.fr]; rw [cst]; simp [frame]
  -- run
  have hRun := l2LayBody_iends (P := P) (d := d) (σ := ⟨frame [0,(gh.stop : ℤ),((gh.stop+14 : ℕ) : ℤ)],mem⟩)
    (r := live) hb1 hb3 hb4 hb5 hb6 std (by omega) c (loBase x gh.fr₀) (hiBase x hp gh.fr₀)
    hfr hfr2 e5 e6 e9 e10 e12 eL eR (lv 5 (by norm_num)) (lv 6 (by norm_num))
    (lv 9 (by norm_num)) (lv 10 (by norm_num)) (lv 12 (by norm_num)) (lvF 0 (by norm_num))
    (lvF 1 (by norm_num)) (by rw [cE]; omega) (by omega) (by rw [cM,cs,cp]; rfl) cC cCF hE1 hroom
    (by rw [cF]; omega) hWE (hWB1 _ (by simp only [L2Cfg.tr]; omega))
    (hWB1 _ (by omega)) (hWB1 _ (by omega)) (hWB1 _ (by omega))
    (hWB1 _ (by simp only [L2Cfg.sites]; rw [h4pow]; omega))
    (hWB2 _ hcopB) (hWB1 _ (by omega)) hWEw (hWB1 _ (by simp only [L2Cfg.sites]; omega))
  obtain ⟨out,t,live',hExec,ht,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11⟩ := hRun
  -- the clock
  have hpre : l2PreTime c = (12*c.M+80)+((16*c.cut+20)+((c.cut*(30*(c.sites+1)^2+20)+20)+40)) := rfl
  have hemit : selectorArenaEmitTime (v 19) l2LayRecExprs = 57 := by
    simp [selectorArenaEmitTime,l2LayRecExprs,Expr.cost]
  have hpost : l2PostTime c = (7+(c.cut*(30*(c.sites+1)^2+13*c.cop+130)+25))+((c.cop*20+10)+
      (((c.jobs-c.cop)*22+10)+((5+(13*c.R+6))+(47+(57+2))))) := by
    unfold l2PostTime selectorLowChannelCardinalityTime fillTime
    rw [← hcopS,hemit]
  have hLg : l2Lg (foldedScratchOracleTask.pars x) = Nat.log 2 x.n+c.M+1 := by rw [cM]; rfl
  have hpairs := hGood.2.2.1
  rw [← cL,← cR] at hpairs
  have hLsq : (Nat.log 2 x.n+1)^2 ≤ (Nat.log 2 x.n+c.M+1)^2 := Nat.pow_le_pow_left (by omega) 2
  have hT := l2_time_arith (L := l2Lg (foldedScratchOracleTask.pars x)) (M := c.M) (cut := c.cut)
    (sites := c.sites) (tr := c.tr) (cop := c.cop) (E := c.E) (jobs := c.jobs) (R := c.R) (u := u)
    (chan := lowChannelCount c.M) (pc := ps.pairC) (by rw [hLg]; omega) hcutM rfl
    (by rw [hLg]; exact hpairs.trans (Nat.mul_le_mul_left _ hLsq)) hcopEq
    (by
      rw [hLg]
      calc c.E ≤ u*(22*c.M+3) := hEle
        _ ≤ u*(25*(Nat.log 2 x.n+c.M+1)) := Nat.mul_le_mul_left _ (by omega)
        _ = 25*u*(Nat.log 2 x.n+c.M+1) := by ring)
    rfl rfl (lowChannelCount_pos _) hpre hpost
  have hG : 4000*((ps.pairC+1)*((u+1)*(l2Lg (foldedScratchOracleTask.pars x)^4*lowChannelCount c.M)))+4000 =
      l2LayG ps.pairC (foldedScratchOracleTask.pars x) := by
    rw [hu,cM]; rfl
  have htime : t ≤ l2LayG ps.pairC (foldedScratchOracleTask.pars x) := by omega
  refine ⟨_,hb0,out,t,live',c.lay,c.frEnd,?_,hExec,a1,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold h2Clock
    by_cases hreg : h2Regular Nenv (foldedScratchOracleTask.pars x)
    · rw [if_pos hreg]
      have hb := hEnv _ hreg
      set e := h2Env (foldedScratchOracleTask.pars x)
      have : l2LayG ps.pairC (foldedScratchOracleTask.pars x) ≤
          (4000*((ps.pairC+1)*Cenv)+4000)*(e+1) := by
        unfold l2LayG
        have h1 : (ps.pairC+1)*l2LayEnv 4 (foldedScratchOracleTask.pars x) ≤
            (ps.pairC+1)*(Cenv*(e+1)) := Nat.mul_le_mul_left _ hb
        have h2 : (4000*((ps.pairC+1)*Cenv)+4000)*(e+1) =
            4000*((ps.pairC+1)*(Cenv*(e+1)))+4000*(e+1) := by ring
        omega
      omega
    · rw [if_neg hreg]; omega
  · simp only [L2Cfg.lay,L2Cfg.hdr,L2Cfg.ragged,L2Cfg.lengths,L2Cfg.fr]; omega
  · simp only [L2Cfg.frEnd]; omega
  · have h := hcells
    simp only [L2Cfg.frEnd,L2Cfg.lay,L2Cfg.hdr,L2Cfg.ragged,L2Cfg.lengths,L2Cfg.fr,L2Cfg.sites,
      L2Cfg.R,L2Cfg.jobs] at h ⊢
    change _ ≤ gh.stop+14+2^16*(x.n+1)^8
    omega
  · simpa [l2LayRecVals] using a6 0 (by simp [l2LayRecVals])
  · simpa using a10 0 le_rfl (by norm_num)
  · intro z hz
    exact a2 z (Or.inl (by simp only [L2Cfg.fr]; omega))
  -- the layout facts
  have hPk : l2Packed x hp plan ≤ c.R := by
    unfold l2Packed selectorLowRaggedPrefix
    rw [cJ]
    calc 2*∑ j ∈ Finset.range c.jobs, l2Active x hp plan j ≤ 2*∑ j ∈ Finset.range c.jobs, c.cut := by
          gcongr with j
          rw [cA]; exact Nat.sub_le _ _
      _ = c.R := by simp only [Finset.sum_const,Finset.card_range,smul_eq_mul,L2Cfg.R]; ring
  have hrec (i : ℕ) (hi : i < 11) : out.mem (c.lay+i) = (l2LayRecVals c)[i]'(by
      simpa [l2LayRecVals] using hi) := a6 i _
  have hkeep (z : ℕ) (hz : z < c.fr) : out.mem z = mem z := a2 z (Or.inl hz)
  have sp {a n : ℤ} (h : oracleLightDenseSpan live a n) : oracleLightDenseSpan live' a n :=
    fun i h1 h2 => a11 (h i h1 h2)
  refine ⟨⟨h1_stageInput_transport hIn (fun z hz _ => hkeep z (by simp only [L2Cfg.fr]; omega)) a11,
    fun i hi => ?_,sp hCtxL,by simp only [L2Cfg.lay,L2Cfg.hdr,L2Cfg.ragged,L2Cfg.lengths,L2Cfg.fr]; omega,
    a10,c.hdr,c.ragged,c.lengths,?_,?_,?_,?_,?_,?_,?_,?_,fun i hi => a4 i (by omega),?_⟩,
    by simp only [L2Cfg.frEnd]; omega⟩
  · have : i < 14 := by simpa [passContext,slabArgVals,foldedScratchOracleTask] using hi
    rw [hkeep _ (by simp only [L2Cfg.fr]; omega)]
    exact hCtx i hi
  · simpa [l2LayRecVals] using hrec 1 (by norm_num)
  · simpa [l2LayRecVals] using hrec 2 (by norm_num)
  · simpa [l2LayRecVals] using hrec 9 (by norm_num)
  · rw [← cst]; simpa [l2LayRecVals] using hrec 10 (by norm_num)
  · simp only [L2Cfg.hdr,L2Cfg.ragged,L2Cfg.lengths,L2Cfg.fr]; omega
  · simp only [L2Cfg.ragged,L2Cfg.lengths,L2Cfg.fr]; omega
  · simp only [L2Cfg.lengths,L2Cfg.fr]; omega
  · simp only [L2Cfg.lay,L2Cfg.hdr]; omega
  · dsimp only [L2BLayout]
    rw [cCx,cSx,cTx,cOx,← cE,cJ]
    have hbank : c.E*(c.cop*(2*c.cut)) = c.R := by simp only [L2Cfg.R,L2Cfg.jobs]; ring
    rw [hbank]
    have hR := hroom
    have h := hcells
    simp only [L2Cfg.frEnd,L2Cfg.lay,L2Cfg.hdr,L2Cfg.ragged,L2Cfg.lengths,L2Cfg.fr,L2Cfg.sites,
      L2Cfg.R,L2Cfg.jobs] at hR h
    refine ⟨?_,?_,?_,Or.inl ?_,Or.inl ?_,a5,a9,fun i h1 h2 => a8 i h1 (lt_of_lt_of_le h2 (by exact_mod_cast hPk)),
      a7,fun j hj => ?_,?_,?_,Or.inl ?_,Or.inr ?_⟩
    all_goals try (simp only [L2Cfg.frEnd,L2Cfg.lay,L2Cfg.hdr,L2Cfg.ragged,L2Cfg.lengths,L2Cfg.fr,
      L2Cfg.sites,L2Cfg.R,L2Cfg.jobs] at hPk ⊢; omega)
    have hcop0 : 0 < c.cop := by
      rcases Nat.eq_zero_or_pos c.cop with h0|h0
      · simp only [L2Cfg.jobs,h0,Nat.mul_zero] at hj; omega
      · exact h0
    have hlt := l2CardOf_lt c (j%c.cop) (by rw [← cCF]; exact Nat.mod_lt _ hcop0)
    rw [a3 j hj,cA j]
    push_cast [hlt.le]
    ring

/-- Part 2: the layout stage. -/
theorem frontierL2Bd_lay_done : stub_pi% @APSPResearch.Frontier.frontierL2Bd_lay.stmt := l2Lay_main

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F1b `dict`: sub-skeleton (formats and specifications)

F1b is the legacy seeded capped dictionary, relocated: seed, sweep, then a copy of the last arena
layer to `dst`. Each of the two legacy halves is a relocatable sub-part. Its prover chooses the
library (legacy bodies, all parametric, plus a short ABI adapter). The adapter reads `S`,
`count` and `offT` from `r₀`, builds its tables in the fixed header and calls the legacy entry.
The top body `h2q3k1bBody` is fixed here.

| sub-part | ABI | spec | legacy |
|---|---|---|---|
| K1b-b `sweep` | `[r₀, side, w]` | `H2Q3K1bSweepSpec` | `selectorHighPreparedDictionarySchedule_meets`, `oracleLightHighSeededCappedDictionary_initialized` (its sweep half) |

**Workspace** `[w, w+h2Q3KColWs D)`. The header `[w, h2q3k1bArena w S)` (`16·(S+8)²` cells) holds
the sub-parts' small tables: place tables, powers, tapes, keys, the limit tables (`2·S²`) and
the context pair. Each sub-part lays out its own header, and both may reuse it. The arena
`[arena, arena+count·(S+1))` follows. Above it, `[arena+count·(S+1), w+ColWs)` is free scratch:
the sweep's rows, marks, maps and expanded (`12·count`), the seed's records, digits and map
(`(S+8)·12^L ≤ (S+8)·count`, `selectorHighDictionaryRawRows_le_cappedCount`), and the reader
scratch `h2Q3KReadWs L`. All of it fits in `64(count+1)(S+8)²`.

**Reader interface.** The seed calls the reader at `A.oper` once per raw row (`12^L ≤ count`).
The legacy seed lemmas take the reader in `Meets` form plus a per-`Exec` initialized form. The
per-`Exec` form asks for initialization on **every** memory, but `H2Q3KOperOK` only gives a
run on memories that agree with the context below `top`. So the scatter loop of the seed
(`selectorHighDictionarySeedScatterBody` / `walshWeightedReadJobBody`) is re-proved in `IEnds`
form, threading `H2Q3KOperOK` (the hint `h2Q3K1b_seed_scatter` in the plan). The reader-free legacy
procedures (raw rows, records, map, sweep) go through `IMeets.of_meets` (legacy `_meets` with
legacy `_initialized`).

**Frames.** Both sub-specs frame everything outside the workspace. A sub-part proves this with
`h2Q3K_imeets_restrict` (restricted to `w+ColWs`) for its reader-free calls and with the reader's
scratch bound (`H2Q3KOperOK`, now framed above as well) for the reader calls.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The sub-part addresses of F1b (`oper` is the reader of F1a). -/
structure H2Q3K1bAddr where
  seed : ℕ
  sweep : ℕ
  oper : ℕ

/-- The arena of the dictionary workspace at `w` (after a header of `16·(S+8)²` cells). -/
def h2q3k1bArena (w S : ℕ) : ℕ := w+16*(S+8)^2

/-- The raw operand of side `right` (the legacy `raw`). -/
def h2q3k1bRaw {L : ℕ} (right : Bool) (operand : WalshOperandWords L → ℤ) :
    ((i : Fin (L+L)) → Fin (selectorHighDictionaryRawRadix (selectorHighDictionaryHalfNormal L (!right) i))) →
      ℤ :=
  operand ∘ selectorHighDictionaryPhysicalRawWord right

open Classical in
/-- The transported ranking (over `Fin sites`). -/
def h2q3k1bRank {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp)
    (e : D.I ≃ Fin (h2QSites x hp)) :
    {base // AlignedBaseWithinCaps (h2Q3KTSites D e) D.cap base} ≃ Fin (h2Q3KTCount D e) :=
  alignedCappedBaseOffsetRank (h2Q3KTSites D e) D.cap (alignedBlockOffsets _) rfl

/-- (K1b-a) The seed at `A.seed`: arena layer `0` holds the stage-`0` values of the raw operand
over the transported sites; nothing outside the workspace changes. -/
def H2Q3K1bSeedSpec (Q : H2MDictReq) (ps : PlanStage) (c : ℕ) (A : H2Q3K1bAddr) (P : Program) :
    Prop :=
  ∀ (lim : Limits) (d : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (mem : ℕ → ℤ) (live : Set ℤ) (o : H2Q3KObj x hp) (right : Bool)
    (operand : WalshOperandWords (mid x hp+outer x hp) → ℤ) (B : ℕ) (oc ctx fuel w : ℕ)
    (run : ℤ), o.Rec Q ps lim hn source plan b hb mem live → Std lim → d+20 ≤ lim.depth →
    Seg mem oc [(ctx : ℤ),run] → oracleLightDenseSpan live oc 2 → o.fr₀ ≤ oc →
    H2Q3KOperOK lim P A.oper (mid x hp+outer x hp) right run ctx (oc+h2Q3KColWs o.D) fuel operand
      mem live →
    |run| ≤ lim.word → (ctx : ℤ) ≤ lim.word →
    (∀ u, |operand u| ≤ B) → (((B+1)*16^(h2QSites x hp+1) : ℕ) : ℤ) ≤ lim.word →
    oc+h2Q3KColWs o.D ≤ w → w+h2Q3KColWs o.D ≤ lim.space → ((h2Q3KW x : ℕ) : ℤ) ≤ lim.word →
    IMeets lim P A.seed d [(o.r₀ : ℤ),(oc : ℤ),(if right then 1 else 0),(w : ℤ)] mem live
      (c*((o.D.count+1)*((h2QSites x hp+1)^4+fuel)))
      (fun _ μ' r' => (∀ y, (y < w ∨ w+h2Q3KColWs o.D ≤ y) → μ' y = mem y) ∧ live ⊆ r' ∧
        oracleLightDenseSpan r' (h2q3k1bArena w (h2QSites x hp)) (h2Q3KTCount o.D o.e) ∧
        ∀ j : Fin (h2Q3KTCount o.D o.e), μ' (h2q3k1bArena w (h2QSites x hp)+j.val) =
          selectorHighDictionaryStageValue (h2Q3KTSites o.D o.e) o.D.cap
            (selectorHighDictionaryHalfNormal (mid x hp+outer x hp) (!right))
            (h2q3k1bRaw right operand) 0 ((h2q3k1bRank o.D o.e).symm j))

/-- (K1b-b) The sweep at `A.sweep`: from the stage-`0` arena layer to the canonical values in
layer `S`. It reads only the static tables (below `fr₀`, through `r₀`) and the arena. -/
def H2Q3K1bSweepSpec (Q : H2MDictReq) (ps : PlanStage) (c : ℕ) (A : H2Q3K1bAddr) (P : Program) :
    Prop :=
  ∀ (lim : Limits) (d : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (mem₀ mem : ℕ → ℤ) (live₀ live : Set ℤ) (o : H2Q3KObj x hp) (right : Bool)
    (operand : WalshOperandWords (mid x hp+outer x hp) → ℤ) (B w : ℕ),
    o.Rec Q ps lim hn source plan b hb mem₀ live₀ → Std lim → d+20 ≤ lim.depth →
    (∀ u, |operand u| ≤ B) → (((B+1)*16^(h2QSites x hp+1) : ℕ) : ℤ) ≤ lim.word →
    o.fr₀ ≤ w → w+h2Q3KColWs o.D ≤ lim.space → ((h2Q3KW x : ℕ) : ℤ) ≤ lim.word →
    (∀ y < w, mem y = mem₀ y) → live₀ ⊆ live →
    oracleLightDenseSpan live (h2q3k1bArena w (h2QSites x hp)) (h2Q3KTCount o.D o.e) →
    (∀ j : Fin (h2Q3KTCount o.D o.e), mem (h2q3k1bArena w (h2QSites x hp)+j.val) =
      selectorHighDictionaryStageValue (h2Q3KTSites o.D o.e) o.D.cap
        (selectorHighDictionaryHalfNormal (mid x hp+outer x hp) (!right))
        (h2q3k1bRaw right operand) 0 ((h2q3k1bRank o.D o.e).symm j)) →
    IMeets lim P A.sweep d [(o.r₀ : ℤ),(if right then 1 else 0),(w : ℤ)] mem live
      (c*((o.D.count+1)*(h2QSites x hp+1)^4))
      (fun _ μ' r' => (∀ y, (y < w ∨ w+h2Q3KColWs o.D ≤ y) → μ' y = mem y) ∧ live ⊆ r' ∧
        oracleLightDenseSpan r'
          (h2q3k1bArena w (h2QSites x hp)+h2Q3KTCount o.D o.e*h2QSites x hp) (h2Q3KTCount o.D o.e) ∧
        ∀ j : Fin (h2Q3KTCount o.D o.e),
          μ' (h2q3k1bArena w (h2QSites x hp)+h2Q3KTCount o.D o.e*h2QSites x hp+j.val) =
            selectorHighDictionaryCanonicalValue
              (selectorHighDictionaryHalfNormal (mid x hp+outer x hp) (!right))
              (h2q3k1bRaw right operand) Finset.univ ((h2q3k1bRank o.D o.e).symm j).val)

/-- The F1b top body (locals `0 r₀, 1 oc, 2 side, 3 dst, 4 w`): seed, sweep, then
`dst+j := arena[count·S+j]` for `j < count`. -/
def h2q3k1bBody (pSeed pSweep : ℕ) : Stmt :=
  .call pSeed [v 0, v 1, v 2, v 4] 5 ;;
  .call pSweep [v 0, v 2, v 4] 5 ;;
  .set 5 (M (v 0 +' k 1)) ;; .set 5 (M (v 5 +' k 2)) ;; .set 5 (M (v 5 +' k 0)) ;;
  .set 6 (M (v 0 +' k 6)) ;;
  .set 7 ((v 4 +' (k 16 *' ((v 5 +' k 8) *' (v 5 +' k 8)))) +' (v 6 *' v 5)) ;;
  .for 8 (v 6) (.store (v 3 +' v 8) (M (v 7 +' v 8))) ;;
  .set 0 (k 0)

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
|---|---|---|---|
Split it: (a1) reader-free legacy procedures by `IMeets.of_meets`; (a2) the scatter/read loop in `IEnds` form with `H2Q3KOperOK`. Use `backing = [(0, w)]` for the lower frame. |
| `h2Q3K1b_top` | M | `h2q3k1c*`, `selectorHighDictionaryPhysicalRankedOutput` | two calls and one copy loop. Values: `h2q3k1b_dictVal` (proved below), `h2Q3KT_count`, `h2Q3KT_leaf`. Clock: `12^L ≤ count`. |

`h2Q3K_k1b_dict_of_parts : type_of% @h2Q3K_k1b_dict` is proved here.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

set_option linter.unusedVariables false in
/-- (K1b-a, L) The seed sub-part. -/
def h2Q3K1b_seed.stmt (Q : H2MDictReq) (ps : PlanStage) (_ : ∃ c : ℕ,
    Nonempty (H2Q3KSub H2Q3K1bAddr 1 (fun A _ => A.seed) (fun _ _ => True)
      (H2Q3K1bSeedSpec Q ps c))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (K1b-b, M) The sweep sub-part. -/
def h2Q3K1b_sweep.stmt (Q : H2MDictReq) (ps : PlanStage) (_ : ∃ c : ℕ,
    Nonempty (H2Q3KSub H2Q3K1bAddr 1 (fun A _ => A.sweep) (fun _ _ => True)
      (H2Q3K1bSweepSpec Q ps c))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (K1b-c, M) The top body meets the dictionary specification. -/
def h2Q3K1b_top.stmt (Q : H2MDictReq) (ps : PlanStage) (cs cw : ℕ) (_ : ∃ c : ℕ,
    ∀ (A : H2Q3KAddr) (A1 : H2Q3K1bAddr) (P : Program), A1.oper = A.oper →
    P[A.dict]? = some (h2q3k1bBody A1.seed A1.sweep) →
    H2Q3K1bSeedSpec Q ps cs A1 P → H2Q3K1bSweepSpec Q ps cw A1 P → H2Q3KDictSpec Q ps c A P) :
    Prop := True

/-! ## Proved pieces -/

/-- The dictionary value at a leaf over `D.I` is the value over `Fin sites`
(`e ∘ position = finSumFinEquiv`). -/
theorem h2q3k1b_dictVal {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp)
    (e : D.I ≃ Fin (h2QSites x hp)) (hpos : ∀ i, e (D.position i) = finSumFinEquiv i)
    (right : Bool) (operand : WalshOperandWords (mid x hp+outer x hp) → ℤ)
    (w : Fin (h2QSites x hp) → Option (Bool × Bool)) :
    h2Q3KDictVal D right operand (w ∘ e) = h2Q3KTDictVal right operand w := by
  have h : (w ∘ e) ∘ D.position = w ∘ finSumFinEquiv := by
    funext i; simp [Function.comp, hpos i]
  unfold h2Q3KDictVal h2Q3KTDictVal
  rw [h]
  cases right <;> rfl

def h2q3k1bPart (Q : H2MDictReq) (ps : PlanStage) (cs cw c : ℕ)
    (sS : H2Q3KSub H2Q3K1bAddr 1 (fun A _ => A.seed) (fun _ _ => True) (H2Q3K1bSeedSpec Q ps cs))
    (sW : H2Q3KSub H2Q3K1bAddr 1 (fun A _ => A.sweep) (fun _ _ => True)
      (H2Q3K1bSweepSpec Q ps cw))
    (hTop : ∀ (A : H2Q3KAddr) (A1 : H2Q3K1bAddr) (P : Program), A1.oper = A.oper →
      P[A.dict]? = some (h2q3k1bBody A1.seed A1.sweep) →
      H2Q3K1bSeedSpec Q ps cs A1 P → H2Q3K1bSweepSpec Q ps cw A1 P → H2Q3KDictSpec Q ps c A P) :
    H2Q3KPart 1 (fun A _ => A.dict) (fun _ _ => True) (H2Q3KDictSpec Q ps c) :=
  let base := fun A : H2Q3KAddr => A.dict-(sS.len+sW.len)
  let A1 := fun A : H2Q3KAddr =>
    (⟨base A+sS.ent 0, base A+sS.len+sW.ent 0, A.oper⟩ : H2Q3K1bAddr)
  { lib := fun A => sS.lib (A1 A) ++ sW.lib (A1 A) ++ [h2q3k1bBody (A1 A).seed (A1 A).sweep]
    len := sS.len+sW.len+1
    hlen := fun A => by simp [sS.hlen, sW.hlen]; omega
    ent := ![sS.len+sW.len]
    spec := fun A P b hown hinst _ => by
      have hA : A.dict = b+(sS.len+sW.len) := by simpa using hown 0
      have hb : base A = b := by simp only [base]; omega
      obtain ⟨h12, h3⟩ := h2Q3K_installed_append hinst
      obtain ⟨h1, h2⟩ := h2Q3K_installed_append h12
      rw [sS.hlen] at h2
      rw [List.length_append, sS.hlen, sW.hlen] at h3
      have gS := sS.spec (A1 A) P b (fun i => by fin_cases i; simp [A1, hb]) h1 trivial
      have gW := sW.spec (A1 A) P (b+sS.len) (fun i => by fin_cases i; simp [A1, hb]) h2 trivial
      have hT : P[A.dict]? = some (h2q3k1bBody (A1 A).seed (A1 A).sweep) := by
        rw [hA]; simpa [Nat.add_assoc] using h3 0 (by simp)
      exact hTop A (A1 A) P rfl hT gS gW }


end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, vec, sort: the pure part

* the digits `l2vsDig` of a key: the raw cell words (bands, masks, run, side, slab) and
  `copy rank % sh`; two keys have the same cell iff they have the same digits (`l2vs_cell_iff`);
* the mixed-radix code of the digits is injective (`l2vs_code_iff`);
* the bounds that the directory gives (`l2vs_dir_bounds`): key words in `[0, Kmax)`,
  `m ≤ Σ #cols`, `m ≤ Kmax^13`, and `Kmax ≤ 40·bankWork` as soon as `m > 0`;
* the bucket facts of the break list of a monotone function on `[0, m)` (`l2vs_brk`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The raw word offset of digit `t` (`t < 6`: words `0 … 5`; `6, 7`: words `10, 11`). -/
def l2vsOff (t : ℕ) : ℕ := if t < 6 then t else t+4

/-- Digit `t < 8` of key `i`: the raw words, and `copy rank % sh` last. -/
def l2vsDig (sh : ℕ) (μ : ℕ → ℤ) (dk i t : ℕ) : ℕ :=
  if t < 7 then (μ (dk+15*i+l2vsOff t)).toNat else (μ (dk+15*i+11)).toNat % sh

theorem l2vs_cell_eq {sh : ℕ} {μ : ℕ → ℤ} {dk i : ℕ} (hi : ∀ t < 12, 0 ≤ μ (dk+15*i+t)) :
    l2wbvCellAt sh μ dk i = [(l2vsDig sh μ dk i 0 : ℤ),(l2vsDig sh μ dk i 1 : ℤ),
      (l2vsDig sh μ dk i 2 : ℤ),(l2vsDig sh μ dk i 3 : ℤ),(l2vsDig sh μ dk i 6 : ℤ),
      (l2vsDig sh μ dk i 4 : ℤ),(l2vsDig sh μ dk i 7 : ℤ),(l2vsDig sh μ dk i 5 : ℤ)] := by
  have d (t : ℕ) (ht : t < 7) : (l2vsDig sh μ dk i t : ℤ) = μ (dk+15*i+l2vsOff t) := by
    simp only [l2vsDig,if_pos ht]
    exact Int.toNat_of_nonneg (hi _ (by unfold l2vsOff; split_ifs <;> omega))
  have d7 : (l2vsDig sh μ dk i 7 : ℤ) = μ (dk+15*i+11) % (sh : ℤ) := by
    simp only [l2vsDig]
    rw [if_neg (by norm_num),Int.natCast_mod,Int.toNat_of_nonneg (hi 11 (by norm_num))]
  rw [d 0 (by norm_num),d 1 (by norm_num),d 2 (by norm_num),d 3 (by norm_num),d 6 (by norm_num),
    d 4 (by norm_num),d7,d 5 (by norm_num)]
  simp [l2vsOff,l2wbvCellAt]

theorem l2vs_cell_iff {sh : ℕ} {μ : ℕ → ℤ} {dk i i' : ℕ}
    (hi : ∀ t < 12, 0 ≤ μ (dk+15*i+t)) (hi' : ∀ t < 12, 0 ≤ μ (dk+15*i'+t)) :
    l2wbvCellAt sh μ dk i = l2wbvCellAt sh μ dk i' ↔
      ∀ t < 8, l2vsDig sh μ dk i t = l2vsDig sh μ dk i' t := by
  rw [l2vs_cell_eq hi,l2vs_cell_eq hi']
  simp only [List.cons.injEq,Nat.cast_inj,and_true]
  constructor
  · rintro ⟨h0,h1,h2,h3,h6,h4,h7,h5⟩ t ht
    interval_cases t <;> assumption
  · intro h
    exact ⟨h 0 (by norm_num),h 1 (by norm_num),h 2 (by norm_num),h 3 (by norm_num),h 6 (by norm_num),
      h 4 (by norm_num),h 7 (by norm_num),h 5 (by norm_num)⟩

/-- The code of the digits (as sorted by the radix sort with `8` passes). -/
theorem l2vs_code_iff {dig : ℕ → ℕ → ℕ} {nb i i' : ℕ} (hi : ∀ t < 8, dig i t < nb)
    (hi' : ∀ t < 8, dig i' t < nb) :
    l2bkCode (fun i t => if t < 8 then dig i t else 0) nb 8 i =
      l2bkCode (fun i t => if t < 8 then dig i t else 0) nb 8 i' ↔ ∀ t < 8, dig i t = dig i' t := by
  constructor
  · exact l2bkCode_inj hi hi'
  · intro h
    unfold l2bkCode
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht' : t < 8 := Finset.mem_range.mp ht
    simp only [ht',h t ht',↓reduceIte]

/-- `(t+1) % sh` from `t % sh`, also for `sh = 0`. -/
theorem l2vs_mod_succ (t sh : ℕ) : (t+1) % sh = if t % sh+1 = sh then 0 else t % sh+1 := by
  rcases Nat.eq_zero_or_pos sh with rfl|hsh
  · simp
  have hd := Nat.div_add_mod t sh
  have hl := Nat.mod_lt t hsh
  have e : t+1 = (t % sh+1)+sh*(t/sh) := by omega
  rw [e,Nat.add_mul_mod_self_left]
  split_ifs with h
  · rw [h,Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

/-! ## The directory bounds -/

section Dir

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
  {plan : Plan x hp}

theorem l2vs_key_len {M k : ℕ} (J : L2WJob M k) (v : ℕ) : (l2wbColKey J v).length = 13 := by
  simp [l2wbColKey,l2wGroupWords]

theorem l2vs_dir_bounds {D : List (L2WJob (mid x hp) (outer x hp))}
    (hOut : L2WPlanOut x hp hn source plan D) {mem : ℕ → ℤ} {m dk : ℕ}
    (hWit : ∀ i < m, ∃ (jw : Fin D.length) (vw : ℕ), vw < D[jw].cols.length ∧
      Seg mem (dk+15*i) (l2wbColKey D[jw] vw ++ [(jw.val : ℤ),(vw : ℤ)]))
    (hUniq : ∀ i < m, ∀ i' < m, ∀ (jw jw' : Fin D.length) (vw vw' : ℕ),
      Seg mem (dk+15*i) (l2wbColKey D[jw] vw ++ [(jw.val : ℤ),(vw : ℤ)]) →
      Seg mem (dk+15*i') (l2wbColKey D[jw'] vw' ++ [(jw'.val : ℤ),(vw' : ℤ)]) →
      l2wbColKey D[jw] vw = l2wbColKey D[jw'] vw' → i = i') :
    (∀ i < m, ∀ t < 13, 0 ≤ mem (dk+15*i+t) ∧ mem (dk+15*i+t) < l2bkKmax x hp plan) ∧
    m ≤ (D.map fun J => J.cols.length).sum ∧ m ≤ (l2bkKmax x hp plan)^13 ∧
    (0 < m → l2bkKmax x hp plan ≤ 40*l2wBankWork x hp plan) := by
  set K := l2bkKmax x hp plan with hK
  -- the words of key `i`
  have hword : ∀ i < m, ∀ (jw : Fin D.length) (vw : ℕ), vw < D[jw].cols.length →
      Seg mem (dk+15*i) (l2wbColKey D[jw] vw ++ [(jw.val : ℤ),(vw : ℤ)]) →
      ∀ t (ht : t < 13), mem (dk+15*i+t) = (l2wbColKey D[jw] vw)[t]'(by rw [l2vs_key_len]; exact ht) ∧
        0 ≤ mem (dk+15*i+t) ∧ mem (dk+15*i+t) < K := by
    intro i hi jw vw hv hs t ht
    have hl := l2vs_key_len D[jw] vw
    have h1 : mem (dk+15*i+t) = (l2wbColKey D[jw] vw)[t]'(by omega) := by
      rw [hs t (by rw [List.length_append,hl]; simp; omega),List.getElem_append_left]
    refine ⟨h1,?_⟩
    rcases hOut with ⟨_,rfl⟩|⟨_,hW,hG⟩
    · exact jw.elim0
    · have := l2bk_key_lt hW D hG jw vw hv _ (List.getElem_mem (by rw [hl]; exact ht))
      rw [h1]; exact this
  refine ⟨fun i hi t ht => ?_,?_,?_,fun hm => ?_⟩
  · obtain ⟨jw,vw,hv,hs⟩ := hWit i hi
    exact (hword i hi jw vw hv hs t ht).2
  · -- an injection into the columns
    choose jw vw hv hs using hWit
    let g : Fin m → (Σ j : Fin D.length, Fin D[j].cols.length) := fun i =>
      ⟨jw i.val i.isLt,⟨vw i.val i.isLt,hv i.val i.isLt⟩⟩
    have hg : Function.Injective g := by
      intro a b hab
      have h1 : jw a.val a.isLt = jw b.val b.isLt := congrArg Sigma.fst hab
      have h2 : vw a.val a.isLt = vw b.val b.isLt :=
        congrArg (fun z : (Σ j : Fin D.length, Fin D[j].cols.length) => (z.2 : ℕ)) hab
      apply Fin.ext
      exact hUniq a.val a.isLt b.val b.isLt _ _ _ _ (hs _ a.isLt) (hs _ b.isLt) (by rw [h1,h2])
    have := Fintype.card_le_of_injective g hg
    simp only [Fintype.card_fin,Fintype.card_sigma] at this
    exact this.trans_eq (Fin.sum_univ_fun_getElem D (fun J => J.cols.length))
  · -- an injection into the words
    choose jw vw hv hs using hWit
    have hK1 : ∀ i (hi : i < m) (t : Fin 13), (mem (dk+15*i+t.val)).toNat < K := fun i hi t => by
      have := (hword i hi _ _ (hv i hi) (hs i hi) t.val t.isLt).2
      omega
    let g : Fin m → (Fin 13 → Fin K) := fun i t => ⟨(mem (dk+15*i.val+t.val)).toNat,hK1 i.val i.isLt t⟩
    have hg : Function.Injective g := by
      intro a b hab
      apply Fin.ext
      have hw : ∀ t < 13, mem (dk+15*a.val+t) = mem (dk+15*b.val+t) := by
        intro t ht
        have := congrArg (fun z => (z ⟨t,ht⟩ : ℕ)) hab
        simp only [g] at this
        have ha := (hword a.val a.isLt _ _ (hv _ a.isLt) (hs _ a.isLt) t ht).2.1
        have hb := (hword b.val b.isLt _ _ (hv _ b.isLt) (hs _ b.isLt) t ht).2.1
        omega
      refine hUniq a.val a.isLt b.val b.isLt _ _ _ _ (hs _ a.isLt) (hs _ b.isLt) ?_
      apply List.ext_getElem (by rw [l2vs_key_len,l2vs_key_len])
      intro t h1 h2
      rw [l2vs_key_len] at h1
      rw [← (hword a.val a.isLt _ _ (hv _ a.isLt) (hs _ a.isLt) t h1).1,
        ← (hword b.val b.isLt _ _ (hv _ b.isLt) (hs _ b.isLt) t h1).1]
      exact hw t h1
    have := Fintype.card_le_of_injective g hg
    simpa using this
  · obtain ⟨jw,vw,hv,-⟩ := hWit 0 hm
    rcases hOut with ⟨_,rfl⟩|⟨_,hW,hG⟩
    · exact jw.elim0
    · have hr0 : 0 < D[jw].rows.length := (hG.2.2.1 jw).2.1
      obtain ⟨ρ,-⟩ := hG.2.1 ⟨jw,(⟨0,hr0⟩,⟨vw,hv⟩)⟩
      exact l2bk_kmax_le_work ρ

end Dir

/-! ## The buckets of a monotone function -/

/-- The break list of `f` on `[0, m)` (empty for `m = 0`). -/
def l2vsBrk (f : ℕ → ℕ) (m : ℕ) : List ℕ := if m = 0 then [] else l2wBrk f (m-1)

theorem l2vs_brk {f : ℕ → ℕ} {m : ℕ} (hmono : ∀ i j, i ≤ j → j < m → f i ≤ f j) :
    l2wOff (l2vsBrk f m) m 0 = 0 ∧ l2wOff (l2vsBrk f m) m (l2vsBrk f m).length = m ∧
    (l2vsBrk f m).length ≤ m ∧
    (∀ s < (l2vsBrk f m).length, l2wOff (l2vsBrk f m) m s < l2wOff (l2vsBrk f m) m (s+1)) ∧
    (∀ s < (l2vsBrk f m).length, ∀ t, l2wOff (l2vsBrk f m) m s ≤ t →
      t < l2wOff (l2vsBrk f m) m (s+1) → f t = f (l2wOff (l2vsBrk f m) m s)) ∧
    (∀ s < (l2vsBrk f m).length, ∀ s' < (l2vsBrk f m).length,
      f (l2wOff (l2vsBrk f m) m s) = f (l2wOff (l2vsBrk f m) m s') → s = s') := by
  rcases Nat.eq_zero_or_pos m with rfl|hm
  · simp [l2vsBrk,l2wOff]
  have hL : l2vsBrk f m = l2wBrk f (m-1) := if_neg (by omega)
  rw [hL]
  obtain ⟨a1,a2,a3,a4⟩ := l2wBrk_facts (f := f) hm
  refine ⟨a1,a2,by have := l2wBrk_length_le (f := f) (m-1); omega,a3,a4,fun s hs s' hs' h => ?_⟩
  by_contra hne
  exact l2wBrk_distinct hm hmono hs hs' hne h

/-- The offsets are below `m`. -/
theorem l2vs_off_le {f : ℕ → ℕ} {m : ℕ} (hmono : ∀ i j, i ≤ j → j < m → f i ≤ f j) :
    ∀ s ≤ (l2vsBrk f m).length, l2wOff (l2vsBrk f m) m s ≤ m := by
  obtain ⟨-,a2,-,a4,-⟩ := l2vs_brk hmono
  intro s hs
  have : ∀ j, s+j = (l2vsBrk f m).length → l2wOff (l2vsBrk f m) m s ≤ m := by
    intro j
    induction j generalizing s with
    | zero => intro h; rw [Nat.add_zero] at h; rw [h,a2]
    | succ j ih =>
      intro h
      have := a4 s (by omega)
      have := ih (s+1) (by omega) (by omega)
      omega
  exact this _ (Nat.add_sub_cancel' hs)

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2': frame lemmas of the intermediate formats

`H2Q3RedAt`, `H2ADictNat`, `H2MGeomAt` and `H2ADictAt` only read cells below their `fr` and only
grow with `live`, so they carry across any step that keeps the cells below `fr` and grows the live
set.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem h2q3_idx_lt {a b c d : ℕ} (h : a < c) (h2 : b < d) : a*d+b < c*d := by
  nlinarith

theorem h2q3_dense_mono {live live' : Set ℤ} {a n : ℕ} (hl : live ⊆ live')
    (h : oracleLightDenseSpan live a n) : oracleLightDenseSpan live' a n :=
  fun i h0 hi => hl (h i h0 hi)

/-- Frame lemma for the reduced table. -/
theorem H2Q3RedAt.frame {x : OracleInst} {source mem mem' : ℕ → ℤ} {live live' : Set ℤ}
    {red fr : ℕ} (h : H2Q3RedAt x source mem live red fr)
    (hSame : ∀ z < fr, mem' z = mem z) (hLive : live ⊆ live') :
    H2Q3RedAt x source mem' live' red fr := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2q3_dense_mono hLive h2, fun m i j => ?_⟩
  rw [hSame _ ?_]
  · exact h3 m i j
  · have hm := m.2
    have hi := i.2
    have hj := j.2
    have : i.val*x.n+j.val < x.n*x.n := h2q3_idx_lt hi hj
    have : m.val*(x.n*x.n)+(i.val*x.n+j.val) < 3*(x.n*x.n) := by
      nlinarith
    omega

theorem H2ADictNat.frame {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {e : D.I ≃ Fin (h2QSites x hp)} {mem mem' : ℕ → ℤ} {live live' : Set ℤ} {dsc fr : ℕ}
    (h : H2ADictNat D e mem live dsc fr)
    (hSame : ∀ z < fr, mem' z = mem z) (hLive : live ⊆ live') :
    H2ADictNat D e mem' live' dsc fr := by
  let _ := D.ord
  obtain ⟨nG, siteTab, capTab, reqTab, jobTab, qwTab, widTab, eG, hSeg, hd, hdf, hmono, hpos,
    hsite, hcap, hreq, hqw, hwid, b1, d1, b2, d2, b3, d3, b4, d4, b5, d5, b6, d6, hnG⟩ := h
  refine ⟨nG, siteTab, capTab, reqTab, jobTab, qwTab, widTab, eG, ?_, h2q3_dense_mono hLive hd, hdf,
    hmono, hpos, ?_, ?_, ?_, ?_, ?_, b1, h2q3_dense_mono hLive d1, b2, h2q3_dense_mono hLive d2,
    b3, h2q3_dense_mono hLive d3, b4, h2q3_dense_mono hLive d4, b5, h2q3_dense_mono hLive d5,
    b6, h2q3_dense_mono hLive d6, hnG⟩
  · exact hSeg.congr fun i hi => hSame _ (by simp at hi; omega)
  · intro g i
    rw [hSame _ ?_]
    · exact hsite g i
    · have := h2q3_idx_lt (a := (eG g).val) (b := (e i).val) (c := nG) (d := h2QSites x hp)
        (eG g).2 (e i).2
      omega
  · intro g
    rw [hSame _ (by have := (eG g).2; omega)]
    exact hcap g
  · intro z
    have := z.2
    rw [hSame _ (by omega), hSame _ (by omega)]
    exact hreq z
  · intro z i
    rw [hSame _ ?_]
    · exact hqw z i
    · have := h2q3_idx_lt (a := z.val) (b := (e i).val) (c := h2QReqs x hp) (d := h2QSites x hp)
        z.2 (e i).2
      omega
  · intro z z'
    have := z.2
    have := z'.2
    rw [hSame _ (by omega), hSame _ (by omega)]
    exact hwid z z'

theorem H2MGeomAt.frame {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {hc : D.AnchorsCapped} {F T : ℕ} {G : H2MGeom D hc F T} {e : D.I ≃ Fin (h2QSites x hp)}
    {mem mem' : ℕ → ℤ} {live live' : Set ℤ} {geo fr : ℕ}
    (h : H2MGeomAt G e mem live geo fr)
    (hSame : ∀ z < fr, mem' z = mem z) (hLive : live ⊆ live') :
    H2MGeomAt G e mem' live' geo fr := by
  obtain ⟨L, nmax, partTab, pickTab, unitTab, hSeg, hd, hgf, hfam, hrow, hcnt, hunit, hpick,
    b1, d1, b2, d2, b3, d3⟩ := h
  have hsites : ∀ (τ : Fin T) (f : ℕ),
      h2MUnitSites (h2QSites x hp) (fun i => mem' (partTab+τ.val*h2QSites x hp+i)) f =
        h2MUnitSites (h2QSites x hp) (fun i => mem (partTab+τ.val*h2QSites x hp+i)) f := by
    intro τ f
    unfold h2MUnitSites
    refine List.filter_congr fun i hi => ?_
    have hi' : i < h2QSites x hp := List.mem_range.mp hi
    have := h2q3_idx_lt (a := τ.val) (b := i) (c := T) (d := h2QSites x hp) τ.2 hi'
    simp only [hSame _ (by omega : partTab+τ.val*h2QSites x hp+i < fr)]
  refine ⟨L, nmax, partTab, pickTab, unitTab, ?_, h2q3_dense_mono hLive hd, hgf, hfam, ?_, ?_, ?_,
    ?_, b1, h2q3_dense_mono hLive d1, b2, h2q3_dense_mono hLive d2, b3, h2q3_dense_mono hLive d3⟩
  · exact hSeg.congr fun i hi => hSame _ (by simp at hi; omega)
  · intro τ i
    obtain ⟨f, hf⟩ := hrow τ i
    refine ⟨f, ?_⟩
    have := h2q3_idx_lt (a := τ.val) (b := i.val) (c := T) (d := h2QSites x hp) τ.2 i.2
    rw [hSame _ (by omega)]
    exact hf
  · intro τ f
    obtain ⟨hl, hj⟩ := hcnt τ f
    refine ⟨by rw [hsites]; exact hl, fun j => ?_⟩
    obtain ⟨i, hi, h1, h2⟩ := hj j
    exact ⟨i, by rw [hsites]; exact hi, h1, h2⟩
  · intro τ f
    refine (hunit τ f).congr fun i hi => hSame _ ?_
    simp at hi
    have h1 := h2q3_idx_lt (a := τ.val) (b := f.val) (c := T) (d := F) τ.2 f.2
    have h2 : (τ.val*F+f.val+1)*(L+2) ≤ T*F*(L+2) := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  · intro z
    have := z.2
    rw [hSame _ (by omega)]
    exact hpick z

theorem H2ADictAt.frame {ps : PlanStage} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {D : H2ADict x hp} {lim : Limits} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem mem' : ℕ → ℤ} {live live' : Set ℤ}
    {r fr : ℕ} (h : H2ADictAt ps D lim hn source plan b hb mem live r fr)
    (hSame : ∀ z < fr, mem' z = mem z) (hLive : live ⊆ live') :
    H2ADictAt ps D lim hn source plan b hb mem' live' r fr := by
  let _ := D.fin
  let _ := D.ord
  obtain ⟨ctx, hSeg, hd, hctx, hC, hrb, hbf, hbd, hreq, hanc, hcap, hq⟩ := h
  have hrf : r+6 ≤ fr := by omega
  refine ⟨ctx, hSeg.congr fun i hi => hSame _ (by simp at hi; omega), h2q3_dense_mono hLive hd, hctx,
    frontierH2C5Q_passFrame_proof hC (fun z hz => hSame z (by omega)) hLive, hrb, hbf,
    h2q3_dense_mono hLive hbd, hreq, hanc, hcap, fun q r' => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hq q r'
  refine ⟨h1, h2, fun β => ?_⟩
  have hz := hreq (finProdFinEquiv (q, r'))
  have hcell : D.cell (D.request (finProdFinEquiv (q, r'))) β.val
      (D.job (finProdFinEquiv (q, r'))) < fr := by
    have hc1 : D.request (finProdFinEquiv (q, r')) < D.tags := hz.1
    have hc2 : D.job (finProdFinEquiv (q, r')) < D.cols := hz.2
    have hc3 : β.val < D.count := β.2
    unfold H2ADict.cell
    have e1 : D.cols*β.val+D.job (finProdFinEquiv (q, r')) < D.cols*D.count :=
      by nlinarith
    have e2 : (D.request (finProdFinEquiv (q, r'))+1)*(D.cols*D.count) ≤ D.tags*(D.cols*D.count) :=
      Nat.mul_le_mul_right _ hc1
    nlinarith
  rw [hSame _ hcell]
  exact h3 β


end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F1c: the frame lemma of the tabs record
-/

set_option linter.style.haveILetI false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem h2q3k1c_seg_frame {mem mem' : ℕ → ℤ} {a : ℕ} {l : List ℤ} {fr : ℕ}
    (h : Seg mem a l) (hle : a+l.length ≤ fr) (hSame : ∀ z < fr, mem' z = mem z) :
    Seg mem' a l :=
  h.congr fun i hi => hSame _ (by omega)

theorem h2q3k1c_red_frame {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p]
    {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem mem' : ℕ → ℤ} {live live' : Set ℤ}
    {r fr : ℕ} (h : H2Q3DRed ps lim x hp hn source plan b hb mem live r fr)
    (hSame : ∀ z < fr, mem' z = mem z) (hLive : live ⊆ live') :
    H2Q3DRed ps lim x hp hn source plan b hb mem' live' r fr := by
  obtain ⟨ctx, red, hs, hd, h1, h2, hc, hr⟩ := h
  refine ⟨ctx, red, ?_, h2q3_dense_mono hLive hd, h1, h2,
    frontierH2C5Q_passFrame_proof hc (fun z hz => hSame z (by omega)) hLive,
    hr.frame (fun z hz => hSame z hz) hLive⟩
  exact h2q3k1c_seg_frame hs (by simp; omega) hSame

theorem h2q3k1c_words_frame {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {x : OracleInst}
    [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem mem' : ℕ → ℤ} {live live' : Set ℤ}
    {D : H2ADict x hp} {e : D.I ≃ Fin (h2QSites x hp)} {r₁ fr₁ dsc r fr : ℕ}
    (h : H2Q3KWordsAt Q ps lim x hp hn source plan b hb mem live D e r₁ fr₁ dsc r fr)
    (hSame : ∀ z < fr, mem' z = mem z) (hLive : live ⊆ live') :
    H2Q3KWordsAt Q ps lim x hp hn source plan b hb mem' live' D e r₁ fr₁ dsc r fr := by
  obtain ⟨hs, hd, h1, h2, hR, hN, hF, hC, hV, hP⟩ := h
  refine ⟨h2q3k1c_seg_frame hs (by simp; omega) hSame, h2q3_dense_mono hLive hd, h1, h2,
    h2q3k1c_red_frame hR (fun z hz => hSame z (by omega)) hLive,
    hN.frame (fun z hz => hSame z (by omega)) hLive, hF, hC, hV, hP⟩

theorem h2q3k1c_rep_frame {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {mem mem' : ℕ → ℤ} {live live' : Set ℤ} {repT fr : ℕ} (h : H2Q3KRepAt D mem live repT fr)
    (hSame : ∀ z < fr, mem' z = mem z) (hLive : live ⊆ live') :
    H2Q3KRepAt D mem' live' repT fr := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2q3_dense_mono hLive h2, fun t ht c hc => ?_⟩
  have hlt : t*D.cols+c < D.tags*D.cols := h2q3_idx_lt ht hc
  rw [hSame _ (by omega)]
  have := h3 t ht c hc
  rwa [Nat.add_assoc] at this ⊢

theorem h2q3k1c_static_frame {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {mem mem' : ℕ → ℤ} {live live' : Set ℤ} {ordT offT powT fr : ℕ}
    (h : H2Q3KStaticAt D mem live ordT offT powT fr)
    (hSame : ∀ z < fr, mem' z = mem z) (hLive : live ⊆ live') :
    H2Q3KStaticAt D mem' live' ordT offT powT fr := by
  obtain ⟨a1, a2, a3, b1, b2, b3, c1, c2, c3⟩ := h
  refine ⟨a1, h2q3_dense_mono hLive a2, fun j => ?_, b1, h2q3_dense_mono hLive b2, fun m hm => ?_,
    c1, h2q3_dense_mono hLive c2, h2q3k1c_seg_frame c3 (by simp; omega) hSame⟩
  · rw [hSame _ (by have := j.2; omega)]; exact a3 j
  · rw [hSame _ (by omega)]; exact b3 m hm

/-- The tabs record only reads cells below `fr₀` and only grows with `live`. -/
theorem h2q3k1c_rec_frame {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {x : OracleInst}
    [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem mem' : ℕ → ℤ} {live live' : Set ℤ}
    {o : H2Q3KObj x hp} (h : o.Rec Q ps lim hn source plan b hb mem live)
    (hSame : ∀ z < o.fr₀, mem' z = mem z) (hLive : live ⊆ live') :
    o.Rec Q ps lim hn source plan b hb mem' live' := by
  obtain ⟨hs, hd, h1, h2, hW, hRep, hSt⟩ := h
  refine ⟨h2q3k1c_seg_frame hs (by simp; omega) hSame, h2q3_dense_mono hLive hd, h1, h2,
    h2q3k1c_words_frame hW (fun z hz => hSame z (by omega)) hLive,
    h2q3k1c_rep_frame hRep (fun z hz => hSame z (by omega)) hLive,
    h2q3k1c_static_frame hSt (fun z hz => hSame z (by omega)) hLive⟩

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2': sub-skeleton of `frontierH2Q3D_words`

`frontierH2Q3D_words_of_parts : type_of% @frontierH2Q3D_words` from five native stages and three
math parts. The dictionary is `h2q3wDict`: coordinates `Fin (h2QSites x hp)` with
`position = finSumFinEquiv` (so `e = Equiv.refl`), one site group (all sites) with the cap
`h2q3wCap`, the physical suffixes `h2ALeft/h2ARight`, the tags and jobs of the tag stage, and
`bank = 0` (the bank stage fixes it later).

Every stage record is flat, `[fr, r₁, t₁, …]`, where `r₁` is the `H2Q3DRed` record
(`H2Q3WHead`). The tables are `H2Q3WTab`.

| part | stage / statement | size |
|---|---|---|
| `frontierH2Q3W_pos` | `H2Q3DRed → W1`. The request positions `ℓ(q), r(q)` of the `len` blocks from the reduced target (`cyclicRequestPosition`). | S/M |
| `frontierH2Q3W_cat` | `W1 → W2`. The good catalog: the locator matrices of `deterministicBinaryLocatorMatrices`, the sorted good masks, their count; the ranks `ℓ%width`, `r%width` per request.
| `frontierH2Q3W_words` | `W2 → W3`. Decode ranks to suffixes (`selectorPhysicalSortedSuffixRank_decode`), the query word letters `h2QLetter` of every request. | L |
| `frontierH2Q3W_tags` | `W3 → W4`. Word ids (equal ids iff equal words), tags (band pair, column chunk) and jobs, `cols = 2^⌊2·mid·a/b⌋`. | M/L |
| `frontierH2Q3W_desc` | `W4 → H2Q3DWords`. Anchor, site and cap tables, the descriptor `H2ADictNat`, `AnchorsCapped`. | L |
| `h2q3w_tags_facts` | math: the tag facts of the tag stage's tables (columns window, `tags·cols ≤ 2·reqs`, distinct pairs `≤ Cp·reqs·runs/cols`, `cols ≤ J·runs`, `tags·cols ≤ 2·J·bands²·runs`). | M |
| `h2q3w_count` | math: `tags·cols·count ≤ Cs·reqs·p·Dm^(η-G)` for the cap `h2q3wCap`. | L |
| `h2q3w_anchors` | math: `AnchorsCapped` for `h2q3wDict` and the anchor in `[cutoff-1, cutoff]`. | M |
-/

set_option linter.unusedSimpArgs false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## The dictionary -/

/-- The cap of the single site group (`h2DictWitnessPhaseTime_le`). -/
def h2q3wCap (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) : ℕ :=
  ⌊(1-8024864471460624/10^17 : ℝ)*(2*(mid x hp : ℝ))⌋₊

/-- The dictionary of the words stage. -/
def h2q3wDict (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (source : ℕ → ℤ) (hn : 0 < x.n)
    (anchor tags cols : ℕ) (req job : Fin (x.len*runs x hp) → ℕ) : H2ADict x hp where
  I := Fin (h2QSites x hp)
  fin := inferInstance
  ord := inferInstance
  position := finSumFinEquiv
  SG := Unit
  sites := fun _ => Finset.univ
  cap := fun _ => h2q3wCap x hp
  anchor := anchor
  QL := fun z => (oracleUnitPackedLayout x (finProdFinEquiv.symm z).1.val hp).h2ALeft
    (outer x hp) source hn
  QR := fun z => (oracleUnitPackedLayout x (finProdFinEquiv.symm z).1.val hp).h2ARight
    (outer x hp) source hn
  request := req
  job := job
  bank := 0
  tags := tags
  cols := cols

/-! ## Intermediate formats -/

/-- A table of `n` live cells at `t`, below `bnd`, with values `f`. -/
def H2Q3WTab (mem : ℕ → ℤ) (live : Set ℤ) (t n bnd : ℕ) (f : ℕ → ℤ) : Prop :=
  t+n ≤ bnd ∧ oracleLightDenseSpan live t n ∧ ∀ i < n, mem (t+i) = f i

/-- The head of every intermediate record `[fr, r₁, L…]`. -/
def H2Q3WHead (ps : PlanStage) (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)
    (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
    (r fr r₁ : ℕ) (L : List ℤ) : Prop :=
  ∃ fr₁ : ℕ, Seg mem r ((fr : ℤ)::(r₁ : ℤ)::L) ∧ oracleLightDenseSpan live r (L.length+2) ∧
    fr₁ ≤ r ∧ r+(L.length+2) ≤ fr ∧ H2Q3DRed ps lim x hp hn source plan b hb mem live r₁ fr₁

/-- The position of block `q`: `(ℓ, r)` flattened. -/
def h2q3wPos (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (source : ℕ → ℤ) (hn : 0 < x.n)
    (q : ℕ) : ℕ × ℕ :=
  let pos := (oracleUnitPackedLayout x q hp).positions source hn
  ((finProdFinEquiv pos.1).val, (finProdFinEquiv pos.2).val)

/-- W1: the positions. Record `[fr,r₁,pl,pr]`. -/
def H2Q3WPos (ps : PlanStage) : H2QPred := fun lim x _ hp hn source plan b hb mem live r fr =>
  ∃ r₁ pl pr : ℕ, H2Q3WHead ps lim x hp hn source plan b hb mem live r fr r₁ [(pl : ℤ),(pr : ℤ)] ∧
    H2Q3WTab mem live pl x.len r (fun q => ((h2q3wPos x hp source hn q).1 : ℤ)) ∧
    H2Q3WTab mem live pr x.len r (fun q => ((h2q3wPos x hp source hn q).2 : ℤ))

/-- The rank of the left suffix of request `z`. -/
def h2q3wRankL (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (source : ℕ → ℤ) (hn : 0 < x.n)
    (z : Fin (x.len*runs x hp)) : ℕ :=
  (selectorPhysicalSortedSuffixRank (selectorPhysicalGoodCatalog (mid x hp) (outer x hp))
    ((h2q3wDict x hp source hn 0 0 0 (fun _ => 0) (fun _ => 0)).QL z)).val

/-- The rank of the right suffix of request `z`. -/
def h2q3wRankR (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (source : ℕ → ℤ) (hn : 0 < x.n)
    (z : Fin (x.len*runs x hp)) : ℕ :=
  (selectorPhysicalSortedSuffixRank (selectorPhysicalGoodCatalog (mid x hp) (outer x hp))
    ((h2q3wDict x hp source hn 0 0 0 (fun _ => 0) (fun _ => 0)).QR z)).val

/-- W2: the catalog and the ranks. Record `[fr,r₁,pl,pr,cat,rkL,rkR]`; `cat` is the sorted good
masks (count `nGood`), `mat` the locator matrices (`(M+k)·(M+k)` entries, the left then the right
one). -/
def H2Q3WCat (ps : PlanStage) : H2QPred := fun lim x _ hp hn source plan b hb mem live r fr =>
  ∃ r₁ pl pr nGood cat mat rkL rkR : ℕ,
    H2Q3WHead ps lim x hp hn source plan b hb mem live r fr r₁
      [(pl : ℤ),(pr : ℤ),(nGood : ℤ),(cat : ℤ),(mat : ℤ),(rkL : ℤ),(rkR : ℤ)] ∧
    nGood = (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card ∧
    H2Q3WTab mem live cat nGood r (fun i =>
      (((selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).map selectorPhysicalGoodMask).sort.getD
        i 0 : ℕ)) ∧
    (∀ i j : ℕ, i < mid x hp+outer x hp → j < mid x hp+outer x hp →
      (i < mid x hp → mem (mat+i*(mid x hp+outer x hp)+j) =
        if h : i < mid x hp ∧ j < mid x hp+outer x hp then
          (((deterministicBinaryLocatorMatrices (mid x hp) (outer x hp) Finset.univ).1
            ⟨i,h.1⟩ ⟨j,h.2⟩ : ZMod 2).val : ℤ) else 0) ∧
      (mid x hp ≤ i → mem (mat+i*(mid x hp+outer x hp)+j) =
        if h : i-mid x hp < outer x hp ∧ j < mid x hp+outer x hp then
          (((deterministicBinaryLocatorMatrices (mid x hp) (outer x hp) Finset.univ).2
            ⟨i-mid x hp,h.1⟩ ⟨j,h.2⟩ : ZMod 2).val : ℤ) else 0)) ∧
    oracleLightDenseSpan live mat ((mid x hp+outer x hp)*(mid x hp+outer x hp)) ∧
    mat+(mid x hp+outer x hp)*(mid x hp+outer x hp) ≤ r ∧
    H2Q3WTab mem live rkL (x.len*runs x hp) r (fun z =>
      if h : z < x.len*runs x hp then (h2q3wRankL x hp source hn ⟨z,h⟩ : ℤ) else 0) ∧
    H2Q3WTab mem live rkR (x.len*runs x hp) r (fun z =>
      if h : z < x.len*runs x hp then (h2q3wRankR x hp source hn ⟨z,h⟩ : ℤ) else 0) ∧
    H2Q3WTab mem live pl x.len r (fun q => ((h2q3wPos x hp source hn q).1 : ℤ)) ∧
    H2Q3WTab mem live pr x.len r (fun q => ((h2q3wPos x hp source hn q).2 : ℤ))

/-- W3: the query words. Record `[fr,r₁,qw,rc]`, where `rc` is the `H2Q3WCat` record (below
`frc ≤ r`), so the positions, the catalog count and the ranks stay reachable. -/
def H2Q3WWords (ps : PlanStage) : H2QPred := fun lim x _ hp hn source plan b hb mem live r fr =>
  ∃ r₁ qw rc frc : ℕ, H2Q3WHead ps lim x hp hn source plan b hb mem live r fr r₁ [(qw : ℤ),(rc : ℤ)] ∧
    frc ≤ r ∧ H2Q3WCat ps lim x hp hn source plan b hb mem live rc frc ∧
    H2Q3WTab mem live qw (x.len*runs x hp*h2QSites x hp) r (fun a =>
      if h : a/h2QSites x hp < x.len*runs x hp ∧ a%h2QSites x hp < h2QSites x hp then
        (h2QLetter ((h2q3wDict x hp source hn 0 0 0 (fun _ => 0) (fun _ => 0)).query
          ⟨a/h2QSites x hp,h.1⟩ ⟨a%h2QSites x hp,h.2⟩) : ℤ) else 0)

/-- The number of physical bands of width `W = selectorPhysicalBandWidth` over the `n·side`
positions. -/
def h2q3wBands (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) : ℕ :=
  selectorPhysicalBandCount (x.n*oracleUnitSide x.p)
    (selectorPhysicalBandWidth (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)))

open Classical in
/-- The tag facts of the tag stage: the `H2MDictPack` facts that do not involve the bank, plus the
seed packing that the volume bound needs.

**The packing.** A seed is `(block k, band pair (ℓ/W, r/W), run ρ)`. The word of a request
depends only on `(ℓ mod W, r mod W)`, and the positions depend only on `q mod n²`. So all
`J·runs` seeds of one band pair carry the same word set. A tag is `(band pair, chunk)`, where a
chunk is `cols` consecutive pairs `(k, ρ)`, and `job` is the place in the chunk. This gives:
* `tags·cols ≤ 2·J·bands²·runs`, as every chunk but the last of a band pair is full and
  `cols ≤ J·runs`; this is what `h2q3w_count` needs (`selectorWitnessPhysicalInventory_le` counts
  one column per seed);
* distinct `(word, tag)` pairs `≤ ⌈J·runs/cols⌉·n² ≤ 2·reqs·runs/cols`.
Both need `cols ≤ J·runs`, so `Dm^U ≤ J·runs`. On the regular set `Dm < 4sp ≤ 8n^(2σ+1e-14)`, so
`U·(2σ+1e-14) ≤ 1-σ-7.8e-13` for `U ≤ h2MUCap = (1-σ)/(2σ)-1/10^11`, and `Dm^U ≤ J` for all
large instances. (At `(1-σ)/(2σ)` itself it would fail by `n^(1.07e-13)/polylog`.) -/
def H2Q3WTagFacts (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (source : ℕ → ℤ) (hn : 0 < x.n)
    (U Cp : ℝ) (tags cols : ℕ) (req job : Fin (x.len*runs x hp) → ℕ) : Prop :=
  let Dm : ℝ := (2 : ℝ)^(2*mid x hp : ℕ)
  let reqs : ℝ := ((walshNativeBlockCount x.n x.s*x.n*x.n : ℕ) : ℝ)
  Dm^U/2 ≤ cols ∧ (cols : ℝ) ≤ Dm^U ∧ (tags : ℝ)*cols ≤ 2*((x.len*runs x hp : ℕ) : ℝ) ∧
  (((Finset.univ : Finset (Fin (x.len*runs x hp))).image
    (fun z => ((h2q3wDict x hp source hn 0 tags cols req job).query z, req z))).card : ℝ) ≤
      Cp*reqs*(runs x hp : ℝ)/cols ∧
  cols ≤ walshNativeBlockCount x.n x.s*runs x hp ∧
  tags*cols ≤ 2*(walshNativeBlockCount x.n x.s*h2q3wBands x hp^2*runs x hp)

/-- The anchor of the words stage: the ceiling `⌈(aNum/aDen)·2·mid⌉`. With `aNum/aDen = V` it is
`2·mid − ⌊(1−V)·2·mid⌋`, so the anchored none-sites fit the cap `h2q3wCap`. (`N₁` is unused.) -/
def h2q3wAnchor (aNum aDen _N₁ : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) : ℕ :=
  (aNum*(2*mid x hp)+aDen-1)/aDen

/-- W4: word ids, tags and jobs. Record `[fr,r₁,qw,wid,reqT,jobT,tags,cols]`. On every input:
requests with the same `(tag, job)` have the same observation (`h2Q3DObs`, column consistency,
which the bank needs), and the bank volume `tags·cols·count ≤ polyBound h2Q3ValK h2Q3ValK pars`
(the bank stage's cells). -/
def H2Q3WTags (Q : H2MDictReq) (ps : PlanStage) : H2QPred :=
  fun lim x _ hp hn source plan b hb mem live r fr =>
  ∃ r₁ qw wid reqT jobT tags cols : ℕ,
    H2Q3WHead ps lim x hp hn source plan b hb mem live r fr r₁
      [(qw : ℤ),(wid : ℤ),(reqT : ℤ),(jobT : ℤ),(tags : ℤ),(cols : ℤ)] ∧
    H2Q3WTab mem live qw (x.len*runs x hp*h2QSites x hp) r (fun a =>
      if h : a/h2QSites x hp < x.len*runs x hp ∧ a%h2QSites x hp < h2QSites x hp then
        (h2QLetter ((h2q3wDict x hp source hn 0 0 0 (fun _ => 0) (fun _ => 0)).query
          ⟨a/h2QSites x hp,h.1⟩ ⟨a%h2QSites x hp,h.2⟩) : ℤ) else 0) ∧
    oracleLightDenseSpan live wid (x.len*runs x hp) ∧ wid+x.len*runs x hp ≤ r ∧
    (∀ z z' : Fin (x.len*runs x hp), 0 ≤ mem (wid+z.val) ∧
      (mem (wid+z.val) = mem (wid+z'.val) ↔
        (h2q3wDict x hp source hn 0 0 0 (fun _ => 0) (fun _ => 0)).query z =
          (h2q3wDict x hp source hn 0 0 0 (fun _ => 0) (fun _ => 0)).query z')) ∧
    oracleLightDenseSpan live reqT (x.len*runs x hp) ∧ reqT+x.len*runs x hp ≤ r ∧
    oracleLightDenseSpan live jobT (x.len*runs x hp) ∧ jobT+x.len*runs x hp ≤ r ∧
    (∀ z : Fin (x.len*runs x hp), 0 ≤ mem (reqT+z.val) ∧ mem (reqT+z.val) < tags ∧
      0 ≤ mem (jobT+z.val) ∧ mem (jobT+z.val) < cols) ∧
    (∀ z z' : Fin (x.len*runs x hp), mem (reqT+z.val) = mem (reqT+z'.val) →
      mem (jobT+z.val) = mem (jobT+z'.val) →
      h2Q3DObs hn source plan b hb finSumFinEquiv z = h2Q3DObs hn source plan b hb finSumFinEquiv z') ∧
    tags*(cols*(h2q3wDict x hp source hn 0 0 0 (fun _ => 0) (fun _ => 0)).count) ≤
      polyBound h2Q3ValK h2Q3ValK [x.n] ∧
    (h2Regular Q.N (foldedScratchOracleTask.pars x) →
      H2Q3WTagFacts x hp source hn Q.U Q.Cp tags cols
        (fun z => (mem (reqT+z.val)).toNat) (fun z => (mem (jobT+z.val)).toNat))

/-! ## The native stages -/

set_option linter.unusedVariables false in
/-- (pos, native S/M). -/
def frontierH2Q3W_pos.stmt (ps : PlanStage) (_ :
    Nonempty (H2QStage (H2Q3DRed ps) (H2Q3WPos ps))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (cat, native XL) The good catalog and the ranks. -/
def frontierH2Q3W_cat.stmt (ps : PlanStage) (_ :
    Nonempty (H2QStage (H2Q3WPos ps) (H2Q3WCat ps))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (words, native L) The query words. -/
def frontierH2Q3W_words.stmt (ps : PlanStage) (_ :
    Nonempty (H2QStage (H2Q3WCat ps) (H2Q3WWords ps))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (tags, native M/L) Word ids, tags, jobs; `cols = 2^⌊2·mid·a/b⌋` for `U = a/b`. The tags
are `(band pair, chunk of cols pairs (block, run))` (see `H2Q3WTagFacts`). The facts need `cols ≤ J·runs`, which is where
`U ≤ h2MUCap = (1-σ)/(2σ)-1/10^11` is used. -/
def frontierH2Q3W_tags.stmt (ps : PlanStage) (_ :
    ∃ Cp : ℝ, 0 < Cp ∧ ∀ Q : H2MDictReq, Q.Cp = Cp → 0 ≤ Q.U → Q.U ≤ h2MUCap →
      (∃ q : ℚ, Q.U = q) → ∃ N₀ : ℕ, ∀ N, N₀ ≤ N →
        Nonempty (H2QStage (H2Q3WWords ps) (H2Q3WTags { Q with N := N } ps))) :
    Prop := True

/-! ## The math parts -/

set_option linter.unusedVariables false in
/-- (count, math L) The bank volume of the single-group dictionary with the cap `h2q3wCap`.
`count` is the paper's `S` (one site group over `Fin (2L)`, cap `⌊(1-v)·2·mid⌋`). From
`tags·cols ≤ 2·J·bands²·runs`, `selectorWitnessPhysicalInventory_le` at `δ < η`, and
`2·runs ≤ Dm^(η-δ)`. On the regular set `W ≤ N` eventually (`W ≈ n^0.8`); a general input
with `bands = 1` uses `selectorDescendantInventory_gain_le`. -/
def h2q3w_count.stmt (_ : ∃ Cs : ℝ, 0 < Cs ∧ ∀ (U η Cp : ℝ), 0 < η → 0 ≤ U → U ≤ h2MUCap →
    ∃ N₀ : ℕ, ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)
      (tags cols : ℕ) (req job : Fin (x.len*runs x hp) → ℕ),
      h2Regular N₀ (foldedScratchOracleTask.pars x) →
      H2Q3WTagFacts x hp source hn U Cp tags cols req job →
      (tags : ℝ)*cols*(h2q3wDict x hp source hn 0 tags cols req job).count ≤
        Cs*((walshNativeBlockCount x.n x.s*x.n*x.n : ℕ) : ℝ)*x.p*
          ((2 : ℝ)^(2*mid x hp : ℕ))^(η-savedHighProductPrimeGain)) :
    Prop := True

set_option linter.unusedVariables false in
/-- (anchors, math M) An anchor rule with `AnchorsCapped`. -/
def h2q3w_anchors.stmt (_ : ∃ aNum aDen N₁ : ℕ, ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)
    (hn : 0 < x.n) (source : ℕ → ℤ) (tags cols : ℕ) (req job : Fin (x.len*runs x hp) → ℕ),
    h2q3wAnchor aNum aDen N₁ x hp ≤ selectorLowFullFoldCutoff (mid x hp) ∧
    selectorLowFullFoldCutoff (mid x hp) ≤ h2q3wAnchor aNum aDen N₁ x hp+1 ∧
    (h2q3wDict x hp source hn (h2q3wAnchor aNum aDen N₁ x hp) tags cols req job).AnchorsCapped) :
    Prop := True

/-! ## The descriptor stage -/

/-- The volume hypothesis of the descriptor stage. -/
def H2Q3WCountHyp (Q : H2MDictReq) : Prop :=
  ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)
    (tags cols : ℕ) (req job : Fin (x.len*runs x hp) → ℕ),
    h2Regular Q.N (foldedScratchOracleTask.pars x) →
    H2Q3WTagFacts x hp source hn Q.U Q.Cp tags cols req job →
    (tags : ℝ)*cols*(h2q3wDict x hp source hn 0 tags cols req job).count ≤
      Q.Cs*((walshNativeBlockCount x.n x.s*x.n*x.n : ℕ) : ℝ)*x.p*
        ((2 : ℝ)^(2*mid x hp : ℕ))^(Q.η-savedHighProductPrimeGain)

set_option linter.unusedVariables false in
/-- (desc, native L) Anchor, site and cap tables, the descriptor. The dictionary is
`h2q3wDict` with the stage's tags and `anchor = h2q3wAnchor`; `H2MDictPack` is the tag facts
with the volume hypothesis. The record is `[fr,r₁,dsc,tags,cols]` (copied from W4); column
consistency and the volume cap are W4's (`D.position = finSumFinEquiv`, and `count` does not
depend on the anchor, tags or jobs). -/
def frontierH2Q3W_desc.stmt (aNum aDen N₁ : ℕ) (ps : PlanStage) (Q : H2MDictReq)
    (hA : ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)
      (tags cols : ℕ) (req job : Fin (x.len*runs x hp) → ℕ),
      h2q3wAnchor aNum aDen N₁ x hp ≤ selectorLowFullFoldCutoff (mid x hp) ∧
      selectorLowFullFoldCutoff (mid x hp) ≤ h2q3wAnchor aNum aDen N₁ x hp+1 ∧
      (h2q3wDict x hp source hn (h2q3wAnchor aNum aDen N₁ x hp) tags cols req job).AnchorsCapped)
    (hC : H2Q3WCountHyp Q) (_ :
    Nonempty (H2QStage (H2Q3WTags Q ps) (H2Q3DWords Q ps))) :
    Prop := True

/-! ## Composition -/


end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Dict words math: `h2q3w_anchors`
-/

namespace APSPResearch
namespace Frontier

open Filter Light Light.Filter2 APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem h2q3w_anchor_cutoff (M : ℕ) :
    (8024864471460624*(2*M)+10^17-1)/10^17 ≤ selectorLowFullFoldCutoff M := by
  unfold selectorLowFullFoldCutoff
  omega

theorem h2q3w_cutoff_le (M : ℕ) :
    selectorLowFullFoldCutoff M ≤ (8024864471460624*(2*M)+10^17-1)/10^17+1 := by
  unfold selectorLowFullFoldCutoff
  omega

theorem h2q3w_anchor_cap (M : ℕ) :
    2*M - ⌊(1-8024864471460624/10^17 : ℝ)*(2*(M : ℝ))⌋₊ ≤ (8024864471460624*(2*M)+10^17-1)/10^17 := by
  have h : (1-8024864471460624/10^17 : ℝ)*(2*(M : ℝ)) =
      (((10^17-8024864471460624)*(2*M) : ℕ) : ℝ)/((10^17 : ℕ) : ℝ) := by
    push_cast
    field_simp
    norm_num
    ring
  rw [h, Nat.floor_div_eq_div]
  omega

theorem h2AQueryWord_private {I : Type} [Fintype I] {M k : ℕ}
    (position : (Fin (M+k) ⊕ Fin (M+k)) ≃ I)
    (L R : SelectorPhysicalSuffix (selectorPhysicalGoodCatalog M k)) :
    Fintype.card (alignedBasePrivateSites (h2AQueryWord position L R)) = 2*M := by
  unfold h2AQueryWord
  exact (highWalshQuery_sharedCounts position _ _ _ _ _ _).1

open Classical in
theorem h2q3w_none_count {I : Type} [Fintype I] (q : I → Option (Bool × Bool)) (a H : ℕ)
    (hP : Fintype.card (alignedBasePrivateSites q) = H)
    (w : {word : alignedBasePrivateSites q → Option (Bool × Bool) //
      (ordinaryLeafSites word).card = a}) :
    (Finset.univ.filter fun i => ((alignedDescendantEquiv q).symm w.val).val i = none).card + a = H := by
  set base := (alignedDescendantEquiv q).symm w.val with hbase
  have hloc : alignedDescendantEquiv q base = w.val := Equiv.apply_symm_apply _ _
  have hord := highWalsh_descendantOrdinary_card q base
  rw [hloc, w.property] at hord
  have hPcard : (Finset.univ.filter fun i => q i = none).card = H := by
    rw [← hP, Fintype.card_coe]
    rfl
  have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter fun i => q i = none)
    (fun i => base.val i = none)
  have h1 : (Finset.univ.filter fun i => q i = none).filter (fun i => base.val i = none) =
      Finset.univ.filter fun i => base.val i = none := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      cases hq : q i with
      | none => rfl
      | some l => exact absurd (base.property i l hq ▸ h) (by simp)
  have h2 : (Finset.univ.filter fun i => q i = none).filter (fun i => ¬ base.val i = none) =
      Finset.univ.filter fun i => q i = none ∧ base.val i ≠ none := by
    ext i; simp [Finset.mem_filter]
  rw [h1, h2, ← hord, hPcard] at hsplit
  omega

theorem h2q3w_capped_of_anchor (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (source : ℕ → ℤ)
    (hn : 0 < x.n) (tags cols : ℕ) (req job : Fin (x.len*runs x hp) → ℕ) (anchor : ℕ)
    (h : 2*mid x hp - h2q3wCap x hp ≤ anchor) :
    (h2q3wDict x hp source hn anchor tags cols req job).AnchorsCapped := by
  classical
  let _ := (h2q3wDict x hp source hn anchor tags cols req job).fin
  let _ := (h2q3wDict x hp source hn anchor tags cols req job).ord
  intro u key
  unfold AlignedBaseWithinCaps
  intro g
  have hP : Fintype.card (alignedBasePrivateSites
      ((h2q3wDict x hp source hn anchor tags cols req job).query u)) = 2*mid x hp :=
    h2AQueryWord_private (I := Fin (h2QSites x hp)) _ _ _
  have hN := h2q3w_none_count
    ((h2q3wDict x hp source hn anchor tags cols req job).query u) anchor (2*mid x hp) hP
    ((alignedTargetOrderEquiv anchor).symm key)
  change (Finset.univ.filter fun i =>
    ((alignedDescendantEquiv ((h2q3wDict x hp source hn anchor tags cols req job).query u)).symm
      ((alignedTargetOrderEquiv anchor).symm key).val).val i = none).card ≤ h2q3wCap x hp
  suffices hs : ∀ k, k + anchor = 2*mid x hp → k ≤ h2q3wCap x hp from hs _ (by convert hN)
  intro k hk
  omega

theorem h2q3w_anchors_done : stub_pi% @h2q3w_anchors.stmt := by
  refine ⟨8024864471460624, 10^17, 0, ?_⟩
  intro x _ hp hn source tags cols req job
  have hanc : h2q3wAnchor 8024864471460624 (10^17) 0 x hp =
      (8024864471460624*(2*mid x hp)+10^17-1)/10^17 := by simp only [h2q3wAnchor]
  refine ⟨(hanc.trans_le (h2q3w_anchor_cutoff _)), ?_, ?_⟩
  · rw [hanc]; exact h2q3w_cutoff_le _
  exact h2q3w_capped_of_anchor x hp source hn tags cols req job _
    (hanc ▸ h2q3w_anchor_cap (mid x hp))

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill words: the query counts (`h2Q3K_queryCounts`)
-/

set_option linter.style.haveILetI false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

open Classical in
/-- (queryCounts, math S) The query of a request has `2·mid` private and `2·outer` ordinary
sites (`highWalshQuery_sharedCounts`). -/
theorem h2Q3K_queryCounts {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp)
    (u : Fin (x.len*runs x hp)) :
    letI := D.fin
    Fintype.card (alignedBasePrivateSites (D.query u)) = 2*mid x hp ∧
      (ordinaryLeafSites (D.query u)).card = 2*outer x hp := by
  letI := D.fin
  unfold H2ADict.query h2AQueryWord
  exact highWalshQuery_sharedCounts D.position _ _ _ _ _ _

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Two-sided frames for calls (and for `emod`)

The library's `emod_meets` only keeps the cells below the free pointer (`Kept μ μ' fr`). Stages
that keep data *above* the scratch of a call also need the cells from the scratch end on.

* `Exec.of_space_le`: a run in a smaller memory is a run in a larger one.
* `Meets.space_frame`: a procedure proved under `{lim with space := S}` runs under `lim` and keeps
  every cell from `S` on (`Exec.mem_outside`).
* `emod_imeets_frame`: `emod(x, M, fr)` as an initialized run that changes only the
  `log₂(V+1)+2` cells from `fr` (its table has at most `log₂(V+1)+1` entries).
* `emod_imeets`: the `Kept` form (the shape of `l2wp_emod_imeets`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Emod

section SpaceMono

variable {P : Program}

theorem Expr.safe_of_space_le {lim : Limits} {S : ℕ} (hS : S ≤ lim.space) {σ : State} :
    ∀ e : Expr, e.Safe { lim with space := S } σ → e.Safe lim σ
  | .const _, h => h
  | .var _, h => h
  | .op _ a b, h => ⟨Expr.safe_of_space_le hS a h.1, Expr.safe_of_space_le hS b h.2.1, h.2.2⟩
  | .load a, h => ⟨Expr.safe_of_space_le hS a h.1, h.2.1, lt_of_lt_of_le h.2.2 (by exact_mod_cast hS)⟩

theorem Cond.safe_of_space_le {lim : Limits} {S : ℕ} (hS : S ≤ lim.space) {σ : State} :
    ∀ c : Cond, c.Safe { lim with space := S } σ → c.Safe lim σ
  | .lt a b, h => ⟨Expr.safe_of_space_le hS a h.1, Expr.safe_of_space_le hS b h.2⟩
  | .eq a b, h => ⟨Expr.safe_of_space_le hS a h.1, Expr.safe_of_space_le hS b h.2⟩

/-- A run in the first `S` cells is a run in the whole memory. -/
theorem Exec.of_space_le {lim : Limits} {S : ℕ} (hS : S ≤ lim.space) {d : ℕ} {s : Stmt}
    {σ σ' : State} {c : ℕ} (h : Exec { lim with space := S } P d s σ σ' c) :
    Exec lim P d s σ σ' c := by
  induction h with
  | skip => exact .skip
  | set hs => exact .set (Expr.safe_of_space_le hS _ hs)
  | store ha he hA =>
    exact .store (Expr.safe_of_space_le hS _ ha) (Expr.safe_of_space_le hS _ he)
      ⟨hA.1, lt_of_lt_of_le hA.2 (by exact_mod_cast hS)⟩
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | iteTrue hc hh _ ih => exact .iteTrue (Cond.safe_of_space_le hS _ hc) hh ih
  | iteFalse hc hh _ ih => exact .iteFalse (Cond.safe_of_space_le hS _ hc) hh ih
  | whileFalse hc hh => exact .whileFalse (Cond.safe_of_space_le hS _ hc) hh
  | whileTrue hc hh _ _ ih₁ ih₂ => exact .whileTrue (Cond.safe_of_space_le hS _ hc) hh ih₁ ih₂
  | call ha hb hd _ ih =>
    exact .call (fun e he => Expr.safe_of_space_le hS e (ha e he)) hb hd ih

/-- **Upper frame by a smaller memory.** A procedure that meets `R` in the first `S` cells meets
it in the whole memory and keeps every cell from `S` on. -/
theorem Meets.space_frame {lim : Limits} {S p d : ℕ} {vals : List ℤ} {μ : ℕ → ℤ} {T : ℕ}
    {R : ℤ → (ℕ → ℤ) → Prop} (hS : S ≤ lim.space)
    (h : Meets { lim with space := S } P p d vals μ T R) :
    ∃ body, P[p]? = some body ∧ ∃ σ' c, Exec lim P d body ⟨frame vals, μ⟩ σ' c ∧ c ≤ T ∧
      R (σ'.loc 0) σ'.mem ∧ SameOn (S ≤ ·) μ σ'.mem := by
  obtain ⟨body, hb, σ', c, he, hc, hR⟩ := h
  exact ⟨body, hb, σ', c, Exec.of_space_le hS he, hc, hR, fun a ha => he.mem_outside a ha⟩

end SpaceMono

section Emod

variable {lim : Limits} {P : Program} {d : ℕ}

/-- **emod with both frames.** `emod(x, M, fr)` has an initialized run (from any live set `r`)
that returns `x % M` and changes only the `log₂(V+1)+2` cells from `fr`. -/
theorem emod_imeets_frame {p : ℕ} (hP : P[p]? = some emodBody) {μ : ℕ → ℤ} {r : Set ℤ}
    {xv : ℤ} {Mo V fr : ℕ} (F : Emod.Pre lim Mo V fr) (hx : |xv| ≤ (V : ℤ)) :
    IMeets lim P p d [xv,(Mo : ℤ),(fr : ℤ)] μ r (emodTime xv.natAbs Mo)
      (fun ret μ' r' => ret = xv%(Mo : ℤ) ∧ SameOutside μ μ' fr (Nat.log 2 (V+1)+2) ∧
        r ⊆ r') := by
  have hS : fr+(Nat.log 2 (V+1)+2) ≤ lim.space := F.free
  have F' : Emod.Pre { lim with space := fr+(Nat.log 2 (V+1)+2) } Mo V fr :=
    ⟨F.mod_pos, le_trans (by exact_mod_cast hS) F.space, F.word, le_rfl⟩
  obtain ⟨body, hb, σ', c, he, hc, ⟨hret, hkept⟩, hup⟩ :=
    Meets.space_frame hS (emod_meets (d := d) (μ := μ) (x := xv) hP F' hx)
  rw [hP, Option.some.injEq] at hb
  subst hb
  obtain ⟨r', hI⟩ := oracleLightEmod_initialized (r := r) he
  refine ⟨emodBody, hP, σ', c, r', hI, hc, hret, fun z hz => ?_, hI.keeps⟩
  rcases hz with hz | hz
  · exact hkept z hz
  · exact hup z hz

/-- **emod, lower frame only** (the shape used by `l2wp_emod_imeets`). -/
theorem emod_imeets {p : ℕ} (hP : P[p]? = some emodBody) {μ : ℕ → ℤ} {r : Set ℤ}
    {xv : ℤ} {Mo V fr : ℕ} (F : Emod.Pre lim Mo V fr) (hx : |xv| ≤ (V : ℤ)) :
    IMeets lim P p d [xv,(Mo : ℤ),(fr : ℤ)] μ r (emodTime xv.natAbs Mo)
      (fun ret μ' r' => ret = xv%(Mo : ℤ) ∧ Kept μ μ' fr ∧ r ⊆ r') :=
  (emod_imeets_frame hP F hx).mono le_rfl fun _ _ _ ⟨h1, h2, h3⟩ =>
    ⟨h1, fun z hz => h2 z (Or.inl hz), h3⟩

end Emod

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, B2 vector, res: the program and its generic run

Body (frame `[lay, e]`):
```
v2 := M(lay+10)                                         -- stop (the pass context)
v3 := M(v2) ; v4 := M(v2+1) ; v5 := M(v2+3) ; v6 := M(v2+4) ; v7 := M(v2+6)   -- n, U, bc, ac, p
v8 := v3·v3 ; v9 := log2(v4+1)                          -- nn, L
v10 := e+1+2·nn ; v11 := v10+v9+2                       -- emod scratch efr, the end f
M(e) := f
for v12 < nn:
  v13 := emod(M(bc+v12), p, efr) ; M(e+1+v12) := v13
  v14 := emod(M(ac+v12), p, efr) ; M(e+1+nn+v12) := v14
v0 := e
```
Every `emod` uses only the `L+2` cells from `efr` (`emod_imeets_frame`), so the run changes only
`[e, f)`. The generic run (`l2wbvResBody_iends`) is stated over abstract data.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Emod

/-! ## The program -/

/-- `x := emod(M(src+j), p, efr) ; M(a) := x`. -/
def l2wbvResHalf (pMod s x : ℕ) (a : Expr) : Stmt :=
  .call pMod [M (v s +' v 12), v 7, v 10] x ;; .store a (v x)

def l2wbvResRound (pMod : ℕ) : Stmt :=
  l2wbvResHalf pMod 5 13 (v 1 +' k 1 +' v 12) ;;
  l2wbvResHalf pMod 6 14 (v 1 +' k 1 +' v 8 +' v 12)

def l2wbvResBody (pLog pMod : ℕ) : Stmt :=
  .set 2 (M (v 0 +' k 10)) ;; .set 3 (M (v 2)) ;; .set 4 (M (v 2 +' k 1)) ;;
  .set 5 (M (v 2 +' k 3)) ;; .set 6 (M (v 2 +' k 4)) ;; .set 7 (M (v 2 +' k 6)) ;;
  .set 8 (v 3 *' v 3) ;; .call pLog [v 4 +' k 1] 9 ;;
  .set 10 (v 1 +' k 1 +' k 2 *' v 8) ;; .set 11 (v 10 +' v 9 +' k 2) ;;
  .store (v 1) (v 11) ;; Stmt.for 12 (v 8) (l2wbvResRound pMod) ;; .set 0 (v 1)

/-- The library `[body, log2, emod]`. -/
def l2wbvResLib (base : ℕ) : Program := [l2wbvResBody (base+1) (base+2), log2Body, emodBody]

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-! ## Helpers -/

/-- `log2` as an initialized run. -/
theorem l2wbv_log2_imeets {p x : ℕ} (hp : P[p]? = some log2Body) {μ : ℕ → ℤ} {r : Set ℤ}
    (hword : ((2*x+2 : ℕ) : ℤ) ≤ lim.word) :
    IMeets lim P p d [(x : ℤ)] μ r (log2Time x)
      (fun ret μ' r' => ret = (Nat.log 2 x : ℤ) ∧ μ' = μ ∧ r ⊆ r') := by
  refine (IMeets.of_meets (Rl := fun _ r' => r ⊆ r') (log2_meets (d := d) hp μ hword) ?_).mono
    le_rfl (fun _ _ _ h => ⟨h.1.1, h.1.2, h.2⟩)
  intro body out t hb he
  rw [hp, Option.some.injEq] at hb
  subst hb
  obtain ⟨r', hI⟩ := oracleNativeInitializedExec_of_noHeapReads (allowed := fun _ => false) he
    (fun _ _ h _ => Bool.noConfusion h) (by decide) r
  exact ⟨r', hI, hI.keeps⟩

/-- `x := M(a) ; s`. -/
theorem IEnds.l2wbvLoadThen {σ : State} {r : Set ℤ} {T x : ℕ} {a : Expr} {s : Stmt}
    {Q : State → Set ℤ → Prop} (z : ℕ) (w : ℤ) (hav : a.val σ = (z : ℤ)) (has : a.Safe lim σ)
    (hz : z < lim.space) (hm : σ.mem z = w) (hreg : oracleNativeRegisterExpr a = true)
    (hl : ((z : ℕ) : ℤ) ∈ r) (hT : a.cost+1+1 ≤ T)
    (h : IEnds lim P d s { σ with loc := Function.update σ.loc x w } r (T-(a.cost+1+1)) Q) :
    IEnds lim P d (.set x (M a) ;; s) σ r T Q :=
  IEnds.setThen w ⟨has,by rw [hav]; exact ⟨by positivity,by exact_mod_cast hz⟩⟩
    (by simp only [Expr.val,hav,Int.toNat_natCast]; exact hm) ⟨reads_reg hreg,by rw [hav]; exact hl⟩
    hT h

theorem l2wbv_natw {z : ℕ} (hsw : (lim.space : ℤ) ≤ lim.word) (hz : z ≤ lim.space) :
    (z : ℤ) ≤ lim.word := by
  have : (z : ℤ) ≤ lim.space := by exact_mod_cast hz
  omega

/-! ## One half round -/

set_option maxHeartbeats 4000000 in
theorem l2wbvResHalf_iends {pMod s x : ℕ} {a : Expr} (hP : P[pMod]? = some emodBody)
    (hd : d < lim.depth) {σ : State} {r : Set ℤ} {src j p efr U dst : ℕ} {w : ℤ}
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (hs : σ.loc s = src) (h12 : σ.loc 12 = j) (h7 : σ.loc 7 = p) (h10 : σ.loc 10 = efr)
    (hm : σ.mem (src+j) = w) (hml : ((src+j : ℕ) : ℤ) ∈ r) (hsp : src+j < lim.space)
    (hw : |w| ≤ (U : ℤ)) (F : Emod.Pre lim p U efr)
    (ha : ∀ σ1 : State, (∀ y, y ≠ x → σ1.loc y = σ.loc y) → a.Safe lim σ1 ∧ a.val σ1 = dst)
    (hreg : oracleNativeRegisterExpr a = true) (hdst : dst < lim.space) :
    IEnds lim P d (l2wbvResHalf pMod s x a) σ r (a.cost+43*Nat.log 2 (U+1)+87)
      fun σ' r' => (∀ y, y ≠ x → σ'.loc y = σ.loc y) ∧
        (∀ z, z ≠ dst → (z < efr ∨ efr+(Nat.log 2 (U+1)+2) ≤ z) → σ'.mem z = σ.mem z) ∧
        σ'.mem dst = w%(p : ℤ) ∧ r ⊆ r' ∧ ((dst : ℕ) : ℤ) ∈ r' := by
  have hwU : w.natAbs ≤ U := by
    have : ((w.natAbs : ℕ) : ℤ) ≤ U := by rw [Int.natCast_natAbs]; exact hw
    exact_mod_cast this
  have hlog : emodTime w.natAbs p ≤ 43*Nat.log 2 (U+1)+77 := by
    have := emodRounds_le (M := p) hwU
    simp only [emodTime]; omega
  have hsjw := l2wbv_natw (z := src+j) hsw hsp.le
  have hv : (M (v s +' v 12)).val σ = w := by
    simp only [Expr.val, Op.eval, hs, h12]
    rw [show ((src : ℤ)+(j : ℤ)).toNat = src+j by omega, hm]
  unfold l2wbvResHalf
  refine IEnds.callThen (hp := emod_imeets_frame (d := d+1) (μ := σ.mem) (r := r) hP F hw)
    ?_ ?_ ?_ hd ?_ ?_
  · intro e he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl|rfl|rfl
    · refine ⟨⟨trivial, trivial, ?_⟩, ?_⟩
      · simp only [Op.eval, Expr.val, hs, h12]; rw [abs_le]; push_cast at hsjw; omega
      · simp only [Limits.Addr, Expr.val, Op.eval, hs, h12]; constructor <;> push_cast <;> omega
    · trivial
    · trivial
  · simp only [List.map_cons, List.map_nil, hv]; simp [Expr.val, h7, h10]
  · intro e he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl|rfl|rfl
    · refine ⟨⟨trivial, trivial⟩, ?_⟩
      simp only [Expr.val, Op.eval, hs, h12]
      exact_mod_cast hml
    · trivial
    · trivial
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]; omega
  rintro ret μ' r' ⟨rfl, hS, hr⟩
  obtain ⟨has, hav⟩ := ha ⟨Function.update σ.loc x (w%(p : ℤ)), μ'⟩
    (fun y hy => by simp [Function.update_of_ne hy])
  refine IEnds.store has trivial (by rw [hav]; exact ⟨by positivity, by exact_mod_cast hdst⟩)
    (reads_reg hreg) trivial
    (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]; omega) ?_
  rw [hav, Int.toNat_natCast]
  refine ⟨fun y hy => by simp [Function.update_of_ne hy], fun z hz hz' => ?_, ?_,
    hr.trans (Set.subset_insert _ _), Set.mem_insert _ _⟩
  · simp only [Function.update_of_ne hz]
    exact hS z hz'
  · simp [Expr.val]

/-! ## One round -/

/-- The invariant of the loop before round `j`. `L = log₂(U+1)`; `efr = e+1+2·nn`. -/
def L2WBVResInv (mem : ℕ → ℤ) (live : Set ℤ) (e bc ac p nn L : ℕ) (B A : ℕ → ℤ) (j : ℕ)
    (σ : State) (r : Set ℤ) : Prop :=
  σ.loc 1 = e ∧ σ.loc 5 = bc ∧ σ.loc 6 = ac ∧ σ.loc 7 = p ∧ σ.loc 8 = nn ∧
  σ.loc 10 = ((e+1+2*nn : ℕ) : ℤ) ∧ live ⊆ r ∧
  (∀ z, (z < e ∨ e+1+2*nn+(L+2) ≤ z) → σ.mem z = mem z) ∧
  σ.mem e = ((e+1+2*nn+(L+2) : ℕ) : ℤ) ∧ ((e : ℕ) : ℤ) ∈ r ∧
  ∀ i < j, σ.mem (e+1+i) = B i%(p : ℤ) ∧ σ.mem (e+1+nn+i) = A i%(p : ℤ) ∧
    ((e+1+i : ℕ) : ℤ) ∈ r ∧ ((e+1+nn+i : ℕ) : ℤ) ∈ r

set_option maxHeartbeats 8000000 in
theorem l2wbvResRound_iends {pMod : ℕ} (hP : P[pMod]? = some emodBody) (hd : d < lim.depth)
    {mem : ℕ → ℤ} {live : Set ℤ} {e bc ac p nn U : ℕ} {B A : ℕ → ℤ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (F : Emod.Pre lim p U (e+1+2*nn))
    (hB : ∀ i < nn, mem (bc+i) = B i ∧ ((bc+i : ℕ) : ℤ) ∈ live ∧ bc+i < e ∧ |B i| ≤ U)
    (hA : ∀ i < nn, mem (ac+i) = A i ∧ ((ac+i : ℕ) : ℤ) ∈ live ∧ ac+i < e ∧ |A i| ≤ U)
    (hf : e+1+2*nn+(Nat.log 2 (U+1)+2) ≤ lim.space)
    (j : ℕ) (σ : State) (r : Set ℤ) (hj : j < nn) (h12 : σ.loc 12 = j)
    (hI : L2WBVResInv mem live e bc ac p nn (Nat.log 2 (U+1)) B A j σ r) :
    IEnds lim P d (l2wbvResRound pMod) σ r (86*Nat.log 2 (U+1)+186) fun σ' r' =>
      σ'.loc 12 = j ∧ L2WBVResInv mem live e bc ac p nn (Nat.log 2 (U+1)) B A (j+1)
        { σ' with loc := Function.update σ'.loc 12 ((j : ℤ)+1) } r' := by
  obtain ⟨i1,i5,i6,i7,i8,i10,iL,iM,iE,iEl,iD⟩ := hI
  obtain ⟨b1,b2,b3,b4⟩ := hB j hj
  obtain ⟨a1,a2,a3,a4⟩ := hA j hj
  unfold l2wbvResRound
  refine IEnds.seq (43*Nat.log 2 (U+1)+92)
    ((l2wbvResHalf_iends (dst := e+1+j) hP hd hsw i5 h12 i7 i10
      (by rw [iM _ (Or.inl b3)]; exact b1) (iL b2) (by omega) b4 F ?_ (by decide)
      (by omega)).mono (by simp only [Expr.cost]; omega) (fun _ _ h => h)) ?_ (by omega)
  · intro σ1 h1
    have e1 : σ1.loc 1 = e := by rw [h1 1 (by omega), i1]
    have e12 : σ1.loc 12 = j := by rw [h1 12 (by omega), h12]
    have := l2wbv_natw (z := e+1+j) hsw (by omega)
    refine ⟨⟨⟨trivial, by simp only [Expr.Safe]; omega, ?_⟩, trivial, ?_⟩, ?_⟩
    · simp only [Expr.val, Op.eval, e1]; rw [abs_le]; push_cast at this; omega
    · simp only [Expr.val, Op.eval, e1, e12]; rw [abs_le]; push_cast at this; omega
    · simp only [Expr.val, Op.eval, e1, e12]; push_cast; ring
  rintro σA rA ⟨hAl, hAm, hAd, hAr, hAdl⟩
  have aloc : ∀ y, y ≠ 13 → σA.loc y = σ.loc y := hAl
  refine (l2wbvResHalf_iends (dst := e+1+nn+j) hP hd hsw (by rw [aloc 6 (by omega), i6])
      (by rw [aloc 12 (by omega), h12]) (by rw [aloc 7 (by omega), i7])
      (by rw [aloc 10 (by omega), i10])
      (by rw [hAm _ (by omega) (Or.inl (by omega)), iM _ (Or.inl a3)]; exact a1)
      (hAr (iL a2)) (by omega) a4 F ?_ (by decide) (by omega)).mono
    (by simp only [Expr.cost]; omega) ?_
  · intro σ1 h1
    have e1 : σ1.loc 1 = e := by rw [h1 1 (by omega), aloc 1 (by omega), i1]
    have e8 : σ1.loc 8 = nn := by rw [h1 8 (by omega), aloc 8 (by omega), i8]
    have e12 : σ1.loc 12 = j := by rw [h1 12 (by omega), aloc 12 (by omega), h12]
    have := l2wbv_natw (z := e+1+nn+j) hsw (by omega)
    push_cast at this
    refine ⟨⟨⟨⟨trivial, by simp only [Expr.Safe]; omega, ?_⟩, trivial, ?_⟩, trivial, ?_⟩, ?_⟩
    · simp only [Expr.val, Op.eval, e1]; rw [abs_le]; omega
    · simp only [Expr.val, Op.eval, e1, e8]; rw [abs_le]; omega
    · simp only [Expr.val, Op.eval, e1, e8, e12]; rw [abs_le]; omega
    · simp only [Expr.val, Op.eval, e1, e8, e12]; push_cast; ring
  rintro σB rB ⟨hBl, hBm, hBd, hBr, hBdl⟩
  have bloc : ∀ y, y ≠ 13 → y ≠ 14 → σB.loc y = σ.loc y := fun y h1 h2 => by
    rw [hBl y h2, aloc y h1]
  have bmem : ∀ z, z ≠ e+1+j → z ≠ e+1+nn+j →
      (z < e+1+2*nn ∨ e+1+2*nn+(Nat.log 2 (U+1)+2) ≤ z) → σB.mem z = σ.mem z :=
    fun z h1 h2 h3 => by rw [hBm z h2 h3, hAm z h1 h3]
  refine ⟨by rw [bloc 12 (by omega) (by omega), h12], ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, iL.trans (hAr.trans hBr), fun z hz => ?_, ?_,
    hBr (hAr iEl), fun i hi => ?_⟩
  · simp [bloc 1 (by omega) (by omega), i1]
  · simp [bloc 5 (by omega) (by omega), i5]
  · simp [bloc 6 (by omega) (by omega), i6]
  · simp [bloc 7 (by omega) (by omega), i7]
  · simp [bloc 8 (by omega) (by omega), i8]
  · simp [bloc 10 (by omega) (by omega), i10]
  · show σB.mem z = mem z
    rw [bmem z (by omega) (by omega) (by omega)]; exact iM z hz
  · show σB.mem e = _
    rw [bmem e (by omega) (by omega) (by omega)]; exact iE
  · show σB.mem (e+1+i) = _ ∧ σB.mem (e+1+nn+i) = _ ∧ _ ∧ _
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt|rfl
    · obtain ⟨d1,d2,d3,d4⟩ := iD i hlt
      refine ⟨by rw [bmem _ (by omega) (by omega) (by omega)]; exact d1,
        by rw [bmem _ (by omega) (by omega) (by omega)]; exact d2, hBr (hAr d3), hBr (hAr d4)⟩
    · refine ⟨by rw [hBm _ (by omega) (Or.inl (by omega))]; exact hAd, hBd, hBr hAdl, hBdl⟩

/-! ## The body -/

/-- The time of the body: `nn·(86L+194)+14L+80`. -/
def l2wbvResTime (nn L : ℕ) : ℕ := nn*(86*L+194)+14*L+80

set_option maxHeartbeats 16000000 in
theorem l2wbvResBody_iends {pLog pMod : ℕ} (hLog : P[pLog]? = some log2Body)
    (hMod : P[pMod]? = some emodBody) (hd : d < lim.depth)
    {mem : ℕ → ℤ} {live : Set ℤ} {lay e stop n U bc ac p : ℕ} {B A : ℕ → ℤ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hW : (4*U+4*p+16 : ℤ) ≤ lim.word) (hp1 : 1 ≤ p)
    (m10 : mem (lay+10) = stop) (l10 : ((lay+10 : ℕ) : ℤ) ∈ live) (hlay : lay+10 < e)
    (m0 : mem stop = n) (m1 : mem (stop+1) = U) (m3 : mem (stop+3) = bc)
    (m4 : mem (stop+4) = ac) (m6 : mem (stop+6) = p)
    (l0 : ((stop : ℕ) : ℤ) ∈ live) (l1 : ((stop+1 : ℕ) : ℤ) ∈ live)
    (l3 : ((stop+3 : ℕ) : ℤ) ∈ live) (l4 : ((stop+4 : ℕ) : ℤ) ∈ live)
    (l6 : ((stop+6 : ℕ) : ℤ) ∈ live) (hstop : stop+6 < e)
    (hB : ∀ i < n*n, mem (bc+i) = B i ∧ ((bc+i : ℕ) : ℤ) ∈ live ∧ bc+i < e ∧ |B i| ≤ U)
    (hA : ∀ i < n*n, mem (ac+i) = A i ∧ ((ac+i : ℕ) : ℤ) ∈ live ∧ ac+i < e ∧ |A i| ≤ U)
    (hf : e+1+2*(n*n)+(Nat.log 2 (U+1)+2) ≤ lim.space) :
    IEnds lim P d (l2wbvResBody pLog pMod) ⟨frame [(lay : ℤ),(e : ℤ)], mem⟩ live
      (l2wbvResTime (n*n) (Nat.log 2 (U+1))) fun σ' r' =>
      σ'.loc 0 = e ∧ live ⊆ r' ∧
      (∀ z, (z < e ∨ e+1+2*(n*n)+(Nat.log 2 (U+1)+2) ≤ z) → σ'.mem z = mem z) ∧
      σ'.mem e = ((e+1+2*(n*n)+(Nat.log 2 (U+1)+2) : ℕ) : ℤ) ∧ ((e : ℕ) : ℤ) ∈ r' ∧
      ∀ i < n*n, σ'.mem (e+1+i) = B i%(p : ℤ) ∧ σ'.mem (e+1+n*n+i) = A i%(p : ℤ) ∧
        ((e+1+i : ℕ) : ℤ) ∈ r' ∧ ((e+1+n*n+i : ℕ) : ℤ) ∈ r' := by
  have wE := l2wbv_natw (z := e+1+2*(n*n)+(Nat.log 2 (U+1)+2)) hsw hf
  push_cast at wE
  have hnn : (0 : ℤ) ≤ (n : ℤ)*n := by positivity
  have wnn : (n : ℤ)*n ≤ lim.word := by
    have := l2wbv_natw (z := n*n) hsw (by omega); push_cast at this; exact this
  have F : Emod.Pre lim p U (e+1+2*(n*n)) := ⟨hp1, hsw, hW, hf⟩
  unfold l2wbvResBody l2wbvResTime
  refine IEnds.l2wbvLoadThen (lay+10) stop (by simp [Expr.val, Op.eval, frame]) (by lp_side [])
    (by omega) m10 (by decide) l10 (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, log2Time]; omega) ?_
  refine IEnds.l2wbvLoadThen stop n (by simp [Expr.val, frame]) trivial (by omega) m0 (by decide)
    l0 (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, log2Time]; omega) ?_
  refine IEnds.l2wbvLoadThen (stop+1) U (by simp [Expr.val, Op.eval, frame, Function.update_apply])
    (by lp_side []) (by omega) m1 (by decide) l1 (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, log2Time]; omega) ?_
  refine IEnds.l2wbvLoadThen (stop+3) bc (by simp [Expr.val, Op.eval, frame, Function.update_apply])
    (by lp_side []) (by omega) m3 (by decide) l3 (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, log2Time]; omega) ?_
  refine IEnds.l2wbvLoadThen (stop+4) ac (by simp [Expr.val, Op.eval, frame, Function.update_apply])
    (by lp_side []) (by omega) m4 (by decide) l4 (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, log2Time]; omega) ?_
  refine IEnds.l2wbvLoadThen (stop+6) p (by simp [Expr.val, Op.eval, frame, Function.update_apply])
    (by lp_side []) (by omega) m6 (by decide) l6 (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, log2Time]; omega) ?_
  refine IEnds.setThen ((n*n : ℕ) : ℤ)
    ⟨trivial, trivial, by simp [Expr.val, Op.eval, frame, Function.update_apply, abs_le]; omega⟩
    (by simp [Expr.val, Op.eval, frame, Function.update_apply]) (reads_reg (by decide))
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, log2Time]; omega) ?_
  refine IEnds.callThen (hp := l2wbv_log2_imeets (d := d+1) (x := U+1) hLog (by push_cast; omega))
    ?_ ?_ ?_ hd ?_ ?_
  · intro y hy
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
    subst hy
    simp [Expr.Safe, Expr.val, Op.eval, frame, Function.update_apply, abs_le]
    omega
  · simp [Expr.val, Op.eval, frame, Function.update_apply]
  · intro y hy
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
    subst hy
    exact reads_reg (by decide)
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost, log2Time]
    omega
  rintro ret μ1 r1 ⟨rfl, hμ1, hr1⟩
  rw [hμ1]
  refine IEnds.setThen ((e+1+2*(n*n) : ℕ) : ℤ)
    (by simp [Expr.Safe, Expr.val, Op.eval, frame, Function.update_apply, abs_le]; omega)
    (by simp [Expr.val, Op.eval, frame, Function.update_apply]; try ring) (reads_reg (by decide))
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, log2Time]; omega) ?_
  refine IEnds.setThen ((e+1+2*(n*n)+(Nat.log 2 (U+1)+2) : ℕ) : ℤ)
    (by simp [Expr.Safe, Expr.val, Op.eval, frame, Function.update_apply, abs_le]; omega)
    (by simp [Expr.val, Op.eval, frame, Function.update_apply]; try ring) (reads_reg (by decide))
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, log2Time]; omega) ?_
  refine IEnds.storeThen e ((e+1+2*(n*n)+(Nat.log 2 (U+1)+2) : ℕ) : ℤ) trivial
    (by simp [Expr.val, frame, Function.update_apply]) trivial
    (by simp [Expr.val, frame, Function.update_apply]) (by omega) trivial trivial
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, log2Time]; omega) ?_
  refine IEnds.seq (Q₁ := fun σ r => L2WBVResInv mem live e bc ac p (n*n) (Nat.log 2 (U+1)) B A
      (n*n) σ r) ((n*n)*(86*Nat.log 2 (U+1)+194)+6) ?_ ?_ (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, log2Time]; omega)
  · refine IEnds.for (L2WBVResInv mem live e bc ac p (n*n) (Nat.log 2 (U+1)) B A) (n*n)
      (86*Nat.log 2 (U+1)+186) ?_ ?_ (fun σ r _ h => h) ?_ (l2wbv_natw hsw (by omega))
      (le_of_eq (by simp only [Expr.cost]; ring))
    · refine ⟨by simp [frame, Function.update_apply], by simp [frame, Function.update_apply],
        by simp [frame, Function.update_apply], by simp [frame, Function.update_apply],
        by simp [frame, Function.update_apply], by simp [frame, Function.update_apply],
        hr1.trans (Set.subset_insert _ _), fun z hz => ?_, by simp, Set.mem_insert _ _,
        fun i hi => absurd hi (Nat.not_lt_zero _)⟩
      show Function.update mem e _ z = mem z
      rw [Function.update_of_ne (by omega)]
    · intro j σ r hj h12 hI
      exact l2wbvResRound_iends hMod hd hsw F hB hA hf j σ r hj h12 hI
    · rintro j σ r hj h12 ⟨-, -, -, -, i8, -⟩
      exact ⟨trivial, by simp [Expr.val, i8], trivial⟩
  · rintro σ r ⟨i1, -, -, -, -, -, iL, iM, iE, iEl, iD⟩
    refine IEnds.set trivial trivial (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, log2Time]; omega) ⟨?_, iL, iM, iE, iEl, iD⟩
    simp [Expr.val, i1]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, `frontierH2Q3D_reduce`: the program and its generic run

Body (frame `[b, ctx, fr]`; `ctx` is the pass context, `fr` the free pointer):
```
v3 := M(ctx) ; v4 := M(ctx+1) ; v7 := M(ctx+6)          -- n, U, p
v8 := v3·v3 ; v9 := log2(v4+1)
v10 := fr+3+3·v8 ; v11 := v10+v9+2                       -- emod scratch efr, the end fr'
M(fr) := fr' ; M(fr+1) := ctx ; M(fr+2) := fr+3          -- the record [fr', ctx, red]
pass m for m = 0,1,2:
  v5 := M(ctx+2+m)                                       -- ab, bc, ac
  v15 := fr+3+m·v8
  for v12 < v8: v13 := emod(M(v5+v12), p, efr) ; M(v15+v12) := v13
v0 := fr
```
Every `emod` writes only the `L+2` cells from `efr` (`emod_imeets_frame`), so the run changes only
`[fr, fr')`.  The half round is `l2wbvResHalf` of the low writer.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Emod

/-! ## The program -/

/-- One matrix: `v5 := M(ctx+2+m)`, `v15 := fr+3+m·nn`, then `nn` emods. -/
def h2q3RedPass (pMod m : ℕ) : Stmt :=
  .set 5 (M (v 1 +' k (2+m))) ;; .set 15 (v 2 +' k 3 +' k m *' v 8) ;;
  Stmt.for 12 (v 8) (l2wbvResHalf pMod 5 13 (v 15 +' v 12))

def h2q3RedBody (pLog pMod : ℕ) : Stmt :=
  .set 3 (M (v 1)) ;; .set 4 (M (v 1 +' k 1)) ;; .set 7 (M (v 1 +' k 6)) ;;
  .set 8 (v 3 *' v 3) ;; .call pLog [v 4 +' k 1] 9 ;;
  .set 10 (v 2 +' k 3 +' k 3 *' v 8) ;; .set 11 (v 10 +' v 9 +' k 2) ;;
  .store (v 2) (v 11) ;; .store (v 2 +' k 1) (v 1) ;; .store (v 2 +' k 2) (v 2 +' k 3) ;;
  h2q3RedPass pMod 0 ;; h2q3RedPass pMod 1 ;; h2q3RedPass pMod 2 ;; .set 0 (v 2)

/-- The library `[body, log2, emod]`. -/
def h2q3RedLib (base : ℕ) : Program := [h2q3RedBody (base+1) (base+2), log2Body, emodBody]

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-! ## One pass -/

/-- The loop invariant of a pass before round `j`: the cells of the table below `dst0+j` hold the
residues. -/
def H2Q3PassInv (mem : ℕ → ℤ) (r0 : Set ℤ) (ctx fr p nn L b dst0 efr : ℕ) (A : ℕ → ℤ) (j : ℕ)
    (σ : State) (r : Set ℤ) : Prop :=
  σ.loc 1 = ctx ∧ σ.loc 2 = fr ∧ σ.loc 5 = b ∧ σ.loc 7 = p ∧ σ.loc 8 = nn ∧
  σ.loc 10 = (efr : ℤ) ∧ σ.loc 15 = dst0 ∧ r0 ⊆ r ∧
  (∀ z, (z < dst0 ∨ (dst0+nn ≤ z ∧ z < efr) ∨ efr+(L+2) ≤ z) → σ.mem z = mem z) ∧
  ∀ i < j, σ.mem (dst0+i) = A i%(p : ℤ) ∧ ((dst0+i : ℕ) : ℤ) ∈ r

set_option maxHeartbeats 8000000 in
theorem h2q3RedRound_iends {pMod : ℕ} (hP : P[pMod]? = some emodBody) (hd : d < lim.depth)
    {mem : ℕ → ℤ} {r0 : Set ℤ} {ctx fr p nn U b dst0 efr : ℕ} {A : ℕ → ℤ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (F : Emod.Pre lim p U efr)
    (hA : ∀ i < nn, mem (b+i) = A i ∧ ((b+i : ℕ) : ℤ) ∈ r0 ∧ b+i < dst0 ∧ |A i| ≤ U)
    (hdst : dst0+nn ≤ efr) (hf : efr+(Nat.log 2 (U+1)+2) ≤ lim.space)
    (j : ℕ) (σ : State) (r : Set ℤ) (hj : j < nn) (h12 : σ.loc 12 = j)
    (hI : H2Q3PassInv mem r0 ctx fr p nn (Nat.log 2 (U+1)) b dst0 efr A j σ r) :
    IEnds lim P d (l2wbvResHalf pMod 5 13 (v 15 +' v 12)) σ r (43*Nat.log 2 (U+1)+93)
      fun σ' r' => σ'.loc 12 = j ∧ H2Q3PassInv mem r0 ctx fr p nn (Nat.log 2 (U+1)) b dst0 efr A
        (j+1) { σ' with loc := Function.update σ'.loc 12 ((j : ℤ)+1) } r' := by
  obtain ⟨i1,i2,i5,i7,i8,i10,i15,iL,iM,iD⟩ := hI
  obtain ⟨b1,b2,b3,b4⟩ := hA j hj
  have wd := l2wbv_natw (z := dst0+j) hsw (by omega)
  refine (l2wbvResHalf_iends (dst := dst0+j) hP hd hsw i5 h12 i7 i10
    (by rw [iM _ (Or.inl b3)]; exact b1) (iL b2) (by omega) b4 F ?_ (by decide) (by omega)).mono
    (by simp only [Expr.cost]; omega) ?_
  · intro σ1 h1
    have e15 : σ1.loc 15 = dst0 := by rw [h1 15 (by omega), i15]
    have e12 : σ1.loc 12 = j := by rw [h1 12 (by omega), h12]
    push_cast at wd
    refine ⟨⟨trivial, trivial, ?_⟩, ?_⟩
    · simp only [Expr.val, Op.eval, e15, e12]; rw [abs_le]; omega
    · simp only [Expr.val, Op.eval, e15, e12]; push_cast; ring
  · rintro σ' r' ⟨hl, hm, hdv, hr, hdl⟩
    refine ⟨by rw [hl 12 (by omega), h12], ?_⟩
    refine ⟨by simpa [hl 1 (by omega)] using i1, by simpa [hl 2 (by omega)] using i2,
      by simpa [hl 5 (by omega)] using i5, by simpa [hl 7 (by omega)] using i7,
      by simpa [hl 8 (by omega)] using i8, by simpa [hl 10 (by omega)] using i10,
      by simpa [hl 15 (by omega)] using i15, iL.trans hr, fun z hz => ?_, fun i hi => ?_⟩
    · show σ'.mem z = mem z
      rw [hm z (by omega) (by omega)]; exact iM z hz
    · show σ'.mem (dst0+i) = _ ∧ _
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt|rfl
      · obtain ⟨d1,d2⟩ := iD i hlt
        exact ⟨by rw [hm _ (by omega) (by omega)]; exact d1, hr d2⟩
      · exact ⟨hdv, hdl⟩

/-- The time of a pass. -/
def h2q3RedPassTime (nn L : ℕ) : ℕ := nn*(43*L+101)+40

set_option maxHeartbeats 8000000 in
theorem h2q3RedPass_iends {pMod : ℕ} (hP : P[pMod]? = some emodBody) (hd : d < lim.depth)
    {σ : State} {r : Set ℤ} {ctx fr p nn U b efr m : ℕ} {A : ℕ → ℤ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (F : Emod.Pre lim p U efr) (hm3 : m < 3)
    (hefr : efr = fr+3+3*nn)
    (i1 : σ.loc 1 = ctx) (i2 : σ.loc 2 = fr) (i7 : σ.loc 7 = p) (i8 : σ.loc 8 = nn)
    (i10 : σ.loc 10 = (efr : ℤ))
    (hctx : σ.mem (ctx+2+m) = b ∧ ((ctx+2+m : ℕ) : ℤ) ∈ r ∧ ctx+2+m < fr)
    (hA : ∀ i < nn, σ.mem (b+i) = A i ∧ ((b+i : ℕ) : ℤ) ∈ r ∧ b+i < fr ∧ |A i| ≤ U)
    (hf : efr+(Nat.log 2 (U+1)+2) ≤ lim.space) :
    IEnds lim P d (h2q3RedPass pMod m) σ r (h2q3RedPassTime nn (Nat.log 2 (U+1)))
      fun σ' r' => σ'.loc 1 = ctx ∧ σ'.loc 2 = fr ∧ σ'.loc 7 = p ∧ σ'.loc 8 = nn ∧
        σ'.loc 10 = (efr : ℤ) ∧ r ⊆ r' ∧
        (∀ z, (z < fr+3+m*nn ∨ (fr+3+m*nn+nn ≤ z ∧ z < efr) ∨ efr+(Nat.log 2 (U+1)+2) ≤ z) →
          σ'.mem z = σ.mem z) ∧
        ∀ i < nn, σ'.mem (fr+3+m*nn+i) = A i%(p : ℤ) ∧ ((fr+3+m*nn+i : ℕ) : ℤ) ∈ r' := by
  have hmn : m*nn+nn ≤ 3*nn := by nlinarith
  have wE := l2wbv_natw (z := efr+(Nat.log 2 (U+1)+2)) hsw hf
  push_cast at wE
  obtain ⟨c1, c2, c3⟩ := hctx
  unfold h2q3RedPass h2q3RedPassTime
  refine IEnds.l2wbvLoadThen (ctx+2+m) b (by simp [Expr.val, Op.eval, i1]; ring)
    (by lp_side []) (by omega) c1 (by simp [oracleNativeRegisterExpr]) c2
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) ?_
  have wd0 := l2wbv_natw (z := fr+3+m*nn) hsw (by omega)
  have wd3 : ((fr+3+m*nn : ℕ) : ℤ) = (fr : ℤ)+3+(m : ℤ)*nn := by push_cast; ring
  have hmn' : (m : ℤ)*nn+nn ≤ 3*nn := by exact_mod_cast hmn
  have hmz : (0 : ℤ) ≤ (m : ℤ)*nn := by positivity
  refine IEnds.setThen ((fr+3+m*nn : ℕ) : ℤ)
    (by simp [Expr.Safe, Expr.val, Op.eval, Function.update_apply, i2, i8, abs_le]
        push_cast at wd0 ⊢; omega)
    (by simp [Expr.val, Op.eval, Function.update_apply, i2, i8]; try (push_cast; ring))
    (reads_reg (by simp [oracleNativeRegisterExpr]))
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) ?_
  refine IEnds.for (H2Q3PassInv σ.mem r ctx fr p nn (Nat.log 2 (U+1)) b (fr+3+m*nn) efr A) nn
    (43*Nat.log 2 (U+1)+93) ?_ ?_ ?_ ?_ (l2wbv_natw hsw (by omega)) ?_
  · refine ⟨by simp [i1, Function.update_apply], by simp [i2, Function.update_apply],
      by simp [Function.update_apply], by simp [i7, Function.update_apply],
      by simp [i8, Function.update_apply], by simp [i10, Function.update_apply],
      by simp [Function.update_apply], fun z hz => hz, fun z hz => ?_, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    · rfl
  · intro j σ' r' hj h12 hI
    refine h2q3RedRound_iends hP hd (mem := σ.mem) (r0 := r) hsw F ?_ ?_ hf j σ' r' hj h12 hI
    · intro i hi
      obtain ⟨a1, a2, a3, a4⟩ := hA i hi
      exact ⟨a1, a2, by omega, a4⟩
    · omega
  · rintro σ' r' h8 ⟨j1, j2, j5, j7, j8, j10, j15, jL, jM, jD⟩
    refine ⟨j1, j2, j7, j8, j10, jL, fun z hz => jM z hz, jD⟩
  · rintro j σ' r' hj h12 ⟨-, -, -, -, i8', -⟩
    refine ⟨trivial, by simp [Expr.val, i8'], trivial⟩
  · simp only [Expr.cost]
    have e : nn*(1+(43*Nat.log 2 (U+1)+93)+7) = nn*(43*Nat.log 2 (U+1)+101) := by ring
    omega

/-! ## The body -/

/-- The invariant between the passes: the record is written, the first `k·nn` table cells hold
the residues, everything below `fr` is untouched. -/
def H2Q3RedInv (mem : ℕ → ℤ) (live : Set ℤ) (ctx fr p nn L : ℕ) (A : ℕ → ℤ) (k : ℕ)
    (σ : State) (r : Set ℤ) : Prop :=
  σ.loc 1 = ctx ∧ σ.loc 2 = fr ∧ σ.loc 7 = p ∧ σ.loc 8 = nn ∧
  σ.loc 10 = ((fr+3+3*nn : ℕ) : ℤ) ∧ live ⊆ r ∧ (∀ z < fr, σ.mem z = mem z) ∧
  σ.mem fr = ((fr+3+3*nn+(L+2) : ℕ) : ℤ) ∧ σ.mem (fr+1) = ctx ∧ σ.mem (fr+2) = ((fr+3 : ℕ) : ℤ) ∧
  ((fr : ℕ) : ℤ) ∈ r ∧ ((fr+1 : ℕ) : ℤ) ∈ r ∧ ((fr+2 : ℕ) : ℤ) ∈ r ∧
  ∀ t < k*nn, σ.mem (fr+3+t) = A t%(p : ℤ) ∧ ((fr+3+t : ℕ) : ℤ) ∈ r

set_option maxHeartbeats 8000000 in
theorem h2q3RedStep_iends {pMod : ℕ} (hP : P[pMod]? = some emodBody) (hd : d < lim.depth)
    {mem : ℕ → ℤ} {live : Set ℤ} {ctx fr p nn U : ℕ} {A : ℕ → ℤ} {bs : ℕ → ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (F : Emod.Pre lim p U (fr+3+3*nn))
    (hbase : ∀ m < 3, mem (ctx+2+m) = (bs m : ℤ) ∧ ((ctx+2+m : ℕ) : ℤ) ∈ live ∧ ctx+2+m < fr)
    (hB : ∀ m < 3, ∀ i < nn, mem (bs m+i) = A (m*nn+i) ∧ ((bs m+i : ℕ) : ℤ) ∈ live ∧
      bs m+i < fr ∧ |A (m*nn+i)| ≤ U)
    (hf : fr+3+3*nn+(Nat.log 2 (U+1)+2) ≤ lim.space)
    (m : ℕ) (hm : m < 3) (σ : State) (r : Set ℤ)
    (hI : H2Q3RedInv mem live ctx fr p nn (Nat.log 2 (U+1)) A m σ r) :
    IEnds lim P d (h2q3RedPass pMod m) σ r (h2q3RedPassTime nn (Nat.log 2 (U+1)))
      (H2Q3RedInv mem live ctx fr p nn (Nat.log 2 (U+1)) A (m+1)) := by
  obtain ⟨i1,i2,i7,i8,i10,iL,iM,iR0,iR1,iR2,iL0,iL1,iL2,iT⟩ := hI
  obtain ⟨c1,c2,c3⟩ := hbase m hm
  refine (h2q3RedPass_iends (A := fun i => A (m*nn+i)) (b := bs m) hP hd hsw F hm rfl i1 i2 i7 i8 i10
    ⟨by rw [iM _ c3]; exact c1, iL c2, c3⟩ (fun i hi => ?_) hf).mono le_rfl ?_
  · obtain ⟨a1,a2,a3,a4⟩ := hB m hm i hi
    exact ⟨by rw [iM _ a3]; exact a1, iL a2, a3, a4⟩
  · rintro σ' r' ⟨j1,j2,j7,j8,j10,jL,jM,jD⟩
    have hmn : m*nn+nn ≤ 3*nn := by nlinarith
    have hfm : ∀ z, (z < fr+3+m*nn) → σ'.mem z = σ.mem z := fun z hz => jM z (Or.inl hz)
    refine ⟨j1,j2,j7,j8,j10,iL.trans jL,fun z hz => ?_,?_,?_,?_,?_,?_,?_,fun t ht => ?_⟩
    · rw [hfm z (by omega)]; exact iM z hz
    · rw [hfm _ (by omega)]; exact iR0
    · rw [hfm _ (by omega)]; exact iR1
    · rw [hfm _ (by omega)]; exact iR2
    · exact jL iL0
    · exact jL iL1
    · exact jL iL2
    · rcases Nat.lt_or_ge t (m*nn) with h|h
      · have h' : t < m*nn := h
        obtain ⟨e1,e2⟩ := iT t h'
        exact ⟨by rw [hfm _ (by omega)]; exact e1, jL e2⟩
      · have h2 : (m+1)*nn = m*nn+nn := by ring
        obtain ⟨e1,e2⟩ := jD (t-m*nn) (by omega)
        have : fr+3+m*nn+(t-m*nn) = fr+3+t := by omega
        rw [this] at e1 e2
        exact ⟨by rw [e1]; congr 2; omega, e2⟩

/-- The time of the body. -/
def h2q3RedTime (nn L : ℕ) : ℕ := 3*h2q3RedPassTime nn L+14*L+200

set_option maxHeartbeats 16000000 in
theorem h2q3RedBody_iends {pLog pMod : ℕ} (hLog : P[pLog]? = some log2Body)
    (hMod : P[pMod]? = some emodBody) (hd : d < lim.depth)
    {mem : ℕ → ℤ} {live : Set ℤ} {b ctx fr n U p : ℕ} {A : ℕ → ℤ} {bs : ℕ → ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hW : (4*U+4*p+16 : ℤ) ≤ lim.word) (hp1 : 1 ≤ p)
    (hctx : ctx+14 ≤ fr)
    (m0 : mem ctx = n) (m1 : mem (ctx+1) = U) (m6 : mem (ctx+6) = p)
    (l0 : ((ctx : ℕ) : ℤ) ∈ live) (l1 : ((ctx+1 : ℕ) : ℤ) ∈ live) (l6 : ((ctx+6 : ℕ) : ℤ) ∈ live)
    (hbase : ∀ m < 3, mem (ctx+2+m) = (bs m : ℤ) ∧ ((ctx+2+m : ℕ) : ℤ) ∈ live ∧ ctx+2+m < fr)
    (hB : ∀ m < 3, ∀ i < n*n, mem (bs m+i) = A (m*(n*n)+i) ∧ ((bs m+i : ℕ) : ℤ) ∈ live ∧
      bs m+i < fr ∧ |A (m*(n*n)+i)| ≤ U)
    (hf : fr+3+3*(n*n)+(Nat.log 2 (U+1)+2) ≤ lim.space) :
    IEnds lim P d (h2q3RedBody pLog pMod) ⟨frame [(b : ℤ),(ctx : ℤ),(fr : ℤ)], mem⟩ live
      (h2q3RedTime (n*n) (Nat.log 2 (U+1))) fun σ' r' =>
      σ'.loc 0 = fr ∧ live ⊆ r' ∧ (∀ z < fr, σ'.mem z = mem z) ∧
      σ'.mem fr = ((fr+3+3*(n*n)+(Nat.log 2 (U+1)+2) : ℕ) : ℤ) ∧ σ'.mem (fr+1) = ctx ∧
      σ'.mem (fr+2) = ((fr+3 : ℕ) : ℤ) ∧ ((fr : ℕ) : ℤ) ∈ r' ∧ ((fr+1 : ℕ) : ℤ) ∈ r' ∧
      ((fr+2 : ℕ) : ℤ) ∈ r' ∧
      ∀ t < 3*(n*n), σ'.mem (fr+3+t) = A t%(p : ℤ) ∧ ((fr+3+t : ℕ) : ℤ) ∈ r' := by
  have wE := l2wbv_natw (z := fr+3+3*(n*n)+(Nat.log 2 (U+1)+2)) hsw hf
  push_cast at wE
  have hnn : (0 : ℤ) ≤ (n : ℤ)*n := by positivity
  have F : Emod.Pre lim p U (fr+3+3*(n*n)) := ⟨hp1, hsw, hW, hf⟩
  unfold h2q3RedBody h2q3RedTime
  have cst : ∀ c : ℕ, c ≤ 12 → c+1+1 ≤ 14 := fun c h => by omega
  refine IEnds.l2wbvLoadThen ctx n (by simp [Expr.val, frame]) trivial (by omega) m0 (by decide)
    l0 (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, log2Time]; omega) ?_
  refine IEnds.l2wbvLoadThen (ctx+1) U (by simp [Expr.val, Op.eval, frame, Function.update_apply])
    (by lp_side []) (by omega) m1 (by decide) l1
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, log2Time]; omega) ?_
  refine IEnds.l2wbvLoadThen (ctx+6) p (by simp [Expr.val, Op.eval, frame, Function.update_apply])
    (by lp_side []) (by omega) m6 (by decide) l6
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, log2Time]; omega) ?_
  refine IEnds.setThen ((n*n : ℕ) : ℤ)
    ⟨trivial, trivial, by simp [Expr.val, Op.eval, frame, Function.update_apply, abs_le]; omega⟩
    (by simp [Expr.val, Op.eval, frame, Function.update_apply]) (reads_reg (by decide))
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, log2Time]; omega) ?_
  refine IEnds.callThen (hp := l2wbv_log2_imeets (d := d+1) (x := U+1) hLog (by push_cast; omega))
    ?_ ?_ ?_ hd ?_ ?_
  · intro y hy
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
    subst hy
    simp [Expr.Safe, Expr.val, Op.eval, frame, Function.update_apply, abs_le]
    omega
  · simp [Expr.val, Op.eval, frame, Function.update_apply]
  · intro y hy
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
    subst hy
    exact reads_reg (by decide)
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost, log2Time]
    omega
  rintro ret μ1 r1 ⟨rfl, hμ1, hr1⟩
  rw [hμ1]
  refine IEnds.setThen ((fr+3+3*(n*n) : ℕ) : ℤ)
    (by simp [Expr.Safe, Expr.val, Op.eval, frame, Function.update_apply, abs_le]
        push_cast at wE ⊢; omega)
    (by simp [Expr.val, Op.eval, frame, Function.update_apply]; try (push_cast; ring))
    (reads_reg (by simp [oracleNativeRegisterExpr]))
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, log2Time]; omega) ?_
  refine IEnds.setThen ((fr+3+3*(n*n)+(Nat.log 2 (U+1)+2) : ℕ) : ℤ)
    (by simp [Expr.Safe, Expr.val, Op.eval, frame, Function.update_apply, abs_le]
        push_cast at wE ⊢; omega)
    (by simp [Expr.val, Op.eval, frame, Function.update_apply]; try (push_cast; ring))
    (reads_reg (by simp [oracleNativeRegisterExpr]))
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, log2Time]; omega) ?_
  have hfs : fr < lim.space := by omega
  refine IEnds.storeThen fr ((fr+3+3*(n*n)+(Nat.log 2 (U+1)+2) : ℕ) : ℤ) trivial
    (by simp [Expr.val, frame, Function.update_apply]) trivial
    (by simp [Expr.val, frame, Function.update_apply]; try (push_cast; ring)) hfs trivial trivial
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, log2Time]; omega) ?_
  refine IEnds.storeThen (fr+1) (ctx : ℤ)
    (by simp [Expr.Safe, Expr.val, Op.eval, frame, Function.update_apply, abs_le]
        push_cast at wE ⊢; omega)
    (by simp [Expr.val, Op.eval, frame, Function.update_apply]) trivial
    (by simp [Expr.val, frame, Function.update_apply]) (by omega)
    (reads_reg (by simp [oracleNativeRegisterExpr])) (reads_reg (by decide))
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, log2Time]; omega) ?_
  refine IEnds.storeThen (fr+2) ((fr+3 : ℕ) : ℤ)
    (by simp [Expr.Safe, Expr.val, Op.eval, frame, Function.update_apply, abs_le]
        push_cast at wE ⊢; omega)
    (by simp [Expr.val, Op.eval, frame, Function.update_apply])
    (by simp [Expr.Safe, Expr.val, Op.eval, frame, Function.update_apply, abs_le]
        push_cast at wE ⊢; omega)
    (by simp [Expr.val, Op.eval, frame, Function.update_apply]) (by omega)
    (reads_reg (by simp [oracleNativeRegisterExpr])) (reads_reg (by simp [oracleNativeRegisterExpr]))
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, log2Time]; omega) ?_
  have hbf : ∀ z < fr, z ≠ fr ∧ z ≠ fr+1 ∧ z ≠ fr+2 := fun z hz => ⟨by omega, by omega, by omega⟩
  refine IEnds.seq (h2q3RedPassTime (n*n) (Nat.log 2 (U+1)))
    (h2q3RedStep_iends hMod hd hsw F hbase hB hf 0 (by norm_num) _ _ ?_) ?_
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, log2Time]; omega)
  · refine ⟨by simp [frame, Function.update_apply], by simp [frame, Function.update_apply],
      by simp [frame, Function.update_apply], by simp [frame, Function.update_apply],
      by simp [frame, Function.update_apply], ?_, fun z hz => ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      fun t ht => absurd ht (by simp)⟩
    · exact hr1.trans (by intro z hz; simp only [Set.mem_insert_iff]; right; right; right; exact hz)
    · have := hbf z hz
      simp [Function.update_apply, this.1, this.2.1, this.2.2]
    · simp [Function.update_apply]
    · simp [Function.update_apply]
    · simp [Function.update_apply]
    · simp
    · simp
    · simp
  rintro σ1 r1 h1
  refine IEnds.seq (h2q3RedPassTime (n*n) (Nat.log 2 (U+1)))
    (h2q3RedStep_iends hMod hd hsw F hbase hB hf 1 (by norm_num) _ _ h1) ?_
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, log2Time]; omega)
  rintro σ2 r2 h2
  refine IEnds.seq (h2q3RedPassTime (n*n) (Nat.log 2 (U+1)))
    (h2q3RedStep_iends hMod hd hsw F hbase hB hf 2 (by norm_num) _ _ h2) ?_
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, log2Time]; omega)
  rintro σ3 r3 ⟨j1,j2,j7,j8,j10,jL,jM,jR0,jR1,jR2,jL0,jL1,jL2,jT⟩
  refine IEnds.set trivial (reads_reg (by decide))
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, log2Time]; omega) ?_
  refine ⟨by simp [Expr.val, j2], jL, jM, jR0, jR1, jR2, jL0, jL1, jL2, jT⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2': `frontierH2Q3D_reduce`

The stage `h2QStart → H2Q3DRed`.
It emods each of the `3n²` entries of `ab, bc, ac` once (`emod_imeets_frame`) into the table
`red = fr+3`, below the record `[fr', ctx, red]` at `fr`; the `emod` scratch `[fr+3+3n², fr')`
closes the segment. Cells below `fr` are unchanged.

* clock `3·(n²(43L+101)+40)+14L+200 ≤ 500·(h2EnvU+1)`, `L = log₂(U+1)`;
* need: word `4U+4p+16` (`Emod.Pre`), cells `3n²+L+5`, depth `1`.
-/

set_option linter.unusedSimpArgs false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

def h2q3ReduceWord (pars : List ℕ) : ℕ := 4*parU pars+4*(pars[3]?.getD 0)+16

def h2q3ReduceCells (pars : List ℕ) : ℕ :=
  3*(parN pars*parN pars)+Nat.log 2 (parU pars+1)+5

def h2q3ReduceNeed (pars : List ℕ) : Need :=
  { word := h2q3ReduceWord pars, cells := h2q3ReduceCells pars, depth := 1 }

theorem h2q3r_get_le (pars : List ℕ) (i : ℕ) : (pars[i]?.getD 0)+1 ≤ (pars.map (·+1)).prod := by
  induction pars generalizing i with
  | nil => simp
  | cons a ps ih =>
    have hpos : 0 < (ps.map (·+1)).prod := List.prod_pos (by simp)
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.getD_some, List.map_cons, List.prod_cons]
      exact Nat.le_mul_of_pos_right _ hpos
    | succ i =>
      simp only [List.getElem?_cons_succ, List.map_cons, List.prod_cons]
      have := ih i
      nlinarith

theorem h2q3ReduceNeed_poly : PolyNeedN h2q3ReduceNeed := by
  refine ⟨5, 3, fun pars => ⟨?_, ?_, ?_⟩⟩
  · have hU := h2q3r_get_le pars 1
    have hP := h2q3r_get_le pars 3
    change parU pars+1 ≤ _ at hU
    show h2q3ReduceWord pars ≤ polyBound 5 3 pars
    unfold h2q3ReduceWord polyBound
    have hQ : 1 ≤ (pars.map (·+1)).prod := by omega
    have hQ3 := Nat.le_self_pow (n := 3) (by norm_num) ((pars.map (·+1)).prod)
    omega
  · have hN := h2q3r_get_le pars 0
    have hU := h2q3r_get_le pars 1
    have hl := Nat.log_le_self 2 (parU pars+1)
    change parN pars+1 ≤ _ at hN
    change parU pars+1 ≤ _ at hU
    show h2q3ReduceCells pars ≤ polyBound 5 3 pars
    unfold h2q3ReduceCells polyBound
    generalize (pars.map (·+1)).prod = Q at hN hU
    generalize parN pars = N at hN
    generalize Nat.log 2 (parU pars+1) = L at hl
    generalize parU pars = U at hU hl
    have hQ : 1 ≤ Q := by omega
    have h3 : Q*Q ≤ Q^3 := by nlinarith [Nat.pow_succ Q 2]
    have h4 : N*N ≤ Q*Q := Nat.mul_le_mul (by omega) (by omega)
    have h5 : Q ≤ Q*Q := Nat.le_mul_self Q
    norm_num
    nlinarith
  · have := h2Q_polyBound_pos 5 3 pars
    show 1 ≤ polyBound 5 3 pars
    omega

/-- The three matrix bases `ab, bc, ac`. -/
def h2q3Bases (x : OracleInst) (m : ℕ) : ℕ := [x.ab, x.bc, x.ac].getD m 0

/-- The flattened source: entry `t` is the `(t % n²)`-th entry of matrix `t / n²`. -/
def h2q3Flat (x : OracleInst) (source : ℕ → ℤ) (t : ℕ) : ℤ :=
  source (h2q3Bases x (t/(x.n*x.n))+t%(x.n*x.n))

theorem h2q3Flat_mul_add (x : OracleInst) (source : ℕ → ℤ) {m i : ℕ} (hn : 0 < x.n*x.n)
    (hi : i < x.n*x.n) : h2q3Flat x source (m*(x.n*x.n)+i) = source (h2q3Bases x m+i) := by
  unfold h2q3Flat
  have h1 : (m*(x.n*x.n)+i)/(x.n*x.n) = m := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hi, Nat.zero_add]
  have h2 : (m*(x.n*x.n)+i)%(x.n*x.n) = i := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
  rw [h1, h2]

set_option maxHeartbeats 16000000 in
/-- (reduce, native S/M) `3n²` calls of `emod` into the table `red`. -/
def h2q3ReduceStage (ps : PlanStage) : H2QStage (h2QStart ps) (H2Q3DRed ps) where
  lib := h2q3RedLib
  entry := 0
  K := 500
  N := 0
  g := fun _ => 0
  need := h2q3ReduceNeed
  need_poly := h2q3ReduceNeed_poly
  spec base P hInst lim d x _ hp hn source plan b hb mem live r fr hPre hNeed := by
    have hPre' : fr = r+14 ∧ H2QCtxOk ps lim x hp hn source plan b mem live r := hPre
    obtain ⟨hfr, hCtxOk⟩ := hPre'
    have hCtx0 := hCtxOk
    obtain ⟨fr0, stop, hIn⟩ := hCtxOk
    obtain ⟨⟨hF, -, -, hFS⟩, -, hStop, hSeg, hSpan, -⟩ := hIn
    have hTri := hF.pre.1
    have hp1 : 1 ≤ x.p := hF.pre.2.2.2
    have hn1 : 1 ≤ x.n := hn
    have hnn : 0 < x.n*x.n := Nat.mul_pos hn hn
    have hfree : fr0 ≤ freeBase x hp fr0 := by
      simp only [freeBase, descBase, powersBase, loBase]; omega
    have hloB : fr0 ≤ loBase x fr0 := by simp only [loBase]; omega
    -- the library
    have hb0 : P[base+0]? = some (h2q3RedBody (base+1) (base+2)) := by
      rw [hInst 0 (by simp [h2q3RedLib])]; simp [h2q3RedLib]
    have hb1 : P[base+1]? = some log2Body := by
      rw [hInst 1 (by simp [h2q3RedLib])]; simp [h2q3RedLib]
    have hb2 : P[base+2]? = some emodBody := by
      rw [hInst 2 (by simp [h2q3RedLib])]; simp [h2q3RedLib]
    -- the pass context
    have cx : ∀ i (hi : i < 14), mem (r+i) = (passContext x hp fr0 stop)[i]'(by
        simpa [passContext, slabArgVals, foldedScratchOracleTask] using hi) := fun i hi => hSeg i _
    have c0 : mem r = (x.n : ℤ) := by
      simpa [passContext, slabArgVals, foldedScratchOracleTask] using cx 0 (by norm_num)
    have c1 : mem (r+1) = (x.U : ℤ) := by
      simpa [passContext, slabArgVals, foldedScratchOracleTask] using cx 1 (by norm_num)
    have c6 : mem (r+6) = (x.p : ℤ) := by
      simpa [passContext, slabArgVals, foldedScratchOracleTask] using cx 6 (by norm_num)
    have cB : ∀ m < 3, mem (r+2+m) = (h2q3Bases x m : ℤ) := by
      intro m hm
      have := cx (2+m) (by omega)
      rw [← Nat.add_assoc] at this
      interval_cases m <;>
        simpa [passContext, slabArgVals, foldedScratchOracleTask, h2q3Bases] using this
    have lc : ∀ i < 14, ((r+i : ℕ) : ℤ) ∈ live := fun i hi => by
      have := hSpan i (by positivity) (by exact_mod_cast hi); push_cast; exact this
    have hBL : ∀ m < 3, ((r+2+m : ℕ) : ℤ) ∈ live := fun m hm => by
      have := lc (2+m) (by omega); rwa [← Nat.add_assoc] at this
    -- the input matrices
    have hIL : ∀ z < fr0, ((z : ℕ) : ℤ) ∈ live := fun z hz =>
      hF.input_live ⟨by positivity, by exact_mod_cast hz⟩
    have hMat : ∀ m < 3, ∀ i < x.n*x.n, mem (h2q3Bases x m+i) = h2q3Flat x source (m*(x.n*x.n)+i) ∧
        ((h2q3Bases x m+i : ℕ) : ℤ) ∈ live ∧ h2q3Bases x m+i < fr ∧
        |h2q3Flat x source (m*(x.n*x.n)+i)| ≤ (x.U : ℤ) := by
      intro m hm i hi
      rw [h2q3Flat_mul_add x source hnn hi]
      have hb : h2q3Bases x m+i < fr0 ∧ |source (h2q3Bases x m+i)| ≤ (x.U : ℤ) := by
        interval_cases m
        · have hb := hTri.belowAB
          refine ⟨by simp only [h2q3Bases]; simp; omega, ?_⟩
          have hl : i < x.AB.length := by rw [hTri.lenAB]; exact hi
          have := hTri.segAB i hl
          simp only [h2q3Bases, List.getD_cons_zero]
          rw [this]; exact hTri.leAB _ (List.getElem_mem hl)
        · have hb := hTri.belowBC
          refine ⟨by simp only [h2q3Bases]; simp; omega, ?_⟩
          have hl : i < x.BC.length := by rw [hTri.lenBC]; exact hi
          have := hTri.segBC i hl
          simp only [h2q3Bases, List.getD_cons_succ, List.getD_cons_zero]
          rw [this]; exact hTri.leBC _ (List.getElem_mem hl)
        · have hb := hTri.belowAC
          refine ⟨by simp only [h2q3Bases]; simp; omega, ?_⟩
          have hl : i < x.AC.length := by rw [hTri.lenAC]; exact hi
          have := hTri.segAC i hl
          simp only [h2q3Bases, List.getD_cons_succ, List.getD_cons_zero]
          rw [this]; exact hTri.leAC _ (List.getElem_mem hl)
      refine ⟨hF.kept _ (by omega), hIL _ hb.1, by omega, hb.2⟩
    -- resources
    have hW : (4*x.U+4*x.p+16 : ℤ) ≤ lim.word := by
      have : ((h2q3ReduceWord (foldedScratchOracleTask.pars x) : ℕ) : ℤ) ≤ lim.word := hNeed.word
      simp [h2q3ReduceWord, foldedScratchOracleTask, oracleTask, parU] at this
      exact_mod_cast this
    have hCe : (h2q3ReduceNeed (foldedScratchOracleTask.pars x)).cells =
        3*(x.n*x.n)+Nat.log 2 (x.U+1)+5 := rfl
    have hf : fr+3+3*(x.n*x.n)+(Nat.log 2 (x.U+1)+2) ≤ lim.space := by
      have := hNeed.cells; rw [hCe] at this; omega
    have hsw := hNeed.space
    have hdep : d < lim.depth := by
      have := hNeed.depth
      have h1 : (h2q3ReduceNeed (foldedScratchOracleTask.pars x)).depth = 1 := rfl
      omega
    have key := h2q3RedBody_iends (P := P) (d := d) (b := b) (ctx := r) (fr := fr) (n := x.n)
      (U := x.U) (p := x.p) (mem := mem) (live := live) (A := h2q3Flat x source)
      (bs := h2q3Bases x) hb1 hb2 hdep hsw hW hp1 (by omega) c0 c1 c6
      (lc 0 (by norm_num)) (lc 1 (by norm_num)) (lc 6 (by norm_num))
      (fun m hm => ⟨cB m hm, hBL m hm, by omega⟩)
      hMat hf
    obtain ⟨σ', t, live', hex, ht, q0, qL, qM, qR0, qR1, qR2, qL0, qL1, qL2, qT⟩ := key
    have hEnv : h2EnvU (foldedScratchOracleTask.pars x) =
        x.n*x.n*Nat.log 2 (x.U+1)+x.n*x.n := by
      simp only [h2EnvU, parN, parU, foldedScratchOracleTask, oracleTask, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some]
      ring
    have hT : h2q3RedTime (x.n*x.n) (Nat.log 2 (x.U+1)) ≤
        500*(h2EnvU (foldedScratchOracleTask.pars x)+1) := by
      rw [hEnv]
      unfold h2q3RedTime h2q3RedPassTime
      have hN : 1 ≤ x.n*x.n := hnn
      generalize x.n*x.n = N at hN ⊢
      generalize Nat.log 2 (x.U+1) = L
      have : L ≤ N*L := Nat.le_mul_of_pos_left L hN
      nlinarith
    have hEU : h2EnvU (foldedScratchOracleTask.pars x) ≤ h2Env (foldedScratchOracleTask.pars x) :=
      Nat.le_add_left _ _
    refine ⟨_, hb0, σ', t, live', fr, fr+3+3*(x.n*x.n)+(Nat.log 2 (x.U+1)+2), ?_, hex, q0, le_rfl,
      by omega, ?_, qR0, qL0, qM, ?_⟩
    · show t ≤ 500*(h2Env (foldedScratchOracleTask.pars x)+1)+_
      have := Nat.mul_le_mul_left 500 (Nat.add_le_add_right hEU 1)
      omega
    · show _ ≤ fr+(3*(x.n*x.n)+Nat.log 2 (x.U+1)+5)
      omega
    refine ⟨r, fr+3, ?_, ?_, by omega, by omega, ?_, ?_⟩
    · intro i hi
      simp only [List.length_cons, List.length_nil] at hi
      interval_cases i
      · simpa using qR0
      · simpa using qR1
      · simpa using qR2
    · intro i h0 hi
      obtain ⟨t', rfl⟩ : ∃ t' : ℕ, i = t' := ⟨i.toNat, by omega⟩
      have : t' < 3 := by exact_mod_cast hi
      interval_cases t'
      · simpa using qL0
      · simpa using qL1
      · simpa using qL2
    · exact frontierH2C5Q_passFrame_proof hCtx0 (fun z hz => qM z (by omega)) qL
    · refine ⟨by omega, ?_, fun m i j => ?_⟩
      · intro i h0 hi
        obtain ⟨t', rfl⟩ : ∃ t' : ℕ, i = t' := ⟨i.toNat, by omega⟩
        have ht' : t' < 3*(x.n*x.n) := by exact_mod_cast hi
        have := (qT t' ht').2
        push_cast at this ⊢
        exact this
      · have hij : i.val*x.n+j.val < x.n*x.n := by
          have := i.2; have := j.2; nlinarith
        have hm := m.2
        have e1 : fr+3+m.val*(x.n*x.n)+i.val*x.n+j.val =
            fr+3+(m.val*(x.n*x.n)+(i.val*x.n+j.val)) := by ring
        have ht' : m.val*(x.n*x.n)+(i.val*x.n+j.val) < 3*(x.n*x.n) := by nlinarith
        rw [e1, (qT _ ht').1, h2q3Flat_mul_add x source hnn hij]
        have e2 : h2Q3Mat x m+i.val*x.n+j.val = h2q3Bases x m.val+(i.val*x.n+j.val) := by
          have : h2Q3Mat x m = h2q3Bases x m.val := by
            fin_cases m <;> simp [h2Q3Mat, h2q3Bases]
          omega
        rw [e2]

/-- (reduce, native S/M) `3n²` calls of `emod` into the table `red`. -/
theorem frontierH2Q3D_reduce_proof (ps : PlanStage) :
    Nonempty (H2QStage (h2QStart ps) (H2Q3DRed ps)) := ⟨h2q3ReduceStage ps⟩

theorem frontierH2Q3D_reduce_done : stub_pi% @frontierH2Q3D_reduce.stmt := frontierH2Q3D_reduce_proof

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `rows`: polynomial bounds of the request and site counts

`h2SitesMax pars = h2QSites` and `h2WidthMax pars = h2QReqs`, both `≤ 256·(∏(pars+1))^5`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- `h2QSites` from parameters. -/
def h2SitesMax (pars : List ℕ) : ℕ :=
  2*(h2Mid pars+(⌈(10107/1000 : ℝ)*((h2Mid pars : ℕ) : ℝ)⌉₊-h2Mid pars))

theorem h2SitesMax_eq (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) :
    h2SitesMax (foldedScratchOracleTask.pars x) = h2QSites x hp := by
  unfold h2SitesMax h2QSites outer
  rw [l2wb_h2Mid x hp]; ring

theorem h2q3cr_mid_le (pars : List ℕ) : h2Mid pars ≤ 4*(parS pars*parP pars) := by
  unfold h2Mid
  by_cases h : 1 ≤ parS pars*parP pars
  · have h4 := c6_four_pow_clog_le _ h
    have h5 := (Nat.lt_pow_self (by norm_num : 1 < 4) (n := Nat.clog 4 (parS pars*parP pars)))
    omega
  · have : parS pars*parP pars = 0 := by omega
    rw [this]; simp

theorem h2q3cr_ceil_le (m : ℕ) : ⌈(10107/1000 : ℝ)*((m : ℕ) : ℝ)⌉₊ ≤ 11*m := by
  apply Nat.ceil_le.mpr
  push_cast
  have : (0 : ℝ) ≤ m := by positivity
  linarith

theorem h2q3cr_poly (pars : List ℕ) :
    h2WidthMax pars ≤ polyBound 8 5 pars ∧ h2SitesMax pars ≤ polyBound 8 5 pars := by
  have hQ : 0 < (pars.map (· + 1)).prod := List.prod_pos fun a ha => by
    simp only [List.mem_map] at ha
    obtain ⟨b,-,rfl⟩ := ha
    omega
  set Q := (pars.map (· + 1)).prod with hQdef
  have hn := h2q3r_get_le pars 0
  have hs := h2q3r_get_le pars 2
  have hp := h2q3r_get_le pars 3
  change parN pars+1 ≤ Q at hn
  have hs' : parS pars+1 ≤ Q := hs
  have hp' : parP pars+1 ≤ Q := hp
  have hm := h2q3cr_mid_le pars
  have hsp : parS pars*parP pars ≤ Q*Q := Nat.mul_le_mul (by omega) (by omega)
  have hc := h2q3cr_ceil_le (h2Mid pars)
  have hbp : polyBound 8 5 pars = 256*Q^5 := by unfold polyBound; rw [hQdef]; norm_num
  have hQ1 : 1 ≤ Q := hQ
  have hQ2 : Q ≤ Q*Q := Nat.le_mul_self Q
  have hQ3 : Q*Q ≤ Q^5 := by
    calc Q*Q = Q^2 := (sq Q).symm
      _ ≤ Q^5 := Nat.pow_le_pow_right hQ1 (by norm_num)
  have hQ4 : Q ≤ Q^5 := hQ2.trans hQ3
  have hsites : h2SitesMax pars ≤ 88*(Q*Q) := by
    unfold h2SitesMax
    omega
  refine ⟨?_, ?_⟩
  · unfold h2WidthMax
    have hdiv : (parN pars+parS pars-1)/parS pars ≤ 2*Q := by
      have := Nat.div_le_self (parN pars+parS pars-1) (parS pars)
      omega
    have hf : 2*(h2Mid pars+(⌈(10107/1000 : ℝ)*((h2Mid pars : ℕ) : ℝ)⌉₊-h2Mid pars))+1 ≤
        88*(Q*Q)+1 := by omega
    calc (parN pars+parS pars-1)/parS pars*(parN pars*parN pars)*
          (2*(h2Mid pars+(⌈(10107/1000 : ℝ)*((h2Mid pars : ℕ) : ℝ)⌉₊-h2Mid pars))+1)
        ≤ (2*Q*(Q*Q))*(88*(Q*Q)+1) :=
          Nat.mul_le_mul (Nat.mul_le_mul hdiv (Nat.mul_le_mul (by omega) (by omega))) hf
      _ ≤ 256*Q^5 := by
          have e : 2*Q*(Q*Q)*(88*(Q*Q)+1) = 176*Q^5+2*Q^3 := by ring
          have h3 : Q^3 ≤ Q^5 := Nat.pow_le_pow_right hQ1 (by norm_num)
          omega
      _ = polyBound 8 5 pars := hbp.symm
  · rw [hbp]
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
# H2 / Q3, c1' `rows`, stage A: the pure order lemma

A list sorted by the radix code has equal digit vectors adjacent.
-/

namespace APSPResearch
namespace Frontier

theorem h2q3cr_contig {n np nb : ℕ} {dig : ℕ → ℕ → ℕ} (hdig : ∀ i < n, ∀ t < np, dig i t < nb)
    {π : List ℕ} (hπ : π.Perm (List.range n))
    (hs : (π.map (l2bkCode (fun i t => if t < np then dig i t else 0) nb np)).Pairwise (· ≤ ·))
    (i j k a c d : ℕ) (hij : i ≤ j) (hjk : j ≤ k) (ha : π[i]? = some a) (hc : π[j]? = some c)
    (hd : π[k]? = some d) (had : ∀ t < np, dig a t = dig d t) : ∀ t < np, dig c t = dig a t := by
  have hlt : ∀ x ∈ π, x < n := fun x hx => List.mem_range.mp (hπ.mem_iff.mp hx)
  have hlen : π.length = n := by rw [hπ.length_eq, List.length_range]
  have hi : i < π.length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at ha; simp at ha
  have hj : j < π.length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at hc; simp at hc
  have hk : k < π.length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at hd; simp at hd
  have ea : π.getD i 0 = a := by rw [List.getD_eq_getElem _ _ hi]; simpa [hi] using ha
  have ec : π.getD j 0 = c := by rw [List.getD_eq_getElem _ _ hj]; simpa [hj] using hc
  have ed : π.getD k 0 = d := by rw [List.getD_eq_getElem _ _ hk]; simpa [hk] using hd
  have m1 := l2bk_pairwise_mono hs hij hj
  have m2 := l2bk_pairwise_mono hs hjk hk
  rw [ea, ec] at m1
  rw [ec, ed] at m2
  have haL : a < n := hlt a (List.mem_of_getElem? ha)
  have hcL : c < n := hlt c (List.mem_of_getElem? hc)
  have hdL : d < n := hlt d (List.mem_of_getElem? hd)
  have hfad : l2bkCode (fun i t => if t < np then dig i t else 0) nb np a =
      l2bkCode (fun i t => if t < np then dig i t else 0) nb np d := by
    unfold l2bkCode
    refine Finset.sum_congr rfl fun t ht => ?_
    have := Finset.mem_range.mp ht
    simp only [if_pos this, had t this]
  have hfc : l2bkCode (fun i t => if t < np then dig i t else 0) nb np c =
      l2bkCode (fun i t => if t < np then dig i t else 0) nb np a := by omega
  exact l2bkCode_inj (fun t ht => hdig c hcL t ht) (fun t ht => hdig a haL t ht) hfc

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer: the footprint of one tile arena

`l2wa_span_le`: when the three widths are at most the rank `m ≥ 1`, the arena
`[start,endAddress]` has at most `1000·(m+1)²·(d+1)·m^d` cells. The trace workspaces are
`selectorTraceSpace ≤ (d+1)·m^d`, the products `m^d`, and each reserve
`6(1+2b)·visitFuel ≤ 6(1+2m)·5(d+1)·m^d`. The writer cost charges it to the core fuel term.
-/

namespace APSPResearch

theorem l2wa_traceSpace_le {a b m : ℕ} (ha : a ≤ m) (hb : b ≤ m) (n : ℕ) :
    selectorTraceSpace a b n ≤ (n+1)*m^n := by
  induction n with
  | zero => simp [selectorTraceSpace]
  | succ n ih =>
    simp only [selectorTraceSpace]
    have h1 : b*selectorTraceSpace a b n ≤ m*((n+1)*m^n) := Nat.mul_le_mul hb ih
    have h2 : a^(n+1) ≤ m^(n+1) := Nat.pow_le_pow_left ha _
    have h3 : m*((n+1)*m^n) = (n+1)*m^(n+1) := by ring
    nlinarith

theorem l2wa_visitFuel_le {a b m : ℕ} (ha : a ≤ m) (hb : b ≤ m) (hm : 1 ≤ m) (n : ℕ) :
    SelectorBuildTask.visitFuel a b n ≤ 5*((n+1)*m^n) := by
  induction n with
  | zero => simp [SelectorBuildTask.visitFuel]
  | succ n ih =>
    simp only [SelectorBuildTask.visitFuel]
    have h1 : b*(SelectorBuildTask.visitFuel a b n+1) ≤ m*(5*((n+1)*m^n)+1) :=
      Nat.mul_le_mul hb (by omega)
    have h2 : a^(n+1) ≤ m^(n+1) := Nat.pow_le_pow_left ha _
    have h3 : m ≤ m^(n+1) := by
      calc m = m^1 := (pow_one m).symm
        _ ≤ m^(n+1) := Nat.pow_le_pow_right hm (by omega)
    have h4 : 1 ≤ m^(n+1) := Nat.one_le_pow _ _ hm
    have h5 : m*(5*((n+1)*m^n)+1) = 5*((n+1)*m^(n+1))+m := by ring
    nlinarith

/-- The cells of one arena. -/
theorem l2wa_span_le (p : SelectorTileArena) (hl : p.leftWidth ≤ p.rank)
    (hr : p.rightWidth ≤ p.rank) (ho : p.outWidth ≤ p.rank) (hm : 1 ≤ p.rank) :
    p.endAddress+1-p.start ≤ 1000*(p.rank+1)^2*((p.depth+1)*p.rank^p.depth) := by
  have hE : p.endAddress+1-p.start = 2+p.rank*p.leftWidth+p.rank*p.rightWidth+p.outWidth*p.rank+51+
      p.leftWidth^p.depth+p.rightWidth^p.depth+selectorTraceSpace p.rank p.leftWidth p.depth+
      selectorTraceSpace p.rank p.rightWidth p.depth+p.rank^p.depth+selectorTraceSpace p.outWidth p.rank p.depth+p.depth+p.depth+p.depth+
      6*(2*p.depth+1)+(p.reserve p.rank p.leftWidth+p.reserve p.rank p.rightWidth+p.reserve p.outWidth p.rank)+
      (p.leftWidth+p.rightWidth+p.outWidth+p.rank)+1 := by
    simp only [SelectorTileArena.endAddress,SelectorTileArena.records,SelectorTileArena.stack,
      SelectorTileArena.offset,SelectorTileArena.space,SelectorTileArena.power,
      SelectorTileArena.outputWork,SelectorTileArena.products,SelectorTileArena.rightWork,
      SelectorTileArena.leftWork,SelectorTileArena.rightInput,SelectorTileArena.leftInput,
      SelectorTileArena.metadata,SelectorTileMetadataLayout.limit,SelectorTileArena.outCoef,
      SelectorTileArena.rightCoef,SelectorTileArena.leftCoef]
    omega
  set m := p.rank with hmdef
  set d := p.depth
  set X := (d+1)*m^d with hX
  have hmd : 1 ≤ m^d := Nat.one_le_pow _ _ hm
  have hX1 : 1 ≤ X := by rw [hX]; nlinarith
  have hdX : d+1 ≤ X := by rw [hX]; nlinarith
  have hpl : p.leftWidth^d ≤ X := (Nat.pow_le_pow_left hl d).trans (by rw [hX]; nlinarith)
  have hpr : p.rightWidth^d ≤ X := (Nat.pow_le_pow_left hr d).trans (by rw [hX]; nlinarith)
  have hmX : m^d ≤ X := by rw [hX]; nlinarith
  have t1 := l2wa_traceSpace_le (le_refl m) hl d
  have t2 := l2wa_traceSpace_le (le_refl m) hr d
  have t3 := l2wa_traceSpace_le ho (le_refl m) d
  have v1 := l2wa_visitFuel_le (le_refl m) hl hm d
  have v2 := l2wa_visitFuel_le (le_refl m) hr hm d
  have v3 := l2wa_visitFuel_le ho (le_refl m) hm d
  have r1 : p.reserve m p.leftWidth ≤ 6*(1+2*m)*(5*X) := by
    unfold SelectorTileArena.reserve; exact Nat.mul_le_mul (by omega) v1
  have r2 : p.reserve m p.rightWidth ≤ 6*(1+2*m)*(5*X) := by
    unfold SelectorTileArena.reserve; exact Nat.mul_le_mul (by omega) v2
  have r3 : p.reserve p.outWidth m ≤ 6*(1+2*m)*(5*X) := by
    unfold SelectorTileArena.reserve; exact Nat.mul_le_mul (by omega) v3
  have c1 : m*p.leftWidth ≤ m*m := Nat.mul_le_mul_left _ hl
  have c2 : m*p.rightWidth ≤ m*m := Nat.mul_le_mul_left _ hr
  have c3 : p.outWidth*m ≤ m*m := Nat.mul_le_mul_right _ ho
  have t1' : selectorTraceSpace m p.leftWidth d ≤ X := by rw [hX]; exact t1
  have t2' : selectorTraceSpace m p.rightWidth d ≤ X := by rw [hX]; exact t2
  have t3' : selectorTraceSpace p.outWidth m d ≤ X := by rw [hX]; exact t3
  have e6 : 6*(1+2*m)*(5*X) = 30*X+60*(m*X) := by ring
  rw [e6] at r1 r2 r3
  have hK : 1 ≤ (m+1)^2 := Nat.one_le_pow _ _ (by omega)
  have hsq : (m+1)^2 = m*m+2*m+1 := by ring
  have hmm : m*m ≤ (m+1)^2 := by omega
  have hmK : m ≤ (m+1)^2 := by omega
  have hXY : X ≤ (m+1)^2*X := Nat.le_mul_of_pos_left _ (by omega)
  have hmXY : m*X ≤ (m+1)^2*X := Nat.mul_le_mul_right _ hmK
  have hKY : (m+1)^2 ≤ (m+1)^2*X := Nat.le_mul_of_pos_right _ hX1
  have hfin : 1000*(m+1)^2*X = 1000*((m+1)^2*X) := by ring
  rw [hE,hfin]
  generalize (m+1)^2*X = Y at *
  omega

end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, B2 roots, stage: the cell formula

`l2wbrCell` is the value the stage program computes at output `((h·2P+b)·2P+a)·D+g`, from the
input memory `μ`. `l2wbr_step_cell` shows it equals `l2wbrStep`.
-/

set_option linter.unusedSimpArgs false

namespace APSPResearch
namespace Frontier

open Polynomial

noncomputable section

/-- The digit of the 6-block read at degree `g-1`: `6 + oo`. -/
def l2wbrYi (right α β : Bool) : ℕ := 6 + (if (if right then α else β) then 2 else 0)

/-- The value of one output cell from the input memory: `ib` is the address of digit `0` at
degree `0`, `S` the digit stride. -/
def l2wbrCell (right α β : Bool) (S ib g : ℕ) (μ : ℕ → ℤ) : ℤ :=
  l2wbrProg right α β (fun δ => μ (ib+g+δ*S))
    (if 1 ≤ g then μ (ib+(g-1)+l2wbrYi right α β*S) else 0)

theorem l2wbr_divmod {k D g : ℕ} (hg : g < D) : (k*D+g)/D = k ∧ (k*D+g)%D = g := by
  have hD : 0 < D := by omega
  exact ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt hg, Nat.zero_add],
    by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hg]⟩

theorem l2wbr_enc_lt {x X P D bl al g : ℕ} (hx : x < X) (hbl : bl < P) (hal : al < P)
    (hg : g < D) : ((x*P+bl)*P+al)*D+g < X*P*P*D := by
  have h1 : x*P+bl < X*P := by nlinarith
  have h2 : (x*P+bl)*P+al < X*P*P := by nlinarith
  nlinarith


theorem l2wbr_addr_lt {P D H h bl al g δ : ℕ} (hh : h < H) (hbl : bl < P) (hal : al < P)
    (hg : g < D) (hδ : δ < 12) :
    12*h*(P*P*D)+bl*P*D+al*D+g+δ*(P*P*D) < 12*H*(P*P*D) := by
  have := l2wbr_enc_lt (x := 12*h+δ) (X := 12*H) (P := P) (D := D) (bl := bl) (al := al) (g := g)
    (by omega) hbl hal hg
  have e : (((12*h+δ)*P+bl)*P+al)*D+g = 12*h*(P*P*D)+bl*P*D+al*D+g+δ*(P*P*D) := by ring
  have e2 : 12*H*P*P*D = 12*H*(P*P*D) := by ring
  rw [e, e2] at this
  exact this

theorem l2wbr_out_le {m D H h b a : ℕ} (hh : h < H) (hb : b < m) (ha : a < m) :
    (h*m+b)*m*D+a*D+D ≤ H*m*m*D := by
  have h1 : h*m+b+1 ≤ H*m := by nlinarith
  have h2 : (h*m+b)*m*D+a*D+D ≤ (h*m+b+1)*m*D := by nlinarith
  have h3 : (h*m+b+1)*m*D ≤ H*m*m*D := by
    have := Nat.mul_le_mul_right (m*D) h1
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
# H2 / Q3, a2' `geom`: the logarithm loop (a copy of `h2q3cjlLog`, to keep the geometry kit
independent of the `jobs` layout files)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- `lg := ⌊log₂ t⌋` (`t ≥ 1`) by doubling `pw`. -/
def h2q3gkLog (pw lg t : ℕ) : Stmt :=
  slStmt [.set pw (k 1), .set lg (k 0)] ;;
  .while (v pw *' k 2 <' v t +' k 1) (slStmt [.set pw (v pw *' k 2), .set lg (v lg +' k 1)])

section Log

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The state after the log loop. -/
def h2q3gkLogSt (s : SlSt) (pw lg N : ℕ) : SlSt :=
  { s with ρ := Function.update (Function.update s.ρ pw (2^Nat.log 2 N)) lg (Nat.log 2 N) }

theorem h2q3gkLog_iends (s : SlSt) {pw lg t N : ℕ} (hpl : pw ≠ lg) (hpt : pw ≠ t) (hlt : lg ≠ t)
    (ht : s.ρ t = N) (hN : 1 ≤ N) (hw : ((2*N+2 : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d (h2q3gkLog pw lg t) s.σ s.r (20*Nat.log 2 N+60)
      fun σ' r' => σ' = (h2q3gkLogSt s pw lg N).σ ∧ r' = s.r := by
  have hB : (((2*N+2 : ℕ)) : ℤ) ≤ lim.word := hw
  set s1 : SlSt := { s with ρ := Function.update (Function.update s.ρ pw 1) lg 0 } with hs1
  have h1 : IEnds lim P d (slStmt [.set pw (k 1), .set lg (k 0)]) s.σ s.r
      (slCost (fun _ _ => 0) (fun _ _ => 0) [.set pw (k 1), .set lg (k 0)] s)
      fun σ' r' => σ' = s1.σ ∧ r' = s.r := by
    refine (slIEnds (fun _ _ => 0) (fun _ _ => 0) (B := 2*N+2) hB _ s ?_).mono le_rfl ?_
    · simp [slOk, Sl.ok, Sl.step, slRok, slEv]
    · rintro σ' r' ⟨rfl, rfl⟩; simp [slRun, Sl.step, hs1, slEv]
  refine IEnds.seq _ h1 ?_ (by simp [slCost, Sl.cost, Expr.cost])
  rintro σ' r' ⟨rfl, rfl⟩
  have hR : ∀ i, (Function.update (Function.update s.ρ pw (2^i)) lg i) t = N := by
    intro i; simp [Function.update_apply, hpt.symm, hlt.symm, ht]
  refine (IEnds.while (c := v pw *' k 2 <' v t +' k 1)
    (s := slStmt [.set pw (v pw *' k 2), .set lg (v lg +' k 1)])
    (Q := fun σ' r' => σ' = (h2q3gkLogSt s pw lg N).σ ∧ r' = s.r)
    (fun i σ r => σ = ({ s with ρ := Function.update (Function.update s.ρ pw (2^i)) lg i } : SlSt).σ ∧
      r = s.r) (Nat.log 2 N) 12 ⟨?_, rfl⟩ ?_ ?_).mono ?_ (fun _ _ h => h)
  · simp [hs1, SlSt.σ]
  · intro i σ r hi ⟨hσ, hr⟩
    subst hσ; subst hr
    have hi1 : i+1 ≤ Nat.log 2 N := hi
    have hpow : 2^(i+1) ≤ N := Nat.pow_le_of_le_log (by omega) hi1
    have hiN : i < N := by
      have : i+1 < 2^(i+1) := Nat.lt_pow_self (by norm_num)
      omega
    have ea := slEsr (lim := lim) (r := s.r) (B := 2*N+2)
      (σ := ({ s with ρ := Function.update (Function.update s.ρ pw (2^i)) lg i } : SlSt).σ)
      (ρ := Function.update (Function.update s.ρ pw (2^i)) lg i) (fun x => rfl) hB (v pw *' k 2)
      (by simp [slRok, slEv, Function.update_apply, hpl, hpl.symm]; rw [pow_succ] at hpow; omega)
    have eb := slEsr (lim := lim) (r := s.r) (B := 2*N+2)
      (σ := ({ s with ρ := Function.update (Function.update s.ρ pw (2^i)) lg i } : SlSt).σ)
      (ρ := Function.update (Function.update s.ρ pw (2^i)) lg i) (fun x => rfl) hB (v t +' k 1)
      (by simp [slRok, slEv, Function.update_apply, hpt.symm, hlt.symm, ht]; omega)
    simp only [slEv, Function.update_apply, hpl, hpl.symm, hpt.symm, hlt.symm, ht, ↓reduceIte] at ea eb
    refine ⟨⟨ea.1, eb.1⟩, ?_, ⟨ea.2.2, eb.2.2⟩, ?_⟩
    · show Expr.val _ (v pw *' k 2) < Expr.val _ (v t +' k 1)
      rw [ea.2.1, eb.2.1]
      rw [pow_succ] at hpow
      exact_mod_cast (by omega : 2^i*2 < N+1)
    · refine (slIEnds (fun _ _ => 0) (fun _ _ => 0) (B := 2*N+2) hB _ _ ?_).mono
        (by simp [slCost, Sl.cost, Expr.cost]) ?_
      · simp [slOk, Sl.ok, Sl.step, slRok, slEv, Function.update_apply, hpl, hpl.symm]
        rw [pow_succ] at hpow
        omega
      · rintro σ' r' ⟨rfl, rfl⟩
        refine ⟨?_, rfl⟩
        simp only [slRun, Sl.step, slEv, SlSt.σ, State.mk.injEq, and_true]
        funext x
        by_cases h1 : x = lg
        · subst h1; simp [Function.update_apply, hpl, hpl.symm]
        · by_cases h2 : x = pw
          · subst h2; simp [Function.update_apply, hpl, hpl.symm, h1, pow_succ]
          · simp [Function.update_apply, h1, h2]
  · intro σ r ⟨hσ, hr⟩
    subst hσ; subst hr
    have hlt' : N < 2^(Nat.log 2 N+1) := Nat.lt_pow_succ_log_self (by norm_num) N
    have hpow : 2^Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega)
    have hlogN : Nat.log 2 N < N := by
      have : Nat.log 2 N < 2^Nat.log 2 N := Nat.lt_pow_self (by norm_num)
      omega
    have ea := slEsr (lim := lim) (r := s.r) (B := 2*N+2)
      (σ := ({ s with ρ := Function.update (Function.update s.ρ pw (2^Nat.log 2 N)) lg (Nat.log 2 N) } : SlSt).σ)
      (ρ := Function.update (Function.update s.ρ pw (2^Nat.log 2 N)) lg (Nat.log 2 N)) (fun x => rfl) hB (v pw *' k 2)
      (by simp [slRok, slEv, Function.update_apply, hpl, hpl.symm]; omega)
    have eb := slEsr (lim := lim) (r := s.r) (B := 2*N+2)
      (σ := ({ s with ρ := Function.update (Function.update s.ρ pw (2^Nat.log 2 N)) lg (Nat.log 2 N) } : SlSt).σ)
      (ρ := Function.update (Function.update s.ρ pw (2^Nat.log 2 N)) lg (Nat.log 2 N)) (fun x => rfl) hB (v t +' k 1)
      (by simp [slRok, slEv, Function.update_apply, hpt.symm, hlt.symm, ht]; omega)
    simp only [slEv, Function.update_apply, hpl, hpl.symm, hpt.symm, hlt.symm, ht, ↓reduceIte] at ea eb
    refine ⟨⟨ea.1, eb.1⟩, ?_, ⟨ea.2.2, eb.2.2⟩, ⟨rfl, rfl⟩⟩
    show ¬ (Expr.val _ (v pw *' k 2) < Expr.val _ (v t +' k 1))
    rw [ea.2.1, eb.2.1]
    rw [pow_succ] at hlt'
    exact_mod_cast (by omega : ¬ (2^Nat.log 2 N*2 < N+1))
  · simp [Cond.cost, Expr.cost, slCost, Sl.cost]
    omega

end Log

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, index stage, pairs: code, native model and layout

The procedures of `frontierL2WI_pairs` and the pure model of what they compute.

## Model (`L2wpGeo`)

For the residue `res = μ(ab+q) mod p` of pair `q < n²` the two positions are
`za = res mod side + side·(q mod n)` and `zb = res/side + side·(q/n)`. A position `z` gives the band
`z/width`, the sorted rank `z mod width / 4^k` and its mask `msk`, the two label words
`w1 = z mod width mod 4^k / 2^k`, `w2 = z mod width mod 4^k mod 2^k`, the complement columns
`cols` (descending, as `retainedIndices`), the GF(2) signs `sgn` and the key codes `key`.

## Memory (frame `[0, r, fr]`, `L2wpCfg`)

`pw = fr` holds the powers `2^b` (`b < LP`, `LP = W+a+Lg`), then the scratch arrays
`A1` (first labels `[L, R, L]`, `3k`), `A2` (signs `[L, R, L]`, `3k`), `B2` (second labels `[L, R]`),
`MB` (mask bits `[L, R]`, `2W`), `CB` (columns `[L, R]`, `k+W`: the column procedure may address `W` cells), then the pair table `pt` (stride
`S = 4+4k`), the record `rec = pt+n²·S` and the free end `E = rec+6`; `emod` uses `[E, …)`.

## Procedures (lib at `b`)

`b+0` entry, `b+1` `clog₄`, `b+2` ceil, `b+3` `2^e`, `b+4` `log₂ n+1`, `b+5` `emod`, `b+6` div,
`b+7` bits, `b+8` cols, `b+9` signs, `b+10` key, `b+11` keys, `b+12` dec, `b+13` pair.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## The model -/

/-- The numbers a run of the pairs stage works with. -/
structure L2wpGeo where
  n : ℕ
  side : ℕ
  width : ℕ
  K4 : ℕ
  K2 : ℕ
  k : ℕ
  W : ℕ
  Win : ℕ
  msk : ℕ → ℕ
  g : ℕ → ℕ → ℕ

/-- A bit as a number. -/
def l2wpBit (v j : ℕ) : ℕ := if v.testBit j then 1 else 0

/-- The digit of site `t < 2k` of a key: the window test of `l2wInsideAt` and the anchor of
`l2wAnchorAt`, written on the site index (`t < k` is `inl t`, else `inr (t-k)`). -/
def l2wpDig (F S : ℕ → ℕ) (k Win : ℕ) (opp : Bool) (st t : ℕ) : ℕ :=
  if t < k then
    (if (!opp && decide ((t+k-st%k)%k < Win)) then F t else F t+2*S t)
  else
    (if (opp && decide ((t-k+k-st%k)%k < Win)) then 2*S t else F t+2*S t)

/-- The key code from the site labels. -/
def l2wpKeyOf (F S : ℕ → ℕ) (k Win : ℕ) (opp : Bool) (st : ℕ) : ℕ :=
  ∑ t ∈ Finset.range (2*k), l2wpDig F S k Win opp st t*4^t

namespace L2wpGeo

variable (G : L2wpGeo)

def zl (res q : ℕ) : ℕ := res%G.side+G.side*(q%G.n)
def zr (res q : ℕ) : ℕ := res/G.side+G.side*(q/G.n)
def band (z : ℕ) : ℕ := z/G.width
def rank (z : ℕ) : ℕ := z%G.width/G.K4
def mask (z : ℕ) : ℕ := G.msk (G.rank z)
def w1 (z : ℕ) : ℕ := z%G.width%G.K4/G.K2
def w2 (z : ℕ) : ℕ := z%G.width%G.K4%G.K2

/-- The complement columns of a mask, descending. -/
def cols (m : ℕ) : List ℕ := (List.range G.W).reverse.filter fun c => !m.testBit c

/-- Sign `j` of the side at `za` (columns of `za`, second labels of `zb`). -/
def sgn (za zb j : ℕ) : ℕ :=
  (∑ i ∈ Finset.range G.k, G.g i ((G.cols (G.mask za)).getD j 0)*l2wpBit (G.w2 zb) i)%2

/-- First label of site `t` of the side `sd` (`Sum.elim` order). -/
def fst (za zb : ℕ) (sd : Bool) (t : ℕ) : ℕ :=
  if sd then (if t < G.k then l2wpBit (G.w1 zb) t else l2wpBit (G.w1 za) (t-G.k))
  else (if t < G.k then l2wpBit (G.w1 za) t else l2wpBit (G.w1 zb) (t-G.k))

/-- Second label (sign) of site `t` of the side `sd`. -/
def snd (za zb : ℕ) (sd : Bool) (t : ℕ) : ℕ :=
  if sd then (if t < G.k then G.sgn zb za t else G.sgn za zb (t-G.k))
  else (if t < G.k then G.sgn za zb t else G.sgn zb za (t-G.k))

/-- The key code of `(sd, opp, st)`. -/
def key (za zb : ℕ) (sd opp : Bool) (st : ℕ) : ℕ :=
  l2wpKeyOf (G.fst za zb sd) (G.snd za zb sd) G.k G.Win opp st

end L2wpGeo

section Of

variable (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)

/-- The model of an instance. -/
def l2wpGeoOf : L2wpGeo where
  n := x.n
  side := oracleUnitSide x.p
  width := pcB x hp*4^outer x hp
  K4 := 4^outer x hp
  K2 := 2^outer x hp
  k := outer x hp
  W := pcW x hp
  Win := l2Win x hp
  msk j := (l2wSorted x hp)[j]?.getD 0
  g i c := if h : i < outer x hp ∧ c < pcW x hp then ((pcΓ x hp).2 ⟨i,h.1⟩ ⟨c,h.2⟩).val else 0

/-- The residue of pair `q`. -/
def l2wpRes (source : ℕ → ℤ) (q : ℕ) : ℕ := (source (x.ab+q)%(x.p : ℤ)).toNat

/-- `clog₄ p` (so `side = 2^a`). -/
def l2wpA : ℕ := Nat.clog 4 x.p

/-- Length of the powers table: `W+a+(log₂ n+1)`. -/
def l2wpLP : ℕ := pcW x hp+l2wpA x+(Nat.log 2 x.n+1)

end Of

/-! ## The configuration of a run -/

/-- `1` on the right side. -/
def l2wpSn (sd : Bool) : ℕ := if sd then 1 else 0

/-- Scalars of a run; the scratch layout is derived from `pw`. -/
structure L2wpCfg where
  G : L2wpGeo
  ab : ℕ
  p : ℕ
  U : ℕ
  Bc : ℕ
  LP : ℕ
  pw : ℕ
  srt : ℕ
  xi : ℕ

namespace L2wpCfg

variable (c : L2wpCfg)

def A1 : ℕ := c.pw+c.LP
def A2 : ℕ := c.A1+3*c.G.k
def B2 : ℕ := c.A2+3*c.G.k
def MB : ℕ := c.B2+2*c.G.k
def CB : ℕ := c.MB+2*c.G.W
def pt : ℕ := c.CB+c.G.k+c.G.W
def S : ℕ := 4+4*c.G.k
def rc : ℕ := c.pt+c.G.n*c.G.n*c.S
def E : ℕ := c.rc+6
def row (q : ℕ) : ℕ := c.pt+q*c.S

/-- The arguments of the pair procedure for `q = i·n+j`. -/
def pairVals (i j : ℕ) : List ℤ :=
  [(i : ℤ),(j : ℤ),(c.G.n : ℤ),(c.ab : ℤ),(c.p : ℤ),(c.G.side : ℤ),(c.G.width : ℤ),(c.G.K4 : ℤ),
    (c.G.K2 : ℤ),(c.G.k : ℤ),(c.G.W : ℤ),(c.G.Win : ℤ),(c.LP : ℤ),(c.pw : ℤ),(c.srt : ℤ),(c.xi : ℤ),
    (c.A1 : ℤ),(c.A2 : ℤ),(c.B2 : ℤ),(c.MB : ℤ),(c.CB : ℤ),(c.pt : ℤ),(c.S : ℤ),(c.E : ℤ)]

/-- Offsets of side `sd`. -/
def sk (sd : Bool) : ℕ := if sd then c.G.k else 0
def sW (sd : Bool) : ℕ := if sd then c.G.W else 0

/-- The arguments of the decoder for side `sd` at position `z` and row `rw`. -/
def decVals (sd : Bool) (z rw : ℕ) : List ℤ :=
  [(z : ℤ),(c.G.width : ℤ),(c.G.K4 : ℤ),(c.G.K2 : ℤ),(c.pw : ℤ),(c.LP : ℤ),(c.srt : ℤ),(c.G.W : ℤ),
    (c.G.k : ℤ),((c.A1+c.sk sd : ℕ) : ℤ),((c.A1+(if sd then c.G.k else 2*c.G.k) : ℕ) : ℤ),
    ((c.B2+c.sk sd : ℕ) : ℤ),((c.MB+c.sW sd : ℕ) : ℤ),((c.CB+c.sk sd : ℕ) : ℤ),
    ((rw+l2wpSn sd : ℕ) : ℤ),((rw+2+l2wpSn sd : ℕ) : ℤ)]

/-- The cells the decoder of side `sd` writes. -/
def DecW (sd : Bool) (rw y : ℕ) : Prop :=
  y = rw+l2wpSn sd ∨ y = rw+2+l2wpSn sd ∨ (c.A1+c.sk sd ≤ y ∧ y < c.A1+c.sk sd+c.G.k) ∨
    (sd = false ∧ c.A1+2*c.G.k ≤ y ∧ y < c.A1+3*c.G.k) ∨
    (c.B2+c.sk sd ≤ y ∧ y < c.B2+c.sk sd+c.G.k) ∨ (c.MB+c.sW sd ≤ y ∧ y < c.MB+c.sW sd+c.G.W) ∨
    (c.CB+c.sk sd ≤ y ∧ y < c.CB+c.sk sd+c.G.k)

/-- The arguments of the sign procedure of side `sd` (columns of `sd`, labels of `!sd`). -/
def sgnVals (sd : Bool) : List ℤ :=
  [(c.xi : ℤ),(c.G.W : ℤ),(c.G.k : ℤ),((c.CB+c.sk sd : ℕ) : ℤ),((c.B2+c.sk (!sd) : ℕ) : ℤ),
    ((c.A2+c.sk sd : ℕ) : ℤ),((c.A2+(if sd then c.G.k else 2*c.G.k) : ℕ) : ℤ)]

/-- The cells the sign procedure of side `sd` writes. -/
def SgnW (sd : Bool) (y : ℕ) : Prop :=
  (c.A2+c.sk sd ≤ y ∧ y < c.A2+c.sk sd+c.G.k) ∨ (sd = false ∧ c.A2+2*c.G.k ≤ y ∧ y < c.A2+3*c.G.k)

/-- Size and layout facts of a run. -/
structure Ok (lim : Limits) : Prop where
  sp : (lim.space : ℤ) ≤ lim.word
  room : c.E+(Nat.log 2 (c.U+1)+2) ≤ lim.space
  big : (2^16 : ℤ) ≤ lim.word
  wDiv : (((c.G.width+c.G.side)*2^c.LP : ℕ) : ℤ) ≤ lim.word
  wKey : ((4^(2*c.G.k) : ℕ) : ℤ) ≤ lim.word
  wEmod : (4*(c.U : ℤ)+4*(c.p : ℤ)+16) ≤ lim.word
  p1 : 1 ≤ c.p
  side1 : 1 ≤ c.G.side
  pside : c.p ≤ c.G.side*c.G.side
  K2 : c.G.K2 = 2^c.G.k
  K4 : c.G.K4 = c.G.K2*c.G.K2
  width : c.G.width = c.Bc*c.G.K4
  Bc1 : 1 ≤ c.Bc
  n1 : 1 ≤ c.G.n
  nside : c.G.n*c.G.side ≤ 2^c.LP
  BcW : c.Bc ≤ 2^c.G.W
  kW : c.G.k ≤ c.G.W
  WL : c.G.W ≤ c.LP
  srt : c.srt+c.Bc ≤ c.pw
  xi : c.xi+c.G.k*c.G.W ≤ c.pw
  ab : c.ab+c.G.n*c.G.n ≤ c.pw
  msk : ∀ t < c.Bc, c.G.msk t < 2^c.G.W ∧ (c.G.cols (c.G.msk t)).length = c.G.k
  g : ∀ i j, c.G.g i j ≤ 1
  Win : c.G.Win ≤ c.G.k

/-- The memory a run reads: catalog, `Γ.2`, powers, and the live `AB` block. -/
def Mem (μ : ℕ → ℤ) (r : Set ℤ) : Prop :=
  (∀ t < c.Bc, μ (c.srt+t) = (c.G.msk t : ℤ) ∧ ((c.srt+t : ℕ) : ℤ) ∈ r) ∧
  (∀ i < c.G.k, ∀ j < c.G.W, μ (c.xi+i*c.G.W+j) = (c.G.g i j : ℤ) ∧
    ((c.xi+i*c.G.W+j : ℕ) : ℤ) ∈ r) ∧
  (∀ b < c.LP, μ (c.pw+b) = ((2^b : ℕ) : ℤ) ∧ ((c.pw+b : ℕ) : ℤ) ∈ r) ∧
  (∀ q < c.G.n*c.G.n, ((c.ab+q : ℕ) : ℤ) ∈ r)

/-- Row `q` of the table holds the model values of the residue `res`. -/
def RowOk (μ : ℕ → ℤ) (q res : ℕ) : Prop :=
  μ (c.row q) = (c.G.band (c.G.zl res q) : ℤ) ∧ μ (c.row q+1) = (c.G.band (c.G.zr res q) : ℤ) ∧
  μ (c.row q+2) = (c.G.mask (c.G.zl res q) : ℤ) ∧ μ (c.row q+3) = (c.G.mask (c.G.zr res q) : ℤ) ∧
  ∀ (sd opp : Bool) (st : ℕ), st < c.G.k →
    μ (c.row q+4+l2wTau c.G.k sd opp st) = (c.G.key (c.G.zl res q) (c.G.zr res q) sd opp st : ℤ)

end L2wpCfg

/-- The configuration of an instance, with the powers at `fr`. -/
def l2wpCfgOf (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (fr srt xi : ℕ) : L2wpCfg where
  G := l2wpGeoOf x hp
  ab := x.ab
  p := x.p
  U := x.U
  Bc := pcB x hp
  LP := l2wpLP x hp
  pw := fr
  srt := srt
  xi := xi

/-! ## Code -/

/-- `a/m` by restoring division over the powers table (`a < m·2^L`). Frame `[a, m, pw, L]`;
`4 = q`, `5 = rest`, `6 = j`, `7 = m·2^b`. -/
def l2wpDivBody : Stmt :=
  .set 4 (k 0) ;; .set 5 (v 0) ;;
  .for 6 (v 3) (
    .set 7 (v 1 *' M (v 2 +' (v 3 -' k 1 -' v 6))) ;;
    .ite (v 5 <' v 7) .skip
      (.set 5 (v 5 -' v 7) ;; .set 4 (v 4 +' M (v 2 +' (v 3 -' k 1 -' v 6))))) ;;
  .set 0 (v 4)

/-- The `L` bits of `val < 2^L` into `dst`. Frame `[val, L, pw, dst]`; `4 = rest`, `5 = j`,
`6 = b`. -/
def l2wpBitsBody : Stmt :=
  .set 4 (v 0) ;;
  .for 5 (v 1) (
    .set 6 (v 1 -' k 1 -' v 5) ;;
    .ite (v 4 <' M (v 2 +' v 6)) (.store (v 3 +' v 6) (k 0))
      (.store (v 3 +' v 6) (k 1) ;; .set 4 (v 4 -' M (v 2 +' v 6)))) ;;
  .set 0 (k 0)

/-- The zero positions of the bit array `mb` (length `W`), descending, into `cb`; returns their
count. Frame `[mb, W, cb]`; `3 = cnt`, `4 = j`, `5 = c`. -/
def l2wpColsBody : Stmt :=
  .set 3 (k 0) ;;
  .for 4 (v 1) (
    .set 5 (v 1 -' k 1 -' v 4) ;;
    .ite (M (v 0 +' v 5) =' k 0) (.store (v 2 +' v 3) (v 5) ;; .set 3 (v 3 +' k 1)) .skip) ;;
  .set 0 (v 3)

/-- `dst[j] = dst'[j] = Σ_i Γ[i][cb[j]]·b2[i] mod 2` (`j, i < k`). Frame
`[xi, W, k, cb, b2, dst, dst']`; `7 = j`, `8 = s`, `9 = i`, `10 = column`. -/
def l2wpSignsBody : Stmt :=
  .for 7 (v 2) (
    .set 10 (M (v 3 +' v 7)) ;;
    .set 8 (k 0) ;;
    .for 9 (v 2) (
      .ite (k 0 <' M (v 0 +' v 9 *' v 1 +' v 10) *' M (v 4 +' v 9)) (.set 8 (k 1 -' v 8)) .skip) ;;
    .store (v 5 +' v 7) (v 8) ;;
    .store (v 6 +' v 7) (v 8)) ;;
  .set 0 (k 0)

/-- Run `s` when the window distance of site `te` from the start `v 6` is below `v 3`
(registers of the key procedure). -/
def l2wpInside (te : Expr) (s : Stmt) : Stmt :=
  .ite (te <' v 6) (.ite (te +' v 2 -' v 6 <' v 3) s .skip) (.ite (te -' v 6 <' v 3) s .skip)

/-- The key code of `(sd, opp, st)` by Horner's rule over the sites `2k-1, …, 0`. Frame
`[A1, A2, k, Win, sd, opp, st]`; `7 = code`, `8 = j`, `9 = t`, `10 = F`, `11 = S`, `12 = digit`. -/
def l2wpKeyBody : Stmt :=
  .set 7 (k 0) ;;
  .for 8 (k 2 *' v 2) (
    .set 9 (k 2 *' v 2 -' k 1 -' v 8) ;;
    .set 10 (M (v 0 +' v 4 *' v 2 +' v 9)) ;;
    .set 11 (M (v 1 +' v 4 *' v 2 +' v 9)) ;;
    .set 12 (v 10 +' k 2 *' v 11) ;;
    .ite (v 9 <' v 2)
      (.ite (v 5 =' k 0) (l2wpInside (v 9) (.set 12 (v 10))) .skip)
      (.ite (v 5 =' k 1) (l2wpInside (v 9 -' v 2) (.set 12 (k 2 *' v 11))) .skip) ;;
    .set 7 (k 4 *' v 7 +' v 12)) ;;
  .set 0 (v 7)

/-- The `4k` key codes of a row at `row` (offset `l2wTau`). Frame `[A1, A2, k, Win, row]`;
`5 = sd`, `6 = opp`, `7 = st`, `8 = code`. -/
def l2wpKeysBody (b : ℕ) : Stmt :=
  .for 5 (k 2) (.for 6 (k 2) (.for 7 (v 2) (
    .call (b+10) [v 0,v 1,v 2,v 3,v 5,v 6,v 7] 8 ;;
    .store (v 4 +' v 7 +' v 2 *' (v 6 +' k 2 *' v 5)) (v 8)))) ;;
  .set 0 (k 0)

/-- Decode one side at position `z`. Frame
`[z, width, K4, K2, pw, LP, srt, W, k, a1, a1', b2, mb, cb, dBand, dMask]`. -/
def l2wpDecBody (b : ℕ) : Stmt :=
  .call (b+6) [v 0,v 1,v 4,v 5] 16 ;;
  .set 17 (v 0 -' v 1 *' v 16) ;;
  .call (b+6) [v 17,v 2,v 4,v 5] 18 ;;
  .set 19 (v 17 -' v 2 *' v 18) ;;
  .call (b+6) [v 19,v 3,v 4,v 5] 20 ;;
  .set 21 (v 19 -' v 3 *' v 20) ;;
  .set 22 (M (v 6 +' v 18)) ;;
  .store (v 14) (v 16) ;;
  .store (v 15) (v 22) ;;
  .call (b+7) [v 20,v 8,v 4,v 9] 23 ;;
  .call (b+7) [v 20,v 8,v 4,v 10] 23 ;;
  .call (b+7) [v 21,v 8,v 4,v 11] 23 ;;
  .call (b+7) [v 22,v 7,v 4,v 12] 23 ;;
  .call (b+8) [v 12,v 7,v 13] 23 ;;
  .set 0 (k 0)

/-- One pair `q = i·n+j`. Frame `L2wpCfg.pairVals`:
`[i, j, n, ab, p, side, width, K4, K2, k, W, Win, LP, pw, srt, xi, A1, A2, B2, MB, CB, pt, S, E]`;
`24 = q`, `25 = V`, `26 = res`, `27 = res/side`, `28 = za`, `29 = zb`, `30 = row`. -/
def l2wpPairBody (b : ℕ) : Stmt :=
  .set 24 (v 0 *' v 2 +' v 1) ;;
  .set 25 (M (v 3 +' v 24)) ;;
  .call (b+5) [v 25,v 4,v 23] 26 ;;
  .call (b+6) [v 26,v 5,v 13,v 12] 27 ;;
  .set 28 (v 26 -' v 5 *' v 27 +' v 5 *' v 1) ;;
  .set 29 (v 27 +' v 5 *' v 0) ;;
  .set 30 (v 21 +' v 24 *' v 22) ;;
  .call (b+12) [v 28,v 6,v 7,v 8,v 13,v 12,v 14,v 10,v 9,v 16,v 16 +' k 2 *' v 9,
    v 18,v 19,v 20,v 30,v 30 +' k 2] 31 ;;
  .call (b+12) [v 29,v 6,v 7,v 8,v 13,v 12,v 14,v 10,v 9,v 16 +' v 9,v 16 +' v 9,
    v 18 +' v 9,v 19 +' v 10,v 20 +' v 9,v 30 +' k 1,v 30 +' k 3] 31 ;;
  .call (b+9) [v 15,v 10,v 9,v 20,v 18 +' v 9,v 17,v 17 +' k 2 *' v 9] 31 ;;
  .call (b+9) [v 15,v 10,v 9,v 20 +' v 9,v 18,v 17 +' v 9,v 17 +' v 9] 31 ;;
  .call (b+11) [v 16,v 17,v 9,v 11,v 30 +' k 4] 31 ;;
  .set 0 (k 0)

/-- The arguments of the pair call in the entry body. -/
def l2wpPairArgs : List Expr :=
  [v 36,v 37,v 8,v 9,v 11,v 16,v 19,v 18,v 17,v 14,v 13,v 20,v 22,v 23,v 5,v 6,
    v 24,v 25,v 26,v 27,v 28,v 29,v 30,v 33]

/-- The record words `[E, srt, xi, lay, B, pt]`. -/
def l2wpRecExprs : List Expr := [v 33,v 5,v 6,v 3,v 7,v 29]

/-- The entry (frame `[0, r, fr]`): read the record and the pass context, compute the layout,
write the powers, run the pairs, write the record `[E, srt, xi, lay, B, pt]` at `rec`. -/
def l2wipEntry (b : ℕ) : Stmt :=
  .set 3 (M (v 1 +' k 3)) ;;
  .set 4 (M (v 3 +' k 10)) ;;
  .set 5 (M (v 1 +' k 1)) ;;
  .set 6 (M (v 1 +' k 2)) ;;
  .set 7 (M (v 1 +' k 4)) ;;
  .set 8 (M (v 4)) ;;
  .set 9 (M (v 4 +' k 2)) ;;
  .set 10 (M (v 4 +' k 5)) ;;
  .set 11 (M (v 4 +' k 6)) ;;
  .call (b+1) [v 10,v 11] 12 ;;
  .call (b+2) [v 12] 13 ;;
  .set 14 (v 13 -' v 12) ;;
  .call (b+1) [k 1,v 11] 15 ;;
  .call (b+3) [v 15] 16 ;;
  .call (b+3) [v 14] 17 ;;
  .set 18 (v 17 *' v 17) ;;
  .set 19 (v 7 *' v 18) ;;
  .set 20 (k 0) ;;
  .while (k 25 *' v 20 +' k 25 <' k 36 *' v 12 +' k 25) (.set 20 (v 20 +' k 1)) ;;
  .call (b+4) [v 8] 21 ;;
  .set 22 (v 13 +' v 15 +' v 21) ;;
  .set 23 (v 2) ;;
  .set 24 (v 23 +' v 22) ;;
  .set 25 (v 24 +' k 3 *' v 14) ;;
  .set 26 (v 25 +' k 3 *' v 14) ;;
  .set 27 (v 26 +' k 2 *' v 14) ;;
  .set 28 (v 27 +' k 2 *' v 13) ;;
  .set 29 (v 28 +' v 14 +' v 13) ;;
  .set 30 (k 4 +' k 4 *' v 14) ;;
  .set 31 (v 8 *' v 8) ;;
  .set 32 (v 29 +' v 31 *' v 30) ;;
  .set 33 (v 32 +' k 6) ;;
  .set 34 (k 1) ;;
  .for 35 (v 22) (.store (v 23 +' v 35) (v 34) ;; .set 34 (v 34 +' v 34)) ;;
  .for 36 (v 8) (.for 37 (v 8) (.call (b+13) l2wpPairArgs 38)) ;;
  selectorArenaEmit (v 32) 0 l2wpRecExprs ;;
  .set 0 (v 32)

/-- The library. -/
def l2wipLib (b : ℕ) : Program :=
  [l2wipEntry b,pcClog4Body,pcCeilBody,pcPow2Body,pcLogBody,emodBody,l2wpDivBody,l2wpBitsBody,
    l2wpColsBody,l2wpSignsBody,l2wpKeyBody,l2wpKeysBody b,l2wpDecBody b,l2wpPairBody b]

theorem l2wipLib_get {P : Program} {b : ℕ} (h : Installed P b (l2wipLib b)) :
    P[b+0]? = some (l2wipEntry b) ∧ P[b+1]? = some pcClog4Body ∧ P[b+2]? = some pcCeilBody ∧
    P[b+3]? = some pcPow2Body ∧ P[b+4]? = some pcLogBody ∧ P[b+5]? = some emodBody ∧
    P[b+6]? = some l2wpDivBody ∧ P[b+7]? = some l2wpBitsBody ∧ P[b+8]? = some l2wpColsBody ∧
    P[b+9]? = some l2wpSignsBody ∧ P[b+10]? = some l2wpKeyBody ∧
    P[b+11]? = some (l2wpKeysBody b) ∧ P[b+12]? = some (l2wpDecBody b) ∧
    P[b+13]? = some (l2wpPairBody b) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    (rw [h _ (by simp [l2wipLib])]; rfl)

/-! ## Times -/

def l2wpDivTime (L : ℕ) : ℕ := 40*L+20
def l2wpBitsTime (L : ℕ) : ℕ := 40*L+20
def l2wpColsTime (W : ℕ) : ℕ := 40*W+20
def l2wpSignsTime (k : ℕ) : ℕ := 40*(k+1)^2
def l2wpKeyTime (k : ℕ) : ℕ := 200*k+20
def l2wpKeysTime (k : ℕ) : ℕ := 4*k*(l2wpKeyTime k+40)+200
def l2wpDecTime (LP : ℕ) : ℕ := 400*LP+400

/-- One pair: `emod` (`U`-bounded entry), the residue split, two decoders, two sign blocks, the
keys. -/
def l2wpPairTime (U LP k : ℕ) : ℕ :=
  43*(Nat.log 2 (U+1)+1)+34+l2wpDivTime LP+2*l2wpDecTime LP+2*l2wpSignsTime k+l2wpKeysTime k+300

/-- The entry: prelude, powers, `n²` pairs, record. -/
def l2wpEntryTime (x : OracleInst) (hp : 0 < x.p) : ℕ :=
  2000*(pcW x hp+l2wpLP x hp+10)+x.n*(x.n*(l2wpPairTime x.U (l2wpLP x hp) (outer x hp)+40)+20)

/-- The pars-level clock. -/
def l2wpTime (pars : List ℕ) : ℕ := 43*h2EnvU pars+2^40*(parN pars+1)^2*(l2Lg pars+1)^2

/-- The need: the `emod` word and the scratch, table, record and `emod` cells. -/
def l2wpNeed (pars : List ℕ) : Need where
  word := 4*parU pars+4*parP pars+16
  cells := 2^24*(parN pars+1)^4+parU pars+2
  depth := 5

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-! # L2 builder, part `dense`: the split identity `frontierL2D_split` -/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open scoped Matrix Polynomial

theorem frontierL2D_split_done : stub_pi% @APSPResearch.Frontier.frontierL2D_split.stmt := by
  intro x _ hp hn source plan pairC hGood _ hW ρ
  obtain ⟨-,hDisj,hCover,-,-,-,-,hL,hR⟩ := hGood.2.2.2.2.2
  let M := mid x hp
  let k := outer x hp
  let p := (finProdFinEquiv (m := x.len) (n := 2*(M+k)+1)).symm ρ.endpoint
  let layout := oracleUnitPackedLayout x p.1.val hp
  let run : ℤ := (p.2.val : ℤ)-((M+k : ℕ) : ℤ)
  let good := selectorPhysicalGoodCatalog M k
  let order := selectorPhysicalSortedSuffixRank good
  let width := selectorPhysicalBandWidth good
  let hw := selectorPhysicalBandWidth_pos good (selectorPhysicalGoodCatalog_density M k)
  let pos := layout.positions source hn
  let l := (finProdFinEquiv pos.1).val
  let r := (finProdFinEquiv pos.2).val
  let QL := order.symm ⟨l%width,Nat.mod_lt _ hw⟩
  let QR := order.symm ⟨r%width,Nat.mod_lt _ hw⟩
  let pair := deterministicBinaryLocatorMatrices M k Finset.univ
  let signsL := (walshVectorEquiv k).symm ((walshOuterRestriction pair.2 QL.1.val)ᵀ *ᵥ
    walshVectorEquiv k QR.2.2)
  let signsR := (walshVectorEquiv k).symm ((walshOuterRestriction pair.2 QR.1.val)ᵀ *ᵥ
    walshVectorEquiv k QL.2.2)
  let left' := walshRegionalSourceGatedBand false
    (layout.physicalWalshBand false source good order (l/width)) pair.1 plan.shiftsL plan.shiftsR
    ρ.copy.2.1 ρ.copy.2.2 plan.regions plan.sites plan.capL
  let right' := walshRegionalSourceGatedBand true
    (layout.physicalWalshBand true source good order (r/width)) pair.1 plan.shiftsL plan.shiftsR
    ρ.copy.2.1 ρ.copy.2.2 plan.regions plan.sites plan.capR
  have key := frontierL2P_cyclicSplit_done hW plan.regions plan.sites plan.capL plan.capR
    hDisj hCover hL hR
    (fun w => walshGlobalOperand false good pair.1 pair.2 left' run w.1 w.2)
    (fun w => walshGlobalOperand true good pair.1 pair.2 right' run w.1 w.2)
    QL.1.val QR.1.val QL.2.1 QR.2.1 signsL signsR ρ.1.2.1 ρ.copy.1.val
  have hc := congrArg (fun P => Polynomial.coeff P ρ.1.2.2) key
  simp only [Polynomial.finsetSum_coeff] at hc
  unfold l2Read
  simp only [ρ.mod_lt, ρ.div_lt, ↓reduceDIte]
  exact hc

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-! # L2 writer, math part `cover` (1/2): slab invariance and the tile entry lemmas

* slab invariance: positions (hence labels) depend on the endpoint index only through the
  pair `q % n²`; the physical bands (hence raw operands and components) only through the slab
  `q / n²` (`l2wm_band_eq`, `l2wm_positions_eq`);
* the request of an entry is the decoded request of its slot (`L2WPlanGood`, no junk);
* each entry evaluates the piece (`selectorLowGroupedPaddedTile_coeff`), and the entries of a
  request biject with the `k` starts (exact cover), so `frontierL2D_split_done` sums them;
* `outer = 0` forces `s = 0` (since `1 < p`), so there are no requests. -/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open scoped Matrix Polynomial

noncomputable section

/-- The physical band of slab `b` (explicit form of `physicalWalshBand`). -/
noncomputable def l2wmBandAt (x : OracleInst) [NeZero x.p] (b : ℕ) (right : Bool) (μ : ℕ → ℤ)
    {k : ℕ} (good : Finset (WalshBandBlock (Nat.clog 4 (x.s*x.p)) k))
    (e : SelectorPhysicalSuffix good ≃ Fin (selectorPhysicalBandWidth good)) (band : ℕ) :
    WalshBandTransform ℤ (Nat.clog 4 (x.s*x.p)) k :=
  fun Q normal a h => if hQ : Q ∈ good then
    (let decode : SelectorPhysicalSuffix good → Option (Fin x.n × Fin (oracleUnitSide x.p)) :=
      fun s => (selectorPhysicalBandDecode (x.n*oracleUnitSide x.p) (selectorPhysicalBandWidth good) band
        (e s).val).map finProdFinEquiv.symm
    let middle := decodeWalshAddress (walshMiddleRank (d := x.p) (blockMajorMiddleRank x.n x.s b))
      (walshMiddleLayout (Nat.clog 4 (x.s*x.p)))
    if right then
      fullFoldWalshRightOperand ((Finset.range x.n).filter (fun j => b*x.s ≤ j ∧ j < (b+1)*x.s))
        (oraclePackedRight x μ) x.p (oracleUnitSide x.p) (oracleUnitSide x.p) middle decode h
        (⟨Q,hQ⟩,normal,a)
    else
      fullFoldWalshLeftOperand ((Finset.range x.n).filter (fun j => b*x.s ≤ j ∧ j < (b+1)*x.s))
        (oraclePackedLeft x μ) x.p (oracleUnitSide x.p) middle decode h (⟨Q,hQ⟩,normal,a))
  else 0


theorem l2wm_positions_eq (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (q q' : ℕ)
    (h : q%(x.n*x.n) = q'%(x.n*x.n)) (μ : ℕ → ℤ) :
    (oracleUnitPackedLayout x q hp).positions μ hn = (oracleUnitPackedLayout x q' hp).positions μ hn := by
  have hr : oracleFoldRows x hn q = oracleFoldRows x hn q' := by
    unfold oracleFoldRows oracleFoldPair
    simp only [h]
  show cyclicRequestPosition (oraclePackedTarget x μ) x.p (oracleUnitSide x.p) (oracleUnitSide x.p)
      (oracleUnitSide_bounds hp).1 (oracleUnitSide_bounds hp).2.2.1
      (oracleFoldRows x hn q).2 (oracleFoldRows x hn q).1 =
    cyclicRequestPosition (oraclePackedTarget x μ) x.p (oracleUnitSide x.p) (oracleUnitSide x.p)
      (oracleUnitSide_bounds hp).1 (oracleUnitSide_bounds hp).2.2.1
      (oracleFoldRows x hn q').2 (oracleFoldRows x hn q').1
  rw [hr]

section Inv

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
  {plan : Plan x hp}

/-- The position part of `l2Ops` (explicit). -/
def l2wmOpsSnd (pos : (Fin x.n × Fin (oracleUnitSide x.p)) × (Fin x.n × Fin (oracleUnitSide x.p))) :
    (WalshBandBlock (mid x hp) (outer x hp) × WalshBandBlock (mid x hp) (outer x hp)) ×
    ((Fin (outer x hp) → Bool) × (Fin (outer x hp) → Bool)) ×
    ((Fin (outer x hp) → Bool) × (Fin (outer x hp) → Bool)) :=
  let M := mid x hp
  let k := outer x hp
  let good := selectorPhysicalGoodCatalog M k
  let order := selectorPhysicalSortedSuffixRank good
  let width := selectorPhysicalBandWidth good
  let hw := selectorPhysicalBandWidth_pos good (selectorPhysicalGoodCatalog_density M k)
  let l := (finProdFinEquiv pos.1).val
  let r := (finProdFinEquiv pos.2).val
  let QL := order.symm ⟨l%width,Nat.mod_lt _ hw⟩
  let QR := order.symm ⟨r%width,Nat.mod_lt _ hw⟩
  let pair := deterministicBinaryLocatorMatrices M k Finset.univ
  let signsL := (walshVectorEquiv k).symm ((walshOuterRestriction pair.2 QL.1.val)ᵀ *ᵥ
    walshVectorEquiv k QR.2.2)
  let signsR := (walshVectorEquiv k).symm ((walshOuterRestriction pair.2 QR.1.val)ᵀ *ᵥ
    walshVectorEquiv k QL.2.2)
  ((QL.1.val,QR.1.val),(QL.2.1,QR.2.1),(signsL,signsR))

theorem l2wm_ops_snd_def (ρ : L2Req x hp plan) :
    (l2Ops x hp hn source plan ρ).2 = l2wmOpsSnd (hp := hp)
      ((oracleUnitPackedLayout x ((finProdFinEquiv (m := x.len) (n := runs x hp)).symm ρ.endpoint).1.val hp).positions
        source hn) := rfl

theorem l2wm_ops_snd (ρ ρ' : L2Req x hp plan) (h : ρ.pair = ρ'.pair) :
    (l2Ops x hp hn source plan ρ).2 = (l2Ops x hp hn source plan ρ').2 := by
  rw [l2wm_ops_snd_def, l2wm_ops_snd_def, l2wm_positions_eq x hp hn _ _ h source]

theorem l2wm_ops_fst (ρ : L2Req x hp plan) :
    (l2Ops x hp hn source plan ρ).1 =
      walshRegionalSourceGatedOperands (selectorPhysicalGoodCatalog (mid x hp) (outer x hp))
        (deterministicBinaryLocatorMatrices (mid x hp) (outer x hp) Finset.univ).1
        (deterministicBinaryLocatorMatrices (mid x hp) (outer x hp) Finset.univ).2
        (l2wmBandAt x ρ.col.1 false source (selectorPhysicalGoodCatalog (mid x hp) (outer x hp))
          (selectorPhysicalSortedSuffixRank (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)))
          (l2wGeom x hp hn source plan ρ).1)
        (l2wmBandAt x ρ.col.1 true source (selectorPhysicalGoodCatalog (mid x hp) (outer x hp))
          (selectorPhysicalSortedSuffixRank (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)))
          (l2wGeom x hp hn source plan ρ).2.1)
        plan.shiftsL plan.shiftsR plan.regions plan.sites plan.capL plan.capR ρ.copy.2.1 ρ.copy.2.2
        ((((finProdFinEquiv (m := x.len) (n := runs x hp)).symm ρ.endpoint).2.val : ℤ)-
          ((mid x hp+outer x hp : ℕ) : ℤ)) := rfl

theorem l2wm_ops_blocks (ρ : L2Req x hp plan) :
    (l2Ops x hp hn source plan ρ).2.1.1.val = (l2wGeom x hp hn source plan ρ).2.2.1 ∧
    (l2Ops x hp hn source plan ρ).2.1.2.val = (l2wGeom x hp hn source plan ρ).2.2.2 := ⟨rfl,rfl⟩

theorem l2wm_labels_eq (ρ ρ' : L2Req x hp plan) (h : ρ.pair = ρ'.pair) (hs : ρ.1.2.1 = ρ'.1.2.1) :
    l2Labels x hp hn source plan ρ = l2Labels x hp hn source plan ρ' := by
  unfold l2Labels
  dsimp only
  rw [l2wm_ops_snd ρ ρ' h, hs]

theorem l2wm_copy_eq (ρ ρ' : L2Req x hp plan) (h : ρ.1.1%l2Copies x hp plan = ρ'.1.1%l2Copies x hp plan) :
    ρ.copy = ρ'.copy := by
  unfold L2Req.copy
  congr 1
  exact Fin.ext h

theorem l2wm_comp_eq [NeZero (outer x hp)] (hW : l2Win x hp ≤ outer x hp) (ρ ρ' : L2Req x hp plan)
    (s : Fin (outer x hp)) (hcol : ρ.col = ρ'.col)
    (hgeom : l2wGeom x hp hn source plan ρ = l2wGeom x hp hn source plan ρ')
    (hrun : ((finProdFinEquiv (m := x.len) (n := runs x hp)).symm ρ.endpoint).2 =
      ((finProdFinEquiv (m := x.len) (n := runs x hp)).symm ρ'.endpoint).2)
    (hside : ρ.1.2.1 = ρ'.1.2.1) :
    l2Comp x hp hn source plan hW ρ s = l2Comp x hp hn source plan hW ρ' s := by
  have hcopy : ρ.copy = ρ'.copy := l2wm_copy_eq ρ ρ' (congrArg (fun c => c.2.1) hcol)
  have hslab : ρ.col.1 = ρ'.col.1 := congrArg (fun c => c.1) hcol
  have h1 : (l2Ops x hp hn source plan ρ).1 = (l2Ops x hp hn source plan ρ').1 := by
    rw [l2wm_ops_fst, l2wm_ops_fst, hslab, hgeom, hcopy, hrun]
  have h2 : (l2Ops x hp hn source plan ρ).2.1 = (l2Ops x hp hn source plan ρ').2.1 := by
    obtain ⟨a1,a2⟩ := l2wm_ops_blocks (hn := hn) (source := source) ρ
    obtain ⟨b1,b2⟩ := l2wm_ops_blocks (hn := hn) (source := source) ρ'
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · rw [a1,b1,hgeom]
    · rw [a2,b2,hgeom]
  have hraw : l2Raw x hp hn source plan ρ = l2Raw x hp hn source plan ρ' := by
    unfold l2Raw
    dsimp only
    rw [h1, h2, hside]
  have hopp : l2Opp x hp plan ρ = l2Opp x hp plan ρ' := by
    unfold l2Opp; rw [hside, hcopy]
  have hrem : l2Rem x hp plan ρ = l2Rem x hp plan ρ' := by
    unfold l2Rem; rw [hside, hopp, hcopy]
  unfold l2Comp
  rw [hrem, hopp, hraw, hside, hcopy]

end Inv

section Entry

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
  {plan : Plan x hp}

theorem l2wm_headD {α : Type*} (l : List α) (d : α) (h : 0 < l.length) : l.headD d = l[0] := by
  cases l with
  | nil => simp at h
  | cons a l => rfl

theorem l2wm_reqOf_self [NeZero (outer x hp)] (hW : l2Win x hp ≤ outer x hp) (ρ : L2Req x hp plan)
    (s : Fin (outer x hp)) :
    l2wReqOf x hp plan (l2wGroupOf x hp hn source plan hW ρ s) ρ.pair ρ.col = ρ.1 := by
  obtain ⟨⟨j,side,d⟩,hj⟩ := ρ
  unfold l2wReqOf l2wGroupOf L2Req.pair L2Req.col L2Req.endpoint
  simp only [finProdFinEquiv_symm_apply,Fin.coe_divNat,Fin.coe_modNat]
  rw [Nat.div_add_mod' (j/l2Copies x hp plan/runs x hp) (x.n*x.n),
    Nat.div_add_mod' (j/l2Copies x hp plan) (runs x hp),Nat.div_add_mod' j (l2Copies x hp plan)]

theorem l2wm_dec_eq [NeZero (outer x hp)] (g : L2WGroup (mid x hp) (outer x hp)) (row : ℕ)
    (col : ℕ × ℕ × ℕ) (ρ : L2Req x hp plan) (h : ρ.1 = l2wReqOf x hp plan g row col) :
    l2wDec x hp plan g row col = some ρ := by
  have hv : (l2wReqOf x hp plan g row col).1 < l2Jobs x hp plan ∧
      (l2wReqOf x hp plan g row col).2.2 < l2Active x hp plan (l2wReqOf x hp plan g row col).1 := by
    rw [← h]; exact ρ.2
  unfold l2wDec
  dsimp only
  rw [dif_pos hv]
  congr 1
  exact Subtype.ext h.symm

theorem l2wm_start [NeZero (outer x hp)] (hW : l2Win x hp ≤ outer x hp) (ρ : L2Req x hp plan)
    (s : Fin (outer x hp)) : l2wStart x hp (l2wGroupOf x hp hn source plan hW ρ s) = s :=
  Fin.ext (Nat.mod_eq_of_lt s.2)

/-- A tile entry with the labels of `ρ` and the component of `(ρ,s)` reads the piece. -/
theorem l2wm_read_eq [NeZero (outer x hp)] (hW : l2Win x hp ≤ outer x hp)
    (g : L2WGroup (mid x hp) (outer x hp)) (ρ : L2Req x hp plan) (s : Fin (outer x hp))
    (hg : g = l2wGroupOf x hp hn source plan hW ρ s)
    (L : Fin (outer x hp) ⊕ Fin (outer x hp) → Bool × Bool) (R : LowRunOuterLetters (outer x hp) → ℤ[X])
    (hL : L = l2Labels x hp hn source plan ρ) (hR : R = l2Comp x hp hn source plan hW ρ (l2wStart x hp g)) :
    (lowWindowRestrictedMixedRead (l2wInside x hp hW g) (l2wCapOf x hp g.rem) L R).coeff ρ.1.2.2 =
      l2Piece x hp hn source plan hW ρ s ∧
    lowWindowMixedGroupKey (l2wInside x hp hW g) L = lowWindowMixedGroupKey (l2wInside x hp hW g) g.key := by
  subst hg hL hR
  have hs := l2wm_start (hn := hn) (source := source) hW ρ s
  constructor
  · have key : ∀ t : Fin (outer x hp), t = s →
        (lowWindowRestrictedMixedRead (fun i => i ∈ selectorLowMixedCyclicSites hW (l2Opp x hp plan ρ) t)
          (l2Cap x hp plan ρ) (l2Labels x hp hn source plan ρ)
          (l2Comp x hp hn source plan hW ρ t)).coeff ρ.1.2.2 = l2Piece x hp hn source plan hW ρ s := by
      rintro t rfl; rfl
    exact key _ hs
  · have key : ∀ t : Fin (outer x hp), t = s →
        lowWindowMixedGroupKey (fun i => i ∈ selectorLowMixedCyclicSites hW (l2Opp x hp plan ρ) t)
          (l2Labels x hp hn source plan ρ) =
        lowWindowMixedGroupKey (fun i => i ∈ selectorLowMixedCyclicSites hW (l2Opp x hp plan ρ) t)
          (lowWindowMixedGroupAnchor (l2Inside x hp plan hW ρ s)
            (lowWindowMixedGroupKey (l2Inside x hp plan hW ρ s) (l2Labels x hp hn source plan ρ))) := by
      intro t ht
      subst t
      exact (lowWindowMixedGroupAnchor_key (l2Inside x hp plan hW ρ s) _).symm
    exact key _ hs

theorem l2wm_A_eq [NeZero (outer x hp)] (hW : l2Win x hp ≤ outer x hp) {w : ℕ}
    (J : SelectorTileScheduledJob w) (Jb : L2WJob (mid x hp) (outer x hp))
    (hA : ∀ u c, J.A u c = l2wAEntry x hp hn source plan hW Jb (finFunctionFinEquiv u).val
      (finFunctionFinEquiv c).val) :
    J.A = selectorLowGroupedPaddedMatrix
      (selectorLowGroupedDegreeSelector (l2wInside x hp hW Jb.grp) (l2wCapOf x hp Jb.grp.rem)
        (l2wCoord x hp hW Jb.grp)
        (fun a : Fin Jb.rows.length => l2wLabelsOf x hp hn source plan Jb.grp Jb.rows[a]
          (Jb.cols.headD (0,0,0)))) := by
  funext u c
  rw [hA]
  unfold l2wAEntry selectorLowGroupedPaddedMatrix selectorLowPrefixLive
  generalize finFunctionFinEquiv u = U
  generalize finFunctionFinEquiv c = C
  by_cases h1 : U.val < Jb.rows.length <;>
    by_cases h2 : C.val < l2wInner x hp hW Jb.grp <;> simp only [h1,h2,and_self,and_false,false_and,
      dite_true,dite_false]

theorem l2wm_B_eq [NeZero (outer x hp)] (hW : l2Win x hp ≤ outer x hp) {w : ℕ}
    (J : SelectorTileScheduledJob w) (Jb : L2WJob (mid x hp) (outer x hp))
    (hB : ∀ c v, J.B c v = l2wBEntry x hp hn source plan hW Jb (finFunctionFinEquiv c).val
      (finFunctionFinEquiv v).val) :
    J.B = selectorLowGroupedPaddedMatrix
      (selectorLowGroupedDegreeStored (l2wInside x hp hW Jb.grp) (l2wCapOf x hp Jb.grp.rem)
        (l2wCoord x hp hW Jb.grp) (lowWindowMixedGroupKey (l2wInside x hp hW Jb.grp) Jb.grp.key)
        (fun b : Fin Jb.cols.length => l2wCompOf x hp hn source plan hW Jb.grp (Jb.rows.headD 0) Jb.cols[b])
        (fun b : Fin Jb.cols.length => Jb.cols[b].2.2)) := by
  funext c v
  rw [hB]
  unfold l2wBEntry selectorLowGroupedPaddedMatrix selectorLowPrefixLive
  generalize finFunctionFinEquiv c = C
  generalize finFunctionFinEquiv v = V
  by_cases h1 : C.val < l2wInner x hp hW Jb.grp <;> by_cases h2 : V.val < Jb.cols.length <;> simp [h1,h2]

end Entry

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, index stage, pairs: the model is the specification

`l2wp_rowMath`: for `q < n²` the model `L2wpGeo` of `l2wpGeoOf` at the residue `l2wpRes` gives
`l2wPairWords` and `l2wKeyAt`. `l2wp_mskFacts`: the catalog masks are below `2^W` and have `k`
complement columns.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open scoped Matrix

noncomputable section

theorem l2wpm_siteMask_eq {N : ℕ} (s : Finset (Fin N)) :
    siteMask s = ∑ i : Fin N, (if i ∈ s then 1 else 0)*2^i.val := by
  simp only [siteMask,ite_mul,one_mul,zero_mul]
  rw [Finset.sum_ite_mem,Finset.univ_inter]

theorem l2wpm_siteMask_lt {N : ℕ} (s : Finset (Fin N)) : siteMask s < 2^N := by
  rw [l2wpm_siteMask_eq]
  calc ∑ i : Fin N, (if i ∈ s then 1 else 0)*2^i.val ≤ ∑ i : Fin N, 2^i.val :=
        Finset.sum_le_sum fun i _ => by split_ifs <;> simp
    _ = ∑ i ∈ Finset.range N, 2^i := Fin.sum_univ_eq_sum_range (fun i => 2^i) N
    _ < 2^N := by
      have := Nat.geomSum_eq (le_refl 2) N
      have h2 : ∑ i ∈ Finset.range N, 2^i = 2^N-1 := by
        rw [this]; simp
      rw [h2]
      have : 0 < 2^N := by positivity
      omega

theorem l2wpm_goodMask {M k : ℕ} (Q : WalshBandBlock M k) :
    selectorPhysicalGoodMask Q = siteMask Q.val := by
  show (walshWordIndex (M+k) (fun i => decide (i ∈ Q.val))).val = _
  rw [l2wpm_siteMask_eq]
  simp only [walshWordIndex,Equiv.trans_apply,Equiv.arrowCongr_apply,finFunctionFinEquiv_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ Q.val <;> simp [h] <;> rfl

theorem l2wpm_testBit {M k : ℕ} (Q : WalshBandBlock M k) (c : ℕ) :
    (siteMask Q.val).testBit c = decide (∃ h : c < M+k, (⟨c,h⟩ : Fin (M+k)) ∈ Q.val) := by
  rw [← l2wpm_goodMask]
  by_cases hc : c < M+k
  · have := walshWordIndex_testBit (fun i => decide (i ∈ Q.val)) ⟨c,hc⟩
    simp only at this
    show (walshWordIndex (M+k) _).val.testBit c = _
    rw [this]; simp [hc]
  · rw [show selectorPhysicalGoodMask Q = (walshWordIndex (M+k) (fun i => decide (i ∈ Q.val))).val
      from rfl,Nat.testBit_lt_two_pow (lt_of_lt_of_le (walshWordIndex (M+k) _).isLt
        (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    simp [hc]

theorem l2wpm_cols {M k : ℕ} (G : L2wpGeo) (hW : G.W = M+k) (Q : WalshBandBlock M k) :
    G.cols (siteMask Q.val) = (retainedIndices Q.valᶜ).map Fin.val := by
  unfold L2wpGeo.cols retainedIndices
  rw [hW,List.map_reverse,List.filter_reverse,← List.map_coe_finRange_eq_range,List.filter_map]
  congr 2
  refine List.filter_congr fun j _ => ?_
  simp only [Function.comp,l2wpm_testBit,Finset.mem_compl]
  by_cases h : j ∈ Q.val <;> simp [h]

theorem l2wpm_cols_length {M k : ℕ} (G : L2wpGeo) (hW : G.W = M+k) (Q : WalshBandBlock M k) :
    (G.cols (siteMask Q.val)).length = k := by
  rw [l2wpm_cols G hW,List.length_map,retainedIndices_length,Finset.card_compl,Fintype.card_fin,
    Q.property]
  omega

theorem l2wpm_cols_getD {M k : ℕ} (G : L2wpGeo) (hW : G.W = M+k) (Q : WalshBandBlock M k)
    (j : Fin k) : (G.cols (siteMask Q.val)).getD j.val 0 = (binaryLocatorIndex M k Q (.inr j)).val := by
  have hl : j.val < (retainedIndices Q.valᶜ).length := by
    have := l2wpm_cols_length G hW Q
    rw [l2wpm_cols G hW,List.length_map] at this; omega
  rw [l2wpm_cols G hW,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hl]
  rfl

theorem l2wpm_sign {k : ℕ} (A : Matrix (Fin k) (Fin k) (ZMod 2)) (v : Fin k → Bool) (j : Fin k) :
    (if (walshVectorEquiv k).symm (Aᵀ *ᵥ walshVectorEquiv k v) j then 1 else 0) =
      (∑ i : Fin k, (A i j).val*(if v i then 1 else 0)) % 2 := by
  set N := ∑ i : Fin k, (A i j).val*(if v i then 1 else 0) with hN
  have hS : (Aᵀ *ᵥ walshVectorEquiv k v) j = (N : ZMod 2) := by
    simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,hN,Nat.cast_sum,Nat.cast_mul,
      ZMod.natCast_val,ZMod.cast_id',id]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : v i <;> simp [walshVectorEquiv,walshBitEquiv,h]
  have hv : ((N : ZMod 2)).val = N % 2 := ZMod.val_natCast 2 N
  have e : (walshVectorEquiv k).symm (Aᵀ *ᵥ walshVectorEquiv k v) j =
      decide ((Aᵀ *ᵥ walshVectorEquiv k v) j = 1) := rfl
  rw [e,hS]
  rw [← hv]
  generalize (N : ZMod 2) = z
  fin_cases z <;> rfl

theorem l2wpm_key (x : OracleInst) (hp : 0 < x.p)
    (lab : Fin (outer x hp) ⊕ Fin (outer x hp) → Bool × Bool) (F S : ℕ → ℕ)
    (hF : ∀ t : Fin (outer x hp), F t.val = if (lab (.inl t)).1 then 1 else 0)
    (hF' : ∀ t : Fin (outer x hp), F (outer x hp+t.val) = if (lab (.inr t)).1 then 1 else 0)
    (hS : ∀ t : Fin (outer x hp), S t.val = if (lab (.inl t)).2 then 1 else 0)
    (hS' : ∀ t : Fin (outer x hp), S (outer x hp+t.val) = if (lab (.inr t)).2 then 1 else 0)
    (opp : Bool) (st : ℕ) :
    l2wKeyCode (l2wAnchorAt x hp lab opp st) = l2wpKeyOf F S (outer x hp) (l2Win x hp) opp st := by
  unfold l2wKeyCode l2wpKeyOf
  rw [← finSumFinEquiv.sum_comp,Fintype.sum_sum_type,two_mul,Finset.sum_range_add]
  simp only [Equiv.symm_apply_apply]
  simp only [finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,Fin.val_castAdd,Fin.val_natAdd]
  congr 1
  · rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun t _ => ?_
    have h := t.isLt
    have e1 := hF t
    have e2 := hS t
    have hd : l2wpDig F S (outer x hp) (l2Win x hp) opp st t.val =
        if (!opp && decide ((t.val+outer x hp-st%outer x hp)%outer x hp < l2Win x hp)) then F t
        else F t+2*S t := by simp only [l2wpDig,h,if_true]
    rw [hd]
    simp only [l2wAnchorAt,l2wInsideAt]
    by_cases hC : (!opp && decide ((t.val+outer x hp-st%outer x hp)%outer x hp < l2Win x hp)) = true
    · simp only [hC,if_true]; rw [e1]; cases (lab (.inl t)).1 <;> simp
    · simp only [hC,Bool.false_eq_true,if_false]; rw [e1,e2]
      cases (lab (.inl t)).1 <;> cases (lab (.inl t)).2 <;> simp
  · rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun t _ => ?_
    have h := t.isLt
    have e1 := hF' t
    have e2 := hS' t
    have hd : l2wpDig F S (outer x hp) (l2Win x hp) opp st (outer x hp+t.val) =
        if (opp && decide ((t.val+outer x hp-st%outer x hp)%outer x hp < l2Win x hp))
        then 2*S (outer x hp+t.val) else F (outer x hp+t.val)+2*S (outer x hp+t.val) := by
      simp only [l2wpDig,if_neg (show ¬ outer x hp+t.val < outer x hp by omega),
        show outer x hp+t.val-outer x hp = t.val by omega]
    rw [hd]
    simp only [l2wAnchorAt,l2wInsideAt]
    by_cases hC : (opp && decide ((t.val+outer x hp-st%outer x hp)%outer x hp < l2Win x hp)) = true
    · simp only [hC,if_true]; rw [e2]; cases (lab (.inr t)).2 <;> simp
    · simp only [hC,Bool.false_eq_true,if_false]; rw [e1,e2]
      cases (lab (.inr t)).1 <;> cases (lab (.inr t)).2 <;> simp

theorem l2wpm_decode (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)
    (r : Fin (selectorPhysicalBandWidth (selectorPhysicalGoodCatalog (mid x hp) (outer x hp))))
    (z : ℕ) (hr : r.val = z%(l2wpGeoOf x hp).width) :
    siteMask ((selectorPhysicalSortedSuffixRank
        (selectorPhysicalGoodCatalog (mid x hp) (outer x hp))).symm r).1.val.val =
        (l2wpGeoOf x hp).mask z ∧
      (∀ j, ((selectorPhysicalSortedSuffixRank
        (selectorPhysicalGoodCatalog (mid x hp) (outer x hp))).symm r).2.1 j =
          ((l2wpGeoOf x hp).w1 z).testBit j.val) ∧
      (∀ j, ((selectorPhysicalSortedSuffixRank
        (selectorPhysicalGoodCatalog (mid x hp) (outer x hp))).symm r).2.2 j =
          ((l2wpGeoOf x hp).w2 z).testBit j.val) := by
  obtain ⟨h1,h2,h3⟩ := selectorPhysicalSortedSuffixRank_decode
    (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)) r
  set s := (selectorPhysicalSortedSuffixRank
    (selectorPhysicalGoodCatalog (mid x hp) (outer x hp))).symm r with hs
  have hW : (l2wpGeoOf x hp).width = selectorPhysicalBandWidth
      (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)) := rfl
  refine ⟨?_,fun j => ?_,fun j => ?_⟩
  · have hread := selectorPhysicalGoodRank_read (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)) s.1
    simp only at hread
    rw [← l2wpm_goodMask,← hread]
    show _ = (l2wSorted x hp)[(l2wpGeoOf x hp).rank z]?.getD 0
    have hrk : (l2wpGeoOf x hp).rank z = (selectorPhysicalGoodRank
        (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)) s.1).val := by
      rw [h1,hr]; rfl
    rw [hrk,List.getElem?_eq_getElem]
    · rfl
  · rw [← walshWordIndex_testBit s.2.1 j,h2,hr]; rfl
  · rw [← walshWordIndex_testBit s.2.2 j,h3,hr]; rfl

theorem l2wpm_pos (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)
    {q : ℕ} (hq : q < x.n*x.n) :
    (finProdFinEquiv ((oracleUnitPackedLayout x q hp).positions source hn).1).val =
        (l2wpGeoOf x hp).zl (l2wpRes x source q) q ∧
    (finProdFinEquiv ((oracleUnitPackedLayout x q hp).positions source hn).2).val =
        (l2wpGeoOf x hp).zr (l2wpRes x source q) q := by
  have hpos : (0 : ℤ) < (x.p : ℤ) := by exact_mod_cast hp
  have hq' : x.ab+q/x.n*x.n+q%x.n = x.ab+q := by rw [Nat.add_assoc,Nat.div_add_mod']
  rw [finProdFinEquiv_apply_val,finProdFinEquiv_apply_val]
  simp only [OraclePackedLayout.positions,oracleUnitPackedLayout,cyclicRequestPosition,Fin.val_mk,
    oraclePackedTarget,oracleFoldRows,oracleFoldPair,Nat.mod_eq_of_lt hq,neg_neg,hq']
  unfold L2wpGeo.zl L2wpGeo.zr l2wpRes
  have hR0 : 0 ≤ source (x.ab+q)%(x.p : ℤ) := Int.emod_nonneg _ hpos.ne'
  obtain ⟨m,hm⟩ := Int.eq_ofNat_of_zero_le hR0
  rw [hm]
  simp only [l2wpGeoOf,Int.toNat_natCast]
  constructor
  · rw [← Int.natCast_mod,Int.toNat_natCast]
  · rw [← Int.natCast_div,Int.toNat_natCast]

theorem l2wpm_sgn (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)
    (Q : WalshBandBlock (mid x hp) (outer x hp)) (v : Fin (outer x hp) → Bool) (z z' : ℕ)
    (hQ : siteMask Q.val = (l2wpGeoOf x hp).mask z)
    (hv : ∀ i, v i = ((l2wpGeoOf x hp).w2 z').testBit i.val) (t : Fin (outer x hp)) :
    (l2wpGeoOf x hp).sgn z z' t.val = if (walshVectorEquiv _).symm
      ((walshOuterRestriction (pcΓ x hp).2 Q)ᵀ *ᵥ walshVectorEquiv _ v) t then 1 else 0 := by
  rw [l2wpm_sign]
  unfold L2wpGeo.sgn
  rw [← hQ,l2wpm_cols_getD _ rfl Q t]
  congr 1
  rw [show (l2wpGeoOf x hp).k = outer x hp from rfl,Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc : (binaryLocatorIndex (mid x hp) (outer x hp) Q (.inr t)).val < pcW x hp :=
    (binaryLocatorIndex (mid x hp) (outer x hp) Q (.inr t)).isLt
  show (if h : i.val < outer x hp ∧ (binaryLocatorIndex (mid x hp) (outer x hp) Q (.inr t)).val <
      pcW x hp then ((pcΓ x hp).2 ⟨i.val,h.1⟩ ⟨_,h.2⟩).val else 0)*
      l2wpBit ((l2wpGeoOf x hp).w2 z') i.val = _
  rw [dif_pos ⟨i.isLt,hc⟩]
  unfold l2wpBit
  rw [hv i]
  rfl

/-- The catalog masks are `W`-bit masks with `k` zero bits; `Γ.2` entries are bits; at least
one good set. -/
theorem l2wp_mskFacts (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) :
    1 ≤ pcB x hp ∧ pcB x hp ≤ 2^pcW x hp ∧
    (∀ t < pcB x hp, (l2wpGeoOf x hp).msk t < 2^pcW x hp ∧
      ((l2wpGeoOf x hp).cols ((l2wpGeoOf x hp).msk t)).length = outer x hp) ∧
    ∀ i j, (l2wpGeoOf x hp).g i j ≤ 1 := by
  refine ⟨?_,?_,fun t ht => ?_,fun i j => ?_⟩
  · have h := selectorPhysicalGoodCatalog_density (mid x hp) (outer x hp)
    have hc : (1 : ℝ) ≤ ((mid x hp+outer x hp).choose (mid x hp) : ℕ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have : (0 : ℝ) < ((selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card : ℕ) := by
      refine lt_of_lt_of_le ?_ h; nlinarith
    have h2 : 0 < (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card := by exact_mod_cast this
    exact h2
  · unfold pcB
    refine (Finset.card_le_univ _).trans ?_
    refine (Fintype.card_subtype_le _).trans ?_
    simp
  · have hl : t < (l2wSorted x hp).length := by
      unfold l2wSorted; rw [Finset.length_sort,Finset.card_map]; exact ht
    have hm : (l2wpGeoOf x hp).msk t = (l2wSorted x hp)[t] := by
      show (l2wSorted x hp)[t]?.getD 0 = _
      rw [List.getElem?_eq_getElem hl]; rfl
    have hmem := List.getElem_mem hl
    unfold l2wSorted at hmem
    rw [Finset.mem_sort] at hmem
    obtain ⟨Q,-,hQ⟩ := Finset.mem_map.mp hmem
    rw [hm]
    unfold l2wSorted
    rw [← hQ,l2wpm_goodMask]
    exact ⟨l2wpm_siteMask_lt Q.val,l2wpm_cols_length _ rfl Q⟩
  · show (if h : i < outer x hp ∧ j < pcW x hp then ((pcΓ x hp).2 ⟨i,h.1⟩ ⟨j,h.2⟩).val else 0) ≤ 1
    split_ifs
    · exact Nat.le_of_lt_succ (ZMod.val_lt _)
    · exact Nat.zero_le _

set_option maxHeartbeats 1000000 in
/-- The row of pair `q` in the model. -/
theorem l2wp_rowMath (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
    (source : ℕ → ℤ) {q : ℕ} (hq : q < x.n*x.n) :
    l2wPairWords x hp hn source q =
      ((l2wpGeoOf x hp).band ((l2wpGeoOf x hp).zl (l2wpRes x source q) q),
        (l2wpGeoOf x hp).band ((l2wpGeoOf x hp).zr (l2wpRes x source q) q),
        (l2wpGeoOf x hp).mask ((l2wpGeoOf x hp).zl (l2wpRes x source q) q),
        (l2wpGeoOf x hp).mask ((l2wpGeoOf x hp).zr (l2wpRes x source q) q)) ∧
    ∀ (side opp : Bool) (start : ℕ), start < outer x hp →
      l2wKeyAt x hp hn source q side opp start =
        (l2wpGeoOf x hp).key ((l2wpGeoOf x hp).zl (l2wpRes x source q) q)
          ((l2wpGeoOf x hp).zr (l2wpRes x source q) q) side opp start := by
  obtain ⟨p1,p2⟩ := l2wpm_pos x hp hn source hq
  have hw := selectorPhysicalBandWidth_pos (selectorPhysicalGoodCatalog (mid x hp) (outer x hp))
    (selectorPhysicalGoodCatalog_density (mid x hp) (outer x hp))
  obtain ⟨dL1,dL2,dL3⟩ := l2wpm_decode x hp
    ⟨(finProdFinEquiv ((oracleUnitPackedLayout x q hp).positions source hn).1).val %
      selectorPhysicalBandWidth (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)),
      Nat.mod_lt _ hw⟩ ((l2wpGeoOf x hp).zl (l2wpRes x source q) q) (by rw [← p1]; rfl)
  obtain ⟨dR1,dR2,dR3⟩ := l2wpm_decode x hp
    ⟨(finProdFinEquiv ((oracleUnitPackedLayout x q hp).positions source hn).2).val %
      selectorPhysicalBandWidth (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)),
      Nat.mod_lt _ hw⟩ ((l2wpGeoOf x hp).zr (l2wpRes x source q) q) (by rw [← p2]; rfl)
  refine ⟨?_,fun side opp start _ => ?_⟩
  · simp only [l2wPairWords,l2wGeomAt]
    rw [dL1,dR1]
    simp only [L2wpGeo.band]
    rw [← p1,← p2]
    rfl
  · unfold l2wKeyAt L2wpGeo.key
    refine l2wpm_key x hp _ _ _ (fun t => ?_) (fun t => ?_) (fun t => ?_) (fun t => ?_) opp start
    · have h := t.isLt
      simp only [L2wpGeo.fst,show t.val < (l2wpGeoOf x hp).k from h,if_true,l2wpBit]
      cases side
      · show _ = if (l2wSuffixAt x hp hn source q).1.2.1 t then 1 else 0
        rw [show (l2wSuffixAt x hp hn source q).1.2.1 t = _ from dL2 t]; simp
      · show _ = if (l2wSuffixAt x hp hn source q).2.2.1 t then 1 else 0
        rw [show (l2wSuffixAt x hp hn source q).2.2.1 t = _ from dR2 t]; simp
    · have h := t.isLt
      simp only [L2wpGeo.fst,show ¬ (outer x hp+t.val < (l2wpGeoOf x hp).k) from
        fun h' => absurd h' (by show ¬ outer x hp+t.val < outer x hp; omega),if_false,l2wpBit,
        show outer x hp+t.val-(l2wpGeoOf x hp).k = t.val from by show outer x hp+t.val-outer x hp = _; omega]
      cases side
      · show _ = if (l2wSuffixAt x hp hn source q).2.2.1 t then 1 else 0
        rw [show (l2wSuffixAt x hp hn source q).2.2.1 t = _ from dR2 t]; simp
      · show _ = if (l2wSuffixAt x hp hn source q).1.2.1 t then 1 else 0
        rw [show (l2wSuffixAt x hp hn source q).1.2.1 t = _ from dL2 t]; simp
    · have h := t.isLt
      simp only [L2wpGeo.snd,show t.val < (l2wpGeoOf x hp).k from h,if_true]
      cases side
      · exact l2wpm_sgn x hp _ _ _ _ dL1 dR3 t
      · exact l2wpm_sgn x hp _ _ _ _ dR1 dL3 t
    · have h := t.isLt
      simp only [L2wpGeo.snd,show ¬ (outer x hp+t.val < (l2wpGeoOf x hp).k) from
        fun h' => absurd h' (by show ¬ outer x hp+t.val < outer x hp; omega),if_false,
        show outer x hp+t.val-(l2wpGeoOf x hp).k = t.val from by show outer x hp+t.val-outer x hp = _; omega]
      cases side
      · exact l2wpm_sgn x hp _ _ _ _ dR1 dL3 t
      · exact l2wpm_sgn x hp _ _ _ _ dL1 dR3 t


end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Dict words math: the band width fits (`W ≤ N` on the regular set)
-/

namespace APSPResearch
namespace Frontier

open Filter Light Light.Filter2 APSP.PriceCertificate

noncomputable section

theorem h2q3w_fit_ev : ∀ᶠ n : ℕ in atTop, ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p),
    x.n = n → x.s = fullFoldWitnessBlock n → 2 ≤ x.p →
    (x.p : ℝ) ≤ (x.n : ℝ)^(fullFoldWitnessBlockExponent+1/10^14) →
    selectorPhysicalBandWidth (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)) ≤
      x.n*oracleUnitSide x.p := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ)^((1/10^12 : ℝ)-12/10^14)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop ((2*(4 : ℝ)^1000)^12), eventually_ge_atTop 1]
    with n hn hn1
  intro x _ hp hx hs hp2 hpn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := by linarith
  set A : ℝ := (n : ℝ)^((1/10^14 : ℝ)) with hA
  have hA1 : 1 ≤ A := Real.one_le_rpow hnR (by norm_num)
  have hUpper : (x.p : ℝ) ≤ A*(n : ℝ)^fullFoldWitnessBlockExponent := by
    have : (x.n : ℝ) = n := by rw [hx]
    rw [this] at hpn
    rw [hA, ← Real.rpow_add hn0, add_comm]
    exact hpn
  have hReserve : (2*(4 : ℝ)^1000*A)^savedFullFoldBandRate ≤ (n : ℝ)^(1/10^12 : ℝ) := by
    have hInput : (1 : ℝ) ≤ 2*(4 : ℝ)^1000*A := by
      have hFour : (1 : ℝ) ≤ 4^1000 := one_le_pow₀ (by norm_num)
      nlinarith only [mul_le_mul hFour hA1 (by positivity) (by positivity)]
    have hT : savedFullFoldBandRate ≤ 12 := savedFullFoldBandRate_upper.le.trans (by norm_num)
    calc (2*(4 : ℝ)^1000*A)^savedFullFoldBandRate ≤ (2*(4 : ℝ)^1000*A)^(12 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hInput hT
      _ = (2*(4 : ℝ)^1000)^12*A^12 := by
          have h12 : ∀ y : ℝ, y^(12 : ℝ) = y^(12 : ℕ) := fun y => by
            exact_mod_cast Real.rpow_natCast y 12
          rw [h12, mul_pow]
      _ ≤ (n : ℝ)^((1/10^12 : ℝ)-12/10^14)*A^12 :=
          mul_le_mul_of_nonneg_right hn (by positivity)
      _ = (n : ℝ)^(1/10^12 : ℝ) := by
          rw [hA, ← Real.rpow_natCast ((n : ℝ)^((1/10^14 : ℝ))) 12, ← Real.rpow_mul hn0.le,
            ← Real.rpow_add hn0]
          congr 1
          push_cast
          ring
  have := selectorPhysicalBands_witnessFit_rounded (x := x) (index := 0) hp (by omega)
    (by omega) (by rw [hx]; exact hs) fullFoldWitnessBlockExponent A
    (by unfold fullFoldWitnessBlockExponent; positivity) le_rfl hA1 (by simpa [hx] using hUpper) (by simpa [hx] using hReserve)
  exact this _

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P3 (`num`): the arithmetic of `powF` and `capHat`
-/

namespace APSPResearch
namespace Frontier

open APSPResearch.Mix

noncomputable section

theorem h2q3s_mulUp_pow_eq (v K : ℕ) (hK : 1 ≤ K) :
    Greedy.mulUp v (K+1) K = (v*(K+1)+(K-1))/K := by
  unfold Greedy.mulUp
  congr 1
  omega

theorem h2q3s_shrUp_one (v : ℕ) : Greedy.shrUp v 1 = (v+1)/2 := by
  unfold Greedy.shrUp; norm_num

/-- `m' = ⌈m (K+1)/K⌉ ≤ 2m` for `m ≥ 1`. -/
theorem h2q3s_mp_le (m K : ℕ) (hm : 1 ≤ m) (hK : 1 ≤ K) : (m*(K+1)+(K-1))/K ≤ 2*m := by
  apply Nat.div_le_of_le_mul
  obtain ⟨k0, rfl⟩ : ∃ k0, K = k0+1 := ⟨K-1, by omega⟩
  simp only [Nat.add_sub_cancel]
  obtain ⟨m0, rfl⟩ : ∃ m0, m = m0+1 := ⟨m-1, by omega⟩
  nlinarith

theorem h2q3s_powF_step (K b j : ℕ) (hK : 1 ≤ K) :
    Greedy.powF K b (j+1) =
      if 2^(b+1) ≤ ((Greedy.powF K b j).1*(K+1)+(K-1))/K then
        ((((Greedy.powF K b j).1*(K+1)+(K-1))/K+1)/2, (Greedy.powF K b j).2+1)
      else (((Greedy.powF K b j).1*(K+1)+(K-1))/K, (Greedy.powF K b j).2) := by
  show (let me := Greedy.powF K b j
        let m' := Greedy.mulUp me.1 (K+1) K
        if 2^(b+1) ≤ m' then (Greedy.shrUp m' 1, me.2+1) else (m', me.2)) = _
  simp only [h2q3s_mulUp_pow_eq _ K hK, h2q3s_shrUp_one]

theorem h2q3s_powF_bd (K b : ℕ) (hK : 1 ≤ K) :
    ∀ j, 2^b ≤ (Greedy.powF K b j).1 ∧ (Greedy.powF K b j).1 < 2^(b+1) := by
  intro j
  induction j with
  | zero => simp [Greedy.powF, pow_succ]
  | succ j ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [h2q3s_powF_step K b j hK]
    have hpos : 1 ≤ (Greedy.powF K b j).1 := le_trans Nat.one_le_two_pow h1
    have hle := h2q3s_mp_le _ K hpos hK
    have hge : (Greedy.powF K b j).1 ≤ ((Greedy.powF K b j).1*(K+1)+(K-1))/K := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      nlinarith
    split_ifs with hbig
    · have hp : 2^(b+1) = 2^b*2 := by ring
      have hq : 2^(b+2) = 2^(b+1)*2 := by ring
      constructor <;> omega
    · constructor
      · omega
      · omega

theorem h2q3s_powF_e_le (K b : ℕ) (hK : 1 ≤ K) : ∀ j, (Greedy.powF K b j).2 ≤ j := by
  intro j
  induction j with
  | zero => simp [Greedy.powF]
  | succ j ih =>
    rw [h2q3s_powF_step K b j hK]
    split_ifs <;> simp <;> omega


theorem h2q3s_ceil_one (m D : ℕ) (hm : 1 ≤ m) (hD : m ≤ D) : (m+D-1)/D = 1 := by
  apply Nat.div_eq_of_lt_le <;> omega

theorem h2q3s_ceil_le (m b s : ℕ) (hm : m < 2^(b+1)) (hs : 1 ≤ s) :
    (m+2^s-1)/2^s ≤ 2^b := by
  have h2 : 2 ≤ 2^s := by
    calc 2 = 2^1 := by norm_num
      _ ≤ 2^s := Nat.pow_le_pow_right (by norm_num) hs
  have hp : 2^(b+1) = 2^b*2 := by ring
  have h3 : 2^b*2 ≤ 2^b*2^s := Nat.mul_le_mul_left _ h2
  have h4 := mul_comm (2^s) (2^b)
  rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
  omega

theorem h2q3s_cap_eq (K b X u t : ℕ) (hK : 1 ≤ K) (ht : ¬ t ≤ X + (Greedy.powF K b u).2) :
    Greedy.capHat K b X u t =
      ((Greedy.powF K b u).1 + 2^(min (t-(X+(Greedy.powF K b u).2)) (b+2)) - 1) /
        2^(min (t-(X+(Greedy.powF K b u).2)) (b+2)) := by
  obtain ⟨h1, h2⟩ := h2q3s_powF_bd K b hK u
  unfold Greedy.capHat
  rw [if_neg ht]
  set m := (Greedy.powF K b u).1
  set e := (Greedy.powF K b u).2
  have hm1 : 1 ≤ m := le_trans Nat.one_le_two_pow h1
  have hs : 1 ≤ t - (X+e) := by omega
  unfold Greedy.shrUp
  by_cases hsb : t - (X+e) ≤ b+2
  · rw [min_eq_left hsb]
    exact min_eq_right (h2q3s_ceil_le m b _ h2 hs)
  · have hmin : min (t-(X+e)) (b+2) = b+2 := min_eq_right (by omega)
    rw [hmin]
    have hp : 2^(b+2) = 2^(b+1)*2 := by ring
    have hbs : 2^(b+2) ≤ 2^(t-(X+e)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e1 : (m + 2^(b+2) - 1)/2^(b+2) = 1 := h2q3s_ceil_one (m + 0) (2^(b+2)) hm1 (by omega)
    have e2 : (m + 2^(t-(X+e)) - 1)/2^(t-(X+e)) = 1 :=
      h2q3s_ceil_one m (2^(t-(X+e))) hm1 (by omega)
    rw [e1, e2]
    exact min_eq_right Nat.one_le_two_pow


end

end Frontier
end APSPResearch

end

section

/-!
# L2 writer, panel fit (4/4 b): the group inventory (`l2w_inventory`)

A pair `(g, c)` with `c` a column of the group `g` comes from a request `ρ` at a start. So
* `(bandL, bandR, blockL, blockR, run, side, start, slab, degree, copy rank)` ranges over a
  product of size `bands²·good²·runs·2·k·slabs·cut·copies`;
* the opposite axis and `rem` are functions of `(side, copy rank)`, and the key is an anchor of
  the window sites, of which there are at most `2^W·4^{2k-W} = 4^{2k}/2^W`;
* the channel axis is the more used one, so `2·rem ≤ M-|channel|` and
  `inner(g) ≤ ball(W, (M-a)/2·W/k)`;
* the copy ranks biject with `channels × shifts`, and the channels of size `a` number `C(2M,a)`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open Classical

noncomputable section

set_option linter.unusedSectionVars false

/-! ## Pure lemmas -/

theorem l2wp_used_sum {M : ℕ} (right : Bool) (ch : Finset (LowRunSite M)) :
    selectorLowChannelAxisUsed right false ch+selectorLowChannelAxisUsed right true ch = ch.card := by
  have hL : (Finset.univ.filter fun i : Fin M => Sum.inl i ∈ ch) = ch.toLeft := by
    ext i; simp [Finset.mem_toLeft]
  have hR : (Finset.univ.filter fun i : Fin M => Sum.inr i ∈ ch) = ch.toRight := by
    ext i; simp [Finset.mem_toRight]
  unfold selectorLowChannelAxisUsed
  cases right
  · simp only [selectorLowCyclicAxis,bne_self_eq_false,Bool.bne_true,Bool.not_false,
      Bool.false_eq_true,if_false,if_true]
    rw [hL,hR,Finset.card_toLeft_add_card_toRight]
  · simp only [selectorLowCyclicAxis,bne_self_eq_false,Bool.bne_false,Bool.false_eq_true,
      if_false,if_true]
    rw [hL,hR,add_comm,Finset.card_toLeft_add_card_toRight]

/-- The more used axis leaves `2·rem ≤ M-a`. -/
theorem l2wp_rem_le {M : ℕ} (right : Bool) (ch : Finset (LowRunSite M)) :
    M/2-selectorLowChannelAxisUsed right (selectorLowCyclicChannelAxis right ch) ch ≤ (M-ch.card)/2 := by
  rw [selectorLowCyclicChannelAxis_used]
  have := l2wp_used_sum right ch
  omega

theorem l2wp_ball_mono {W c c' : ℕ} (h : c ≤ c') : binaryBallVolume W c ≤ binaryBallVolume W c' := by
  rw [binaryBallVolume_eq_sum_choose,binaryBallVolume_eq_sum_choose]
  exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (by omega))

theorem l2wp_group_ext {M k : ℕ} {g g' : L2WGroup M k} (h1 : g.bandL = g'.bandL) (h2 : g.bandR = g'.bandR)
    (h3 : g.blockL = g'.blockL) (h4 : g.blockR = g'.blockR) (h5 : g.run = g'.run) (h6 : g.side = g'.side)
    (h7 : g.opp = g'.opp) (h8 : g.rem = g'.rem) (h9 : g.start = g'.start) (h10 : g.key = g'.key) :
    g = g' := by
  cases g; cases g'; simp only at *; subst_vars; rfl

/-! ## Anchors -/

section Anchors

variable {k W : ℕ} [NeZero k] (hW : W ≤ k)

/-- The anchors of the window sites of `(opp, start)`. -/
def l2wpAnch (o : Bool) (st : Fin k) : Finset (Fin k ⊕ Fin k → Bool × Bool) :=
  Finset.univ.image (lowWindowMixedGroupAnchor (fun i => i ∈ selectorLowMixedCyclicSites hW o st))

theorem l2wp_sites_card (o : Bool) (st : Fin k) : (selectorLowMixedCyclicSites hW o st).card = W := by
  unfold selectorLowMixedCyclicSites
  simp

theorem l2wp_anch_card (o : Bool) (st : Fin k) : (l2wpAnch hW o st).card ≤ 4^(2*k)/2^W := by
  unfold l2wpAnch
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_univ,lowWindowMixedGroup_card,Fintype.card_subtype_compl,Fintype.card_coe,
    l2wp_sites_card,Fintype.card_sum,Fintype.card_fin]
  have hWk : W ≤ k+k := by omega
  have e : 4^(2*k) = 2^W*(2^W*4^(k+k-W)) := by
    rw [← mul_assoc,← mul_pow,show (2*2 : ℕ) = 4 by norm_num,← pow_add,
      show W+(k+k-W) = 2*k by omega]
  rw [e,Nat.mul_div_cancel_left _ (by positivity)]

end Anchors

/-! ## The inventory -/

section Inv

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
  {plan : Plan x hp} [NeZero (outer x hp)] {hW : l2Win x hp ≤ outer x hp}
  {D : List (L2WJob (mid x hp) (outer x hp))}

variable (x hp plan) in
/-- The channel of a copy rank. -/
def l2wpCh (y : ℕ) : Finset (LowRunSite (mid x hp)) :=
  if h : y < l2Copies x hp plan then ((l2Rank x hp plan).symm ⟨y,h⟩).1.val else ∅

theorem l2wp_ch_eq (ρ : L2Req x hp plan) : l2wpCh x hp plan (ρ.1.1%l2Copies x hp plan) = ρ.copy.1.val := by
  unfold l2wpCh
  rw [dif_pos ρ.mod_lt]
  rfl

/-- The geometry of a request lies in the band/block ranges. -/
theorem l2wp_geom_bounds (ρ : L2Req x hp plan) :
    (l2wGeom x hp hn source plan ρ).1 < x.n*oracleUnitSide x.p/
        selectorPhysicalBandWidth (selectorPhysicalGoodCatalog (mid x hp) (outer x hp))+1 ∧
    (l2wGeom x hp hn source plan ρ).2.1 < x.n*oracleUnitSide x.p/
        selectorPhysicalBandWidth (selectorPhysicalGoodCatalog (mid x hp) (outer x hp))+1 ∧
    (l2wGeom x hp hn source plan ρ).2.2.1 ∈
      (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).image Subtype.val ∧
    (l2wGeom x hp hn source plan ρ).2.2.2 ∈
      (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).image Subtype.val := by
  refine ⟨?_,?_,?_,?_⟩ <;> dsimp only [l2wGeom]
  · exact Nat.lt_succ_of_le (Nat.div_le_div_right (Fin.is_lt _).le)
  · exact Nat.lt_succ_of_le (Nat.div_le_div_right (Fin.is_lt _).le)
  · exact Finset.mem_image.mpr ⟨_,Subtype.property _,rfl⟩
  · exact Finset.mem_image.mpr ⟨_,Subtype.property _,rfl⟩

/-- The facts of a (group, column) pair. -/
theorem l2wp_elem (h : L2WPlanGood x hp hn source plan hW D) {g : L2WGroup (mid x hp) (outer x hp)}
    {c : ℕ × ℕ × ℕ} (hc : c ∈ l2wGroupCols D g) :
    g.bandL < x.n*oracleUnitSide x.p/
        selectorPhysicalBandWidth (selectorPhysicalGoodCatalog (mid x hp) (outer x hp))+1 ∧
    g.bandR < x.n*oracleUnitSide x.p/
        selectorPhysicalBandWidth (selectorPhysicalGoodCatalog (mid x hp) (outer x hp))+1 ∧
    g.blockL ∈ (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).image Subtype.val ∧
    g.blockR ∈ (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).image Subtype.val ∧
    g.run < runs x hp ∧ c.1 < (x.n+x.s-1)/x.s ∧ c.2.1 < l2Copies x hp plan ∧
    c.2.2 < selectorLowFullFoldCutoff (mid x hp) ∧
    g.opp = selectorLowCyclicChannelAxis g.side (l2wpCh x hp plan c.2.1) ∧
    g.rem = mid x hp/2-selectorLowChannelAxisUsed g.side g.opp (l2wpCh x hp plan c.2.1) ∧
    ∃ hst : g.start < outer x hp, g.key ∈ l2wpAnch hW g.opp ⟨g.start,hst⟩ := by
  obtain ⟨j,hgj,hcj⟩ := l2wp_mem_cols.mp hc
  obtain ⟨b,hb,rfl⟩ := List.mem_iff_getElem.mp hcj
  obtain ⟨ρ,s,-,g1,-,c1⟩ := h.2.1 ⟨j,⟨0,(h.2.2.1 j).2.1⟩,⟨b,hb⟩⟩
  have hg : g = l2wGroupOf x hp hn source plan hW ρ s := hgj.symm.trans g1
  change D[j].cols[b] = ρ.col at c1
  rw [c1,hg]
  have hN := l2wp_N2_pos hn
  obtain ⟨b1,b2,b3,b4⟩ := l2wp_geom_bounds (hn := hn) (source := source) ρ
  have hch := l2wp_ch_eq ρ
  refine ⟨b1,b2,b3,b4,l2wp_run_lt ρ,(Nat.div_lt_iff_lt_mul hN).2 (l2wp_q_lt ρ),ρ.mod_lt,?_,?_,?_,
    s.isLt,?_⟩
  · have h1 := ρ.2.2
    change ρ.1.2.2 < selectorLowFullFoldCutoff (mid x hp)
    unfold l2Active at h1
    omega
  · change l2Opp x hp plan ρ = selectorLowCyclicChannelAxis ρ.1.2.1 (l2wpCh x hp plan (ρ.1.1%l2Copies x hp plan))
    rw [hch]; rfl
  · change l2Rem x hp plan ρ = mid x hp/2-selectorLowChannelAxisUsed ρ.1.2.1 (l2Opp x hp plan ρ)
      (l2wpCh x hp plan (ρ.1.1%l2Copies x hp plan))
    rw [hch]; rfl
  · exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩

theorem l2wp_inner_le_ball (h : L2WPlanGood x hp hn source plan hW D) {g : L2WGroup (mid x hp) (outer x hp)}
    {c : ℕ × ℕ × ℕ} (hc : c ∈ l2wGroupCols D g) :
    l2wInner x hp hW g ≤ binaryBallVolume (l2Win x hp)
      ((mid x hp-(l2wpCh x hp plan c.2.1).card)/2*l2Win x hp/outer x hp) := by
  obtain ⟨-,-,-,-,-,-,-,-,ho,hr,-⟩ := l2wp_elem h hc
  rw [l2wp_inner_eq,← binaryBallVolume_eq_sum_choose]
  apply l2wp_ball_mono
  unfold l2wCapOf
  apply Nat.div_le_div_right
  apply Nat.mul_le_mul_right
  rw [hr,ho]
  exact l2wp_rem_le _ _

variable (x hp plan) in
/-- The copy ranks: `channels × shifts`, the channels of size `a` number `C(2M,a)`. -/
theorem l2wp_copy_sum (f : ℕ → ℝ) :
    ∑ y ∈ Finset.range (l2Copies x hp plan), f (l2wpCh x hp plan y).card =
      ((plan.shiftsL.length*plan.shiftsR.length : ℕ) : ℝ)*
        ∑ a ∈ Finset.range (selectorLowFullFoldCutoff (mid x hp)), ((2*mid x hp).choose a : ℝ)*f a := by
  set M := mid x hp
  set cut := selectorLowFullFoldCutoff M
  have h1 : ∑ y ∈ Finset.range (l2Copies x hp plan), f (l2wpCh x hp plan y).card =
      ∑ z : ↥(lowRunChannels M cut) × Fin plan.shiftsL.length × Fin plan.shiftsR.length,
        f z.1.val.card := by
    rw [Finset.sum_range]
    apply Fintype.sum_equiv (l2Rank x hp plan).symm
    intro y
    unfold l2wpCh
    split_ifs with hy
    · rfl
    · exact absurd y.isLt hy
  have h2 : ∑ ch : ↥(lowRunChannels M cut), f ch.val.card =
      ∑ a ∈ Finset.range cut, ((2*M).choose a : ℝ)*f a := by
    rw [Fintype.sum_equiv (selectorLowGradedChannel M cut).symm _
      (fun t : (Σ j : Fin cut, Fin ((Fintype.card (LowRunSite M)).choose j.val)) => f t.1.val)
      (fun ch => by
        conv_lhs => rw [← (selectorLowGradedChannel M cut).apply_symm_apply ch]
        rw [selectorLowGradedChannel_card])]
    rw [Fintype.sum_sigma]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [Fin.sum_univ_eq_sum_range (fun a => ((Fintype.card (LowRunSite M)).choose a : ℝ)*f a)]
    simp only [LowRunSite,Fintype.card_sum,Fintype.card_fin,two_mul]
  rw [h1,Fintype.sum_prod_type]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
  rw [← Finset.mul_sum,h2]

theorem l2wp_inventory (h : L2WPlanGood x hp hn source plan hW D) (e : ℝ) (he : 0 ≤ e) :
    ∑ g ∈ l2wGroupsOf D, ((l2wGroupCols D g).card : ℝ)*(l2wInner x hp hW g : ℝ)^e ≤
      l2wStartupCount x hp plan e := by
  set good := selectorPhysicalGoodCatalog (mid x hp) (outer x hp)
  set bands := x.n*oracleUnitSide x.p/selectorPhysicalBandWidth good+1
  set G := good.image Subtype.val
  set slabs := (x.n+x.s-1)/x.s
  set cut := selectorLowFullFoldCutoff (mid x hp)
  set cp := l2Copies x hp plan
  set Kd := 4^(2*(outer x hp))/2^(l2Win x hp)
  set F : ℕ → ℝ := fun y => (binaryBallVolume (l2Win x hp) ((mid x hp-(l2wpCh x hp plan y).card)/2*(l2Win x hp)/(outer x hp)) : ℝ)^e with hF
  set S := (l2wGroupsOf D).sigma fun g => l2wGroupCols D g
  set X := Finset.range bands ×ˢ Finset.range bands ×ˢ G ×ˢ G ×ˢ Finset.range (runs x hp) ×ˢ
    (Finset.univ : Finset Bool) ×ˢ Finset.range (outer x hp) ×ˢ Finset.range slabs ×ˢ Finset.range cut
  set U := X ×ˢ Finset.range cp
  let π : (Σ _ : L2WGroup (mid x hp) (outer x hp), ℕ × ℕ × ℕ) → _ := fun s =>
    ((s.1.bandL,s.1.bandR,s.1.blockL,s.1.blockR,s.1.run,s.1.side,s.1.start,s.2.1,s.2.2.2),s.2.2.1)
  have hS : ∀ s ∈ S, s.2 ∈ l2wGroupCols D s.1 := fun s hs => (Finset.mem_sigma.mp hs).2
  have hLHS : ∑ g ∈ l2wGroupsOf D, ((l2wGroupCols D g).card : ℝ)*(l2wInner x hp hW g : ℝ)^e =
      ∑ s ∈ S, (l2wInner x hp hW s.1 : ℝ)^e := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [Finset.sum_const,nsmul_eq_mul]
  have hmaps : ∀ s ∈ S, π s ∈ U := by
    intro s hs
    obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,-,-,hst,-⟩ := l2wp_elem h (hS s hs)
    simp only [π,U,X,Finset.mem_product,Finset.mem_range,Finset.mem_univ,true_and]
    exact ⟨⟨b1,b2,b3,b4,b5,hst,b6,b8⟩,b7⟩
  have hw : ∀ s ∈ S, (l2wInner x hp hW s.1 : ℝ)^e ≤ F s.2.2.1 := by
    intro s hs
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast l2wp_inner_le_ball h (hS s hs)) he
  have hfib : ∀ t ∈ U, ∑ s ∈ S.filter (fun s => π s = t), (l2wInner x hp hW s.1 : ℝ)^e ≤
      (Kd : ℝ)*F t.2 := by
    intro t _
    set fib := S.filter (fun s => π s = t)
    have hcard : fib.card ≤ Kd := by
      rcases fib.eq_empty_or_nonempty with he0|⟨s0,hs0⟩
      · rw [he0]; exact Nat.zero_le _
      obtain ⟨hs0S,hs0t⟩ := Finset.mem_filter.mp hs0
      obtain ⟨-,-,-,-,-,-,-,-,ho0,-,hst0,-⟩ := l2wp_elem h (hS s0 hs0S)
      have hsame : ∀ s ∈ fib, π s = π s0 ∧ s.1.opp = s0.1.opp ∧ s.1.rem = s0.1.rem := by
        intro s hs
        obtain ⟨hsS,hst⟩ := Finset.mem_filter.mp hs
        have hπ : π s = π s0 := hst.trans hs0t.symm
        obtain ⟨-,-,-,-,-,-,-,-,ho,hr,-⟩ := l2wp_elem h (hS s hsS)
        obtain ⟨-,-,-,-,-,-,-,-,-,hr0,-⟩ := l2wp_elem h (hS s0 hs0S)
        simp only [π,Prod.mk.injEq] at hπ
        obtain ⟨⟨-,-,-,-,-,h6,-,-,-⟩,h10⟩ := hπ
        have hopp : s.1.opp = s0.1.opp := by rw [ho,ho0,h6,h10]
        refine ⟨hst.trans hs0t.symm,hopp,?_⟩
        rw [hr,hr0,hopp,h6,h10]
      have hsub : fib.image (fun s => s.1.key) ⊆ l2wpAnch hW s0.1.opp ⟨s0.1.start,hst0⟩ := by
        intro key hkey
        obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hkey
        obtain ⟨hsS,-⟩ := Finset.mem_filter.mp hs
        obtain ⟨-,-,-,-,-,-,-,-,-,-,hst,hkey'⟩ := l2wp_elem h (hS s hsS)
        obtain ⟨hπ,hopp,-⟩ := hsame s hs
        simp only [π,Prod.mk.injEq] at hπ
        have hstart : s.1.start = s0.1.start := hπ.1.2.2.2.2.2.2.1
        have e1 : (⟨s.1.start,hst⟩ : Fin (outer x hp)) = ⟨s0.1.start,hst0⟩ := Fin.ext hstart
        rw [← e1,← hopp]
        exact hkey'
      have hinj : Set.InjOn (fun s : (Σ _ : L2WGroup (mid x hp) (outer x hp), ℕ × ℕ × ℕ) => s.1.key) fib := by
        intro s hs s' hs' hkk
        obtain ⟨hπ,hopp,hrem⟩ := hsame s hs
        obtain ⟨hπ',hopp',hrem'⟩ := hsame s' hs'
        have hπ2 := hπ.trans hπ'.symm
        simp only [π,Prod.mk.injEq] at hπ2
        obtain ⟨⟨h1,h2,h3,h4,h5,h6,h9,c1,c3⟩,c2⟩ := hπ2
        obtain ⟨g,c⟩ := s
        obtain ⟨g',c'⟩ := s'
        have hg : g = g' := l2wp_group_ext h1 h2 h3 h4 h5 h6 (hopp.trans hopp'.symm)
          (hrem.trans hrem'.symm) h9 hkk
        have hc : c = c' := Prod.ext c1 (Prod.ext c2 c3)
        subst hg; subst hc; rfl
      calc fib.card = (fib.image (fun s => s.1.key)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (l2wpAnch hW s0.1.opp ⟨s0.1.start,hst0⟩).card := Finset.card_le_card hsub
        _ ≤ Kd := l2wp_anch_card hW _ _
    have hF0 : 0 ≤ F t.2 := by simp only [hF]; positivity
    calc ∑ s ∈ fib, (l2wInner x hp hW s.1 : ℝ)^e ≤ ∑ s ∈ fib, F t.2 := by
          apply Finset.sum_le_sum
          intro s hs
          obtain ⟨hsS,hst⟩ := Finset.mem_filter.mp hs
          have : s.2.2.1 = t.2 := by rw [← hst]
          rw [← this]
          exact hw s hsS
      _ = (fib.card : ℝ)*F t.2 := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ (Kd : ℝ)*F t.2 := by gcongr
  -- the count
  have hXcard : X.card ≤ bands*bands*good.card*good.card*runs x hp*2*(outer x hp)*slabs*cut := by
    have hG : G.card ≤ good.card := Finset.card_image_le
    simp only [X,Finset.card_product,Finset.card_range,Finset.card_univ,Fintype.card_bool]
    have := Nat.mul_le_mul hG hG
    calc bands*(bands*(G.card*(G.card*(runs x hp*(2*(outer x hp*(slabs*cut))))))) =
          bands*bands*(G.card*G.card)*runs x hp*2*(outer x hp)*slabs*cut := by ring
      _ ≤ bands*bands*(good.card*good.card)*runs x hp*2*(outer x hp)*slabs*cut := by gcongr
      _ = _ := by ring
  set Sa := ∑ a ∈ Finset.range cut, ((2*(mid x hp)).choose a : ℝ)*
    (binaryBallVolume (l2Win x hp) ((mid x hp-a)/2*(l2Win x hp)/(outer x hp)) : ℝ)^e with hSa
  have hS0 : 0 ≤ Sa := by positivity
  have hcopy : ∑ y ∈ Finset.range cp, F y =
      ((plan.shiftsL.length*plan.shiftsR.length : ℕ) : ℝ)*Sa :=
    l2wp_copy_sum x hp plan (fun a => (binaryBallVolume (l2Win x hp) ((mid x hp-a)/2*(l2Win x hp)/(outer x hp)) : ℝ)^e)
  have hstart : l2wStartupCount x hp plan e = ((bands*good.card : ℕ) : ℝ)^2*((Kd : ℝ)+1)*
      (slabs : ℝ)*(runs x hp : ℝ)*((4*(outer x hp) : ℕ) : ℝ)*
      ((plan.shiftsL.length*plan.shiftsR.length : ℕ) : ℝ)*(cut : ℝ)*Sa := rfl
  rw [hLHS,← Finset.sum_fiberwise_of_maps_to hmaps]
  calc ∑ t ∈ U, ∑ s ∈ S.filter (fun s => π s = t), (l2wInner x hp hW s.1 : ℝ)^e
      ≤ ∑ t ∈ U, (Kd : ℝ)*F t.2 := Finset.sum_le_sum hfib
    _ = (X.card : ℝ)*((Kd : ℝ)*(((plan.shiftsL.length*plan.shiftsR.length : ℕ) : ℝ)*Sa)) := by
        have hin : ∀ x1 ∈ X, ∑ y ∈ Finset.range cp, (Kd : ℝ)*F (x1,y).2 =
            (Kd : ℝ)*(((plan.shiftsL.length*plan.shiftsR.length : ℕ) : ℝ)*Sa) := fun _ _ => by
          rw [← Finset.mul_sum]; exact congrArg _ hcopy
        rw [Finset.sum_product,Finset.sum_congr rfl hin,Finset.sum_const,nsmul_eq_mul]
    _ ≤ ((bands*bands*good.card*good.card*runs x hp*2*(outer x hp)*slabs*cut : ℕ) : ℝ)*
          ((Kd : ℝ)*(((plan.shiftsL.length*plan.shiftsR.length : ℕ) : ℝ)*Sa)) := by
        gcongr
    _ ≤ l2wStartupCount x hp plan e := by
        rw [hstart]
        generalize runs x hp = R
        push_cast
        have hK : (Kd : ℝ) ≤ (Kd : ℝ)+1 := by linarith
        have hk : (2 : ℝ)*(outer x hp) ≤ 4*(outer x hp) := by
          have : (0 : ℝ) ≤ (outer x hp) := Nat.cast_nonneg _; linarith
        calc (bands : ℝ)*bands*good.card*good.card*R*2*(outer x hp)*slabs*cut*
              (Kd*(((plan.shiftsL.length : ℝ)*plan.shiftsR.length)*Sa)) =
            ((bands : ℝ)*good.card)^2*Kd*slabs*R*(2*(outer x hp))*
              ((plan.shiftsL.length : ℝ)*plan.shiftsR.length)*cut*Sa := by ring
          _ ≤ ((bands : ℝ)*good.card)^2*(Kd+1)*slabs*R*(4*(outer x hp))*
              ((plan.shiftsL.length : ℝ)*plan.shiftsR.length)*cut*Sa := by gcongr

theorem l2w_inventory_done : stub_pi% @l2w_inventory.stmt := by
  intro x _ hp hn source plan _ hW D h e he
  exact l2wp_inventory h e he

end Inv

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, B2 proper: sub-skeleton of the outer part `L2WBVOuter`

`frontierL2WBV_outer_of` proves `type_of% @frontierL2WBV_outer` from one native procedure, one
native body and two math facts.

* **tables** `[lay, rb, w, rank₀, e] ↦ tb` (native XL). For every copy rank `rank < copies` with
  `rank ≡ rank₀ (mod shifts)`, every start `t < k`, every anchor key `κ`, every degree `< cut` and
  every window coordinate `c < inner`, it writes the stored entry `l2wbvoVal` at
  `tbl+l2wbvoIdx … rank t (l2wKeyCode κ) deg+c`. The table is sparse: its index runs over all
  `4^{2k}` key codes, but only the anchor codes are written. It also writes `l2wbvInner rem` at
  `itab+rem` (`rem ≤ M/2`). The record at `tb` is `[f, tbl, itab, k, 4^{2k}, cut, 2^W]`
  (`L2WBVOTabAt`). The channel of a rank is `(l2Rank.symm rank).1`, its opposite axis and its
  budget follow `l2Opp`/`l2Rem`. The entry is the capped Yates transform (window sites on the
  channel's axis, the cyclic component of the channel roots at `rb`). Time
  `C·(l2wbvYatesLine+1)`.
* **key** (native S, a fixed body `l2wbvoKeyBody`) `[tb, dk, i, vt, g] ↦ g+inner`: reads the key
  words `rem, start, code, rank, deg` of key `i`, copies the `inner` entries of the table to
  `[g, g+inner)`, and writes `[g, inner]` at `vt+2i`. There is no division, so the table is
  indexed by the raw words. Time `40·(inner+3)`.
* **link** (math M): in a good plan, a directory key decodes to blocks for its cell words, its
  words are in range, its group is an anchor of the channel's axis and budget, and its stored
  entry `l2wBEntry` is `l2wbvoVal` of the cell's raw table (`l2bk_raw_eq`, `l2bk_comp_congr`).
* **rootBound** (math M): the channel-root coefficients of any `l2bkRawAt` are polynomially
  bounded in `pars` (the operands are `0/1` indicators).

Body (frame `[r, lay, B, d₁, so, s, vt, rb, e, pg]`):
```
v9 := M(d₁+2) (dk) ; v10 := M(so+3) (sb) ; v11 := M(so+2) (ord) ;
v12 := M(v10+s) (lo) ; v13 := M(v10+s+1) (hi) ; v14 := M(v11+v12) (i₀) ; v15 := v9+15·v14 ;
v16 := call tables [lay, rb, M(v15+5), M(v15+11), e] ; v17 := M(v16) ;
for v18 < v13-v12: v17 := call key [v16, v9, M(v11+v12+v18), vt, v17] ;
return v17
```

| part | content | size |
|---|---|---|
| `frontierL2WBVO_tables` | native: channels, owners, capped Yates, sparse table | XL |
| `l2wbvo_key_imeets` | native: one key's column copy | S |
| `frontierL2WBVO_link` | math: key ↦ cell raw, ranges, anchor, `l2wBEntry = l2wbvoVal` | M |
| `frontierL2WBVO_rootBound` | math: channel-root coefficients ≤ poly(pars) | M |
| `frontierL2WBV_outer_of` | glue (this file) | **proved** |
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## The values of the table -/

section Vals

variable (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (plan : Plan x hp)

/-- The channel of copy rank `rank` (empty past the copies). -/
def l2wbvoChan (rank : ℕ) : Finset (LowRunSite (mid x hp)) :=
  if h : rank < l2Copies x hp plan then ((l2Rank x hp plan).symm ⟨rank,h⟩).1.val else ∅

/-- The opposite axis of the channel of `rank` (as `l2Opp`). -/
def l2wbvoOpp (side : Bool) (rank : ℕ) : Bool :=
  selectorLowCyclicChannelAxis side (l2wbvoChan x hp plan rank)

/-- The budget of the channel of `rank` (as `l2Rem`). -/
def l2wbvoRem (side : Bool) (rank : ℕ) : ℕ :=
  mid x hp/2-selectorLowChannelAxisUsed side (l2wbvoOpp x hp plan side rank) (l2wbvoChan x hp plan rank)

variable [NeZero (outer x hp)] (hW : l2Win x hp ≤ outer x hp)

/-- Entry `c` (degree `deg`) of the stored column of group `G`, for the channel of `rank` of the
raw table `raw` on side `side`: `l2wBEntry` with the component `l2Comp` written out. -/
def l2wbvoVal (side : Bool) (raw : AlignedRawHalf (mid x hp) (outer x hp) → ℤ) (rank : ℕ)
    (G : L2WGroup (mid x hp) (outer x hp)) (deg c : ℕ) : ℤ :=
  if h : c < l2wInner x hp hW G then
    selectorLowGroupedDegreeStored (l2wInside x hp hW G) (l2wCapOf x hp G.rem) (l2wCoord x hp hW G)
      (lowWindowMixedGroupKey (l2wInside x hp hW G) G.key)
      (fun _ : Fin 1 => selectorLowCyclicComponent (budget := G.rem) hW G.opp (l2wStart x hp G)
        (lowRunChannelRoot side raw (l2wbvoChan x hp plan rank)))
      (fun _ => deg) ⟨c,h⟩ 0
  else 0

end Vals

/-- The (sparse) table index of `(rank, start, code, deg)`. -/
def l2wbvoIdx (kk K4 cut S rank start code deg : ℕ) : ℕ :=
  (((rank*kk+start)*K4+code)*cut+deg)*S

/-- The table of a cell at `tb` inside `[tb, f)`: record `[f, tbl, itab, k, 4^{2k}, cut, 2^W]`,
the inner sizes at `itab`, the stored entries at `tbl`. -/
def L2WBVOTabAt (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (plan : Plan x hp) (side : Bool)
    (raw : AlignedRawHalf (mid x hp) (outer x hp) → ℤ) (rank₀ : ℕ) (mem : ℕ → ℤ) (live : Set ℤ)
    (tb f : ℕ) : Prop :=
  ∃ tbl itab : ℕ, Seg mem tb [(f : ℤ),(tbl : ℤ),(itab : ℤ),(outer x hp : ℤ),((4^(2*outer x hp) : ℕ) : ℤ),
      (selectorLowFullFoldCutoff (mid x hp) : ℤ),((2^l2Win x hp : ℕ) : ℤ)] ∧
    oracleLightDenseSpan live tb 7 ∧ tb+7 ≤ itab ∧ itab+(mid x hp/2+1) ≤ tbl ∧
    oracleLightDenseSpan live itab (mid x hp/2+1) ∧
    (∀ rem ≤ mid x hp/2, mem (itab+rem) = (l2wbvInner x hp rem : ℤ)) ∧
    tbl+l2Copies x hp plan*outer x hp*4^(2*outer x hp)*selectorLowFullFoldCutoff (mid x hp)*2^l2Win x hp ≤ f ∧
    ∀ (_ : NeZero (outer x hp)) (hW : l2Win x hp ≤ outer x hp) (rank : ℕ), rank < l2Copies x hp plan →
      rank%(plan.shiftsL.length*plan.shiftsR.length) = rank₀%(plan.shiftsL.length*plan.shiftsR.length) →
      ∀ G : L2WGroup (mid x hp) (outer x hp), G.start < outer x hp →
        G.opp = l2wbvoOpp x hp plan side rank → G.rem = l2wbvoRem x hp plan side rank →
        G.key = lowWindowMixedGroupAnchor (l2wInside x hp hW G)
          (lowWindowMixedGroupKey (l2wInside x hp hW G) G.key) →
        ∀ deg < selectorLowFullFoldCutoff (mid x hp), ∀ c < l2wInner x hp hW G,
          ((tbl+l2wbvoIdx (outer x hp) (4^(2*outer x hp)) (selectorLowFullFoldCutoff (mid x hp))
              (2^l2Win x hp) rank G.start (l2wKeyCode G.key) deg+c : ℕ) : ℤ) ∈ live ∧
          mem (tbl+l2wbvoIdx (outer x hp) (4^(2*outer x hp)) (selectorLowFullFoldCutoff (mid x hp))
              (2^l2Win x hp) rank G.start (l2wKeyCode G.key) deg+c) =
            l2wbvoVal x hp plan hW side raw rank G deg c

/-! ## The procedures -/

/-- The table of a cell, `[lay, rb, w, rank₀, e] ↦ tb`. The roots at `rb` are those of `raw` on
side `w = 1`, with coefficients bounded by `polyBound sR kR pars`. -/
structure L2WBVOTables (ps : PlanStage) (sR kR : ℕ) where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : ℕ
  scratch : List ℕ → ℕ
  scratch_poly : ∃ s k : ℕ, ∀ pars, scratch pars ≤ polyBound s k pars
  word : List ℕ → ℕ
  word_poly : ∃ s k : ℕ, ∀ pars, word pars ≤ polyBound s k pars
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)
      (source : ℕ → ℤ) (plan : Plan x hp) (gh : L2Ghost) (mem : ℕ → ℤ) (live : Set ℤ)
      (rb e rank₀ : ℕ) (w : ℤ) (raw : AlignedRawHalf (mid x hp) (outer x hp) → ℤ),
    L2LaidAt ps lim x hp source plan gh mem live gh.lay → gh.lay+11 ≤ rb →
    L2WBVRootsAt x hp (decide (w = 1)) raw mem live rb e →
    (∀ (ch : Finset (LowRunSite (mid x hp))) (o : LowRunOuterLetters (outer x hp)) (deg : ℕ),
      |(lowRunChannelRoot (decide (w = 1)) raw ch o).coeff deg| ≤
        (polyBound sR kR (foldedScratchOracleTask.pars x) : ℤ)) →
    rank₀ < l2Copies x hp plan → 0 < outer x hp →
    d+depth ≤ lim.depth → e+scratch (foldedScratchOracleTask.pars x) ≤ lim.space →
    (lim.space : ℤ) ≤ lim.word → (word (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word →
    IMeets lim P (base+entry) d [(gh.lay : ℤ),(rb : ℤ),w,(rank₀ : ℤ),(e : ℤ)] mem live
      (C*(l2wbvYatesLine x hp+1))
      fun ret μ' live' => ∃ tb f : ℕ, ret = (tb : ℤ) ∧ e ≤ tb ∧ tb ≤ f ∧
        f ≤ e+scratch (foldedScratchOracleTask.pars x) ∧ live ⊆ live' ∧
        (∀ z, (z < e ∨ f ≤ z) → μ' z = mem z) ∧
        L2WBVOTabAt x hp plan (decide (w = 1)) raw rank₀ μ' live' tb f

/-- One key, frame `[tb, dk, i, vt, g]`: copy the key's column to `[g, g+inner)`, write
`[g, inner]` at `vt+2i`, return `g+inner`. -/
def l2wbvoKeyBody : Stmt :=
  .set 5 (v 1 +' (k 15 *' v 2)) ;;
  .set 6 (M (v 0 +' k 1)) ;;
  .set 7 (M (M (v 0 +' k 2) +' M (v 5 +' k 7))) ;;
  .set 8 (v 6 +' (((((M (v 5 +' k 11) *' M (v 0 +' k 3)) +' M (v 5 +' k 8)) *' M (v 0 +' k 4) +'
      M (v 5 +' k 9)) *' M (v 0 +' k 5) +' M (v 5 +' k 12)) *' M (v 0 +' k 6))) ;;
  .for 9 (v 7) (.store (v 4 +' v 9) (M (v 8 +' v 9))) ;;
  .store (v 3 +' (k 2 *' v 2)) (v 4) ;;
  .store ((v 3 +' (k 2 *' v 2)) +' k 1) (v 7) ;;
  .set 0 (v 4 +' v 7)

/-! ## The parts -/

set_option linter.unusedVariables false in
/-- (key, native S) One key's column copy. -/
def l2wbvo_key_imeets.stmt {lim : Limits} {P : Program} {p d : ℕ} (hP : P[p]? = some l2wbvoKeyBody)
    {μ : ℕ → ℤ} {r : Set ℤ} {tb dk i vt g f tbl itab kk K4 cut S rem start code rank deg inner : ℕ}
    (htb : Seg μ tb [(f : ℤ),(tbl : ℤ),(itab : ℤ),(kk : ℤ),(K4 : ℤ),(cut : ℤ),(S : ℤ)])
    (htbL : oracleLightDenseSpan r tb 7)
    (hk7 : μ (dk+15*i+7) = rem) (hk8 : μ (dk+15*i+8) = start) (hk9 : μ (dk+15*i+9) = code)
    (hk11 : μ (dk+15*i+11) = rank) (hk12 : μ (dk+15*i+12) = deg)
    (hkL : oracleLightDenseSpan r (dk+15*i) 15)
    (hin : μ (itab+rem) = inner) (hinL : ((itab+rem : ℕ) : ℤ) ∈ r)
    (hsrc : ∀ c < inner, ((tbl+l2wbvoIdx kk K4 cut S rank start code deg+c : ℕ) : ℤ) ∈ r)
    (hle : tb+7 ≤ g ∧ dk+15*i+15 ≤ g ∧ itab+rem < g ∧
      tbl+l2wbvoIdx kk K4 cut S rank start code deg+inner ≤ g ∧ vt+2*i+2 ≤ g)
    (hpos : 1 ≤ kk ∧ 1 ≤ K4 ∧ 1 ≤ cut ∧ 1 ≤ S)
    (hsp : g+inner ≤ lim.space) (hw : (lim.space : ℤ) ≤ lim.word) (_ :
    IMeets lim P p d [(tb : ℤ),(dk : ℤ),(i : ℤ),(vt : ℤ),(g : ℤ)] μ r (40*(inner+3)) fun ret μ' r' =>
      ret = ((g+inner : ℕ) : ℤ) ∧ r ⊆ r' ∧
      (∀ z, (z < g ∨ g+inner ≤ z) → z ≠ vt+2*i → z ≠ vt+2*i+1 → μ' z = μ z) ∧
      (∀ c < inner, μ' (g+c) = μ (tbl+l2wbvoIdx kk K4 cut S rank start code deg+c) ∧
        ((g+c : ℕ) : ℤ) ∈ r') ∧
      μ' (vt+2*i) = g ∧ μ' (vt+2*i+1) = inner ∧ ((vt+2*i : ℕ) : ℤ) ∈ r' ∧ ((vt+2*i+1 : ℕ) : ℤ) ∈ r') :
    Prop := True

set_option linter.unusedVariables false in
/-- (tables, native XL) The table of a cell. -/
def frontierL2WBVO_tables.stmt (ps : PlanStage) (sR kR : ℕ) (_ : Nonempty (L2WBVOTables ps sR kR)) :
    Prop := True

set_option linter.unusedVariables false in
/-- (link, math M) In a good plan, a directory key decodes to its cell's raw table: blocks for its
cell words, its words in range, its group an anchor of its channel's axis and budget, and its
stored entries `l2wbvoVal`. -/
def frontierL2WBVO_link.stmt {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} [NeZero (outer x hp)] (hW : l2Win x hp ≤ outer x hp)
    {D : List (L2WJob (mid x hp) (outer x hp))} (hG : L2WPlanGood x hp hn source plan hW D)
    {mem : ℕ → ℤ} {dk i : ℕ} (jw : Fin D.length) (vw : ℕ) (hvw : vw < D[jw].cols.length)
    (hs : Seg mem (dk+15*i) (l2wbColKey D[jw] vw ++ [(jw.val : ℤ),(vw : ℤ)])) (_ :
    ∃ (blockL blockR : WalshBandBlock (mid x hp) (outer x hp))
      (hsh : l2wbvShift (l2wbvCellAt (plan.shiftsL.length*plan.shiftsR.length) mem dk i) <
        plan.shiftsL.length*plan.shiftsR.length),
      L2WBVBlocks x hp (l2wbvCellAt (plan.shiftsL.length*plan.shiftsR.length) mem dk i) blockL blockR ∧
      (D[jw].cols[vw]).2.1 < l2Copies x hp plan ∧ D[jw].grp.start < outer x hp ∧
      (D[jw].cols[vw]).2.2 < selectorLowFullFoldCutoff (mid x hp) ∧ D[jw].grp.rem ≤ mid x hp/2 ∧
      l2wKeyCode D[jw].grp.key < 4^(2*outer x hp) ∧ l2wInner x hp hW D[jw].grp ≤ 2^l2Win x hp ∧
      D[jw].grp.opp = l2wbvoOpp x hp plan D[jw].grp.side (D[jw].cols[vw]).2.1 ∧
      D[jw].grp.rem = l2wbvoRem x hp plan D[jw].grp.side (D[jw].cols[vw]).2.1 ∧
      D[jw].grp.key = lowWindowMixedGroupAnchor (l2wInside x hp hW D[jw].grp)
        (lowWindowMixedGroupKey (l2wInside x hp hW D[jw].grp) D[jw].grp.key) ∧
      ∀ c, l2wBEntry x hp hn source plan hW D[jw] c vw =
        l2wbvoVal x hp plan hW D[jw].grp.side
          (l2wbvCellRaw x hp source plan (l2wbvCellAt (plan.shiftsL.length*plan.shiftsR.length) mem dk i)
            blockL blockR hsh)
          (D[jw].cols[vw]).2.1 D[jw].grp (D[jw].cols[vw]).2.2 c) :
    Prop := True

set_option linter.unusedVariables false in
/-- (rootBound, math M) The channel-root coefficients of the raw tables are polynomially bounded. -/
def frontierL2WBVO_rootBound.stmt (ps : PlanStage) (_ : ∃ s k : ℕ, ∀ (lim : Limits) (x : OracleInst)
    [NeZero x.p] (hp : 0 < x.p) (source : ℕ → ℤ) (plan : Plan x hp) (gh : L2Ghost) (mem : ℕ → ℤ)
    (live : Set ℤ), L2LaidAt ps lim x hp source plan gh mem live gh.lay →
    ∀ (side : Bool) (q run : ℕ) (i : Fin plan.shiftsL.length) (j : Fin plan.shiftsR.length)
      (bandL bandR : ℕ) (blockL blockR : WalshBandBlock (mid x hp) (outer x hp))
      (ch : Finset (LowRunSite (mid x hp))) (o : LowRunOuterLetters (outer x hp)) (deg : ℕ),
    |(lowRunChannelRoot side (l2bkRawAt x hp source plan side q run i j bandL bandR blockL blockR)
        ch o).coeff deg| ≤ (polyBound s k (foldedScratchOracleTask.pars x) : ℤ)) :
    Prop := True

/-! ## Helpers -/

theorem l2wbvo_idx_le {kk K4 cut S rank start code deg c R : ℕ} (h1 : rank < R) (h2 : start < kk)
    (h3 : code < K4) (h4 : deg < cut) (h5 : c ≤ S) :
    l2wbvoIdx kk K4 cut S rank start code deg+c ≤ R*kk*K4*cut*S := by
  unfold l2wbvoIdx
  have a1 : rank*kk+start+1 ≤ R*kk := by
    have := Nat.mul_le_mul_right kk (show rank+1 ≤ R from h1); rw [Nat.add_mul,one_mul] at this; omega
  have a2 : (rank*kk+start)*K4+code+1 ≤ R*kk*K4 := by
    have := Nat.mul_le_mul_right K4 a1; rw [Nat.add_mul,one_mul] at this; omega
  have a3 : ((rank*kk+start)*K4+code)*cut+deg+1 ≤ R*kk*K4*cut := by
    have := Nat.mul_le_mul_right cut a2; rw [Nat.add_mul,one_mul] at this; omega
  have := Nat.mul_le_mul_right S a3; rw [Nat.add_mul,one_mul] at this; omega

theorem l2wbvo_keyWords {M k : ℕ} {J : L2WJob M k} {vw jw : ℕ} {mem : ℕ → ℤ} {a : ℕ}
    (hvw : vw < J.cols.length) (hs : Seg mem a (l2wbColKey J vw ++ [(jw : ℤ),(vw : ℤ)])) :
    mem (a+5) = (if J.grp.side then 1 else 0) ∧ mem (a+7) = (J.grp.rem : ℤ) ∧
    mem (a+8) = (J.grp.start : ℤ) ∧ mem (a+9) = (l2wKeyCode J.grp.key : ℤ) ∧
    mem (a+11) = ((J.cols[vw]).2.1 : ℤ) ∧ mem (a+12) = ((J.cols[vw]).2.2 : ℤ) ∧
    mem (a+13) = (jw : ℤ) ∧ mem (a+14) = (vw : ℤ) := by
  have h5 := hs 5 (by simp [l2wbColKey,l2wGroupWords])
  have h7 := hs 7 (by simp [l2wbColKey,l2wGroupWords])
  have h8 := hs 8 (by simp [l2wbColKey,l2wGroupWords])
  have h9 := hs 9 (by simp [l2wbColKey,l2wGroupWords])
  have h11 := hs 11 (by simp [l2wbColKey,l2wGroupWords])
  have h12 := hs 12 (by simp [l2wbColKey,l2wGroupWords])
  have h13 := hs 13 (by simp [l2wbColKey,l2wGroupWords])
  have h14 := hs 14 (by simp [l2wbColKey,l2wGroupWords])
  simp only [l2wbColKey,l2wGroupWords,List.getD_eq_getElem _ _ hvw,List.cons_append,List.nil_append,
    List.getElem_cons_succ,List.getElem_cons_zero] at h5 h7 h8 h9 h11 h12 h13 h14
  exact ⟨h5,h7,h8,h9,h11,h12,h13,h14⟩

theorem l2wbvo_dirWit {M k : ℕ} {D : List (L2WJob M k)} {mem : ℕ → ℤ} {live : Set ℤ}
    {d₁ e₀ f₁ m dk rk : ℕ} (h : L2WBDirAt D mem live d₁ e₀ f₁)
    (hs : Seg mem d₁ [(f₁ : ℤ),(m : ℤ),(dk : ℤ),(rk : ℤ)]) :
    ∀ i < m, ∃ (jw : Fin D.length) (vw : ℕ), vw < D[jw].cols.length ∧
      Seg mem (dk+15*i) (l2wbColKey D[jw] vw ++ [(jw.val : ℤ),(vw : ℤ)]) := by
  obtain ⟨m',dk',rk',hS',-,-,-,-,-,-,-,-,-,hWit,-⟩ := h
  have a := hS' 1 (by simp); have b := hs 1 (by simp)
  have c := hS' 2 (by simp); have d := hs 2 (by simp)
  simp only [List.getElem_cons_succ,List.getElem_cons_zero] at a b c d
  have e1 : m' = m := by exact_mod_cast a.symm.trans b
  have e2 : dk' = dk := by exact_mod_cast c.symm.trans d
  subst e1 e2
  exact hWit

theorem l2wbvo_blocks_unique {x : OracleInst} {hp : 0 < x.p} {cw : List ℤ}
    {bL bR bL' bR' : WalshBandBlock (mid x hp) (outer x hp)}
    (h : L2WBVBlocks x hp cw bL bR) (h' : L2WBVBlocks x hp cw bL' bR') : bL = bL' ∧ bR = bR' :=
  ⟨Subtype.ext (siteMask_inj (by exact_mod_cast h.1.trans h'.1.symm)),
    Subtype.ext (siteMask_inj (by exact_mod_cast h.2.trans h'.2.symm))⟩

theorem l2wbvo_cellRaw_congr {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {source : ℕ → ℤ}
    {plan : Plan x hp} {cw cw' : List ℤ} {bL bR bL' bR' : WalshBandBlock (mid x hp) (outer x hp)}
    {h : l2wbvShift cw < plan.shiftsL.length*plan.shiftsR.length}
    {h' : l2wbvShift cw' < plan.shiftsL.length*plan.shiftsR.length}
    (hc : cw = cw') (hl : bL = bL') (hr : bR = bR') :
    l2wbvCellRaw x hp source plan cw bL bR h = l2wbvCellRaw x hp source plan cw' bL' bR' h' := by
  subst hc hl hr; rfl

theorem l2wbvo_side_eq {a b : Bool} (h : (if a then (1 : ℤ) else 0) = if b then 1 else 0) : a = b := by
  cases a <;> cases b <;> simp_all

theorem l2wbvo_decide_side (a : Bool) : decide ((if a then (1 : ℤ) else 0) = 1) = a := by
  cases a <;> simp

/-! ## Glue -/

/-- The outer body (frame `[r, lay, B, d₁, so, s, vt, rb, e, pg]`). -/
def l2wbvoBody (pT pK : ℕ) : Stmt :=
  .set 10 (M (v 3 +' k 2)) ;; .set 11 (M (v 4 +' k 3)) ;; .set 12 (M (v 4 +' k 2)) ;;
  .set 13 (M (v 11 +' v 5)) ;; .set 14 (M ((v 11 +' v 5) +' k 1)) ;; .set 15 (M (v 12 +' v 13)) ;;
  .set 16 (v 10 +' (k 15 *' v 15)) ;;
  .call pT [v 1, v 7, M (v 16 +' k 5), M (v 16 +' k 11), v 8] 17 ;;
  .set 18 (M (v 17)) ;;
  .for 19 (v 14 -' v 13) (.call pK [v 17, v 10, M ((v 12 +' v 13) +' v 19), v 6, v 18] 18) ;;
  .set 0 (v 18)

def l2wbvoLib {ps : PlanStage} {sR kR : ℕ} (T : L2WBVOTables ps sR kR) (base : ℕ) : Program :=
  [l2wbvoBody (base+2+T.entry) (base+1),l2wbvoKeyBody] ++ T.lib (base+2)

theorem l2wbvoLib_installed {ps : PlanStage} {sR kR : ℕ} (T : L2WBVOTables ps sR kR) {P : Program}
    {base : ℕ} (h : Installed P base (l2wbvoLib T base)) :
    P[base+0]? = some (l2wbvoBody (base+2+T.entry) (base+1)) ∧ P[base+1]? = some l2wbvoKeyBody ∧
    Installed P (base+2) (T.lib (base+2)) := by
  refine ⟨by rw [h 0 (by simp [l2wbvoLib])]; simp [l2wbvoLib],
    by rw [h 1 (by simp [l2wbvoLib])]; simp [l2wbvoLib],fun i hi => ?_⟩
  have := h (2+i) (by simp [l2wbvoLib]; omega)
  rw [← Nat.add_assoc] at this
  rw [this,l2wbvoLib,List.getElem?_append_right (by simp)]
  simp



end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-! # L2 writer, B2 outer: one key's column copy -/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The loop invariant of the copy. -/
def L2WBVOKeyInv (tb dk i vt g inner src : ℕ) (μ : ℕ → ℤ) (r : Set ℤ) (j : ℕ) (σ' : State)
    (r' : Set ℤ) : Prop :=
  σ'.loc 0 = tb ∧ σ'.loc 1 = dk ∧ σ'.loc 2 = i ∧ σ'.loc 3 = vt ∧ σ'.loc 4 = g ∧
    σ'.loc 7 = inner ∧ σ'.loc 8 = src ∧
    (∀ z, σ'.mem z = if g ≤ z ∧ z < g+j then μ (src+(z-g)) else μ z) ∧ r ⊆ r' ∧
    ∀ c < j, ((g+c : ℕ) : ℤ) ∈ r'

theorem l2wbvo_key_imeets_core {lim : Limits} {P : Program} {p d : ℕ}
    (hP : P[p]? = some l2wbvoKeyBody)
    {μ : ℕ → ℤ} {r : Set ℤ} {tb dk i vt g f tbl itab kk K4 cut S rem start code rank deg inner : ℕ}
    (htb : Seg μ tb [(f : ℤ),(tbl : ℤ),(itab : ℤ),(kk : ℤ),(K4 : ℤ),(cut : ℤ),(S : ℤ)])
    (htbL : oracleLightDenseSpan r tb 7)
    (hk7 : μ (dk+15*i+7) = rem) (hk8 : μ (dk+15*i+8) = start) (hk9 : μ (dk+15*i+9) = code)
    (hk11 : μ (dk+15*i+11) = rank) (hk12 : μ (dk+15*i+12) = deg)
    (hkL : oracleLightDenseSpan r (dk+15*i) 15)
    (hin : μ (itab+rem) = inner) (hinL : ((itab+rem : ℕ) : ℤ) ∈ r)
    (hsrc : ∀ c < inner, ((tbl+l2wbvoIdx kk K4 cut S rank start code deg+c : ℕ) : ℤ) ∈ r)
    (hle : tb+7 ≤ g ∧ dk+15*i+15 ≤ g ∧ itab+rem < g ∧
      tbl+l2wbvoIdx kk K4 cut S rank start code deg+inner ≤ g ∧ vt+2*i+2 ≤ g)
    (hpos : 1 ≤ kk ∧ 1 ≤ K4 ∧ 1 ≤ cut ∧ 1 ≤ S)
    (hsp : g+inner ≤ lim.space) (hw : (lim.space : ℤ) ≤ lim.word) :
    IMeets lim P p d [(tb : ℤ),(dk : ℤ),(i : ℤ),(vt : ℤ),(g : ℤ)] μ r (40*(inner+3)) fun ret μ' r' =>
      ret = ((g+inner : ℕ) : ℤ) ∧ r ⊆ r' ∧
      (∀ z, (z < g ∨ g+inner ≤ z) → z ≠ vt+2*i → z ≠ vt+2*i+1 → μ' z = μ z) ∧
      (∀ c < inner, μ' (g+c) = μ (tbl+l2wbvoIdx kk K4 cut S rank start code deg+c) ∧
        ((g+c : ℕ) : ℤ) ∈ r') ∧
      μ' (vt+2*i) = g ∧ μ' (vt+2*i+1) = inner ∧ ((vt+2*i : ℕ) : ℤ) ∈ r' ∧ ((vt+2*i+1 : ℕ) : ℤ) ∈ r' := by
  have m1 := htb 1 (by simp); have m2 := htb 2 (by simp); have m3 := htb 3 (by simp)
  have m4 := htb 4 (by simp); have m5 := htb 5 (by simp); have m6 := htb 6 (by simp)
  simp only [List.getElem_cons_succ, List.getElem_cons_zero, List.length_cons] at m1 m2 m3 m4 m5 m6
  have l0 : ∀ j : ℕ, j < 7 → ((tb+j : ℕ) : ℤ) ∈ r := fun j h => by
    have := htbL j (by omega) (by omega); push_cast; exact this
  have lk : ∀ j : ℕ, j < 15 → ((dk+15*i+j : ℕ) : ℤ) ∈ r := fun j h => by
    have := hkL j (by omega) (by omega); push_cast; exact this
  have hspw : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => by
    have : (z : ℤ) ≤ lim.space := by exact_mod_cast hz
    omega
  obtain ⟨hle1, hle2, hle3, hle4, hle5⟩ := hle
  obtain ⟨hp1, hp2, hp3, hp4⟩ := hpos
  refine IMeets.of_body hP ?_
  unfold l2wbvoKeyBody
  have e1 : μ ((tb : ℤ)+1).toNat = tbl := by
    rw [show ((tb : ℤ)+1).toNat = tb+1 by omega]; exact m1
  have e2 : μ ((tb : ℤ)+2).toNat = itab := by
    rw [show ((tb : ℤ)+2).toNat = tb+2 by omega]; exact m2
  have e3 : μ ((tb : ℤ)+3).toNat = kk := by
    rw [show ((tb : ℤ)+3).toNat = tb+3 by omega]; exact m3
  have e4 : μ ((tb : ℤ)+4).toNat = K4 := by
    rw [show ((tb : ℤ)+4).toNat = tb+4 by omega]; exact m4
  have e5 : μ ((tb : ℤ)+5).toNat = cut := by
    rw [show ((tb : ℤ)+5).toNat = tb+5 by omega]; exact m5
  have e6 : μ ((tb : ℤ)+6).toNat = S := by
    rw [show ((tb : ℤ)+6).toNat = tb+6 by omega]; exact m6
  have f7 : μ (((dk : ℤ)+15*i+7).toNat) = rem := by
    rw [show ((dk : ℤ)+15*i+7).toNat = dk+15*i+7 by omega]; exact hk7
  have f8 : μ (((dk : ℤ)+15*i+8).toNat) = start := by
    rw [show ((dk : ℤ)+15*i+8).toNat = dk+15*i+8 by omega]; exact hk8
  have f9 : μ (((dk : ℤ)+15*i+9).toNat) = code := by
    rw [show ((dk : ℤ)+15*i+9).toNat = dk+15*i+9 by omega]; exact hk9
  have f11 : μ (((dk : ℤ)+15*i+11).toNat) = rank := by
    rw [show ((dk : ℤ)+15*i+11).toNat = dk+15*i+11 by omega]; exact hk11
  have f12 : μ (((dk : ℤ)+15*i+12).toNat) = deg := by
    rw [show ((dk : ℤ)+15*i+12).toNat = dk+15*i+12 by omega]; exact hk12
  have i1 : (tb : ℤ)+1 ∈ r := by exact_mod_cast l0 1 (by omega)
  have i2 : (tb : ℤ)+2 ∈ r := by exact_mod_cast l0 2 (by omega)
  have i3 : (tb : ℤ)+3 ∈ r := by exact_mod_cast l0 3 (by omega)
  have i4 : (tb : ℤ)+4 ∈ r := by exact_mod_cast l0 4 (by omega)
  have i5 : (tb : ℤ)+5 ∈ r := by exact_mod_cast l0 5 (by omega)
  have i6 : (tb : ℤ)+6 ∈ r := by exact_mod_cast l0 6 (by omega)
  have j7 : (dk : ℤ)+15*i+7 ∈ r := by exact_mod_cast lk 7 (by omega)
  have j8 : (dk : ℤ)+15*i+8 ∈ r := by exact_mod_cast lk 8 (by omega)
  have j9 : (dk : ℤ)+15*i+9 ∈ r := by exact_mod_cast lk 9 (by omega)
  have j11 : (dk : ℤ)+15*i+11 ∈ r := by exact_mod_cast lk 11 (by omega)
  have j12 : (dk : ℤ)+15*i+12 ∈ r := by exact_mod_cast lk 12 (by omega)
  have hcl : ∀ z : ℕ, z ≤ g → (z : ℤ) ≤ lim.word := fun z hz => hspw z (by omega)
  -- v5
  refine IEnds.setToThen ((dk+15*i : ℕ) : ℤ) ?_ ?_ (by simp [Expr.cost]; omega) ?_
  · lp_side []
  · simp [OracleNativeExpressionReads]
  -- v6
  refine IEnds.setToThen (tbl : ℤ) ?_ ?_ (by simp [Expr.cost]; omega) ?_
  · lp_side [e1]
  · simp [OracleNativeExpressionReads, Expr.val, Op.eval, frame, i1]
  have g7 : μ ((itab : ℤ)+rem).toNat = inner := by
    rw [show ((itab : ℤ)+rem).toNat = itab+rem by omega]; exact hin
  have ig7 : (itab : ℤ)+rem ∈ r := by exact_mod_cast hinL
  -- v7
  refine IEnds.setToThen (inner : ℤ) ?_ ?_ (by simp [Expr.cost]; omega) ?_
  · lp_side [e2, f7, g7, setLocal]
  · simp [OracleNativeExpressionReads, Expr.val, Op.eval, frame, setLocal, i2, j7, e2, f7, ig7]
  -- v8
  have c1 : rank*kk ≤ rank*kk+start := by omega
  have c2 : rank*kk+start ≤ (rank*kk+start)*K4 := Nat.le_mul_of_pos_right _ hp2
  have c3 : (rank*kk+start)*K4 ≤ (rank*kk+start)*K4+code := by omega
  have c4 : (rank*kk+start)*K4+code ≤ ((rank*kk+start)*K4+code)*cut :=
    Nat.le_mul_of_pos_right _ hp3
  have c5 : ((rank*kk+start)*K4+code)*cut ≤ ((rank*kk+start)*K4+code)*cut+deg := by omega
  have c6 : ((rank*kk+start)*K4+code)*cut+deg ≤ (((rank*kk+start)*K4+code)*cut+deg)*S :=
    Nat.le_mul_of_pos_right _ hp4
  have hidx : l2wbvoIdx kk K4 cut S rank start code deg =
      (((rank*kk+start)*K4+code)*cut+deg)*S := rfl
  rw [hidx] at hle4
  have z1 : ((rank*kk : ℕ) : ℤ) ≤ lim.word := hcl _ (by omega)
  have z2 : ((rank*kk+start : ℕ) : ℤ) ≤ lim.word := hcl _ (by omega)
  have z3 : (((rank*kk+start)*K4 : ℕ) : ℤ) ≤ lim.word := hcl _ (by omega)
  have z4 : (((rank*kk+start)*K4+code : ℕ) : ℤ) ≤ lim.word := hcl _ (by omega)
  have z5 : ((((rank*kk+start)*K4+code)*cut : ℕ) : ℤ) ≤ lim.word := hcl _ (by omega)
  have z6 : ((((rank*kk+start)*K4+code)*cut+deg : ℕ) : ℤ) ≤ lim.word := hcl _ (by omega)
  have z7 : (((((rank*kk+start)*K4+code)*cut+deg)*S : ℕ) : ℤ) ≤ lim.word := hcl _ (by omega)
  have z8 : ((tbl+(((rank*kk+start)*K4+code)*cut+deg)*S : ℕ) : ℤ) ≤ lim.word := hcl _ (by omega)
  push_cast at z1 z2 z3 z4 z5 z6 z7 z8
  refine IEnds.setToThen ((tbl+(((rank*kk+start)*K4+code)*cut+deg)*S : ℕ) : ℤ) ?_ ?_
    (by simp [Expr.cost]; omega) ?_
  · simp [Limits.Addr, abs_le, -abs_mul, Expr.Safe, Expr.val, Op.eval, Function.update_apply, Expr.cost, frame, e3, e4, e5, e6, f8, f9, f11, f12, setLocal]
    have p1 : (0 : ℤ) ≤ (rank : ℤ)*kk := by positivity
    have p2 : (0 : ℤ) ≤ ((rank : ℤ)*kk+start)*K4 := by positivity
    have p3 : (0 : ℤ) ≤ (((rank : ℤ)*kk+start)*K4+code)*cut := by positivity
    have p4 : (0 : ℤ) ≤ ((((rank : ℤ)*kk+start)*K4+code)*cut+deg)*S := by positivity
    generalize ((rank : ℤ)*kk) = A1 at *
    generalize (A1+start)*(K4 : ℤ) = A2 at *
    generalize (A2+code)*(cut : ℤ) = A3 at *
    generalize (A3+deg)*(S : ℤ) = A4 at *
    clear hsrc hk7 hk8 hk9 hk11 hk12 hin hkL htb htbL m1 m2 m3 m4 m5 m6 e1 e2 e3 e4 e5 e6 f7 f8 f9 f11 f12 g7 l0 lk i1 i2 i3 i4 i5 i6 j7 j8 j9 j11 j12 ig7 hP
    omega
  · simp [OracleNativeExpressionReads, Expr.val, Op.eval, frame, setLocal, i3, i4, i5, i6, j8, j9, j11, j12, e1, e3, e4, e5, e6, f8, f9, f11, f12]
  -- the copy loop
  have hr0 : ∀ c < inner, ((tbl+(((rank*kk+start)*K4+code)*cut+deg)*S+c : ℕ) : ℤ) ∈ r := by
    intro c hc; have := hsrc c hc; rw [hidx] at this; exact this
  set src := tbl+(((rank*kk+start)*K4+code)*cut+deg)*S with hsrcdef
  have hwg : (g : ℤ) ≤ lim.word := hcl g le_rfl
  refine IEnds.seq (16*inner+6) (Q₁ := L2WBVOKeyInv tb dk i vt g inner src μ r inner)
    (IEnds.for (hi := v 7) (L2WBVOKeyInv tb dk i vt g inner src μ r) inner 8 ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_
  · -- start
    unfold L2WBVOKeyInv
    refine ⟨by simp [frame, setLocal, Function.update_apply], by simp [frame, setLocal, Function.update_apply],
      by simp [frame, setLocal, Function.update_apply], by simp [frame, setLocal, Function.update_apply],
      by simp [frame, setLocal, Function.update_apply], by simp [frame, setLocal, Function.update_apply],
      by simp [frame, setLocal, Function.update_apply], fun z => ?_, le_rfl, fun c hc => absurd hc (by omega)⟩
    simp
  · -- round
    rintro j σ' r' hj hc ⟨g0, g1, g2, g3, g4, g7, g8, gM, gK, gL⟩
    have ea : (v 4 +' v 9).val σ' = ((g+j : ℕ) : ℤ) := by
      simp only [Expr.val, Op.eval, g4, hc]; push_cast; ring
    have eb : (v 8 +' v 9).val σ' = ((src+j : ℕ) : ℤ) := by
      simp only [Expr.val, Op.eval, g8, hc]; push_cast; ring
    have hlt : src+j < g := by omega
    have hmv : σ'.mem (src+j) = μ (src+j) := by
      rw [gM, if_neg (by omega)]
      
    have ec : (M (v 8 +' v 9)).val σ' = μ (src+j) := by
      change σ'.mem ((v 8 +' v 9).val σ').toNat = μ (src+j)
      rw [eb, Int.toNat_natCast, hmv]
    have hjl : ((src+j : ℕ) : ℤ) ∈ r' := gK (hr0 j hj)
    have hgw : ((g+j : ℕ) : ℤ) ≤ lim.word := hspw _ (by omega)
    refine IEnds.store ?_ ?_ ?_ (reads_reg rfl) ?_ (by simp [Expr.cost]) ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, g4, hc, abs_le, true_and]
      constructor <;> push_cast <;> omega
    · simp only [Expr.Safe, Expr.val, Op.eval, g8, hc, abs_le, true_and]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> push_cast <;> omega
    · rw [ea]; simp only [Limits.Addr]; push_cast; omega
    · exact ⟨reads_reg rfl, by rw [eb]; exact hjl⟩
    rw [ea, ec, Int.toNat_natCast]
    refine ⟨by simp [hc], ?_⟩
    unfold L2WBVOKeyInv
    refine ⟨by simpa using g0, by simpa using g1, by simpa using g2, by simpa using g3,
      by simpa using g4, by simpa using g7, by simpa using g8, fun z => ?_,
      gK.trans (fun x hx => Set.mem_insert_of_mem _ hx), fun c hc' => ?_⟩
    · show Function.update σ'.mem (g+j) (μ (src+j)) z = _
      by_cases hz : z = g+j
      · subst hz; simp
      · rw [Function.update_of_ne hz, gM z]
        by_cases h : g ≤ z ∧ z < g+j
        · rw [if_pos h, if_pos (by omega)]
        · rw [if_neg h, if_neg (by omega)]
    · by_cases hcj : c = j
      · subst hcj; exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (gL c (by omega))
  · exact fun _ _ _ h => h
  · rintro j σ' r' hj hc ⟨g0, g1, g2, g3, g4, g7, g8, gM, gK, gL⟩
    exact ⟨trivial, by simp [Expr.val, g7], reads_reg rfl⟩
  · exact hspw _ (by omega)
  · simp [Expr.cost]; omega
  · rintro σ1 r1 ⟨g0, g1, g2, g3, g4, g7, g8, gM, gK, gL⟩
    have hv1 : (v 3 +' (k 2 *' v 2)).val σ1 = ((vt+2*i : ℕ) : ℤ) := by
      simp only [Expr.val, Op.eval, g3, g2]; push_cast; ring
    have hv2 : ((v 3 +' (k 2 *' v 2)) +' k 1).val σ1 = ((vt+2*i+1 : ℕ) : ℤ) := by
      simp only [Expr.val, Op.eval, g3, g2]; push_cast; ring
    have hw1 : ((vt+2*i+1 : ℕ) : ℤ) ≤ lim.word := hspw _ (by omega)
    have hw2 : (inner : ℤ) ≤ lim.word := hspw _ (by omega)
    have hw3 : ((g+inner : ℕ) : ℤ) ≤ lim.word := hspw _ (by omega)
    have ev4 : (v 4).val σ1 = (g : ℤ) := by simp [Expr.val, g4]
    have ev7 : (v 7).val σ1 = (inner : ℤ) := by simp [Expr.val, g7]
    refine IEnds.seq 7 (Q₁ := fun σ2 r2 => σ2 = { σ1 with
        mem := Function.update σ1.mem (vt+2*i) (g : ℤ) } ∧ r2 = insert ((vt+2*i : ℕ) : ℤ) r1)
      (IEnds.store ?_ ?_ ?_ (reads_reg rfl) (reads_reg rfl) (by simp [Expr.cost]) ?_) ?_ (by simp [Expr.cost]; omega)
    · simp only [Expr.Safe, Expr.val, Op.eval, g3, g2, abs_le, true_and]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> push_cast <;> omega
    · exact trivial
    · rw [hv1]; simp only [Limits.Addr]; push_cast; omega
    · rw [hv1, ev4, Int.toNat_natCast]; exact ⟨rfl, rfl⟩
    rintro σ2 r2 ⟨rfl, rfl⟩
    refine IEnds.seq 9 (Q₁ := fun σ3 r3 => σ3 = { σ1 with
        mem := Function.update (Function.update σ1.mem (vt+2*i) (g : ℤ)) (vt+2*i+1) (inner : ℤ) } ∧
        r3 = insert ((vt+2*i+1 : ℕ) : ℤ) (insert ((vt+2*i : ℕ) : ℤ) r1))
      (IEnds.store ?_ ?_ ?_ (reads_reg rfl) (reads_reg rfl) (by simp [Expr.cost]) ?_) ?_ (by simp [Expr.cost]; omega)
    · simp only [Expr.Safe, Expr.val, Op.eval, g3, g2, abs_le, true_and]
      refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> push_cast <;> omega
    · exact trivial
    · simp only [Expr.val, Op.eval, g3, g2, Limits.Addr]; push_cast; omega
    · have hh : ((v 3 +' (k 2 *' v 2)) +' k 1).val (⟨σ1.loc, Function.update σ1.mem (vt+2*i) (g : ℤ)⟩ : State) =
          ((vt+2*i+1 : ℕ) : ℤ) := by
        simp only [Expr.val, Op.eval, g3, g2]; push_cast; ring
      have hh7 : (v 7).val (⟨σ1.loc, Function.update σ1.mem (vt+2*i) (g : ℤ)⟩ : State) = (inner : ℤ) := by
        simp [Expr.val, g7]
      rw [hh, hh7, Int.toNat_natCast]
      exact ⟨rfl, rfl⟩
    rintro σ3 r3 ⟨rfl, rfl⟩
    refine IEnds.set (by push_cast at hw3; simp [Expr.Safe, Expr.val, Op.eval, g4, g7]; rw [abs_of_nonneg (by positivity)]; exact hw3) (reads_reg rfl)
      (by simp [Expr.cost]; omega) ?_
    simp only [Expr.val, Op.eval, g4, g7]
    refine ⟨by simp, ?_, fun z hz h1 h2 => ?_, fun c hc => ?_, ?_, ?_, ?_, ?_⟩
    · exact gK.trans ((Set.subset_insert _ _).trans (Set.subset_insert _ _))
    · show Function.update (Function.update σ1.mem (vt+2*i) (g : ℤ)) (vt+2*i+1) (inner : ℤ) z = _
      rw [Function.update_of_ne h2, Function.update_of_ne h1, gM, if_neg (by omega)]
    · refine ⟨?_, ?_⟩
      · show Function.update (Function.update σ1.mem (vt+2*i) (g : ℤ)) (vt+2*i+1) (inner : ℤ) (g+c) = _
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), gM, if_pos (by omega)]
        congr 1; omega
      · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (gL c hc))
    · show Function.update (Function.update σ1.mem (vt+2*i) (g : ℤ)) (vt+2*i+1) (inner : ℤ) (vt+2*i) = _
      rw [Function.update_of_ne (by omega)]; simp
    · show Function.update (Function.update σ1.mem (vt+2*i) (g : ℤ)) (vt+2*i+1) (inner : ℤ) (vt+2*i+1) = _
      simp
    · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    · exact Set.mem_insert _ _
  · simp [Expr.cost]; omega

theorem l2wbvo_key_imeets_done : stub_pi% @l2wbvo_key_imeets.stmt := @l2wbvo_key_imeets_core


end
end Frontier
end APSPResearch
end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-! # L2 writer, B2 outer: a directory key decodes to its cell's raw table (entry part) -/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
  {plan : Plan x hp}

/-- The stored entry of a job column is `l2wbvoVal` of the request's raw table. -/
theorem l2wbvo_entry_eq [NeZero (outer x hp)] (hW : l2Win x hp ≤ outer x hp)
    (ρ : L2Req x hp plan) (s : Fin (outer x hp)) (J : L2WJob (mid x hp) (outer x hp)) (vw : ℕ)
    (hvw : vw < J.cols.length) (hr0 : 0 < J.rows.length)
    (e1 : ρ.1 = l2wReqOf x hp plan J.grp J.rows[0] J.cols[vw])
    (e2 : J.grp = l2wGroupOf x hp hn source plan hW ρ s) (e4 : J.cols[vw] = ρ.col)
    (raw : AlignedRawHalf (mid x hp) (outer x hp) → ℤ) (hraw : raw = l2Raw x hp hn source plan ρ) (c : ℕ) :
    l2wBEntry x hp hn source plan hW J c vw =
      l2wbvoVal x hp plan hW J.grp.side raw (J.cols[vw]).2.1 J.grp (J.cols[vw]).2.2 c := by
  have hh0 := l2bk_headD J.rows hr0
  have hcomp := l2bk_compOf_of (hn := hn) (source := source) hW J.grp (J.rows.headD 0) J.cols[vw] ρ
    (by rw [hh0]; exact e1)
  subst hraw
  obtain ⟨g,d,rs,cs⟩ := J
  dsimp only at *
  subst e2
  unfold l2wBEntry l2wbvoVal
  dsimp only
  have hch : l2wbvoChan x hp plan cs[vw].2.1 = ρ.copy.1.val := by
    rw [e4]; unfold l2wbvoChan
    have h1 : ρ.col.2.1 = ρ.1.1%l2Copies x hp plan := rfl
    rw [h1, dif_pos ρ.mod_lt]; rfl
  by_cases hc : c < l2wInner x hp hW (l2wGroupOf x hp hn source plan hW ρ s)
  · rw [dif_pos ⟨hc, hvw⟩, dif_pos hc]
    simp only [selectorLowGroupedDegreeStored, Fin.getElem_fin]
    rw [hcomp, hch]
    rfl
  · rw [dif_neg (fun h => hc h.1), dif_neg hc]

theorem l2wbvo_rank_pair (r : ℕ) (h : r < l2Copies x hp plan)
    (hT : r % (plan.shiftsL.length*plan.shiftsR.length) < plan.shiftsL.length*plan.shiftsR.length) :
    finProdFinEquiv.symm ⟨r % (plan.shiftsL.length*plan.shiftsR.length), hT⟩ =
      (((l2Rank x hp plan).symm ⟨r,h⟩).2.1, ((l2Rank x hp plan).symm ⟨r,h⟩).2.2) := by
  have hr : (l2Rank x hp plan ((l2Rank x hp plan).symm ⟨r,h⟩)).val = r := by
    rw [Equiv.apply_symm_apply]
  generalize (l2Rank x hp plan).symm ⟨r,h⟩ = e at hr ⊢
  obtain ⟨c,l,rr⟩ := e
  obtain ⟨g, hg⟩ : ∃ g : ℕ, (l2Rank x hp plan (c, l, rr)).val =
      (finProdFinEquiv (m := plan.shiftsL.length) (n := plan.shiftsR.length) (l,rr)).val +
        plan.shiftsL.length*plan.shiftsR.length*g := ⟨_, rfl⟩
  have hv := (finProdFinEquiv (m := plan.shiftsL.length) (n := plan.shiftsR.length) (l,rr)).isLt
  have hmod : r % (plan.shiftsL.length*plan.shiftsR.length) =
      (finProdFinEquiv (m := plan.shiftsL.length) (n := plan.shiftsR.length) (l,rr)).val := by
    rw [← hr, hg, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv]
  have : finProdFinEquiv.symm ⟨r % (plan.shiftsL.length*plan.shiftsR.length), hT⟩ = (l, rr) := by
    rw [Equiv.symm_apply_eq]; exact Fin.ext hmod
  exact this

theorem l2wbvo_keyWords2 {M k : ℕ} {J : L2WJob M k} {vw jw : ℕ} {mem : ℕ → ℤ} {a : ℕ}
    (hvw : vw < J.cols.length) (hs : Seg mem a (l2wbColKey J vw ++ [(jw : ℤ),(vw : ℤ)])) :
    mem a = (J.grp.bandL : ℤ) ∧ mem (a+1) = (J.grp.bandR : ℤ) ∧
    mem (a+2) = (siteMask J.grp.blockL : ℤ) ∧ mem (a+3) = (siteMask J.grp.blockR : ℤ) ∧
    mem (a+4) = (J.grp.run : ℤ) ∧ mem (a+10) = ((J.cols[vw]).1 : ℤ) := by
  have h0 := hs 0 (by simp [l2wbColKey,l2wGroupWords])
  have h1 := hs 1 (by simp [l2wbColKey,l2wGroupWords])
  have h2 := hs 2 (by simp [l2wbColKey,l2wGroupWords])
  have h3 := hs 3 (by simp [l2wbColKey,l2wGroupWords])
  have h4 := hs 4 (by simp [l2wbColKey,l2wGroupWords])
  have h10 := hs 10 (by simp [l2wbColKey,l2wGroupWords])
  simp only [l2wbColKey,l2wGroupWords,List.getD_eq_getElem _ _ hvw,List.cons_append,List.nil_append,
    List.getElem_cons_succ,List.getElem_cons_zero] at h0 h1 h2 h3 h4 h10
  exact ⟨h0,h1,h2,h3,h4,h10⟩

/-- The cell words of a key decode to the request's raw table. -/
theorem l2wbvo_cell_of (ρ : L2Req x hp plan) (mem : ℕ → ℤ) (dk i : ℕ)
    (k0 : mem (dk+15*i) = ((l2wGeom x hp hn source plan ρ).1 : ℤ))
    (k1 : mem (dk+15*i+1) = ((l2wGeom x hp hn source plan ρ).2.1 : ℤ))
    (k2 : mem (dk+15*i+2) = (siteMask (l2wGeom x hp hn source plan ρ).2.2.1 : ℤ))
    (k3 : mem (dk+15*i+3) = (siteMask (l2wGeom x hp hn source plan ρ).2.2.2 : ℤ))
    (k4 : mem (dk+15*i+4) = (ρ.run : ℤ)) (k5 : mem (dk+15*i+5) = if ρ.1.2.1 then 1 else 0)
    (k10 : mem (dk+15*i+10) = ((ρ.q/(x.n*x.n) : ℕ) : ℤ))
    (k11 : mem (dk+15*i+11) = ((ρ.1.1%l2Copies x hp plan : ℕ) : ℤ)) :
    ∃ hsh : l2wbvShift (l2wbvCellAt (plan.shiftsL.length*plan.shiftsR.length) mem dk i) <
        plan.shiftsL.length*plan.shiftsR.length,
      L2WBVBlocks x hp (l2wbvCellAt (plan.shiftsL.length*plan.shiftsR.length) mem dk i)
        (l2Ops x hp hn source plan ρ).2.1.1 (l2Ops x hp hn source plan ρ).2.1.2 ∧
      l2wbvCellRaw x hp source plan (l2wbvCellAt (plan.shiftsL.length*plan.shiftsR.length) mem dk i)
        (l2Ops x hp hn source plan ρ).2.1.1 (l2Ops x hp hn source plan ρ).2.1.2 hsh =
        l2Raw x hp hn source plan ρ := by
  set sh := plan.shiftsL.length*plan.shiftsR.length with hsh_def
  have hsh0 : 0 < sh := Nat.mul_pos ρ.copy.2.1.pos ρ.copy.2.2.pos
  have hcw : l2wbvCellAt sh mem dk i = [mem (dk+15*i), mem (dk+15*i+1), mem (dk+15*i+2),
      mem (dk+15*i+3), mem (dk+15*i+10), mem (dk+15*i+4), mem (dk+15*i+11)%(sh : ℤ),
      mem (dk+15*i+5)] := rfl
  have hw6 : (l2wbvCellAt sh mem dk i).getD 6 0 = (((ρ.1.1%l2Copies x hp plan)%sh : ℕ) : ℤ) := by
    rw [hcw]; simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [k11]; push_cast; rfl
  have hshift : l2wbvShift (l2wbvCellAt sh mem dk i) = (ρ.1.1%l2Copies x hp plan)%sh := by
    unfold l2wbvShift; rw [hw6, Int.toNat_natCast]
  have hsh : l2wbvShift (l2wbvCellAt sh mem dk i) < sh := by rw [hshift]; exact Nat.mod_lt _ hsh0
  have hpair : finProdFinEquiv.symm ⟨l2wbvShift (l2wbvCellAt sh mem dk i), hsh⟩ =
      (ρ.copy.2.1, ρ.copy.2.2) := by
    have hT : (ρ.1.1%l2Copies x hp plan)%sh < sh := Nat.mod_lt _ hsh0
    have := l2wbvo_rank_pair (hp := hp) (plan := plan) (ρ.1.1%l2Copies x hp plan) ρ.mod_lt hT
    have key : ∀ n (hn : n < sh), n = (ρ.1.1%l2Copies x hp plan)%sh →
        finProdFinEquiv.symm ⟨n, hn⟩ = (ρ.copy.2.1, ρ.copy.2.2) := by
      intro n hn h; subst h; exact this
    exact key _ _ hshift
  have hw0 : (l2wbvCellAt sh mem dk i).getD 0 0 = ((l2wGeom x hp hn source plan ρ).1 : ℤ) := by
    rw [hcw]; simp only [List.getD_cons_succ, List.getD_cons_zero]; rw [k0]
  have hw1 : (l2wbvCellAt sh mem dk i).getD 1 0 = ((l2wGeom x hp hn source plan ρ).2.1 : ℤ) := by
    rw [hcw]; simp only [List.getD_cons_succ, List.getD_cons_zero]; rw [k1]
  have hw2 : (l2wbvCellAt sh mem dk i).getD 2 0 =
      (siteMask (l2wGeom x hp hn source plan ρ).2.2.1 : ℤ) := by
    rw [hcw]; simp only [List.getD_cons_succ, List.getD_cons_zero]; rw [k2]
  have hw3 : (l2wbvCellAt sh mem dk i).getD 3 0 =
      (siteMask (l2wGeom x hp hn source plan ρ).2.2.2 : ℤ) := by
    rw [hcw]; simp only [List.getD_cons_succ, List.getD_cons_zero]; rw [k3]
  have hw4 : (l2wbvCellAt sh mem dk i).getD 4 0 = ((ρ.q/(x.n*x.n) : ℕ) : ℤ) := by
    rw [hcw]; simp only [List.getD_cons_succ, List.getD_cons_zero]; rw [k10]
  have hw5 : (l2wbvCellAt sh mem dk i).getD 5 0 = (ρ.run : ℤ) := by
    rw [hcw]; simp only [List.getD_cons_succ, List.getD_cons_zero]; rw [k4]
  have hw7 : (l2wbvCellAt sh mem dk i).getD 7 0 = (if ρ.1.2.1 then 1 else 0) := by
    rw [hcw]; simp only [List.getD_cons_succ, List.getD_cons_zero]; rw [k5]
  refine ⟨hsh, ⟨?_, ?_⟩, ?_⟩
  · rw [hw2]; rfl
  · rw [hw3]; rfl
  · unfold l2wbvCellRaw
    have t0 : ((l2wbvCellAt sh mem dk i).getD 0 0).toNat = (l2wGeom x hp hn source plan ρ).1 := by
      rw [hw0, Int.toNat_natCast]
    have t1 : ((l2wbvCellAt sh mem dk i).getD 1 0).toNat = (l2wGeom x hp hn source plan ρ).2.1 := by
      rw [hw1, Int.toNat_natCast]
    have t4 : ((l2wbvCellAt sh mem dk i).getD 4 0).toNat = ρ.q/(x.n*x.n) := by
      rw [hw4, Int.toNat_natCast]
    have t5 : ((l2wbvCellAt sh mem dk i).getD 5 0).toNat = ρ.run := by
      rw [hw5, Int.toNat_natCast]
    rw [l2bk_raw_eq ρ, hpair, hw7, t5, t0, t1, t4, l2wbvo_decide_side]
    exact l2bkRawAt_congr _ (Nat.mul_div_cancel _ (Nat.mul_pos hn hn)) _ _ _ _ _ _ _

/-- The key of a group is its own anchor. -/
theorem l2wbvo_anchor_of [NeZero (outer x hp)] (hW : l2Win x hp ≤ outer x hp)
    (ρ : L2Req x hp plan) (s : Fin (outer x hp)) :
    (l2wGroupOf x hp hn source plan hW ρ s).key =
      lowWindowMixedGroupAnchor (l2wInside x hp hW (l2wGroupOf x hp hn source plan hW ρ s))
        (lowWindowMixedGroupKey (l2wInside x hp hW (l2wGroupOf x hp hn source plan hW ρ s))
          (l2wGroupOf x hp hn source plan hW ρ s).key) := by
  have hst : l2wStart x hp (l2wGroupOf x hp hn source plan hW ρ s) = s :=
    Fin.ext (Nat.mod_eq_of_lt s.isLt)
  have key : ∀ t : Fin (outer x hp), t = s →
      lowWindowMixedGroupAnchor (fun i => i ∈ selectorLowMixedCyclicSites hW (l2Opp x hp plan ρ) s)
        (lowWindowMixedGroupKey (fun i => i ∈ selectorLowMixedCyclicSites hW (l2Opp x hp plan ρ) s)
          (l2Labels x hp hn source plan ρ)) =
      lowWindowMixedGroupAnchor (fun i => i ∈ selectorLowMixedCyclicSites hW (l2Opp x hp plan ρ) t)
        (lowWindowMixedGroupKey (fun i => i ∈ selectorLowMixedCyclicSites hW (l2Opp x hp plan ρ) t)
          (lowWindowMixedGroupAnchor (fun i => i ∈ selectorLowMixedCyclicSites hW (l2Opp x hp plan ρ) s)
            (lowWindowMixedGroupKey (fun i => i ∈ selectorLowMixedCyclicSites hW (l2Opp x hp plan ρ) s)
              (l2Labels x hp hn source plan ρ)))) := by
    intro t ht; subst ht
    rw [lowWindowMixedGroupAnchor_key]
  exact key _ hst

/-- The bounds and shape facts of a decoded key. -/
theorem l2wbvo_link_bounds [NeZero (outer x hp)] (hW : l2Win x hp ≤ outer x hp)
    (ρ : L2Req x hp plan) (s : Fin (outer x hp)) (J : L2WJob (mid x hp) (outer x hp)) (vw : ℕ)
    (hvw : vw < J.cols.length) (e2 : J.grp = l2wGroupOf x hp hn source plan hW ρ s)
    (e4 : J.cols[vw] = ρ.col) :
    (J.cols[vw]).2.1 < l2Copies x hp plan ∧ J.grp.start < outer x hp ∧
      (J.cols[vw]).2.2 < selectorLowFullFoldCutoff (mid x hp) ∧ J.grp.rem ≤ mid x hp/2 ∧
      l2wKeyCode J.grp.key < 4^(2*outer x hp) ∧ l2wInner x hp hW J.grp ≤ 2^l2Win x hp ∧
      J.grp.opp = l2wbvoOpp x hp plan J.grp.side (J.cols[vw]).2.1 ∧
      J.grp.rem = l2wbvoRem x hp plan J.grp.side (J.cols[vw]).2.1 ∧
      J.grp.key = lowWindowMixedGroupAnchor (l2wInside x hp hW J.grp)
        (lowWindowMixedGroupKey (l2wInside x hp hW J.grp) J.grp.key) := by
  have hc2 : (J.cols[vw]).2.1 = ρ.1.1%l2Copies x hp plan := by rw [e4]; rfl
  have hc3 : (J.cols[vw]).2.2 = ρ.1.2.2 := by rw [e4]; rfl
  have gside : J.grp.side = ρ.1.2.1 := by rw [e2]; rfl
  have gopp : J.grp.opp = l2Opp x hp plan ρ := by rw [e2]; rfl
  have grem : J.grp.rem = l2Rem x hp plan ρ := by rw [e2]; rfl
  have gstart : J.grp.start = s.val := by rw [e2]; rfl
  have hch : l2wbvoChan x hp plan (J.cols[vw]).2.1 = ρ.copy.1.val := by
    rw [hc2]; unfold l2wbvoChan
    rw [dif_pos ρ.mod_lt]; rfl
  have hopp : l2wbvoOpp x hp plan J.grp.side (J.cols[vw]).2.1 = l2Opp x hp plan ρ := by
    unfold l2wbvoOpp l2Opp; rw [hch, gside]
  have hrem : l2wbvoRem x hp plan J.grp.side (J.cols[vw]).2.1 = l2Rem x hp plan ρ := by
    unfold l2wbvoRem l2Rem; rw [hopp, hch, gside]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hc2]; exact ρ.mod_lt
  · rw [gstart]; exact s.isLt
  · rw [hc3]; exact lt_of_lt_of_le ρ.2.2 (Nat.sub_le _ _)
  · rw [grem]; exact Nat.sub_le _ _
  · rw [two_mul]; exact l2wKeyCode_lt' _
  · exact l2wp_inner_le (hW := hW) J.grp
  · rw [hopp, gopp]
  · rw [hrem, grem]
  · rw [e2]; exact l2wbvo_anchor_of hW ρ s

theorem frontierL2WBVO_link_done : stub_pi% @frontierL2WBVO_link.stmt := by
  intro x _ hp hn source plan _ hW D hG mem dk i jw vw hvw hs
  have hvw0 := hvw
  have hs0 := hs
  simp only [Fin.getElem_fin] at hvw hs ⊢
  have hr0 : 0 < D[jw.1].rows.length := by
    have := (hG.2.2.1 jw).2.1; simpa only [Fin.getElem_fin] using this
  obtain ⟨ρ,s,e1,e2,e3,e4⟩ := hG.2.1 ⟨jw,(⟨0,hr0⟩,⟨vw,hvw⟩)⟩
  dsimp only at e1 e2 e3 e4
  simp only [Fin.getElem_fin] at e1 e2 e3 e4
  obtain ⟨k5,-,-,-,-,-,-,-⟩ := l2wbvo_keyWords (J := D[jw.1]) hvw hs
  obtain ⟨k0,k1,k2,k3,k4,k10⟩ := l2wbvo_keyWords2 (J := D[jw.1]) hvw hs
  have k11 := (l2wbvo_keyWords (J := D[jw.1]) hvw hs).2.2.2.2.1
  have hc1 : (D[jw.1].cols[vw]).1 = ρ.q/(x.n*x.n) := by rw [e4]; rfl
  have hc2 : (D[jw.1].cols[vw]).2.1 = ρ.1.1%l2Copies x hp plan := by rw [e4]; rfl
  have gbL : D[jw.1].grp.bandL = (l2wGeom x hp hn source plan ρ).1 := by rw [e2]; rfl
  have gbR : D[jw.1].grp.bandR = (l2wGeom x hp hn source plan ρ).2.1 := by rw [e2]; rfl
  have gkL : D[jw.1].grp.blockL = (l2wGeom x hp hn source plan ρ).2.2.1 := by rw [e2]; rfl
  have gkR : D[jw.1].grp.blockR = (l2wGeom x hp hn source plan ρ).2.2.2 := by rw [e2]; rfl
  have grun : D[jw.1].grp.run = ρ.run := by rw [e2]; rfl
  have gside : D[jw.1].grp.side = ρ.1.2.1 := by rw [e2]; rfl
  obtain ⟨hsh, hbl, hraw⟩ := l2wbvo_cell_of (hn := hn) (source := source) ρ mem dk i
    (by rw [k0, gbL]) (by rw [k1, gbR]) (by rw [k2, gkL]) (by rw [k3, gkR]) (by rw [k4, grun])
    (by rw [k5, gside]) (by rw [k10, hc1]) (by rw [k11, hc2])
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9⟩ := l2wbvo_link_bounds hW ρ s D[jw.1] vw hvw e2 e4
  refine ⟨_, _, hsh, hbl, b1, b2, b3, b4, b5, b6, b7, b8, b9, fun c => ?_⟩
  rw [hraw]
  exact l2wbvo_entry_eq hW ρ s D[jw.1] vw hvw hr0 e1 e2 e4 _ rfl c

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit stage: sub-skeleton of `frontierL2W_emit`

## Design

The width constant is `l2weW` (a constant of the action, `≥ 73` so that `l2wWLow ≤ w`) and the
word size is `w = h2WMax l2weW pars = l2weW·(log₂ n+2)`. Every raw address is explicit and
choice-free, a function of `w`, the job shapes `(depth, |rows|·|cols|)` of the plan `D`, `width =
l2Packed` and `k = outer`:

* `lo = 128`. The batch arrays come first, in job order: job `j` has requests at
  `R j = 128+2·Σ_{i<j} c_i` and results at `R j+c` (`l2weR`). Since `b.state = 65`, every job's
  batch cells cover `[128, results+count)`, so the tracked region must lie above all of them;
* the tracked accumulator `[stage, stage+width)` with `stage = 128+2·Σ c` (`l2weStage`), below
  every arena (the scatter targets `stage+request i` must be `RuntimeCallerCell p.start`);
* `base = stage+width` (`l2weBase`); the descriptor table `[base, base+11·total)`;
* the offsets bank `[bank, bank+k·width)` with `bank = base+11·total` (`l2weBank`): job `j`
  (cyclic start `s`) has `offsets = bank+s·width`, `scatter.base = stage` and
  `request i = target < width`, so its offset cells are `bank+s·width+target`. By exact cover
  every ragged slot is requested once per start, so the banks never collide and `k·width = Σ c`;
* the job blocks in *reverse* order (`futureProtected`: the reads of a later job lie below the
  arenas of the earlier ones): job `j` gets `[P j, P j+blk j)` with
  `P j = bank+k·width+Σ_{i>j} blk i` (`l2weP`), `blk = c+6+bits+span(d)`: ids at `P`, scatter
  words at `P+c`, division table at `P+c+6`, the arena at `P+c+6+bits` (`l2weSt`);
* `hi = bank+k·width+Σ blk` (`l2weHi`), `tile = 0`,
  `offset i = outputWork+traceOffset+index` (`l2weOff`), `divisor = scale^d`,
  `bits = w-2-log₂ divisor` (`tableFit`, `scaledWord`).

So `hi-lo = Σ (3c+17+bits+span)+(k+1)·width ≤ Σ (5c+17+bits+span) ≤ l2wRegion T` (with
`k·width = Σ c` and `k ≥ 1`; for `k = 0` there are no jobs and `width = 0`). The Light side (A
panels, request and offset lists, spec table, `src` table) lives below the output free pointer
`fr'`; the record is at the output `r'`, and `fr'` is padded so that `fr' ≥ 119`, which makes
`org = fr'+9+20·total-128` exact. Every stage writes only above its input `fr` (the L2Stage frame),
so each allocates its outputs afresh.

## Native stages (`L2Stage`s, frame `[0,r,fr]`)

| part | stage | content | size |
|---|---|---|---|
| `frontierL2WE_labels` | `L2WBanked → L2WELabeled` | for every pair `q < n²` and side: the label code `l2weLab q side` (`l2wKeyCode` of `l2wLabelsAt`), with the IPairs decoder (`l2wp_dec_imeets`: residue `emod`, positions, sorted rank → mask, label bits, GF(2) signs); `n²·polylog`, the `emod`s charged to `h2EnvU` | M |
| `frontierL2WE_place` | `L2WELabeled → L2WEPlaced` | `w` from `n`; scan `D` for the shapes; the prefix sums `P j`; allocate and zero the A panels `(rows·inner)^d`, the request and offset lists; the `src` table `[aPtr, bPtr = M(bt+j), reqPtr, offPtr]` | M |
| `frontierL2WE_apanels` | `L2WEPlaced → L2WEPanels` | per job and row `a`: the label code of `(rows[a])` on the group's side; the active window mask; for every window coordinate `c` of the graded enumeration `l2wCoord` (a size-graded subset visitor) the selector value `lowWindowSelectorRow cap S (coord c)`; paid by `hPanel` | L |
| `frontierL2WE_lists` | `L2WEPanels → L2WELists` | fresh lists and a fresh `src` table above `fr`; per entry `t = a·|cols|+b`: `l2weReq` (ragged target of `l2wReqOf`, from the lengths/prefix arrays of the layout) and `l2weOff` (base-`rows·cols` digits of `(a, b)`) | M |
| `frontierL2WE_header` | `L2WELists → L2WEmitted ps l2weW` | the 20 spec words `l2weSpecWords` per job, the E2 record `[fr', src, w, total, base, hi, stage, width, spc, org]`, padding `fr' ≥ 119`; uses `frontierL2WE_tiles` | M |

## Math part

| part | content | size |
|---|---|---|
| `frontierL2WE_tiles` | the ghost tiles `T` of the placement: one `SelectorTileScheduledJob` per plan job (the fixed action, `F = l2wAction.formula`, `A/B := l2wAEntry/l2wBEntry`, rows/cols the base digits of `t/|cols|`, `t%|cols|`); `L2WRealizes`, `L2WLay l2weW`, `H2QTilePure`, and the explicit words `l2weSpecWords`, `l2weReq`, `l2weOff` | XL (suggested split: job constructor + realize (L), layout/disjointness/consistency (L), bit bounds `|scale^d·value| < 2^(w-1)` from `frontierL2W_signed` (M)) |
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open scoped Matrix Polynomial

noncomputable section

/-! ## 1. Constants of the action and the explicit placement -/

/-- `log₂` of the action's size: rank, scale and the coefficient words. -/
def l2weAct : ℕ :=
  Nat.log 2 (l2wAction.rank+l2wAction.formula.scale.toNat+(l2wAction.words.map Int.natAbs).sum+2)+1

/-- The width constant of the emit stage. -/
def l2weW : ℕ := 200+64*l2weAct

/-- The word size `w = l2weW·(log₂ n+2)`. -/
def l2weWid (pars : List ℕ) : ℕ := h2WMax l2weW pars

/-- The arena of the action at depth `d`, placed at `0`. -/
def l2weArena (st d : ℕ) : SelectorTileArena :=
  ⟨st,l2wAction.rows,l2wAction.inner,l2wAction.cols,l2wAction.rank,d⟩

/-- Cells of the arena of depth `d`. -/
def l2weSpan (d : ℕ) : ℕ := (l2weArena 0 d).endAddress+1

/-- The divisor `scale^d` and the read bits. -/
def l2weDiv (d : ℕ) : ℕ := l2wAction.formula.scale.toNat^d
def l2weBits (w d : ℕ) : ℕ := w-2-Nat.log 2 (l2weDiv d)

/-- Entries of a job. -/
def l2weCnt {M k : ℕ} (J : L2WJob M k) : ℕ := J.rows.length*J.cols.length

/-- The raw block of a job (ids, scatter words, division table, arena). -/
def l2weBlk {M k : ℕ} (w : ℕ) (J : L2WJob M k) : ℕ := l2weCnt J+6+l2weBits w J.depth+l2weSpan J.depth

/-- The requests of job `j` (results at `+c`). -/
def l2weR {M k : ℕ} (D : List (L2WJob M k)) (j : ℕ) : ℕ := 128+2*((D.take j).map l2weCnt).sum

/-- The tracked accumulator, above all batch arrays. -/
def l2weStage {M k : ℕ} (D : List (L2WJob M k)) : ℕ := 128+2*(D.map l2weCnt).sum

/-- The descriptor base and the offsets bank. -/
def l2weBase {M k : ℕ} (width : ℕ) (D : List (L2WJob M k)) : ℕ := l2weStage D+width
def l2weBank {M k : ℕ} (width : ℕ) (D : List (L2WJob M k)) : ℕ := l2weBase width D+11*D.length

/-- Start of the block of job `j` (blocks in reverse job order). -/
def l2weP {M k : ℕ} (w width : ℕ) (D : List (L2WJob M k)) (j : ℕ) : ℕ :=
  l2weBank width D+k*width+((D.drop (j+1)).map (l2weBlk w)).sum

/-- The arena start of job `j`. -/
def l2weSt {M k : ℕ} (w width : ℕ) (D : List (L2WJob M k)) (j : ℕ) (J : L2WJob M k) : ℕ :=
  l2weP w width D j+l2weCnt J+6+l2weBits w J.depth

/-- The end of the region. -/
def l2weHi {M k : ℕ} (w width : ℕ) (D : List (L2WJob M k)) : ℕ :=
  l2weBank width D+k*width+(D.map (l2weBlk w)).sum

/-- The output index of the entry `(a, b)`: base-`R·C` digits `(a_s·C+b_s)`. -/
def l2weIdx (R C d a b : ℕ) : ℕ :=
  ∑ s ∈ Finset.range d, ((a/R^s%R)*C+b/C^s%C)*(R*C)^s

/-- The spec words of job `j` (`h2QSpecWords` of the placed job, action `0`). -/
def l2weSpecWords {M k : ℕ} (w width : ℕ) (D : List (L2WJob M k)) (j : ℕ) (J : L2WJob M k) :
    List ℤ :=
  let c := l2weCnt J
  let P := l2weP w width D j
  let st := l2weSt w width D j J
  [((l2weBase width D+11*j : ℕ) : ℤ),((l2weArena st J.depth).metadata.start : ℤ),(P : ℤ),
    ((l2weBank width D+J.grp.start%k*width : ℕ) : ℤ),0,(l2weR D j : ℤ),((l2weR D j+c : ℕ) : ℤ),
    (c : ℤ),(l2weDiv J.depth : ℤ),(l2weBits w J.depth : ℤ),((P+c+6 : ℕ) : ℤ),((P+c : ℕ) : ℤ)] ++
  [(st : ℤ),(J.depth : ℤ),(l2wAction.rows : ℤ),(l2wAction.inner : ℤ),(l2wAction.cols : ℤ),
    (l2wAction.rank : ℤ),0,(l2weStage D : ℤ)]

section Words

variable (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)
  (plan : Plan x hp)

/-- The label code of pair `q` on a side (the A side of a row). -/
def l2weLab (q : ℕ) (side : Bool) : ℕ := l2wKeyCode (l2wLabelsAt x hp hn source q side)

/-- The request word of entry `i = a·|cols|+b` of job `J`: the ragged target (`scatter.base = stage`). -/
def l2weReq (J : L2WJob (mid x hp) (outer x hp)) (i : ℕ) : ℤ :=
  let ρ := l2wReqOf x hp plan J.grp (J.rows.getD (i/J.cols.length) 0) (J.cols.getD (i%J.cols.length) (0,0,0))
  (selectorLowRaggedTarget (l2Active x hp plan) ρ.1 ρ.2.1 ρ.2.2 : ℤ)

/-- The offset word of entry `i = a·|cols|+b` (`tile = 0`): the trace address of `(a, b)`. -/
def l2weOff (w width : ℕ) (D : List (L2WJob (mid x hp) (outer x hp))) (j : ℕ)
    (J : L2WJob (mid x hp) (outer x hp)) (i : ℕ) : ℤ :=
  let st := l2weSt w width D j J
  ((l2weArena st J.depth).outputWork+
    selectorTraceOffset (l2wAction.rows*l2wAction.cols) l2wAction.rank J.depth+
    l2weIdx l2wAction.rows l2wAction.cols J.depth (i/J.cols.length) (i%J.cols.length) : ℕ)

end Words

/-! ## 2. Intermediate formats -/

/-- The label table at `lt`, below `top`: `mem (lt+2q+[side]) = l2weLab q side`. -/
def L2WELabAt (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)
    (mem : ℕ → ℤ) (live : Set ℤ) (lt top : ℕ) : Prop :=
  (∀ q < x.n*x.n, ∀ side : Bool,
    mem (lt+2*q+(if side then 1 else 0)) = (l2weLab x hp hn source q side : ℤ)) ∧
  lt+2*(x.n*x.n) ≤ top ∧ oracleLightDenseSpan live lt (2*(x.n*x.n))

/-- The facts of the banked plan kept by every emit stage (`top` is the bound below which they
live). -/
def L2WEKept (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)
    (plan : Plan x hp) (lay : ℕ) (D : List (L2WJob (mid x hp) (outer x hp))) (mem : ℕ → ℤ)
    (live : Set ℤ) (pr bt lt top : ℕ) : Prop :=
  lay+11 ≤ pr ∧ pr < top ∧
  L2WPlanAt D lay (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card mem live pr top ∧
  L2WPanelsAt x hp hn source plan D mem live bt top ∧ L2WELabAt x hp hn source mem live lt top

/-- After the labels: record `[fr, pr, bt, lay, B, lt]`. -/
def L2WELabeled (ps : PlanStage) : L2Pred := fun lim x _ hp hn source plan gh mem live r fr =>
  L2LaidAt ps lim x hp source plan gh mem live gh.lay ∧ gh.lay+11 ≤ r ∧
  ∃ (pr bt lt : ℕ) (D : List (L2WJob (mid x hp) (outer x hp))),
    Seg mem r [(fr : ℤ),(pr : ℤ),(bt : ℤ),(gh.lay : ℤ),
      ((selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card : ℤ),(lt : ℤ)] ∧
    oracleLightDenseSpan live r 6 ∧ r+6 ≤ fr ∧ L2WEKept x hp hn source plan gh.lay D mem live pr bt lt r

/-- The Light allocation of the placement: `src` table rows `[aPtr, bPtr, reqPtr, offPtr]`, the
A panels, the request and offset lists, all below `top`, live, pairwise apart from the kept data
(they lie in `[low, top)`). -/
def L2WEAlloc {M k : ℕ} (D : List (L2WJob M k)) (mem : ℕ → ℤ) (live : Set ℤ)
    (src low top : ℕ) (aPtr bPtr reqPtr offPtr : ℕ → ℕ) : Prop :=
  (∀ j < D.length, Seg mem (src+4*j) [(aPtr j : ℤ),(bPtr j : ℤ),(reqPtr j : ℤ),(offPtr j : ℤ)]) ∧
  low ≤ src ∧ src+4*D.length ≤ top ∧ oracleLightDenseSpan live src (4*D.length) ∧
  ∀ j : Fin D.length,
    low ≤ aPtr j ∧ aPtr j+(l2wAction.rows*l2wAction.inner)^D[j].depth ≤ top ∧
    low ≤ reqPtr j ∧ reqPtr j+l2weCnt D[j] ≤ top ∧ low ≤ offPtr j ∧ offPtr j+l2weCnt D[j] ≤ top ∧
    oracleLightDenseSpan live (aPtr j) ((l2wAction.rows*l2wAction.inner)^D[j].depth) ∧
    oracleLightDenseSpan live (reqPtr j) (l2weCnt D[j]) ∧
    oracleLightDenseSpan live (offPtr j) (l2weCnt D[j])

/-- The `B` pointers are the bank's panels. -/
def L2WEBPtr {M k : ℕ} (D : List (L2WJob M k)) (mem : ℕ → ℤ) (bt : ℕ) (bPtr : ℕ → ℕ) : Prop :=
  ∀ j < D.length, mem (bt+j) = (bPtr j : ℤ)

/-- Pairwise disjointness of the Light allocation (A panels, lists, `src`). -/
def L2WEApart {M k : ℕ} (D : List (L2WJob M k)) (src : ℕ) (aPtr reqPtr offPtr : ℕ → ℕ) : Prop :=
  ∀ i j : Fin D.length,
    (i ≠ j → aPtr i+(l2wAction.rows*l2wAction.inner)^D[i].depth ≤ aPtr j ∨
      aPtr j+(l2wAction.rows*l2wAction.inner)^D[j].depth ≤ aPtr i) ∧
    (i ≠ j → reqPtr i+l2weCnt D[i] ≤ reqPtr j ∨ reqPtr j+l2weCnt D[j] ≤ reqPtr i) ∧
    (i ≠ j → offPtr i+l2weCnt D[i] ≤ offPtr j ∨ offPtr j+l2weCnt D[j] ≤ offPtr i) ∧
    (aPtr i+(l2wAction.rows*l2wAction.inner)^D[i].depth ≤ reqPtr j ∨ reqPtr j+l2weCnt D[j] ≤ aPtr i) ∧
    (aPtr i+(l2wAction.rows*l2wAction.inner)^D[i].depth ≤ offPtr j ∨ offPtr j+l2weCnt D[j] ≤ aPtr i) ∧
    (reqPtr i+l2weCnt D[i] ≤ offPtr j ∨ offPtr j+l2weCnt D[j] ≤ reqPtr i) ∧
    (aPtr i+(l2wAction.rows*l2wAction.inner)^D[i].depth ≤ src ∨ src+4*D.length ≤ aPtr i) ∧
    (reqPtr i+l2weCnt D[i] ≤ src ∨ src+4*D.length ≤ reqPtr i) ∧
    (offPtr i+l2weCnt D[i] ≤ src ∨ src+4*D.length ≤ offPtr i)

/-- After the placement: record `[fr, pr, bt, lay, B, lt, src, w]`, the A panels zeroed. -/
def L2WEPlaced (ps : PlanStage) : L2Pred := fun lim x _ hp hn source plan gh mem live r fr =>
  L2LaidAt ps lim x hp source plan gh mem live gh.lay ∧ gh.lay+11 ≤ r ∧
  ∃ (pr bt lt src r₀ : ℕ) (D : List (L2WJob (mid x hp) (outer x hp))) (aPtr bPtr reqPtr offPtr : ℕ → ℕ),
    Seg mem r [(fr : ℤ),(pr : ℤ),(bt : ℤ),(gh.lay : ℤ),
      ((selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card : ℤ),(lt : ℤ),(src : ℤ),
      (l2weWid (foldedScratchOracleTask.pars x) : ℤ)] ∧
    oracleLightDenseSpan live r 8 ∧ r+8 ≤ fr ∧ r₀ ≤ r ∧
    L2WEKept x hp hn source plan gh.lay D mem live pr bt lt r₀ ∧
    L2WEAlloc D mem live src r₀ r aPtr bPtr reqPtr offPtr ∧ L2WEBPtr D mem bt bPtr ∧
    L2WEApart D src aPtr reqPtr offPtr ∧
    ∀ j : Fin D.length, ∀ a < (l2wAction.rows*l2wAction.inner)^D[j].depth, mem (aPtr j+a) = 0

/-- The A panels of a good plan are written (`L2WPanelsAt`'s analogue for `A`). -/
def L2WEAAt (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)
    (plan : Plan x hp) (D : List (L2WJob (mid x hp) (outer x hp))) (mem : ℕ → ℤ)
    (aPtr : ℕ → ℕ) : Prop :=
  (outer x hp = 0 ∧ D = []) ∨
  ∃ (_ : NeZero (outer x hp)) (hW : l2Win x hp ≤ outer x hp),
    L2WPlanGood x hp hn source plan hW D ∧
    ∀ j : Fin D.length, ∀ a < l2wAction.rows^D[j].depth, ∀ c < l2wAction.inner^D[j].depth,
      mem (aPtr j+(a*l2wAction.inner^D[j].depth+c)) = l2wAEntry x hp hn source plan hW D[j] a c

/-- After the A panels: as `L2WEPlaced` with the panels written. -/
def L2WEPanels (ps : PlanStage) : L2Pred := fun lim x _ hp hn source plan gh mem live r fr =>
  L2LaidAt ps lim x hp source plan gh mem live gh.lay ∧ gh.lay+11 ≤ r ∧
  ∃ (pr bt lt src r₀ : ℕ) (D : List (L2WJob (mid x hp) (outer x hp))) (aPtr bPtr reqPtr offPtr : ℕ → ℕ),
    Seg mem r [(fr : ℤ),(pr : ℤ),(bt : ℤ),(gh.lay : ℤ),
      ((selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card : ℤ),(lt : ℤ),(src : ℤ),
      (l2weWid (foldedScratchOracleTask.pars x) : ℤ)] ∧
    oracleLightDenseSpan live r 8 ∧ r+8 ≤ fr ∧ r₀ ≤ r ∧
    L2WEKept x hp hn source plan gh.lay D mem live pr bt lt r₀ ∧
    L2WEAlloc D mem live src r₀ r aPtr bPtr reqPtr offPtr ∧ L2WEBPtr D mem bt bPtr ∧
    L2WEApart D src aPtr reqPtr offPtr ∧ L2WEAAt x hp hn source plan D mem aPtr

/-- After the lists: as `L2WEPanels` with the request and offset lists written. -/
def L2WELists (ps : PlanStage) : L2Pred := fun lim x _ hp hn source plan gh mem live r fr =>
  L2LaidAt ps lim x hp source plan gh mem live gh.lay ∧ gh.lay+11 ≤ r ∧
  ∃ (pr bt lt src r₀ : ℕ) (D : List (L2WJob (mid x hp) (outer x hp))) (aPtr bPtr reqPtr offPtr : ℕ → ℕ),
    Seg mem r [(fr : ℤ),(pr : ℤ),(bt : ℤ),(gh.lay : ℤ),
      ((selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card : ℤ),(lt : ℤ),(src : ℤ),
      (l2weWid (foldedScratchOracleTask.pars x) : ℤ)] ∧
    oracleLightDenseSpan live r 8 ∧ r+8 ≤ fr ∧ r₀ ≤ r ∧
    L2WEKept x hp hn source plan gh.lay D mem live pr bt lt r₀ ∧
    L2WEAlloc D mem live src r₀ r aPtr bPtr reqPtr offPtr ∧ L2WEBPtr D mem bt bPtr ∧
    L2WEApart D src aPtr reqPtr offPtr ∧ L2WEAAt x hp hn source plan D mem aPtr ∧
    ∀ j : Fin D.length, ∀ i < l2weCnt D[j],
      mem (reqPtr j+i) = l2weReq x hp plan D[j] i ∧
      mem (offPtr j+i) = l2weOff x hp (l2weWid (foldedScratchOracleTask.pars x)) (l2Packed x hp plan) D j D[j] i

/-! ## 3. The parts -/

set_option linter.unusedVariables false in
/-- (tiles, math XL) The ghost tiles of the explicit placement, for a good plan, any spec
address with `128 ≤ spec+20·total` and a word limit that holds the virtual words. -/
def frontierL2WE_tiles.stmt {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {pairC : ℕ} {D : List (L2WJob (mid x hp) (outer x hp))}
    (hP : 1 < x.p) (hFit : (x.s*x.p)^4 ≤ x.n) (hGood : PlanGood x hp plan pairC)
    (hD : L2WPlanOut x hp hn source plan D) (lim : Limits)
    (hword : 4*((2^l2weWid (foldedScratchOracleTask.pars x) : ℕ) : ℤ)^2+
      4*(2^l2weWid (foldedScratchOracleTask.pars x) : ℕ)+16 ≤ lim.word)
    (spec : ℕ) (hspec : 128 ≤ spec+20*D.length) (_ :
    let w := l2weWid (foldedScratchOracleTask.pars x)
    ∃ T : H2QTiles, T.w = w ∧ T.total = D.length ∧ T.base = l2weBase (l2Packed x hp plan) D ∧
      T.lo = 128 ∧ T.hi = l2weHi w (l2Packed x hp plan) D ∧ T.stage = l2weStage D ∧
      T.width = l2Packed x hp plan ∧ T.spec = spec ∧ T.org = spec+20*D.length-128 ∧ (∀ j, T.action j = 0) ∧
      ((outer x hp = 0 ∧ D = []) ∨ ∃ (_ : NeZero (outer x hp)) (hW : l2Win x hp ≤ outer x hp),
        L2WPlanGood x hp hn source plan hW D ∧ L2WRealizes x hp hn source plan hW D T) ∧
      L2WLay l2weW T x hp plan ∧
      H2QTilePure l2wMenu T lim ∧
      (∀ j < T.total, (T.jobs j).p.leftInput = (T.jobs j).p.metadata.start+51) ∧
      ∀ j : Fin D.length,
        h2QSpecWords (T.jobs j) (T.base+11*j) (T.action j) =
          l2weSpecWords w (l2Packed x hp plan) D j D[j] ∧
        ∀ i < l2weCnt D[j], (T.jobs j).request i = l2weReq x hp plan D[j] i ∧
          (T.jobs j).offset i = l2weOff x hp w (l2Packed x hp plan) D j D[j] i) :
    Prop := True

set_option linter.unusedVariables false in
/-- (labels, native M) The label table of every pair and side, from the IPairs decoder. -/
def frontierL2WE_labels.stmt (ps : PlanStage) (_ : Nonempty (L2Stage (L2WBanked ps) (L2WELabeled ps))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (place, native M) The word size, the shapes, the Light allocation (zeroed A panels). -/
def frontierL2WE_place.stmt (ps : PlanStage) (hPanel : L2WPanelFits ps.pairC) (_ :
    Nonempty (L2Stage (L2WELabeled ps) (L2WEPlaced ps))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (apanels, native L) The selector panels `l2wAEntry` from the label table. -/
def frontierL2WE_apanels.stmt (ps : PlanStage) (hPanel : L2WPanelFits ps.pairC) (_ :
    Nonempty (L2Stage (L2WEPlaced ps) (L2WEPanels ps))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (lists, native M) The request and offset lists. -/
def frontierL2WE_lists.stmt (ps : PlanStage) (hPanel : L2WPanelFits ps.pairC) (_ :
    Nonempty (L2Stage (L2WEPanels ps) (L2WELists ps))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (header, native M) The spec words, the E2 record and the padding; the ghost tiles are
`frontierL2WE_tiles` at `spec = fr'+9`. -/
def frontierL2WE_header.stmt (ps : PlanStage) (hPanel : L2WPanelFits ps.pairC) (_ :
    Nonempty (L2Stage (L2WELists ps) (L2WEmitted ps l2weW))) :
    Prop := True

/-! ## 4. Composition -/


end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit stage, tiles: the generic placed job

`l2etJob`: one `SelectorTileScheduledJob` of the fixed action `l2wAction` from explicit raw
addresses (requests `R`, results `R+c`, stage, offsets base `ofs`, ids `P`, scatter words `P+c`,
division table `P+c+6`, arena `P+c+6+bits`), padded entry functions `A`, `B` and the targets
`tgt`. The hypotheses are collected in `L2ETOk`. Every field of the job is explicit, so the
spec words and the cells of the job are computed by `rfl`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open scoped Matrix

noncomputable section

theorem l2wAction_rows_pos : 0 < l2wAction.rows := by
  obtain ⟨t,-,h,-⟩ := l2wAction_spec; rw [h]; positivity

theorem l2wAction_inner_pos : 0 < l2wAction.inner := by
  obtain ⟨t,-,-,h,-⟩ := l2wAction_spec; rw [h]; positivity

theorem l2wAction_cols_pos : 0 < l2wAction.cols := by
  obtain ⟨t,-,-,-,h,-⟩ := l2wAction_spec; rw [h]; positivity

theorem l2wAction_rank_pos : 0 < l2wAction.rank := by
  obtain ⟨t,-,-,-,-,-,h,-⟩ := l2wAction_spec
  exact lt_of_lt_of_le (Nat.mul_pos l2wAction_rows_pos l2wAction_inner_pos) h

theorem l2wAction_scale_pos : 0 < l2wAction.formula.scale := l2wAction.formula.scale_pos

theorem l2weDiv_pos (d : ℕ) : 0 < l2weDiv d := by
  unfold l2weDiv
  have : 0 < l2wAction.formula.scale.toNat := by have := l2wAction_scale_pos; omega
  positivity

/-! ## Index maps and matrices -/

/-- The row word of entry `t` (base-`rows` digits of `t/nc`). -/
def l2etRow (d nc t : ℕ) : Fin d → Fin l2wAction.rows :=
  finFunctionFinEquiv.symm ⟨t/nc%l2wAction.rows^d,Nat.mod_lt _ (Nat.pow_pos l2wAction_rows_pos)⟩

/-- The column word of entry `t` (base-`cols` digits of `t%nc`). -/
def l2etCol (d nc t : ℕ) : Fin d → Fin l2wAction.cols :=
  finFunctionFinEquiv.symm ⟨t%nc%l2wAction.cols^d,Nat.mod_lt _ (Nat.pow_pos l2wAction_cols_pos)⟩

/-- The padded `A` matrix. -/
def l2etMA (d : ℕ) (A : ℕ → ℕ → ℤ) :
    Matrix (Fin d → Fin l2wAction.rows) (Fin d → Fin l2wAction.inner) ℤ :=
  fun u c => A (finFunctionFinEquiv u).val (finFunctionFinEquiv c).val

/-- The padded `B` matrix. -/
def l2etMB (d : ℕ) (B : ℕ → ℕ → ℤ) :
    Matrix (Fin d → Fin l2wAction.inner) (Fin d → Fin l2wAction.cols) ℤ :=
  fun c v => B (finFunctionFinEquiv c).val (finFunctionFinEquiv v).val

/-- The value of entry `t`. -/
def l2etVal (d nc : ℕ) (A B : ℕ → ℕ → ℤ) (t : ℕ) : ℤ :=
  (l2etMA d A*l2etMB d B) (l2etRow d nc t) (l2etCol d nc t)

/-- The gather source of entry `t` in the arena at `st`. -/
def l2etSrc (st d nc t : ℕ) : ℕ :=
  selectorTraceAddress (l2wAction.rows*l2wAction.cols) l2wAction.rank d (l2weArena st d).outputWork
    (finFunctionFinEquiv (fun s => finProdFinEquiv (l2etRow d nc t s,l2etCol d nc t s)))

/-! ## The hypotheses -/

/-- The hypotheses of the placed job: `c = nr·nc` entries, requests `R`, the stage, the offsets base
`ofs`, the ids `P`, `bits`, the arena at `P+c+6+bits` of depth `d`. -/
structure L2ETOk (w d nr nc c R stage ofs P bits : ℕ) (A B : ℕ → ℕ → ℤ) (tgt : ℕ → ℕ) : Prop where
  w3 : 3 ≤ w
  cnt : c = nr*nc
  r128 : 128 ≤ R
  rs : R+2*c ≤ stage
  so : stage ≤ ofs
  op : ofs ≤ P
  tgtLt : ∀ i < c, ofs+tgt i < P
  top : ((l2weArena (P+c+6+bits) d).endAddress : ℤ) < (2 : ℤ)^(w-1)
  div : bits = 0 ∨ l2weDiv d*2^bits < 2^(w-1)
  val : ∀ t < c, (l2etVal d nc A B t).natAbs < 2^bits

/-! ## Arena arithmetic -/

theorem l2et_arena_chain (st d : ℕ) :
    let p := l2weArena st d
    st+2 ≤ p.metadata.start ∧ p.leftInput = p.metadata.start+51 ∧
      p.metadata.start+51 ≤ p.leftInput ∧ p.leftInput ≤ p.rightInput ∧ p.rightInput ≤ p.leftWork ∧
      p.leftWork ≤ p.outputWork ∧
      p.outputWork+selectorTraceSpace (p.rows*p.cols) p.rank p.depth ≤ p.endAddress := by
  intro p
  simp only [p,SelectorTileArena.endAddress,SelectorTileArena.records,SelectorTileArena.stack,
    SelectorTileArena.offset,SelectorTileArena.space,SelectorTileArena.power,
    SelectorTileArena.outputWork,SelectorTileArena.products,SelectorTileArena.rightWork,
    SelectorTileArena.leftWork,SelectorTileArena.rightInput,SelectorTileArena.leftInput,
    SelectorTileArena.metadata,SelectorTileMetadataLayout.limit,SelectorTileArena.outCoef,
    SelectorTileArena.rightCoef,SelectorTileArena.leftCoef,SelectorTileArena.outWidth,SelectorTileArena.leftWidth,SelectorTileArena.rightWidth,l2weArena]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> first | omega | rfl | simp

theorem l2et_src_bounds (st d nc t : ℕ) :
    (l2weArena st d).outputWork ≤ l2etSrc st d nc t ∧
      l2etSrc st d nc t < (l2weArena st d).endAddress := by
  have h := selectorTraceAddress_mem (l2wAction.rows*l2wAction.cols) l2wAction.rank d
    (l2weArena st d).outputWork
    (finFunctionFinEquiv (fun s => finProdFinEquiv (l2etRow d nc t s,l2etCol d nc t s)))
  obtain ⟨-,-,-,-,-,-,h7⟩ := l2et_arena_chain st d
  have hp : 0 < l2wAction.rank^d := Nat.pow_pos l2wAction_rank_pos
  -- the trace space ends before the reserves
  have hE : (l2weArena st d).outputWork+selectorTraceSpace (l2wAction.rows*l2wAction.cols)
      l2wAction.rank d < (l2weArena st d).endAddress := by
    have : (l2weArena st d).outputWork+selectorTraceSpace (l2wAction.rows*l2wAction.cols)
        l2wAction.rank d+l2wAction.rank ≤ (l2weArena st d).endAddress := by
      simp only [SelectorTileArena.endAddress,SelectorTileArena.records,SelectorTileArena.stack,
        SelectorTileArena.offset,SelectorTileArena.space,SelectorTileArena.power,
        SelectorTileArena.outWidth,SelectorTileArena.leftWidth,SelectorTileArena.rightWidth,l2weArena]
      omega
    have := l2wAction_rank_pos
    omega
  exact ⟨h.1,by unfold l2etSrc; omega⟩


theorem l2we_arena_end (st d : ℕ) :
    (l2weArena st d).endAddress = st+(l2weArena 0 d).endAddress := by
  simp only [SelectorTileArena.endAddress,SelectorTileArena.records,SelectorTileArena.stack,
    SelectorTileArena.offset,SelectorTileArena.space,SelectorTileArena.power,
    SelectorTileArena.outputWork,SelectorTileArena.products,SelectorTileArena.rightWork,
    SelectorTileArena.leftWork,SelectorTileArena.rightInput,SelectorTileArena.leftInput,
    SelectorTileArena.metadata,SelectorTileMetadataLayout.limit,SelectorTileArena.outCoef,
    SelectorTileArena.rightCoef,SelectorTileArena.leftCoef,l2weArena,SelectorTileArena.reserve,SelectorTileArena.outWidth,SelectorTileArena.leftWidth,SelectorTileArena.rightWidth]
  omega

theorem l2we_hi_ge {M k : ℕ} (w width : ℕ) (D : List (L2WJob M k)) : 128 ≤ l2weHi w width D := by
  unfold l2weHi l2weBank l2weBase l2weStage; omega

theorem l2weWid_ge (pars : List ℕ) : 400 ≤ l2weWid pars := by
  unfold l2weWid h2WMax l2weW
  nlinarith [Nat.zero_le (Nat.log 2 (parN pars)),Nat.zero_le l2weAct]

/-- Entries of the division table are below `divisor·2^bits`. -/
theorem l2et_wordDivisionTable_lt {d k e : ℕ} (hd : 0 < d) (he : e ∈ wordDivisionTable d k) :
    e < d*2^k := by
  induction k generalizing d with
  | zero => simp [wordDivisionTable] at he
  | succ k ih =>
    simp only [wordDivisionTable,List.mem_append,List.mem_singleton] at he
    rcases he with he | rfl
    · have := ih (by omega) he
      calc e < 2*d*2^k := this
        _ = d*2^(k+1) := by ring
    · have : 1 < 2^(k+1) := Nat.one_lt_two_pow (by omega)
      nlinarith

/-! ## The divisor, the batch and the scatter -/

section Build

variable {w d nr nc c R stage ofs P bits : ℕ} {A B : ℕ → ℕ → ℤ} {tgt : ℕ → ℕ}

theorem L2ETOk.lin (h : L2ETOk w d nr nc c R stage ofs P bits A B tgt) :
    128 ≤ R ∧ R+2*c ≤ stage ∧ stage ≤ ofs ∧ ofs ≤ P := ⟨h.r128,h.rs,h.so,h.op⟩

theorem L2ETOk.endN (h : L2ETOk w d nr nc c R stage ofs P bits A B tgt) :
    P+c+6+bits ≤ (l2weArena (P+c+6+bits) d).endAddress ∧
      (l2weArena (P+c+6+bits) d).endAddress < 2^(w-1) :=
  ⟨(l2weArena (P+c+6+bits) d).start_le_endAddress,by exact_mod_cast h.top⟩

theorem L2ETOk.w0 (h : L2ETOk w d nr nc c R stage ofs P bits A B tgt) : 0 < w := by
  have := h.w3; omega

theorem L2ETOk.tableTop (h : L2ETOk w d nr nc c R stage ofs P bits A B tgt) :
    ((P+c+6 : ℕ) : ℤ)+(bits : ℤ) < (2 : ℤ)^(w-1) := by
  obtain ⟨h1,h2⟩ := h.endN
  have : P+c+6+bits < 2^(w-1) := by omega
  exact_mod_cast this

/-- The division descriptor: table at `P+c+6`. -/
def l2etDivisor (h : L2ETOk w d nr nc c R stage ofs P bits A B tgt) : SelectorTileBatchReadDivisor w where
  table := ((P+c+6 : ℕ) : ℤ)
  divisor := l2weDiv d
  bits := bits
  word := h.w0
  divisorPos := l2weDiv_pos d
  tableLower := by obtain ⟨a,b,e,f⟩ := h.lin; exact_mod_cast (show 10 ≤ P+c+6 by omega)
  tableUpper := h.tableTop
  bitsFit := by
    obtain ⟨h1,h2⟩ := h.endN
    exact_mod_cast (show bits ≤ 2^(w-1) by omega)
  tableFit := by
    intro e he
    rcases h.div with h0 | h1
    · subst h0; simp [wordDivisionTable] at he
    · have := l2et_wordDivisionTable_lt (l2weDiv_pos d) he
      have h2 : (e : ℤ) < ((2^(w-1) : ℕ) : ℤ) := by exact_mod_cast this.trans h1
      simpa using h2

theorem l2etDivisor_protected (h : L2ETOk w d nr nc c R stage ofs P bits A B tgt) (z : ℤ)
    (h10 : 10 ≤ z) (hz : z < ((P+c+6 : ℕ) : ℤ) ∨ ((P+c+6+bits : ℕ) : ℤ) ≤ z) :
    (l2etDivisor h).Protected z := by
  refine ⟨h10,?_⟩
  change z < ((P+c+6 : ℕ) : ℤ) ∨ ((P+c+6 : ℕ) : ℤ)+(bits : ℤ) ≤ z
  push_cast at hz ⊢
  omega

theorem l2et_src_arena (h : L2ETOk w d nr nc c R stage ofs P bits A B tgt) (t : ℕ) :
    P+c+6+bits+2 ≤ l2etSrc (P+c+6+bits) d nc t ∧ l2etSrc (P+c+6+bits) d nc t < 2^(w-1) := by
  obtain ⟨h1,-,h3,a,b,h6,-⟩ := l2et_arena_chain (P+c+6+bits) d
  obtain ⟨s1,s2⟩ := l2et_src_bounds (P+c+6+bits) d nc t
  obtain ⟨e1,e2⟩ := h.endN
  have h0 : (l2weArena (P+c+6+bits) d).metadata.start ≥ P+c+6+bits+2 := h1
  omega

/-- The batch: state `65`, requests `R`, results `R+c`. -/
def l2etBatch (h : L2ETOk w d nr nc c R stage ofs P bits A B tgt) : SelectorTileBatch (l2etDivisor h) where
  state := 65
  requests := R
  results := ((R+c : ℕ) : ℤ)
  count := c
  source := fun t => (l2etSrc (P+c+6+bits) d nc t : ℤ)
  value := l2etVal d nc A B
  stateLower := by norm_num
  stateFrame := fun z h1 h2 => l2etDivisor_protected h z (by omega) (Or.inl (by
    obtain ⟨a,b,e,f⟩ := h.lin
    have : (77 : ℤ) ≤ ((P+c+6 : ℕ) : ℤ) := by exact_mod_cast (show 77 ≤ P+c+6 by omega)
    omega))
  requestLower := by have := h.r128; push_cast; omega
  resultLower := by push_cast; omega
  addressUpper := by
    obtain ⟨a,b,e,f⟩ := h.lin
    obtain ⟨h1,h2⟩ := h.endN
    exact_mod_cast (show R+c+c < 2^(w-1) by omega)
  requestFrame := fun j hj => by
    obtain ⟨a,b,e,f⟩ := h.lin
    exact l2etDivisor_protected h _ (by omega) (Or.inl (by
      exact_mod_cast (show R+j < P+c+6 by omega)))
  resultFrame := fun j hj => by
    obtain ⟨a,b,e,f⟩ := h.lin
    exact l2etDivisor_protected h _ (by push_cast; omega) (Or.inl (by
      exact_mod_cast (show R+c+j < P+c+6 by omega)))
  sourceFrame := fun j hj => by
    obtain ⟨s1,s2⟩ := l2et_src_arena h j
    obtain ⟨a,b,e,f⟩ := h.lin
    exact l2etDivisor_protected h _ (by omega) (Or.inr (by exact_mod_cast (show P+c+6+bits ≤ _ by omega)))
  sourceOutsideState := fun j hj => by
    obtain ⟨s1,s2⟩ := l2et_src_arena h j
    obtain ⟨a,b,e,f⟩ := h.lin
    right; exact_mod_cast (show 65+12 ≤ _ by omega)
  sourceOutsideResults := fun j hj => by
    obtain ⟨s1,s2⟩ := l2et_src_arena h j
    obtain ⟨a,b,e,f⟩ := h.lin
    right; exact_mod_cast (show R+c+c ≤ _ by omega)
  sourceWord := fun j hj => by
    obtain ⟨s1,s2⟩ := l2et_src_arena h j
    exact_mod_cast s2
  valueBits := h.val
  scaledWord := fun j hj => by
    have hv := h.val j hj
    rw [Int.natAbs_mul]
    simp only [Int.natAbs_natCast]
    rcases h.div with h0 | h1
    · subst h0
      have : (l2etVal d nc A B j).natAbs = 0 := by simpa using hv
      rw [this]; simp
    · have : l2weDiv d*(l2etVal d nc A B j).natAbs < 2^(w-1) :=
        lt_of_le_of_lt (Nat.mul_le_mul_left _ hv.le) h1
      exact_mod_cast this

theorem l2etBatch_caller (h : L2ETOk w d nr nc c R stage ofs P bits A B tgt) (z : ℤ)
    (hz : z = 64 ∨ (77 ≤ z ∧ z < 128) ∨ ((stage : ℤ) ≤ z ∧ z < ((P+c+6 : ℕ) : ℤ))) :
    (l2etBatch h).RuntimeCallerCell (P+c+6+bits) z := by
  obtain ⟨a,b,e,f⟩ := h.lin
  have hS : (128 : ℤ) ≤ (R : ℤ) := by exact_mod_cast a
  have hS2 : ((R+c : ℕ) : ℤ)+(c : ℤ) ≤ (stage : ℤ) := by exact_mod_cast (show R+c+c ≤ stage by omega)
  have hS3 : (stage : ℤ) ≤ ((P+c+6 : ℕ) : ℤ) := by exact_mod_cast (show stage ≤ P+c+6 by omega)
  have hS4 : ((P+c+6 : ℕ) : ℤ) ≤ ((P+c+6+bits : ℕ) : ℤ) := by exact_mod_cast (show P+c+6 ≤ P+c+6+bits by omega)
  have hS5 : (R : ℤ)+(c : ℤ) ≤ ((R+c : ℕ) : ℤ) := by push_cast; omega
  have hT : z < ((P+c+6 : ℕ) : ℤ) := by omega
  refine ⟨by omega,by omega,l2etDivisor_protected h z (by omega) (Or.inl hT),by omega,?_,?_⟩
  · change z < (R : ℤ) ∨ (R : ℤ)+(c : ℤ) ≤ z
    omega
  · change z < ((R+c : ℕ) : ℤ) ∨ ((R+c : ℕ) : ℤ)+(c : ℤ) ≤ z
    omega

/-- The scatter: descriptor at `P+c`, base `stage`, ids at `P`, requests the targets. -/
def l2etScatter (h : L2ETOk w d nr nc c R stage ofs P bits A B tgt) :
    SelectorTileRuntimeScatter (l2etBatch h) (P+c+6+bits) (P : ℤ) (fun i => (tgt i : ℤ)) where
  desc := ((P+c : ℕ) : ℤ)
  base := stage
  mailbox := l2etBatch_caller h 64 (Or.inl rfl)
  descriptor := fun k hk => by
    obtain ⟨a,b,e,f⟩ := h.lin
    exact l2etBatch_caller h _ (Or.inr (Or.inr ⟨by
      exact_mod_cast (show stage ≤ P+c+k by omega),by exact_mod_cast (show P+c+k < P+c+6 by omega)⟩))
  idsProtected := fun k hk => by
    obtain ⟨a,b,e,f⟩ := h.lin
    change k < c at hk
    exact l2etBatch_caller h _ (Or.inr (Or.inr ⟨by
      exact_mod_cast (show stage ≤ P+k by omega),by exact_mod_cast (show P+k < P+c+6 by omega)⟩))
  targetProtected := fun k hk => by
    obtain ⟨a,b,e,f⟩ := h.lin
    change k < c at hk
    have := h.tgtLt k hk
    exact l2etBatch_caller h _ (Or.inr (Or.inr ⟨by omega,by
      exact_mod_cast (show stage+tgt k < P+c+6 by omega)⟩))
  apartIds := fun k hk => Or.inl (by
    obtain ⟨a,b,e,f⟩ := h.lin
    change k < c at hk
    have := h.tgtLt k hk
    change (stage : ℤ)+(tgt k : ℤ) < (P : ℤ)
    omega)

/-- The left packed input: the trace read words of `A`. -/
def l2etInL (st d : ℕ) (A B : ℕ → ℕ → ℤ) (a : ℕ) : ℤ :=
  if hh : (l2weArena st d).leftInput ≤ a ∧
      a-(l2weArena st d).leftInput < ((l2weArena st d).leftWidth)^d then
    selectorTraceReadMatrices (l2etMA d A) (l2etMB d B)
      (Sum.inl (finFunctionFinEquiv.symm ⟨a-(l2weArena st d).leftInput,hh.2⟩))
  else 0

/-- The right packed input: the trace read words of `B`. -/
def l2etInR (st d : ℕ) (A B : ℕ → ℕ → ℤ) (a : ℕ) : ℤ :=
  if hh : (l2weArena st d).rightInput ≤ a ∧
      a-(l2weArena st d).rightInput < ((l2weArena st d).rightWidth)^d then
    selectorTraceReadMatrices (l2etMA d A) (l2etMB d B)
      (Sum.inr (finFunctionFinEquiv.symm ⟨a-(l2weArena st d).rightInput,hh.2⟩))
  else 0

theorem l2et_fits (h : L2ETOk w d nr nc c R stage ofs P bits A B tgt) :
    (l2weArena (P+c+6+bits) d).Fits w :=
  ⟨h.w3,by obtain ⟨a,b,e,f⟩ := h.lin; change 46 ≤ P+c+6+bits; omega,
    l2wAction_rows_pos,l2wAction_inner_pos,l2wAction_cols_pos,l2wAction_rank_pos,h.top⟩

/-- The placed job. -/
def l2etJob (h : L2ETOk w d nr nc c R stage ofs P bits A B tgt) : SelectorTileScheduledJob w where
  p := l2weArena (P+c+6+bits) d
  h := l2et_fits h
  F := l2wAction.formula
  d := l2etDivisor h
  b := l2etBatch h
  inputL := l2etInL (P+c+6+bits) d A B
  inputR := l2etInR (P+c+6+bits) d A B
  A := l2etMA d A
  B := l2etMB d B
  rows := l2etRow d nc
  cols := l2etCol d nc
  ids := P
  offsets := ofs
  tile := 0
  request := fun i => (tgt i : ℤ)
  offset := fun t => (l2etSrc (P+c+6+bits) d nc t : ℤ)
  state := rfl
  reqEnd := by
    obtain ⟨a,b,e,f⟩ := h.lin
    change (R : ℤ)+(c : ℤ) ≤ ((P+c+6+bits : ℕ) : ℤ)
    exact_mod_cast (show R+c ≤ P+c+6+bits by omega)
  arenaLower := by
    obtain ⟨a,b,e,f⟩ := h.lin
    change 81 ≤ P+c+6+bits; omega
  idsLower := by obtain ⟨a,b,e,f⟩ := h.lin; exact_mod_cast (show 81 ≤ P by omega)
  idsEnd := by
    obtain ⟨h1,h2⟩ := h.endN
    change (P : ℤ)+(c : ℤ) < _
    exact_mod_cast (show P+c < 2^(w-1) by omega)
  idsApart := Or.inr (by
    obtain ⟨a,b,e,f⟩ := h.lin
    change (R : ℤ)+(c : ℤ) ≤ P; exact_mod_cast (show R+c ≤ P by omega))
  offsetsAddr := fun j hj => by
    obtain ⟨a,b,e,f⟩ := h.lin
    obtain ⟨h1,h2⟩ := h.endN
    change j < c at hj
    have := h.tgtLt j hj
    refine ⟨by exact_mod_cast (show 81 ≤ ofs+tgt j by omega),
      by exact_mod_cast (show ofs+tgt j < 2^(w-1) by omega),Or.inr ?_⟩
    change (R : ℤ)+(c : ℤ) ≤ (ofs : ℤ)+(tgt j : ℤ)
    exact_mod_cast (show R+c ≤ ofs+tgt j by omega)
  gatherSource := fun j hj => by simp [l2etBatch]
  scale := by
    change ((l2weDiv d : ℕ) : ℤ) = l2wAction.formula.scale^d
    unfold l2weDiv
    push_cast
    rw [Int.toNat_of_nonneg l2wAction_scale_pos.le]
  source := fun a ha => rfl
  value := fun a ha => rfl
  packL := fun x => by
    simp only [l2etInL]
    rw [dite_cond_eq_true (eq_true ⟨Nat.le_add_right _ _,by rw [Nat.add_sub_cancel_left]; exact (finFunctionFinEquiv x).isLt⟩)]
    congr 2
    apply finFunctionFinEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact Fin.ext (Nat.add_sub_cancel_left _ _)
  packR := fun x => by
    simp only [l2etInR]
    rw [dite_cond_eq_true (eq_true ⟨Nat.le_add_right _ _,by rw [Nat.add_sub_cancel_left]; exact (finFunctionFinEquiv x).isLt⟩)]
    congr 2
    apply finFunctionFinEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact Fin.ext (Nat.add_sub_cancel_left _ _)
  scatter := l2etScatter h
  scatterLower := by
    obtain ⟨a,b,e,f⟩ := h.lin
    change (81 : ℤ) ≤ ((P+c : ℕ) : ℤ); exact_mod_cast (show 81 ≤ P+c by omega)
  controls := fun z h1 h2 => l2etBatch_caller h z (Or.inr (Or.inl ⟨h1,by omega⟩))
  targetsApart := fun j hj => Or.inr (by
    obtain ⟨a,b,e,f⟩ := h.lin
    change (80 : ℤ) < (stage : ℤ)+(tgt j : ℤ)
    have : (80 : ℤ) < (stage : ℤ) := by exact_mod_cast (show 80 < stage by omega)
    omega)

end Build

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit stage: sub-skeleton of `frontierL2WE_tiles`

A job whose hypotheses `L2ETOk` fail (never, for `j < total`) and every
`j ≥ total` is a fixed junk job.

## Parts

| part | content | size |
|---|---|---|
| `l2et_outer0` | `outer = 0 → l2Packed = 0` | S |
| `l2et_count` | exact cover: `Σ count = outer·width`, starts `< outer`, targets `< width`, the bank cells `start·width+target` are injective on the slots | M |
| `l2et_value` | `|A·B| < 2^bits` on every entry, `|A|,|B| < 2^(w-1)` | L |
| `l2et_hi` | `hi+span(0)+200 ≤ 2^(w-1)` | M |
| `l2et_ok` | `L2ETOk` of every job (arithmetic from the three above) | M |
| `l2et_layout` | `L2WLay` and `H2QTilePure` of the tiles from the facts above | L |
| `l2et_realize` | `L2WRealizes`, the spec, request and offset words | M |
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open scoped Matrix

noncomputable section

section Defs

variable (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)
  (plan : Plan x hp)

/-- The target of entry `i = a·|cols|+b` of job `J` (`l2weReq` as a natural). -/
def l2etTgt (J : L2WJob (mid x hp) (outer x hp)) (i : ℕ) : ℕ :=
  let ρ := l2wReqOf x hp plan J.grp (J.rows.getD (i/J.cols.length) 0) (J.cols.getD (i%J.cols.length) (0,0,0))
  selectorLowRaggedTarget (l2Active x hp plan) ρ.1 ρ.2.1 ρ.2.2

/-- The hypotheses of job `j` of `D`. -/
def l2etOk (w width : ℕ) (D : List (L2WJob (mid x hp) (outer x hp))) (j : ℕ)
    (J : L2WJob (mid x hp) (outer x hp)) (A B : ℕ → ℕ → ℤ) : Prop :=
  L2ETOk w J.depth J.rows.length J.cols.length (l2weCnt J) (l2weR D j) (l2weStage D)
    (l2weBank width D+J.grp.start%outer x hp*width) (l2weP w width D j) (l2weBits w J.depth) A B
    (l2etTgt x hp plan J)

open Classical in
/-- The tiles of the placement. `Aof j`, `Bof j` are the padded panels of job `j`. -/
def l2etTiles (w width : ℕ) (D : List (L2WJob (mid x hp) (outer x hp)))
    (Aof Bof : ℕ → ℕ → ℕ → ℤ) (junk : SelectorTileScheduledJob w) (spec : ℕ) : H2QTiles where
  w := w
  jobs j := if h : j < D.length then
      (if hh : l2etOk x hp plan w width D j D[j] (Aof j) (Bof j) then l2etJob hh else junk)
    else junk
  total := D.length
  base := l2weBase width D
  spec := spec
  lo := 128
  hi := l2weHi w width D
  stage := l2weStage D
  width := width
  action _ := 0
  org := spec+20*D.length-128

/-- The padded `A` panel of job `j` (zero off the plan). -/
def l2etA [NeZero (outer x hp)] (hW : l2Win x hp ≤ outer x hp) (D : List (L2WJob (mid x hp) (outer x hp)))
    (j : ℕ) : ℕ → ℕ → ℤ :=
  fun r c => if h : j < D.length then l2wAEntry x hp hn source plan hW D[j] r c else 0

/-- The padded `B` panel of job `j` (zero off the plan). -/
def l2etB [NeZero (outer x hp)] (hW : l2Win x hp ≤ outer x hp) (D : List (L2WJob (mid x hp) (outer x hp)))
    (j : ℕ) : ℕ → ℕ → ℤ :=
  fun c v => if h : j < D.length then l2wBEntry x hp hn source plan hW D[j] c v else 0

end Defs

/-! ## The parts -/

set_option linter.unusedVariables false in
/-- (outer0, S) Without outer sites there are no requests. -/
def l2et_outer0.stmt {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {plan : Plan x hp} (hP : 1 < x.p)
    (h0 : outer x hp = 0) (_ : l2Packed x hp plan = 0) :
    Prop := True

set_option linter.unusedVariables false in
/-- (count, M) Exact cover: the slots biject with (request, start); so `Σ count = outer·width`,
every start is `< outer`, every target `< width`, and the bank cell `start·width+target` of a slot
determines the slot. -/
def l2et_count.stmt {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
    {plan : Plan x hp} [NeZero (outer x hp)] {hW : l2Win x hp ≤ outer x hp}
    {D : List (L2WJob (mid x hp) (outer x hp))} (hD : L2WPlanGood x hp hn source plan hW D) (_ :
    (D.map l2weCnt).sum = outer x hp*l2Packed x hp plan ∧
    (∀ j : Fin D.length, D[j].grp.start < outer x hp) ∧
    (∀ j : Fin D.length, ∀ i < l2weCnt D[j], l2etTgt x hp plan D[j] i < l2Packed x hp plan) ∧
    ∀ j j' : Fin D.length, ∀ i < l2weCnt D[j], ∀ i' < l2weCnt D[j'],
      D[j].grp.start*l2Packed x hp plan+l2etTgt x hp plan D[j] i =
        D[j'].grp.start*l2Packed x hp plan+l2etTgt x hp plan D[j'] i' → j = j' ∧ i = i') :
    Prop := True

set_option linter.unusedVariables false in
/-- (value, L) The entries of a good plan fit the read bits, and the panels are signed. -/
def l2et_value.stmt {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
    {plan : Plan x hp} {pairC : ℕ} (hP : 1 < x.p) (hFit : (x.s*x.p)^4 ≤ x.n)
    (hGood : PlanGood x hp plan pairC) [NeZero (outer x hp)] {hW : l2Win x hp ≤ outer x hp}
    {D : List (L2WJob (mid x hp) (outer x hp))} (hD : L2WPlanGood x hp hn source plan hW D) (_ :
    let w := l2weWid (foldedScratchOracleTask.pars x)
    ∀ j : Fin D.length,
      (∀ t < l2weCnt D[j], (l2etVal D[j].depth D[j].cols.length (l2etA x hp hn source plan hW D j)
        (l2etB x hp hn source plan hW D j) t).natAbs < 2^(l2weBits w D[j].depth)) ∧
      (∀ r c, h2QSigned w (l2etA x hp hn source plan hW D j r c)) ∧
      (∀ c v, h2QSigned w (l2etB x hp hn source plan hW D j c v))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (hi, M) The region, with room for the junk job, is below `2^(w-1)`. -/
def l2et_hi.stmt {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
    {plan : Plan x hp} {pairC : ℕ} (hP : 1 < x.p) (hFit : (x.s*x.p)^4 ≤ x.n)
    (hGood : PlanGood x hp plan pairC) {D : List (L2WJob (mid x hp) (outer x hp))}
    (hD : L2WPlanOut x hp hn source plan D) (_ :
    let w := l2weWid (foldedScratchOracleTask.pars x)
    l2weHi w (l2Packed x hp plan) D+l2weSpan 0+200 ≤ 2^(w-1) ∧
      ∀ j : Fin D.length, l2weDiv D[j].depth < 2^(w-1)) :
    Prop := True

set_option linter.unusedVariables false in
/-- (ok, M) The hypotheses of every placed job, from the count, value and region facts. -/
def l2et_ok.stmt {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {plan : Plan x hp}
    {D : List (L2WJob (mid x hp) (outer x hp))} {Aof Bof : ℕ → ℕ → ℕ → ℤ}
    (hStart : ∀ j : Fin D.length, D[j].grp.start < outer x hp)
    (hTgt : ∀ j : Fin D.length, ∀ i < l2weCnt D[j], l2etTgt x hp plan D[j] i < l2Packed x hp plan)
    (hVal : ∀ j : Fin D.length, ∀ t < l2weCnt D[j], (l2etVal D[j].depth D[j].cols.length (Aof j) (Bof j) t).natAbs <
      2^(l2weBits (l2weWid (foldedScratchOracleTask.pars x)) D[j].depth))
    (hHi : l2weHi (l2weWid (foldedScratchOracleTask.pars x)) (l2Packed x hp plan) D+l2weSpan 0+200 ≤
      2^(l2weWid (foldedScratchOracleTask.pars x)-1)) (_ :
    ∀ j : Fin D.length, l2etOk x hp plan (l2weWid (foldedScratchOracleTask.pars x)) (l2Packed x hp plan) D j
      D[j] (Aof j) (Bof j)) :
    Prop := True

set_option linter.unusedVariables false in
/-- (layout, L) The code-level layout facts and the pure tile facts of the placement. -/
def l2et_layout.stmt {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {plan : Plan x hp}
    {D : List (L2WJob (mid x hp) (outer x hp))} {Aof Bof : ℕ → ℕ → ℕ → ℤ}
    {junk : SelectorTileScheduledJob (l2weWid (foldedScratchOracleTask.pars x))} {spec : ℕ} {lim : Limits}
    (hOk : ∀ j : Fin D.length, l2etOk x hp plan (l2weWid (foldedScratchOracleTask.pars x))
      (l2Packed x hp plan) D j D[j] (Aof j) (Bof j))
    (hCnt : (D.map l2weCnt).sum = outer x hp*l2Packed x hp plan)
    (hWid : l2Packed x hp plan ≤ (D.map l2weCnt).sum)
    (hStart : ∀ j : Fin D.length, D[j].grp.start < outer x hp)
    (hTgt : ∀ j : Fin D.length, ∀ i < l2weCnt D[j], l2etTgt x hp plan D[j] i < l2Packed x hp plan)
    (hInj : ∀ j j' : Fin D.length, ∀ i < l2weCnt D[j], ∀ i' < l2weCnt D[j'],
      D[j].grp.start*l2Packed x hp plan+l2etTgt x hp plan D[j] i =
        D[j'].grp.start*l2Packed x hp plan+l2etTgt x hp plan D[j'] i' → j = j' ∧ i = i')
    (hSigned : ∀ j : Fin D.length, (∀ r c, h2QSigned (l2weWid (foldedScratchOracleTask.pars x)) (Aof j r c)) ∧
      (∀ c v, h2QSigned (l2weWid (foldedScratchOracleTask.pars x)) (Bof j c v)))
    (hHi : l2weHi (l2weWid (foldedScratchOracleTask.pars x)) (l2Packed x hp plan) D+l2weSpan 0+200 ≤
      2^(l2weWid (foldedScratchOracleTask.pars x)-1))
    (hDiv : ∀ j : Fin D.length, l2weDiv D[j].depth < 2^(l2weWid (foldedScratchOracleTask.pars x)-1))
    (hword : 4*((2^l2weWid (foldedScratchOracleTask.pars x) : ℕ) : ℤ)^2+
      4*(2^l2weWid (foldedScratchOracleTask.pars x) : ℕ)+16 ≤ lim.word) (_ :
    let T := l2etTiles x hp plan (l2weWid (foldedScratchOracleTask.pars x)) (l2Packed x hp plan) D Aof Bof
      junk spec
    L2WLay l2weW T x hp plan ∧ H2QTilePure l2wMenu T lim ∧
      ∀ j < T.total, (T.jobs j).p.leftInput = (T.jobs j).p.metadata.start+51) :
    Prop := True

set_option linter.unusedVariables false in
/-- (realize, M) The tiles realize a good plan and carry the explicit words. -/
def l2et_realize.stmt {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
    {plan : Plan x hp} [NeZero (outer x hp)] {hW : l2Win x hp ≤ outer x hp}
    {D : List (L2WJob (mid x hp) (outer x hp))} (hD : L2WPlanGood x hp hn source plan hW D)
    {junk : SelectorTileScheduledJob (l2weWid (foldedScratchOracleTask.pars x))} {spec : ℕ}
    (hOk : ∀ j : Fin D.length, l2etOk x hp plan (l2weWid (foldedScratchOracleTask.pars x))
      (l2Packed x hp plan) D j D[j] (l2etA x hp hn source plan hW D j) (l2etB x hp hn source plan hW D j)) (_ :
    let T := l2etTiles x hp plan (l2weWid (foldedScratchOracleTask.pars x)) (l2Packed x hp plan) D
      (l2etA x hp hn source plan hW D) (l2etB x hp hn source plan hW D) junk spec
    L2WRealizes x hp hn source plan hW D T) :
    Prop := True

set_option linter.unusedVariables false in
/-- (words, M) The spec, request and offset words of the placed jobs. -/
def l2et_words.stmt {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {plan : Plan x hp}
    {w : ℕ} {D : List (L2WJob (mid x hp) (outer x hp))} {Aof Bof : ℕ → ℕ → ℕ → ℤ}
    {junk : SelectorTileScheduledJob w} {spec : ℕ}
    (hOk : ∀ j : Fin D.length, l2etOk x hp plan w (l2Packed x hp plan) D j D[j] (Aof j) (Bof j)) (_ :
    let T := l2etTiles x hp plan w (l2Packed x hp plan) D Aof Bof junk spec
    ∀ j : Fin D.length,
      h2QSpecWords (T.jobs j) (T.base+11*j) (T.action j) = l2weSpecWords w (l2Packed x hp plan) D j D[j] ∧
      ∀ i < l2weCnt D[j], (T.jobs j).request i = l2weReq x hp plan D[j] i ∧
        (T.jobs j).offset i = l2weOff x hp w (l2Packed x hp plan) D j D[j] i) :
    Prop := True

/-! ## Composition -/

/-- The junk job (every `j ≥ total`). -/
def l2etJunk {w : ℕ} (h : L2ETOk w 0 0 0 0 128 128 128 128 0 0 0 (fun _ => 0)) :
    SelectorTileScheduledJob w := l2etJob h

theorem l2et_junkOk {w : ℕ} (hw : 3 ≤ w) (h : 128+l2weSpan 0+200 ≤ 2^(w-1)) :
    L2ETOk w 0 0 0 0 128 128 128 128 0 0 0 (fun _ => 0) := by
  refine ⟨hw,rfl,le_rfl,by omega,le_rfl,le_rfl,fun i hi => by omega,?_,Or.inl rfl,fun t ht => by omega⟩
  have hE := l2we_arena_end (128+0*0+6+0) 0
  unfold l2weSpan at h
  have : (l2weArena (128+0*0+6+0) 0).endAddress < 2^(w-1) := by omega
  exact_mod_cast this


end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light


/- The powered entry supplies all radix-column loads used by the actual raw row decoder. -/
theorem selectorHighDictionaryRawRows_fromPowered_meets
    {lim : Limits} {P : Program}
    {d entry pInner pRow pDecode pDigit pDiv pMod pQuot L placesA placesB fr powers bits dst V binLen : ℕ}
    {μ : ℕ → ℤ} (firstNormal : Bool)
    (he : P[entry]? = some (selectorHighDictionaryRawRowsBody pInner))
    (hInner : P[pInner]? = some (selectorHighDictionaryRawRowsInnerBody pRow))
    (hRow : P[pRow]? = some (selectorHighDictionaryRawRowBody pDecode))
    (hDecode : P[pDecode]? = some (selectorHighOwnerCatalogDecodeBody pDigit))
    (hDigit : P[pDigit]? = some (selectorHighOwnerCatalogDigitBody pDiv))
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hMod : P[pMod]? = some emodBody) (hQuot : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+5 < lim.depth) :
    let ra := selectorHighDictionaryRawRadix firstNormal
    let rb := selectorHighDictionaryRawRadix (!firstNormal)
    let A := ra^L
    let B := rb^L
    (∀ i < L, Emod.Pre lim (ra^i) V fr) →
    (∀ i < L, Emod.Pre lim (rb^i) V fr) →
    Emod.Pre lim ra V fr → Emod.Pre lim rb V fr →
    12^L ≤ V+1 → 12^L ≤ 2^bits →
    (∀ i < L, ((ra^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word) →
    (∀ i < L, ((rb^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word) →
    (ra : ℤ)*(2 : ℤ)^bits ≤ lim.word → (rb : ℤ)*(2 : ℤ)^bits ≤ lim.word →
    Seg μ powers (powList 2 binLen) → bits ≤ binLen → powers+bits ≤ fr →
    placesA+L ≤ fr → placesB+L ≤ fr → dst+(L+L)*12^L ≤ fr →
    Apart dst ((L+L)*12^L) powers bits →
    Apart dst ((L+L)*12^L) placesA L → Apart dst ((L+L)*12^L) placesB L →
    Seg μ placesA (powList ra L) → Seg μ placesB (powList rb L) →
    Meets lim P entry d [L,A,B,placesA,placesB,ra,rb,fr,powers,bits,dst] μ
      (selectorHighDictionaryRawRowsTime A B (selectorHighDictionaryRawRowTime L V bits))
      (fun ret out => ret = 0 ∧
        (∀ j : Fin (12^L), ∀ i : Fin (L+L), out (dst+(L+L)*j.val+i.val) =
          ((selectorHighDictionaryRawOrder L firstNormal j i).val : ℤ)) ∧
        ∀ z < fr, Outside dst ((L+L)*12^L) z → out z = μ z) := by
  intro ra rb a b hPlacesA hPlacesB hRA hRB hCount hBits hWordA hWordB hFitRA hFitRB
    hPow hBin hPowFr hPA hPB hDst hSepPow hSepA hSepB hPowA hPowB
  exact selectorHighDictionaryRawRowsConcrete_meets firstNormal he hInner hRow hDecode hDigit
    hDiv hMod hQuot hDepth hPlacesA hPlacesB hRA hRB hCount hBits hWordA hWordB hFitRA hFitRB
    (selectorHighDictionaryRawPowers_prefix hPow hBin) hPowFr hPA hPB hDst hSepPow hSepA hSepB
    (selectorHighDictionaryRawPowers_read hPowA) (selectorHighDictionaryRawPowers_read hPowB)

end APSPResearch

end
