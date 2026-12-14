import Submission.M112
import Submission.M113
import Submission.M123
import Submission.M131
import Submission.M4
import Submission.M6
import Submission.M72
import Submission.M79
import Submission.M82
import Submission.M83

set_option autoImplicit true
set_option maxHeartbeats 800000

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JB: the bridge `h2q3cjsBridge_proof : H2cjsBridge`
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem h2q3cjs_span {r : Set ℤ} {a n : ℕ} (h : ∀ i < n, ((a+i : ℕ) : ℤ) ∈ r) :
    oracleLightDenseSpan r (a : ℤ) (n : ℤ) := by
  intro i h0 hi
  obtain ⟨i', rfl⟩ : ∃ i' : ℕ, i = i' := ⟨i.toNat, by omega⟩
  have := h i' (by omega)
  simpa using this

theorem h2q3cjs_pre_succ (f : ℕ → ℕ) (j : ℕ) :
    h2q3cjsPre f (j+1) = h2q3cjsPre f j + f j := by
  unfold h2q3cjsPre; rw [List.range_succ]; simp

section Zl

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (I : H2Q3CIn x hp) (M : H2MMenu)

theorem h2q3cjs_zl_loc (c : ℕ) (hc : c < (h2q3cjF I).length) :
    ∃ z, h2q3cjZl I c = z ∧ z ∈ h2q3cjF I ∧
      (h2q3cjF I).countP (fun a => decide (a < z)) ≤ c ∧
      c < (h2q3cjF I).countP (fun a => decide (a < z)) +
        (h2q3cjF I).countP (fun a => decide (a = z)) := by
  have hS := h2q3cs_sorted (h2q3cjF I)
  have hperm := h2q3cs_perm (h2q3cjF I)
  have hc' : c < (h2q3csSort (h2q3cjF I)).length := by rw [h2q3cs_length]; exact hc
  refine ⟨(h2q3csSort (h2q3cjF I))[c], ?_, ?_, ?_, ?_⟩
  · show (h2q3csSort (h2q3cjF I)).getD c 0 = _
    rw [List.getD_eq_getElem _ _ hc']
  · exact hperm.mem_iff.mp (List.getElem_mem hc')
  · have := h2q3cs_count_le _ hS (fun a => decide (a < (h2q3csSort (h2q3cjF I))[c]))
      (by intro a b hab ha; simp at ha ⊢; omega) c hc' (by simp)
    rwa [hperm.countP_eq] at this
  · have := h2q3cs_count_gt _ hS (fun a => decide (a ≤ (h2q3csSort (h2q3cjF I))[c]))
      (by intro a b hab hb; simp at hb ⊢; omega) c hc' (by simp)
    rw [hperm.countP_eq, h2q3cs_le_split] at this
    omega

end Zl

theorem h2q3cjsBridge_proof : H2cjsBridge := by
  intro x _ hp I M y mem r hL hN hq hrow hjob hct hqb hqbl hrbl hzt hztl
  obtain ⟨hSqN, hrange⟩ := h2q3cjsRange_proof x hp I M hrow hjob
  have hlay : y.ct+3*(y.L+1) = y.qb ∧ y.qb+y.N = y.rb2 ∧ y.rb2+2*y.N = y.zt ∧
      y.zt+y.N = y.rcd := by
    simp [H2cjsLay.qb, H2cjsLay.rb2, H2cjsLay.zt, H2cjsLay.rcd]
  obtain ⟨l1, l2, l3, l4⟩ := hlay
  have hSqY : (h2q3cjsSq I M).length = y.N := by rw [hSqN, hN]
  unfold H2Q3CJBAt
  refine ⟨by omega, ?_, by omega, ⟨?_, ?_⟩, ?_⟩
  · have := h2q3cjs_span (r := r) (a := y.ct) (n := 3*(h2q3cjJobs I M).length) (by
      intro i hi
      have h := (hct (i/3) (by omega)).2.2.2 (i%3) (by omega)
      have e : y.ct+i = y.ct+3*(i/3)+i%3 := by omega
      rw [e]; exact h)
    push_cast at this; exact this
  · have := h2q3cjs_span (r := r) (a := y.zt) (n := (h2q3cjF I).length) (by
      intro i hi; exact hztl i (by omega))
    push_cast at this; exact this
  · intro c hc
    obtain ⟨z, hz, hzF, h1, h2⟩ := h2q3cjs_zl_loc I c hc
    have hzq : z < y.q := by
      rw [← h2q3cjsSq_map_fst I M] at hzF
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hzF
      exact (hrange e he).1.trans_eq hq.symm
    have hpre := h2q3cjs_pre_cntZ I M z
    have hcnt := h2q3cjs_cntZ_eq I M z
    have := hzt z hzq (c - h2q3cjsPre (h2q3cjsCntZ (h2q3cjsSq I M)) z) (by omega)
    have e : y.zt+c = y.zt+h2q3cjsPre (h2q3cjsCntZ (h2q3cjsSq I M)) z +
        (c - h2q3cjsPre (h2q3cjsCntZ (h2q3cjsSq I M)) z) := by omega
    rw [e, this, hz]
  · intro j hj
    dsimp only
    have hqj : (h2q3cjJobs I M)[j]? = some (h2q3cjJobs I M)[j] := List.getElem?_eq_getElem hj
    generalize (h2q3cjJobs I M)[j] = q at hqj ⊢
    obtain ⟨s, rb, cb⟩ := q
    obtain ⟨hrb, hcb, -⟩ := h2q3cjsJobs_index I M s hqj
    have hhas : 0 < h2q3cjNR I M s*h2q3cjNC I M s := Nat.mul_pos (by omega) (by omega)
    have hjL : j < y.L := by rw [hL]; exact hj
    set Sq := h2q3cjsSq I M with hSq
    have hcnt : h2q3cjCnt I M (s,rb,cb) = h2q3cjsCntJ Sq j := by
      have hocc := h2q3cjs_occ I M hrow hjob hqj
      have h1 := congrArg List.length hocc
      rw [List.length_map] at h1
      have h2 := h2q3cjs_range_filter (0,0,0,0) (fun e : H2cjsEnt => decide (e.2.1 = j)) Sq
      unfold h2q3cjCnt
      unfold h2q3cjsCntJ
      rw [← h2]
      rw [← h1]
      rfl
    have hpre := h2q3cjs_sumcnt Sq (fun e => e.2.1) (j+1)
    have hpre' : h2q3cjsPre (h2q3cjsCntJ Sq) (j+1) ≤ y.N := by
      have : h2q3cjsPre (h2q3cjsCntJ Sq) (j+1) = (Sq.filter fun e => decide (e.2.1 < j+1)).length := hpre
      rw [this, ← hSqY]; exact List.length_filter_le _ _
    rw [h2q3cjs_pre_succ] at hpre'
    refine ⟨y.qb+h2q3cjsPre (h2q3cjsCntJ Sq) j, y.rb2+2*h2q3cjsPre (h2q3cjsCntJ Sq) j, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      have hl : i < 3 := by simpa using hi
      have h := hct j hjL.le
      rw [hcnt]
      interval_cases i
      · simpa using h.1
      · simpa using h.2.1
      · simpa using h.2.2.1
    · omega
    · have := h2q3cjs_span (r := r) (a := y.qb+h2q3cjsPre (h2q3cjsCntJ Sq) j)
        (n := h2q3cjCnt I M (s,rb,cb)) (by
          intro i hi
          rw [hcnt] at hi
          have h := hqbl (h2q3cjsPre (h2q3cjsCntJ Sq) j+i) (by omega)
          have e : y.qb+h2q3cjsPre (h2q3cjsCntJ Sq) j+i = y.qb+(h2q3cjsPre (h2q3cjsCntJ Sq) j+i) := by omega
          rw [e]; exact h)
      exact_mod_cast this
    · omega
    · have := h2q3cjs_span (r := r) (a := y.rb2+2*h2q3cjsPre (h2q3cjsCntJ Sq) j)
        (n := 2*h2q3cjCnt I M (s,rb,cb)) (by
          intro i hi
          rw [hcnt] at hi
          have h := hrbl (2*h2q3cjsPre (h2q3cjsCntJ Sq) j+i) (by omega)
          have e : y.rb2+2*h2q3cjsPre (h2q3cjsCntJ Sq) j+i = y.rb2+(2*h2q3cjsPre (h2q3cjsCntJ Sq) j+i) := by omega
          rw [e]; exact h)
      exact_mod_cast this
    · intro i hi
      have hi' : i < (h2q3cjIdx I M (s,rb,cb)).length := hi
      obtain ⟨t, hidx, ht, hInc, hCell, h1, h2⟩ := h2q3ctc_inc I M (s,rb,cb) i hi'
      have hit : (h2q3cjIdx I M (s,rb,cb))[i] = t := (List.getElem?_eq_some_iff.mp hidx).2
      have hk := h2q3cjsSq_get I M s ht
      have hkN : h2q3cjPos I s t < y.N := by
        have := (List.getElem?_eq_some_iff.mp hk).1
        have h' : (h2q3cjsSq I M).length = y.N := hSqY
        omega
      have hslot := h2q3cjs_slot_eq I M hrow hjob hqj i hi'
      rw [hit] at hslot
      have hq3 := hqb _ hkN _ hk
      rw [hslot] at hq3
      refine ⟨?_, (I.il s)[t], hInc, ?_, ?_⟩
      · have e : y.qb+h2q3cjsPre (h2q3cjsCntJ Sq) j+i = y.qb+(h2q3cjsPre (h2q3cjsCntJ Sq) j+i) := by omega
        rw [e, hq3.1, h2q3cjs_cellK_eq, ← hCell]
      · have e : y.rb2+2*h2q3cjsPre (h2q3cjsCntJ Sq) j+2*i = y.rb2+2*(h2q3cjsPre (h2q3cjsCntJ Sq) j+i) := by omega
        rw [e, hq3.2.1]
        simp [h2q3cjsEnt, hhas]
      · have e : y.rb2+2*h2q3cjsPre (h2q3cjsCntJ Sq) j+2*i+1 = y.rb2+2*(h2q3cjsPre (h2q3cjsCntJ Sq) j+i)+1 := by omega
        rw [e, hq3.2.2]
        simp [h2q3cjsEnt, hhas]

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, the record sort: the list level

Bottom-up merge sort on lists of records: runs of width `s` (all but the last of length `s`),
merged pairwise, then doubling.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

/-- Merge two sorted runs of records. -/
def h2q3sMerge (c d : List (List ℤ)) : List (List ℤ) :=
  c.merge d (fun a b => decide (a ≤ b))

/-- Merge adjacent runs pairwise. -/
def h2q3sPM : List (List (List ℤ)) → List (List (List ℤ))
  | [] => []
  | [c] => [c]
  | c :: d :: t => h2q3sMerge c d :: h2q3sPM t

/-- Runs: sorted, nonempty, at most `s`, all but the last exactly `s`. -/
def h2q3sGood (s : ℕ) : List (List (List ℤ)) → Prop
  | [] => True
  | c :: t => c.Pairwise (fun a b => a ≤ b) ∧ 0 < c.length ∧ c.length ≤ s ∧
      (t ≠ [] → c.length = s) ∧ h2q3sGood s t


theorem h2q3sMerge_length (c d : List (List ℤ)) : (h2q3sMerge c d).length = c.length + d.length := by
  unfold h2q3sMerge; simp

theorem h2q3sMerge_sorted {c d : List (List ℤ)} (hc : c.Pairwise (fun a b => a ≤ b))
    (hd : d.Pairwise (fun a b => a ≤ b)) : (h2q3sMerge c d).Pairwise (fun a b => a ≤ b) := by
  unfold h2q3sMerge
  exact List.Pairwise.merge (r := fun a b : List ℤ => a ≤ b) hc hd

theorem h2q3sMerge_perm (c d : List (List ℤ)) : (h2q3sMerge c d).Perm (c ++ d) := by
  unfold h2q3sMerge; exact List.merge_perm_append _

theorem h2q3sGood_pm (s : ℕ) : ∀ cs : List (List (List ℤ)), h2q3sGood s cs →
    h2q3sGood (2*s) (h2q3sPM cs)
  | [], _ => trivial
  | [c], h => by
    obtain ⟨h1, h2, h3, -, -⟩ := h
    exact ⟨h1, h2, by omega, fun h => absurd rfl h, trivial⟩
  | c :: d :: t, h => by
    obtain ⟨hc1, hc2, hc3, hc4, hd1, hd2, hd3, hd4, ht⟩ := h
    have ih := h2q3sGood_pm s t ht
    have hcs : c.length = s := hc4 (by simp)
    refine ⟨h2q3sMerge_sorted hc1 hd1, ?_, ?_, fun hne => ?_, ih⟩
    · rw [h2q3sMerge_length]; omega
    · rw [h2q3sMerge_length]; omega
    · rw [h2q3sMerge_length]
      have htn : t ≠ [] := fun h => hne (by simp [h, h2q3sPM])
      have := hd4 htn
      omega

theorem h2q3sPM_perm : ∀ cs : List (List (List ℤ)), (h2q3sPM cs).flatten.Perm cs.flatten
  | [] => by simp [h2q3sPM]
  | [c] => by simp [h2q3sPM]
  | c :: d :: t => by
    have ih := h2q3sPM_perm t
    simp only [h2q3sPM, List.flatten_cons]
    have h1 := h2q3sMerge_perm c d
    have h2 : (c ++ d ++ (h2q3sPM t).flatten).Perm (c ++ d ++ t.flatten) := ih.append_left _
    have h3 := (h1.append_right (h2q3sPM t).flatten).trans h2
    simpa using h3

theorem h2q3sGood_init (rows : List (List ℤ)) : h2q3sGood 1 (rows.map fun r => [r]) := by
  induction rows with
  | nil => trivial
  | cons r t ih => exact ⟨by simp, by simp, by simp, fun _ => by simp, ih⟩

theorem h2q3sGood_final {s : ℕ} {cs : List (List (List ℤ))} (h : h2q3sGood s cs)
    (hm : cs.flatten.length ≤ s) : cs.flatten.Pairwise (fun a b => a ≤ b) := by
  match cs, h with
  | [], _ => simp
  | [c], h => simpa using h.1
  | c :: d :: t, h =>
    obtain ⟨hc1, hc2, hc3, hc4, hd1, hd2, -⟩ := h
    have := hc4 (by simp)
    simp at hm
    omega

theorem h2q3s_sorted_eq {rows l : List (List ℤ)} (hp : l.Perm rows)
    (hs : l.Pairwise (fun a b => a ≤ b)) : l = h2Q3NSorted rows := by
  unfold h2Q3NSorted
  exact List.Perm.eq_of_pairwise' (r := fun a b : List ℤ => a ≤ b) hs
    (List.pairwise_insertionSort _ _) (hp.trans (List.perm_insertionSort _ _).symm)


theorem h2q3sPM_len (cs : List (List (List ℤ))) :
    (h2q3sPM cs).flatten.length = cs.flatten.length := (h2q3sPM_perm cs).length_eq

theorem h2q3sGood_suffix {s : ℕ} : ∀ (pre rest : List (List (List ℤ))),
    h2q3sGood s (pre ++ rest) → h2q3sGood s rest
  | [], rest, h => h
  | c :: pre, rest, h => h2q3sGood_suffix pre rest h.2.2.2.2

theorem h2q3sGood_len {s : ℕ} {c : List (List ℤ)} {t : List (List (List ℤ))}
    (h : h2q3sGood s (c :: t)) : c.length = min s (c.length + t.flatten.length) := by
  obtain ⟨-, -, h3, h4, -⟩ := h
  by_cases ht : t = []
  · subst ht; simp; omega
  · have := h4 ht
    have hpos : 0 ≤ t.flatten.length := Nat.zero_le _
    omega

/-- The state of a pass between two output records. -/
def h2q3sAbs (cs : List (List (List ℤ))) (t : ℕ) (out ln rn : List (List ℤ))
    (rest : List (List (List ℤ))) (iL iR : ℕ) : Prop :=
  (∃ pre, cs = pre ++ rest) ∧
  (h2q3sPM cs).flatten = out ++ h2q3sMerge ln rn ++ (h2q3sPM rest).flatten ∧ out.length = t ∧
  ln = (cs.flatten.drop iL).take ln.length ∧ iL + ln.length ≤ cs.flatten.length ∧
  rn = (cs.flatten.drop iR).take rn.length ∧ iR + rn.length ≤ cs.flatten.length

theorem h2q3sAbs_len {cs t out ln rn rest iL iR} (h : h2q3sAbs cs t out ln rn rest iL iR) :
    t + ln.length + rn.length + rest.flatten.length = cs.flatten.length := by
  obtain ⟨-, hf, ho, -⟩ := h
  have h1 := congrArg List.length hf
  rw [h2q3sPM_len] at h1
  simp only [List.length_append, h2q3sMerge_length, h2q3sPM_len] at h1
  omega

theorem h2q3sAbs_final {cs out ln rn rest iL iR} (h : h2q3sAbs cs cs.flatten.length out ln rn rest iL iR) :
    out = (h2q3sPM cs).flatten := by
  have hl := h2q3sAbs_len h
  obtain ⟨-, hf, ho, -⟩ := h
  have e1 : ln = [] := List.length_eq_zero_iff.mp (by omega)
  have e2 : rn = [] := List.length_eq_zero_iff.mp (by omega)
  have e3 : (h2q3sPM rest).flatten = [] := List.length_eq_zero_iff.mp (by rw [h2q3sPM_len]; omega)
  rw [hf, e1, e2, e3]
  simp [h2q3sMerge]

theorem h2q3sAbs_left {cs t out x ln' rn rest iL iR}
    (h : h2q3sAbs cs t out (x :: ln') rn rest iL iR)
    (hle : rn = [] ∨ ∃ y rn', rn = y :: rn' ∧ x ≤ y) :
    h2q3sAbs cs (t+1) (out ++ [x]) ln' rn rest (iL+1) iR ∧ cs.flatten[iL]? = some x := by
  obtain ⟨hpre, hf, ho, hln, hl1, hrn, hr1⟩ := h
  simp only [List.length_cons] at hl1 hln
  have hiL : iL < cs.flatten.length := by omega
  have hd : cs.flatten.drop iL = cs.flatten[iL] :: cs.flatten.drop (iL+1) :=
    List.drop_eq_getElem_cons hiL
  rw [hd, List.take_succ_cons, List.cons.injEq] at hln
  obtain ⟨hx, hln'⟩ := hln
  have hm : h2q3sMerge (x :: ln') rn = x :: h2q3sMerge ln' rn := by
    rcases hle with rfl | ⟨y, rn', rfl, hxy⟩
    · simp [h2q3sMerge]
    · unfold h2q3sMerge
      rw [List.cons_merge_cons_pos _ _ _ (by simpa using hxy)]
  refine ⟨⟨hpre, ?_, by simp [ho], hln', by omega, hrn, hr1⟩, by rw [List.getElem?_eq_getElem hiL, hx]⟩
  rw [hf, hm]
  simp

theorem h2q3sAbs_right {cs t out ln y rn' rest iL iR}
    (h : h2q3sAbs cs t out ln (y :: rn') rest iL iR)
    (hle : ln = [] ∨ ∃ x ln', ln = x :: ln' ∧ ¬ x ≤ y) :
    h2q3sAbs cs (t+1) (out ++ [y]) ln rn' rest iL (iR+1) ∧ cs.flatten[iR]? = some y := by
  obtain ⟨hpre, hf, ho, hln, hl1, hrn, hr1⟩ := h
  simp only [List.length_cons] at hr1 hrn
  have hiR : iR < cs.flatten.length := by omega
  have hd : cs.flatten.drop iR = cs.flatten[iR] :: cs.flatten.drop (iR+1) :=
    List.drop_eq_getElem_cons hiR
  rw [hd, List.take_succ_cons, List.cons.injEq] at hrn
  obtain ⟨hy, hrn'⟩ := hrn
  have hm : h2q3sMerge ln (y :: rn') = y :: h2q3sMerge ln rn' := by
    rcases hle with rfl | ⟨x, ln', rfl, hxy⟩
    · simp [h2q3sMerge]
    · unfold h2q3sMerge
      rw [List.cons_merge_cons_neg _ _ _ (by simpa using hxy)]
  refine ⟨⟨hpre, ?_, by simp [ho], hln, hl1, hrn', by omega⟩, by rw [List.getElem?_eq_getElem hiR, hy]⟩
  rw [hf, hm]
  simp

theorem h2q3sAbs_init (cs : List (List (List ℤ))) :
    h2q3sAbs cs 0 [] [] [] cs 0 0 := by
  refine ⟨⟨[], by simp⟩, ?_, rfl, by simp, by simp, by simp, by simp⟩
  simp [h2q3sMerge]

theorem h2q3sAbs_start {s : ℕ} {cs : List (List (List ℤ))} {t : ℕ} {out : List (List ℤ)}
    {rest : List (List (List ℤ))} {iL iR : ℕ} (hg : h2q3sGood s cs)
    (h : h2q3sAbs cs t out [] [] rest iL iR) (ht : t < cs.flatten.length) :
    ∃ ln rn rest', h2q3sAbs cs t out ln rn rest' t (t+ln.length) ∧
      ln.length = min s (cs.flatten.length - t) ∧
      rn.length = min s (cs.flatten.length - t - ln.length) ∧ 0 < ln.length := by
  have hl := h2q3sAbs_len h
  obtain ⟨⟨pre, hpre⟩, hf, ho, -⟩ := h
  have hgr : h2q3sGood s rest := h2q3sGood_suffix pre rest (hpre ▸ hg)
  have hflat : cs.flatten = pre.flatten ++ rest.flatten := by rw [hpre, List.flatten_append]
  have hpl : pre.flatten.length = t := by
    have := congrArg List.length hflat
    rw [List.length_append] at this
    simp only [List.length_nil] at hl
    omega
  generalize hm : cs.flatten.length = m at *
  simp only [List.length_nil] at hl
  rcases rest with _ | ⟨c, _ | ⟨d, t'⟩⟩
  · simp only [List.flatten_nil, List.length_nil] at hl; omega
  · obtain ⟨hc1, hc2, hc3, -, -⟩ := hgr
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append] at hl hflat
    refine ⟨c, [], [], ⟨⟨pre ++ [c], by simpa using hpre⟩, ?_, ho, ?_, ?_, ?_, ?_⟩, ?_, ?_, hc2⟩
    · rw [hf]; simp [h2q3sMerge, h2q3sPM]
    · rw [hflat, ← hpl, List.drop_left, List.take_length]
    · omega
    · simp
    · simp only [List.length_nil]; omega
    · omega
    · simp; omega
  · have hc := h2q3sGood_len hgr
    have hd := h2q3sGood_len hgr.2.2.2.2
    obtain ⟨hc1, hc2, hc3, -, hgr2⟩ := hgr
    simp only [List.flatten_cons, List.length_append] at hl hflat hc hd
    refine ⟨c, d, t', ⟨⟨pre ++ [c, d], by simpa using hpre⟩, ?_, ho, ?_, ?_, ?_, ?_⟩, ?_, ?_, hc2⟩
    · rw [hf]; simp [h2q3sPM, h2q3sMerge]
    · rw [hflat, ← hpl, List.drop_left, List.take_left]
    · omega
    · rw [hflat, ← List.append_assoc, List.drop_left' (by simp [hpl]), List.take_left]
    · omega
    · omega
    · omega


theorem h2q3sAbs_headL {cs t out x ln' rn rest iL iR}
    (h : h2q3sAbs cs t out (x :: ln') rn rest iL iR) : cs.flatten[iL]? = some x := by
  obtain ⟨-, -, -, hln, hl1, -⟩ := h
  simp only [List.length_cons] at hl1 hln
  have hiL : iL < cs.flatten.length := by omega
  rw [List.drop_eq_getElem_cons hiL, List.take_succ_cons, List.cons.injEq] at hln
  rw [List.getElem?_eq_getElem hiL, hln.1]

theorem h2q3sAbs_headR {cs t out ln y rn' rest iL iR}
    (h : h2q3sAbs cs t out ln (y :: rn') rest iL iR) : cs.flatten[iR]? = some y := by
  obtain ⟨-, -, -, -, -, hrn, hr1⟩ := h
  simp only [List.length_cons] at hr1 hrn
  have hiR : iR < cs.flatten.length := by omega
  rw [List.drop_eq_getElem_cons hiR, List.take_succ_cons, List.cons.injEq] at hrn
  rw [List.getElem?_eq_getElem hiR, hrn.1]


theorem h2q3sAbs_out_mem {cs t out ln rn rest iL iR} (h : h2q3sAbs cs t out ln rn rest iL iR) :
    ∀ row ∈ out, row ∈ cs.flatten := by
  obtain ⟨-, hf, -⟩ := h
  intro row hrow
  have : row ∈ (h2q3sPM cs).flatten := by rw [hf]; simp [hrow]
  exact (h2q3sPM_perm cs).mem_iff.mp this

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `groups`, G2 `gnum`: the pure layer

For the sorted rows `R`, `DD R w n` lists the prefixes of the rows `< n` that differ from the
previous row's prefix. `h2Q3NDist w rows = DD R w |R|` and the number of a row's prefix is
`|DD R w (j+1)|-1`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem h2q3ngk_take_lt : ∀ (w : ℕ) (a b : List ℤ), b.take w < a.take w → b < a := by
  intro w
  induction w with
  | zero => intro a b h; simp at h
  | succ w ih =>
    intro a b h
    cases a with
    | nil => simp at h
    | cons x a =>
      cases b with
      | nil => exact List.nil_lt_cons _ _
      | cons y b =>
        simp only [List.take_succ_cons, List.cons_lt_cons_iff] at h ⊢
        rcases h with h | ⟨h1, h2⟩
        · exact Or.inl h
        · exact Or.inr ⟨h1, ih _ _ h2⟩

def h2q3ngkPref (R : List (List ℤ)) (w i : ℕ) : List ℤ := (R.getD i []).take w

def h2q3ngkNew (R : List (List ℤ)) (w i : ℕ) : Bool :=
  decide (i = 0 ∨ h2q3ngkPref R w i ≠ h2q3ngkPref R w (i-1))

def h2q3ngkDD (R : List (List ℤ)) (w n : ℕ) : List (List ℤ) :=
  ((List.range n).filter (h2q3ngkNew R w)).map (h2q3ngkPref R w)

theorem h2q3ngkDD_zero (R : List (List ℤ)) (w : ℕ) : h2q3ngkDD R w 0 = [] := by
  simp [h2q3ngkDD]

theorem h2q3ngkDD_succ (R : List (List ℤ)) (w n : ℕ) :
    h2q3ngkDD R w (n+1) = h2q3ngkDD R w n ++
      (if h2q3ngkNew R w n then [h2q3ngkPref R w n] else []) := by
  unfold h2q3ngkDD
  rw [List.range_succ, List.filter_append, List.map_append]
  by_cases h : h2q3ngkNew R w n <;> simp [h]

theorem h2q3ngkPref_mono {R : List (List ℤ)} {w : ℕ} (hR : R.Pairwise (fun a b => a ≤ b))
    {i j : ℕ} (hij : i ≤ j) (hj : j < R.length) : h2q3ngkPref R w i ≤ h2q3ngkPref R w j := by
  rcases hij.eq_or_lt with rfl | h
  · exact le_rfl
  · have := List.pairwise_iff_getElem.mp hR i j (by omega) hj h
    unfold h2q3ngkPref
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hj]
    by_contra hc
    exact absurd this (not_le.mpr (h2q3ngk_take_lt w _ _ (not_le.mp hc)))

theorem h2q3ngkDD_mem (R : List (List ℤ)) (w : ℕ) (x : List ℤ) (n : ℕ) :
    x ∈ h2q3ngkDD R w n ↔ ∃ j < n, x = h2q3ngkPref R w j := by
  constructor
  · intro h
    simp only [h2q3ngkDD, List.mem_map, List.mem_filter, List.mem_range] at h
    obtain ⟨j, ⟨hj, -⟩, rfl⟩ := h
    exact ⟨j, hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    have : ∀ j, ∃ i ≤ j, h2q3ngkNew R w i = true ∧ h2q3ngkPref R w i = h2q3ngkPref R w j := by
      intro j
      induction j with
      | zero => exact ⟨0, le_rfl, by simp [h2q3ngkNew], rfl⟩
      | succ j ih =>
        by_cases h : h2q3ngkPref R w (j+1) = h2q3ngkPref R w j
        · obtain ⟨i, hi, h1, h2⟩ := ih
          exact ⟨i, by omega, h1, by rw [h2, h]⟩
        · exact ⟨j+1, le_rfl, by simp [h2q3ngkNew, h], rfl⟩
    obtain ⟨i, hi, h1, h2⟩ := this j
    simp only [h2q3ngkDD, List.mem_map, List.mem_filter, List.mem_range]
    exact ⟨i, ⟨by omega, h1⟩, h2⟩

theorem h2q3ngkDD_sorted {R : List (List ℤ)} {w : ℕ} (hR : R.Pairwise (fun a b => a ≤ b)) :
    ∀ n ≤ R.length, (h2q3ngkDD R w n).Pairwise (fun a b => a < b) := by
  intro n
  induction n with
  | zero => intro _; simp [h2q3ngkDD_zero]
  | succ n ih =>
    intro hn
    rw [h2q3ngkDD_succ]
    by_cases h : h2q3ngkNew R w n = true
    · rw [if_pos h, List.pairwise_append]
      refine ⟨ih (by omega), by simp, ?_⟩
      intro x hx y hy
      simp at hy; subst hy
      obtain ⟨j, hj, rfl⟩ := (h2q3ngkDD_mem R w x n).mp hx
      have hn0 : n ≠ 0 := by omega
      have hne : h2q3ngkPref R w n ≠ h2q3ngkPref R w (n-1) := by
        simpa [h2q3ngkNew, hn0] using h
      have h1 := h2q3ngkPref_mono (w := w) hR (show j ≤ n-1 by omega) (by omega)
      have h2 := h2q3ngkPref_mono (w := w) hR (show n-1 ≤ n by omega) (by omega)
      exact lt_of_le_of_lt h1 (lt_of_le_of_ne h2 (Ne.symm hne))
    · rw [if_neg h]; simpa using ih (by omega)

theorem h2q3ngkDD_last (R : List (List ℤ)) (w : ℕ) : ∀ j, ∃ l, h2q3ngkDD R w (j+1) = l ++ [h2q3ngkPref R w j] := by
  intro j
  induction j with
  | zero => exact ⟨[], by simp [h2q3ngkDD_succ, h2q3ngkDD_zero, h2q3ngkNew]⟩
  | succ j ih =>
    obtain ⟨l, hl⟩ := ih
    rw [h2q3ngkDD_succ]
    by_cases h : h2q3ngkNew R w (j+1) = true
    · exact ⟨_, by rw [if_pos h]⟩
    · refine ⟨l, ?_⟩
      rw [if_neg h, hl]
      have : h2q3ngkPref R w (j+1) = h2q3ngkPref R w j := by
        simpa [h2q3ngkNew] using h
      simp [this]

theorem h2q3ngkDD_ext (R : List (List ℤ)) (w : ℕ) {j n : ℕ} (h : j ≤ n) :
    ∃ t, h2q3ngkDD R w n = h2q3ngkDD R w j ++ t := by
  induction n, h using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ n _ ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t ++ (if h2q3ngkNew R w n then [h2q3ngkPref R w n] else []), ?_⟩
    rw [h2q3ngkDD_succ, ht, List.append_assoc]

/-- The number of the prefix of row `j`. -/
theorem h2q3ngkDD_idx {R : List (List ℤ)} {w : ℕ} (hR : R.Pairwise (fun a b => a ≤ b))
    {j : ℕ} (hj : j < R.length) :
    (h2q3ngkDD R w R.length).idxOf (h2q3ngkPref R w j) = (h2q3ngkDD R w (j+1)).length - 1 := by
  obtain ⟨l, hl⟩ := h2q3ngkDD_last R w j
  obtain ⟨t, ht⟩ := h2q3ngkDD_ext R w (show j+1 ≤ R.length by omega)
  have hnd : (h2q3ngkDD R w R.length).Nodup :=
    (h2q3ngkDD_sorted hR R.length le_rfl).imp (fun h => ne_of_lt h)
  have hlj : (h2q3ngkDD R w (j+1)).length - 1 = l.length := by rw [hl]; simp
  have ht' : h2q3ngkDD R w R.length = (l ++ [h2q3ngkPref R w j]) ++ t := by rw [ht, hl]
  have hlen : (h2q3ngkDD R w (j+1)).length - 1 < (h2q3ngkDD R w R.length).length := by
    rw [hlj, ht']; simp
  have hget : (h2q3ngkDD R w R.length)[(h2q3ngkDD R w (j+1)).length - 1] = h2q3ngkPref R w j := by
    simp only [hlj]
    simp only [ht']
    rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
    simp
  rw [← hget]
  exact hnd.idxOf_getElem _ hlen

theorem h2q3ngk_dist_eq (w : ℕ) (rows : List (List ℤ)) :
    h2Q3NDist w rows = h2q3ngkDD (h2Q3NSorted rows) w rows.length := by
  set R := h2Q3NSorted rows with hRd
  have hperm : R.Perm rows := List.perm_insertionSort _ _
  have hsorted : R.Pairwise (fun a b => a ≤ b) := List.pairwise_insertionSort _ _
  have hRl : R.length = rows.length := hperm.length_eq
  rw [← hRl]
  unfold h2Q3NDist
  have hDs := h2q3ngkDD_sorted (w := w) hsorted R.length le_rfl
  have hnd : (h2q3ngkDD R w R.length).Nodup := hDs.imp (fun h => ne_of_lt h)
  have hmem : ∀ x, x ∈ h2q3ngkDD R w R.length ↔ x ∈ (rows.map fun row => row.take w).dedup := by
    intro x
    rw [h2q3ngkDD_mem, List.mem_dedup, List.mem_map]
    constructor
    · rintro ⟨j, hj, rfl⟩
      refine ⟨R[j], hperm.mem_iff.mp (List.getElem_mem _), ?_⟩
      have hg : R.getD j [] = R[j] := List.getD_eq_getElem _ _ hj
      simp only [h2q3ngkPref, hg]
    · rintro ⟨row, hrow, rfl⟩
      obtain ⟨j, hj, hjr⟩ := List.getElem_of_mem (hperm.mem_iff.mpr hrow)
      have hg : R.getD j [] = R[j] := List.getD_eq_getElem _ _ hj
      exact ⟨j, hj, by simp only [h2q3ngkPref, hg, hjr]⟩
  have hp1 : (h2q3ngkDD R w R.length).Perm (rows.map fun row => row.take w).dedup :=
    (List.perm_ext_iff_of_nodup hnd (List.nodup_dedup _)).mpr hmem
  have hp2 := List.perm_insertionSort (fun a b : List ℤ => a ≤ b)
    (rows.map fun row => row.take w).dedup
  unfold h2Q3NSorted
  refine List.Perm.eq_of_pairwise' (r := fun a b : List ℤ => a ≤ b)
    (List.pairwise_insertionSort _ _) (hDs.imp (fun h => le_of_lt h)) (hp2.trans hp1.symm)

theorem h2q3ngk_take_eq_iff {A B : List ℤ} {w : ℕ} (hA : w ≤ A.length) (hB : w ≤ B.length) :
    A.take w = B.take w ↔ ∀ t < w, A.getD t 0 = B.getD t 0 := by
  constructor
  · intro h t ht
    have := congrArg (fun l => l.getD t 0) h
    simpa [List.getD_eq_getElem?_getD, List.getElem?_take, ht] using this
  · intro h
    apply List.ext_getElem?
    intro n
    by_cases hn : n < w
    · have := h n hn
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at this
      simp [List.getElem?_take, hn, List.getElem?_eq_getElem (show n < A.length by omega),
        List.getElem?_eq_getElem (show n < B.length by omega), this]
    · simp [List.getElem?_take, hn]

theorem h2q3ngkNew_iff {R : List (List ℤ)} {w : ℕ} (hl : ∀ row ∈ R, row.length = w+1)
    {i : ℕ} (hi : i < R.length) (h0 : i ≠ 0) :
    h2q3ngkNew R w i = true ↔
      ¬ ∀ t < w, (R.getD i []).getD t 0 = (R.getD (i-1) []).getD t 0 := by
  have h1 : (R.getD i []).length = w+1 := hl _ (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _)
  have h2 : (R.getD (i-1) []).length = w+1 :=
    hl _ (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
  simp only [h2q3ngkNew, h2q3ngkPref, decide_eq_true_eq, h0, false_or]
  exact not_congr (h2q3ngk_take_eq_iff (by omega) (by omega))

theorem h2q3ngkDD_length (R : List (List ℤ)) (w n : ℕ) : (h2q3ngkDD R w n).length ≤ n := by
  induction n with
  | zero => simp [h2q3ngkDD_zero]
  | succ n ih => rw [h2q3ngkDD_succ]; split_ifs <;> simp <;> omega

theorem h2q3ngkDD_flat_len (R : List (List ℤ)) (w n : ℕ) (hl : ∀ row ∈ R, row.length = w+1)
    (hn : n ≤ R.length) : (h2q3ngkDD R w n).flatten.length = (h2q3ngkDD R w n).length * w := by
  rw [List.length_flatten]
  have : ∀ x ∈ h2q3ngkDD R w n, x.length = w := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := (h2q3ngkDD_mem R w x n).mp hx
    have : (R.getD j []).length = w+1 := hl _ (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
    simp only [h2q3ngkPref, List.length_take, this]; omega
  rw [List.map_congr_left this]
  simp [Function.comp_def, List.sum_replicate]

theorem h2q3ngkDD_flat_new {R : List (List ℤ)} {w : ℕ} (hl : ∀ row ∈ R, row.length = w+1)
    {i : ℕ} (hi : i < R.length) (hnew : h2q3ngkNew R w i = true) {t : ℕ} (ht : t < w) :
    (h2q3ngkDD R w R.length).flatten.getD ((h2q3ngkDD R w i).length*w+t) 0 =
      (R.getD i []).getD t 0 := by
  obtain ⟨s, hs⟩ := h2q3ngkDD_ext R w (show i+1 ≤ R.length by omega)
  have hrow : (R.getD i []).length = w+1 :=
    hl _ (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _)
  have hflen := h2q3ngkDD_flat_len R w i hl (by omega)
  rw [hs, h2q3ngkDD_succ, if_pos hnew]
  simp only [List.append_assoc, List.flatten_append, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.singleton_append]
  rw [List.getD_append_right _ _ _ _ (by omega)]
  rw [show (h2q3ngkDD R w i).length*w+t-(h2q3ngkDD R w i).flatten.length = t by omega]
  have hlenp : (h2q3ngkPref R w i).length = w := by
    simp only [h2q3ngkPref, List.length_take, hrow]; omega
  rw [List.getD_append _ _ _ _ (by omega)]
  simp [h2q3ngkPref, List.getD_eq_getElem?_getD, List.getElem?_take, ht]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `groups`, G2 `gnum`: the comparison loop
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- `M[9] := 1` if the `w` cells at `M[6]` and `M[14]` differ (`M[9]` starts `0`). Registers
`12 w`, `13` loop. -/
def h2q3ngkGnD : Stmt :=
  Stmt.for 13 (v 12) (Stmt.ite (M (v 6 +' v 13) =' M (v 14 +' v 13)) .skip (.set 9 (k 1)))

theorem ngk_ldval2 {σ : State} {x y A B : ℕ} (hx : σ.loc x = A) (hy : σ.loc y = B) :
    (M (v x +' v y)).val σ = σ.mem (A+B) := by
  simp only [Expr.val, Op.eval, hx, hy]
  rw [← Nat.cast_add, Int.toNat_natCast]

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3ngkGnD_run {σ : State} {r : Set ℤ} {w p q : ℕ} (f g : ℕ → ℤ) (hS : Std lim)
    (h12 : σ.loc 12 = w) (h6 : σ.loc 6 = p) (h14 : σ.loc 14 = q) (h9 : σ.loc 9 = 0)
    (hp : ∀ t < w, σ.mem (p+t) = f t ∧ p+t < lim.space ∧ ((p+t : ℕ) : ℤ) ∈ r)
    (hq : ∀ t < w, σ.mem (q+t) = g t ∧ q+t < lim.space ∧ ((q+t : ℕ) : ℤ) ∈ r)
    (hww : (w : ℤ) ≤ lim.word) :
    IEnds lim P d h2q3ngkGnD σ r (50*w+30) fun σ' r' =>
      (∀ x, x ≠ 13 → x ≠ 9 → σ'.loc x = σ.loc x) ∧ σ'.mem = σ.mem ∧ r' = r ∧
      σ'.loc 9 = if ∀ t < w, f t = g t then (0 : ℤ) else 1 := by
  have hw := hS.space_le
  unfold h2q3ngkGnD
  refine IEnds.forVar (i := 13) (hi := v 12)
    (fun j σ1 r1 => (∀ x, x ≠ 13 → x ≠ 9 → σ1.loc x = σ.loc x) ∧ σ1.mem = σ.mem ∧ r1 = r ∧
      σ1.loc 9 = if ∀ t < j, f t = g t then (0 : ℤ) else 1) w (fun _ => 40) ?_ ?_ ?_ ?_ hww ?_
  · refine ⟨fun x h1 h2 => ?_, rfl, rfl, ?_⟩
    · simp [Function.update_apply, h1]
    · simpa [Function.update_apply] using h9
  · intro t σ1 r1 ht ht13 ⟨e1, em, er, e9⟩
    subst er
    have a6 : σ1.loc 6 = p := by rw [e1 6 (by norm_num) (by norm_num)]; exact h6
    have a14 : σ1.loc 14 = q := by rw [e1 14 (by norm_num) (by norm_num)]; exact h14
    obtain ⟨p1, p2, p3⟩ := hp t ht
    obtain ⟨q1, q2, q3⟩ := hq t ht
    have m1 : (M (v 6 +' v 13)).val σ1 = f t := by
      rw [ngk_ldval2 a6 ht13, em]; exact p1
    have m2 : (M (v 14 +' v 13)).val σ1 = g t := by
      rw [ngk_ldval2 a14 ht13, em]; exact q1
    refine IEnds.ite (by ngk_side [a6, a14, ht13]) (by simp [OracleNativeConditionReads, OracleNativeExpressionReads, Expr.val, Op.eval, a6, a14, ht13]; exact ⟨p3, q3⟩) (fun hc => ?_) (fun hc => ?_) (by simp [Cond.cost, Expr.cost])
    · have hcm : f t = g t := by rw [← m1, ← m2]; exact hc
      refine IEnds.skip ⟨by simp [Function.update_apply, ht13], fun x h1 h2 => ?_, em, rfl, ?_⟩
      · simp [Function.update_apply, h1, h2, e1 x h1 h2]
      · have h9' : (Function.update σ1.loc 13 ((t:ℤ)+1)) 9 = σ1.loc 9 := by
          simp [Function.update_apply]
        show (Function.update σ1.loc 13 ((t:ℤ)+1)) 9 = _
        rw [h9', e9]
        have key : (∀ t' < t+1, f t' = g t') ↔ ∀ t' < t, f t' = g t' :=
          ⟨fun h t' ht' => h t' (by omega), fun h t' ht' => by
            rcases Nat.lt_succ_iff_lt_or_eq.mp ht' with h1 | rfl
            · exact h t' h1
            · exact hcm⟩
        exact if_congr key.symm rfl rfl
    · have hcm : f t ≠ g t := by rw [← m1, ← m2]; exact hc
      refine IEnds.ngkSetLV (1 : ℤ) (by simp [Expr.val]) (by ngk_side []) (by ngk_side []) (by ngk_side []) ?_
      refine ⟨by simp [Function.update_apply, ht13], fun x h1 h2 => ?_, em, rfl, ?_⟩
      · simp [Function.update_apply, h1, h2, e1 x h1 h2]
      · have h9' : (Function.update (Function.update σ1.loc 9 1) 13 ((t:ℤ)+1)) 9 = 1 := by
          simp [Function.update_apply]
        show (Function.update (Function.update σ1.loc 9 1) 13 ((t:ℤ)+1)) 9 = _
        rw [h9', if_neg (fun h => hcm (h t (by omega)))]
  · intro σ1 r1 h13 ⟨e1, em, er, e9⟩
    exact ⟨e1, em, er, e9⟩
  · intro t σ1 r1 ht h13 ⟨e1, em, er, e9⟩
    have : σ1.loc 12 = w := by rw [e1 12 (by norm_num) (by norm_num)]; exact h12
    exact ⟨trivial, by simpa [Expr.val] using this, trivial⟩
  · simp only [Expr.cost, Finset.sum_const, Finset.card_range, smul_eq_mul]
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
# H2 / Q3, owners `groups`, G4 `driver`: the items and their prefixes (pure layer)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- The items of the lists `ie`. -/
def h2q3ngkItems {n : ℕ} (ie : Fin n → List (List ℤ)) : List (List ℤ) :=
  (List.finRange n).flatMap fun z => (ie z).map fun e => e ++ [(z.val : ℤ)]

theorem h2q3ngkItems_mem {n : ℕ} (ie : Fin n → List (List ℤ)) (row : List ℤ) :
    row ∈ h2q3ngkItems ie ↔ ∃ z, ∃ e ∈ ie z, row = e ++ [(z.val : ℤ)] := by
  simp only [h2q3ngkItems, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
  constructor
  · rintro ⟨z, e, he, rfl⟩; exact ⟨z, e, he, rfl⟩
  · rintro ⟨z, e, he, rfl⟩; exact ⟨z, e, he, rfl⟩

theorem h2q3ngkItems_len {n w : ℕ} (ie : Fin n → List (List ℤ)) (hl : ∀ z, ∀ e ∈ ie z, e.length = w)
    (row : List ℤ) (h : row ∈ h2q3ngkItems ie) : row.length = w+1 := by
  obtain ⟨z, e, he, rfl⟩ := (h2q3ngkItems_mem ie row).mp h
  simp [hl z e he]

theorem h2q3ngkItems_length {n : ℕ} (ie : Fin n → List (List ℤ)) :
    (h2q3ngkItems ie).length = ∑ z, (ie z).length := by
  simp only [h2q3ngkItems, List.length_flatMap, List.length_map]
  rw [← Fin.sum_univ_def]

/-- The prefix of an item is the route. -/
theorem h2q3ngk_take_item {w : ℕ} {e : List ℤ} (he : e.length = w) (z : ℤ) :
    (e ++ [z]).take w = e := by
  rw [List.take_append_of_le_length (by omega)]; simp [he]

theorem h2q3ngk_pair_item {n w : ℕ} (ie : Fin n → List (List ℤ))
    (hl : ∀ z, ∀ e ∈ ie z, e.length = w) (z : Fin n) (e : List ℤ) (he : e ∈ ie z) :
    h2Q3NPair w (h2q3ngkItems ie) (e ++ [(z.val : ℤ)]) =
      [(z.val : ℤ), ((h2Q3NDist w (h2q3ngkItems ie)).idxOf e : ℤ)] := by
  have hel := hl z e he
  unfold h2Q3NPair
  rw [h2q3ngk_take_item hel, List.getD_append_right _ _ _ _ (by omega)]
  simp [hel]

/-- The record numbers of request `z` among the unsorted pairs, as a list over the routes. -/
theorem h2q3ngk_Rl_perm {n w : ℕ} (ie : Fin n → List (List ℤ))
    (hl : ∀ z, ∀ e ∈ ie z, e.length = w) (z : Fin n) :
    (h2Q3NRl (h2Q3NSorted ((h2Q3NSorted (h2q3ngkItems ie)).map
      (h2Q3NPair w (h2q3ngkItems ie)))) z.val).Perm
      ((ie z).map fun e => ((h2Q3NDist w (h2q3ngkItems ie)).idxOf e : ℤ)) := by
  have p1 : (h2Q3NSorted (h2q3ngkItems ie)).Perm (h2q3ngkItems ie) := List.perm_insertionSort _ _
  have p2 := (p1.map (h2Q3NPair w (h2q3ngkItems ie)))
  have p3 : (h2Q3NSorted ((h2Q3NSorted (h2q3ngkItems ie)).map
      (h2Q3NPair w (h2q3ngkItems ie)))).Perm ((h2q3ngkItems ie).map (h2Q3NPair w (h2q3ngkItems ie))) :=
    (List.perm_insertionSort _ _).trans p2
  unfold h2Q3NRl
  refine ((p3.filter _).map _).trans ?_
  have key : ∀ (l : List (Fin n)) (A : List ℤ), l.Nodup → z ∈ l →
      (l.flatMap fun z' => if z' = z then A else []) = A := by
    intro l A
    induction l with
    | nil => intro _ h; simp at h
    | cons a t ih =>
      intro hnd hz
      rw [List.nodup_cons] at hnd
      simp only [List.flatMap_cons]
      by_cases ha : a = z
      · subst ha
        rw [if_pos rfl]
        have : (t.flatMap fun z' => if z' = a then A else []) = [] := by
          rw [List.flatMap_eq_nil_iff]
          intro y hy
          rw [if_neg (fun h => hnd.1 (by rw [h] at hy; exact hy))]
        rw [this]; simp
      · rw [if_neg ha, List.nil_append]
        exact ih hnd.2 (by simpa [Ne.symm ha] using hz)
  have e : (((h2q3ngkItems ie).map (h2Q3NPair w (h2q3ngkItems ie))).filter
        (fun pr => decide (pr.getD 0 0 = (z.val : ℤ)))).map (fun pr => pr.getD 1 0) =
      (List.finRange n).flatMap fun z' => if z' = z then
        (ie z).map (fun e => ((h2Q3NDist w (h2q3ngkItems ie)).idxOf e : ℤ)) else [] := by
    set pf := h2Q3NPair w (h2q3ngkItems ie) with hpf
    set D := h2Q3NDist w (h2q3ngkItems ie) with hD
    unfold h2q3ngkItems
    rw [List.map_flatMap, List.filter_flatMap, List.map_flatMap]
    apply List.flatMap_congr
    intro z' _
    have hb : ((ie z').map fun e => e ++ [(z'.val : ℤ)]).map (h2Q3NPair w (h2q3ngkItems ie)) =
        (ie z').map fun e => [(z'.val : ℤ), ((h2Q3NDist w (h2q3ngkItems ie)).idxOf e : ℤ)] := by
      rw [List.map_map]
      apply List.map_congr_left
      intro e he
      exact h2q3ngk_pair_item ie hl z' e he
    rw [hb]
    by_cases h : z' = z
    · subst h
      rw [if_pos rfl, List.filter_map, List.map_map]
      simp [Function.comp_def, hD]
    · rw [if_neg h]
      have hne : ((z'.val : ℕ) : ℤ) ≠ ((z.val : ℕ) : ℤ) := fun hh => h (Fin.ext (by exact_mod_cast hh))
      simp [hne]
  rw [e, key _ _ (List.nodup_finRange n) (List.mem_finRange z)]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `groups`, G4 `driver`: the distinct routes
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {n w : ℕ} (ie : Fin n → List (List ℤ))

theorem h2q3ngk_dist_mem (hl : ∀ z, ∀ e ∈ ie z, e.length = w) (x : List ℤ) :
    x ∈ h2Q3NDist w (h2q3ngkItems ie) ↔ ∃ z, x ∈ ie z := by
  unfold h2Q3NDist h2Q3NSorted
  rw [(List.perm_insertionSort _ _).mem_iff, List.mem_dedup, List.mem_map]
  constructor
  · rintro ⟨row, hrow, rfl⟩
    obtain ⟨z, e, he, rfl⟩ := (h2q3ngkItems_mem ie row).mp hrow
    exact ⟨z, by rw [h2q3ngk_take_item (hl z e he)]; exact he⟩
  · rintro ⟨z, hx⟩
    exact ⟨x ++ [(z.val : ℤ)], (h2q3ngkItems_mem ie _).mpr ⟨z, x, hx, rfl⟩,
      h2q3ngk_take_item (hl z x hx) _⟩

theorem h2q3ngk_dist_sorted (hl : ∀ z, ∀ e ∈ ie z, e.length = w) :
    (h2Q3NDist w (h2q3ngkItems ie)).Pairwise (fun a b => a < b) := by
  have hperm : (h2Q3NSorted (h2q3ngkItems ie)).Perm (h2q3ngkItems ie) := List.perm_insertionSort _ _
  have hlen : ∀ row ∈ h2Q3NSorted (h2q3ngkItems ie), row.length = w+1 := fun row h =>
    h2q3ngkItems_len ie hl row (hperm.mem_iff.mp h)
  rw [h2q3ngk_dist_eq]
  exact h2q3ngkDD_sorted (List.pairwise_insertionSort _ _) _ hperm.length_eq.symm.le

theorem h2q3ngk_dist_len (hl : ∀ z, ∀ e ∈ ie z, e.length = w) (e : List ℤ) (he : e ∈ h2Q3NDist w (h2q3ngkItems ie)) : e.length = w := by
  obtain ⟨z, hz⟩ := (h2q3ngk_dist_mem ie hl e).mp he
  exact hl z e hz

theorem h2q3ngk_idx_lt (hl : ∀ z, ∀ e ∈ ie z, e.length = w) (z : Fin n) (e : List ℤ) (he : e ∈ ie z) :
    (h2Q3NDist w (h2q3ngkItems ie)).idxOf e < (h2Q3NDist w (h2q3ngkItems ie)).length :=
  List.idxOf_lt_length_of_mem ((h2q3ngk_dist_mem ie hl e).mpr ⟨z, he⟩)

theorem h2q3ngk_idx_inj (hl : ∀ z, ∀ e ∈ ie z, e.length = w) (z : Fin n) (e e' : List ℤ) (he : e ∈ ie z) (he' : e' ∈ ie z)
    (h : (h2Q3NDist w (h2q3ngkItems ie)).idxOf e = (h2Q3NDist w (h2q3ngkItems ie)).idxOf e') :
    e = e' := by
  exact (List.idxOf_inj ((h2q3ngk_dist_mem ie hl e).mpr ⟨z, he⟩)).mp h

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
# H2 / Q3, owners `groups`, G4 `driver`: the record numbers of a request
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- A sorted list's `f = z` block is a contiguous slice. -/
theorem h2q3ngk_slice {α : Type} (f g : α → ℤ) (z : ℤ) :
    ∀ S : List α, S.Pairwise (fun a b => f a ≤ f b) →
      (S.filter fun a => decide (f a = z)).map g =
        (((S.map g).drop (S.filter fun a => decide (f a < z)).length).take
          (S.filter fun a => decide (f a = z)).length)
  | [], _ => by simp
  | x :: t, h => by
    rw [List.pairwise_cons] at h
    obtain ⟨h1, h2⟩ := h
    have ih := h2q3ngk_slice f g z t h2
    by_cases hlt : f x < z
    · have hne : ¬ f x = z := ne_of_lt hlt
      simp only [List.filter_cons, hlt, hne, decide_true, decide_false, if_true, if_false,
        List.map_cons, List.length_cons, List.drop_succ_cons]
      exact ih
    · by_cases heq : f x = z
      · have hno : t.filter (fun a => decide (f a < z)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro y hy; have := h1 y hy; simp; omega
        have hzz : ¬ z < z := lt_irrefl z
        simp only [List.filter_cons, hlt, heq, hzz, decide_true, decide_false, if_true, if_false, Bool.false_eq_true,
          List.map_cons, hno, List.length_nil, List.drop_zero, List.length_cons]
        rw [List.take_succ_cons]
        have ih' := ih
        rw [hno] at ih'
        simp only [List.length_nil, List.drop_zero] at ih'
        rw [ih']
      · have hgt : z < f x := by omega
        have hno : t.filter (fun a => decide (f a = z)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro y hy; have := h1 y hy; simp; omega
        have hno2 : t.filter (fun a => decide (f a < z)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro y hy; have := h1 y hy; simp; omega
        simp [List.filter_cons, hlt, heq, hno]

theorem h2q3ngk_seg_slice {μ : ℕ → ℤ} {a : ℕ} {l : List ℤ} (h : Seg μ a l) (c cnt : ℕ) :
    Seg μ (a+c) ((l.drop c).take cnt) := by
  intro i hi
  simp only [List.length_take, List.length_drop] at hi
  have := h (c+i) (by omega)
  rw [show a+c+i = a+(c+i) by ring, this]
  simp [List.getElem_take, List.getElem_drop]

theorem h2q3ngk_pair_le {a b a' b' : ℤ} (h : ([a, b] : List ℤ) ≤ [a', b']) (ha : a = a') : b ≤ b' := by
  subst ha
  by_contra hc
  have hlt : b' < b := not_le.mp hc
  have : ([a, b'] : List ℤ) < [a, b] := by
    rw [List.cons_lt_cons_iff]; right; refine ⟨rfl, ?_⟩
    rw [List.cons_lt_cons_iff]; left; exact hlt
  exact absurd h (not_le.mpr this)

section

variable {n w : ℕ} (ie : Fin n → List (List ℤ))

/-- The pairs of the sorted items, sorted. -/
def h2q3ngkSp : List (List ℤ) :=
  h2Q3NSorted ((h2Q3NSorted (h2q3ngkItems ie)).map (h2Q3NPair w (h2q3ngkItems ie)))

theorem h2q3ngkSp_len2 (p : List ℤ) (hp : p ∈ h2q3ngkSp (w := w) ie) : p.length = 2 := by
  unfold h2q3ngkSp h2Q3NSorted at hp
  rw [(List.perm_insertionSort _ _).mem_iff] at hp
  simp only [List.mem_map] at hp
  obtain ⟨row, -, rfl⟩ := hp
  simp [h2Q3NPair]

theorem h2q3ngk_Rl_facts (hl : ∀ z, ∀ e ∈ ie z, e.length = w) (hnd : ∀ z, (ie z).Nodup)
    (z : Fin n) :
    (h2Q3NRl (h2q3ngkSp (w := w) ie) z.val).Nodup ∧
    (h2Q3NRl (h2q3ngkSp (w := w) ie) z.val).Pairwise (fun a b => a < b) ∧
    (∀ v ∈ h2Q3NRl (h2q3ngkSp (w := w) ie) z.val, ∃ e ∈ ie z,
      v = ((h2Q3NDist w (h2q3ngkItems ie)).idxOf e : ℤ)) ∧
    (∀ e ∈ ie z, ((h2Q3NDist w (h2q3ngkItems ie)).idxOf e : ℤ) ∈
      h2Q3NRl (h2q3ngkSp (w := w) ie) z.val) ∧
    (h2Q3NRl (h2q3ngkSp (w := w) ie) z.val).length = (ie z).length := by
  have hp := h2q3ngk_Rl_perm ie hl z
  have hnd' : ((ie z).map fun e => ((h2Q3NDist w (h2q3ngkItems ie)).idxOf e : ℤ)).Nodup := by
    refine List.Nodup.map_on ?_ (hnd z)
    intro e he e' he' h
    exact h2q3ngk_idx_inj ie hl z e e' he he' (by exact_mod_cast h)
  have hN : (h2Q3NRl (h2q3ngkSp (w := w) ie) z.val).Nodup := hp.nodup_iff.mpr hnd'
  have hsort : (h2q3ngkSp (w := w) ie).Pairwise (fun a b => a ≤ b) := List.pairwise_insertionSort _ _
  have hle : (h2Q3NRl (h2q3ngkSp (w := w) ie) z.val).Pairwise (fun a b => a ≤ b) := by
    unfold h2Q3NRl
    rw [List.pairwise_map]
    have := hsort.sublist (List.filter_sublist (p := fun pr : List ℤ => decide (pr.getD 0 0 = (z.val : ℤ))))
    refine this.imp_of_mem ?_
    intro a b ha hb hab
    have ha' := List.mem_filter.mp ha
    have hb' := List.mem_filter.mp hb
    have l1 := h2q3ngkSp_len2 ie a ha'.1
    have l2 := h2q3ngkSp_len2 ie b hb'.1
    obtain ⟨a0, a1, rfl⟩ : ∃ a0 a1, a = [a0, a1] := by
      match a, l1 with | [a0, a1], _ => exact ⟨a0, a1, rfl⟩
    obtain ⟨b0, b1, rfl⟩ : ∃ b0 b1, b = [b0, b1] := by
      match b, l2 with | [b0, b1], _ => exact ⟨b0, b1, rfl⟩
    have e1 := of_decide_eq_true ha'.2
    have e2 := of_decide_eq_true hb'.2
    simp only [List.getD_cons_zero] at e1 e2
    simpa using h2q3ngk_pair_le hab (e1.trans e2.symm)
  refine ⟨hN, ?_, ?_, ?_, hp.length_eq.trans (by simp)⟩
  · exact (List.Pairwise.and hle hN).imp fun h => lt_of_le_of_ne h.1 h.2
  · intro v hv
    have := hp.mem_iff.mp hv
    simp only [List.mem_map] at this
    obtain ⟨e, he, rfl⟩ := this
    exact ⟨e, he, rfl⟩
  · intro e he
    exact hp.mem_iff.mpr (by simp; exact ⟨e, he, rfl⟩)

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
# H2 / Q3, samples P7b (`unitRun`): the program and the invariants

Registers: `0 u, 1 o, 2 n, 3 L, 4 NP = |cat j|, 5 W = 5^n, 6 W2 = W·W, 7 wi, 8 s`,
`9 cur` (the end of the outputs so far), `10 p, 11 accP, 12 len, 13 i, 15` (results).
Layout in `[o, o+CellsU)`: the base table `[o, o+2NP)`, the outputs from `o+2NP` (each at most
`W+W2` words), the word table at `wi = o+2NP+NP·(W+W2)`, the workspace at `s = wi+W·(L+3)`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

section Code

variable (A : H2Q3SAddr)

/-- One copied word: `out[cur+i] := acc[len-1-i]`. -/
def h2q3s7Copy : Stmt := .store (v 9 +' v 13) (M (v 11 +' ((v 12 -' v 13) -' k 1)))

/-- One prefix `p`. -/
def h2q3s7Prefix : Stmt :=
  .call A.sets [v 0, v 7, v 10, v 8] 15 ;;
  .call A.greedy [v 0, v 7, v 10, v 8] 15 ;;
  .call A.complete [v 0, v 7, v 10, v 8] 15 ;;
  .set 11 (M (v 8 +' k 12)) ;; .set 12 (M (v 8 +' k 13)) ;;
  Stmt.for 13 (v 12) h2q3s7Copy ;;
  .store (v 1 +' (k 2 *' v 10)) (v 9) ;; .store ((v 1 +' (k 2 *' v 10)) +' k 1) (v 12) ;;
  .set 9 (v 9 +' v 12)

/-- The procedure `unitRun(u, o)`. -/
def h2q3s7Body : Stmt :=
  .set 2 (M (v 0)) ;; .set 3 (M (v 0 +' k 2)) ;; .set 4 (M (v 0 +' k 5)) ;;
  .set 5 (k 1) ;; Stmt.for 29 (v 2) (.set 5 (v 5 *' k 5)) ;;
  .set 6 (v 5 *' v 5) ;;
  .set 7 ((v 1 +' (k 2 *' v 4)) +' (v 4 *' (v 5 +' v 6))) ;;
  .set 8 (v 7 +' (v 5 *' (v 3 +' k 3))) ;;
  .call A.wiTab [v 0, v 7] 15 ;;
  .set 9 (v 1 +' (k 2 *' v 4)) ;;
  Stmt.for 10 (v 4) (h2q3s7Prefix A) ;;
  .set 0 (v 9)

end Code

/-- The unit, its context and the output base. -/
structure H2q3s7E where
  U : UnitSpec
  Ac : UnitAct U
  ρ : Fin (U.L+1) → ℕ
  u : ℕ
  top : ℕ
  o : ℕ

namespace H2q3s7E

variable (E : H2q3s7E)

abbrev NP : ℕ := (E.U.catalog E.Ac.j).length
def W : ℕ := 5^E.U.n
def W2 : ℕ := E.W*E.W
def wi : ℕ := E.o+2*E.NP+E.NP*(E.W+E.W2)
def s : ℕ := E.wi+E.W*(E.U.L+3)

/-- The constant registers `0 … 8`. -/
def vals : List ℕ := [E.u, E.o, E.U.n, E.U.L, E.NP, E.W, E.W2, E.wi, E.s]

def Regs (loc : ℕ → ℤ) : Prop := ∀ y, y < 9 → loc y = ((E.vals.getD y 0 : ℕ) : ℤ)

theorem Regs.get {E : H2q3s7E} {loc : ℕ → ℤ} (h : E.Regs loc) (y : ℕ) (hy : y < 9) {w : ℕ}
    (hw : E.vals.getD y 0 = w) : loc y = (w : ℤ) := by rw [h y hy, hw]


abbrev smp (p : E.Ac.Pre) : List (Word E.U.n) := E.Ac.smpFix E.ρ p

def sl (q : ℕ) : ℕ := if h : q < E.NP then (E.smp ⟨q, h⟩).length else 0

def off (p : ℕ) : ℕ := ∑ q ∈ Finset.range p, E.sl q

abbrev cur (p : ℕ) : ℕ := E.o+2*E.NP+E.off p

theorem sl_eq (q : ℕ) (hq : q < E.NP) : E.sl q = (E.smp ⟨q, hq⟩).length := by
  unfold sl; rw [dif_pos hq]

theorem sl_le (q : ℕ) : E.sl q ≤ E.W+E.W2 := by
  unfold sl; split_ifs
  · exact h2q3s7_smpFix_length _ _ _
  · omega

theorem off_succ (p : ℕ) : E.off (p+1) = E.off p+E.sl p := Finset.sum_range_succ _ _

theorem off_le (p : ℕ) : E.off p ≤ p*(E.W+E.W2) := by
  induction p with
  | zero => simp [off]
  | succ p ih => rw [off_succ, Nat.succ_mul]; have := E.sl_le p; omega

theorem NP_le : E.NP ≤ h2Q3SCatS E.U :=
  Finset.single_le_sum (f := fun t => (E.U.catalog t).length) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le E.Ac.hj))

theorem W_pos : 1 ≤ E.W := Nat.one_le_pow _ _ (by norm_num)

theorem Ws_eq : h2Q3SWsCells E.U.n = 16+16*E.W2 := by
  unfold h2Q3SWsCells; show 16+16*25^E.U.n = 16+16*(5^E.U.n*5^E.U.n); rw [← mul_pow]; norm_num

/-- The workspace ends inside the unit-run cells. -/
theorem layout : E.s+h2Q3SWsCells E.U.n ≤ E.o+h2Q3SCellsU E.U := by
  rw [Ws_eq]
  show E.o+2*E.NP+E.NP*(E.W+E.W2)+E.W*(E.U.L+3)+(16+16*E.W2) ≤ E.o+h2Q3SCellsU E.U
  unfold h2Q3SCellsU
  have hN := E.NP_le
  have hW := E.W_pos
  have hWW : E.W ≤ E.W2 := Nat.le_mul_of_pos_left _ hW
  have e : 25^E.U.n = E.W2 := by
    show 25^E.U.n = 5^E.U.n*5^E.U.n; rw [← mul_pow]; norm_num
  rw [e]
  set C := h2Q3SCatS E.U
  have hX : E.W+E.W2 ≤ (E.U.L+4)*(16*E.W2) := by nlinarith
  have hA : E.NP*(E.W+E.W2) ≤ C*(E.U.L+4)*(16*E.W2) :=
    (Nat.mul_le_mul hN hX).trans (le_of_eq (by ring))
  have hB : 2*E.NP ≤ C*(E.U.L+4)*64 := by nlinarith
  have hW3 := Nat.mul_le_mul_right (E.U.L+3) hWW
  have hD : E.W*(E.U.L+3)+16*E.W2 ≤ 2*(E.U.L+4)*(16*E.W2) := by nlinarith
  have h3 : (C+2)*(E.U.L+4)*(64+16*E.W2) =
      C*(E.U.L+4)*64+C*(E.U.L+4)*(16*E.W2)+2*(E.U.L+4)*64+2*(E.U.L+4)*(16*E.W2) := by ring
  rw [h3]
  omega

/-- The outputs of the prefixes below `p`. -/
def Outs (μ : ℕ → ℤ) (r : Set ℤ) (p : ℕ) : Prop :=
  ∀ q (hq : q < E.NP), q < p →
    Seg μ (E.o+2*q) [((E.cur q : ℕ) : ℤ), ((E.smp ⟨q, hq⟩).length : ℤ)] ∧
    Seg μ (E.cur q) ((E.smp ⟨q, hq⟩).map h2Q3SC) ∧
    oracleLightDenseSpan r (E.cur q) (E.smp ⟨q, hq⟩).length ∧ oracleLightDenseSpan r (E.o+2*q) 2

/-- Below `o` and above the unit-run cells the memory is `μ0`. -/
def Fix (μ0 μ : ℕ → ℤ) : Prop := ∀ z, (z < E.o ∨ E.o+h2Q3SCellsU E.U ≤ z) → μ z = μ0 z

/-- The invariant before prefix `p`. -/
def PInv (μ0 : ℕ → ℤ) (r0 : Set ℤ) (p : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  E.Regs σ.loc ∧ σ.loc 9 = (E.cur p : ℤ) ∧ E.Fix μ0 σ.mem ∧ r0 ⊆ r ∧
    H2Q3SWiAt E.U E.Ac σ.mem r E.wi ∧ E.Outs σ.mem r p

/-- The static facts and the callees. -/
structure Env (c4 c5 c6 : ℕ) (lim : Limits) (P : Program) (A : H2Q3SAddr) (d : ℕ) (μ0 : ℕ → ℤ)
    (r0 : Set ℤ) : Prop where
  std : Std lim
  dep : d+4 ≤ lim.depth
  word : ((h2Q3SUnitWord E.U.n E.U.L : ℕ) : ℤ) ≤ lim.word
  ctx : H2Q3SCtxAt E.U E.Ac E.ρ μ0 r0 E.u E.top
  bnd : H2Q3SBnd E.U E.Ac E.ρ
  top : E.top ≤ E.o
  space : E.o+h2Q3SCellsU E.U ≤ lim.space
  sets : H2Q3SSetsSpec c4 A P
  greedy : H2Q3SGreedySpec c5 A P
  complete : H2Q3SCompleteSpec c6 A P

end H2q3s7E

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P7b: the reversed copy of the accepted array
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier
namespace H2q3s5

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- `out[cur+i] := acc[len-1-i]` for `i < len`: the reversed array lands in order. -/
theorem h2q3s7_copy_loop {σ : State} {r : Set ℤ} {cur accP : ℕ} {l : List ℤ} (hS : Std lim)
    (h9 : σ.loc 9 = (cur : ℤ)) (h11 : σ.loc 11 = (accP : ℤ)) (h12 : σ.loc 12 = (l.length : ℤ))
    (hseg : Seg σ.mem accP l.reverse) (hspan : oracleLightDenseSpan r accP l.length)
    (hdis : cur+l.length ≤ accP) (hsp : accP+l.length ≤ lim.space) :
    IEnds lim P d (Stmt.for 13 (v 12) h2q3s7Copy) σ r (20*l.length+6) fun σ' r' =>
      (∀ y, y ≠ 13 → σ'.loc y = σ.loc y) ∧
      (∀ z, (z < cur ∨ cur+l.length ≤ z) → σ'.mem z = σ.mem z) ∧ Seg σ'.mem cur l ∧
      r ⊆ r' ∧ oracleLightDenseSpan r' cur l.length := by
  have hw := hS.space_le
  refine IEnds.for (fun i σ' r' => (∀ y, y ≠ 13 → σ'.loc y = σ.loc y) ∧
      (∀ z, (z < cur ∨ cur+i ≤ z) → σ'.mem z = σ.mem z) ∧
      (∀ t (ht : t < i) (htl : t < l.length), σ'.mem (cur+t) = l[t]) ∧ r ⊆ r' ∧
      oracleLightDenseSpan r' cur i) l.length 12
    ⟨fun y hy => by simp [Function.update_apply, hy], fun z _ => rfl, fun t ht => absurd ht (by omega),
      le_rfl, fun i h1 h2 => absurd h2 (by push_cast; omega)⟩ ?_ ?_ ?_ (by push_cast; omega)
    (by simp only [Expr.cost]; omega)
  · rintro i σ' r' hi h13 ⟨yo, mo, mi, hr, hsp'⟩
    have hmem : σ'.mem (accP+(l.length-i-1)) = l[i] := by
      rw [mo _ (Or.inr (by omega)), hseg (l.length-i-1) (by simp; omega), List.getElem_reverse]
      congr 1; omega
    unfold h2q3s7Copy
    refine IEnds.storeL (b := cur+i) (IPR.addN (IPR.var (by rw [yo 9 (by decide)]; exact h9))
      (IPR.var h13) (by push_cast; omega))
      (IPR.load (z := accP+(l.length-i-1)) (w := l[i]) (IPR.addN
        (IPR.var (by rw [yo 11 (by decide)]; exact h11))
        (IPR.subN (IPR.subN (IPR.var (by rw [yo 12 (by decide)]; exact h12)) (IPR.var h13)
          (by omega) (by push_cast; omega)) (IPR.const (n := 1) (by push_cast; omega)) (by omega)
          (by push_cast; omega)) (by push_cast; omega)) (by omega) hmem
        (hr (H2q3s5E.span_get hspan (by omega) (by omega))))
      (by omega) (by simp only [Expr.cost]; omega) fun σ'' s1 s2 s3 =>
        ⟨by rw [s1]; exact h13, fun y hy => ?_, fun z hz => ?_, fun t ht htl => ?_,
          hr.trans (Set.subset_insert _ _), fun t h1 h2 => ?_⟩
    · simp only [Function.update_apply, hy, if_false]; rw [s1, yo y hy]
    · rw [s3 z (by omega)]; exact mo z (by omega)
    · by_cases hti : t = i
      · subst hti; exact s2
      · rw [s3 _ (by omega)]; exact mi t (by omega) htl
    · by_cases hti : t = (i : ℤ)
      · subst hti; push_cast; exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (hsp' t h1 (by push_cast at h2 ⊢; omega))
  · rintro σ' r' - ⟨yo, mo, mi, hr, hsp'⟩
    exact ⟨yo, mo, fun t ht => mi t ht ht, hr, hsp'⟩
  · rintro j σ' r' - - ⟨yo, -⟩
    exact IPR.var (by rw [yo 12 (by decide)]; exact h12)

end

end H2q3s5
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P7b: one prefix (`sets`, `greedy`, `complete`, the reversed copy)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

theorem h2q3s7_wi_trans {U : UnitSpec} {Ac : UnitAct U} {μ μ' : ℕ → ℤ} {r r' : Set ℤ} {wi : ℕ}
    (h : H2Q3SWiAt U Ac μ r wi) (hμ : ∀ z, wi ≤ z → z < wi+5^U.n*(U.L+3) → μ' z = μ z)
    (hr : r ⊆ r') : H2Q3SWiAt U Ac μ' r' wi := by
  intro q
  obtain ⟨h1, h2⟩ := h q
  have hq := h2q3s5_code_lt q
  have hlen : (h2Q3SWiWords U Ac q).length = U.L+3 := by simp [h2Q3SWiWords]
  refine ⟨h2q3s5_seg_trans h1 fun i hi => hμ _ (by omega) ?_, h2q3s5_span_mono h2 hr⟩
  rw [hlen] at hi
  have : (h2Q3WordCode q+1)*(U.L+3) ≤ 5^U.n*(U.L+3) := Nat.mul_le_mul_right _ hq
  nlinarith

namespace H2q3s7E

variable (E : H2q3s7E)

/-- The clock of one prefix. -/
def tP (c4 c5 c6 : ℕ) : ℕ :=
  c4*((E.U.n+1)*(E.U.L+2)*125^E.U.n)+c5*((E.U.n+1)^2*(E.U.L+2)*625^E.U.n)+
    c6*((E.U.n+1)*(E.U.L+2)*125^E.U.n)+20*(E.W+E.W2)+100

theorem off_mono {q p : ℕ} (h : q ≤ p) : E.off q ≤ E.off p :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

theorem cur_succ_le (p : ℕ) (hp : p < E.NP) : E.cur p+E.sl p ≤ E.wi := by
  have h1 := E.off_le p
  have h2 := E.sl_le p
  have h3 : (p+1)*(E.W+E.W2) ≤ E.NP*(E.W+E.W2) := Nat.mul_le_mul_right _ hp
  rw [Nat.succ_mul] at h3
  show E.o+2*E.NP+E.off p+E.sl p ≤ E.o+2*E.NP+E.NP*(E.W+E.W2)
  omega

end H2q3s7E

namespace H2q3s5

variable {lim : Limits} {P : Program} {d : ℕ} {A : H2Q3SAddr} {E : H2q3s7E}

/-- One prefix. -/
theorem h2q3s7_prefix_round {c4 c5 c6 : ℕ} {μ0 : ℕ → ℤ} {r0 : Set ℤ}
    (hE : E.Env c4 c5 c6 lim P A d μ0 r0) {p : ℕ} (hp : p < E.NP) {σ : State} {r : Set ℤ}
    (h10 : σ.loc 10 = p) (hI : E.PInv μ0 r0 p σ r) :
    IEnds lim P d (h2q3s7Prefix A) σ r (E.tP c4 c5 c6) fun σ' r' =>
      σ'.loc 10 = p ∧ E.PInv μ0 r0 (p+1) σ' r' := by
  obtain ⟨hR, h9, hF, hr0, hWi, hO⟩ := hI
  have hS := hE.std
  have hw := hS.const_le
  have hsp := hS.space_le
  have hlay := E.layout
  have hspace := hE.space
  have htop := hE.top
  have hWd := hE.word
  have hcs := E.cur_succ_le p hp
  have hWs := E.Ws_eq
  have hU : H2Q3SUnitLim E.U lim (d+1) 3 := ⟨hS, by have := hE.dep; omega, hWd⟩
  have hdep : d < lim.depth := by have := hE.dep; omega
  set pp : E.Ac.Pre := ⟨p, hp⟩ with hpp
  have r0' : σ.loc 0 = (E.u : ℤ) := hR.get 0 (by decide) rfl
  have r1' : σ.loc 1 = (E.o : ℤ) := hR.get 1 (by decide) rfl
  have r7' : σ.loc 7 = (E.wi : ℤ) := hR.get 7 (by decide) rfl
  have r8' : σ.loc 8 = (E.s : ℤ) := hR.get 8 (by decide) rfl
  have hC : H2Q3SCtxAt E.U E.Ac E.ρ σ.mem r E.u E.top :=
    h2q3s5_ctx_trans hE.ctx (fun z hz => hF z (Or.inl (by omega))) hr0
  have hwiS : E.wi+5^E.U.n*(E.U.L+3) ≤ E.s := le_rfl
  have hsS : E.s+h2Q3SWsCells E.U.n ≤ lim.space := by omega
  have hwi_def : E.wi = E.o+2*E.NP+E.NP*(E.W+E.W2) := rfl
  have hs_def : E.s = E.wi+E.W*(E.U.L+3) := rfl
  have htop' : E.top ≤ E.wi := by omega
  have hsl := E.sl_le p
  have hsle := E.sl_eq p hp
  unfold h2q3s7Prefix H2q3s7E.tP
  -- sets
  refine IEnds.callI (hE.sets lim (d+1) E.U E.Ac E.ρ σ.mem r E.u E.top E.wi E.s pp hU hC hE.bnd hWi
      htop' hwiS hsS)
    (.cons (IPR.var r0') (.cons (IPR.var r7') (.cons (IPR.var h10) (.cons (IPR.var r8') .nil))))
    hdep (by simp only [List.map_cons, List.map_nil, Expr.cost, List.sum_cons, List.sum_nil]; omega) ?_
  rintro ret1 μ1 r1 ⟨so1, hr1, hws1⟩ σ1 a1 o1 m1
  have hC1 := h2q3s5_ctx_trans hC (fun z hz => so1 z (Or.inl (by omega))) hr1
  have hWi1 := h2q3s5_wi_trans hWi (fun z hz => so1 z (Or.inl hz)) hr1
  -- greedy
  refine IEnds.callI (by rw [m1]; exact (hE.greedy lim (d+1) E.U E.Ac E.ρ μ1 r1 E.u E.top E.wi E.s pp hU
      hC1 hE.bnd hWi1 htop' hwiS hsS hws1))
    (.cons (IPR.var (by rw [o1 0 (by decide)]; exact r0'))
      (.cons (IPR.var (by rw [o1 7 (by decide)]; exact r7'))
      (.cons (IPR.var (by rw [o1 10 (by decide)]; exact h10))
      (.cons (IPR.var (by rw [o1 8 (by decide)]; exact r8')) .nil))))
    hdep (by simp only [List.map_cons, List.map_nil, Expr.cost, List.sum_cons, List.sum_nil]; omega) ?_
  rintro ret2 μ2 r2 ⟨so2, hr2, hws2⟩ σ2 a2 o2 m2
  have hC2 := h2q3s5_ctx_trans hC1 (fun z hz => so2 z (Or.inl (by omega))) hr2
  have hWi2 := h2q3s5_wi_trans hWi1 (fun z hz => so2 z (Or.inl hz)) hr2
  have hRl := h2q3s7_runFix_length (E.Ac.rateK E.ρ) (fixBits E.U) (E.Ac.coverList E.ρ pp)
    (E.Ac.capList E.ρ pp) [] (E.Ac.cands E.ρ pp)
  simp only [List.length_nil, zero_add] at hRl
  -- complete
  refine IEnds.callI (by rw [m2]; exact (hE.complete lim (d+1) E.U E.Ac E.ρ μ2 r2 E.u E.top E.wi E.s pp
      _ hU hC2 hE.bnd hWi2 htop' hwiS hsS hRl hws2))
    (.cons (IPR.var (by rw [o2 0 (by decide), o1 0 (by decide)]; exact r0'))
      (.cons (IPR.var (by rw [o2 7 (by decide), o1 7 (by decide)]; exact r7'))
      (.cons (IPR.var (by rw [o2 10 (by decide), o1 10 (by decide)]; exact h10))
      (.cons (IPR.var (by rw [o2 8 (by decide), o1 8 (by decide)]; exact r8')) .nil))))
    hdep (by simp only [List.map_cons, List.map_nil, Expr.cost, List.sum_cons, List.sum_nil]; omega) ?_
  rintro ret3 μ3 r3 ⟨so3, hr3, accP, ha12, ha13, hsp14, hseg, hin⟩ σ3 a3 o3 m3
  have o13 : ∀ y, y ≠ 15 → σ3.loc y = σ.loc y := fun y hy => by
    rw [o3 y hy, o2 y hy, o1 y hy]
  have hμ3 : ∀ z, (z < E.s ∨ E.s+h2Q3SWsCells E.U.n ≤ z) → σ3.mem z = σ.mem z := fun z hz => by
    rw [m3, so3 z hz, so2 z hz, so1 z hz]
  have hr03 : r ⊆ r3 := (hr1.trans hr2).trans hr3
  -- accP, len
  have hlacc : (Greedy.complete (E.Ac.coverList E.ρ pp) (E.Ac.cands E.ρ pp)
      (Greedy.runFix (E.Ac.rateK E.ρ) (fixBits E.U) (E.Ac.coverList E.ρ pp) (E.Ac.capList E.ρ pp) []
        (E.Ac.cands E.ρ pp))).reverse.length = E.sl p := by
    rw [List.length_reverse, hsle]; rfl
  refine IEnds.setI (IPR.load (z := E.s+12) (w := (accP : ℤ)) (IPR.addN
      (IPR.var (by rw [o13 8 (by decide)]; exact r8')) (IPR.const (n := 12) (by push_cast; omega))
      (by push_cast; omega)) (by omega) (by rw [m3]; exact ha12)
      (H2q3s5E.span_get (l := 14) hsp14 (by omega) (by omega)))
    (by simp only [List.map_cons, List.map_nil, Expr.cost, List.sum_cons, List.sum_nil]; omega) fun σ4 a4 o4 m4 => ?_
  refine IEnds.setI (IPR.load (z := E.s+13) (w := ((E.sl p : ℕ) : ℤ)) (IPR.addN
      (IPR.var (by rw [o4 8 (by decide), o13 8 (by decide)]; exact r8'))
      (IPR.const (n := 13) (by push_cast; omega)) (by push_cast; omega)) (by omega)
      (by rw [m4, m3, ha13, hlacc]) (H2q3s5E.span_get (l := 14) hsp14 (by omega) (by omega)))
    (by simp only [List.map_cons, List.map_nil, Expr.cost, List.sum_cons, List.sum_nil]; omega) fun σ5 a5 o5 m5 => ?_
  -- the copy
  have hin2 := hin.2.1
  have hin1 := hin.1
  have hlenl : ((E.smp pp).map h2Q3SC).length = E.sl p := by rw [List.length_map, hsle]
  rw [hlacc] at hin2
  refine IEnds.thenI (20*((E.smp pp).map h2Q3SC).length+6) (h2q3s7_copy_loop hS
      (by rw [o5 9 (by decide), o4 9 (by decide), o13 9 (by decide)]; exact h9)
      (by rw [o5 11 (by decide)]; exact a4) (by rw [a5, hlenl])
      (by rw [m5, m4, m3, ← List.map_reverse]; exact hseg)
      (by have := hin.2.2; rw [hlacc] at this; rw [hlenl]; exact h2q3s5_span_mono this le_rfl)
      (by rw [hlenl]; omega) (by rw [hlenl]; omega))
    (by simp only [List.map_cons, List.map_nil, Expr.cost, List.sum_cons, List.sum_nil]; rw [hlenl]; omega) ?_
  rintro σ6 r6 ⟨y6, mo6, seg6, hr6, sp6⟩
  rw [hlenl] at mo6 sp6
  have l6 : ∀ y, y ≠ 11 → y ≠ 12 → y ≠ 13 → y ≠ 15 → σ6.loc y = σ.loc y := fun y h1 h2 h3 h4 => by
    rw [y6 y h3, o5 y h2, o4 y h1, o13 y h4]
  have q1 : σ6.loc 1 = (E.o : ℤ) := by
    rw [l6 1 (by decide) (by decide) (by decide) (by decide)]; exact r1'
  have q10 : σ6.loc 10 = (p : ℤ) := by
    rw [l6 10 (by decide) (by decide) (by decide) (by decide)]; exact h10
  have q9 : σ6.loc 9 = (E.cur p : ℤ) := by
    rw [l6 9 (by decide) (by decide) (by decide) (by decide)]; exact h9
  have q12 : σ6.loc 12 = (E.sl p : ℤ) := by rw [y6 12 (by decide), a5]
  -- the base entry
  refine IEnds.storeI (b := E.o+2*p) (IPR.addN (IPR.var q1)
      (IPR.mulN (IPR.const (n := 2) (by push_cast; omega)) (IPR.var q10) (by push_cast; omega))
      (by push_cast; omega))
      (IPR.var q9) (by omega) (by simp only [List.map_cons, List.map_nil, Expr.cost, List.sum_cons, List.sum_nil]; omega) fun σ7 s71 s72 s73 => ?_
  have q1' : σ7.loc 1 = (E.o : ℤ) := by rw [s71]; exact q1
  have q10' : σ7.loc 10 = (p : ℤ) := by rw [s71]; exact q10
  have q12' : σ7.loc 12 = (E.sl p : ℤ) := by rw [s71]; exact q12
  refine IEnds.storeI (b := E.o+2*p+1) (IPR.addN (IPR.addN (IPR.var q1')
      (IPR.mulN (IPR.const (n := 2) (by push_cast; omega)) (IPR.var q10')
        (by push_cast; omega)) (by push_cast; omega)) (IPR.const (n := 1) (by push_cast; omega))
        (by push_cast; omega))
      (IPR.var q12') (by omega) (by simp only [List.map_cons, List.map_nil, Expr.cost, List.sum_cons, List.sum_nil]; omega)
      fun σ8 s81 s82 s83 => ?_
  have q9'' : σ8.loc 9 = (E.cur p : ℤ) := by rw [s81, s71]; exact q9
  have q12'' : σ8.loc 12 = (E.sl p : ℤ) := by rw [s81]; exact q12'
  have hcw : E.cur p + E.sl p ≤ lim.space := by
    have : E.wi ≤ E.s := Nat.le_add_right _ _
    omega
  refine IEnds.setL (IPR.addN (IPR.var q9'') (IPR.var q12'')
      (by have h' : ((E.cur p + E.sl p : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hcw
          push_cast at h' ⊢; omega))
      (by simp only [List.map_cons, List.map_nil, Expr.cost, List.sum_cons, List.sum_nil]; omega) fun σf f1 f2 f3 => ?_
  have lf : ∀ y, y ≠ 9 → y ≠ 11 → y ≠ 12 → y ≠ 13 → y ≠ 15 → σf.loc y = σ.loc y :=
    fun y h0 h1 h2 h3 h4 => by rw [f2 y h0, s81, s71, l6 y h1 h2 h3 h4]
  have hμf : ∀ z, z ≠ E.o+2*p → z ≠ E.o+2*p+1 → σf.mem z = σ6.mem z := fun z h1 h2 => by
    rw [f3, s83 z h2, s73 z h1]
  have hμ6 : ∀ z, (z < E.cur p ∨ E.cur p+E.sl p ≤ z) → σ6.mem z = σ3.mem z := fun z hz => by
    rw [mo6 z hz, m5, m4]
  have hcur : E.o+2*E.NP ≤ E.cur p := by show E.o+2*E.NP ≤ E.o+2*E.NP+E.off p; omega
  refine ⟨by rw [lf 10 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h10,
    fun y hy => by rw [lf y (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hR y hy,
    by rw [f1]; push_cast [E.off_succ]; omega, fun z hz => ?_,
    hr0.trans (hr03.trans (hr6.trans ((Set.subset_insert _ _).trans (Set.subset_insert _ _)))),
    h2q3s7_wi_trans hWi (fun z h1 h2 => ?_) (hr03.trans (hr6.trans
      ((Set.subset_insert _ _).trans (Set.subset_insert _ _)))), fun q hq hqp => ?_⟩
  · rw [hμf z (by omega) (by omega), hμ6 z (by omega), hμ3 z (by omega)]; exact hF z hz
  · rw [hμf z (by omega) (by omega), hμ6 z (by omega), hμ3 z (Or.inl (by omega))]
  · have hrf : r ⊆ insert ((E.o+2*p+1 : ℕ) : ℤ) (insert ((E.o+2*p : ℕ) : ℤ) r6) := hr03.trans (hr6.trans ((Set.subset_insert _ _).trans (Set.subset_insert _ _)))
    have hslq := E.sl_eq q hq
    have hcq : E.o+2*E.NP ≤ E.cur q := by show E.o+2*E.NP ≤ E.o+2*E.NP+E.off q; omega
    rcases Nat.lt_succ_iff_lt_or_eq.mp hqp with hlt | heq
    · obtain ⟨b1, b2, b3, b4⟩ := hO q hq hlt
      have hoff : E.cur q + E.sl q ≤ E.cur p := by
        have := E.off_mono (show q+1 ≤ p by omega)
        rw [E.off_succ] at this
        show E.o+2*E.NP+E.off q+E.sl q ≤ E.o+2*E.NP+E.off p; omega
      have hfr : ∀ z, z < E.cur p → z ≠ E.o+2*p → z ≠ E.o+2*p+1 → σf.mem z = σ.mem z :=
        fun z h1 h2 h3 => by rw [hμf z h2 h3, hμ6 z (Or.inl h1), hμ3 z (Or.inl (by omega))]
      refine ⟨fun i hi => ?_, fun i hi => ?_, h2q3s5_span_mono b3 hrf, h2q3s5_span_mono b4 hrf⟩
      · simp only [List.length_cons, List.length_nil] at hi
        rw [hfr _ (by omega) (by omega) (by omega)]; exact b1 i (by simpa using hi)
      · rw [List.length_map] at hi
        rw [hfr _ (by omega) (by omega) (by omega)]; exact b2 i (by simpa using hi)
    · subst heq
      refine ⟨fun i hi => ?_, fun i hi => ?_, ?_, ?_⟩
      · simp only [List.length_cons, List.length_nil] at hi
        interval_cases i
        · simp only [List.getElem_cons_zero, add_zero]; rw [f3, s83 _ (by omega)]; exact s72
        · simp only [List.getElem_cons_succ, List.getElem_cons_zero]; rw [f3, s82, hslq]
      · rw [hμf _ (by omega) (by omega)]; exact seg6 i hi
      · rw [← hslq]; exact h2q3s5_span_mono sp6 ((Set.subset_insert _ _).trans (Set.subset_insert _ _))
      · intro t h1 h2
        rcases (show t = 0 ∨ t = 1 by omega) with h | h <;> subst h <;> simp

end H2q3s5

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P7b: the loop over the prefixes
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

namespace H2q3s7E

theorem PInv_upd {E : H2q3s7E} {μ0 : ℕ → ℤ} {r0 : Set ℤ} {p : ℕ} {σ : State} {r : Set ℤ}
    (h : E.PInv μ0 r0 p σ r) (z : ℤ) :
    E.PInv μ0 r0 p { σ with loc := Function.update σ.loc 10 z } r := by
  obtain ⟨hR, h9, hF, hr0, hWi, hO⟩ := h
  exact ⟨fun y hy => by rw [H2q3s5.upd_lt y (by omega)]; exact hR y hy,
    by rw [H2q3s5.upd_lt 9 (by decide)]; exact h9, hF, hr0, hWi, hO⟩

end H2q3s7E

namespace H2q3s5

variable {lim : Limits} {P : Program} {d : ℕ} {A : H2Q3SAddr} {E : H2q3s7E}

/-- All prefixes. -/
theorem h2q3s7_prefix_loop {c4 c5 c6 : ℕ} {μ0 : ℕ → ℤ} {r0 : Set ℤ}
    (hE : E.Env c4 c5 c6 lim P A d μ0 r0) {σ : State} {r : Set ℤ} (hI : E.PInv μ0 r0 0 σ r) :
    IEnds lim P d (Stmt.for 10 (v 4) (h2q3s7Prefix A)) σ r (E.NP*(E.tP c4 c5 c6+8)+6)
      fun σ' r' => E.PInv μ0 r0 E.NP σ' r' := by
  have hS := hE.std
  have hsp := hS.space_le
  have hlay := E.layout
  have hspace := hE.space
  have hNP : E.NP ≤ E.wi := by
    have : E.wi = E.o+2*E.NP+E.NP*(E.W+E.W2) := rfl
    omega
  have hws : E.wi ≤ E.s := Nat.le_add_right _ _
  refine IEnds.for (fun j σ' r' => E.PInv μ0 r0 j σ' r') E.NP (E.tP c4 c5 c6)
    (H2q3s7E.PInv_upd hI 0) ?_ ?_ ?_ ?_ (le_of_eq (by simp only [Expr.cost]; ring))
  · intro j σ' r' hj h10 hI'
    exact (h2q3s7_prefix_round hE hj h10 hI').mono le_rfl
      fun σ'' r'' ⟨a, b⟩ => ⟨a, H2q3s7E.PInv_upd b _⟩
  · rintro σ' r' - h
    exact h
  · rintro j σ' r' - - ⟨hR', -⟩
    exact IPR.var (hR'.get 4 (by decide) rfl)
  · have : E.NP ≤ lim.space := by
      have h1 : E.s+h2Q3SWsCells E.U.n ≤ lim.space := le_trans hlay hspace
      omega
    exact le_trans (Nat.cast_le.mpr this) hsp

end H2q3s5

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P7b: the procedure body
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

namespace H2q3s7E

variable (E : H2q3s7E)

/-- The clock of the body. -/
def tB (c2 c4 c5 c6 : ℕ) : ℕ :=
  12*E.U.n+c2*(5^E.U.n*((E.U.catalog E.U.L).length+(E.U.catalog E.Ac.j).length+1)*(E.U.n+1)*(E.U.L+2))+
    E.NP*(E.tP c4 c5 c6+8)+200


end H2q3s7E

namespace H2q3s5

variable {lim : Limits} {P : Program} {d : ℕ} {A : H2Q3SAddr} {E : H2q3s7E}

theorem h2q3s7_body {c2 c4 c5 c6 : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    (hWiS : H2Q3SWiSpec c2 A P) (hE : E.Env c4 c5 c6 lim P A d μ r) :
    IEnds lim P d (h2q3s7Body A) ⟨frame [(E.u : ℤ),(E.o : ℤ)], μ⟩ r (E.tB c2 c4 c5 c6)
      fun σ' r' => σ'.loc 0 = (E.cur E.NP : ℤ) ∧ E.Fix μ σ'.mem ∧ r ⊆ r' ∧
        E.Outs σ'.mem r' E.NP := by
  have hS := hE.std
  have hw := hS.const_le
  have hsp := hS.space_le
  have hlay := E.layout
  have hspace := hE.space
  have htop := hE.top
  have hWd := hE.word
  have hWs := E.Ws_eq
  have hW1 := E.W_pos
  have hwi_def : E.wi = E.o+2*E.NP+E.NP*(E.W+E.W2) := rfl
  have hs_def : E.s = E.wi+E.W*(E.U.L+3) := rfl
  have hW2 : E.W2 = E.W*E.W := rfl
  have hWW : E.W ≤ E.W*(E.U.L+3) := Nat.le_mul_of_pos_right _ (by omega)
  have hLW : E.U.L+3 ≤ E.W*(E.U.L+3) := Nat.le_mul_of_pos_left _ hW1
  have hnW : E.U.n < E.W := Nat.lt_pow_self (by norm_num)
  have hsS : E.s+16+16*E.W2 ≤ lim.space := by omega
  have cw : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (Nat.cast_le.mpr hx) hsp
  have hdep : d < lim.depth := by have := hE.dep; omega
  -- the context words
  obtain ⟨catJ, catL, sU, iU, -⟩ := id hE.ctx
  have hcw : 11 ≤ h2Q3SCtxW E.U.L := by unfold h2Q3SCtxW; omega
  have hlen := h2q3s5_ctxWords_length E.U E.Ac E.ρ catJ catL (E.Ac.rateK E.ρ) (E.Ac.tK E.ρ)
    (E.Ac.tR E.ρ)
  have g0 := sU 0 (by rw [hlen]; omega)
  have g2 := sU 2 (by rw [hlen]; omega)
  have g5 := sU 5 (by rw [hlen]; omega)
  simp only [h2Q3SCtxWords, List.append_assoc, List.cons_append, List.getElem_cons_succ,
    List.getElem_cons_zero, add_zero] at g0 g2 g5
  have huT : E.u+h2Q3SCtxW E.U.L ≤ E.top := iU.2.1
  have hul : ∀ i, i < 11 → ((E.u+i : ℕ) : ℤ) ∈ r := fun i hi =>
    H2q3s5E.span_get iU.2.2 (by omega) (by omega)
  have l0 : (⟨frame [(E.u : ℤ),(E.o : ℤ)], μ⟩ : State).loc 0 = (E.u : ℤ) := rfl
  have l1 : (⟨frame [(E.u : ℤ),(E.o : ℤ)], μ⟩ : State).loc 1 = (E.o : ℤ) := rfl
  unfold h2q3s7Body H2q3s7E.tB
  -- n, L, NP
  refine IEnds.setI (IPR.load (z := E.u) (IPR.var l0) (by omega) g0 (by simpa using hul 0 (by omega)))
    (by simp only [Expr.cost]; omega) fun σ1 a1 o1 m1 => ?_
  have b0 : σ1.loc 0 = (E.u : ℤ) := by rw [o1 0 (by decide)]; rfl
  have b1 : σ1.loc 1 = (E.o : ℤ) := by rw [o1 1 (by decide)]; rfl
  refine IEnds.setI (IPR.load (z := E.u+2) (w := (E.U.L : ℤ)) (IPR.addN (IPR.var b0) (IPR.const (n := 2)
      (by push_cast; omega)) (by push_cast; omega)) (by omega) (by rw [m1]; exact g2) (hul 2 (by omega)))
    (by simp only [Expr.cost]; omega) fun σ2 a2 o2 m2 => ?_
  refine IEnds.setI (IPR.load (z := E.u+5) (w := (E.NP : ℤ)) (IPR.addN (IPR.var (by rw [o2 0 (by decide)]; exact b0))
      (IPR.const (n := 5) (by push_cast; omega)) (by push_cast; omega)) (by omega)
      (by rw [m2, m1]; exact g5) (hul 5 (by omega)))
    (by simp only [Expr.cost]; omega) fun σ3 a3 o3 m3 => ?_
  have c0 : σ3.loc 0 = (E.u : ℤ) := by rw [o3 0 (by decide), o2 0 (by decide)]; exact b0
  have c1 : σ3.loc 1 = (E.o : ℤ) := by rw [o3 1 (by decide), o2 1 (by decide)]; exact b1
  have c2' : σ3.loc 2 = (E.U.n : ℤ) := by rw [o3 2 (by decide), o2 2 (by decide)]; exact a1
  have c3 : σ3.loc 3 = (E.U.L : ℤ) := by rw [o3 3 (by decide)]; exact a2
  have c4' : σ3.loc 4 = (E.NP : ℤ) := a3
  have cm : σ3.mem = μ := by rw [m3, m2, m1]
  -- W = 5^n
  have hnS : E.U.n ≤ lim.space := by omega
  refine IEnds.setI (z := ((1 : ℕ) : ℤ)) (IPR.const (by push_cast; omega))
    (by simp only [Expr.cost]; omega) fun σ4 a4 o4 m4 => ?_
  refine IEnds.thenI (12*E.U.n+6) (mul_loop (x := 5) (h := 2) (by decide) (by decide) (by decide)
      (by rw [o4 2 (by decide)]; exact c2') a4 (by norm_num)
      (by rw [one_mul]; exact le_trans (Nat.cast_le.mpr (show E.W ≤ lim.space by omega)) hsp)
      (by push_cast; omega) (le_trans (Nat.cast_le.mpr hnS) hsp))
    (by simp only [Expr.cost]; omega) ?_
  rintro σ5 r5 ⟨a5, o5, m5, hr5⟩
  subst r5
  have e5 : σ5.loc 5 = (E.W : ℤ) := by rw [a5, one_mul]; rfl
  have o45 : ∀ y, y ≠ 5 → y ≠ 29 → σ5.loc y = σ3.loc y := fun y h1 h2 => by
    rw [o5 y h1 h2, o4 y h1]
  have d0 : σ5.loc 0 = (E.u : ℤ) := by rw [o45 0 (by decide) (by decide)]; exact c0
  have d1 : σ5.loc 1 = (E.o : ℤ) := by rw [o45 1 (by decide) (by decide)]; exact c1
  have d3 : σ5.loc 3 = (E.U.L : ℤ) := by rw [o45 3 (by decide) (by decide)]; exact c3
  have d4 : σ5.loc 4 = (E.NP : ℤ) := by rw [o45 4 (by decide) (by decide)]; exact c4'
  have dm : σ5.mem = μ := by rw [m5, m4, cm]
  -- W2, wi, s
  refine IEnds.setI (IPR.mulN (IPR.var e5) (IPR.var e5)
      (cw _ (by rw [← hW2]; omega)))
    (by simp only [Expr.cost]; omega) fun σ6 a6 o6 m6 => ?_
  have e6 : σ6.loc 6 = (E.W2 : ℤ) := a6
  have e65 : σ6.loc 5 = (E.W : ℤ) := by rw [o6 5 (by decide)]; exact e5
  have hNPW : E.NP*(E.W+E.W2) ≤ E.wi := by omega
  have hWW2 : E.W ≤ E.W2 := by rw [hW2]; exact Nat.le_mul_of_pos_left _ hW1
  refine IEnds.setI (IPR.addN (IPR.addN (IPR.var (by rw [o6 1 (by decide)]; exact d1))
      (IPR.mulN (IPR.const (n := 2) (cw _ (by omega))) (IPR.var (by rw [o6 4 (by decide)]; exact d4))
        (cw _ (by omega))) (cw _ (by omega)))
      (IPR.mulN (IPR.var (by rw [o6 4 (by decide)]; exact d4)) (IPR.addN (IPR.var e65) (IPR.var e6)
        (cw _ (by omega))) (cw _ (by omega))) (cw _ (by omega)))
    (by simp only [Expr.cost]; omega) fun σ7 a7 o7 m7 => ?_
  have e7 : σ7.loc 7 = (E.wi : ℤ) := a7
  refine IEnds.setI (IPR.addN (IPR.var e7) (IPR.mulN (IPR.var (by rw [o7 5 (by decide)]; exact e65))
      (IPR.addN (IPR.var (by rw [o7 3 (by decide), o6 3 (by decide)]; exact d3))
        (IPR.const (n := 3) (cw _ (by omega))) (cw _ (by omega))) (cw _ (by omega)))
      (cw _ (by omega)))
    (by simp only [Expr.cost]; omega) fun σ8 a8 o8 m8 => ?_
  have e8 : σ8.loc 8 = (E.s : ℤ) := a8
  have o58 : ∀ y, y ≠ 6 → y ≠ 7 → y ≠ 8 → σ8.loc y = σ5.loc y := fun y h6 h7 h8 => by
    rw [o8 y h8, o7 y h7, o6 y h6]
  have f0 : σ8.loc 0 = (E.u : ℤ) := by rw [o58 0 (by decide) (by decide) (by decide)]; exact d0
  have f7 : σ8.loc 7 = (E.wi : ℤ) := by rw [o8 7 (by decide)]; exact e7
  have fm : σ8.mem = μ := by rw [m8, m7, m6, dm]
  -- the word table
  have hU : H2Q3SUnitLim E.U lim (d+1) 3 := ⟨hS, by have := hE.dep; omega, hWd⟩
  refine IEnds.callI (by rw [fm]; exact (hWiS lim (d+1) E.U E.Ac E.ρ μ r E.u E.top E.wi hU hE.ctx hE.bnd
      (by omega) (by show E.wi+E.W*(E.U.L+3) ≤ lim.space; omega)))
    (.cons (IPR.var f0) (.cons (IPR.var f7) .nil)) hdep
    (by simp only [List.map_cons, List.map_nil, Expr.cost, List.sum_cons, List.sum_nil]; omega) ?_
  rintro ret9 μ9 r9 ⟨so9, hr9, hWi9⟩ σ9 a9 o9 m9
  have o89 : ∀ y, y ≠ 15 → σ9.loc y = σ8.loc y := o9
  refine IEnds.setI (IPR.addN (IPR.var (by rw [o89 1 (by decide), o58 1 (by decide) (by decide) (by decide)]; exact d1))
      (IPR.mulN (IPR.const (n := 2) (cw _ (by omega)))
        (IPR.var (by rw [o89 4 (by decide), o58 4 (by decide) (by decide) (by decide)]; exact d4))
        (cw _ (by omega))) (cw _ (by omega)))
    (by simp only [List.map_cons, List.map_nil, Expr.cost, List.sum_cons, List.sum_nil]; omega)
    fun σ10 a10 o10 m10 => ?_
  have hI : E.PInv μ r 0 σ10 r9 := by
    refine ⟨fun y hy => ?_, by rw [a10]; congr 1, fun z hz => ?_, hr9, by rw [m10, m9]; exact hWi9,
      fun q _ hq => absurd hq (Nat.not_lt_zero _)⟩
    · have ne9 : y ≠ 9 := by omega
      rw [o10 y ne9]
      interval_cases y
      · rw [o89 0 (by decide)]; exact f0
      · rw [o89 1 (by decide), o58 1 (by decide) (by decide) (by decide)]; exact d1
      · rw [o89 2 (by decide), o58 2 (by decide) (by decide) (by decide),
          o45 2 (by decide) (by decide)]; exact c2'
      · rw [o89 3 (by decide), o58 3 (by decide) (by decide) (by decide)]; exact d3
      · rw [o89 4 (by decide), o58 4 (by decide) (by decide) (by decide)]; exact d4
      · rw [o89 5 (by decide), o8 5 (by decide), o7 5 (by decide)]; exact e65
      · rw [o89 6 (by decide), o8 6 (by decide), o7 6 (by decide)]; exact e6
      · rw [o89 7 (by decide)]; exact f7
      · rw [o89 8 (by decide)]; exact e8
    · have hzo : Outside E.wi (5^E.U.n*(E.U.L+3)) z := by
        have e : 5^E.U.n*(E.U.L+3) = E.W*(E.U.L+3) := rfl
        unfold Outside; rw [e]; omega
      rw [m10, m9, so9 z hzo]
  -- the prefixes
  refine IEnds.thenI (E.NP*(E.tP c4 c5 c6+8)+6) (h2q3s7_prefix_loop hE hI)
    (by simp only [List.map_cons, List.map_nil, Expr.cost, List.sum_cons, List.sum_nil]; omega) ?_
  rintro σ11 r11 ⟨hR11, h911, hF11, hr11, -, hO11⟩
  refine IEnds.setL (IPR.var h911) (by simp only [List.map_cons, List.map_nil, Expr.cost, List.sum_cons, List.sum_nil]; omega) fun σ12 a12 o12 m12 => ?_
  exact ⟨a12, by rw [m12]; exact hF11, hr11, by rw [m12]; exact hO11⟩

end H2q3s5

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P7b: the clock bound (pure arithmetic)
-/

namespace APSPResearch
namespace Frontier

theorem h2q3s7_b_total (c2 c4 c5 c6 n L C NPj NPl a : ℕ) (ha : 1 ≤ a) (hj : NPj ≤ C)
    (hl : NPl ≤ C) :
    12*n+c2*(a*(NPl+NPj+1)*(n+1)*(L+2))+
      NPj*(c4*((n+1)*(L+2)*a^3)+c5*((n+1)^2*(L+2)*a^4)+c6*((n+1)*(L+2)*a^3)+20*(a+a*a)+100+8)+
      200 ≤ (2*c2+c4+c5+c6+400)*((C+1)*(n+1)^2*(L+2)*a^4) := by
  set N := n+1 with hN
  set M := L+2 with hM
  set Z := (C+1)*N^2*M*a^4 with hZ
  have hN1 : 1 ≤ N := by omega
  have hM1 : 1 ≤ M := by omega
  have ha3 : a ≤ a^3 := by
    calc a = a^1 := (pow_one a).symm
      _ ≤ a^3 := Nat.pow_le_pow_right ha (by norm_num)
  have ha34 : a^3 ≤ a^4 := Nat.pow_le_pow_right ha (by norm_num)
  have haa : a*a ≤ a^4 := by
    calc a*a = a^2 := (sq a).symm
      _ ≤ a^4 := Nat.pow_le_pow_right ha (by norm_num)
  have hNN : N ≤ N^2 := by nlinarith
  have hN2 : 1 ≤ N^2 := le_trans hN1 hNN
  have ha4 : 1 ≤ a^4 := Nat.one_le_pow _ _ (by omega)
  have hZ1 : N^2*M*a^4 ≤ Z := by
    rw [hZ, mul_assoc, mul_assoc, mul_assoc]; nlinarith
  have hNMa : 1 ≤ N^2*M*a^4 := by
    have := Nat.mul_le_mul (Nat.mul_le_mul hN2 hM1) ha4
    simpa using this
  have h1 : 12*n+200 ≤ 212*Z := by
    have : n+1 ≤ Z := by
      calc n+1 = N := rfl
        _ ≤ N^2 := hNN
        _ ≤ N^2*M*a^4 := by
          have := Nat.mul_le_mul (Nat.mul_le_mul_left (N^2) hM1) ha4
          simpa using this
        _ ≤ Z := hZ1
    omega
  have h2 : a*(NPl+NPj+1)*N*M ≤ 2*Z := by
    have e1 : NPl+NPj+1 ≤ 2*(C+1) := by omega
    calc a*(NPl+NPj+1)*N*M ≤ a^4*(2*(C+1))*N^2*M := by gcongr; exact le_trans ha3 ha34
      _ = 2*Z := by rw [hZ]; ring
  have h3 : NPj*(N*M*a^3) ≤ Z := by
    calc NPj*(N*M*a^3) ≤ (C+1)*(N^2*M*a^4) := by gcongr; omega
      _ = Z := by rw [hZ]; ring
  have h4 : NPj*(N^2*M*a^4) ≤ Z := by
    calc NPj*(N^2*M*a^4) ≤ (C+1)*(N^2*M*a^4) := by gcongr; omega
      _ = Z := by rw [hZ]; ring
  have h5 : NPj*(20*(a+a*a)+108) ≤ 148*Z := by
    have e : 20*(a+a*a)+108 ≤ 148*a^4 := by nlinarith
    calc NPj*(20*(a+a*a)+108) ≤ (C+1)*(148*a^4) := by gcongr; omega
      _ ≤ (C+1)*(148*(N^2*M*a^4)) := by
          gcongr
          have := Nat.mul_le_mul_right (a^4) (Nat.mul_le_mul hN2 hM1)
          simpa using this
      _ = 148*((C+1)*N^2*M*a^4) := by ring
  have e : 12*n+c2*(a*(NPl+NPj+1)*N*M)+
      NPj*(c4*(N*M*a^3)+c5*(N^2*M*a^4)+c6*(N*M*a^3)+20*(a+a*a)+100+8)+200 =
      (12*n+200)+c2*(a*(NPl+NPj+1)*N*M)+c4*(NPj*(N*M*a^3))+c5*(NPj*(N^2*M*a^4))+
        c6*(NPj*(N*M*a^3))+NPj*(20*(a+a*a)+108) := by ring
  rw [e]
  have k2 := Nat.mul_le_mul_left c2 h2
  have k3 := Nat.mul_le_mul_left c4 h3
  have k4 := Nat.mul_le_mul_left c5 h4
  have k6 := Nat.mul_le_mul_left c6 h3
  have e2 : (2*c2+c4+c5+c6+400)*Z = c2*(2*Z)+c4*Z+c5*Z+c6*Z+400*Z := by ring
  rw [e2]
  omega

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P7b (`unitRun`): the part
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

namespace H2q3s7E

variable (E : H2q3s7E)

theorem catL_le : (E.U.catalog E.U.L).length ≤ h2Q3SCatS E.U :=
  Finset.single_le_sum (f := fun t => (E.U.catalog t).length) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr (Nat.lt_succ_self _))

theorem tB_le (c2 c4 c5 c6 : ℕ) :
    E.tB c2 c4 c5 c6 ≤ (2*c2+c4+c5+c6+400)*h2Q3SUW E.U := by
  have h := h2q3s7_b_total c2 c4 c5 c6 E.U.n E.U.L (h2Q3SCatS E.U) E.NP
    (E.U.catalog E.U.L).length (5^E.U.n) (Nat.one_le_pow _ _ (by norm_num)) E.NP_le E.catL_le
  have e3 : (125:ℕ)^E.U.n = (5^E.U.n)^3 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have e4 : (625:ℕ)^E.U.n = (5^E.U.n)^4 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  unfold tB tP h2Q3SUW
  rw [e3, e4]
  exact h

theorem cur_mono {q p : ℕ} (h : q ≤ p) : E.cur q ≤ E.cur p := by
  have := E.off_mono h
  show E.o+2*E.NP+E.off q ≤ E.o+2*E.NP+E.off p; omega

theorem cur_NP_le : E.cur E.NP ≤ E.wi := by
  have := E.off_le E.NP
  show E.o+2*E.NP+E.off E.NP ≤ E.o+2*E.NP+E.NP*(E.W+E.W2); omega

end H2q3s7E

namespace H2q3s5

/-- The output facts from the body's postcondition. -/
theorem h2q3s7_out {E : H2q3s7E} {μ : ℕ → ℤ} {r : Set ℤ} {σ' : State} {r' : Set ℤ}
    (h0 : σ'.loc 0 = (E.cur E.NP : ℤ)) (hF : E.Fix μ σ'.mem) (hr : r ⊆ r')
    (hO : E.Outs σ'.mem r' E.NP) :
    ∃ o' : ℕ, σ'.loc 0 = (o' : ℤ) ∧ o' ≤ E.o+h2Q3SCellsU E.U ∧
      SameOutside μ σ'.mem E.o (h2Q3SCellsU E.U) ∧ r ⊆ r' ∧
      H2Q3SOutAt E.Ac (E.Ac.smpFix E.ρ) σ'.mem r' E.o o' := by
  have hlay := E.layout
  have hcN := E.cur_NP_le
  have hws : E.wi ≤ E.s := Nat.le_add_right _ _
  have hWs := E.Ws_eq
  have hc0 : E.o+2*E.NP ≤ E.cur 0 := by show E.o+2*E.NP ≤ E.o+2*E.NP+E.off 0; omega
  have hcm := E.cur_mono (Nat.zero_le E.NP)
  have hNPe : (E.U.catalog E.Ac.j).length = E.NP := rfl
  refine ⟨E.cur E.NP, h0, by omega, fun z hz => hF z hz, hr, ⟨by omega, ?_, fun p => ?_⟩⟩
  · intro t h1 h2
    have hq : t.toNat/2 < E.NP := by omega
    have := (hO (t.toNat/2) hq hq).2.2.2 (t - 2*((t.toNat/2 : ℕ) : ℤ)) (by omega) (by omega)
    convert this using 1
    push_cast; ring
  · obtain ⟨b1, b2, b3, b4⟩ := hO p.val p.isLt p.isLt
    have hsl := E.sl_eq p.val p.isLt
    have hsucc : E.cur p.val+E.sl p.val ≤ E.cur E.NP := by
      have := E.cur_mono (show p.val+1 ≤ E.NP from p.isLt)
      have e := E.off_succ p.val
      show E.o+2*E.NP+E.off p.val+E.sl p.val ≤ E.o+2*E.NP+E.off E.NP
      change E.o+2*E.NP+E.off (p.val+1) ≤ E.o+2*E.NP+E.off E.NP at this
      omega
    have hcp := E.cur_mono (Nat.zero_le p.val)
    exact ⟨E.cur p.val, b1, b2, by omega, by rw [← hsl]; omega, b3⟩

/-- The specification from the callee specifications. -/
theorem h2q3s7_spec {c2 c4 c5 c6 : ℕ} {A : H2Q3SAddr} {P : Program}
    (hP0 : P[A.unitRun]? = some (h2q3s7Body A)) (hWiS : H2Q3SWiSpec c2 A P)
    (hSets : H2Q3SSetsSpec c4 A P) (hGr : H2Q3SGreedySpec c5 A P)
    (hCo : H2Q3SCompleteSpec c6 A P) :
    H2Q3SUnitRunSpec (2*c2+c4+c5+c6+400) A P := by
  intro lim d U Ac ρ μ r u top o hU hC hBnd htop hsp
  have hE : H2q3s7E.Env ⟨U, Ac, ρ, u, top, o⟩ c4 c5 c6 lim P A d μ r :=
    { std := hU.1, dep := hU.2.1, word := hU.2.2, ctx := hC, bnd := hBnd, top := htop,
      space := hsp, sets := hSets, greedy := hGr, complete := hCo }
  exact ⟨_, hP0, ((h2q3s7_body hWiS hE).mono (H2q3s7E.tB_le _ c2 c4 c5 c6)
    fun σ' r' ⟨h0, hF, hr, hO⟩ => h2q3s7_out h0 hF hr hO)⟩

end H2q3s5

/-- The part: the unit-run body. -/
def h2q3s7Part (c2 c4 c5 c6 : ℕ) : H2Q3SPart 1 (fun A _ => A.unitRun)
    (fun A P => H2Q3SWiSpec c2 A P ∧ H2Q3SSetsSpec c4 A P ∧ H2Q3SGreedySpec c5 A P ∧
      H2Q3SCompleteSpec c6 A P) (H2Q3SUnitRunSpec (2*c2+c4+c5+c6+400)) where
  lib := fun A => [h2q3s7Body A]
  len := 1
  hlen := fun _ => rfl
  ent := fun _ => 0
  spec := by
    intro A P base hown hinst ⟨hWiS, hSets, hGr, hCo⟩
    have hA : A.unitRun = base := by simpa using hown 0
    have hP0 : P[A.unitRun]? = some (h2q3s7Body A) := by
      rw [hA]; simpa using hinst 0 (by simp)
    exact H2q3s5.h2q3s7_spec hP0 hWiS hSets hGr hCo

/-- (P7b, M) One unit: word table, prefixes, outputs. -/
theorem h2Q3S_p7b_unitRun_done : stub_pi% @h2Q3S_p7b_unitRun.stmt :=
  fun c2 c4 c5 c6 => ⟨2*c2+c4+c5+c6+400, ⟨h2q3s7Part c2 c4 c5 c6⟩⟩

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P7a: the menu table compiled from the certificate

`menu(a, i, mode, t, L)` returns, for the menu action `(a, i)`: `min depth L` (`mode = 0`), or
the clipped numerator `num.toNat` (`mode = 1`) / denominator (`mode = 2`) of owner rate `t`
(rate `0 = 0/1` past the end). The table is a chain of zero tests with decrements, and the depth is
unrolled in unary, so the only constants are `0`, `1` and the owner numerators and denominators
(below `h2Q3SOwnW`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

/-- `if x = 0 then body l[0] else x -= 1; if x = 0 then body l[1] … else dflt`. -/
def h2q3s7aChain {α : Type} (x : ℕ) (body : α → Stmt) (dflt : Stmt) : List α → Stmt
  | [] => dflt
  | a :: l => .ite (.eq (v x) (k 0)) (body a) (.set x (v x -' k 1) ;; h2q3s7aChain x body dflt l)

/-- `D` unary steps of `if 0 < r4 then (r0 += 1; r4 -= 1)`. -/
def h2q3s7aMinU : ℕ → Stmt
  | 0 => .skip
  | D+1 => .ite ((k 0) <' (v 4)) (.set 0 (v 0 +' k 1) ;; .set 4 (v 4 -' k 1)) .skip ;; h2q3s7aMinU D

/-- One action. -/
def h2q3s7aAct (act : PriceTreeReplay.Action) : Stmt :=
  .ite (.eq (v 2) (k 0)) (.set 0 (k 0) ;; h2q3s7aMinU act.depth)
    (.ite (.eq (v 2) (k 1))
      (h2q3s7aChain 3 (fun u : ℚ => .set 0 (k u.num.toNat)) (.set 0 (k 0)) act.owners)
      (h2q3s7aChain 3 (fun u : ℚ => .set 0 (k u.den)) (.set 0 (k 1)) act.owners))

/-- The menu procedure. -/
def h2q3s7aMenuBody (menu : List (List PriceTreeReplay.Action)) : Stmt :=
  h2q3s7aChain 0 (fun acts => h2q3s7aChain 1 h2q3s7aAct .skip acts) .skip menu

/-- The value of a query. -/
def h2q3s7aMenuVal (act : PriceTreeReplay.Action) (mode t L : ℕ) : ℕ :=
  if mode = 0 then min act.depth L
  else if mode = 1 then (act.owners.getD t 0).num.toNat else (act.owners.getD t 0).den

namespace H2q3s5

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3s7a_chain_ends {α : Type} {x : ℕ} {body : α → Stmt} {dflt : Stmt} (hS : Std lim)
    (l : List α) : ∀ {σ : State} {r : Set ℤ} {j : ℕ} {T : ℕ} {Q : State → Set ℤ → Prop},
    σ.loc x = (j : ℤ) → (j : ℤ) ≤ lim.word →
    (∀ h : j < l.length, ∀ σ' : State, (∀ y, y ≠ x → σ'.loc y = σ.loc y) → σ'.mem = σ.mem →
      IEnds lim P d (body l[j]) σ' r T Q) →
    (l.length ≤ j → ∀ σ' : State, (∀ y, y ≠ x → σ'.loc y = σ.loc y) → σ'.mem = σ.mem →
      IEnds lim P d dflt σ' r T Q) →
    IEnds lim P d (h2q3s7aChain x body dflt l) σ r (T+l.length*20) Q := by
  have hw := hS.const_le
  induction l with
  | nil =>
    intro σ r j T Q _ _ _ hout
    simpa [h2q3s7aChain] using hout (by simp) σ (fun _ _ => rfl) rfl
  | cons a l ih =>
    intro σ r j T Q hx hjw hin hout
    simp only [h2q3s7aChain]
    refine IEnds.iteL (ICR.eq (IPR.var hx) (IPR.const (n := 0) (by push_cast; omega)))
      (fun h => ?_) (fun h => ?_) (by simp only [Cond.cost, Expr.cost, List.length_cons]; omega)
    · have hj : j = 0 := by exact_mod_cast h
      subst hj
      exact (hin (by simp) σ (fun _ _ => rfl) rfl).mono
        (by simp only [Cond.cost, Expr.cost, List.length_cons]; omega) (fun _ _ h => h)
    · obtain ⟨j', rfl⟩ : ∃ j', j = j'+1 := ⟨j-1, by
        have : j ≠ 0 := fun e => h (by rw [e])
        omega⟩
      refine IEnds.setI (IPR.subN (IPR.var hx) (IPR.const (n := 1) (by push_cast; omega))
        (by omega) hjw) (by simp only [Expr.cost, Cond.cost, List.length_cons]; omega) fun σ1 a1 o1 m1 => ?_
      have a1' : σ1.loc x = (j' : ℤ) := by rw [a1]; simp
      refine (ih (T := T) (Q := Q) a1' (le_trans (by push_cast; omega) hjw) (fun h' σ' o' m' => ?_)
        (fun h' σ' o' m' => ?_)).mono
        (by simp only [Cond.cost, Expr.cost, List.length_cons]; omega) (fun _ _ h => h)
      · have := hin (by simp; omega) σ' (fun y hy => by rw [o' y hy, o1 y hy]) (by rw [m', m1])
        simpa using this
      · exact hout (by simp; omega) σ' (fun y hy => by rw [o' y hy, o1 y hy]) (by rw [m', m1])

theorem h2q3s7a_minU_ends (hS : Std lim) : ∀ (D : ℕ) {σ : State} {r : Set ℤ} {a b : ℕ},
    σ.loc 0 = (a : ℤ) → σ.loc 4 = (b : ℤ) → ((a+b : ℕ) : ℤ) ≤ lim.word →
    IEnds lim P d (h2q3s7aMinU D) σ r (D*14+1) fun σ' r' =>
      σ'.loc 0 = ((a+min D b : ℕ) : ℤ) ∧ σ'.mem = σ.mem ∧ r' = r
  | 0, σ, r, a, b, h0, _, _ => IEnds.skip ⟨by simp [h0], rfl, rfl⟩
  | D+1, σ, r, a, b, h0, h4, hw => by
    have hc := hS.const_le
    simp only [h2q3s7aMinU]
    refine IEnds.iteI 9 (ICR.lt (IPR.const (n := 0) (by push_cast; omega)) (IPR.var h4))
      (Q₁ := fun σ' r' => ∃ a' b' : ℕ, σ'.loc 0 = (a' : ℤ) ∧ σ'.loc 4 = (b' : ℤ) ∧
        a'+min D b' = a+min (D+1) b ∧ a'+b' = a+b ∧ σ'.mem = σ.mem ∧ r' = r)
      (fun h => ?_) (fun h => IEnds.skip ⟨a, b, h0, h4, ?_, rfl, rfl, rfl⟩)
      (by simp only [Cond.cost, Expr.cost]; omega) ?_
    · have hb : 1 ≤ b := by exact_mod_cast h
      refine IEnds.setI (IPR.addN (IPR.var h0) (IPR.const (n := 1) (by push_cast; omega))
        (le_trans (by push_cast; omega) hw)) (by simp only [Expr.cost, Cond.cost, List.length_cons]; omega) fun σ1 a1 o1 m1 => ?_
      refine IEnds.setL (IPR.subN (IPR.var (by rw [o1 4 (by decide)]; exact h4))
        (IPR.const (n := 1) (by push_cast; omega)) hb (le_trans (by push_cast; omega) hw))
        (by simp only [Expr.cost, Cond.cost, List.length_cons]; omega) fun σ2 a2 o2 m2 => ?_
      have q0 : σ2.loc 0 = ((a+1 : ℕ) : ℤ) := by rw [o2 0 (by decide), a1]
      exact ⟨a+1, b-1, q0, a2, by omega, by omega, by rw [m2, m1], rfl⟩
    · have hb : b = 0 := by
        have : ¬ (0 : ℤ) < b := h
        omega
      subst hb; simp
    · rintro σ1 r1 ⟨a', b', h0', h4', e1, e2, m1, hr⟩
      subst hr
      refine (h2q3s7a_minU_ends hS D h0' h4' (by rw [e2]; exact hw)).mono
        (by simp only [Cond.cost, Expr.cost]; omega) ?_
      rintro σ2 r2 ⟨a2, m2, hr2⟩
      exact ⟨by rw [a2, e1], by rw [m2, m1], hr2⟩

theorem h2q3s7a_act_ends {act : PriceTreeReplay.Action} {B : ℕ} {σ : State} {r : Set ℤ}
    {mode t L : ℕ} (hS : Std lim) (hB : (B : ℤ) ≤ lim.word) (hL : (L : ℤ) ≤ lim.word)
    (htw : (t : ℤ) ≤ lim.word) (hnd : ∀ u ∈ act.owners, u.num.toNat ≤ B ∧ u.den ≤ B)
    (h2 : σ.loc 2 = (mode : ℤ)) (h3 : σ.loc 3 = (t : ℤ)) (h4 : σ.loc 4 = (L : ℤ)) (hm : mode ≤ 2) :
    IEnds lim P d (h2q3s7aAct act) σ r (20*act.owners.length+14*act.depth+60) fun σ' r' =>
      σ'.loc 0 = (h2q3s7aMenuVal act mode t L : ℤ) ∧ σ'.mem = σ.mem ∧ r' = r := by
  have hw := hS.const_le
  have cB : ∀ x : ℕ, x ≤ B → (x : ℤ) ≤ lim.word := fun x hx => le_trans (by exact_mod_cast hx) hB
  have c100 : ∀ x : ℕ, x ≤ 100 → (x : ℤ) ≤ lim.word := fun x hx => le_trans (by exact_mod_cast hx) hw
  unfold h2q3s7aAct
  refine IEnds.iteL (ICR.eq (IPR.var h2) (IPR.const (c100 0 (by norm_num)))) (fun h => ?_) (fun h => ?_)
    (by simp only [Cond.cost, Expr.cost]; omega)
  · have hm0 : mode = 0 := by exact_mod_cast h
    refine IEnds.setI (IPR.const (c100 0 (by norm_num))) (by simp only [Expr.cost, Cond.cost, List.length_cons]; omega)
      fun σ1 a1 o1 m1 => ?_
    refine (h2q3s7a_minU_ends hS act.depth (a := 0) (b := L) a1 (by rw [o1 4 (by decide)]; exact h4)
      (by simpa using hL)).mono (by simp only [Cond.cost, Expr.cost]; omega) ?_
    rintro σ2 r2 ⟨a2, m2, hr2⟩
    exact ⟨by rw [a2]; simp [h2q3s7aMenuVal, hm0], by rw [m2, m1], hr2⟩
  have hm0 : mode ≠ 0 := fun e => h (by rw [e])
  refine IEnds.iteL (ICR.eq (IPR.var h2) (IPR.const (c100 1 (by norm_num)))) (fun h' => ?_) (fun h' => ?_)
    (by simp only [Cond.cost, Expr.cost]; omega)
  · have hm1 : mode = 1 := by exact_mod_cast h'
    refine (h2q3s7a_chain_ends (T := 30) hS act.owners h3 htw (fun hl σ' _ m' => ?_)
      (fun hl σ' _ m' => ?_)).mono
      (by simp only [Cond.cost, Expr.cost]; omega) (fun _ _ h => h)
    · refine IEnds.setL (IPR.const (cB _ (hnd _ (List.getElem_mem _)).1)) (by simp only [Expr.cost, Cond.cost, List.length_cons]; omega)
        fun σ'' a1 _ m1 => ⟨?_, by rw [m1, m'], rfl⟩
      rw [a1]; simp [h2q3s7aMenuVal, hm1, hl]
    · refine IEnds.setL (IPR.const (c100 0 (by norm_num))) (by simp only [Expr.cost, Cond.cost, List.length_cons]; omega)
        fun σ'' a1 _ m1 => ⟨?_, by rw [m1, m'], rfl⟩
      rw [a1]; simp [h2q3s7aMenuVal, hm1, List.getElem?_eq_none hl]
  · have hm2 : mode = 2 := by
      have : mode ≠ 1 := fun e => h' (by rw [e])
      omega
    refine (h2q3s7a_chain_ends (T := 30) hS act.owners h3 htw (fun hl σ' _ m' => ?_)
      (fun hl σ' _ m' => ?_)).mono
      (by simp only [Cond.cost, Expr.cost]; omega) (fun _ _ h => h)
    · refine IEnds.setL (IPR.const (cB _ (hnd _ (List.getElem_mem _)).2)) (by simp only [Expr.cost, Cond.cost, List.length_cons]; omega)
        fun σ'' a1 _ m1 => ⟨?_, by rw [m1, m'], rfl⟩
      rw [a1]; simp [h2q3s7aMenuVal, hm2, hl]
    · refine IEnds.setL (IPR.const (c100 1 (by norm_num))) (by simp only [Expr.cost, Cond.cost, List.length_cons]; omega)
        fun σ'' a1 _ m1 => ⟨?_, by rw [m1, m'], rfl⟩
      rw [a1]; simp [h2q3s7aMenuVal, hm2, List.getElem?_eq_none hl]

/-- The menu procedure on its frame. `B` bounds the numerators and denominators (a word), `S` the
table sizes and depths (a constant of the certificate). -/
theorem h2q3s7a_menu_ends {menu : List (List PriceTreeReplay.Action)} {B S : ℕ} {μ : ℕ → ℤ}
    {r : Set ℤ} {a i mode t L : ℕ} (hS : Std lim) (hB : (B : ℤ) ≤ lim.word)
    (hM : menu.length ≤ S) (hA : ∀ acts ∈ menu, acts.length ≤ S)
    (hact : ∀ acts ∈ menu, ∀ act ∈ acts, act.depth ≤ S ∧ act.owners.length ≤ S)
    (hnd : ∀ acts ∈ menu, ∀ act ∈ acts, ∀ u ∈ act.owners, u.num.toNat ≤ B ∧ u.den ≤ B)
    (ha : a < menu.length) (hi : i < menu[a].length) (hm : mode ≤ 2)
    (haw : (a : ℤ) ≤ lim.word) (hiw : (i : ℤ) ≤ lim.word) (htw : (t : ℤ) ≤ lim.word)
    (hL : (L : ℤ) ≤ lim.word) :
    IEnds lim P d (h2q3s7aMenuBody menu)
      ⟨frame [(a : ℤ),(i : ℤ),(mode : ℤ),(t : ℤ),(L : ℤ)], μ⟩ r (80*S+80) fun σ' r' =>
      σ'.loc 0 = (h2q3s7aMenuVal menu[a][i] mode t L : ℤ) ∧ σ'.mem = μ ∧ r' = r := by
  have hmem : menu[a] ∈ menu := List.getElem_mem _
  have hA' := hA _ hmem
  have hact' := hact _ hmem _ (List.getElem_mem hi)
  have hnd' := hnd _ hmem _ (List.getElem_mem hi)
  unfold h2q3s7aMenuBody
  refine (h2q3s7a_chain_ends (T := 20*S+34*S+80) hS menu (j := a) rfl haw (fun h σ1 o1 m1 => ?_)
    (fun h => absurd ha (by omega))).mono (by omega) (fun _ _ h => h)
  refine (h2q3s7a_chain_ends (T := 34*S+80) (Q := fun σ' r' =>
      σ'.loc 0 = (h2q3s7aMenuVal menu[a][i] mode t L : ℤ) ∧ σ'.mem = σ1.mem ∧ r' = r) hS menu[a] (j := i)
    (by rw [o1 1 (by decide)]; rfl) hiw (fun h σ2 o2 m2 => ?_)
    (fun h => absurd hi (by omega))).mono (by omega) ?_
  · refine (h2q3s7a_act_ends hS hB hL htw hnd' (by rw [o2 2 (by decide), o1 2 (by decide)]; rfl)
      (by rw [o2 3 (by decide), o1 3 (by decide)]; rfl) (by rw [o2 4 (by decide), o1 4 (by decide)]; rfl)
      hm).mono (by have := hact'.2; have := hact'.1; omega) ?_
    rintro σ3 r3 ⟨h1, h2, h3⟩
    exact ⟨h1, by rw [h2, m2], h3⟩
  · rintro σ3 r3 ⟨h1, h2, h3⟩
    exact ⟨h1, by rw [h2, m1], h3⟩

end H2q3s5

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P7a: the owner count `w = min(⌊num·m/den⌋, m)` by counting
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

/-- One step: `w += [(k+1)·den ≤ N]`. -/
def h2q3s7aWStep (i rN rden rw : ℕ) : Stmt :=
  .ite ((v rN) <' ((v i +' k 1) *' v rden)) .skip (.set rw (v rw +' k 1))

theorem h2q3s7a_floor_eq (u : ℚ) (m : ℕ) :
    ⌊u*(m : ℚ)⌋₊ = u.num.toNat*m/u.den := by
  rcases le_or_gt 0 u with hu | hu
  · have hn : (u.num.toNat : ℚ) = u.num := by
      have : 0 ≤ u.num := Rat.num_nonneg.mpr hu
      exact_mod_cast Int.toNat_of_nonneg this
    have hu' : u*(m : ℚ) = ((u.num.toNat*m : ℕ) : ℚ)/(u.den : ℚ) := by
      push_cast; rw [hn]
      conv_lhs => rw [← Rat.num_div_den u]
      ring
    rw [hu', Nat.floor_div_eq_div]
  · have h1 : u.num.toNat = 0 := Int.toNat_eq_zero.mpr (Rat.num_neg.mpr hu).le
    rw [h1, zero_mul, Nat.zero_div]
    exact Nat.floor_eq_zero.mpr (lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg hu.le
      (Nat.cast_nonneg m)) one_pos)

namespace H2q3s5

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3s7a_wloop {i rm rN rden rw : ℕ} {σ : State} {r : Set ℤ} {m N den : ℕ}
    (hrw : rw ≠ i) (hm' : rm ≠ i) (hm'' : rm ≠ rw) (hN' : rN ≠ i) (hN'' : rN ≠ rw)
    (hd' : rden ≠ i) (hd'' : rden ≠ rw)
    (hm : σ.loc rm = (m : ℤ)) (hN : σ.loc rN = (N : ℤ)) (hden : σ.loc rden = (den : ℤ))
    (hw0 : σ.loc rw = 0) (hpos : 1 ≤ den) (hW : ((m*den+m : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for i (v rm) (h2q3s7aWStep i rN rden rw)) σ r (24*m+6) fun σ' r' =>
      σ'.loc rw = ((min (N/den) m : ℕ) : ℤ) ∧ (∀ y, y ≠ rw → y ≠ i → σ'.loc y = σ.loc y) ∧
        σ'.mem = σ.mem ∧ r' = r := by
  refine IEnds.for (fun j σ' r' => σ'.loc rw = ((min (N/den) j : ℕ) : ℤ) ∧
      (∀ y, y ≠ rw → y ≠ i → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r) m 16
    ⟨by simp [Function.update_apply, hrw, hw0], fun y h1 h2 => by simp [Function.update_apply, h2],
      rfl, rfl⟩ ?_ ?_ ?_ (le_trans (by push_cast; nlinarith) hW)
    (by simp only [Expr.cost]; omega)
  · rintro j σ' r' hj hi ⟨a1, a2, a3, a4⟩
    have hden' : σ'.loc rden = (den : ℤ) := by rw [a2 _ hd'' hd']; exact hden
    have hN2 : σ'.loc rN = (N : ℤ) := by rw [a2 _ hN'' hN']; exact hN
    have hjd : (j+1)*den ≤ m*den+m := by nlinarith
    unfold h2q3s7aWStep
    refine IEnds.iteL (ICR.lt (IPR.var hN2) (IPR.mulN (IPR.addN (IPR.var hi)
      (IPR.const (n := 1) (le_trans (by push_cast; omega) hW)) (le_trans (by push_cast; omega) hW))
      (IPR.var hden') (le_trans (by exact_mod_cast hjd) hW))) (fun h => ?_) (fun h => ?_)
      (by simp only [Cond.cost, Expr.cost]; omega)
    · have hlt : N < (j+1)*den := by exact_mod_cast h
      have hq : N/den < j+1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt
      refine IEnds.skip ⟨hi, ?_, ?_, a3, a4⟩
      · simp only [Function.update_apply, hrw, ite_false]
        rw [a1]; congr 1; omega
      · intro y h1 h2
        simp only [Function.update_apply, h2, ite_false]; exact a2 y h1 h2
    · have hge : (j+1)*den ≤ N := by
        have : ¬ ((N : ℤ) < ((j+1)*den : ℕ)) := by exact_mod_cast h
        omega
      have hq : j+1 ≤ N/den := (Nat.le_div_iff_mul_le (by omega)).mpr hge
      have hb : min (N/den) j+1 ≤ m*den+m := by
        have : 1 ≤ m := by omega
        have : min (N/den) j ≤ j := min_le_right _ _
        nlinarith
      refine IEnds.setL (IPR.addN (IPR.var a1) (IPR.const (n := 1) (le_trans (by push_cast; omega) hW))
        (le_trans (by exact_mod_cast hb) hW)) (by simp only [Expr.cost, Cond.cost]; omega)
        fun σ'' b1 b2 b3 => ⟨by rw [b2 i hrw.symm]; exact hi, ?_, ?_, by rw [b3]; exact a3, a4⟩
      · simp only [Function.update_apply, hrw, ite_false, b1]; push_cast; congr 1
        omega
      · intro y h1 h2
        simp only [Function.update_apply, h2, ite_false]; rw [b2 y h1]; exact a2 y h1 h2
  · rintro σ' r' - ⟨a1, a2, a3, a4⟩
    exact ⟨a1, a2, a3, a4⟩
  · rintro j σ' r' - - ⟨-, a2, -⟩
    exact IPR.var (by rw [a2 _ hm'' hm']; exact hm)

end H2q3s5

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P7a: unit facts (shell sizes, bounds, the owner count)
-/

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

theorem h2q3s7a_shell_le_h (U : UnitSpec) (d : Fin (U.L+1)) : U.shellSize d ≤ U.h := by
  unfold UnitSpec.shellSize
  have hm := U.hmono
  have hs := U.hsize
  split_ifs with h
  · have h1 : U.sizes (d.val+1) ≤ U.sizes U.L := hm (by omega)
    omega
  · omega

theorem h2q3s7a_shell_le_n (U : UnitSpec) (d : Fin (U.L+1)) : U.shellSize d ≤ U.n :=
  (h2q3s7a_shell_le_h U d).trans U.hh


/-- The owner count of a unit action of a replay action with rates in `[0,1]`. -/
theorem h2q3s7a_w_eq (U : UnitSpec) (ρ : Fin (U.L+1) → ℕ) (act : PriceTreeReplay.Action)
    (d : Fin (U.L+1)) :
    (unitActOf U ρ act).w d = if min act.depth U.L ≤ d.val then
      min ((act.owners.getD (d.val-min act.depth U.L) 0).num.toNat*(U.shellSize d-ρ d)/
        (act.owners.getD (d.val-min act.depth U.L) 0).den) (U.shellSize d-ρ d) else 0 := by
  show (if min act.depth U.L ≤ d.val then
      min ⌊act.owners.getD (d.val-min act.depth U.L) 0*((U.shellSize d-ρ d : ℕ) : ℚ)⌋₊
        (U.shellSize d-ρ d) else 0) = _
  split_ifs
  · rw [h2q3s7a_floor_eq]
  · rfl

theorem h2q3s7a_w_le (U : UnitSpec) (ρ : Fin (U.L+1) → ℕ) (act : PriceTreeReplay.Action)
    (d : Fin (U.L+1)) : (unitActOf U ρ act).w d ≤ U.shellSize d-ρ d := by
  show (if min act.depth U.L ≤ d.val then
      min ⌊act.owners.getD (d.val-min act.depth U.L) 0*((U.shellSize d-ρ d : ℕ) : ℚ)⌋₊
        (U.shellSize d-ρ d) else 0) ≤ _
  split_ifs
  · exact min_le_right _ _
  · exact Nat.zero_le _

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P7a: `valid(g, τ, code, dg)`

Registers: `0 g, 1 τ, 2 code, 3 dg, 4 F, 5 L, 6 anchor, 7 unitTab, 8 L+1, 9 ok, 10 S, 11 f,`
`12 row, 13 d, 14 ρ, 15 shell, 16 dg+f(L+1)`. `S` adds `ρ` only when `ρ ≤ shell`, so it stays
below `Σ h_f`; the anchor is only compared.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

def h2q3s7aVInner : Stmt :=
  .set 14 (M (v 16 +' v 13)) ;;
  .ite (v 13 <' v 5) (.set 15 (M ((v 12 +' v 13) +' k 2) -' M ((v 12 +' v 13) +' k 1)))
    (.set 15 (M (v 12) -' M ((v 12 +' v 5) +' k 1))) ;;
  .ite (v 15 <' v 14) (.set 9 (k 0)) (.set 10 (v 10 +' v 14))

def h2q3s7aVOuter : Stmt :=
  .set 12 (v 7 +' (((v 1 *' v 4) +' v 11) *' (v 5 +' k 2))) ;;
  .set 16 (v 3 +' (v 11 *' v 8)) ;;
  Stmt.for 13 (v 8) h2q3s7aVInner

def h2q3s7aValidBody : Stmt :=
  .set 4 (M (v 0 +' k 1)) ;; .set 5 (M (v 0 +' k 2)) ;; .set 6 (M (v 0 +' k 9)) ;;
  .set 7 (M (v 0 +' k 5)) ;; .set 8 (v 5 +' k 1) ;; .set 9 (k 1) ;; .set 10 (k 0) ;;
  Stmt.for 11 (v 4) h2q3s7aVOuter ;;
  .ite (v 10 =' v 6) .skip (.set 9 (k 0)) ;;
  .set 0 (v 9)

/-- The data `valid` reads, as functions on `ℕ`. -/
structure H2q3s7aV where
  F : ℕ
  L : ℕ
  rho : ℕ → ℕ → ℕ
  sz : ℕ → ℕ → ℕ
  hh : ℕ → ℕ
  g : ℕ
  tau : ℕ
  code : ℕ
  dg : ℕ
  anchor : ℕ
  unitTab : ℕ

namespace H2q3s7aV

variable (V : H2q3s7aV)

def sh (f d : ℕ) : ℕ := if d < V.L then V.sz f (d+1)-V.sz f d else V.hh f-V.sz f V.L

abbrev good (f d : ℕ) : Prop := V.rho f d ≤ V.sh f d

def grho (f d : ℕ) : ℕ := if V.good f d then V.rho f d else 0

def row (f : ℕ) : ℕ := V.unitTab+(V.tau*V.F+f)*(V.L+2)

/-- The constant registers. -/
def Regs (loc : ℕ → ℤ) : Prop :=
  loc 0 = V.g ∧ loc 1 = V.tau ∧ loc 2 = V.code ∧ loc 3 = V.dg ∧ loc 4 = V.F ∧ loc 5 = V.L ∧
    loc 6 = V.anchor ∧ loc 7 = V.unitTab ∧ loc 8 = ((V.L+1 : ℕ) : ℤ)

theorem Regs.frame {V : H2q3s7aV} {loc loc' : ℕ → ℤ} (h : V.Regs loc)
    (ho : ∀ y, y < 9 → loc' y = loc y) : V.Regs loc' := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ := h
  exact ⟨by rw [ho 0 (by decide)]; exact a0, by rw [ho 1 (by decide)]; exact a1,
    by rw [ho 2 (by decide)]; exact a2, by rw [ho 3 (by decide)]; exact a3,
    by rw [ho 4 (by decide)]; exact a4, by rw [ho 5 (by decide)]; exact a5,
    by rw [ho 6 (by decide)]; exact a6, by rw [ho 7 (by decide)]; exact a7,
    by rw [ho 8 (by decide)]; exact a8⟩

/-- The memory the procedure reads. -/
structure Mem (μ : ℕ → ℤ) (r : Set ℤ) (lim : Limits) : Prop where
  rho : ∀ f d, f < V.F → d < V.L+1 → μ (V.dg+f*(V.L+1)+d) = V.rho f d
  rhoL : ∀ f d, f < V.F → d < V.L+1 → ((V.dg+f*(V.L+1)+d : ℕ) : ℤ) ∈ r
  rhoS : V.dg+V.F*(V.L+1) ≤ lim.space
  hh : ∀ f, f < V.F → μ (V.row f) = V.hh f
  sz : ∀ f t, f < V.F → t ≤ V.L → μ (V.row f+1+t) = V.sz f t
  rowL : ∀ f t, f < V.F → t < V.L+2 → ((V.row f+t : ℕ) : ℤ) ∈ r
  rowS : ∀ f, f < V.F → V.row f+(V.L+2) ≤ lim.space
  mono : ∀ f t, f < V.F → t < V.L → V.sz f t ≤ V.sz f (t+1)
  hsz : ∀ f, f < V.F → V.sz f V.L ≤ V.hh f

end H2q3s7aV

namespace H2q3s5

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3s7a_vinner {V : H2q3s7aV} {f : ℕ} (hf : f < V.F) {σ : State} {r : Set ℤ}
    (hS : Std lim) (hR : V.Regs σ.loc) (hM : V.Mem σ.mem r lim)
    (h11 : σ.loc 11 = (f : ℤ)) (h12 : σ.loc 12 = (V.row f : ℤ))
    (h16 : σ.loc 16 = ((V.dg+f*(V.L+1) : ℕ) : ℤ))
    {P0 : Prop} [Decidable P0] {S0 : ℕ} (h9 : σ.loc 9 = if P0 then 1 else 0)
    (h10 : σ.loc 10 = (S0 : ℤ)) {B : ℕ} (hB : (B : ℤ) ≤ lim.word)
    (hSB : S0+∑ e ∈ Finset.range (V.L+1), V.grho f e ≤ B) (hhB : V.hh f ≤ B) :
    IEnds lim P d (Stmt.for 13 (v 8) h2q3s7aVInner) σ r (58*(V.L+1)+6) fun σ' r' =>
      V.Regs σ'.loc ∧ σ'.loc 11 = (f : ℤ) ∧ σ'.loc 12 = (V.row f : ℤ) ∧
      σ'.loc 16 = ((V.dg+f*(V.L+1) : ℕ) : ℤ) ∧
      σ'.loc 9 = (if P0 ∧ ∀ e < V.L+1, V.good f e then 1 else 0) ∧
      σ'.loc 10 = ((S0+∑ e ∈ Finset.range (V.L+1), V.grho f e : ℕ) : ℤ) ∧ σ'.mem = σ.mem ∧
      r' = r := by
  have hw := hS.const_le
  have hsp := hS.space_le
  have cB : ∀ x : ℕ, x ≤ B → (x : ℤ) ≤ lim.word := fun x hx => le_trans (by exact_mod_cast hx) hB
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsp
  have hdgS := hM.rhoS
  have hrowS := hM.rowS f hf
  have hfL : (f+1)*(V.L+1) ≤ V.F*(V.L+1) := Nat.mul_le_mul_right _ hf
  have hchain : ∀ t m, t+m ≤ V.L → V.sz f t ≤ V.sz f (t+m) := by
    intro t m
    induction m with
    | zero => intro _; exact le_rfl
    | succ m ih => intro h; exact (ih (by omega)).trans (hM.mono f (t+m) hf (by omega))
  have hszB : ∀ t, t ≤ V.L → V.sz f t ≤ B := fun t ht => by
    have h1 := hM.hsz f hf
    have h2 := hchain t (V.L-t) (by omega)
    rw [show t+(V.L-t) = V.L by omega] at h2
    omega
  refine IEnds.for (fun j σ' r' => V.Regs σ'.loc ∧ σ'.loc 11 = (f : ℤ) ∧
      σ'.loc 12 = (V.row f : ℤ) ∧ σ'.loc 16 = ((V.dg+f*(V.L+1) : ℕ) : ℤ) ∧
      σ'.loc 9 = (if P0 ∧ ∀ e < j, V.good f e then 1 else 0) ∧
      σ'.loc 10 = ((S0+∑ e ∈ Finset.range j, V.grho f e : ℕ) : ℤ) ∧ σ'.mem = σ.mem ∧ r' = r)
    (V.L+1) 50 ⟨hR.frame (fun y hy => H2q3s5.upd_lt y (by omega)), by
      rw [H2q3s5.upd_lt 11 (by decide)]; exact h11, by rw [H2q3s5.upd_lt 12 (by decide)]; exact h12,
      by simp [Function.update_apply, h16], by simp [Function.update_apply, h9],
      by simp [Function.update_apply, h10], rfl, rfl⟩ ?_ ?_ ?_ (cS _ (by omega))
    (by simp only [Expr.cost]; omega)
  · rintro j σ1 r1 hj h13 ⟨hR1, a11, a12, a16, a9, a10, m1, rfl⟩
    obtain ⟨-, -, -, -, -, r5, -, -, r8⟩ := id hR1
    have hsum : S0+∑ e ∈ Finset.range (j+1), V.grho f e ≤ B := by
      have := Finset.sum_le_sum_of_subset (f := V.grho f) (Finset.range_mono (show j+1 ≤ V.L+1 by omega))
      omega
    unfold h2q3s7aVInner
    -- ρ
    have hz1 : V.dg+f*(V.L+1)+j < lim.space := by nlinarith
    refine IEnds.setI (IPR.load (z := V.dg+f*(V.L+1)+j) (w := (V.rho f j : ℤ))
      (IPR.addN (IPR.var a16) (IPR.var h13) (cS _ (by omega))) hz1
      (by rw [m1]; exact hM.rho f j hf hj) (hM.rhoL f j hf hj))
      (by simp only [Expr.cost]; omega) fun σ2 b14 o2 m2 => ?_
    have c12 : σ2.loc 12 = (V.row f : ℤ) := by rw [o2 12 (by decide)]; exact a12
    have c13 : σ2.loc 13 = (j : ℤ) := by rw [o2 13 (by decide)]; exact h13
    have c5 : σ2.loc 5 = (V.L : ℤ) := by rw [o2 5 (by decide)]; exact r5
    have cm : σ2.mem = σ.mem := by rw [m2, m1]
    -- the shell
    refine IEnds.iteI 14 (ICR.lt (IPR.var c13) (IPR.var c5)) (Q₁ := fun σ' r' =>
        σ'.loc 15 = (V.sh f j : ℤ) ∧ (∀ y, y ≠ 15 → σ'.loc y = σ2.loc y) ∧ σ'.mem = σ2.mem ∧
          r' = r1) (fun h => ?_) (fun h => ?_) (by simp only [Cond.cost, Expr.cost]; omega) ?_
    · have hjL : j < V.L := by exact_mod_cast h
      have hmono := hM.mono f j hf hjL
      refine IEnds.setL (IPR.subN
        (IPR.load (z := V.row f+j+2) (w := (V.sz f (j+1) : ℤ)) (IPR.addN (IPR.addN (IPR.var c12)
          (IPR.var c13) (cS _ (by omega))) (IPR.const (n := 2) (by push_cast; omega)) (cS _ (by omega)))
          (by omega) (by rw [cm, show V.row f+j+2 = V.row f+1+(j+1) by ring]; exact hM.sz f (j+1) hf hjL)
          (hM.rowL f (j+2) hf (by omega)))
        (IPR.load (z := V.row f+j+1) (w := (V.sz f j : ℤ)) (IPR.addN (IPR.addN (IPR.var c12)
          (IPR.var c13) (cS _ (by omega))) (IPR.const (n := 1) (by push_cast; omega)) (cS _ (by omega)))
          (by omega) (by rw [cm, show V.row f+j+1 = V.row f+1+j by ring]; exact hM.sz f j hf (by omega))
          (hM.rowL f (j+1) hf (by omega)))
        hmono (cB _ (hszB _ hjL))) (by simp only [Expr.cost]; omega)
        fun σ' e1 e2 e3 => ⟨by rw [e1]; unfold H2q3s7aV.sh; rw [ite_eq_left_iff.mpr (fun h => absurd hjL h)], e2, e3, rfl⟩
    · have hjL : j = V.L := by
        have : ¬ j < V.L := fun h' => h (by exact_mod_cast h')
        omega
      subst hjL
      have hsz := hM.hsz f hf
      refine IEnds.setL (IPR.subN
        (IPR.load (z := V.row f) (w := (V.hh f : ℤ)) (IPR.var c12) (by omega)
          (by rw [cm]; exact hM.hh f hf) (by simpa using hM.rowL f 0 hf (by omega)))
        (IPR.load (z := V.row f+V.L+1) (w := (V.sz f V.L : ℤ)) (IPR.addN (IPR.addN (IPR.var c12)
          (IPR.var c5) (cS _ (by omega))) (IPR.const (n := 1) (by push_cast; omega)) (cS _ (by omega)))
          (by omega) (by rw [cm, show V.row f+V.L+1 = V.row f+1+V.L by ring]; exact hM.sz f V.L hf le_rfl)
          (hM.rowL f (V.L+1) hf (by omega)))
        hsz (cB _ hhB)) (by simp only [Expr.cost]; omega)
        fun σ' e1 e2 e3 => ⟨by rw [e1]; unfold H2q3s7aV.sh; simp, e2, e3, rfl⟩
    -- the test
    rintro σ3 r3 ⟨b15, o3, m3, rfl⟩
    have d14 : σ3.loc 14 = (V.rho f j : ℤ) := by rw [o3 14 (by decide)]; exact b14
    have d10 : σ3.loc 10 = ((S0+∑ e ∈ Finset.range j, V.grho f e : ℕ) : ℤ) := by
      rw [o3 10 (by decide), o2 10 (by decide)]; exact a10
    have o13 : ∀ y, y ≠ 14 → y ≠ 15 → σ3.loc y = σ1.loc y := fun y h1 h2 => by
      rw [o3 y h2, o2 y h1]
    have dm : σ3.mem = σ.mem := by rw [m3, cm]
    refine IEnds.iteL (ICR.lt (IPR.var b15) (IPR.var d14)) (fun h => ?_) (fun h => ?_)
      (by simp only [Cond.cost, Expr.cost]; omega)
    · have hbad : ¬ V.good f j := by
        have : V.sh f j < V.rho f j := by exact_mod_cast h
        unfold H2q3s7aV.good; omega
      refine IEnds.setL (IPR.const (n := 0) (by push_cast; omega)) (by simp only [Expr.cost, Cond.cost]; omega)
        fun σ4 e1 e2 e3 => ?_
      have o4 : ∀ y, y ≠ 9 → y ≠ 14 → y ≠ 15 → σ4.loc y = σ1.loc y := fun y h1 h2 h3 => by
        rw [e2 y h1, o13 y h2 h3]
      have hup : ∀ y, y ≠ 13 → ({σ4 with loc := Function.update σ4.loc 13 ((j : ℤ)+1)} : State).loc y
          = σ4.loc y := fun y hy => by simp [Function.update_apply, hy]
      refine ⟨by rw [e2 13 (by decide), o13 13 (by decide) (by decide)]; exact h13, ?_⟩
      refine ⟨hR1.frame fun y hy => by rw [hup y (by omega), o4 y (by omega) (by omega) (by omega)],
        by rw [hup 11 (by decide), o4 11 (by decide) (by decide) (by decide)]; exact a11,
        by rw [hup 12 (by decide), o4 12 (by decide) (by decide) (by decide)]; exact a12,
        by rw [hup 16 (by decide), o4 16 (by decide) (by decide) (by decide)]; exact a16,
        ?_, ?_, by rw [e3, dm], rfl⟩
      · rw [hup 9 (by decide), e1]
        rw [if_neg (fun h' => hbad (h'.2 j (by omega)))]; rfl
      · rw [hup 10 (by decide), o4 10 (by decide) (by decide) (by decide), a10]
        rw [Finset.sum_range_succ]
        unfold H2q3s7aV.grho; rw [if_neg hbad]; rfl
    · have hgood : V.good f j := by
        have : ¬ (V.sh f j : ℤ) < V.rho f j := h
        unfold H2q3s7aV.good; omega
      have hgr : V.grho f j = V.rho f j := by unfold H2q3s7aV.grho; rw [if_pos hgood]
      refine IEnds.setL (IPR.addN (IPR.var d10) (IPR.var d14) (cB _ (by
          have := Finset.sum_range_succ (V.grho f) j
          rw [hgr] at this; omega))) (by simp only [Expr.cost, Cond.cost]; omega)
        fun σ4 e1 e2 e3 => ?_
      have o4 : ∀ y, y ≠ 10 → y ≠ 14 → y ≠ 15 → σ4.loc y = σ1.loc y := fun y h1 h2 h3 => by
        rw [e2 y h1, o13 y h2 h3]
      have hup : ∀ y, y ≠ 13 → ({σ4 with loc := Function.update σ4.loc 13 ((j : ℤ)+1)} : State).loc y
          = σ4.loc y := fun y hy => by simp [Function.update_apply, hy]
      refine ⟨by rw [e2 13 (by decide), o13 13 (by decide) (by decide)]; exact h13, ?_⟩
      refine ⟨hR1.frame fun y hy => by rw [hup y (by omega), o4 y (by omega) (by omega) (by omega)],
        by rw [hup 11 (by decide), o4 11 (by decide) (by decide) (by decide)]; exact a11,
        by rw [hup 12 (by decide), o4 12 (by decide) (by decide) (by decide)]; exact a12,
        by rw [hup 16 (by decide), o4 16 (by decide) (by decide) (by decide)]; exact a16,
        ?_, ?_, by rw [e3, dm], rfl⟩
      · rw [hup 9 (by decide), o4 9 (by decide) (by decide) (by decide), a9]
        congr 1
        apply propext
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, fun e he => if hej : e < j then h2 e hej else by
            rw [show e = j by omega]; exact hgood⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, fun e he => h2 e (by omega)⟩
      · rw [hup 10 (by decide), e1, Finset.sum_range_succ, hgr]; push_cast; ring
  · rintro σ' r' - ⟨a, b, c, e, f', g', h', i'⟩
    exact ⟨a, b, c, e, f', g', h', i'⟩
  · rintro j σ' r' - - ⟨hR', -⟩
    exact IPR.var hR'.2.2.2.2.2.2.2.2

end H2q3s5

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P7a: `valid`, the outer loop and the body
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

attribute [local instance] Classical.propDecidable

namespace H2q3s7aV

variable (V : H2q3s7aV)

def allGood (f : ℕ) : Prop := ∀ f' < f, ∀ e < V.L+1, V.good f' e

def tot (f : ℕ) : ℕ := ∑ f' ∈ Finset.range f, ∑ e ∈ Finset.range (V.L+1), V.grho f' e

theorem grho_le (f e : ℕ) : V.grho f e ≤ V.sh f e := by
  unfold grho; split_ifs with h
  · exact h
  · exact Nat.zero_le _

theorem sh_sum_le {μ : ℕ → ℤ} {r : Set ℤ} {lim : Limits} (hM : V.Mem μ r lim) (f : ℕ)
    (hf : f < V.F) : ∑ e ∈ Finset.range (V.L+1), V.sh f e ≤ V.hh f := by
  have h1 : ∀ m, m ≤ V.L → ∑ e ∈ Finset.range m, V.sh f e+V.sz f 0 = V.sz f m := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ]
      have := ih (by omega)
      have hmo := hM.mono f m hf (by omega)
      have e : V.sh f m = V.sz f (m+1)-V.sz f m := by unfold sh; rw [if_pos (by omega)]
      rw [e]
      omega
  rw [Finset.sum_range_succ]
  have := h1 V.L le_rfl
  have hs := hM.hsz f hf
  have e : V.sh f V.L = V.hh f-V.sz f V.L := by unfold sh; simp
  rw [e]
  omega

theorem grho_sum_le {μ : ℕ → ℤ} {r : Set ℤ} {lim : Limits} (hM : V.Mem μ r lim) (f : ℕ)
    (hf : f < V.F) : ∑ e ∈ Finset.range (V.L+1), V.grho f e ≤ V.hh f :=
  (Finset.sum_le_sum fun e _ => V.grho_le f e).trans (V.sh_sum_le hM f hf)

theorem tot_le {μ : ℕ → ℤ} {r : Set ℤ} {lim : Limits} (hM : V.Mem μ r lim) (f : ℕ)
    (hf : f ≤ V.F) : V.tot f ≤ ∑ f' ∈ Finset.range f, V.hh f' :=
  Finset.sum_le_sum fun f' hf' => V.grho_sum_le hM f' (by simp at hf'; omega)

end H2q3s7aV

namespace H2q3s5

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3s7a_vouter {V : H2q3s7aV} {σ : State} {r : Set ℤ}
    (hS : Std lim) (hR : V.Regs σ.loc) (hM : V.Mem σ.mem r lim)
    (h9 : σ.loc 9 = 1) (h10 : σ.loc 10 = 0) {B : ℕ} (hB : (B : ℤ) ≤ lim.word)
    (hTot : ∑ f ∈ Finset.range V.F, V.hh f ≤ B) (hFS : V.F ≤ lim.space)
    (hrowS : V.unitTab+V.tau*V.F*(V.L+2)+V.F*(V.L+2) ≤ lim.space) :
    IEnds lim P d (Stmt.for 11 (v 4) h2q3s7aVOuter) σ r (V.F*(58*(V.L+1)+40)+6) fun σ' r' =>
      V.Regs σ'.loc ∧ σ'.loc 9 = (if V.allGood V.F then 1 else 0) ∧
      σ'.loc 10 = (V.tot V.F : ℤ) ∧ σ'.mem = σ.mem ∧ r' = r := by
  have hw := hS.const_le
  have hsp := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsp
  have hdgS := hM.rhoS
  refine IEnds.for (fun f σ' r' => V.Regs σ'.loc ∧
      σ'.loc 9 = (if V.allGood f then 1 else 0) ∧ σ'.loc 10 = (V.tot f : ℤ) ∧ σ'.mem = σ.mem ∧ r' = r)
    V.F (58*(V.L+1)+32) ⟨hR.frame (fun y hy => H2q3s5.upd_lt y (by omega)), ?_, ?_, rfl, rfl⟩
    ?_ ?_ ?_ (cS _ hFS) (le_of_eq (by simp only [Expr.cost]; ring))
  · rw [H2q3s5.upd_lt 9 (by decide), h9, if_pos]; intro f' hf'; omega
  · rw [H2q3s5.upd_lt 10 (by decide), h10]; simp [H2q3s7aV.tot]
  · rintro f σ1 r1 hf h11 ⟨hR1, a9, a10, m1, rfl⟩
    obtain ⟨r0, r1', r2, r3, r4, r5, r6, r7, r8⟩ := id hR1
    have hrow : V.unitTab+(V.tau*V.F+f)*(V.L+2)+(V.L+2) ≤ lim.space := hM.rowS f hf
    have hA1 : V.tau*V.F+f ≤ (V.tau*V.F+f)*(V.L+2) := Nat.le_mul_of_pos_right _ (by omega)
    have hfL : (f+1)*(V.L+1) ≤ V.F*(V.L+1) := Nat.mul_le_mul_right _ hf
    unfold h2q3s7aVOuter
    refine IEnds.setI (z := ((V.row f : ℕ) : ℤ)) (IPR.addN (IPR.var r7) (IPR.mulN (IPR.addN
      (IPR.mulN (IPR.var r1') (IPR.var r4) (cS _ (by omega)))
      (IPR.var h11) (cS _ (by omega)))
      (IPR.addN (IPR.var r5) (IPR.const (n := 2) (by push_cast; omega)) (cS _ (by omega)))
      (cS _ (by omega))) (cS _ (by omega)))
      (by simp only [Expr.cost]; omega) fun σ2 b12 o2 m2 => ?_
    refine IEnds.setI (z := ((V.dg+f*(V.L+1) : ℕ) : ℤ)) (IPR.addN
      (IPR.var (by rw [o2 3 (by decide)]; exact r3))
      (IPR.mulN (IPR.var (by rw [o2 11 (by decide)]; exact h11))
        (IPR.var (by rw [o2 8 (by decide)]; exact r8)) (cS _ (by nlinarith))) (cS _ (by nlinarith)))
      (by simp only [Expr.cost]; omega) fun σ3 b16 o3 m3 => ?_
    have hR3 : V.Regs σ3.loc := hR1.frame fun y hy => by rw [o3 y (by omega), o2 y (by omega)]
    have hB' : V.tot f+∑ e ∈ Finset.range (V.L+1), V.grho f e ≤ B := by
      have := V.tot_le hM (f+1) (by omega)
      have e : V.tot (f+1) = V.tot f+∑ e ∈ Finset.range (V.L+1), V.grho f e := Finset.sum_range_succ _ _
      have h2 : ∑ f' ∈ Finset.range (f+1), V.hh f' ≤ ∑ f' ∈ Finset.range V.F, V.hh f' :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      omega
    have hhB : V.hh f ≤ B := by
      have := Finset.single_le_sum (f := V.hh) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hf)
      omega
    refine (h2q3s7a_vinner (P0 := V.allGood f) hf hS hR3 (by rw [m3, m2, m1]; exact hM)
      (by rw [o3 11 (by decide), o2 11 (by decide)]; exact h11)
      (by rw [o3 12 (by decide)]; exact b12) b16
      (by rw [o3 9 (by decide), o2 9 (by decide)]; exact a9)
      (by rw [o3 10 (by decide), o2 10 (by decide)]; exact a10) hB hB' hhB).mono
      (by simp only [Expr.cost]; omega) ?_
    rintro σ4 r4 ⟨hR4, c11, -, -, c9, c10, m4, rfl⟩
    have hup : ∀ y, y ≠ 11 → ({σ4 with loc := Function.update σ4.loc 11 ((f : ℤ)+1)} : State).loc y
        = σ4.loc y := fun y hy => by simp [Function.update_apply, hy]
    refine ⟨c11, hR4.frame fun y hy => hup y (by omega), ?_, ?_, by rw [m4, m3, m2, m1], rfl⟩
    · rw [hup 9 (by decide), c9]
      congr 1
      apply propext
      constructor
      · rintro ⟨h1, h2⟩ f' hf' e he
        rcases Nat.lt_succ_iff_lt_or_eq.mp hf' with h | h
        · exact h1 f' h e he
        · subst h; exact h2 e he
      · intro h; exact ⟨fun f' hf' => h f' (by omega), h f (by omega)⟩
    · rw [hup 10 (by decide), c10]
      unfold H2q3s7aV.tot
      rw [Finset.sum_range_succ (fun f' => ∑ e ∈ Finset.range (V.L+1), V.grho f' e) f]
  · rintro σ' r' - h
    exact h
  · rintro j σ' r' - - ⟨hR', -⟩
    exact IPR.var hR'.2.2.2.2.1

/-- The body of `valid`. -/
theorem h2q3s7a_valid_ends {V : H2q3s7aV} {μ : ℕ → ℤ} {r : Set ℤ}
    (hS : Std lim) (hM : V.Mem μ r lim) {B : ℕ} (hB : (B : ℤ) ≤ lim.word)
    (hTot : ∑ f ∈ Finset.range V.F, V.hh f ≤ B) (hFS : V.F ≤ lim.space)
    (hrowS : V.unitTab+V.tau*V.F*(V.L+2)+V.F*(V.L+2) ≤ lim.space)
    (hg1 : μ (V.g+1) = V.F) (hg2 : μ (V.g+2) = V.L) (hg5 : μ (V.g+5) = V.unitTab)
    (hg9 : μ (V.g+9) = V.anchor) (hgl : ∀ i, i < 10 → ((V.g+i : ℕ) : ℤ) ∈ r)
    (hgS : V.g+10 ≤ lim.space) (hLw : ((V.L+1 : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d h2q3s7aValidBody
      ⟨frame [(V.g : ℤ),(V.tau : ℤ),(V.code : ℤ),(V.dg : ℤ)], μ⟩ r (V.F*(58*(V.L+1)+40)+100)
      fun σ' r' => σ'.loc 0 = (if V.allGood V.F ∧ V.tot V.F = V.anchor then 1 else 0) ∧
        σ'.mem = μ ∧ r' = r := by
  have hw := hS.const_le
  have hsp := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsp
  have l0 : (⟨frame [(V.g : ℤ),(V.tau : ℤ),(V.code : ℤ),(V.dg : ℤ)], μ⟩ : State).loc 0 = V.g := rfl
  unfold h2q3s7aValidBody
  refine IEnds.setI (IPR.load (z := V.g+1) (w := (V.F : ℤ)) (IPR.addN (IPR.var l0)
    (IPR.const (n := 1) (by push_cast; omega)) (cS _ (by omega))) (by omega) hg1 (hgl 1 (by omega)))
    (by simp only [Expr.cost]; omega) fun σ1 a1 o1 m1 => ?_
  refine IEnds.setI (IPR.load (z := V.g+2) (w := (V.L : ℤ)) (IPR.addN
    (IPR.var (by rw [o1 0 (by decide)]; exact l0))
    (IPR.const (n := 2) (by push_cast; omega)) (cS _ (by omega))) (by omega) (by rw [m1]; exact hg2)
    (hgl 2 (by omega))) (by simp only [Expr.cost]; omega) fun σ2 a2 o2 m2 => ?_
  have q0 : σ2.loc 0 = V.g := by rw [o2 0 (by decide), o1 0 (by decide)]; exact l0
  refine IEnds.setI (IPR.load (z := V.g+9) (w := (V.anchor : ℤ)) (IPR.addN (IPR.var q0)
    (IPR.const (n := 9) (by push_cast; omega)) (cS _ (by omega))) (by omega)
    (by rw [m2, m1]; exact hg9) (hgl 9 (by omega))) (by simp only [Expr.cost]; omega)
    fun σ3 a3 o3 m3 => ?_
  refine IEnds.setI (IPR.load (z := V.g+5) (w := (V.unitTab : ℤ)) (IPR.addN
    (IPR.var (by rw [o3 0 (by decide)]; exact q0))
    (IPR.const (n := 5) (by push_cast; omega)) (cS _ (by omega))) (by omega)
    (by rw [m3, m2, m1]; exact hg5) (hgl 5 (by omega))) (by simp only [Expr.cost]; omega)
    fun σ4 a4 o4 m4 => ?_
  have q5 : σ4.loc 5 = V.L := by rw [o4 5 (by decide), o3 5 (by decide)]; exact a2
  refine IEnds.setI (IPR.addN (IPR.var q5) (IPR.const (n := 1) (by push_cast; omega))
    hLw) (by simp only [Expr.cost]; omega) fun σ5 a5 o5 m5 => ?_
  refine IEnds.setI (IPR.const (n := 1) (by push_cast; omega)) (by simp only [Expr.cost]; omega)
    fun σ6 a6 o6 m6 => ?_
  refine IEnds.setI (IPR.const (n := 0) (by push_cast; omega)) (by simp only [Expr.cost]; omega)
    fun σ7 a7 o7 m7 => ?_
  have hm7 : σ7.mem = μ := by rw [m7, m6, m5, m4, m3, m2, m1]
  have hR7 : V.Regs σ7.loc := by
    have t : ∀ y, y < 4 → σ7.loc y = (frame [(V.g : ℤ),(V.tau : ℤ),(V.code : ℤ),(V.dg : ℤ)]) y :=
      fun y hy => by
        rw [o7 y (by omega), o6 y (by omega), o5 y (by omega), o4 y (by omega), o3 y (by omega),
          o2 y (by omega), o1 y (by omega)]
    refine ⟨by rw [t 0 (by decide)]; rfl, by rw [t 1 (by decide)]; rfl, by rw [t 2 (by decide)]; rfl,
      by rw [t 3 (by decide)]; rfl, ?_, ?_, ?_, ?_, ?_⟩
    · rw [o7 4 (by decide), o6 4 (by decide), o5 4 (by decide), o4 4 (by decide), o3 4 (by decide),
        o2 4 (by decide)]; exact a1
    · rw [o7 5 (by decide), o6 5 (by decide), o5 5 (by decide)]; exact q5
    · rw [o7 6 (by decide), o6 6 (by decide), o5 6 (by decide), o4 6 (by decide)]; exact a3
    · rw [o7 7 (by decide), o6 7 (by decide), o5 7 (by decide)]; exact a4
    · rw [o7 8 (by decide), o6 8 (by decide)]; exact a5
  refine IEnds.thenI (V.F*(58*(V.L+1)+40)+6) (h2q3s7a_vouter hS hR7 (by rw [hm7]; exact hM)
    (by rw [o7 9 (by decide)]; exact a6) a7 hB hTot hFS hrowS)
    (by simp only [Expr.cost]; omega) ?_
  rintro σ8 r8 ⟨hR8, b9, b10, m8, hr8⟩
  subst r8
  refine IEnds.iteI 4 (ICR.eq (IPR.var b10) (IPR.var hR8.2.2.2.2.2.2.1)) (fun h => IEnds.skip
    (Q := fun σ' r' => σ'.loc 9 = (if V.allGood V.F ∧ V.tot V.F = V.anchor then 1 else 0) ∧
      σ'.mem = μ ∧ r' = r) ⟨?_, by rw [m8, hm7], rfl⟩) (fun h => ?_)
    (by simp only [Expr.cost, Cond.cost]; omega) ?_
  · rw [b9]
    have h' : V.tot V.F = V.anchor := by exact_mod_cast h
    by_cases hg : V.allGood V.F <;> simp [hg, h']
  · refine IEnds.setL (IPR.const (n := 0) (by push_cast; omega)) (by simp only [Expr.cost]; omega)
      fun σ' e1 _ e3 => ⟨?_, by rw [e3, m8, hm7], rfl⟩
    rw [e1]
    have h' : V.tot V.F ≠ V.anchor := fun e => h (by rw [e])
    simp [h']
  · rintro σ9 r9 ⟨c9, m9, hr9⟩
    subst r9
    refine IEnds.setL (IPR.var c9) (by simp only [Expr.cost, Cond.cost]; omega)
      fun σ' e1 _ e3 => ⟨e1, by rw [e3, m9], rfl⟩

end H2q3s5

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P7a: class codes round-trip, and `ValidCls` from the scan
-/

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

theorem h2q3s7a_digits_sum (B x : ℕ) : ∀ K : ℕ,
    ∑ e ∈ Finset.range K, (x/B^e % B)*B^e = x % B^K
  | 0 => by simp [Nat.mod_one]
  | K+1 => by
    rw [Finset.sum_range_succ, h2q3s7a_digits_sum B x K, Nat.mod_pow_succ]; ring

theorem h2q3s7a_sum_split (F L1 : ℕ) (g : ℕ → ℕ) :
    ∑ f ∈ Finset.range F, ∑ e ∈ Finset.range L1, g (f*L1+e) = ∑ e ∈ Finset.range (F*L1), g e := by
  induction F with
  | zero => simp
  | succ F ih =>
    rw [Finset.sum_range_succ, ih, Nat.succ_mul, Finset.sum_range_add]

theorem h2q3s7a_clsCode_clsOf {F : ℕ} (fam : UnitFam F) (code : ℕ)
    (h : code < (fam.nmax+1)^(F*(fam.L+1))) :
    h2Q3ClsCode fam (h2Q3ClsOf fam code) = code := by
  unfold h2Q3ClsCode h2Q3ClsOf
  simp only
  have e1 : ∀ f : Fin F, ∑ d : Fin (fam.L+1),
      (code/(fam.nmax+1)^(f.val*(fam.L+1)+d.val) % (fam.nmax+1))*(fam.nmax+1)^(f.val*(fam.L+1)+d.val)
      = ∑ e ∈ Finset.range (fam.L+1),
        (code/(fam.nmax+1)^(f.val*(fam.L+1)+e) % (fam.nmax+1))*(fam.nmax+1)^(f.val*(fam.L+1)+e) :=
    fun f => Fin.sum_univ_eq_sum_range (fun e =>
      (code/(fam.nmax+1)^(f.val*(fam.L+1)+e) % (fam.nmax+1))*(fam.nmax+1)^(f.val*(fam.L+1)+e)) _
  simp only [e1]
  rw [Fin.sum_univ_eq_sum_range (fun f => ∑ e ∈ Finset.range (fam.L+1),
      (code/(fam.nmax+1)^(f*(fam.L+1)+e) % (fam.nmax+1))*(fam.nmax+1)^(f*(fam.L+1)+e)) F,
    h2q3s7a_sum_split F (fam.L+1) (fun e => (code/(fam.nmax+1)^e % (fam.nmax+1))*(fam.nmax+1)^e),
    h2q3s7a_digits_sum, Nat.mod_eq_of_lt h]

noncomputable section

attribute [local instance] Classical.propDecidable

/-- The `valid` data of a family, a class code and the table addresses. -/
def h2q3s7aVOf {F : ℕ} (fam : UnitFam F) (g tau code dg anchor unitTab : ℕ) : H2q3s7aV where
  F := F
  L := fam.L
  rho f d := code/(fam.nmax+1)^(f*(fam.L+1)+d) % (fam.nmax+1)
  sz f t := if h : f < F then (fam.U ⟨f, h⟩).sizes t else 0
  hh f := if h : f < F then (fam.U ⟨f, h⟩).h else 0
  g := g
  tau := tau
  code := code
  dg := dg
  anchor := anchor
  unitTab := unitTab

theorem h2q3s7a_sh_eq {F : ℕ} (fam : UnitFam F) (g tau code dg anchor unitTab : ℕ) (f : Fin F)
    (d : Fin ((fam.U f).L+1)) :
    (h2q3s7aVOf fam g tau code dg anchor unitTab).sh f.val d.val = (fam.U f).shellSize d := by
  have hL := fam.hL f
  unfold H2q3s7aV.sh UnitSpec.shellSize h2q3s7aVOf
  simp only [dif_pos f.isLt, hL]

theorem h2q3s7a_valid_iff {F : ℕ} (fam : UnitFam F) (g tau code dg anchor unitTab : ℕ) :
    fam.ValidCls anchor (h2Q3ClsOf fam code) ↔
      (h2q3s7aVOf fam g tau code dg anchor unitTab).allGood F ∧
      (h2q3s7aVOf fam g tau code dg anchor unitTab).tot F = anchor := by
  set V := h2q3s7aVOf fam g tau code dg anchor unitTab with hV
  have hVL : V.L = fam.L := rfl
  have hVF : V.F = F := rfl
  have hrho : ∀ (f : Fin F) (d : Fin ((fam.U f).L+1)),
      fam.clsρ (h2Q3ClsOf fam code) f d = V.rho f.val d.val := fun f d => rfl
  -- goodness
  have hgood : (∀ f d, fam.clsρ (h2Q3ClsOf fam code) f d ≤ (fam.U f).shellSize d) ↔ V.allGood F := by
    constructor
    · intro h f hf e he
      have hL := fam.hL ⟨f, hf⟩
      have := h ⟨f, hf⟩ ⟨e, by rw [hL]; exact he⟩
      rw [hrho, ← h2q3s7a_sh_eq fam g tau code dg anchor unitTab] at this
      exact this
    · intro h f d
      have hL := fam.hL f
      rw [hrho, ← h2q3s7a_sh_eq fam g tau code dg anchor unitTab]
      exact h f.val f.isLt d.val (by rw [hVL, ← hL]; exact d.isLt)
  -- the sums
  have hsum : (∑ f, ∑ d, fam.clsρ (h2Q3ClsOf fam code) f d) =
      ∑ f ∈ Finset.range F, ∑ e ∈ Finset.range (fam.L+1), V.rho f e := by
    rw [← Fin.sum_univ_eq_sum_range (fun f => ∑ e ∈ Finset.range (fam.L+1), V.rho f e) F]
    refine Finset.sum_congr rfl fun f _ => ?_
    have hL := fam.hL f
    rw [← Fin.sum_univ_eq_sum_range (fun e => V.rho f.val e) (fam.L+1)]
    exact Fintype.sum_equiv (finCongr (by rw [hL])) _ _ (fun d => rfl)
  have htot : V.allGood F → V.tot F = ∑ f ∈ Finset.range F, ∑ e ∈ Finset.range (fam.L+1), V.rho f e := by
    intro h
    unfold H2q3s7aV.tot
    refine Finset.sum_congr rfl fun f hf => Finset.sum_congr rfl fun e he => ?_
    unfold H2q3s7aV.grho
    rw [if_pos (h f (Finset.mem_range.mp hf) e (Finset.mem_range.mp he))]
  unfold UnitFam.ValidCls
  rw [hsum]
  constructor
  · rintro ⟨h1, h2⟩
    have hg := hgood.mp h2
    exact ⟨hg, by rw [htot hg]; exact h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [← htot h1]; exact h2, hgood.mpr h1⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P7a: `ctx(g, τ, code, f, u, sc, dg)`, the program and its data

Registers: frame `0 g, 1 τ, 2 code, 3 f, 4 u, 5 sc, 6 dg`; then `7 F, 8 L, 9 NC, 10 unitTab,`
`11 nTab, 12 cat, 13 polTab, 14 row, 15 n, 16 h, 17 a, 18 i, 19 j, 20 catJ, 21 lenJ, 22 catL,`
`23 lenL, 24 dg+f(L+1), 25 d, 26 ρ, 27 shell, 28 m, 29 num, 30 den, 31 num·m, 32 w, 33 k,`
`34 (call results), 35 polTab index, 36 catalog index`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

section Code

variable (menu consts : ℕ)

/-- The globals, the unit row, the menu action, `j` and the catalogs. -/
def h2q3s7aCLoad : Stmt :=
  .set 7 (M (v 0 +' k 1)) ;; .set 8 (M (v 0 +' k 2)) ;; .set 9 (M (v 0 +' k 4)) ;;
  .set 10 (M (v 0 +' k 5)) ;; .set 11 (M (v 0 +' k 6)) ;; .set 12 (M (v 0 +' k 7)) ;;
  .set 13 (M (v 0 +' k 8)) ;;
  .set 14 (v 10 +' (((v 1 *' v 7) +' v 3) *' (v 8 +' k 2))) ;;
  .set 15 (M ((v 11 +' (v 1 *' v 7)) +' v 3)) ;;
  .set 16 (M (v 14)) ;;
  .set 35 (v 13 +' (((((v 1 *' v 9) +' v 2) *' v 7) +' v 3) *' k 2)) ;;
  .set 17 (M (v 35)) ;; .set 18 (M (v 35 +' k 1)) ;;
  .call menu [v 17, v 18, k 0, k 0, v 8] 19 ;;
  .set 36 (v 12 +' (((((v 1 *' v 7) +' v 3) *' (v 8 +' k 1)) +' v 19) *' k 2)) ;;
  .set 20 (M (v 36)) ;; .set 21 (M (v 36 +' k 1)) ;;
  .set 36 (v 12 +' (((((v 1 *' v 7) +' v 3) *' (v 8 +' k 1)) +' v 8) *' k 2)) ;;
  .set 22 (M (v 36)) ;; .set 23 (M (v 36 +' k 1))

/-- The header words `[n, h, L, j, catJ, |cat j|, catL, |cat L|, 0, 0, 0]`. -/
def h2q3s7aCHead : Stmt :=
  .store (v 4) (v 15) ;; .store (v 4 +' k 1) (v 16) ;; .store (v 4 +' k 2) (v 8) ;;
  .store (v 4 +' k 3) (v 19) ;; .store (v 4 +' k 4) (v 20) ;; .store (v 4 +' k 5) (v 21) ;;
  .store (v 4 +' k 6) (v 22) ;; .store (v 4 +' k 7) (v 23) ;; .store (v 4 +' k 8) (k 0) ;;
  .store (v 4 +' k 9) (k 0) ;; .store (v 4 +' k 10) (k 0) ;;
  .set 24 (v 6 +' (v 3 *' (v 8 +' k 1)))

/-- `w_d` for `d ≥ j`. -/
def h2q3s7aCW : Stmt :=
  .set 28 (v 27 -' v 26) ;;
  .call menu [v 17, v 18, k 1, v 25 -' v 19, v 8] 29 ;;
  .call menu [v 17, v 18, k 2, v 25 -' v 19, v 8] 30 ;;
  .set 31 (v 29 *' v 28) ;;
  .set 32 (k 0) ;;
  Stmt.for 33 (v 28) (h2q3s7aWStep 33 31 30 32)

/-- Shell `d`: `ρ_d`, `sizes d`, `w_d`. -/
def h2q3s7aCCell : Stmt :=
  .set 26 (M (v 24 +' v 25)) ;;
  .store ((v 4 +' k 11) +' v 25) (v 26) ;;
  .store ((((v 4 +' k 11) +' (v 8 +' k 1)) +' (v 8 +' k 1)) +' v 25) (M ((v 14 +' k 1) +' v 25)) ;;
  .ite (v 25 <' v 8) (.set 27 (M ((v 14 +' v 25) +' k 2) -' M ((v 14 +' v 25) +' k 1)))
    (.set 27 (M (v 14) -' M ((v 14 +' v 8) +' k 1))) ;;
  .ite (v 25 <' v 19) (.set 32 (k 0)) (h2q3s7aCW menu) ;;
  .store (((v 4 +' k 11) +' (v 8 +' k 1)) +' v 25) (v 32)

def h2q3s7aCtxBody : Stmt :=
  h2q3s7aCLoad menu ;; h2q3s7aCHead ;;
  Stmt.for 25 (v 8 +' k 1) (h2q3s7aCCell menu) ;;
  .call consts [v 4, v 5] 34 ;;
  .set 0 (k 0)

end Code

end

end Frontier
end APSPResearch

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

/-- The values `ctx` reads and computes. -/
structure H2q3s7aC where
  g : ℕ
  tau : ℕ
  code : ℕ
  f : ℕ
  u : ℕ
  sc : ℕ
  dg : ℕ
  F : ℕ
  L : ℕ
  NC : ℕ
  unitTab : ℕ
  nTab : ℕ
  cat : ℕ
  polTab : ℕ
  n : ℕ
  h : ℕ
  a : ℕ
  i : ℕ
  j : ℕ
  catJ : ℕ
  lenJ : ℕ
  catL : ℕ
  lenL : ℕ
  sz : ℕ → ℕ
  rho : ℕ → ℕ
  num : ℕ → ℕ
  den : ℕ → ℕ
  top : ℕ

namespace H2q3s7aC

variable (E : H2q3s7aC)

def row : ℕ := E.unitTab+(E.tau*E.F+E.f)*(E.L+2)
def pidx : ℕ := E.polTab+(((E.tau*E.NC+E.code)*E.F)+E.f)*2
def cJ : ℕ := E.cat+(((E.tau*E.F+E.f)*(E.L+1))+E.j)*2
def cL : ℕ := E.cat+(((E.tau*E.F+E.f)*(E.L+1))+E.L)*2
def sh (d : ℕ) : ℕ := if d < E.L then E.sz (d+1)-E.sz d else E.h-E.sz E.L
def w (d : ℕ) : ℕ :=
  if E.j ≤ d then min (E.num (d-E.j)*(E.sh d-E.rho d)/E.den (d-E.j)) (E.sh d-E.rho d) else 0

/-- Registers `0 … 23` after the loads. -/
def vals : List ℕ := [E.g, E.tau, E.code, E.f, E.u, E.sc, E.dg, E.F, E.L, E.NC, E.unitTab, E.nTab,
  E.cat, E.polTab, E.row, E.n, E.h, E.a, E.i, E.j, E.catJ, E.lenJ, E.catL, E.lenL]

def LRegs (loc : ℕ → ℤ) : Prop := ∀ y, y < 24 → loc y = ((E.vals.getD y 0 : ℕ) : ℤ)

theorem LRegs.get {E : H2q3s7aC} {loc : ℕ → ℤ} (h : E.LRegs loc) (y : ℕ) (hy : y < 24) {z : ℕ}
    (hz : E.vals.getD y 0 = z) : loc y = (z : ℤ) := by rw [h y hy, hz]

theorem LRegs.frame {E : H2q3s7aC} {loc loc' : ℕ → ℤ} (h : E.LRegs loc)
    (ho : ∀ y, y < 24 → loc' y = loc y) : E.LRegs loc' := fun y hy => by rw [ho y hy]; exact h y hy

/-- What the loads read (all below `top ≤ u`), and the menu answers. -/
structure LMem (lim : Limits) (μ : ℕ → ℤ) (r : Set ℤ) : Prop where
  g1 : μ (E.g+1) = E.F
  g2 : μ (E.g+2) = E.L
  g4 : μ (E.g+4) = E.NC
  g5 : μ (E.g+5) = E.unitTab
  g6 : μ (E.g+6) = E.nTab
  g7 : μ (E.g+7) = E.cat
  g8 : μ (E.g+8) = E.polTab
  gl : ∀ t, t < 10 → ((E.g+t : ℕ) : ℤ) ∈ r
  gS : E.g+10 ≤ E.top
  nv : μ (E.nTab+E.tau*E.F+E.f) = E.n
  nl : ((E.nTab+E.tau*E.F+E.f : ℕ) : ℤ) ∈ r
  nS : E.nTab+E.tau*E.F+E.f < E.top
  hv : μ E.row = E.h
  szv : ∀ t, t ≤ E.L → μ (E.row+1+t) = E.sz t
  rowl : ∀ t, t < E.L+2 → ((E.row+t : ℕ) : ℤ) ∈ r
  rowS : E.row+(E.L+2) ≤ E.top
  pa : μ E.pidx = E.a
  pi : μ (E.pidx+1) = E.i
  pl : ∀ t, t < 2 → ((E.pidx+t : ℕ) : ℤ) ∈ r
  pS : E.pidx+2 ≤ E.top
  cJv : μ E.cJ = E.catJ
  cJl : μ (E.cJ+1) = E.lenJ
  cJL : ∀ t, t < 2 → ((E.cJ+t : ℕ) : ℤ) ∈ r
  cJS : E.cJ+2 ≤ E.top
  cLv : μ E.cL = E.catL
  cLl : μ (E.cL+1) = E.lenL
  cLL : ∀ t, t < 2 → ((E.cL+t : ℕ) : ℤ) ∈ r
  cLS : E.cL+2 ≤ E.top
  rv : ∀ t, t ≤ E.L → μ (E.dg+E.f*(E.L+1)+t) = E.rho t
  rl : ∀ t, t ≤ E.L → ((E.dg+E.f*(E.L+1)+t : ℕ) : ℤ) ∈ r
  rS : E.dg+E.f*(E.L+1)+(E.L+1) ≤ E.top

end H2q3s7aC

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P7a: `ctx`, the loads
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

namespace H2q3s7aC

/-- Registers below `k` hold their final values. -/
def Pref (E : H2q3s7aC) (k : ℕ) (loc : ℕ → ℤ) : Prop :=
  ∀ y, y < k → loc y = ((E.vals.getD y 0 : ℕ) : ℤ)

theorem Pref.get {E : H2q3s7aC} {k : ℕ} {loc : ℕ → ℤ} (h : E.Pref k loc) (y : ℕ) (hy : y < k)
    {z : ℕ} (hz : E.vals.getD y 0 = z) : loc y = (z : ℤ) := by rw [h y hy, hz]

theorem Pref.set {E : H2q3s7aC} {k : ℕ} {loc loc' : ℕ → ℤ} (h : E.Pref k loc)
    (hk : loc' k = ((E.vals.getD k 0 : ℕ) : ℤ)) (ho : ∀ y, y ≠ k → loc' y = loc y) :
    E.Pref (k+1) loc' := fun y hy => by
  rcases Nat.lt_succ_iff_lt_or_eq.mp hy with h' | h'
  · rw [ho y (by omega)]; exact h y h'
  · subst h'; exact hk

theorem Pref.keep {E : H2q3s7aC} {k x : ℕ} {loc loc' : ℕ → ℤ} (h : E.Pref k loc) (hx : k ≤ x)
    (ho : ∀ y, y ≠ x → loc' y = loc y) : E.Pref k loc' := fun y hy => by
  rw [ho y (by omega)]; exact h y hy

end H2q3s7aC

namespace H2q3s5

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3s7a_cload {E : H2q3s7aC} {menu Tm : ℕ} {μ : ℕ → ℤ} {r : Set ℤ} (hS : Std lim)
    (hM : E.LMem lim μ r) (hTop : E.top ≤ lim.space) (hdep : d < lim.depth) (hf : E.f < E.F)
    (hjL : E.j ≤ E.L)
    (hmenu : IMeets lim P menu (d+1) [(E.a : ℤ),(E.i : ℤ),((0 : ℕ) : ℤ),((0 : ℕ) : ℤ),(E.L : ℤ)] μ r Tm
      (fun ret μ' r' => ret = (E.j : ℤ) ∧ μ' = μ ∧ r' = r))
    {σ : State} (h0 : σ.loc 0 = E.g) (h1 : σ.loc 1 = E.tau) (h2 : σ.loc 2 = E.code)
    (h3 : σ.loc 3 = E.f) (h4 : σ.loc 4 = E.u) (h5 : σ.loc 5 = E.sc) (h6 : σ.loc 6 = E.dg)
    (hm : σ.mem = μ) :
    IEnds lim P d (h2q3s7aCLoad menu) σ r (Tm+800) fun σ' r' =>
      E.LRegs σ'.loc ∧ σ'.mem = μ ∧ r' = r := by
  have hw := hS.const_le
  have hsp := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsp
  have hrow : E.row = E.unitTab+(E.tau*E.F+E.f)*(E.L+2) := rfl
  have hpidx : E.pidx = E.polTab+(((E.tau*E.NC+E.code)*E.F)+E.f)*2 := rfl
  have hcJ : E.cJ = E.cat+(((E.tau*E.F+E.f)*(E.L+1))+E.j)*2 := rfl
  have hcL : E.cL = E.cat+(((E.tau*E.F+E.f)*(E.L+1))+E.L)*2 := rfl
  have rS := hM.rowS
  have pS := hM.pS
  have cJS := hM.cJS
  have cLS := hM.cLS
  have gS := hM.gS
  have nS := hM.nS
  have k1 : E.tau*E.F+E.f ≤ (E.tau*E.F+E.f)*(E.L+2) := Nat.le_mul_of_pos_right _ (by omega)
  have k2 : E.tau*E.NC+E.code ≤ (E.tau*E.NC+E.code)*E.F := Nat.le_mul_of_pos_right _ (by omega)
  have k3 : E.tau*E.F+E.f ≤ (E.tau*E.F+E.f)*(E.L+1) := Nat.le_mul_of_pos_right _ (by omega)
  unfold h2q3s7aCLoad
  -- the globals
  refine IEnds.setI (IPR.load (z := E.g+1) (w := (E.F : ℤ)) (IPR.addN (IPR.var h0)
    (IPR.const (n := 1) (by push_cast; omega)) (cS _ (by omega))) (by omega) (by rw [hm]; exact hM.g1)
    (hM.gl 1 (by omega))) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun σ7 a7 o7 m7 => ?_
  have h0' : σ7.loc 0 = E.g := by rw [o7 0 (by decide)]; exact h0
  refine IEnds.setI (IPR.load (z := E.g+2) (w := (E.L : ℤ)) (IPR.addN (IPR.var h0')
    (IPR.const (n := 2) (by push_cast; omega)) (cS _ (by omega))) (by omega)
    (by rw [m7, hm]; exact hM.g2) (hM.gl 2 (by omega))) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)
    fun σ8 a8 o8 m8 => ?_
  have h0'' : σ8.loc 0 = E.g := by rw [o8 0 (by decide)]; exact h0'
  refine IEnds.setI (IPR.load (z := E.g+4) (w := (E.NC : ℤ)) (IPR.addN (IPR.var h0'')
    (IPR.const (n := 4) (by push_cast; omega)) (cS _ (by omega))) (by omega)
    (by rw [m8, m7, hm]; exact hM.g4) (hM.gl 4 (by omega))) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)
    fun σ9 a9 o9 m9 => ?_
  have q0 : σ9.loc 0 = E.g := by rw [o9 0 (by decide)]; exact h0''
  refine IEnds.setI (IPR.load (z := E.g+5) (w := (E.unitTab : ℤ)) (IPR.addN (IPR.var q0)
    (IPR.const (n := 5) (by push_cast; omega)) (cS _ (by omega))) (by omega)
    (by rw [m9, m8, m7, hm]; exact hM.g5) (hM.gl 5 (by omega))) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)
    fun σ10 a10 o10 m10 => ?_
  have q0' : σ10.loc 0 = E.g := by rw [o10 0 (by decide)]; exact q0
  refine IEnds.setI (IPR.load (z := E.g+6) (w := (E.nTab : ℤ)) (IPR.addN (IPR.var q0')
    (IPR.const (n := 6) (by push_cast; omega)) (cS _ (by omega))) (by omega)
    (by rw [m10, m9, m8, m7, hm]; exact hM.g6) (hM.gl 6 (by omega))) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)
    fun σ11 a11 o11 m11 => ?_
  have q0'' : σ11.loc 0 = E.g := by rw [o11 0 (by decide)]; exact q0'
  refine IEnds.setI (IPR.load (z := E.g+7) (w := (E.cat : ℤ)) (IPR.addN (IPR.var q0'')
    (IPR.const (n := 7) (by push_cast; omega)) (cS _ (by omega))) (by omega)
    (by rw [m11, m10, m9, m8, m7, hm]; exact hM.g7) (hM.gl 7 (by omega)))
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun σ12 a12 o12 m12 => ?_
  have q0''' : σ12.loc 0 = E.g := by rw [o12 0 (by decide)]; exact q0''
  refine IEnds.setI (IPR.load (z := E.g+8) (w := (E.polTab : ℤ)) (IPR.addN (IPR.var q0''')
    (IPR.const (n := 8) (by push_cast; omega)) (cS _ (by omega))) (by omega)
    (by rw [m12, m11, m10, m9, m8, m7, hm]; exact hM.g8) (hM.gl 8 (by omega)))
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun σ13 a13 o13 m13 => ?_
  have hm13 : σ13.mem = μ := by rw [m13, m12, m11, m10, m9, m8, m7, hm]
  -- the frame registers and the globals at σ13
  have f13 : ∀ y, y < 7 → σ13.loc y = σ.loc y := fun y hy => by
    rw [o13 y (by omega), o12 y (by omega), o11 y (by omega), o10 y (by omega), o9 y (by omega),
      o8 y (by omega), o7 y (by omega)]
  have e1 : σ13.loc 1 = E.tau := by rw [f13 1 (by decide)]; exact h1
  have e2 : σ13.loc 2 = E.code := by rw [f13 2 (by decide)]; exact h2
  have e3 : σ13.loc 3 = E.f := by rw [f13 3 (by decide)]; exact h3
  have e7 : σ13.loc 7 = E.F := by
    rw [o13 7 (by decide), o12 7 (by decide), o11 7 (by decide), o10 7 (by decide), o9 7 (by decide),
      o8 7 (by decide)]; exact a7
  have e8 : σ13.loc 8 = E.L := by
    rw [o13 8 (by decide), o12 8 (by decide), o11 8 (by decide), o10 8 (by decide), o9 8 (by decide)]
    exact a8
  have e9 : σ13.loc 9 = E.NC := by
    rw [o13 9 (by decide), o12 9 (by decide), o11 9 (by decide), o10 9 (by decide)]; exact a9
  have e10 : σ13.loc 10 = E.unitTab := by
    rw [o13 10 (by decide), o12 10 (by decide), o11 10 (by decide)]; exact a10
  have e11 : σ13.loc 11 = E.nTab := by rw [o13 11 (by decide), o12 11 (by decide)]; exact a11
  have e12 : σ13.loc 12 = E.cat := by rw [o13 12 (by decide)]; exact a12
  have e13 : σ13.loc 13 = E.polTab := a13
  have p14 : E.Pref 14 σ13.loc := by
    intro y hy
    interval_cases y
    · rw [f13 0 (by decide)]; exact h0
    · exact e1
    · exact e2
    · exact e3
    · rw [f13 4 (by decide)]; exact h4
    · rw [f13 5 (by decide)]; exact h5
    · rw [f13 6 (by decide)]; exact h6
    · exact e7
    · exact e8
    · exact e9
    · exact e10
    · exact e11
    · exact e12
    · exact e13
  -- row, n, h
  refine IEnds.setI (z := ((E.row : ℕ) : ℤ)) (IPR.addN (IPR.var e10) (IPR.mulN (IPR.addN
    (IPR.mulN (IPR.var e1) (IPR.var e7) (cS _ (by omega))) (IPR.var e3) (cS _ (by omega)))
    (IPR.addN (IPR.var e8) (IPR.const (n := 2) (by push_cast; omega)) (cS _ (by omega)))
    (cS _ (by omega))) (cS _ (by omega))) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun σ14 a14 o14 m14 => ?_
  have p15 := p14.set a14 o14
  refine IEnds.setI (IPR.load (z := E.nTab+E.tau*E.F+E.f) (w := (E.n : ℤ)) (IPR.addN (IPR.addN
    (IPR.var (p15.get 11 (by decide) rfl)) (IPR.mulN (IPR.var (p15.get 1 (by decide) rfl))
      (IPR.var (p15.get 7 (by decide) rfl)) (cS _ (by omega))) (cS _ (by omega)))
    (IPR.var (p15.get 3 (by decide) rfl)) (cS _ (by omega))) (by omega)
    (by rw [m14, hm13]; exact hM.nv) hM.nl) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun σ15 a15 o15 m15 => ?_
  have p16 := p15.set a15 o15
  refine IEnds.setI (IPR.load (z := E.row) (w := (E.h : ℤ)) (IPR.var (p16.get 14 (by decide) rfl))
    (by omega) (by rw [m15, m14, hm13]; exact hM.hv) (by simpa using hM.rowl 0 (by omega)))
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun σ16 a16 o16 m16 => ?_
  have p17 := p16.set a16 o16
  have hm16 : σ16.mem = μ := by rw [m16, m15, m14, hm13]
  -- the policy entry
  have k4 : E.tau*E.NC ≤ E.tau*E.NC+E.code := Nat.le_add_right _ _
  refine IEnds.setI (z := ((E.pidx : ℕ) : ℤ)) (IPR.addN (IPR.var (p17.get 13 (by decide) rfl))
    (IPR.mulN (IPR.addN (IPR.mulN (IPR.addN (IPR.mulN (IPR.var (p17.get 1 (by decide) rfl))
      (IPR.var (p17.get 9 (by decide) rfl)) (cS _ (by omega))) (IPR.var (p17.get 2 (by decide) rfl))
      (cS _ (by omega))) (IPR.var (p17.get 7 (by decide) rfl)) (cS _ (by omega)))
      (IPR.var (p17.get 3 (by decide) rfl)) (cS _ (by omega)))
      (IPR.const (n := 2) (by push_cast; omega)) (cS _ (by omega))) (cS _ (by omega)))
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun σ35 a35 o35 m35 => ?_
  have p17' := p17.keep (by omega : 17 ≤ 35) o35
  refine IEnds.setI (IPR.load (z := E.pidx) (w := (E.a : ℤ)) (IPR.var a35) (by omega)
    (by rw [m35, hm16]; exact hM.pa) (by simpa using hM.pl 0 (by omega)))
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun σ17 a17 o17 m17 => ?_
  have p18 := p17'.set a17 o17
  refine IEnds.setI (IPR.load (z := E.pidx+1) (w := (E.i : ℤ)) (IPR.addN
    (IPR.var (by rw [o17 35 (by decide)]; exact a35)) (IPR.const (n := 1) (by push_cast; omega))
    (cS _ (by omega))) (by omega) (by rw [m17, m35, hm16]; exact hM.pi) (hM.pl 1 (by omega)))
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun σ18 a18 o18 m18 => ?_
  have p19 := p18.set a18 o18
  have hm18 : σ18.mem = μ := by rw [m18, m17, m35, hm16]
  -- `j`
  refine IEnds.callI (by rw [hm18]; exact hmenu)
    (.cons (IPR.var (p19.get 17 (by decide) rfl)) (.cons (IPR.var (p19.get 18 (by decide) rfl))
      (.cons (IPR.const (by push_cast; omega)) (.cons (IPR.const (by push_cast; omega))
      (.cons (IPR.var (p19.get 8 (by decide) rfl)) .nil))))) hdep
    (by simp only [List.map_cons, List.map_nil, Expr.cost, List.sum_cons, List.sum_nil]; omega) ?_
  rintro ret μ19 r19 ⟨hret, hμ19, hr19⟩ σ19' b19 ob mb
  subst hr19
  have p20 := p19.set (by rw [b19, hret]; rfl) ob
  have hm19 : σ19'.mem = μ := by rw [mb, hμ19]
  -- the catalogs
  refine IEnds.setI (z := ((E.cJ : ℕ) : ℤ)) (IPR.addN (IPR.var (p20.get 12 (by decide) rfl))
    (IPR.mulN (IPR.addN (IPR.mulN (IPR.addN (IPR.mulN (IPR.var (p20.get 1 (by decide) rfl))
      (IPR.var (p20.get 7 (by decide) rfl)) (cS _ (by omega))) (IPR.var (p20.get 3 (by decide) rfl))
      (cS _ (by omega))) (IPR.addN (IPR.var (p20.get 8 (by decide) rfl))
        (IPR.const (n := 1) (by push_cast; omega)) (cS _ (by omega))) (cS _ (by omega)))
      (IPR.var (p20.get 19 (by decide) rfl)) (cS _ (by omega)))
      (IPR.const (n := 2) (by push_cast; omega)) (cS _ (by omega))) (cS _ (by omega)))
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun σ36 a36 o36 m36 => ?_
  have p20' := p20.keep (by omega : 20 ≤ 36) o36
  refine IEnds.setI (IPR.load (z := E.cJ) (w := (E.catJ : ℤ)) (IPR.var a36) (by omega)
    (by rw [m36, hm19]; exact hM.cJv) (by simpa using hM.cJL 0 (by omega)))
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun σ20 a20 o20 m20 => ?_
  have p21 := p20'.set a20 o20
  refine IEnds.setI (IPR.load (z := E.cJ+1) (w := (E.lenJ : ℤ)) (IPR.addN
    (IPR.var (by rw [o20 36 (by decide)]; exact a36)) (IPR.const (n := 1) (by push_cast; omega))
    (cS _ (by omega))) (by omega) (by rw [m20, m36, hm19]; exact hM.cJl) (hM.cJL 1 (by omega)))
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun σ21 a21 o21 m21 => ?_
  have p22 := p21.set a21 o21
  have hm21 : σ21.mem = μ := by rw [m21, m20, m36, hm19]
  refine IEnds.setI (z := ((E.cL : ℕ) : ℤ)) (IPR.addN (IPR.var (p22.get 12 (by decide) rfl))
    (IPR.mulN (IPR.addN (IPR.mulN (IPR.addN (IPR.mulN (IPR.var (p22.get 1 (by decide) rfl))
      (IPR.var (p22.get 7 (by decide) rfl)) (cS _ (by omega))) (IPR.var (p22.get 3 (by decide) rfl))
      (cS _ (by omega))) (IPR.addN (IPR.var (p22.get 8 (by decide) rfl))
        (IPR.const (n := 1) (by push_cast; omega)) (cS _ (by omega))) (cS _ (by omega)))
      (IPR.var (p22.get 8 (by decide) rfl)) (cS _ (by omega)))
      (IPR.const (n := 2) (by push_cast; omega)) (cS _ (by omega))) (cS _ (by omega)))
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun σ36' b36 q36 n36 => ?_
  have p22' := p22.keep (by omega : 22 ≤ 36) q36
  refine IEnds.setI (IPR.load (z := E.cL) (w := (E.catL : ℤ)) (IPR.var b36) (by omega)
    (by rw [n36, hm21]; exact hM.cLv) (by simpa using hM.cLL 0 (by omega)))
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun σ22 a22 o22 m22 => ?_
  have p23 := p22'.set a22 o22
  refine IEnds.setL (IPR.load (z := E.cL+1) (w := (E.lenL : ℤ)) (IPR.addN
    (IPR.var (by rw [o22 36 (by decide)]; exact b36)) (IPR.const (n := 1) (by push_cast; omega))
    (cS _ (by omega))) (by omega) (by rw [m22, n36, hm21]; exact hM.cLl) (hM.cLL 1 (by omega)))
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun σ23 a23 o23 m23 => ⟨p23.set a23 o23, ?_, rfl⟩
  rw [m23, m22, n36, hm21]

end H2q3s5

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P7a: `ctx`, the header words
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

namespace H2q3s7aC

variable (E : H2q3s7aC)

/-- The header words. -/
def hdr : List ℕ := [E.n, E.h, E.L, E.j, E.catJ, E.lenJ, E.catL, E.lenL, 0, 0, 0]

/-- The context word at offset `o` (with `K = tK = tR = 0`). -/
def tv (o : ℕ) : ℕ :=
  if o < 11 then E.hdr.getD o 0
  else if o < 11+(E.L+1) then E.rho (o-11)
  else if o < 11+2*(E.L+1) then E.w (o-11-(E.L+1))
  else E.sz (o-11-2*(E.L+1))

/-- The offsets in `D` are written and live; everything else is as in `μ0`. -/
def Done (μ0 : ℕ → ℤ) (r0 : Set ℤ) (D : ℕ → Prop) (mem : ℕ → ℤ) (r : Set ℤ) : Prop :=
  r0 ⊆ r ∧ (∀ o, D o → ((E.u+o : ℕ) : ℤ) ∈ r ∧ mem (E.u+o) = (E.tv o : ℤ)) ∧
    ∀ y, (∀ o, D o → y ≠ E.u+o) → mem y = μ0 y

theorem Done.step {E : H2q3s7aC} {μ0 : ℕ → ℤ} {r0 : Set ℤ} {D D' : ℕ → Prop} {mem mem' : ℕ → ℤ}
    {r : Set ℤ} {o b : ℕ} (h : E.Done μ0 r0 D mem r) (hb : b = E.u+o)
    (hD : ∀ o', D' o' ↔ D o' ∨ o' = o)
    (hv : mem' b = (E.tv o : ℤ)) (ho : ∀ y, y ≠ b → mem' y = mem y) :
    E.Done μ0 r0 D' mem' (insert (b : ℤ) r) := by
  subst hb
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun z hz => Set.mem_insert_of_mem _ (h1 hz), fun o' ho' => ?_, fun y hy => ?_⟩
  · rcases (hD o').mp ho' with h' | h'
    · by_cases e : E.u+o' = E.u+o
      · have : o' = o := by omega
        subst this
        exact ⟨Set.mem_insert _ _, hv⟩
      · exact ⟨Set.mem_insert_of_mem _ (h2 o' h').1, by rw [ho _ e]; exact (h2 o' h').2⟩
    · subst h'; exact ⟨Set.mem_insert _ _, hv⟩
  · rw [ho y (hy o ((hD o).mpr (Or.inr rfl))), h3 y fun o' h' => hy o' ((hD o').mpr (Or.inl h'))]

theorem Done.congr {E : H2q3s7aC} {μ0 : ℕ → ℤ} {r0 : Set ℤ} {D D' : ℕ → Prop} {mem : ℕ → ℤ}
    {r : Set ℤ} (h : E.Done μ0 r0 D mem r) (hD : ∀ o, D' o ↔ D o) : E.Done μ0 r0 D' mem r :=
  ⟨h.1, fun o ho => h.2.1 o ((hD o).mp ho), fun y hy => h.2.2 y fun o ho => hy o ((hD o).mpr ho)⟩

theorem Done.init (E : H2q3s7aC) (μ0 : ℕ → ℤ) (r0 : Set ℤ) :
    E.Done μ0 r0 (fun _ => False) μ0 r0 :=
  ⟨fun _ h => h, fun _ h => h.elim, fun _ _ => rfl⟩

end H2q3s7aC

namespace H2q3s5

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3s7a_chead {E : H2q3s7aC} {σ : State} {r : Set ℤ} (hS : Std lim)
    (hR : E.LRegs σ.loc) (hU : E.u+11 ≤ lim.space) (hw24 : E.dg+E.f*(E.L+1) ≤ lim.space) (hL1 : E.L+1 ≤ lim.space) :
    IEnds lim P d h2q3s7aCHead σ r 200 fun σ' r' =>
      E.LRegs σ'.loc ∧ σ'.loc 24 = ((E.dg+E.f*(E.L+1) : ℕ) : ℤ) ∧
      E.Done σ.mem r (fun o => o < 11) σ'.mem r' := by
  have hw := hS.const_le
  have hsp := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsp
  have l4 : σ.loc 4 = (E.u : ℤ) := hR.get 4 (by decide) rfl
  have tvk : ∀ t, t < 11 → E.tv t = E.hdr.getD t 0 := fun t ht => if_pos ht
  have hD0 := H2q3s7aC.Done.init E σ.mem r
  -- one header store
  have st : ∀ (t : ℕ) (σ' : State) (r' : Set ℤ) (e : Expr) (rest : Stmt) (T : ℕ)
      (Q : State → Set ℤ → Prop), σ'.loc = σ.loc → t < 11 → IPR lim σ' r' e (E.tv t : ℤ) →
      e.cost ≤ 1 →
      E.Done σ.mem r (fun o => o < t) σ'.mem r' →
      (∀ σ'' : State, σ''.loc = σ.loc → E.Done σ.mem r (fun o => o < t+1) σ''.mem
        (insert ((E.u+t : ℕ) : ℤ) r') → IEnds lim P d rest σ'' (insert ((E.u+t : ℕ) : ℤ) r') (T-10) Q) →
      10 ≤ T → IEnds lim P d (.store (v 4 +' k t) e ;; rest) σ' r' T Q := by
    intro t σ' r' e rest T Q hl ht he hc hD h hT
    refine IEnds.storeI (b := E.u+t) (IPR.addN (IPR.var (by rw [hl]; exact l4))
      (IPR.const (n := t) (by push_cast; omega)) (cS _ (by omega))) he (by omega)
      (by simp only [Expr.cost]; omega) fun σ'' e1 e2 e3 => ?_
    exact (h σ'' (by rw [e1, hl]) (hD.step rfl (fun o' => by beta_reduce; omega) e2 e3)).mono
      (by simp only [Expr.cost]; omega) (fun _ _ h => h)
  have vr : ∀ (σ' : State) (r' : Set ℤ) (y t : ℕ), σ'.loc = σ.loc → y < 24 → t < 11 →
      E.vals.getD y 0 = E.hdr.getD t 0 → IPR lim σ' r' (v y) (E.tv t : ℤ) :=
    fun σ' r' y t hl hy ht e => IPR.var (by rw [hl, hR.get y hy rfl, tvk t ht, e])
  have z0 : ∀ (σ' : State) (r' : Set ℤ) (t : ℕ), 8 ≤ t → t < 11 →
      IPR lim σ' r' (k 0) (E.tv t : ℤ) := fun σ' r' t h1 h2 => by
    have : E.tv t = 0 := by
      rw [tvk t h2]; interval_cases t <;> rfl
    rw [this]; exact IPR.const (by push_cast; omega)
  unfold h2q3s7aCHead
  refine IEnds.storeI (b := E.u+0) (IPR.var l4) (vr σ r 15 0 rfl (by decide) (by decide) rfl)
    (by omega) (by simp only [Expr.cost]; omega) fun σ1 e1 e2 e3 => ?_
  have d1 := hD0.step (D' := fun o => o < 0+1) (o := 0) rfl (fun o' => by beta_reduce; simp) e2 e3
  refine st 1 σ1 _ _ _ _ _ e1 (by decide) (vr σ1 _ 16 1 e1 (by decide) (by decide) rfl)
    (by simp [Expr.cost]) d1 (fun σ2 l2 d2 => ?_) (by simp only [Expr.cost]; omega)
  refine st 2 σ2 _ _ _ _ _ l2 (by decide) (vr σ2 _ 8 2 l2 (by decide) (by decide) rfl)
    (by simp [Expr.cost]) d2 (fun σ3 l3 d3 => ?_) (by simp only [Expr.cost]; omega)
  refine st 3 σ3 _ _ _ _ _ l3 (by decide) (vr σ3 _ 19 3 l3 (by decide) (by decide) rfl)
    (by simp [Expr.cost]) d3 (fun σ4 l4' d4 => ?_) (by simp only [Expr.cost]; omega)
  refine st 4 σ4 _ _ _ _ _ l4' (by decide) (vr σ4 _ 20 4 l4' (by decide) (by decide) rfl)
    (by simp [Expr.cost]) d4 (fun σ5 l5 d5 => ?_) (by simp only [Expr.cost]; omega)
  refine st 5 σ5 _ _ _ _ _ l5 (by decide) (vr σ5 _ 21 5 l5 (by decide) (by decide) rfl)
    (by simp [Expr.cost]) d5 (fun σ6 l6 d6 => ?_) (by simp only [Expr.cost]; omega)
  refine st 6 σ6 _ _ _ _ _ l6 (by decide) (vr σ6 _ 22 6 l6 (by decide) (by decide) rfl)
    (by simp [Expr.cost]) d6 (fun σ7 l7 d7 => ?_) (by simp only [Expr.cost]; omega)
  refine st 7 σ7 _ _ _ _ _ l7 (by decide) (vr σ7 _ 23 7 l7 (by decide) (by decide) rfl)
    (by simp [Expr.cost]) d7 (fun σ8 l8 d8 => ?_) (by simp only [Expr.cost]; omega)
  refine st 8 σ8 _ _ _ _ _ l8 (by decide) (z0 σ8 _ 8 (by decide) (by decide))
    (by simp [Expr.cost]) d8 (fun σ9 l9 d9 => ?_) (by simp only [Expr.cost]; omega)
  refine st 9 σ9 _ _ _ _ _ l9 (by decide) (z0 σ9 _ 9 (by decide) (by decide))
    (by simp [Expr.cost]) d9 (fun σ10 l10 d10 => ?_) (by simp only [Expr.cost]; omega)
  refine st 10 σ10 _ _ _ _ _ l10 (by decide) (z0 σ10 _ 10 (by decide) (by decide))
    (by simp [Expr.cost]) d10 (fun σ11 l11 d11 => ?_) (by simp only [Expr.cost]; omega)
  have g : ∀ y, y < 24 → σ11.loc y = ((E.vals.getD y 0 : ℕ) : ℤ) := fun y hy => by
    rw [l11]; exact hR y hy
  have q6 : σ11.loc 6 = (E.dg : ℤ) := by rw [l11]; exact hR.get 6 (by decide) rfl
  have q3 : σ11.loc 3 = (E.f : ℤ) := by rw [l11]; exact hR.get 3 (by decide) rfl
  have q8 : σ11.loc 8 = (E.L : ℤ) := by rw [l11]; exact hR.get 8 (by decide) rfl
  refine IEnds.setL (IPR.addN (IPR.var q6) (IPR.mulN (IPR.var q3)
    (IPR.addN (IPR.var q8) (IPR.const (n := 1) (by push_cast; omega))
      (cS _ hL1)) (cS _ (by omega))) (cS _ hw24)) (by simp only [Expr.cost]; omega)
    fun σ' a1 o1 m1 => ⟨fun y hy => by rw [o1 y (by omega)]; exact g y hy, a1, ?_⟩
  rw [m1]; exact d11

end H2q3s5

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P7a: `ctx`, one shell (`ρ_d`, `sizes d`, `w_d`)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section


/-- The offsets written after `e` shells. -/
def h2q3s7aCellD (L e o : ℕ) : Prop :=
  o < 11 ∨ (11 ≤ o ∧ o < 11+e) ∨ (11+(L+1) ≤ o ∧ o < 11+(L+1)+e) ∨
    (11+2*(L+1) ≤ o ∧ o < 11+2*(L+1)+e)

theorem h2q3s7a_tv_rho (E : H2q3s7aC) (e : ℕ) (he : e ≤ E.L) : E.tv (11+e) = E.rho e := by
  unfold H2q3s7aC.tv; rw [if_neg (by omega), if_pos (by omega)]; congr 1; omega

theorem h2q3s7a_tv_w (E : H2q3s7aC) (e : ℕ) (he : e ≤ E.L) :
    E.tv (11+(E.L+1)+e) = E.w e := by
  unfold H2q3s7aC.tv; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; congr 1; omega

theorem h2q3s7a_tv_sz (E : H2q3s7aC) (e : ℕ) : E.tv (11+2*(E.L+1)+e) = E.sz e := by
  unfold H2q3s7aC.tv; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; congr 1; omega

/-- The facts one shell needs. -/
structure H2q3s7aCPure (E : H2q3s7aC) (lim : Limits) : Prop where
  mono : ∀ t, t < E.L → E.sz t ≤ E.sz (t+1)
  hsz : E.sz E.L ≤ E.h
  good : ∀ t, t ≤ E.L → E.rho t ≤ E.sh t
  den : ∀ t, 1 ≤ E.den t
  wd : ∀ t, (((E.num t+E.den t+1)*E.h : ℕ) : ℤ) ≤ lim.word

theorem h2q3s7a_sz_le_h {E : H2q3s7aC} {lim : Limits} (hp : H2q3s7aCPure E lim) (t : ℕ)
    (ht : t ≤ E.L) : E.sz t ≤ E.h := by
  have : ∀ m, m ≤ E.L → E.sz (E.L-m) ≤ E.sz E.L := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have := hp.mono (E.L-(m+1)) (by omega)
      rw [show E.L-(m+1)+1 = E.L-m by omega] at this
      exact this.trans (ih (by omega))
  have h1 := this (E.L-t) (by omega)
  rw [show E.L-(E.L-t) = t by omega] at h1
  exact h1.trans hp.hsz

theorem h2q3s7a_sh_le_h {E : H2q3s7aC} {lim : Limits} (hp : H2q3s7aCPure E lim) (e : ℕ)
    (he : e ≤ E.L) : E.sh e ≤ E.h := by
  unfold H2q3s7aC.sh
  split_ifs with h
  · have := h2q3s7a_sz_le_h hp (e+1) (by omega)
    omega
  · omega

namespace H2q3s5

variable {lim : Limits} {P : Program} {d : ℕ}

/-- `w_d` for `j ≤ d`. -/
theorem h2q3s7a_cw {E : H2q3s7aC} {menu Tm e : ℕ} {σ : State} {r : Set ℤ} (hS : Std lim)
    (hdep : d < lim.depth) (hR : E.LRegs σ.loc) (h25 : σ.loc 25 = (e : ℤ))
    (h26 : σ.loc 26 = (E.rho e : ℤ)) (h27 : σ.loc 27 = (E.sh e : ℤ)) (hje : E.j ≤ e)
    (hgood : E.rho e ≤ E.sh e) (hsh : E.sh e ≤ E.h) (hew : (e : ℤ) ≤ lim.word) (heL : e ≤ E.L) (hden : 1 ≤ E.den (e-E.j))
    (hW : (((E.num (e-E.j)+E.den (e-E.j)+1)*E.h : ℕ) : ℤ) ≤ lim.word)
    (hmenu : ∀ (mode t : ℕ) (μ : ℕ → ℤ) (r : Set ℤ), mode = 1 ∨ mode = 2 → t ≤ E.L →
      IMeets lim P menu (d+1) [(E.a : ℤ),(E.i : ℤ),(mode : ℤ),(t : ℤ),(E.L : ℤ)] μ r Tm
        (fun ret μ' r' => ret = ((if mode = 1 then E.num t else E.den t : ℕ) : ℤ) ∧ μ' = μ ∧ r' = r)) :
    IEnds lim P d (h2q3s7aCW menu) σ r (2*Tm+24*E.h+60) fun σ' r' =>
      σ'.loc 32 = (E.w e : ℤ) ∧ (∀ y, y < 28 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r := by
  have hw := hS.const_le
  have hm : E.sh e-E.rho e ≤ E.h := by omega
  have cW : ∀ x : ℕ, x ≤ (E.num (e-E.j)+E.den (e-E.j)+1)*E.h → (x : ℤ) ≤ lim.word :=
    fun x hx => le_trans (by exact_mod_cast hx) hW
  have hh1 : E.h ≤ (E.num (e-E.j)+E.den (e-E.j)+1)*E.h := Nat.le_mul_of_pos_left _ (by omega)
  have l17 : σ.loc 17 = (E.a : ℤ) := hR.get 17 (by decide) rfl
  have l18 : σ.loc 18 = (E.i : ℤ) := hR.get 18 (by decide) rfl
  have l19 : σ.loc 19 = (E.j : ℤ) := hR.get 19 (by decide) rfl
  have l8 : σ.loc 8 = (E.L : ℤ) := hR.get 8 (by decide) rfl
  unfold h2q3s7aCW
  refine IEnds.setI (IPR.subN (IPR.var h27) (IPR.var h26) hgood (cW _ (by omega)))
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun σ1 a1 o1 m1 => ?_
  have q : ∀ y, y < 28 → σ1.loc y = σ.loc y := fun y hy => o1 y (by omega)
  have hje' : E.j ≤ e := hje
  refine IEnds.callI (by rw [m1]; exact hmenu 1 (e-E.j) σ.mem r (Or.inl rfl) (by omega))
    (.cons (IPR.var (by rw [q 17 (by decide)]; exact l17)) (.cons (IPR.var (by rw [q 18 (by decide)]; exact l18))
      (.cons (IPR.const (by push_cast; omega)) (.cons (IPR.subN (IPR.var (by rw [q 25 (by decide)]; exact h25))
        (IPR.var (by rw [q 19 (by decide)]; exact l19)) hje hew)
      (.cons (IPR.var (by rw [q 8 (by decide)]; exact l8)) .nil))))) hdep
    (by simp only [List.map_cons, List.map_nil, Expr.cost, List.sum_cons, List.sum_nil]; omega) ?_
  rintro ret μ2 r2 ⟨hret, hμ2, hr2⟩ σ2 a2 o2 m2
  subst r2
  have q2 : ∀ y, y < 28 → σ2.loc y = σ.loc y := fun y hy => by rw [o2 y (by omega)]; exact q y hy
  refine IEnds.callI (by rw [m2, hμ2]; exact hmenu 2 (e-E.j) σ.mem r (Or.inr rfl) (by omega))
    (.cons (IPR.var (by rw [q2 17 (by decide)]; exact l17)) (.cons (IPR.var (by rw [q2 18 (by decide)]; exact l18))
      (.cons (IPR.const (by push_cast; omega)) (.cons (IPR.subN (IPR.var (by rw [q2 25 (by decide)]; exact h25))
        (IPR.var (by rw [q2 19 (by decide)]; exact l19)) hje hew)
      (.cons (IPR.var (by rw [q2 8 (by decide)]; exact l8)) .nil))))) hdep
    (by simp only [List.map_cons, List.map_nil, Expr.cost, List.sum_cons, List.sum_nil]; omega) ?_
  rintro ret' μ3 r3 ⟨hret', hμ3, hr3⟩ σ3 a3 o3 m3
  subst r3
  have q3 : ∀ y, y < 28 → σ3.loc y = σ.loc y := fun y hy => by rw [o3 y (by omega)]; exact q2 y hy
  have b28 : σ3.loc 28 = ((E.sh e-E.rho e : ℕ) : ℤ) := by
    rw [o3 28 (by decide), o2 28 (by decide)]; exact a1
  have b29 : σ3.loc 29 = (E.num (e-E.j) : ℤ) := by
    rw [o3 29 (by decide), a2, hret]; simp
  have b30 : σ3.loc 30 = (E.den (e-E.j) : ℤ) := by rw [a3, hret']; simp
  have hNm : E.num (e-E.j)*(E.sh e-E.rho e) ≤ (E.num (e-E.j)+E.den (e-E.j)+1)*E.h :=
    Nat.mul_le_mul (by omega) hm
  refine IEnds.setI (IPR.mulN (IPR.var b29) (IPR.var b28) (cW _ hNm))
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun σ4 a4 o4 m4 => ?_
  refine IEnds.setI (IPR.const (n := 0) (by push_cast; omega)) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)
    fun σ5 a5 o5 m5 => ?_
  have hmd : (E.sh e-E.rho e)*E.den (e-E.j)+(E.sh e-E.rho e) ≤
      (E.num (e-E.j)+E.den (e-E.j)+1)*E.h := by
    have := Nat.mul_le_mul (le_refl (E.den (e-E.j)+1)) hm
    nlinarith
  refine (h2q3s7a_wloop (i := 33) (rm := 28) (rN := 31) (rden := 30) (rw := 32) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [o5 28 (by decide), o4 28 (by decide)]; exact b28)
    (by rw [o5 31 (by decide)]; exact a4)
    (by rw [o5 30 (by decide), o4 30 (by decide)]; exact b30) a5 hden (cW _ hmd)).mono
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) ?_
  rintro σ6 r6 ⟨a6, o6, m6, hr6⟩
  refine ⟨?_, fun y hy => ?_, by rw [m6, m5, m4, m3, hμ3], hr6⟩
  · rw [a6]
    unfold H2q3s7aC.w
    rw [if_pos hje]
  · rw [o6 y (by omega) (by omega), o5 y (by omega), o4 y (by omega)]; exact q3 y hy

/-- One shell `e`. -/
theorem h2q3s7a_ccell {E : H2q3s7aC} {menu Tm e : ℕ} {σ : State} {r r0 : Set ℤ} {μ0 : ℕ → ℤ}
    (hS : Std lim) (hdep : d < lim.depth) (hM : E.LMem lim μ0 r0) (hp : H2q3s7aCPure E lim)
    (hTu : E.top ≤ E.u) (hU : E.u+(11+3*(E.L+1)) ≤ lim.space)
    (hR : E.LRegs σ.loc) (h24 : σ.loc 24 = ((E.dg+E.f*(E.L+1) : ℕ) : ℤ))
    (h25 : σ.loc 25 = (e : ℤ)) (he : e < E.L+1)
    (hD : E.Done μ0 r0 (h2q3s7aCellD E.L e) σ.mem r)
    (hmenu : ∀ (mode t : ℕ) (μ : ℕ → ℤ) (r : Set ℤ), mode = 1 ∨ mode = 2 → t ≤ E.L →
      IMeets lim P menu (d+1) [(E.a : ℤ),(E.i : ℤ),(mode : ℤ),(t : ℤ),(E.L : ℤ)] μ r Tm
        (fun ret μ' r' => ret = ((if mode = 1 then E.num t else E.den t : ℕ) : ℤ) ∧ μ' = μ ∧ r' = r)) :
    IEnds lim P d (h2q3s7aCCell menu) σ r (2*Tm+24*E.h+200) fun σ' r' =>
      E.LRegs σ'.loc ∧ σ'.loc 24 = ((E.dg+E.f*(E.L+1) : ℕ) : ℤ) ∧ σ'.loc 25 = (e : ℤ) ∧
      E.Done μ0 r0 (h2q3s7aCellD E.L (e+1)) σ'.mem r' := by
  have hw := hS.const_le
  have hsp := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsp
  have hh : E.h ≤ (E.num 0+E.den 0+1)*E.h := Nat.le_mul_of_pos_left _ (by omega)
  have cH : ∀ x : ℕ, x ≤ E.h → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx.trans hh) (hp.wd 0)
  have rS := hM.rS
  have rowS := hM.rowS
  have hrow : E.row = E.unitTab+(E.tau*E.F+E.f)*(E.L+2) := rfl
  have l4 : σ.loc 4 = (E.u : ℤ) := hR.get 4 (by decide) rfl
  have l8 : σ.loc 8 = (E.L : ℤ) := hR.get 8 (by decide) rfl
  have l14 : σ.loc 14 = (E.row : ℤ) := hR.get 14 (by decide) rfl
  have l19 : σ.loc 19 = (E.j : ℤ) := hR.get 19 (by decide) rfl
  -- reads below `top` see `μ0`
  have rd : ∀ {D : ℕ → Prop} {mem : ℕ → ℤ} {r' : Set ℤ} (y : ℕ), y < E.top →
      E.Done μ0 r0 D mem r' → mem y = μ0 y ∧ ((y : ℕ) : ℤ) ∈ r0 → mem y = μ0 y ∧ ((y : ℕ) : ℤ) ∈ r' :=
    fun y hy hD' h => ⟨h.1, hD'.1 h.2⟩
  have rd' : ∀ {D : ℕ → Prop} {mem : ℕ → ℤ} {r' : Set ℤ} (y : ℕ), y < E.top →
      E.Done μ0 r0 D mem r' → mem y = μ0 y :=
    fun y hy hD' => hD'.2.2 y fun o _ => by omega
  unfold h2q3s7aCCell
  -- ρ_e
  refine IEnds.setI (IPR.load (z := E.dg+E.f*(E.L+1)+e) (w := (E.rho e : ℤ))
    (IPR.addN (IPR.var h24) (IPR.var h25) (cS _ (by omega))) (by omega)
    (by rw [rd' _ (by omega) hD]; exact hM.rv e (by omega)) (hD.1 (hM.rl e (by omega))))
    (by simp only [Expr.cost]; omega) fun σ1 a1 o1 m1 => ?_
  have hD1 : E.Done μ0 r0 (h2q3s7aCellD E.L e) σ1.mem r := by rw [m1]; exact hD
  have g1 : ∀ y, y < 26 → σ1.loc y = σ.loc y := fun y hy => o1 y (by omega)
  refine IEnds.storeI (b := E.u+11+e) (IPR.addN (IPR.addN (IPR.var (by rw [g1 4 (by decide)]; exact l4))
    (IPR.const (n := 11) (by push_cast; omega)) (cS _ (by omega)))
    (IPR.var (by rw [g1 25 (by decide)]; exact h25)) (cS _ (by omega)))
    (IPR.var (z := ((E.tv (11+e) : ℕ) : ℤ)) (by rw [a1, h2q3s7a_tv_rho E e (by omega)]))
    (by omega) (by simp only [Expr.cost]; omega) fun σ2 l2 v2 o2 => ?_
  have hD2 := hD1.step (D' := fun o => h2q3s7aCellD E.L e o ∨ o = 11+e) (by omega) (fun _ => Iff.rfl) v2 o2
  -- sizes e
  have g2 : ∀ y, y < 26 → σ2.loc y = σ.loc y := fun y hy => by rw [l2]; exact g1 y hy
  refine IEnds.storeI (b := E.u+11+(E.L+1)+(E.L+1)+e) (IPR.addN (IPR.addN (IPR.addN (IPR.addN
    (IPR.var (by rw [g2 4 (by decide)]; exact l4)) (IPR.const (n := 11) (by push_cast; omega))
      (cS _ (by omega)))
    (IPR.addN (IPR.var (by rw [g2 8 (by decide)]; exact l8)) (IPR.const (n := 1) (by push_cast; omega))
      (cS _ (by omega))) (cS _ (by omega)))
    (IPR.addN (IPR.var (by rw [g2 8 (by decide)]; exact l8)) (IPR.const (n := 1) (by push_cast; omega))
      (cS _ (by omega))) (cS _ (by omega)))
    (IPR.var (by rw [g2 25 (by decide)]; exact h25)) (cS _ (by omega)))
    (IPR.load (z := E.row+1+e) (w := ((E.tv (11+2*(E.L+1)+e) : ℕ) : ℤ))
      (IPR.addN (IPR.addN (IPR.var (by rw [g2 14 (by decide)]; exact l14))
        (IPR.const (n := 1) (by push_cast; omega)) (cS _ (by omega)))
        (IPR.var (by rw [g2 25 (by decide)]; exact h25)) (cS _ (by omega))) (by omega)
      (by rw [rd' _ (by omega) hD2, h2q3s7a_tv_sz]; exact hM.szv e (by omega))
      (hD2.1 (by have := hM.rowl (1+e) (by omega); rwa [Nat.add_assoc])))
    (by omega) (by simp only [Expr.cost]; omega) fun σ3 l3 v3 o3 => ?_
  have hD3 := hD2.step (D' := fun o => (h2q3s7aCellD E.L e o ∨ o = 11+e) ∨ o = 11+2*(E.L+1)+e)
    (by omega) (fun _ => Iff.rfl) v3 o3
  have g3 : ∀ y, y < 26 → σ3.loc y = σ.loc y := fun y hy => by rw [l3]; exact g2 y hy
  -- the shell size
  refine IEnds.iteI 20 (ICR.lt (IPR.var (z := (e : ℤ)) (by rw [g3 25 (by decide)]; exact h25))
    (IPR.var (z := (E.L : ℤ)) (by rw [g3 8 (by decide)]; exact l8)))
    (Q₁ := fun σ' r' => σ'.loc 27 = (E.sh e : ℤ) ∧ (∀ y, y ≠ 27 → σ'.loc y = σ3.loc y) ∧
      σ'.mem = σ3.mem ∧ r' = insert ((E.u+11+(E.L+1)+(E.L+1)+e : ℕ) : ℤ)
        (insert ((E.u+11+e : ℕ) : ℤ) r)) (fun h => ?_) (fun h => ?_)
    (by simp only [Expr.cost, Cond.cost]; omega) ?_
  · have heL : e < E.L := by exact_mod_cast h
    have hmo := hp.mono e heL
    have hsh : E.sh e = E.sz (e+1)-E.sz e := by unfold H2q3s7aC.sh; rw [if_pos heL]
    have hsL := h2q3s7a_sz_le_h hp (e+1) (by omega)
    refine IEnds.setL (IPR.subN
      (IPR.load (z := E.row+e+2) (w := (E.sz (e+1) : ℤ)) (IPR.addN (IPR.addN
        (IPR.var (by rw [g3 14 (by decide)]; exact l14)) (IPR.var (by rw [g3 25 (by decide)]; exact h25))
        (cS _ (by omega))) (IPR.const (n := 2) (by push_cast; omega)) (cS _ (by omega))) (by omega)
        (by rw [rd' _ (by omega) hD3]; have := hM.szv (e+1) (by omega)
            rwa [show E.row+1+(e+1) = E.row+e+2 by omega] at this)
        (hD3.1 (by have := hM.rowl (e+2) (by omega); rwa [← Nat.add_assoc] at this)))
      (IPR.load (z := E.row+e+1) (w := (E.sz e : ℤ)) (IPR.addN (IPR.addN
        (IPR.var (by rw [g3 14 (by decide)]; exact l14)) (IPR.var (by rw [g3 25 (by decide)]; exact h25))
        (cS _ (by omega))) (IPR.const (n := 1) (by push_cast; omega)) (cS _ (by omega))) (by omega)
        (by rw [rd' _ (by omega) hD3]; have := hM.szv e (by omega)
            rwa [show E.row+1+e = E.row+e+1 by omega] at this)
        (hD3.1 (by have := hM.rowl (e+1) (by omega); rwa [← Nat.add_assoc] at this)))
      hmo (cH _ hsL)) (by simp only [Expr.cost]; omega)
      fun σ' a' o' m' => ⟨by rw [a', hsh], o', m', rfl⟩
  · have heL : e = E.L := by
      have : ¬ (e : ℤ) < E.L := h
      omega
    have hsh : E.sh e = E.h-E.sz E.L := by unfold H2q3s7aC.sh; rw [if_neg (by omega)]
    refine IEnds.setL (IPR.subN
      (IPR.load (z := E.row) (w := (E.h : ℤ)) (IPR.var (by rw [g3 14 (by decide)]; exact l14)) (by omega)
        (by rw [rd' _ (by omega) hD3]; exact hM.hv)
        (hD3.1 (by simpa using hM.rowl 0 (by omega))))
      (IPR.load (z := E.row+E.L+1) (w := (E.sz E.L : ℤ)) (IPR.addN (IPR.addN
        (IPR.var (by rw [g3 14 (by decide)]; exact l14)) (IPR.var (by rw [g3 8 (by decide)]; exact l8))
        (cS _ (by omega))) (IPR.const (n := 1) (by push_cast; omega)) (cS _ (by omega))) (by omega)
        (by rw [rd' _ (by omega) hD3]; have := hM.szv E.L le_rfl
            rwa [show E.row+1+E.L = E.row+E.L+1 by omega] at this)
        (hD3.1 (by have := hM.rowl (E.L+1) (by omega); rwa [← Nat.add_assoc] at this)))
      hp.hsz (cH _ le_rfl)) (by simp only [Expr.cost]; omega)
      fun σ' a' o' m' => ⟨by rw [a', hsh], o', m', rfl⟩
  rintro σ4 r4 ⟨a4, o4, m4, hr4⟩
  subst hr4
  have g4 : ∀ y, y < 26 → σ4.loc y = σ.loc y := fun y hy => by rw [o4 y (by omega)]; exact g3 y hy
  have hR4 : E.LRegs σ4.loc := hR.frame fun y hy => g4 y (by omega)
  have b26 : σ4.loc 26 = (E.rho e : ℤ) := by rw [o4 26 (by decide), l3, l2]; exact a1
  -- `w_e`
  refine IEnds.iteI (2*Tm+24*E.h+60) (ICR.lt (IPR.var (z := (e : ℤ)) (by rw [g4 25 (by decide)]; exact h25))
    (IPR.var (z := (E.j : ℤ)) (by rw [g4 19 (by decide)]; exact l19)))
    (Q₁ := fun σ' r' => σ'.loc 32 = (E.w e : ℤ) ∧ (∀ y, y < 28 → σ'.loc y = σ4.loc y) ∧
      σ'.mem = σ4.mem ∧ r' = insert ((E.u+11+(E.L+1)+(E.L+1)+e : ℕ) : ℤ)
        (insert ((E.u+11+e : ℕ) : ℤ) r)) (fun h => ?_) (fun h => ?_)
    (by simp only [Expr.cost, Cond.cost]; omega) ?_
  · have hej : e < E.j := by exact_mod_cast h
    refine IEnds.setL (IPR.const (n := 0) (by push_cast; omega)) (by simp only [Expr.cost]; omega)
      fun σ' a' o' m' => ⟨?_, fun y hy => o' y (by omega), m', rfl⟩
    rw [a']; unfold H2q3s7aC.w; rw [if_neg (by omega)]
  · have hje : E.j ≤ e := by
      have : ¬ (e : ℤ) < E.j := h
      omega
    exact h2q3s7a_cw hS hdep hR4 (by rw [g4 25 (by decide)]; exact h25) b26 a4 hje
      (hp.good e (by omega)) (h2q3s7a_sh_le_h hp e (by omega)) (cS _ (by omega)) (by omega) (hp.den _) (hp.wd _) hmenu
  rintro σ5 r5 ⟨a5, o5, m5, hr5⟩
  subst hr5
  have g5 : ∀ y, y < 26 → σ5.loc y = σ.loc y := fun y hy => by rw [o5 y (by omega)]; exact g4 y hy
  refine IEnds.storeL (b := E.u+11+(E.L+1)+e) (IPR.addN (IPR.addN (IPR.addN
    (IPR.var (by rw [g5 4 (by decide)]; exact l4)) (IPR.const (n := 11) (by push_cast; omega))
      (cS _ (by omega)))
    (IPR.addN (IPR.var (by rw [g5 8 (by decide)]; exact l8)) (IPR.const (n := 1) (by push_cast; omega))
      (cS _ (by omega))) (cS _ (by omega)))
    (IPR.var (by rw [g5 25 (by decide)]; exact h25)) (cS _ (by omega)))
    (IPR.var (z := ((E.tv (11+(E.L+1)+e) : ℕ) : ℤ)) (by rw [a5, h2q3s7a_tv_w E e (by omega)]))
    (by omega) (by simp only [Expr.cost, Cond.cost]; omega) fun σ6 l6 v6 o6 => ?_
  refine ⟨hR.frame fun y hy => by rw [l6]; exact g5 y (by omega), by rw [l6, g5 24 (by decide)]; exact h24,
    by rw [l6, g5 25 (by decide)]; exact h25, ?_⟩
  have hD4 : E.Done μ0 r0 (fun o => (h2q3s7aCellD E.L e o ∨ o = 11+e) ∨ o = 11+2*(E.L+1)+e) σ5.mem
      (insert ((E.u+11+(E.L+1)+(E.L+1)+e : ℕ) : ℤ) (insert ((E.u+11+e : ℕ) : ℤ) r)) := by
    rw [m5, m4]; exact hD3
  refine (hD4.step (o := 11+(E.L+1)+e) (by omega) (fun _ => Iff.rfl) v6 o6).congr fun o => ?_
  unfold h2q3s7aCellD
  omega

/-- All shells. -/
theorem h2q3s7a_cloop {E : H2q3s7aC} {menu Tm : ℕ} {σ : State} {r r0 : Set ℤ} {μ0 : ℕ → ℤ}
    (hS : Std lim) (hdep : d < lim.depth) (hM : E.LMem lim μ0 r0) (hp : H2q3s7aCPure E lim)
    (hTu : E.top ≤ E.u) (hU : E.u+(11+3*(E.L+1)) ≤ lim.space)
    (hR : E.LRegs σ.loc) (h24 : σ.loc 24 = ((E.dg+E.f*(E.L+1) : ℕ) : ℤ))
    (hD : E.Done μ0 r0 (fun o => o < 11) σ.mem r)
    (hmenu : ∀ (mode t : ℕ) (μ : ℕ → ℤ) (r : Set ℤ), mode = 1 ∨ mode = 2 → t ≤ E.L →
      IMeets lim P menu (d+1) [(E.a : ℤ),(E.i : ℤ),(mode : ℤ),(t : ℤ),(E.L : ℤ)] μ r Tm
        (fun ret μ' r' => ret = ((if mode = 1 then E.num t else E.den t : ℕ) : ℤ) ∧ μ' = μ ∧ r' = r)) :
    IEnds lim P d (Stmt.for 25 (v 8 +' k 1) (h2q3s7aCCell menu)) σ r
      ((E.L+1)*(2*Tm+24*E.h+220)+10) fun σ' r' =>
      E.LRegs σ'.loc ∧ E.Done μ0 r0 (h2q3s7aCellD E.L (E.L+1)) σ'.mem r' := by
  have hw := hS.const_le
  have hsp := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsp
  have upd : ∀ (σ' : State) (x : ℕ) (z : ℤ), 25 ≤ x → x ≠ 24 →
      E.LRegs σ'.loc → σ'.loc 24 = ((E.dg+E.f*(E.L+1) : ℕ) : ℤ) →
      E.LRegs (Function.update σ'.loc x z) ∧
        Function.update σ'.loc x z 24 = ((E.dg+E.f*(E.L+1) : ℕ) : ℤ) := fun σ' x z h1 h2 hR' h24' =>
    ⟨hR'.frame fun y hy => by simp [Function.update_apply, show y ≠ x by omega],
      by simp [Function.update_apply, show (24 : ℕ) ≠ x by omega, h24']⟩
  refine IEnds.for (fun e σ' r' => E.LRegs σ'.loc ∧
      σ'.loc 24 = ((E.dg+E.f*(E.L+1) : ℕ) : ℤ) ∧ E.Done μ0 r0 (h2q3s7aCellD E.L e) σ'.mem r')
    (E.L+1) (2*Tm+24*E.h+200) ⟨(upd σ 25 0 le_rfl (by decide) hR h24).1,
      (upd σ 25 0 le_rfl (by decide) hR h24).2,
      hD.congr fun o => by unfold h2q3s7aCellD; omega⟩ ?_ ?_ ?_
    (cS _ (by omega)) (by simp only [Expr.cost]; ring_nf; omega)
  · rintro e σ1 r1 he h25 ⟨hR1, a24, hD1⟩
    refine (h2q3s7a_ccell hS hdep hM hp hTu hU hR1 a24 h25 he hD1 hmenu).mono le_rfl ?_
    rintro σ2 r2 ⟨hR2, b24, b25, hD2⟩
    exact ⟨b25, (upd σ2 25 ((e : ℤ)+1) le_rfl (by decide) hR2 b24).1,
      (upd σ2 25 ((e : ℤ)+1) le_rfl (by decide) hR2 b24).2, hD2⟩
  · rintro σ' r' - ⟨h1, -, h3⟩
    exact ⟨h1, h3⟩
  · rintro j σ' r' - - ⟨hR', -⟩
    exact IPR.addN (IPR.var (hR'.get 8 (by decide) rfl)) (IPR.const (n := 1) (by push_cast; omega))
      (cS _ (by omega))

end H2q3s5

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P7a: the body of `ctx`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

namespace H2q3s5

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3s7a_ctx_ends {E : H2q3s7aC} {menu consts Tm Tc : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    {Rc : (ℕ → ℤ) → Set ℤ → ℤ → (ℕ → ℤ) → Set ℤ → Prop}
    (hS : Std lim) (hdep : d < lim.depth) (hM : E.LMem lim μ r) (hp : H2q3s7aCPure E lim)
    (hTop : E.top ≤ lim.space) (hf : E.f < E.F) (hjL : E.j ≤ E.L)
    (hTu : E.top ≤ E.u) (hU : E.u+(11+3*(E.L+1)) ≤ lim.space)
    (hmenu0 : IMeets lim P menu (d+1) [(E.a : ℤ),(E.i : ℤ),((0 : ℕ) : ℤ),((0 : ℕ) : ℤ),(E.L : ℤ)] μ r Tm
      (fun ret μ' r' => ret = (E.j : ℤ) ∧ μ' = μ ∧ r' = r))
    (hmenu : ∀ (mode t : ℕ) (μ : ℕ → ℤ) (r : Set ℤ), mode = 1 ∨ mode = 2 → t ≤ E.L →
      IMeets lim P menu (d+1) [(E.a : ℤ),(E.i : ℤ),(mode : ℤ),(t : ℤ),(E.L : ℤ)] μ r Tm
        (fun ret μ' r' => ret = ((if mode = 1 then E.num t else E.den t : ℕ) : ℤ) ∧ μ' = μ ∧ r' = r))
    (hcons : ∀ (μ1 : ℕ → ℤ) (r1 : Set ℤ), E.Done μ r (h2q3s7aCellD E.L (E.L+1)) μ1 r1 →
      IMeets lim P consts (d+1) [(E.u : ℤ),(E.sc : ℤ)] μ1 r1 Tc (Rc μ1 r1)) :
    IEnds lim P d (h2q3s7aCtxBody menu consts)
      ⟨frame [(E.g : ℤ),(E.tau : ℤ),(E.code : ℤ),(E.f : ℤ),(E.u : ℤ),(E.sc : ℤ),(E.dg : ℤ)], μ⟩ r
      (Tm+(E.L+1)*(2*Tm+24*E.h+220)+Tc+1100) fun σ' r' =>
      ∃ μ1 r1 ret, E.Done μ r (h2q3s7aCellD E.L (E.L+1)) μ1 r1 ∧ Rc μ1 r1 ret σ'.mem r' := by
  have hw := hS.const_le
  have hsp := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsp
  have hloop := fun {σ : State} {r1 : Set ℤ} => @h2q3s7a_cloop lim P d E menu Tm σ r1 r μ hS hdep hM hp hTu hU
  generalize hX : (E.L+1)*(2*Tm+24*E.h+220) = X at hloop ⊢
  unfold h2q3s7aCtxBody
  refine IEnds.thenI (Tm+800) (h2q3s7a_cload hS hM hTop hdep hf hjL hmenu0 rfl rfl rfl rfl rfl rfl rfl rfl)
    (by omega) ?_
  rintro σ1 r1 ⟨hR1, m1, hr1⟩
  subst hr1
  refine IEnds.thenI 200 (h2q3s7a_chead hS hR1 (by omega) (by have := hM.rS; omega) (by omega)) (by omega) ?_
  rintro σ2 r2 ⟨hR2, a24, hD2⟩
  rw [m1] at hD2
  refine IEnds.thenI (X+10) (hloop hR2 a24 hD2 hmenu) (by simp only [Nat.sub_sub]; exact Nat.le_sub_of_add_le (by omega)) ?_
  rintro σ3 r3 ⟨hR3, hD3⟩
  refine IEnds.callI (hcons σ3.mem r3 hD3)
    (.cons (IPR.var (hR3.get 4 (by decide) rfl)) (.cons (IPR.var (hR3.get 5 (by decide) rfl)) .nil)) hdep
    (by simp only [List.map_cons, List.map_nil, Expr.cost, List.sum_cons, List.sum_nil, Nat.sub_sub]
        exact Nat.le_sub_of_add_le (by omega)) ?_
  rintro ret μ4 r4 hRc σ4 - - m4
  exact IEnds.setL (IPR.const (n := 0) (by push_cast; omega))
    (by simp only [List.map_cons, List.map_nil, Expr.cost, List.sum_cons, List.sum_nil, Nat.sub_sub]
        exact Nat.le_sub_of_add_le (by omega))
    fun σ' _ _ m' => ⟨σ3.mem, r3, ret, hD3, by rw [m', m4]; exact hRc⟩

end H2q3s5

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P7a: the menu as a procedure, and word facts
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

/-- The size of the compiled menu: mixtures, actions, depths and owner lists. -/
def h2q3s7aMS (C : MixCert) : ℕ :=
  (PriceTreeReplay.decodedMenu C.g C.tree).length +
    ((PriceTreeReplay.decodedMenu C.g C.tree).map fun acts =>
      acts.length+(acts.map fun a => a.depth+a.owners.length).sum).sum

theorem h2q3s7a_MS_menu (C : MixCert) :
    (PriceTreeReplay.decodedMenu C.g C.tree).length ≤ h2q3s7aMS C := Nat.le_add_right _ _

theorem h2q3s7a_MS_acts (C : MixCert) :
    ∀ acts ∈ PriceTreeReplay.decodedMenu C.g C.tree,
      acts.length+(acts.map fun a => a.depth+a.owners.length).sum ≤ h2q3s7aMS C := by
  intro acts h
  have := List.le_sum_of_mem (List.mem_map.2 ⟨acts, h, rfl⟩) (xs := (PriceTreeReplay.decodedMenu C.g C.tree).map
    fun acts => acts.length+(acts.map fun a => a.depth+a.owners.length).sum)
  unfold h2q3s7aMS
  omega

theorem h2q3s7a_MS_act (C : MixCert) :
    ∀ acts ∈ PriceTreeReplay.decodedMenu C.g C.tree, ∀ act ∈ acts,
      act.depth ≤ h2q3s7aMS C ∧ act.owners.length ≤ h2q3s7aMS C := by
  intro acts h act ha
  have h1 := h2q3s7a_MS_acts C acts h
  have := List.le_sum_of_mem (List.mem_map.2 ⟨act, ha, rfl⟩) (xs := acts.map fun a => a.depth+a.owners.length)
  omega

theorem h2q3s7a_unitWord_mono {n n' : ℕ} (L : ℕ) (h : n ≤ n') :
    h2Q3SUnitWord n L ≤ h2Q3SUnitWord n' L := by
  unfold h2Q3SUnitWord
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem h2q3s7a_unitWord_ge (n L : ℕ) : 2*(n+1) ≤ h2Q3SUnitWord n L := by
  unfold h2Q3SUnitWord
  have h1 : n+2 ≤ (n+2)^(L+8) := Nat.le_self_pow (by omega) _
  have h2 : 2 ≤ 2^(14*n+10) := by
    calc 2 = 2^1 := by norm_num
      _ ≤ 2^(14*n+10) := Nat.pow_le_pow_right (by norm_num) (by omega)
  nlinarith

theorem h2q3s7a_unitWord_L (n L : ℕ) : L+1 ≤ h2Q3SUnitWord n L := by
  unfold h2Q3SUnitWord
  have h1 : L+1 < 2^(L+8) := by
    have := Nat.lt_two_pow_self (n := L+8)
    omega
  have h2 : 2^(L+8) ≤ (n+2)^(L+8) := Nat.pow_le_pow_left (by omega) _
  have h3 : 1 ≤ 2^(14*n+10) := Nat.one_le_two_pow
  nlinarith

namespace H2q3s5

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The menu procedure, called. -/
theorem h2q3s7a_menu_meets (C : MixCert) {pm : ℕ}
    (hP : P[pm]? = some (h2q3s7aMenuBody (PriceTreeReplay.decodedMenu C.g C.tree)))
    (hS : Std lim) (hO : ((h2Q3SOwnW C : ℕ) : ℤ) ≤ lim.word) (b : PriceTreeReplay.MenuAction C.g C.tree)
    {mode t L : ℕ} (hm : mode ≤ 2) (htw : (t : ℤ) ≤ lim.word) (hL : (L : ℤ) ≤ lim.word)
    (μ : ℕ → ℤ) (r : Set ℤ) :
    IMeets lim P pm d [(b.1.val : ℤ),(b.2.val : ℤ),(mode : ℤ),(t : ℤ),(L : ℤ)] μ r
      (80*h2q3s7aMS C+80) fun ret μ' r' =>
        ret = (h2q3s7aMenuVal b.action mode t L : ℤ) ∧ μ' = μ ∧ r' = r := by
  have cO : ∀ x, x < h2Q3SOwnW C → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx.le) hO
  refine ⟨_, hP, ?_⟩
  have := h2q3s7a_menu_ends (P := P) (d := d) (μ := μ) (r := r) (t := t) (L := L) (B := h2Q3SOwnW C)
    (S := h2q3s7aMS C) hS hO (h2q3s7a_MS_menu C)
    (fun acts h => le_trans (Nat.le_add_right _ _) (h2q3s7a_MS_acts C acts h)) (h2q3s7a_MS_act C)
    ?_ b.1.isLt b.2.isLt hm (cO _ (lt_of_lt_of_le b.1.isLt (h2Q3SOwnW_menu C).le))
    (cO _ (lt_of_lt_of_le b.2.isLt (h2Q3SOwnW_idx C b).le)) htw hL
  · exact this.mono le_rfl fun σ' r' h => h
  · intro acts ha act hact u hu
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hact
    have hb := h2Q3SOwnW_bound C ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ u hu
    omega

end H2q3s5

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P7a: `valid` meets its specification
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

theorem h2q3s7a_in_mem {r : Set ℤ} {lo hi a l : ℕ} (h : H2Q3SIn r lo hi a l) (i : ℕ) (hi' : i < l) :
    ((a+i : ℕ) : ℤ) ∈ r := by
  have := h.2.2 (i : ℤ) (by positivity) (by exact_mod_cast hi')
  push_cast; exact this

theorem h2q3s7a_idx_lt {T F M τ f t : ℕ} (hτ : τ < T) (hf : f < F) (ht : t < M) :
    (τ*F+f)*M+t < T*F*M := by
  have h1 : τ*F+f+1 ≤ T*F := by
    have : (τ+1)*F ≤ T*F := Nat.mul_le_mul_right _ hτ
    rw [Nat.succ_mul] at this
    omega
  have h2 : (τ*F+f+1)*M ≤ T*F*M := Nat.mul_le_mul_right _ h1
  rw [Nat.succ_mul] at h2
  omega

namespace H2q3s5

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3s7a_valid_meets (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {D : H2ADict x hp} {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (sel : Sel C G)
    {NC : ℕ} {μ : ℕ → ℤ} {r : Set ℤ} {g top : ℕ} (τ : Fin T) {code dg pv : ℕ}
    (hP : P[pv]? = some h2q3s7aValidBody)
    (hG : H2Q3SGlobAt C G sel NC μ r g top) (htop : top ≤ lim.space)
    (hdg : ∀ (f : Fin F) (d : Fin ((G.fam τ).L+1)),
      μ (dg+f.val*((G.fam τ).L+1)+d.val) = ((h2Q3ClsOf (G.fam τ) code f d : ℕ) : ℤ))
    (hdgIn : H2Q3SIn r 0 top dg (F*((G.fam τ).L+1))) (hS : Std lim)
    (hsum : ((∑ f : Fin F, (((G.fam τ).U f).n+1) : ℕ) : ℤ) ≤ lim.word)
    (hUW : ((h2Q3SUnitWord (h2QSites x hp) (G.fam τ).L : ℕ) : ℤ) ≤ lim.word) :
    IMeets lim P pv d [(g : ℤ),(τ.val : ℤ),(code : ℤ),(dg : ℤ)] μ r (100*((F+1)*((G.fam τ).L+2)))
      (fun ret μ' r' => (ret = 1 ↔ (G.fam τ).ValidCls D.anchor (h2Q3ClsOf (G.fam τ) code)) ∧
        (ret = 0 ∨ ret = 1) ∧ μ' = μ ∧ r ⊆ r') := by
  obtain ⟨L, nmax, unitTab, nTab, cat, polTab, hSeg, hgIn, hfam, hNC, hunit, hunitIn, hn, hnIn, hcat,
    hpol, hpolIn⟩ := hG
  obtain ⟨hL, -⟩ := hfam τ
  subst hL
  have hsp := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsp
  have hτ := τ.isLt
  have hdgS := hdgIn.2.1
  have huS := hunitIn.2.1
  have hgS := hgIn.2.1
  obtain ⟨V, hV⟩ : ∃ V, V = h2q3s7aVOf (G.fam τ) g τ.val code dg D.anchor unitTab := ⟨_, rfl⟩
  have eF : V.F = F := by rw [hV]; rfl
  have eL : V.L = (G.fam τ).L := by rw [hV]; rfl
  have eg : V.g = g := by rw [hV]; rfl
  have et : V.tau = τ.val := by rw [hV]; rfl
  have eu : V.unitTab = unitTab := by rw [hV]; rfl
  have ea : V.anchor = D.anchor := by rw [hV]; rfl
  have edg : V.dg = dg := by rw [hV]; rfl
  have ecode : V.code = code := by rw [hV]; rfl
  have erho : ∀ f e, V.rho f e = code/((G.fam τ).nmax+1)^(f*((G.fam τ).L+1)+e) % ((G.fam τ).nmax+1) := by
    intro f e; rw [hV]; rfl
  have ehh : ∀ f (hf : f < F), V.hh f = ((G.fam τ).U ⟨f, hf⟩).h := by
    intro f hf; rw [hV]; simp only [h2q3s7aVOf]; rw [dif_pos hf]
  have esz : ∀ f t (hf : f < F), V.sz f t = ((G.fam τ).U ⟨f, hf⟩).sizes t := by
    intro f t hf; rw [hV]; simp only [h2q3s7aVOf]; rw [dif_pos hf]
  have hrow : ∀ f, V.row f = unitTab+(τ.val*F+f)*((G.fam τ).L+2) := fun f => by
    unfold H2q3s7aV.row; rw [eu, et, eF, eL]
  have hM : V.Mem μ r lim := by
    refine ⟨fun f e hf he => ?_, fun f e hf he => ?_, ?_, fun f hf => ?_,
      fun f t hf ht => ?_, fun f t hf ht => ?_, fun f hf => ?_, fun f t hf ht => ?_, fun f hf => ?_⟩
    · rw [edg, erho]; rw [eL] at he ⊢; rw [eF] at hf
      exact hdg ⟨f, hf⟩ ⟨e, he⟩
    · rw [edg]; rw [eL] at he ⊢; rw [eF] at hf
      have hi : f*((G.fam τ).L+1)+e < F*((G.fam τ).L+1) := by
        have : (f+1)*((G.fam τ).L+1) ≤ F*((G.fam τ).L+1) := Nat.mul_le_mul_right _ hf
        rw [Nat.succ_mul] at this; omega
      have := h2q3s7a_in_mem hdgIn _ hi
      rwa [← Nat.add_assoc] at this
    · rw [edg, eF, eL]; omega
    · rw [eF] at hf
      rw [hrow, ehh f hf]
      have := hunit τ ⟨f, hf⟩ 0 (by simp)
      simpa using this
    · rw [eF] at hf; rw [eL] at ht
      rw [esz f t hf]
      have := hunit τ ⟨f, hf⟩ (t+1) (by simp; omega)
      rw [show unitTab+(τ.val*F+f)*((G.fam τ).L+2)+(t+1) = V.row f+1+t by rw [hrow]; omega] at this
      rw [this]
      simp
    · rw [eF] at hf; rw [eL] at ht
      have := h2q3s7a_in_mem hunitIn _ (h2q3s7a_idx_lt hτ hf ht)
      rwa [← Nat.add_assoc, ← hrow] at this
    · rw [eF] at hf; rw [eL, hrow]
      have := h2q3s7a_idx_lt hτ hf (show (G.fam τ).L+1 < (G.fam τ).L+2 by omega)
      omega
    · rw [eF] at hf; rw [eL] at ht
      rw [esz f t hf, esz f (t+1) hf]
      exact ((G.fam τ).U ⟨f, hf⟩).hmono (Nat.le_succ t)
    · rw [eF] at hf
      rw [eL, esz f _ hf, ehh f hf]
      have := ((G.fam τ).U ⟨f, hf⟩).hsize
      rwa [(G.fam τ).hL ⟨f, hf⟩] at this
  have hTot : ∑ f ∈ Finset.range V.F, V.hh f ≤ ∑ f : Fin F, (((G.fam τ).U f).n+1) := by
    rw [eF, Finset.sum_range]
    refine Finset.sum_le_sum fun f _ => ?_
    rw [ehh f.val f.isLt, Fin.eta]
    have := ((G.fam τ).U f).hh
    omega
  have hg1 : μ (V.g+1) = V.F := by rw [eg, eF]; exact hSeg 1 (by simp)
  have hg2 : μ (V.g+2) = V.L := by rw [eg, eL]; exact hSeg 2 (by simp)
  have hg5 : μ (V.g+5) = V.unitTab := by rw [eg, eu]; exact hSeg 5 (by simp)
  have hg9 : μ (V.g+9) = V.anchor := by rw [eg, ea]; exact hSeg 9 (by simp)
  have hgl : ∀ i, i < 10 → ((V.g+i : ℕ) : ℤ) ∈ r := fun i hi => by
    rw [eg]; exact h2q3s7a_in_mem hgIn i hi
  have hFS : V.F ≤ lim.space := by
    rw [eF]
    rcases Nat.eq_zero_or_pos F with h | h
    · omega
    · have : F ≤ F*((G.fam τ).L+1) := Nat.le_mul_of_pos_right _ (by omega)
      omega
  have hrowS : V.unitTab+V.tau*V.F*(V.L+2)+V.F*(V.L+2) ≤ lim.space := by
    rw [eu, et, eF, eL]
    have : (τ.val+1)*F*((G.fam τ).L+2) ≤ T*F*((G.fam τ).L+2) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hτ)
    rw [Nat.succ_mul, Nat.add_mul] at this
    omega
  have hgS' : V.g+10 ≤ lim.space := by rw [eg]; omega
  have hLw : ((V.L+1 : ℕ) : ℤ) ≤ lim.word := by
    rw [eL]; exact le_trans (by exact_mod_cast h2q3s7a_unitWord_L _ _) hUW
  have hfr : (frame [(V.g : ℤ),(V.tau : ℤ),(V.code : ℤ),(V.dg : ℤ)]) =
      frame [(g : ℤ),(τ.val : ℤ),(code : ℤ),(dg : ℤ)] := by rw [eg, et, ecode, edg]
  have hv := h2q3s7a_valid_iff (G.fam τ) g τ.val code dg D.anchor unitTab
  rw [← hV] at hv
  refine ⟨_, hP, ?_⟩
  have hE := h2q3s7a_valid_ends (P := P) (d := d) hS hM hsum hTot hFS hrowS hg1 hg2 hg5 hg9 hgl hgS' hLw
  rw [hfr] at hE
  refine hE.mono ?_ ?_
  · rw [eF, eL]
    nlinarith
  · rintro σ' r' ⟨h0, hm, hr⟩
    rw [eF, ea] at h0
    refine ⟨?_, ?_, hm, by rw [hr]⟩
    · rw [h0, hv]
      split_ifs with h
      · exact ⟨fun _ => h, fun _ => rfl⟩
      · exact ⟨fun e => absurd e (by norm_num), fun h' => absurd h' h⟩
    · rw [h0]; split_ifs <;> simp

end H2q3s5

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P7a: the written context is a `H2Q3SCtxRaw`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

theorem h2q3s7a_ctxRaw {E : H2q3s7aC} {U : UnitSpec} {Ac : UnitAct U} {ρ : Fin (U.L+1) → ℕ}
    {μ0 mem : ℕ → ℤ} {r0 r : Set ℤ}
    (hD : E.Done μ0 r0 (h2q3s7aCellD E.L (E.L+1)) mem r)
    (hL : U.L = E.L) (hn : U.n = E.n) (hh : U.h = E.h) (hj : Ac.j = E.j)
    (hlenJ : (U.catalog Ac.j).length = E.lenJ) (hlenL : (U.catalog U.L).length = E.lenL)
    (hρ : ∀ d : Fin (U.L+1), ρ d = E.rho d.val) (hw : ∀ d : Fin (U.L+1), Ac.w d = E.w d.val)
    (hsz : ∀ t, U.sizes t = E.sz t) (hTu : E.top ≤ E.u)
    (hJ : Seg μ0 E.catJ ((U.catalog Ac.j).flatMap (h2Q3HistWords U.L)))
    (hJr : oracleLightDenseSpan r0 E.catJ ((U.L+2)*(U.catalog Ac.j).length))
    (hJS : E.catJ+(U.L+2)*(U.catalog Ac.j).length ≤ E.top)
    (hLs : Seg μ0 E.catL ((U.catalog U.L).flatMap (h2Q3HistWords U.L)))
    (hLr : oracleLightDenseSpan r0 E.catL ((U.L+2)*(U.catalog U.L).length))
    (hLS : E.catL+(U.L+2)*(U.catalog U.L).length ≤ E.top) :
    H2Q3SCtxRaw U Ac ρ 0 0 0 mem r E.u (E.u+h2Q3SCtxW U.L) := by
  have hall : ∀ o, o < 11+3*(E.L+1) → ((E.u+o : ℕ) : ℤ) ∈ r ∧ mem (E.u+o) = (E.tv o : ℤ) :=
    fun o ho => hD.2.1 o (by unfold h2q3s7aCellD; omega)
  have hout : ∀ y, y < E.u → mem y = μ0 y := fun y hy => hD.2.2 y fun o _ => by omega
  have hseg : ∀ {a l : ℕ} {xs : List ℤ}, Seg μ0 a xs → a+xs.length ≤ E.top → Seg mem a xs :=
    fun {a l xs} h hl i hi => by rw [hout _ (by omega)]; exact h i hi
  have hk : ∀ l : List (Hist U.n), (l.flatMap (h2Q3HistWords U.L)).length = (U.L+2)*l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => simp [List.flatMap_cons, ih, h2Q3HistWords]; ring
  have hJlen := hk (U.catalog Ac.j)
  have hLlen := hk (U.catalog U.L)
  refine ⟨E.catJ, E.catL, ?_, ⟨Nat.zero_le _, le_rfl, fun i h0 hi => ?_⟩, hseg (l := 0) hJ (by omega),
    ⟨Nat.zero_le _, by unfold h2Q3SCtxW; omega, fun i h0 hi => hD.1 (hJr i h0 hi)⟩, Or.inl (by omega),
    hseg (l := 0) hLs (by omega),
    ⟨Nat.zero_le _, by unfold h2Q3SCtxW; omega, fun i h0 hi => hD.1 (hLr i h0 hi)⟩, Or.inl (by omega)⟩
  · unfold h2Q3SCtxWords
    refine seg_append.mpr ⟨seg_append.mpr ⟨seg_append.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro i hi
      simp only [List.length_cons, List.length_nil] at hi
      rw [(hall i (by omega)).2]
      have tvk : E.tv i = E.hdr.getD i 0 := if_pos (by omega)
      rw [tvk]
      have hlenJ' : (U.catalog E.j).length = E.lenJ := by rw [← hj]; exact hlenJ
      have hlenL' : (U.catalog E.L).length = E.lenL := by rw [← hL]; exact hlenL
      interval_cases i <;> simp [H2q3s7aC.hdr, hn, hh, hj, hlenJ', hlenL', hL]
    · intro i hi
      simp only [List.length_ofFn] at hi
      simp only [List.length_cons, List.length_nil, List.getElem_ofFn]
      rw [show E.u+11+i = E.u+(11+i) by omega, (hall (11+i) (by omega)).2,
        h2q3s7a_tv_rho E i (by omega), hρ]
    · intro i hi
      simp only [List.length_ofFn] at hi
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_ofFn,
        List.getElem_ofFn]
      rw [show E.u+(11+(U.L+1))+i = E.u+(11+(E.L+1)+i) by omega, (hall _ (by omega)).2,
        h2q3s7a_tv_w E i (by omega), hw]
    · intro i hi
      simp only [List.length_ofFn] at hi
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_ofFn,
        List.getElem_ofFn]
      rw [show E.u+(11+(U.L+1)+(U.L+1))+i = E.u+(11+2*(E.L+1)+i) by omega, (hall _ (by omega)).2,
        h2q3s7a_tv_sz, hsz]
  · have hi' : i.toNat < 11+3*(E.L+1) := by unfold h2Q3SCtxW at hi; omega
    have := (hall i.toNat hi').1
    rw [show ((E.u+i.toNat : ℕ) : ℤ) = (E.u : ℤ)+i by push_cast; omega] at this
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
# H2 / Q3, samples P7a: `ctx` meets its specification
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

theorem h2q3s7a_span_mem {r : Set ℤ} {a l : ℕ} (h : oracleLightDenseSpan r a l) (i : ℕ) (hi : i < l) :
    ((a+i : ℕ) : ℤ) ∈ r := by
  have := h (i : ℤ) (by positivity) (by exact_mod_cast hi)
  push_cast; exact this

/-- The constant of the class part. -/
def h2q3s7aCc (C : MixCert) (c3 : ℕ) : ℕ := c3+300*h2q3s7aMS C+3000

theorem h2q3s7a_ctx_time (MS c3 n L h : ℕ) (hh : h ≤ n) :
    (80*MS+80)+(L+1)*(2*(80*MS+80)+24*h+220)+c3*(n+L+2)^3+1100 ≤
      (c3+300*MS+3000)*((n+L+2)^3) := by
  obtain ⟨N, hN⟩ : ∃ N, N = n+L+2 := ⟨_, rfl⟩
  rw [← hN]
  have h2 : 2 ≤ N := by omega
  have hL : L+1 ≤ N := by omega
  have hh' : h ≤ N := by omega
  have hN2 : N ≤ N*N := Nat.le_mul_of_pos_left _ (by omega)
  have hN3 : N*N ≤ N^3 := by
    rw [pow_succ, pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
  have h8 : 8 ≤ N^3 := by
    calc 8 = 2^3 := by norm_num
      _ ≤ N^3 := Nat.pow_le_pow_left h2 _
  have e1 : (L+1)*(2*(80*MS+80)+24*h+220) ≤ N*(160*MS+160)+N*N*24+N*220 := by
    have := Nat.mul_le_mul hL (le_refl (2*(80*MS+80)+24*h+220))
    have h24 : N*(24*h) ≤ N*N*24 := by
      have := Nat.mul_le_mul_left N hh'; nlinarith
    nlinarith
  have e2 : N*(160*MS+160) ≤ N^3*(160*MS+160) := Nat.mul_le_mul_right _ (hN2.trans hN3)
  have e3 : N*220 ≤ N^3*220 := Nat.mul_le_mul_right _ (hN2.trans hN3)
  have e4 : N*N*24 ≤ N^3*24 := Nat.mul_le_mul_right _ hN3
  have e5 : 80*MS+80 ≤ N^3*(80*MS+80) := Nat.le_mul_of_pos_left _ (by omega)
  nlinarith

namespace H2q3s5

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3s7a_IMeets_mono {p : ℕ} {vals : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {T T' : ℕ}
    {R R' : ℤ → (ℕ → ℤ) → Set ℤ → Prop} (h : IMeets lim P p d vals μ r T R) (hT : T ≤ T')
    (hR : ∀ a b c, R a b c → R' a b c) : IMeets lim P p d vals μ r T' R' := by
  obtain ⟨body, hb, hE⟩ := h
  exact ⟨body, hb, hE.mono hT fun σ r h => hR _ _ _ h⟩

end H2q3s5

namespace H2q3s5

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3s7a_ctx_meets (C : MixCert) (c3 : ℕ) (A : H2Q3SAddr)
    (hPc : P[A.ctx]? = some (h2q3s7aCtxBody (A.valid+2) A.consts))
    (hPm : P[A.valid+2]? = some (h2q3s7aMenuBody (PriceTreeReplay.decodedMenu C.g C.tree)))
    (hcons : H2Q3SConstSpec c3 A P)
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp} {hc : D.AnchorsCapped}
    {F T : ℕ} (G : H2MGeom D hc F T) (sel : Sel C G) {NC : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    {g top : ℕ} (τ : Fin T) {code dg : ℕ}
    (hG : H2Q3SGlobAt C G sel NC μ r g top) (htop : top ≤ lim.space) (hcode : code < NC)
    (hdg : ∀ (f : Fin F) (d : Fin ((G.fam τ).L+1)),
      μ (dg+f.val*((G.fam τ).L+1)+d.val) = ((h2Q3ClsOf (G.fam τ) code f d : ℕ) : ℤ))
    (hdgIn : H2Q3SIn r 0 top dg (F*((G.fam τ).L+1))) (hS : Std lim) (hdep : d+4 ≤ lim.depth)
    (hOW : ((h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) (G.fam τ).L : ℕ) : ℤ) ≤ lim.word)
    (hnS : ∀ f, ((G.fam τ).U f).n ≤ h2QSites x hp)
    (hval : (G.fam τ).ValidCls D.anchor (h2Q3ClsOf (G.fam τ) code))
    (f : Fin F) (u sc : ℕ) (hu : top ≤ u) (husc : u+h2Q3SCtxW (G.fam τ).L ≤ sc)
    (hsc : sc+(((G.fam τ).U f).n+((G.fam τ).U f).L+8) ≤ lim.space) :
    IMeets lim P A.ctx d [(g : ℤ),(τ.val : ℤ),(code : ℤ),(f.val : ℤ),(u : ℤ),(sc : ℤ),(dg : ℤ)] μ r
      (h2q3s7aCc C c3*((F+1)*((G.fam τ).L+2)+(((G.fam τ).U f).n+((G.fam τ).U f).L+2)^3))
      (fun _ μ' r' =>
        SameOn (fun z => (z < u ∨ u+h2Q3SCtxW (G.fam τ).L ≤ z) ∧
          (z < sc ∨ sc+(((G.fam τ).U f).n+((G.fam τ).U f).L+8) ≤ z)) μ μ' ∧ r ⊆ r' ∧
        H2Q3SCtxAt ((G.fam τ).U f) ((G.fam τ).uact (selPolicy C (sel τ)) (h2Q3ClsOf (G.fam τ) code) f)
          ((G.fam τ).clsρ (h2Q3ClsOf (G.fam τ) code) f) μ' r' u (u+h2Q3SCtxW (G.fam τ).L) ∧
        H2Q3SBnd ((G.fam τ).U f) ((G.fam τ).uact (selPolicy C (sel τ)) (h2Q3ClsOf (G.fam τ) code) f)
          ((G.fam τ).clsρ (h2Q3ClsOf (G.fam τ) code) f)) := by
  obtain ⟨L, nmax, unitTab, nTab, cat, polTab, hSeg, hgIn, hfam, hNC, hunit, hunitIn, hn, hnIn, hcat,
    hpol, hpolIn⟩ := hG
  obtain ⟨hL, hnm⟩ := hfam τ
  subst hL
  have hw := hS.const_le
  have hsp := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsp
  have hτ := τ.isLt
  have hfF := f.isLt
  have hUL : ((G.fam τ).U f).L = (G.fam τ).L := (G.fam τ).hL f
  have hUW : h2Q3SUnitWord ((G.fam τ).U f).n (G.fam τ).L ≤ h2Q3SUnitWord (h2QSites x hp) (G.fam τ).L :=
    h2q3s7a_unitWord_mono _ (hnS f)
  have hO1 : 1 ≤ h2Q3SUnitWord (h2QSites x hp) (G.fam τ).L := by
    have := h2q3s7a_unitWord_ge (h2QSites x hp) (G.fam τ).L; omega
  have hOWw : ((h2Q3SOwnW C : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast Nat.le_mul_of_pos_right _ hO1) hOW
  have hUWw : ((h2Q3SUnitWord (h2QSites x hp) (G.fam τ).L : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast Nat.le_mul_of_pos_left _ (h2Q3SOwnW_pos C)) hOW
  have hLw : ((G.fam τ).L : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (show (G.fam τ).L ≤ _ from
      (Nat.le_succ _).trans (h2q3s7a_unitWord_L (h2QSites x hp) (G.fam τ).L))) hUWw
  -- the policy entry
  have hcode' : h2Q3ClsCode (G.fam τ) (h2Q3ClsOf (G.fam τ) code) = code :=
    h2q3s7a_clsCode_clsOf (G.fam τ) code (by rw [hnm, ← hNC]; exact hcode)
  have hpolE := hpol τ _ hval f
  rw [hcode'] at hpolE
  set b := sel τ (h2Q3ClsOf (G.fam τ) code) f with hb
  -- the catalogs
  obtain ⟨hcS, hcSpan, hcF⟩ := hcat
  have hjL : min b.action.depth (G.fam τ).L ≤ (G.fam τ).L := min_le_right _ _
  obtain ⟨pJ, hJ1, hJ2, hJ3, hJ4⟩ := hcF τ f ⟨min b.action.depth (G.fam τ).L, by omega⟩
  obtain ⟨pL, hL1, hL2, hL3, hL4⟩ := hcF τ f ⟨(G.fam τ).L, by omega⟩
  -- the data
  obtain ⟨E, hE⟩ : ∃ E : H2q3s7aC, E = ⟨g, τ.val, code, f.val, u, sc, dg, F, (G.fam τ).L, NC, unitTab,
      nTab, cat, polTab, ((G.fam τ).U f).n, ((G.fam τ).U f).h, b.1.val, b.2.val,
      min b.action.depth (G.fam τ).L, pJ, (((G.fam τ).U f).catalog (min b.action.depth (G.fam τ).L)).length,
      pL, (((G.fam τ).U f).catalog (G.fam τ).L).length, ((G.fam τ).U f).sizes,
      fun t => code/((G.fam τ).nmax+1)^(f.val*((G.fam τ).L+1)+t) % ((G.fam τ).nmax+1),
      fun t => (b.action.owners.getD t 0).num.toNat, fun t => (b.action.owners.getD t 0).den, top⟩ :=
    ⟨_, rfl⟩
  have hidx1 := h2q3s7a_idx_lt (M := 1) (t := 0) hτ hcode (by norm_num)
  have hkF : ∀ t, t < 2 → ((τ.val*NC+code)*F+f.val)*2+t < T*NC*F*2 := fun t ht =>
    h2q3s7a_idx_lt (T := T*NC) (by omega) hfF ht
  have hcJ : ∀ (j t : ℕ), j < (G.fam τ).L+1 → t < 2 →
      ((τ.val*F+f.val)*((G.fam τ).L+1)+j)*2+t < T*F*((G.fam τ).L+1)*2 := fun j t hj ht => by
    have := h2q3s7a_idx_lt hτ hfF hj
    omega
  have hrowlt : ∀ t, t < (G.fam τ).L+2 →
      (τ.val*F+f.val)*((G.fam τ).L+2)+t < T*F*((G.fam τ).L+2) := fun t ht => h2q3s7a_idx_lt hτ hfF ht
  have hdgf : f.val*((G.fam τ).L+1)+((G.fam τ).L+1) ≤ F*((G.fam τ).L+1) := by
    have : (f.val+1)*((G.fam τ).L+1) ≤ F*((G.fam τ).L+1) := Nat.mul_le_mul_right _ hfF
    rw [Nat.succ_mul] at this; exact this
  have hM : E.LMem lim μ r := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [H2q3s7aC.row, H2q3s7aC.pidx, H2q3s7aC.cJ, H2q3s7aC.cL, hE]
    · exact hSeg 1 (by simp)
    · exact hSeg 2 (by simp)
    · exact hSeg 4 (by simp)
    · exact hSeg 5 (by simp)
    · exact hSeg 6 (by simp)
    · exact hSeg 7 (by simp)
    · exact hSeg 8 (by simp)
    · exact fun t ht => h2q3s7a_in_mem hgIn t ht
    · exact hgIn.2.1
    · exact hn τ f
    · have := h2q3s7a_in_mem hnIn (τ.val*F+f.val) (by have := h2q3s7a_idx_lt (M := 1) (t := 0) hτ hfF (by norm_num); omega)
      rwa [← Nat.add_assoc] at this
    · have := hnIn.2.1
      have := h2q3s7a_idx_lt (M := 1) (t := 0) hτ hfF (by norm_num)
      omega
    · have := hunit τ f 0 (by simp)
      simpa using this
    · intro t ht
      have := hunit τ f (t+1) (by simp; omega)
      rw [show unitTab+(τ.val*F+f.val)*((G.fam τ).L+2)+(t+1) =
        unitTab+(τ.val*F+f.val)*((G.fam τ).L+2)+1+t by omega] at this
      rw [this]; simp
    · intro t ht
      have := h2q3s7a_in_mem hunitIn _ (hrowlt t ht)
      rwa [← Nat.add_assoc] at this
    · have := hrowlt ((G.fam τ).L+1) (by omega)
      have := hunitIn.2.1
      omega
    · exact hpolE 0 (by simp)
    · exact hpolE 1 (by simp)
    · intro t ht
      have := h2q3s7a_in_mem hpolIn _ (hkF t ht)
      rwa [← Nat.add_assoc] at this
    · have := hkF 1 (by norm_num)
      have := hpolIn.2.1
      omega
    · exact hJ1 0 (by simp)
    · exact hJ1 1 (by simp)
    · intro t ht
      have := h2q3s7a_span_mem hcSpan _ (hcJ (min b.action.depth (G.fam τ).L) t (by omega) ht)
      rwa [← Nat.add_assoc] at this
    · have := hcJ (min b.action.depth (G.fam τ).L) 1 (by omega) (by norm_num)
      omega
    · exact hL1 0 (by simp)
    · exact hL1 1 (by simp)
    · intro t ht
      have := h2q3s7a_span_mem hcSpan _ (hcJ (G.fam τ).L t (by omega) ht)
      rwa [← Nat.add_assoc] at this
    · have := hcJ (G.fam τ).L 1 (by omega) (by norm_num)
      omega
    · intro t ht
      exact hdg f ⟨t, by omega⟩
    · intro t ht
      have := h2q3s7a_in_mem hdgIn (f.val*((G.fam τ).L+1)+t) (by omega)
      rwa [← Nat.add_assoc] at this
    · have := hdgIn.2.1
      omega
  -- the pure facts
  have hshE : ∀ t (ht : t ≤ (G.fam τ).L),
      E.sh t = ((G.fam τ).U f).shellSize ⟨t, by omega⟩ := by
    intro t ht
    simp only [H2q3s7aC.sh, hE]
    unfold UnitSpec.shellSize
    simp only [hUL]
  have hrhoE : ∀ t (ht : t ≤ (G.fam τ).L),
      E.rho t = (G.fam τ).clsρ (h2Q3ClsOf (G.fam τ) code) f ⟨t, by omega⟩ := by
    intro t ht; rw [hE]; rfl
  have hp : H2q3s7aCPure E lim := by
    refine ⟨fun t ht => ?_, ?_, fun t ht => ?_, fun t => ?_, fun t => ?_⟩
    · simp only [hE]; exact ((G.fam τ).U f).hmono (Nat.le_succ t)
    · simp only [hE]; have := ((G.fam τ).U f).hsize; rwa [hUL] at this
    · rw [hE] at ht
      rw [hrhoE t ht, hshE t ht]; exact hval.2 f _
    · simp only [hE]; exact Rat.den_pos _
    · simp only [hE]
      have hq : (b.action.owners.getD t 0).num.toNat+(b.action.owners.getD t 0).den+1 ≤
          h2Q3SOwnW C := by
        rcases lt_or_ge t b.action.owners.length with ht | ht
        · have hm : b.action.owners.getD t 0 ∈ b.action.owners := by
            rw [List.getD_eq_getElem _ _ ht]; exact List.getElem_mem _
          have := h2Q3SOwnW_bound C b _ hm
          omega
        · rw [List.getD_eq_default _ _ ht]
          have h1 := h2Q3SOwnW_menu C
          have h2 := b.1.isLt
          simp
          omega
      have hh : ((G.fam τ).U f).h ≤ h2Q3SUnitWord (h2QSites x hp) (G.fam τ).L := by
        have := ((G.fam τ).U f).hh
        have := hnS f
        have := h2q3s7a_unitWord_ge (h2QSites x hp) (G.fam τ).L
        omega
      exact le_trans (by exact_mod_cast Nat.mul_le_mul hq hh) hOW
  -- the menu
  have hmenu0 : IMeets lim P (A.valid+2) (d+1)
      [(E.a : ℤ),(E.i : ℤ),((0 : ℕ) : ℤ),((0 : ℕ) : ℤ),(E.L : ℤ)] μ r (80*h2q3s7aMS C+80)
      (fun ret μ' r' => ret = (E.j : ℤ) ∧ μ' = μ ∧ r' = r) := by
    simp only [hE]
    refine h2q3s7a_IMeets_mono (h2q3s7a_menu_meets C hPm hS hOWw b (mode := 0) (t := 0)
      (by norm_num) (by push_cast; omega) hLw μ r) le_rfl ?_
    rintro ret μ' r' ⟨h1, h2, h3⟩
    exact ⟨by rw [h1]; simp [h2q3s7aMenuVal], h2, h3⟩
  have hmenu : ∀ (mode t : ℕ) (μ' : ℕ → ℤ) (r' : Set ℤ), mode = 1 ∨ mode = 2 → t ≤ E.L →
      IMeets lim P (A.valid+2) (d+1) [(E.a : ℤ),(E.i : ℤ),(mode : ℤ),(t : ℤ),(E.L : ℤ)] μ' r'
        (80*h2q3s7aMS C+80)
        (fun ret μ'' r'' => ret = ((if mode = 1 then E.num t else E.den t : ℕ) : ℤ) ∧ μ'' = μ' ∧
          r'' = r') := by
    intro mode t μ' r' hm ht
    simp only [hE] at ht ⊢
    refine h2q3s7a_IMeets_mono (h2q3s7a_menu_meets C hPm hS hOWw b (mode := mode) (t := t)
      (by omega) (le_trans (by exact_mod_cast ht) hLw) hLw μ' r') le_rfl ?_
    rintro ret μ'' r'' ⟨h1, h2, h3⟩
    refine ⟨?_, h2, h3⟩
    rw [h1]
    rcases hm with rfl | rfl <;> simp [h2q3s7aMenuVal]
  -- `consts`
  have hAcj : ((G.fam τ).uact (selPolicy C (sel τ)) (h2Q3ClsOf (G.fam τ) code) f).j =
      min b.action.depth (G.fam τ).L := by
    show min _ ((G.fam τ).U f).L = _; rw [hUL]; rfl
  have hcons' : ∀ (μ1 : ℕ → ℤ) (r1 : Set ℤ), E.Done μ r (h2q3s7aCellD E.L (E.L+1)) μ1 r1 →
      IMeets lim P A.consts (d+1) [(E.u : ℤ),(E.sc : ℤ)] μ1 r1
        (c3*(((G.fam τ).U f).n+((G.fam τ).U f).L+2)^3)
        (fun _ μ' r' => SameOn (fun z => (z < u+8 ∨ u+11 ≤ z) ∧
            (z < sc ∨ sc+(((G.fam τ).U f).n+((G.fam τ).U f).L+8) ≤ z)) μ1 μ' ∧ r1 ⊆ r' ∧
          H2Q3SCtxAt ((G.fam τ).U f) ((G.fam τ).uact (selPolicy C (sel τ)) (h2Q3ClsOf (G.fam τ) code) f)
            ((G.fam τ).clsρ (h2Q3ClsOf (G.fam τ) code) f) μ' r' u (u+h2Q3SCtxW (G.fam τ).L)) := by
    intro μ1 r1 hD
    have hraw := h2q3s7a_ctxRaw (U := (G.fam τ).U f)
      (Ac := (G.fam τ).uact (selPolicy C (sel τ)) (h2Q3ClsOf (G.fam τ) code) f)
      (ρ := (G.fam τ).clsρ (h2Q3ClsOf (G.fam τ) code) f) hD
      (by rw [hE]; exact hUL) (by rw [hE]) (by rw [hE]) (by rw [hAcj, hE])
      (by rw [hAcj, hE]) (by rw [hE, hUL])
      (fun e => by rw [hrhoE e.val (by have := e.isLt; omega)])
      (fun e => ?_) (fun t => by rw [hE]) (by rw [hE]; exact hu)
      (by rw [hAcj, hUL]; simpa [hE] using hJ2) (by rw [hAcj, hUL]; simpa [hE] using hJ4)
      (by rw [hAcj, hUL]; simpa [hE] using hJ3)
      (by rw [hUL]; simpa [hE] using hL2) (by rw [hUL]; simpa [hE] using hL4)
      (by rw [hUL]; simpa [hE] using hL3)
    · have hBnd : H2Q3SBnd ((G.fam τ).U f)
          ((G.fam τ).uact (selPolicy C (sel τ)) (h2Q3ClsOf (G.fam τ) code) f)
          ((G.fam τ).clsρ (h2Q3ClsOf (G.fam τ) code) f) := fun e =>
        ⟨(hval.2 f e).trans (h2q3s7a_shell_le_n _ e),
          (h2q3s7a_w_le _ _ _ e).trans ((Nat.sub_le _ _).trans (h2q3s7a_shell_le_n _ e))⟩
      have hlim : H2Q3SUnitLim ((G.fam τ).U f) lim (d+1) 3 :=
        ⟨hS, by omega, le_trans (by rw [hUL]; exact_mod_cast hUW) hUWw⟩
      have := hcons lim (d+1) _ _ _ μ1 r1 u (u+h2Q3SCtxW ((G.fam τ).U f).L) sc 0 0 0 hlim
        (by simpa [hE] using hraw) hBnd (by rw [hUL]; exact husc) hsc
      simp only [hE]
      rw [hUL] at this ⊢
      exact this
    · have he : e.val ≤ (G.fam τ).L := by have := e.isLt; omega
      refine (h2q3s7a_w_eq _ _ b.action e).trans ?_
      unfold H2q3s7aC.w
      rw [hshE e.val he, hrhoE e.val he]
      have ej : E.j = min b.action.depth (G.fam τ).L := by rw [hE]
      have en : ∀ t, E.num t = (b.action.owners.getD t 0).num.toNat := by intro t; rw [hE]
      have ed : ∀ t, E.den t = (b.action.owners.getD t 0).den := by intro t; rw [hE]
      have em : min b.action.depth ((G.fam τ).U f).L = min b.action.depth (G.fam τ).L := by rw [hUL]
      rw [ej, en, ed, em]
  -- the body
  refine ⟨_, hPc, ?_⟩
  have hEnds := h2q3s7a_ctx_ends (E := E) (P := P) (d := d) (menu := A.valid+2) (consts := A.consts)
    hS (by omega) hM hp (by simp only [hE]; exact htop) (by simp only [hE]; exact hfF)
    (by simp only [hE]; exact hjL) (by simp only [hE]; exact hu)
    (by simp only [hE]; unfold h2Q3SCtxW at husc; omega) hmenu0 hmenu hcons'
  have hfr : frame [(E.g : ℤ),(E.tau : ℤ),(E.code : ℤ),(E.f : ℤ),(E.u : ℤ),(E.sc : ℤ),(E.dg : ℤ)] =
      frame [(g : ℤ),(τ.val : ℤ),(code : ℤ),(f.val : ℤ),(u : ℤ),(sc : ℤ),(dg : ℤ)] := by rw [hE]
  rw [hfr] at hEnds
  have eL : E.L = (G.fam τ).L := by rw [hE]
  have eh : E.h = ((G.fam τ).U f).h := by rw [hE]
  refine hEnds.mono ?_ ?_
  · rw [eL, eh]
    have := h2q3s7a_ctx_time (h2q3s7aMS C) c3 ((G.fam τ).U f).n (G.fam τ).L ((G.fam τ).U f).h
      ((G.fam τ).U f).hh
    rw [hUL]
    unfold h2q3s7aCc
    exact this.trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
  · rintro σ' r' ⟨μ1, r1, ret, hD, hSame, hsub, hAt⟩
    rw [eL] at hD
    refine ⟨fun z hz => ?_, fun z hz => hsub (hD.1 hz), hAt, fun e =>
      ⟨(hval.2 f e).trans (h2q3s7a_shell_le_n _ e),
        (h2q3s7a_w_le _ _ _ e).trans ((Nat.sub_le _ _).trans (h2q3s7a_shell_le_n _ e))⟩⟩
    obtain ⟨hz1, hz2⟩ := hz
    unfold h2Q3SCtxW at hz1
    rw [hSame z ⟨by omega, hz2⟩]
    refine hD.2.2 z fun o ho => ?_
    have eu : E.u = u := by rw [hE]
    unfold h2q3s7aCellD at ho
    rw [eu]
    omega

end H2q3s5

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P7a: the class part (`valid`, `ctx` and the compiled menu)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

/-- The library: `valid`, `ctx`, then the menu table (called by `ctx` at `A.valid+2`). -/
def h2q3s7aLib (C : MixCert) (A : H2Q3SAddr) : Program :=
  [h2q3s7aValidBody, h2q3s7aCtxBody (A.valid+2) A.consts,
    h2q3s7aMenuBody (PriceTreeReplay.decodedMenu C.g C.tree)]

def h2q3s7aPart (C : MixCert) (c3 : ℕ) : H2Q3SPart 2 (fun A => ![A.valid, A.ctx])
    (fun A P => H2Q3SConstSpec c3 A P) (H2Q3SClassSpec C (h2q3s7aCc C c3)) where
  lib := h2q3s7aLib C
  len := 3
  hlen := fun _ => rfl
  ent := ![0, 1]
  spec := by
    intro A P base hown hinst hcons
    have hA0 : A.valid = base := by simpa using hown 0
    have hA1 : A.ctx = base+1 := by simpa using hown 1
    have hPv : P[A.valid]? = some h2q3s7aValidBody := by
      rw [hA0]; simpa [h2q3s7aLib] using hinst 0 (by simp [h2q3s7aLib])
    have hPc : P[A.ctx]? = some (h2q3s7aCtxBody (A.valid+2) A.consts) := by
      rw [hA1]; simpa [h2q3s7aLib] using hinst 1 (by simp [h2q3s7aLib])
    have hPm : P[A.valid+2]? = some (h2q3s7aMenuBody (PriceTreeReplay.decodedMenu C.g C.tree)) := by
      rw [hA0]; simpa [h2q3s7aLib] using hinst 2 (by simp [h2q3s7aLib])
    intro lim d x _ hp D hc F T G sel NC μ r g top τ code dg hG htop hcode hdg hdgIn hS hdep hUW hOW hnS
      hsum
    refine ⟨H2q3s5.h2q3s7a_IMeets_mono (H2q3s5.h2q3s7a_valid_meets C G sel τ hPv hG htop hdg hdgIn hS
      hsum hUW) (Nat.mul_le_mul_right _ (by unfold h2q3s7aCc; omega)) fun _ _ _ h => h, ?_⟩
    intro hval f u sc hu husc hsc
    exact H2q3s5.h2q3s7a_ctx_meets C c3 A hPc hPm hcons G sel τ hG htop hcode hdg hdgIn hS hdep hOW
      hnS hval f u sc hu husc hsc

/-- (P7a, M/L) Class validity and the unit context. -/
theorem h2Q3S_p7a_class_done : stub_pi% @h2Q3S_p7a_class.stmt :=
  fun C c3 => ⟨h2q3s7aCc C c3, ⟨h2q3s7aPart C c3⟩⟩

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Samples math: class codes decode back (`h2Q3S_clsOf_code`)
-/

namespace APSPResearch
namespace Frontier

open APSPResearch.Mix

noncomputable section

theorem h2Q3S_radix_digit (B : ℕ) (g : ℕ → ℕ) :
    ∀ (m : ℕ), (∀ j < m, g j < B) → ∀ i < m,
      (∑ j ∈ Finset.range m, g j * B^j) / B^i % B = g i := by
  intro m
  induction m with
  | zero => intro _ i hi; omega
  | succ m ih =>
    intro hg i hi
    have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (hg 0 (by omega))
    have hsm : (∑ j ∈ Finset.range m, g j * B^j) < B^m := by
      have : ∀ m, (∀ j < m, g j < B) → (∑ j ∈ Finset.range m, g j * B^j) < B^m := by
        intro m
        induction m with
        | zero => intro _; simp
        | succ m ih2 =>
          intro h
          rw [Finset.sum_range_succ, pow_succ]
          have := ih2 (fun j hj => h j (by omega))
          have h2 := h m (by omega)
          nlinarith [Nat.zero_le (g m), pow_pos hB m]
      exact this m (fun j hj => hg j (by omega))
    rw [Finset.sum_range_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · have hm : B^m = B^i * B^(m-i) := by rw [← pow_add]; congr 1; omega
      have hm2 : B^(m-i) = B * B^(m-i-1) := by rw [← pow_succ']; congr 1; omega
      have e1 : g m * B^m = B^i * (B * (g m * B^(m-i-1))) := by
        rw [hm, hm2]; ring
      rw [e1, Nat.add_mul_div_left _ _ (pow_pos hB i)]
      rw [Nat.add_mod, Nat.mul_mod_right, add_zero, Nat.mod_mod]
      exact ih (fun j hj => hg j (by omega)) i hi
    · rw [Nat.add_mul_div_right _ _ (pow_pos hB i)]
      rw [Nat.div_eq_of_lt hsm, zero_add]
      exact Nat.mod_eq_of_lt (hg _ (by omega))

theorem h2Q3S_clsOf_code_done : stub_pi% @h2Q3S_clsOf_code.stmt := by
  intro F fam c
  funext f d
  apply Fin.ext
  let g : ℕ → ℕ := fun j => if h : j < F*(fam.L+1) then
    (c ⟨j/(fam.L+1), by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; exact h⟩ ⟨j%(fam.L+1), Nat.mod_lt _ (by omega)⟩).val
    else 0
  have hsum : h2Q3ClsCode fam c = ∑ j ∈ Finset.range (F*(fam.L+1)), g j * (fam.nmax+1)^j := by
    unfold h2Q3ClsCode
    rw [← Fin.sum_univ_eq_sum_range (fun j => g j * (fam.nmax+1)^j) (F*(fam.L+1))]
    rw [← Fintype.sum_prod_type' (fun (f : Fin F) (d : Fin (fam.L+1)) =>
      (c f d).val*(fam.nmax+1)^(f.val*(fam.L+1)+d.val))]
    refine Fintype.sum_equiv (finProdFinEquiv (m := F) (n := (fam.L+1))).symm _ _ ?_ |>.symm
    intro x
    have hx := x.isLt
    simp only [g, dif_pos hx, finProdFinEquiv_symm_apply, Fin.coe_divNat, Fin.coe_modNat]
    rw [Nat.div_add_mod']
    rfl
  have hdig := h2Q3S_radix_digit (fam.nmax+1) g (F*(fam.L+1)) (fun j hj => by
    simp only [g, dif_pos hj]; exact (c _ _).isLt) (f.val*(fam.L+1)+d.val)
    (by have := f.isLt; have := d.isLt; nlinarith)
  show (h2Q3ClsCode fam c / (fam.nmax+1)^(f.val*(fam.L+1)+d.val)) % (fam.nmax+1) = _
  rw [hsum, hdig]
  have hf : f.val*(fam.L+1)+d.val < F*(fam.L+1) := by have := f.isLt; have := d.isLt; nlinarith
  simp only [g, hf, dite_true]
  have e1 : (f.val*(fam.L+1)+d.val)/(fam.L+1) = f.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt d.isLt, zero_add]
  have e2 : (f.val*(fam.L+1)+d.val)%(fam.L+1) = d.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt d.isLt]
  congr 2 <;> apply Fin.ext <;> simp [e1, e2]

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P7c: the stage body, the program and its data

Registers: frame `0 b, 1 r, 2 fr`; loaded `3 rd, 4 cat, 5 sh, 6 pre, 7 pol, 8 dsc, 9 geo,`
`10 anchor, 11 nI, 12 F, 13 T, 14 L, 15 nmax, 16 partTab, 17 unitTab, 18 NC, 19 polTab`;
computed `20 nTab = fr+10, 21 dg = nTab+TF, 22 smpTab = dg+TFL+TF, 23 top = smpTab+TNC·F`;
working `24 bump, 25 τ, 26 code, 27 f, 28 i, 29 tmp, 30 carry, 31 valid?, 32 u, 33 sc,`
`34 o', 35 F(L+1), 36 τF, 37 (ctx result)`.

Layout from `fr`: the globals (10 cells), `nTab` (`T·F`), the odometer `dg` (`T·F·(L+1)` cells
allocated, the first `F(L+1)` used and reset per `τ`), `smpTab` (`T·NC·F`), then per valid unit
the context at `u`, and the unit run at `sc = u+ctxW` (the `consts` scratch is dead by then),
and finally the record `[fr',rd,cat,sh,pre,pol,smpTab]`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

/-- Stores of registers `ys` at `v x + t, v x + t+1, …`. -/
def h2q3s7cStores (x : ℕ) : ℕ → List ℕ → Stmt
  | _, [] => .skip
  | t, y :: ys => .store (v x +' k t) (v y) ;; h2q3s7cStores x (t+1) ys

/-- The loads and the computed addresses. -/
def h2q3s7cLoad : Stmt :=
  .set 3 (M (v 1 +' k 1)) ;; .set 4 (M (v 1 +' k 2)) ;; .set 5 (M (v 1 +' k 3)) ;;
  .set 6 (M (v 1 +' k 4)) ;; .set 7 (M (v 1 +' k 5)) ;;
  .set 8 (M (v 3 +' k 2)) ;; .set 9 (M (v 3 +' k 3)) ;;
  .set 10 (M (v 8 +' k 4)) ;; .set 11 (M (v 8 +' k 0)) ;;
  .set 12 (M (v 9 +' k 0)) ;; .set 13 (M (v 9 +' k 1)) ;; .set 14 (M (v 9 +' k 2)) ;;
  .set 15 (M (v 9 +' k 3)) ;; .set 16 (M (v 9 +' k 4)) ;; .set 17 (M (v 9 +' k 6)) ;;
  .set 18 (M (v 7 +' k 0)) ;; .set 19 (M (v 7 +' k 1)) ;;
  .set 20 (v 2 +' k 10) ;;
  .set 21 (v 20 +' (v 13 *' v 12)) ;;
  .set 22 ((v 21 +' ((v 13 *' v 12) *' v 14)) +' (v 13 *' v 12)) ;;
  .set 23 (v 22 +' ((v 13 *' v 12) *' v 18))

/-- The globals `[T,F,L,nmax,NC,unitTab,nTab,cat,polTab,anchor]` at `fr`. -/
def h2q3s7cGlob : Stmt := h2q3s7cStores 2 0 [13, 12, 14, 15, 18, 17, 20, 4, 19, 10]

/-- One partition row: the unit sizes `n` of `τ`. -/
def h2q3s7cCountRow : Stmt :=
  .set 36 (v 25 *' v 12) ;;
  Stmt.for 27 (v 12) (.store ((v 20 +' v 36) +' v 27) (k 0)) ;;
  Stmt.for 28 (v 11) (.set 29 (M ((v 16 +' (v 25 *' v 11)) +' v 28)) ;;
    .store ((v 20 +' v 36) +' v 29) (M ((v 20 +' v 36) +' v 29) +' k 1))

/-- The unit-size table and the zeroed `smpTab`. -/
def h2q3s7cCount : Stmt :=
  Stmt.for 25 (v 13) h2q3s7cCountRow ;;
  .set 29 ((v 13 *' v 12) *' v 18) ;;
  Stmt.for 28 (v 29) (.store (v 22 +' v 28) (k 0))

/-- One odometer digit. -/
def h2q3s7cOdoStep : Stmt :=
  .ite (v 30 =' k 1)
    (.ite (M (v 21 +' v 28) =' v 15) (.store (v 21 +' v 28) (k 0))
      (.store (v 21 +' v 28) (M (v 21 +' v 28) +' k 1) ;; .set 30 (k 0)))
    .skip

/-- One unit of a valid class: context, unit run, `smpTab` entry, bump. -/
def h2q3s7cUnit (ctx unitRun : ℕ) : Stmt :=
  .set 32 (v 24) ;;
  .set 33 (v 32 +' ((v 14 *' k 3) +' k 14)) ;;
  .call ctx [v 2, v 25, v 26, v 27, v 32, v 33, v 21] 37 ;;
  .call unitRun [v 32, v 33] 34 ;;
  .store (v 22 +' ((((v 25 *' v 18) +' v 26) *' v 12) +' v 27)) (v 33) ;;
  .set 24 (v 34)

/-- One class code. -/
def h2q3s7cCode (valid ctx unitRun : ℕ) : Stmt :=
  .call valid [v 2, v 25, v 26, v 21] 31 ;;
  .ite (v 31 =' k 1) (Stmt.for 27 (v 12) (h2q3s7cUnit ctx unitRun)) .skip ;;
  .set 30 (k 1) ;;
  Stmt.for 28 (v 35) h2q3s7cOdoStep

/-- One partition. -/
def h2q3s7cTau (valid ctx unitRun : ℕ) : Stmt :=
  .set 35 ((v 12 *' v 14) +' v 12) ;;
  Stmt.for 28 (v 35) (.store (v 21 +' v 28) (k 0)) ;;
  Stmt.for 26 (v 18) (h2q3s7cCode valid ctx unitRun)

/-- The record `[fr',rd,cat,sh,pre,pol,smpTab]` at `bump`. -/
def h2q3s7cRec : Stmt :=
  .set 0 (v 24) ;; .set 29 (v 0 +' k 7) ;; h2q3s7cStores 0 0 [29, 3, 4, 5, 6, 7, 22]

def h2q3s7cBody (valid ctx unitRun : ℕ) : Stmt :=
  h2q3s7cLoad ;; h2q3s7cGlob ;; h2q3s7cCount ;;
  .set 24 (v 23) ;;
  Stmt.for 25 (v 13) (h2q3s7cTau valid ctx unitRun) ;;
  h2q3s7cRec

/-- The values of the fixed registers. -/
structure H2q3s7cD where
  b : ℕ
  r : ℕ
  fr : ℕ
  rd : ℕ
  cat : ℕ
  sh : ℕ
  pre : ℕ
  pol : ℕ
  dsc : ℕ
  geo : ℕ
  anchor : ℕ
  nI : ℕ
  F : ℕ
  T : ℕ
  L : ℕ
  nmax : ℕ
  partTab : ℕ
  unitTab : ℕ
  NC : ℕ
  polTab : ℕ

namespace H2q3s7cD

variable (E : H2q3s7cD)

def nTab : ℕ := E.fr+10
def dg : ℕ := E.nTab+E.T*E.F
def smpTab : ℕ := E.dg+E.T*E.F*E.L+E.T*E.F
def top : ℕ := E.smpTab+E.T*E.F*E.NC

def vals : List ℕ := [E.b, E.r, E.fr, E.rd, E.cat, E.sh, E.pre, E.pol, E.dsc, E.geo, E.anchor, E.nI,
  E.F, E.T, E.L, E.nmax, E.partTab, E.unitTab, E.NC, E.polTab, E.nTab, E.dg, E.smpTab, E.top]

/-- Registers below `k` hold their values. -/
def Pref (k : ℕ) (loc : ℕ → ℤ) : Prop := ∀ y, y < k → loc y = ((E.vals.getD y 0 : ℕ) : ℤ)

abbrev Regs (loc : ℕ → ℤ) : Prop := E.Pref 24 loc

theorem Pref.get {E : H2q3s7cD} {k : ℕ} {loc : ℕ → ℤ} (h : E.Pref k loc) (y : ℕ) (hy : y < k)
    {z : ℕ} (hz : E.vals.getD y 0 = z) : loc y = (z : ℤ) := by rw [h y hy, hz]

theorem Pref.frame {E : H2q3s7cD} {k : ℕ} {loc loc' : ℕ → ℤ} (h : E.Pref k loc)
    (ho : ∀ y, y < k → loc' y = loc y) : E.Pref k loc' := fun y hy => by rw [ho y hy]; exact h y hy

theorem Pref.upd {E : H2q3s7cD} {k x : ℕ} {loc : ℕ → ℤ} (h : E.Pref k loc) (hx : k ≤ x) (z : ℤ) :
    E.Pref k (Function.update loc x z) :=
  h.frame fun y hy => by simp [Function.update_apply, show y ≠ x by omega]

theorem Pref.set {E : H2q3s7cD} {k : ℕ} {loc loc' : ℕ → ℤ} (h : E.Pref k loc)
    (hk : loc' k = ((E.vals.getD k 0 : ℕ) : ℤ)) (ho : ∀ y, y ≠ k → loc' y = loc y) :
    E.Pref (k+1) loc' := fun y hy => by
  rcases Nat.lt_succ_iff_lt_or_eq.mp hy with h' | h'
  · rw [ho y (by omega)]; exact h y h'
  · subst h'; exact hk

end H2q3s7cD

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P7c: the loads, the computed addresses and the stores of registers
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

namespace H2q3s7cD

variable (E : H2q3s7cD)

/-- What the loads read. -/
structure LMem (lim : Limits) (μ : ℕ → ℤ) (r : Set ℤ) : Prop where
  sp : E.top ≤ lim.space
  hr : E.r+6 ≤ E.fr
  r1 : μ (E.r+1) = E.rd
  r2 : μ (E.r+2) = E.cat
  r3 : μ (E.r+3) = E.sh
  r4 : μ (E.r+4) = E.pre
  r5 : μ (E.r+5) = E.pol
  rl : ∀ i, i < 6 → ((E.r+i : ℕ) : ℤ) ∈ r
  hrd : E.rd+4 ≤ E.fr
  d2 : μ (E.rd+2) = E.dsc
  d3 : μ (E.rd+3) = E.geo
  dl : ∀ i, i < 4 → ((E.rd+i : ℕ) : ℤ) ∈ r
  hdsc : E.dsc+9 ≤ E.fr
  s0 : μ (E.dsc+0) = E.nI
  s4 : μ (E.dsc+4) = E.anchor
  sl : ∀ i, i < 9 → ((E.dsc+i : ℕ) : ℤ) ∈ r
  hgeo : E.geo+7 ≤ E.fr
  g0 : μ (E.geo+0) = E.F
  g1 : μ (E.geo+1) = E.T
  g2 : μ (E.geo+2) = E.L
  g3 : μ (E.geo+3) = E.nmax
  g4 : μ (E.geo+4) = E.partTab
  g6 : μ (E.geo+6) = E.unitTab
  gl : ∀ i, i < 7 → ((E.geo+i : ℕ) : ℤ) ∈ r
  hpol : E.pol+3 ≤ E.fr
  p0 : μ (E.pol+0) = E.NC
  p1 : μ (E.pol+1) = E.polTab
  pl : ∀ i, i < 3 → ((E.pol+i : ℕ) : ℤ) ∈ r

theorem top_eq : E.top = E.fr+10+E.T*E.F+E.T*E.F*E.L+E.T*E.F+E.T*E.F*E.NC := by
  unfold top smpTab dg nTab; ring

end H2q3s7cD

namespace H2q3s5

variable {lim : Limits} {P : Program} {d : ℕ}

/-- `k := M[v y + c] ; s`. -/
theorem h2q3s7c_ld {E : H2q3s7cD} {kk y c : ℕ} {s : Stmt} {σ : State} {r : Set ℤ} {T : ℕ}
    {Q : State → Set ℤ → Prop} (hS : Std lim) (hP : E.Pref kk σ.loc) (hy : y < kk)
    (hz : E.vals.getD y 0+c < lim.space)
    (hm : σ.mem (E.vals.getD y 0+c) = ((E.vals.getD kk 0 : ℕ) : ℤ))
    (hl : ((E.vals.getD y 0+c : ℕ) : ℤ) ∈ r) (hT : 5 ≤ T)
    (h : ∀ σ' : State, E.Pref (kk+1) σ'.loc → σ'.mem = σ.mem → (∀ z, kk < z → σ'.loc z = σ.loc z) →
      IEnds lim P d s σ' r (T-5) Q) :
    IEnds lim P d (.set kk (M (v y +' k c)) ;; s) σ r T Q := by
  have hw := hS.const_le
  have hsp := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsp
  refine IEnds.setI (IPR.load (z := E.vals.getD y 0+c) (IPR.addN (IPR.var (hP y hy))
    (IPR.const (n := c) (cS _ (by omega))) (cS _ (by omega))) hz hm hl) (by simp [Expr.cost]; omega)
    fun σ' a o m => ?_
  refine (h σ' (hP.set a o) m fun z hz => o z (by omega)).mono (by simp [Expr.cost]) fun _ _ h => h

/-- `k := e ; s` with `e` of the right value. -/
theorem h2q3s7c_st {E : H2q3s7cD} {kk : ℕ} {e : Expr} {s : Stmt} {σ : State} {r : Set ℤ} {T : ℕ}
    {Q : State → Set ℤ → Prop} (hP : E.Pref kk σ.loc)
    (he : IPR lim σ r e ((E.vals.getD kk 0 : ℕ) : ℤ)) (hT : e.cost+1 ≤ T)
    (h : ∀ σ' : State, E.Pref (kk+1) σ'.loc → σ'.mem = σ.mem → (∀ z, kk < z → σ'.loc z = σ.loc z) →
      IEnds lim P d s σ' r (T-(e.cost+1)) Q) :
    IEnds lim P d (.set kk e ;; s) σ r T Q :=
  IEnds.setI he hT fun σ' a o m => h σ' (hP.set a o) m fun z hz => o z (by omega)

/-- Stores of registers. -/
theorem h2q3s7c_stores (hS : Std lim) (x : ℕ) : ∀ (ys : List ℕ) (t : ℕ) (σ : State) (r : Set ℤ)
    (B : ℕ), σ.loc x = B → B+t+ys.length ≤ lim.space →
    IEnds lim P d (h2q3s7cStores x t ys) σ r (6*ys.length+1) (fun σ' r' => σ'.loc = σ.loc ∧
      r ⊆ r' ∧ (∀ i (hi : i < ys.length), σ'.mem (B+t+i) = σ.loc ys[i] ∧ ((B+t+i : ℕ) : ℤ) ∈ r') ∧
      ∀ z, (z < B+t ∨ B+t+ys.length ≤ z) → σ'.mem z = σ.mem z)
  | [], t, σ, r, B, hx, hB => by
    exact IEnds.skip ⟨rfl, subset_rfl, fun i hi => by simp at hi, fun z _ => rfl⟩
  | y :: ys, t, σ, r, B, hx, hB => by
    have hw := hS.const_le
    have hsp := hS.space_le
    have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
      le_trans (by exact_mod_cast hx) hsp
    simp only [List.length_cons] at hB
    unfold h2q3s7cStores
    refine IEnds.storeI (b := B+t) (IPR.addN (IPR.var hx) (IPR.const (n := t) (cS _ (by omega)))
      (cS _ (by omega))) (IPR.var rfl) (by omega) (by simp [Expr.cost]; omega) fun σ1 l1 m1 o1 => ?_
    have ih := h2q3s7c_stores hS x ys (t+1) σ1 (insert ((B+t : ℕ) : ℤ) r) B (by rw [l1]; exact hx)
      (by omega)
    refine ih.mono (by simp [Expr.cost]; omega) ?_
    rintro σ2 r2 ⟨l2, s2, h2, o2⟩
    refine ⟨l2.trans l1, fun z hz => s2 (Set.mem_insert_of_mem _ hz), fun i hi => ?_, fun z hz => ?_⟩
    · rcases i with _ | i
      · refine ⟨?_, s2 (by simp)⟩
        rw [Nat.add_zero, o2 _ (Or.inl (by omega)), m1]; rfl
      · have := h2 i (by simp at hi; omega)
        rw [show B+t+(i+1) = B+(t+1)+i by omega, this.1, l1]
        exact ⟨rfl, this.2⟩
    · simp only [List.length_cons] at hz
      rw [o2 z (by omega), o1 z (by omega)]

theorem h2q3s7c_load {E : H2q3s7cD} {σ : State} {r : Set ℤ} {μ : ℕ → ℤ} (hS : Std lim)
    (hM : E.LMem lim μ r) (h0 : σ.loc 0 = E.b) (h1 : σ.loc 1 = E.r) (h2 : σ.loc 2 = E.fr)
    (hm : σ.mem = μ) :
    IEnds lim P d h2q3s7cLoad σ r 200 fun σ' r' => E.Regs σ'.loc ∧ σ'.mem = μ ∧ r' = r := by
  have hw := hS.const_le
  have hsp := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsp
  have htop := hM.sp
  rw [E.top_eq] at htop
  have hr := hM.hr
  have hrd := hM.hrd
  have hdsc := hM.hdsc
  have hgeo := hM.hgeo
  have hpol := hM.hpol
  have p3 : E.Pref 3 σ.loc := by
    intro y hy
    interval_cases y
    · exact h0
    · exact h1
    · exact h2
  have m3 := hm
  unfold h2q3s7cLoad
  refine h2q3s7c_ld (y := 1) (c := 1) hS p3 (by decide) (by simp [H2q3s7cD.vals]; omega)
    (by rw [m3]; simpa [H2q3s7cD.vals] using hM.r1) (by simpa [H2q3s7cD.vals] using hM.rl 1 (by decide))
    (by omega) fun σ3 p4 n3 _ => ?_
  have m4 : σ3.mem = μ := n3.trans m3
  refine h2q3s7c_ld (y := 1) (c := 2) hS p4 (by decide) (by simp [H2q3s7cD.vals]; omega)
    (by rw [m4]; simpa [H2q3s7cD.vals] using hM.r2) (by simpa [H2q3s7cD.vals] using hM.rl 2 (by decide))
    (by omega) fun σ4 p5 n4 _ => ?_
  have m5 : σ4.mem = μ := n4.trans m4
  refine h2q3s7c_ld (y := 1) (c := 3) hS p5 (by decide) (by simp [H2q3s7cD.vals]; omega)
    (by rw [m5]; simpa [H2q3s7cD.vals] using hM.r3) (by simpa [H2q3s7cD.vals] using hM.rl 3 (by decide))
    (by omega) fun σ5 p6 n5 _ => ?_
  have m6 : σ5.mem = μ := n5.trans m5
  refine h2q3s7c_ld (y := 1) (c := 4) hS p6 (by decide) (by simp [H2q3s7cD.vals]; omega)
    (by rw [m6]; simpa [H2q3s7cD.vals] using hM.r4) (by simpa [H2q3s7cD.vals] using hM.rl 4 (by decide))
    (by omega) fun σ6 p7 n6 _ => ?_
  have m7 : σ6.mem = μ := n6.trans m6
  refine h2q3s7c_ld (y := 1) (c := 5) hS p7 (by decide) (by simp [H2q3s7cD.vals]; omega)
    (by rw [m7]; simpa [H2q3s7cD.vals] using hM.r5) (by simpa [H2q3s7cD.vals] using hM.rl 5 (by decide))
    (by omega) fun σ7 p8 n7 _ => ?_
  have m8 : σ7.mem = μ := n7.trans m7
  refine h2q3s7c_ld (y := 3) (c := 2) hS p8 (by decide) (by simp [H2q3s7cD.vals]; omega)
    (by rw [m8]; simpa [H2q3s7cD.vals] using hM.d2) (by simpa [H2q3s7cD.vals] using hM.dl 2 (by decide))
    (by omega) fun σ8 p9 n8 _ => ?_
  have m9 : σ8.mem = μ := n8.trans m8
  refine h2q3s7c_ld (y := 3) (c := 3) hS p9 (by decide) (by simp [H2q3s7cD.vals]; omega)
    (by rw [m9]; simpa [H2q3s7cD.vals] using hM.d3) (by simpa [H2q3s7cD.vals] using hM.dl 3 (by decide))
    (by omega) fun σ9 p10 n9 _ => ?_
  have m10 : σ9.mem = μ := n9.trans m9
  refine h2q3s7c_ld (y := 8) (c := 4) hS p10 (by decide) (by simp [H2q3s7cD.vals]; omega)
    (by rw [m10]; simpa [H2q3s7cD.vals] using hM.s4) (by simpa [H2q3s7cD.vals] using hM.sl 4 (by decide))
    (by omega) fun σ10 p11 n10 _ => ?_
  have m11 : σ10.mem = μ := n10.trans m10
  refine h2q3s7c_ld (y := 8) (c := 0) hS p11 (by decide) (by simp [H2q3s7cD.vals]; omega)
    (by rw [m11]; simpa [H2q3s7cD.vals] using hM.s0) (by simpa [H2q3s7cD.vals] using hM.sl 0 (by decide))
    (by omega) fun σ11 p12 n11 _ => ?_
  have m12 : σ11.mem = μ := n11.trans m11
  refine h2q3s7c_ld (y := 9) (c := 0) hS p12 (by decide) (by simp [H2q3s7cD.vals]; omega)
    (by rw [m12]; simpa [H2q3s7cD.vals] using hM.g0) (by simpa [H2q3s7cD.vals] using hM.gl 0 (by decide))
    (by omega) fun σ12 p13 n12 _ => ?_
  have m13 : σ12.mem = μ := n12.trans m12
  refine h2q3s7c_ld (y := 9) (c := 1) hS p13 (by decide) (by simp [H2q3s7cD.vals]; omega)
    (by rw [m13]; simpa [H2q3s7cD.vals] using hM.g1) (by simpa [H2q3s7cD.vals] using hM.gl 1 (by decide))
    (by omega) fun σ13 p14 n13 _ => ?_
  have m14 : σ13.mem = μ := n13.trans m13
  refine h2q3s7c_ld (y := 9) (c := 2) hS p14 (by decide) (by simp [H2q3s7cD.vals]; omega)
    (by rw [m14]; simpa [H2q3s7cD.vals] using hM.g2) (by simpa [H2q3s7cD.vals] using hM.gl 2 (by decide))
    (by omega) fun σ14 p15 n14 _ => ?_
  have m15 : σ14.mem = μ := n14.trans m14
  refine h2q3s7c_ld (y := 9) (c := 3) hS p15 (by decide) (by simp [H2q3s7cD.vals]; omega)
    (by rw [m15]; simpa [H2q3s7cD.vals] using hM.g3) (by simpa [H2q3s7cD.vals] using hM.gl 3 (by decide))
    (by omega) fun σ15 p16 n15 _ => ?_
  have m16 : σ15.mem = μ := n15.trans m15
  refine h2q3s7c_ld (y := 9) (c := 4) hS p16 (by decide) (by simp [H2q3s7cD.vals]; omega)
    (by rw [m16]; simpa [H2q3s7cD.vals] using hM.g4) (by simpa [H2q3s7cD.vals] using hM.gl 4 (by decide))
    (by omega) fun σ16 p17 n16 _ => ?_
  have m17 : σ16.mem = μ := n16.trans m16
  refine h2q3s7c_ld (y := 9) (c := 6) hS p17 (by decide) (by simp [H2q3s7cD.vals]; omega)
    (by rw [m17]; simpa [H2q3s7cD.vals] using hM.g6) (by simpa [H2q3s7cD.vals] using hM.gl 6 (by decide))
    (by omega) fun σ17 p18 n17 _ => ?_
  have m18 : σ17.mem = μ := n17.trans m17
  refine h2q3s7c_ld (y := 7) (c := 0) hS p18 (by decide) (by simp [H2q3s7cD.vals]; omega)
    (by rw [m18]; simpa [H2q3s7cD.vals] using hM.p0) (by simpa [H2q3s7cD.vals] using hM.pl 0 (by decide))
    (by omega) fun σ18 p19 n18 _ => ?_
  have m19 : σ18.mem = μ := n18.trans m18
  refine h2q3s7c_ld (y := 7) (c := 1) hS p19 (by decide) (by simp [H2q3s7cD.vals]; omega)
    (by rw [m19]; simpa [H2q3s7cD.vals] using hM.p1) (by simpa [H2q3s7cD.vals] using hM.pl 1 (by decide))
    (by omega) fun σ19 p20 n19 _ => ?_
  have m20 : σ19.mem = μ := n19.trans m19
  have hTF : E.T*E.F ≤ lim.space := by omega
  refine h2q3s7c_st p20 (IPR.addN (IPR.var (p20.get 2 (by decide) rfl))
    (IPR.const (n := 10) (by push_cast; omega)) (cS _ (by omega))) (by simp [Expr.cost])
    fun σ20 p21 n20 _ => ?_
  have m21 : σ20.mem = μ := n20.trans m20
  refine h2q3s7c_st p21 ((IPR.addN (IPR.var (p21.get 20 (by decide) rfl))
    (IPR.mulN (IPR.var (p21.get 13 (by decide) rfl)) (IPR.var (p21.get 12 (by decide) rfl))
      (cS _ hTF)) (cS _ (by simp [H2q3s7cD.vals, H2q3s7cD.nTab, H2q3s7cD.dg, H2q3s7cD.smpTab]; omega))).eq (by simp [H2q3s7cD.vals, H2q3s7cD.dg]))
    (by simp [Expr.cost]) fun σ21 p22 n21 _ => ?_
  have m22 : σ21.mem = μ := n21.trans m21
  refine h2q3s7c_st p22 ((IPR.addN (IPR.addN (IPR.var (p22.get 21 (by decide) rfl))
    (IPR.mulN (IPR.mulN (IPR.var (p22.get 13 (by decide) rfl)) (IPR.var (p22.get 12 (by decide) rfl))
      (cS _ hTF)) (IPR.var (p22.get 14 (by decide) rfl)) (cS _ (by simp [H2q3s7cD.vals, H2q3s7cD.nTab, H2q3s7cD.dg, H2q3s7cD.smpTab]; omega)))
      (cS _ (by simp [H2q3s7cD.vals, H2q3s7cD.nTab, H2q3s7cD.dg, H2q3s7cD.smpTab]; omega)))
    (IPR.mulN (IPR.var (p22.get 13 (by decide) rfl)) (IPR.var (p22.get 12 (by decide) rfl))
      (cS _ hTF)) (cS _ (by simp [H2q3s7cD.vals, H2q3s7cD.nTab, H2q3s7cD.dg, H2q3s7cD.smpTab]; omega))).eq
      (by simp [H2q3s7cD.vals, H2q3s7cD.smpTab]))
    (by simp [Expr.cost]) fun σ22 p23 n22 _ => ?_
  have m23 : σ22.mem = μ := n22.trans m22
  refine IEnds.setL (IPR.addN (IPR.var (p23.get 22 (by decide) rfl))
    (IPR.mulN (IPR.mulN (IPR.var (p23.get 13 (by decide) rfl)) (IPR.var (p23.get 12 (by decide) rfl))
      (cS _ hTF)) (IPR.var (p23.get 18 (by decide) rfl)) (cS _ (by simp [H2q3s7cD.vals, H2q3s7cD.nTab, H2q3s7cD.dg, H2q3s7cD.smpTab]; omega)))
    (cS _ (by simp [H2q3s7cD.vals, H2q3s7cD.nTab, H2q3s7cD.dg, H2q3s7cD.smpTab]; omega))) (by simp [Expr.cost]) fun σ23 a23' o23 n23 => ?_
  have a23 : σ23.loc 23 = ((E.vals.getD 23 0 : ℕ) : ℤ) := by
    rw [a23']; simp [H2q3s7cD.vals, H2q3s7cD.top]
  exact ⟨p23.set a23 o23, n23.trans m23, rfl⟩

end H2q3s5

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P7c: frame lemmas of the inherited formats and of the globals
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

theorem h2q3s7c_catAt_frame {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {hc : D.AnchorsCapped} {F T : ℕ} {G : H2MGeom D hc F T} {L : ℕ} {mem mem' : ℕ → ℤ}
    {live live' : Set ℤ} {cat fr fr' : ℕ} (h : H2Q3OCatAt G L mem live cat fr)
    (hSame : ∀ z < fr, mem' z = mem z) (hLive : live ⊆ live') (hfr : fr ≤ fr') :
    H2Q3OCatAt G L mem' live' cat fr' := by
  obtain ⟨c1, c2, c3⟩ := h
  refine ⟨by omega, h2q3_dense_mono hLive c2, fun τ f t => ?_⟩
  obtain ⟨ptr, s1, s2, s3, s4⟩ := c3 τ f t
  have hidx : ((τ.val*F+f.val)*(L+1)+t.val)*2+2 ≤ T*F*(L+1)*2 := by
    have := h2q3_idx_lt (h2q3_idx_lt τ.isLt f.isLt) t.isLt
    nlinarith
  refine ⟨ptr, s1.congr fun i hi => hSame _ (by simp at hi; omega),
    s2.congr fun i hi => hSame _ ?_, by omega, h2q3_dense_mono hLive s4⟩
  simp only [List.length_flatMap] at hi
  have hw : (fun hh : Hist ((G.fam τ).U f).n => (h2Q3HistWords L hh).length) = fun _ => L+2 := by
    funext hh; simp [h2Q3HistWords]
  rw [hw, List.map_const', List.sum_replicate, smul_eq_mul] at hi
  nlinarith

theorem h2q3s7c_radix_lt (B : ℕ) (g : ℕ → ℕ) : ∀ m, (∀ j < m, g j < B) →
    (∑ j ∈ Finset.range m, g j * B^j) < B^m := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro h
    have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (h 0 (by omega))
    rw [Finset.sum_range_succ, pow_succ]
    have := ih (fun j hj => h j (by omega))
    have h2 := h m (by omega)
    nlinarith [Nat.zero_le (g m), pow_pos hB m]

theorem h2q3s7c_clsCode_lt {F : ℕ} (fam : UnitFam F) (c : fam.Cls) :
    h2Q3ClsCode fam c < (fam.nmax+1)^(F*(fam.L+1)) := by
  let g : ℕ → ℕ := fun j => if h : j < F*(fam.L+1) then
    (c ⟨j/(fam.L+1), by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; exact h⟩ ⟨j%(fam.L+1), Nat.mod_lt _ (by omega)⟩).val
    else 0
  have hsum : h2Q3ClsCode fam c = ∑ j ∈ Finset.range (F*(fam.L+1)), g j * (fam.nmax+1)^j := by
    unfold h2Q3ClsCode
    rw [← Fin.sum_univ_eq_sum_range (fun j => g j * (fam.nmax+1)^j) (F*(fam.L+1))]
    rw [← Fintype.sum_prod_type' (fun (f : Fin F) (d : Fin (fam.L+1)) =>
      (c f d).val*(fam.nmax+1)^(f.val*(fam.L+1)+d.val))]
    refine Fintype.sum_equiv (finProdFinEquiv (m := F) (n := (fam.L+1))).symm _ _ ?_ |>.symm
    intro x
    have hx := x.isLt
    simp only [g, dif_pos hx, finProdFinEquiv_symm_apply, Fin.coe_divNat, Fin.coe_modNat]
    rw [Nat.div_add_mod']
    rfl
  rw [hsum]
  exact h2q3s7c_radix_lt _ g _ fun j hj => by simp only [g, dif_pos hj]; exact (c _ _).isLt

theorem h2q3s7c_in_mono {live live' : Set ℤ} {lo hi hi' a l : ℕ} (h : H2Q3SIn live lo hi a l)
    (hl : live ⊆ live') (hh : hi ≤ hi') : H2Q3SIn live' lo hi' a l :=
  ⟨h.1, by have := h.2.1; omega, h2q3_dense_mono hl h.2.2⟩

theorem h2q3s7c_globAt_frame (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {D : H2ADict x hp} {hc : D.AnchorsCapped} {F T : ℕ} {G : H2MGeom D hc F T} {sel : Sel C G}
    {NC : ℕ} {mem mem' : ℕ → ℤ} {live live' : Set ℤ} {g top top' : ℕ}
    (h : H2Q3SGlobAt C G sel NC mem live g top)
    (hSame : ∀ z < top, mem' z = mem z) (hLive : live ⊆ live') (htop : top ≤ top') :
    H2Q3SGlobAt C G sel NC mem' live' g top' := by
  obtain ⟨L, nmax, unitTab, nTab, cat, polTab, hSeg, hgIn, hfam, hNC, hunit, hunitIn, hn, hnIn, hcat,
    hpol, hpolIn⟩ := h
  refine ⟨L, nmax, unitTab, nTab, cat, polTab, hSeg.congr fun i hi => hSame _ ?_,
    h2q3s7c_in_mono hgIn hLive htop, hfam, hNC, fun τ f => (hunit τ f).congr fun i hi => hSame _ ?_,
    h2q3s7c_in_mono hunitIn hLive htop, fun τ f => by
      rw [hSame _ (by have := hnIn.2.1; have := h2q3_idx_lt τ.isLt f.isLt; omega)]; exact hn τ f,
    h2q3s7c_in_mono hnIn hLive htop, h2q3s7c_catAt_frame hcat hSame hLive htop,
    fun τ c hv f => (hpol τ c hv f).congr fun i hi => hSame _ ?_, h2q3s7c_in_mono hpolIn hLive htop⟩
  · have := hgIn.2.1; simp at hi; omega
  · have := hunitIn.2.1
    have := h2q3_idx_lt τ.isLt f.isLt
    simp at hi
    have : (τ.val*F+f.val)*(L+2)+(L+2) ≤ T*F*(L+2) := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  · have := hpolIn.2.1
    simp at hi
    have hk : h2Q3ClsCode (G.fam τ) c < NC := by
      have := h2q3s7c_clsCode_lt (G.fam τ) c
      rw [(hfam τ).1, (hfam τ).2, ← hNC] at this; exact this
    have := h2q3_idx_lt (h2q3_idx_lt τ.isLt hk) f.isLt
    have : ((τ.val*NC+h2Q3ClsCode (G.fam τ) c)*F+f.val)*2+2 ≤ T*NC*F*2 := by omega
    omega

theorem h2q3s7c_polAt_frame (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {D : H2ADict x hp} {hc : D.AnchorsCapped} {F T : ℕ} {G : H2MGeom D hc F T} {sel : Sel C G}
    {entC : ∀ τ, (G.fam τ).Cls → ℕ} {mem mem' : ℕ → ℤ} {live live' : Set ℤ} {NC pol fr fr' : ℕ}
    (h : H2Q3OPolAt C G sel entC mem live NC pol fr)
    (hSame : ∀ z < fr, mem' z = mem z) (hLive : live ⊆ live') (hfr : fr ≤ fr') :
    H2Q3OPolAt C G sel entC mem' live' NC pol fr' := by
  obtain ⟨polTab, entTab, p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ := h
  refine ⟨polTab, entTab, p1.congr fun i hi => hSame _ (by simp at hi; omega),
    h2q3_dense_mono hLive p2, by omega, p4, by omega, h2q3_dense_mono hLive p6, by omega,
    h2q3_dense_mono hLive p8, fun τ c hv => ?_⟩
  have hk : h2Q3ClsCode (G.fam τ) c < NC := lt_of_lt_of_le (h2q3s7c_clsCode_lt (G.fam τ) c) (p4 τ)
  have i1 := h2q3_idx_lt τ.isLt hk
  obtain ⟨e1, e2⟩ := p9 τ c hv
  refine ⟨by rw [hSame _ (by omega)]; exact e1, fun f => (e2 f).congr fun i hi => hSame _ ?_⟩
  have := h2q3_idx_lt i1 f.isLt
  simp at hi
  have : ((τ.val*NC+h2Q3ClsCode (G.fam τ) c)*F+f.val)*2+2 ≤ T*NC*F*2 := by omega
  omega

theorem h2q3s7c_shellAt_frame {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {hc : D.AnchorsCapped} {F T : ℕ} {G : H2MGeom D hc F T} {L nmax : ℕ} {mem mem' : ℕ → ℤ}
    {live live' : Set ℤ} {sh pre fr fr' : ℕ} (hfam : ∀ τ, (G.fam τ).L = L ∧ (G.fam τ).nmax = nmax)
    (h : H2Q3OShellAt G L nmax mem live sh pre fr)
    (hSame : ∀ z < fr, mem' z = mem z) (hLive : live ⊆ live') (hfr : fr ≤ fr') :
    H2Q3OShellAt G L nmax mem' live' sh pre fr' := by
  obtain ⟨s1, s2, s3, s4, s5⟩ := h
  refine ⟨by omega, h2q3_dense_mono hLive s2, by omega, h2q3_dense_mono hLive s4, fun z f => ?_⟩
  obtain ⟨a1, a2⟩ := s5 z f
  have i1 := h2q3_idx_lt z.isLt f.isLt
  refine ⟨fun j dd => ?_, fun t => ?_⟩
  · have hj : j.val < nmax := by
      have := j.isLt; have := ((G.fam (G.pick (D.query z))).hn f); rw [(hfam _).2] at this; omega
    have := h2q3_idx_lt i1 hj
    rw [hSame _ (by omega)]; exact a1 j dd
  · have := h2q3_idx_lt i1 t.isLt
    rw [hSame _ (by omega)]; exact a2 t

theorem h2q3s7c_dicted_frame {C : MixCert} {Q : H2MDictReq} {ps : PlanStage} {x : OracleInst}
    [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp} {hc : D.AnchorsCapped} {F T : ℕ}
    {G : H2MGeom D hc F T} {lim : Limits} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem mem' : ℕ → ℤ} {live live' : Set ℤ}
    {r fr : ℕ} (h : H2ADictedAt' C Q ps D hc G lim hn source plan b hb mem live r fr)
    (hSame : ∀ z < fr, mem' z = mem z) (hLive : live ⊆ live') :
    H2ADictedAt' C Q ps D hc G lim hn source plan b hb mem' live' r fr := by
  obtain ⟨hF, hNat, hCap, hCell, hReg⟩ := h
  obtain ⟨ra, fra, dsc, geo, e, n1, n2, n3, n4, n5, n6, n7⟩ := hNat
  refine ⟨hF, ?_, hCap, hCell.frame fun z hz => hSame z (by omega), hReg⟩
  exact ⟨ra, fra, dsc, geo, e, n1.congr fun i hi => hSame _ (by simp at hi; omega),
    h2q3_dense_mono hLive n2, n3, n4, H2ADictAt.frame n5 (fun z hz => hSame z (by omega)) hLive,
    H2ADictNat.frame n6 (fun z hz => hSame z (by omega)) hLive,
    H2MGeomAt.frame n7 (fun z hz => hSame z (by omega)) hLive⟩

theorem h2q3s7c_base_frame {C : MixCert} {Q : H2MDictReq} {ps : PlanStage} {x : OracleInst}
    [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp} {hc : D.AnchorsCapped} {F T : ℕ}
    {G : H2MGeom D hc F T} {lim : Limits} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem mem' : ℕ → ℤ} {live live' : Set ℤ}
    {L nmax rd frd cat sh pre r r' : ℕ}
    (h : H2Q3OBase C Q ps D hc G lim hn source plan b hb mem live L nmax rd frd cat sh pre r)
    (hSame : ∀ z < r, mem' z = mem z) (hLive : live ⊆ live') (hr : r ≤ r') :
    H2Q3OBase C Q ps D hc G lim hn source plan b hb mem' live' L nmax rd frd cat sh pre r' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨by omega, h2q3s7c_dicted_frame h2 (fun z hz => hSame z (by omega)) hLive, h3,
    h2q3s7c_catAt_frame h4 hSame hLive hr, h2q3s7c_shellAt_frame h3 h5 hSame hLive hr⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `groups`, G4 `driver`: the samples record persists above `fr₀`
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem h2q3ngk_smpAt_frame (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {D : H2ADict x hp} {hc : D.AnchorsCapped} {F T : ℕ} {G : H2MGeom D hc F T} {sel : Sel C G}
    {smp : SmpAll C G sel} {mem mem' : ℕ → ℤ} {live live' : Set ℤ} {NC smpTab fr : ℕ}
    (hNC : ∀ τ, h2Q3NC (G.fam τ) ≤ NC)
    (h : H2Q3OSmpAt C G sel smp mem live NC smpTab fr)
    (hSame : ∀ z < fr, mem' z = mem z) (hLive : live ⊆ live') :
    H2Q3OSmpAt C G sel smp mem' live' NC smpTab fr := by
  obtain ⟨s1, s2, s3⟩ := h
  refine ⟨s1, h2q3_dense_mono hLive s2, fun τ c hv f => ?_⟩
  have hk : h2Q3ClsCode (G.fam τ) c < NC := lt_of_lt_of_le (h2q3s7c_clsCode_lt (G.fam τ) c) (hNC τ)
  have i1 := h2q3_idx_lt τ.isLt hk
  have i2 := h2q3_idx_lt i1 f.isLt
  obtain ⟨base, e1, e2⟩ := s3 τ c hv f
  obtain ⟨e3, e4, e5⟩ := e2
  refine ⟨base, by rw [hSame _ (by omega)]; exact e1, ?_⟩
  refine ⟨e3, h2q3_dense_mono hLive e4, fun p => ?_⟩
  obtain ⟨ptr, t1, t2, t3, t4⟩ := e5 p
  have hp := p.isLt
  refine ⟨ptr, t1.congr fun i hi => hSame _ (by simp at hi; omega),
    t2.congr fun i hi => hSame _ (by simp at hi; omega), t3, h2q3_dense_mono hLive t4⟩

theorem h2q3ngk_rec_frame {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ}
    {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (o : H2Q3NObj C x hp) {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem mem' : ℕ → ℤ} {live live' : Set ℤ}
    (h : o.Rec Q Nb M ε ps lim hn source plan b hb mem live)
    (hSame : ∀ z < o.fr₀, mem' z = mem z) (hLive : live ⊆ live') :
    o.Rec Q Nb M ε ps lim hn source plan b hb mem' live' := by
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := h
  have hNC : ∀ τ, h2Q3NC (o.G.fam τ) ≤ o.NC := by
    obtain ⟨polTab, entTab, -, -, -, p4, -⟩ := r5
    exact p4
  exact ⟨r1.congr fun i hi => hSame _ (by simp at hi; omega), h2q3_dense_mono hLive r2, r3,
    h2q3s7c_base_frame r4 (fun z hz => hSame z (by omega)) hLive le_rfl,
    h2q3s7c_polAt_frame C r5 (fun z hz => hSame z (by omega)) hLive le_rfl, r6,
    h2q3ngk_smpAt_frame C hNC r7 (fun z hz => hSame z (by omega)) hLive, r8, r9⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Dict words math: `h2q3w_count`
-/

namespace APSPResearch
namespace Frontier

open Filter Light Light.Filter2 APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

open Classical in
theorem h2q3w_sum_cast (a b : ℕ) (h : a = b) (cap : ℕ) :
    (∑ code : Fin (2 ^ Fintype.card (Fin a)), alignedMaskBlockSize
      (fun _ : Unit => (Finset.univ : Finset (Fin a))) (fun _ => cap) code) =
    ∑ code : Fin (2 ^ Fintype.card (Fin b)), alignedMaskBlockSize
      (fun _ : Unit => (Finset.univ : Finset (Fin b))) (fun _ => cap) code := by
  subst h; rfl

theorem h2q3w_sites_eq (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) :
    h2QSites x hp = 2*⌈(10107/1000 : ℝ)*(mid x hp : ℝ)⌉₊ := by
  have h1 : mid x hp ≤ ⌈(10107/1000 : ℝ)*(mid x hp : ℝ)⌉₊ := by
    have : (mid x hp : ℝ) ≤ (10107/1000 : ℝ)*(mid x hp : ℝ) := by
      nlinarith [(Nat.cast_nonneg (mid x hp) : (0 : ℝ) ≤ mid x hp)]
    exact_mod_cast this.trans (Nat.le_ceil _)
  unfold h2QSites outer
  omega

theorem h2q3w_count_eq (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (source : ℕ → ℤ)
    (hn : 0 < x.n) (tags cols : ℕ) (req job : Fin (x.len*runs x hp) → ℕ) :
    (h2q3wDict x hp source hn 0 tags cols req job).count =
      ∑ code : Fin (2 ^ Fintype.card (Fin (2*⌈(10107/1000 : ℝ)*(mid x hp : ℝ)⌉₊))),
        alignedMaskBlockSize (fun _ : Unit => (Finset.univ : Finset (Fin (2*⌈(10107/1000 : ℝ)*(mid x hp : ℝ)⌉₊))))
          (fun _ => ⌊(1-8024864471460624/10^17 : ℝ)*(2*(mid x hp : ℝ))⌋₊) code := by
  classical
  have := h2q3w_sum_cast (h2QSites x hp) _ (h2q3w_sites_eq x hp) (h2q3wCap x hp)
  have h0 : (h2q3wDict x hp source hn 0 tags cols req job).count =
      ∑ code : Fin (2 ^ Fintype.card (Fin (h2QSites x hp))), alignedMaskBlockSize
        (fun _ : Unit => (Finset.univ : Finset (Fin (h2QSites x hp)))) (fun _ => h2q3wCap x hp) code := by
    unfold H2ADict.count
    refine Finset.sum_congr rfl fun code _ => ?_
    congr 1
  exact h0.trans this

theorem h2q3w_count_done : stub_pi% @h2q3w_count.stmt := by
  refine ⟨1, one_pos, ?_⟩
  intro U η Cp hη hU0 hU1
  obtain ⟨C, hC0, hCev⟩ := selectorWitnessPhysicalInventory_le (η/2) (by positivity)
  obtain ⟨M₁, hM₁⟩ := h2Q3_poly_le_two_pow (50*(C+1)) 1 (s := η) hη
  obtain ⟨N₂, hN₂⟩ := h2Q3_mid_large M₁
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp hCev
  obtain ⟨N₄, hN₄⟩ := eventually_atTop.mp h2q3w_fit_ev
  refine ⟨max (max N₂ N₃) (max N₄ 2), ?_⟩
  intro x _ hp hn source tags cols req job hReg hF
  obtain ⟨hNn, hSblk, hp2, hpn⟩ := hReg
  have hS : x.s = fullFoldWitnessBlock x.n := hSblk
  have hNn' : max (max N₂ N₃) (max N₄ 2) ≤ x.n := hNn
  have hmM : M₁ ≤ mid x hp := hN₂ x hp (by omega) hS
  have hW := hN₄ x.n (by omega) x hp rfl hS hp2 hpn
  have hInv := hN₃ x.n (by omega) x hp 0 rfl hS
  dsimp only at hInv
  have hcount := h2q3w_count_eq x hp source hn tags cols req job
  have key : (walshNativeBlockCount x.n x.s : ℝ)*((h2q3wBands x hp : ℕ) : ℝ)^2*
      (((h2q3wDict x hp source hn 0 tags cols req job).count : ℕ) : ℝ) ≤
      C*((walshNativeBlockCount x.n x.s*x.n*x.n : ℕ) : ℝ)*x.p*
        ((2 : ℝ)^(2*mid x hp))^(η/2-savedHighProductPrimeGain) := by
    rw [hcount]
    exact hInv hW
  obtain ⟨-,-,-,-,-,hTC⟩ := hF
  set Dm : ℝ := (2 : ℝ)^(2*mid x hp : ℕ) with hDm
  set reqs : ℝ := ((walshNativeBlockCount x.n x.s*x.n*x.n : ℕ) : ℝ) with hreqs
  set cnt : ℝ := (((h2q3wDict x hp source hn 0 tags cols req job).count : ℕ) : ℝ) with hcnt
  set J : ℝ := (walshNativeBlockCount x.n x.s : ℝ) with hJ
  set B : ℝ := ((h2q3wBands x hp : ℕ) : ℝ) with hB
  obtain ⟨r, hr⟩ : ∃ r, r = runs x hp := ⟨_, rfl⟩
  have hTC' : (tags : ℝ)*cols ≤ 2*(J*B^2*(r : ℝ)) := by
    rw [← hr] at hTC
    have : ((tags*cols : ℕ) : ℝ) ≤ ((2*(walshNativeBlockCount x.n x.s*h2q3wBands x hp^2*r) : ℕ) : ℝ) :=
      by exact_mod_cast hTC
    push_cast at this
    exact this
  have hcnt0 : 0 ≤ cnt := Nat.cast_nonneg _
  have hJ0 : 0 ≤ J := Nat.cast_nonneg _
  have hDm0 : 0 < Dm := by positivity
  have hm0 : (0 : ℝ) ≤ (mid x hp : ℝ) := Nat.cast_nonneg _
  have hruns : (r : ℝ) ≤ 22*(mid x hp : ℝ)+3 := by
    have := pack_runs_le hp
    rw [← hr] at this
    have h2 : (r : ℝ) ≤ ((11*(2*mid x hp)+3 : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at h2
    linarith
  have hpoly := hM₁ (mid x hp) hmM
  have hDmη : Dm^(η/2) = (2 : ℝ)^((mid x hp : ℝ)*η) := by
    rw [hDm, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    push_cast
    ring_nf
  have habs : 2*(r : ℝ)*C ≤ Dm^(η/2) := by
    rw [hDmη]
    refine le_trans ?_ (by simpa [mul_comm] using hpoly)
    have : (0 : ℝ) ≤ C := hC0
    nlinarith
  have hsplit : Dm^(η-savedHighProductPrimeGain) = Dm^(η/2)*Dm^(η/2-savedHighProductPrimeGain) := by
    rw [← Real.rpow_add hDm0]; congr 1; ring
  have hpos : 0 ≤ reqs*x.p*Dm^(η/2-savedHighProductPrimeGain) := by positivity
  calc (tags : ℝ)*cols*cnt ≤ 2*(J*B^2*(r : ℝ))*cnt :=
        mul_le_mul_of_nonneg_right hTC' hcnt0
    _ = 2*(r : ℝ)*(J*B^2*cnt) := by ring
    _ ≤ 2*(r : ℝ)*(C*reqs*x.p*Dm^(η/2-savedHighProductPrimeGain)) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = (2*(r : ℝ)*C)*(reqs*x.p*Dm^(η/2-savedHighProductPrimeGain)) := by ring
    _ ≤ Dm^(η/2)*(reqs*x.p*Dm^(η/2-savedHighProductPrimeGain)) :=
        mul_le_mul_of_nonneg_right habs hpos
    _ = 1*reqs*x.p*Dm^(η-savedHighProductPrimeGain) := by rw [hsplit]; ring

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, b2' `marg`: sub-skeleton of `frontierH2Q3O_marg`

| part | stage | size |
|---|---|---|
| `frontierH2Q3M_pack` | `H2Q3MVals → H2Q3OMarg`. The record `[fr,rd,ng,grp',rOff,aOff]`; `H2MTabsAt` from the new records and the route and anchor lists of `H2Q3ORoutesAt'` (`0 < keys` by `h2Q3Owner_keys_pos`). | S |
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-! ## The fill kit -/

/-- All fill parts with their constants (the reused samples parts at `A.toS`). -/
structure H2Q3MKit (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage) where
  c3b : ℕ
  c7a : ℕ
  c1 : ℕ
  c2 : ℕ
  c3 : ℕ
  c4 : ℕ
  c5 : ℕ
  c6 : ℕ
  c7 : ℕ
  c8 : ℕ
  c9 : ℕ
  c10 : ℕ
  c11 : ℕ
  X3b : H2Q3MPart 1 (fun A _ => A.consts) (fun _ _ => True) (fun A P => H2Q3SConstSpec c3b A.toS P)
  X7a : H2Q3MPart 2 (fun A => ![A.valid, A.ctx]) (fun A P => H2Q3SConstSpec c3b A.toS P)
    (fun A P => H2Q3SClassSpec C c7a A.toS P)
  X1 : H2Q3MPart 1 (fun A _ => A.glob) (fun _ _ => True) (H2Q3MGlobSpec C Q Nb M ε ps c1)
  X2 : H2Q3MPart 1 (fun A _ => A.bases) (fun _ _ => True) (H2Q3MBasesSpec C Q Nb M ε ps c2)
  X3 : H2Q3MPart 1 (fun A _ => A.bidx) (fun _ _ => True) (H2Q3MBidxSpec c3)
  X4 : H2Q3MPart 1 (fun A _ => A.keyTab) (fun _ _ => True) (H2Q3MKeyTabSpec c4)
  X5 : H2Q3MPart 1 (fun A _ => A.umap) (fun _ _ => True) (H2Q3MUmapSpec c5)
  X6 : H2Q3MPart 1 (fun A _ => A.agg) (fun _ _ => True) (H2Q3MAggSpec c6)
  X7 : H2Q3MPart 1 (fun A _ => A.kpass) (fun _ _ => True) (H2Q3MKpassSpec c7)
  X8 : H2Q3MPart 1 (fun A _ => A.kron) (fun A P => H2Q3MKpassSpec c7 A P) (H2Q3MKronSpec c8)
  X9 : H2Q3MPart 1 (fun A _ => A.copy) (fun _ _ => True) (H2Q3MCopySpec c9)
  X10 : H2Q3MPart 1 (fun A _ => A.run)
    (fun A P => H2Q3MBasesSpec C Q Nb M ε ps c2 A P ∧ H2Q3MBidxSpec c3 A P ∧
      H2Q3MKeyTabSpec c4 A P ∧ H2Q3MUmapSpec c5 A P ∧ H2Q3MAggSpec c6 A P ∧
      H2Q3MKronSpec c8 A P ∧ H2Q3MCopySpec c9 A P)
    (H2Q3MRunSpec C Q Nb M ε ps c10)
  X11 : H2Q3MPart 1 (fun A _ => A.driver)
    (fun A P => H2Q3MGlobSpec C Q Nb M ε ps c1 A P ∧ H2Q3SClassSpec C c7a A.toS P ∧
      H2Q3MRunSpec C Q Nb M ε ps c10 A P)
    (H2Q3MDriverSpec C Q Nb M ε ps c11)


namespace H2Q3MKit

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  (K : H2Q3MKit C Q Nb M ε ps)

/-- Slot offsets of the thirteen libraries. -/
def o2 : ℕ := K.X3b.len
def o3 : ℕ := K.o2+K.X7a.len
def o4 : ℕ := K.o3+K.X1.len
def o5 : ℕ := K.o4+K.X2.len
def o6 : ℕ := K.o5+K.X3.len
def o7 : ℕ := K.o6+K.X4.len
def o8 : ℕ := K.o7+K.X5.len
def o9 : ℕ := K.o8+K.X6.len
def o10 : ℕ := K.o9+K.X7.len
def o11 : ℕ := K.o10+K.X8.len
def o12 : ℕ := K.o11+K.X9.len
def o13 : ℕ := K.o12+K.X10.len

/-- The address record of the library at `base`. -/
def addr (base : ℕ) : H2Q3MAddr where
  consts := base+K.X3b.ent 0
  valid := base+K.o2+K.X7a.ent 0
  ctx := base+K.o2+K.X7a.ent 1
  glob := base+K.o3+K.X1.ent 0
  bases := base+K.o4+K.X2.ent 0
  bidx := base+K.o5+K.X3.ent 0
  keyTab := base+K.o6+K.X4.ent 0
  umap := base+K.o7+K.X5.ent 0
  agg := base+K.o8+K.X6.ent 0
  kpass := base+K.o9+K.X7.ent 0
  kron := base+K.o10+K.X8.ent 0
  copy := base+K.o11+K.X9.ent 0
  run := base+K.o12+K.X10.ent 0
  driver := base+K.o13+K.X11.ent 0

/-- The linked library at `base`. -/
def lib (base : ℕ) : Program :=
  K.X3b.lib (K.addr base) ++ (K.X7a.lib (K.addr base) ++ (K.X1.lib (K.addr base) ++
    (K.X2.lib (K.addr base) ++ (K.X3.lib (K.addr base) ++ (K.X4.lib (K.addr base) ++
    (K.X5.lib (K.addr base) ++ (K.X6.lib (K.addr base) ++ (K.X7.lib (K.addr base) ++
    (K.X8.lib (K.addr base) ++ (K.X9.lib (K.addr base) ++ (K.X10.lib (K.addr base) ++
    K.X11.lib (K.addr base))))))))))))

/-- The linked library meets the driver specification. -/
theorem driver_spec {P : Program} {base : ℕ} (h : Installed P base (K.lib base)) :
    H2Q3MDriverSpec C Q Nb M ε ps K.c11 (K.addr base) P := by
  set A := K.addr base with hA
  unfold lib at h
  obtain ⟨h3b, h⟩ := h2Q3S_installed_append h
  obtain ⟨h7a, h⟩ := h2Q3S_installed_append h
  obtain ⟨h1, h⟩ := h2Q3S_installed_append h
  obtain ⟨h2, h⟩ := h2Q3S_installed_append h
  obtain ⟨h3, h⟩ := h2Q3S_installed_append h
  obtain ⟨h4, h⟩ := h2Q3S_installed_append h
  obtain ⟨h5, h⟩ := h2Q3S_installed_append h
  obtain ⟨h6, h⟩ := h2Q3S_installed_append h
  obtain ⟨h7, h⟩ := h2Q3S_installed_append h
  obtain ⟨h8, h⟩ := h2Q3S_installed_append h
  obtain ⟨h9, h⟩ := h2Q3S_installed_append h
  obtain ⟨h10, h11⟩ := h2Q3S_installed_append h
  simp only [K.X3b.hlen, K.X7a.hlen, K.X1.hlen, K.X2.hlen, K.X3.hlen, K.X4.hlen, K.X5.hlen,
    K.X6.hlen, K.X7.hlen, K.X8.hlen, K.X9.hlen, K.X10.hlen] at h7a h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have g3b : H2Q3SConstSpec K.c3b A.toS P := K.X3b.spec A P base (fun i => by fin_cases i; rfl) h3b
    trivial
  have g7a : H2Q3SClassSpec C K.c7a A.toS P := K.X7a.spec A P (base+K.o2)
    (fun i => by fin_cases i <;> rfl) (h2Q3S_installed_eq (by simp only [o2]) h7a) g3b
  have g1 : H2Q3MGlobSpec C Q Nb M ε ps K.c1 A P := K.X1.spec A P (base+K.o3)
    (fun i => by fin_cases i; rfl) (h2Q3S_installed_eq (by simp only [o2, o3]; omega) h1) trivial
  have g2 : H2Q3MBasesSpec C Q Nb M ε ps K.c2 A P := K.X2.spec A P (base+K.o4)
    (fun i => by fin_cases i; rfl) (h2Q3S_installed_eq (by simp only [o2, o3, o4]; omega) h2) trivial
  have g3 : H2Q3MBidxSpec K.c3 A P := K.X3.spec A P (base+K.o5) (fun i => by fin_cases i; rfl)
    (h2Q3S_installed_eq (by simp only [o2, o3, o4, o5]; omega) h3) trivial
  have g4 : H2Q3MKeyTabSpec K.c4 A P := K.X4.spec A P (base+K.o6) (fun i => by fin_cases i; rfl)
    (h2Q3S_installed_eq (by simp only [o2, o3, o4, o5, o6]; omega) h4) trivial
  have g5 : H2Q3MUmapSpec K.c5 A P := K.X5.spec A P (base+K.o7) (fun i => by fin_cases i; rfl)
    (h2Q3S_installed_eq (by simp only [o2, o3, o4, o5, o6, o7]; omega) h5) trivial
  have g6 : H2Q3MAggSpec K.c6 A P := K.X6.spec A P (base+K.o8) (fun i => by fin_cases i; rfl)
    (h2Q3S_installed_eq (by simp only [o2, o3, o4, o5, o6, o7, o8]; omega) h6) trivial
  have g7 : H2Q3MKpassSpec K.c7 A P := K.X7.spec A P (base+K.o9) (fun i => by fin_cases i; rfl)
    (h2Q3S_installed_eq (by simp only [o2, o3, o4, o5, o6, o7, o8, o9]; omega) h7) trivial
  have g8 : H2Q3MKronSpec K.c8 A P := K.X8.spec A P (base+K.o10) (fun i => by fin_cases i; rfl)
    (h2Q3S_installed_eq (by simp only [o2, o3, o4, o5, o6, o7, o8, o9, o10]; omega) h8) g7
  have g9 : H2Q3MCopySpec K.c9 A P := K.X9.spec A P (base+K.o11) (fun i => by fin_cases i; rfl)
    (h2Q3S_installed_eq (by simp only [o2, o3, o4, o5, o6, o7, o8, o9, o10, o11]; omega) h9) trivial
  have g10 : H2Q3MRunSpec C Q Nb M ε ps K.c10 A P := K.X10.spec A P (base+K.o12)
    (fun i => by fin_cases i; rfl)
    (h2Q3S_installed_eq (by simp only [o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12]; omega) h10)
    ⟨g2, g3, g4, g5, g6, g8, g9⟩
  exact K.X11.spec A P (base+K.o13) (fun i => by fin_cases i; rfl)
    (h2Q3S_installed_eq (by simp only [o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13]; omega)
      h11) ⟨g1, g7a, g10⟩

end H2Q3MKit

/-! ## The fill stage -/

set_option maxHeartbeats 4000000 in
def h2Q3MStage (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)
    (K : H2Q3MKit C Q Nb M ε ps) (K₁ N s k : ℕ)
    (hcost : ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
      (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
      (o : H2Q3MObj C x hp), o.Rec Q Nb M ε ps lim hn source plan b hb mem live →
      h2Regular N (foldedScratchOracleTask.pars x) →
      h2Q3MFillWork C o.G o.sel o.smp o.O o.L o.ng o.NC ≤
        K₁*(h2Env (foldedScratchOracleTask.pars x)+1))
    (hcap : ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
      (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
      (o : H2Q3MObj C x hp), o.Rec Q Nb M ε ps lim hn source plan b hb mem live →
      h2Q3MFillWork C o.G o.sel o.smp o.O o.L o.ng o.NC ≤ polyBound s k (foldedScratchOracleTask.pars x) ∧
      h2Q3MFillCells o.G C o.sel o.smp o.O o.ng ≤ polyBound s k (foldedScratchOracleTask.pars x) ∧
      5^(h2QSites x hp+1) ≤ polyBound s k (foldedScratchOracleTask.pars x) ∧
      (0 < o.T → h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) o.L ≤
        polyBound s k (foldedScratchOracleTask.pars x)) ∧
      (∀ t < o.D.tags, ∀ r < o.D.count, ∀ k' < o.D.cols,
        (o.D.count+1)*((mem (o.D.cell t r k')).natAbs+1) ≤
          polyBound s k (foldedScratchOracleTask.pars x)) ∧
      (∑ s', o.O.keys (o.gs s')*o.D.cols) ≤ polyBound h2Q3VolK h2Q3VolK [x.n]) :
    H2QStage (H2Q3ORoutes C Q Nb M ε ps) (H2Q3MVals C Q Nb M ε ps) where
  lib := K.lib
  entry := K.o13+K.X11.ent 0
  K := K.c11*(K₁+1)
  N := N
  g pars := K.c11*(polyBound s k pars+1)
  need pars := ⟨polyBound (s+7) k pars, polyBound (s+7) k pars, 6⟩
  need_poly := ⟨s+7, k, fun pars => ⟨le_rfl, le_rfl, by
    show 6 ≤ polyBound (s+7) k pars
    have := h2Q3S_polyBound_ge (s+7) k pars
    have h7 : 2^7 ≤ 2^(s+7) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega⟩⟩
  spec base P hInst lim d x _ hp hn source plan b hb mem live r fr hPre hNeed := by
    obtain ⟨rd,frd,cat,sh,pre,pol,smpT,ng,grp,rOff,aOff,L,nmax,NC,D,hc,F,T,G,sel,entC,smp,hreq,
      hSeg,hSpan,hrfr,hBase,hPolAt,hPolGood,hSmpAt,hSmpGood,hRoutes,hNC⟩ := hPre
    obtain ⟨gs,slot,descPtr,keyPtr,rl,sk,rPtr,aPtr,hR'⟩ := hRoutes
    let o : H2Q3MObj C x hp := ⟨D,hc,F,T,G,sel,entC,smp,hreq,L,nmax,NC,rd,frd,cat,sh,pre,pol,smpT,
      ng,grp,rOff,aOff,gs,slot,descPtr,keyPtr,rl,sk,rPtr,aPtr,r,fr⟩
    have hRec : o.Rec Q Nb M ε ps lim hn source plan b hb mem live :=
      ⟨hSeg,hSpan,hrfr,hBase,hPolAt,hPolGood,hSmpAt,hSmpGood,hR',hNC⟩
    obtain ⟨hWk, hCl, h5, hOW, hBk, hVol⟩ := hcap lim x hp hn source plan b hb mem live o hRec
    have hW := hNeed.word
    have hC := hNeed.cells
    have hSp := hNeed.space
    have hD := hNeed.depth
    simp only at hW hC hD
    set pars := foldedScratchOracleTask.pars x with hpars
    have hle := h2Q3S_polyBound_le s k pars
    have h2s := h2Q3S_polyBound_ge (s+7) k pars
    have h27 : 2^7 ≤ 2^(s+7) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hstd : Std lim := ⟨hSp, by
      have : ((100 : ℕ) : ℤ) ≤ ((polyBound (s+7) k pars : ℕ) : ℤ) := by exact_mod_cast (by omega)
      push_cast at this
      linarith⟩
    have hwd : ∀ n : ℕ, n ≤ polyBound s k pars → (n : ℤ) ≤ lim.word := by
      intro n hn'
      have : (n : ℤ) ≤ ((polyBound (s+7) k pars : ℕ) : ℤ) := by exact_mod_cast hn'.trans hle
      linarith
    obtain ⟨body,hbody,out,t,live',r',ht,hexec,hret,hfr,hcells,hrec,hlive,hkeep,hVals⟩ :=
      K.driver_spec hInst lim d x hp hn source plan b hb mem live o hRec hstd (by omega)
        (by show fr+_ ≤ _; have := hCl.trans hle; omega)
        (hwd _ h5) (fun t ht r hr k' hk => hwd _ (hBk t ht r hr k' hk)) (fun hT => hwd _ (hOW hT)) hVol
    have hc' : r'+3 ≤ fr+h2Q3MFillCells o.G C o.sel o.smp o.O o.ng := hcells
    have hc2 := hCl.trans hle
    refine ⟨body, ?_, out, t, live', r', r'+3, ?_, hexec, hret, hfr, by omega,
      (show r'+3 ≤ fr+polyBound (s+7) k pars by omega), hrec,
      hlive, hkeep, hVals⟩
    · simpa [H2Q3MKit.addr, Nat.add_assoc] using hbody
    · unfold h2Clock
      split_ifs with hRg
      · have hWk' : h2Q3MFillWork C o.G o.sel o.smp o.O o.L o.ng o.NC ≤ K₁*(h2Env pars+1) :=
          hcost lim x hp hn source plan b hb mem live o hRec hRg
        have h2 := Nat.mul_le_mul_left K.c11 (Nat.add_le_add_right hWk' 1)
        rw [Nat.add_zero]
        have h4 : K.c11*(K₁*(h2Env pars+1)+1) ≤ K.c11*(K₁+1)*(h2Env pars+1) := by
          rw [Nat.mul_assoc]; apply Nat.mul_le_mul_left; nlinarith
        omega
      · beta_reduce
        have h2 := Nat.mul_le_mul_left K.c11 (Nat.add_le_add_right hWk 1)
        have h3 := Nat.le_add_left (K.c11*(polyBound s k pars+1)) (K.c11*(K₁+1)*(h2Env pars+1))
        omega

/-! ## The native stages -/


set_option linter.unusedVariables false in
/-- (pack, native S) The record `[fr,rd,ng,grp',rOff,aOff]` and `H2MTabsAt`. -/
def frontierH2Q3M_pack.stmt (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (_ : Nonempty (H2QStage (H2Q3MVals C Q Nb M ε ps) (H2Q3OMarg C Q Nb M ε ps))) :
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
# H2 / Q3, marg `kpass` (M7): the reindexing of the input cells
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Finset

theorem h2q3m7_reindex {M : Type*} [AddCommMonoid M] (lo din hi : ℕ) (G : ℕ → ℕ → ℕ → M) :
    ∑ n ∈ range (lo*din*hi), G (n%lo) ((n/lo)%din) (n/(lo*din)) =
      ∑ h ∈ range hi, ∑ i ∈ range din, ∑ l ∈ range lo, G l i h := by
  rcases Nat.eq_zero_or_pos lo with rfl | hlo
  · simp
  rcases Nat.eq_zero_or_pos din with rfl | hdin
  · simp
  have e : ∑ h ∈ range hi, ∑ i ∈ range din, ∑ l ∈ range lo, G l i h =
      ∑ x ∈ range hi ×ˢ (range din ×ˢ range lo), G x.2.2 x.2.1 x.1 := by
    rw [Finset.sum_product]; refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.sum_product]
  rw [e]
  refine Finset.sum_nbij' (fun n => (n/(lo*din), (n/lo)%din, n%lo))
    (fun x => x.2.2 + lo*(x.2.1 + din*x.1)) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    have hn := Finset.mem_range.mp hn
    simp only [Finset.mem_product, Finset.mem_range]
    refine ⟨?_, Nat.mod_lt _ hdin, Nat.mod_lt _ hlo⟩
    exact (Nat.div_lt_iff_lt_mul (Nat.mul_pos hlo hdin)).mpr (by linarith [hn, show lo*din*hi = hi*(lo*din) by ring])
  · rintro ⟨h, i, l⟩ hx
    simp only [Finset.mem_product, Finset.mem_range] at hx ⊢
    obtain ⟨h1, h2, h3⟩ := hx
    have : l + lo*(i+din*h) < lo*din*hi := by
      have e1 : l + lo*(i+din*h) ≤ lo - 1 + lo*(din - 1 + din*h) := by
        have := Nat.mul_le_mul_left lo (show i + din*h ≤ din - 1 + din*h by omega)
        omega
      have e2 : lo - 1 + lo*(din - 1 + din*(hi-1)) + 1 = lo*din*hi := by
        obtain ⟨a, rfl⟩ : ∃ a, lo = a+1 := ⟨lo-1, by omega⟩
        obtain ⟨b, rfl⟩ : ∃ b, din = b+1 := ⟨din-1, by omega⟩
        obtain ⟨c, rfl⟩ : ∃ c, hi = c+1 := ⟨hi-1, by omega⟩
        simp only [Nat.add_sub_cancel]; ring
      have e3 : din*h ≤ din*(hi-1) := Nat.mul_le_mul_left _ (by omega)
      have e4 := Nat.mul_le_mul_left lo (show din - 1 + din*h ≤ din - 1 + din*(hi-1) by omega)
      omega
    exact this
  · intro n hn
    have hlo' := Nat.pos_of_ne_zero (by omega : lo ≠ 0)
    simp only
    have h1 := Nat.div_add_mod n lo
    have h2 := Nat.div_add_mod (n/lo) din
    rw [Nat.div_div_eq_div_mul] at h2
    have h3 : n/lo = (n/lo)%din + din*(n/(lo*din)) := by omega
    rw [← h3]; omega
  · rintro ⟨h, i, l⟩ hx
    simp only [Finset.mem_product, Finset.mem_range] at hx
    obtain ⟨h1, h2, h3⟩ := hx
    simp only
    have e1 : (l + lo*(i+din*h))/lo = i + din*h := by
      rw [Nat.add_mul_div_left _ _ hlo, Nat.div_eq_of_lt h3]; simp
    have e2 : (l + lo*(i+din*h))%lo = l := by
      rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt h3
    have e3 : (i + din*h)%din = i := by
      rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt h2
    have e4 : (i + din*h)/din = h := by
      rw [Nat.add_mul_div_left _ _ hdin, Nat.div_eq_of_lt h2]; simp
    rw [← Nat.div_div_eq_div_mul, e1, e2, e3, e4]
  · intro n hn
    simp only

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `kpass` (M7): the mixed radix split at one unit
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Finset

/-- A mixed radix number built from digits `K` below the bounds `D` (from index `s`) is below the
product of the bounds. -/
theorem h2q3m7_mixed_lt (D K : ℕ → ℕ) (s : ℕ) :
    ∀ e, s ≤ e → (∀ g, s ≤ g → g < e → K g < D g) →
      ∑ g ∈ Ico s e, K g * ∏ g' ∈ Ico s g, D g' < ∏ g' ∈ Ico s e, D g' := by
  intro e hse
  induction e, hse using Nat.le_induction with
  | base => intro _; simp
  | succ e hse ih =>
    intro h
    have ih := ih (fun g h1 h2 => h g h1 (by omega))
    have hk := h e hse (by omega)
    rw [Finset.sum_Ico_succ_top hse, Finset.prod_Ico_succ_top hse]
    have h3 : (K e + 1) * (∏ g' ∈ Ico s e, D g') ≤ D e * (∏ g' ∈ Ico s e, D g') :=
      Nat.mul_le_mul_right _ hk
    nlinarith [ih, h3]

theorem h2q3m7_rad_split (D K : ℕ → ℕ) (F f : ℕ) (hf : f < F) :
    ∑ g ∈ range F, K g * ∏ g' ∈ range g, D g' =
      (∑ g ∈ range f, K g * ∏ g' ∈ range g, D g') +
        (∏ g' ∈ range f, D g') * (K f + D f * ∑ g ∈ Ico (f+1) F,
          K g * ∏ g' ∈ Ico (f+1) g, D g') := by
  rw [← Finset.sum_range_add_sum_Ico _ (show f ≤ F by omega),
    Finset.sum_eq_sum_Ico_succ_bot hf]
  have e1 : ∀ g ∈ Ico (f+1) F, K g * ∏ g' ∈ range g, D g' =
      (∏ g' ∈ range f, D g') * D f * (K g * ∏ g' ∈ Ico (f+1) g, D g') := by
    intro g hg
    have hg := Finset.mem_Ico.mp hg
    rw [← Finset.prod_range_mul_prod_Ico D (show f+1 ≤ g by omega), Finset.prod_range_succ]
    ring
  rw [Finset.sum_congr rfl e1, ← Finset.mul_sum]
  ring

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `kpass` (M7): the radix decomposition around one unit
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Finset

section

variable {F : ℕ}

def m7Dn (dims : Fin F → ℕ) : ℕ → ℕ := fun g => if h : g < F then dims ⟨g, h⟩ else 1
def m7Kn (k : Fin F → ℕ) : ℕ → ℕ := fun g => if h : g < F then k ⟨g, h⟩ else 0

/-- The part of the radix below / above unit `f`. -/
def m7Lo (dims : Fin F → ℕ) (f : ℕ) : ℕ := ∏ g ∈ range f, m7Dn dims g
def m7L (dims : Fin F → ℕ) (k : Fin F → ℕ) (f : ℕ) : ℕ :=
  ∑ g ∈ range f, m7Kn k g * ∏ g' ∈ range g, m7Dn dims g'
def m7Hi (dims : Fin F → ℕ) (f : ℕ) : ℕ := ∏ g ∈ Ico (f+1) F, m7Dn dims g
def m7H (dims : Fin F → ℕ) (k : Fin F → ℕ) (f : ℕ) : ℕ :=
  ∑ g ∈ Ico (f+1) F, m7Kn k g * ∏ g' ∈ Ico (f+1) g, m7Dn dims g'

theorem m7_rad_dec (dims k : Fin F → ℕ) (f : Fin F) (x : ℕ) :
    h2Q3MRad (Function.update dims f x) k =
      m7L dims k f + m7Lo dims f * (k f + x * m7H dims k f) := by
  rw [h2q3m9_rad]
  have hD : ∀ g, m7Dn (Function.update dims f x) g = if g = f.val then x else m7Dn dims g := by
    intro g
    by_cases hg : g < F
    · by_cases h : g = f.val
      · subst h; simp [m7Dn, hg]
      · have : (⟨g, hg⟩ : Fin F) ≠ f := fun e => h (by rw [← e])
        simp [m7Dn, hg, h, Function.update_of_ne this]
    · have : g ≠ f.val := by have := f.2; omega
      simp [m7Dn, hg, this]
  have hK : ∀ g, (if h : g < F then k ⟨g, h⟩ else 0) = m7Kn k g := fun g => rfl
  have hD' : ∀ g, (if h : g < F then Function.update dims f x ⟨g, h⟩ else 1) =
      m7Dn (Function.update dims f x) g := fun g => rfl
  simp only [hK, hD']
  rw [h2q3m7_rad_split (m7Dn (Function.update dims f x)) (m7Kn k) F f f.2]
  have e1 : ∑ g ∈ range f, m7Kn k g * ∏ g' ∈ range g, m7Dn (Function.update dims f x) g' =
      m7L dims k f := by
    refine Finset.sum_congr rfl fun g hg => ?_
    have hg := Finset.mem_range.mp hg
    congr 1
    refine Finset.prod_congr rfl fun g' hg' => ?_
    have := Finset.mem_range.mp hg'
    rw [hD]; simp; omega
  have e2 : ∏ g' ∈ range f, m7Dn (Function.update dims f x) g' = m7Lo dims f := by
    refine Finset.prod_congr rfl fun g' hg' => ?_
    have := Finset.mem_range.mp hg'
    rw [hD]; simp; omega
  have e3 : ∑ g ∈ Ico (f.val+1) F, m7Kn k g * ∏ g' ∈ Ico (f.val+1) g,
      m7Dn (Function.update dims f x) g' = m7H dims k f := by
    refine Finset.sum_congr rfl fun g hg => ?_
    congr 1
    refine Finset.prod_congr rfl fun g' hg' => ?_
    have := Finset.mem_Ico.mp hg'
    rw [hD]; simp; omega
  have e4 : m7Dn (Function.update dims f x) f = x := by rw [hD]; simp
  have e5 : m7Kn k f = k f := by simp [m7Kn]
  rw [e1, e2, e3, e4, e5]

theorem m7_L_upd (dims k : Fin F → ℕ) (f : Fin F) (i : ℕ) :
    m7L dims (Function.update k f i) f = m7L dims k f ∧ m7H dims (Function.update k f i) f = m7H dims k f := by
  have hK : ∀ g, g ≠ f.val → m7Kn (Function.update k f i) g = m7Kn k g := by
    intro g hg
    by_cases h : g < F
    · have : (⟨g, h⟩ : Fin F) ≠ f := fun e => hg (by rw [← e])
      simp [m7Kn, h, Function.update_of_ne this]
    · simp [m7Kn, h]
  constructor
  · refine Finset.sum_congr rfl fun g hg => ?_
    rw [hK g (by have := Finset.mem_range.mp hg; omega)]
  · refine Finset.sum_congr rfl fun g hg => ?_
    rw [hK g (by have := Finset.mem_Ico.mp hg; omega)]

theorem m7_prod_split (dims : Fin F → ℕ) (f : Fin F) :
    ∏ g, dims g = m7Lo dims f * dims f * m7Hi dims f := by
  have h1 : ∏ g, dims g = ∏ g ∈ range F, m7Dn dims g := by
    rw [← Fin.prod_univ_eq_prod_range (fun g => m7Dn dims g) F]
    exact Finset.prod_congr rfl fun g _ => by simp [m7Dn, g.2]
  rw [h1, ← Finset.prod_range_mul_prod_Ico _ (show f.val+1 ≤ F by have := f.2; omega),
    Finset.prod_range_succ]
  simp [m7Lo, m7Hi, m7Dn]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `kpass` (M7): the scattered sum is the transformed array
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

namespace APSPResearch
namespace Frontier

open Finset

theorem m7_uniq {lo m l l' j j' h h' : ℕ} (hl : l < lo) (hl' : l' < lo) (hj : j < m) (hj' : j' < m)
    (e : l + lo*(j+m*h) = l' + lo*(j'+m*h')) : l = l' ∧ j = j' ∧ h = h' := by
  have h1 : l = l' := by
    have := congrArg (· % lo) e
    simp only [Nat.add_mul_mod_self_left] at this
    rwa [Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hl'] at this
  subst h1
  have h2 : lo*(j+m*h) = lo*(j'+m*h') := by omega
  have h3 := Nat.eq_of_mul_eq_mul_left (by omega) h2
  have h4 : j = j' := by
    have := congrArg (· % m) h3
    simp only [Nat.add_mul_mod_self_left] at this
    rwa [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hj'] at this
  subst h4
  refine ⟨rfl, rfl, ?_⟩
  have : m*h = m*h' := by omega
  exact Nat.eq_of_mul_eq_mul_left (by omega) this

theorem m7_decomp_id (n lo din : ℕ) (hlo : 0 < lo) (hdin : 0 < din) :
    n%lo + lo*((n/lo)%din + din*(n/(lo*din))) = n := by
  have h1 := Nat.div_add_mod n lo
  have h2 := Nat.div_add_mod (n/lo) din
  rw [Nat.div_div_eq_div_mul] at h2
  have h3 : n/lo = (n/lo)%din + din*(n/(lo*din)) := by omega
  rw [← h3]; omega

def m7Add (mem x : ℕ → ℤ) (um cat lo din m n o : ℕ) : ℤ :=
  ∑ p ∈ range cat, if 0 ≤ mem (um+(n/lo%din)*cat+p) ∧
    n%lo + lo*((mem (um+(n/lo%din)*cat+p)).toNat + m*(n/(lo*din))) = o then x n else 0

theorem m7_final {F : ℕ} (mem x : ℕ → ℤ) (um cat m : ℕ) (dims : Fin F → ℕ)
    (z : (Fin F → ℕ) → ℤ) (f : Fin F)
    (hArr : ∀ k ∈ h2Q3MBox dims, x (h2Q3MRad dims k) = z k)
    (hmap : ∀ i < dims f, ∀ p < cat, mem (um+i*cat+p) < m)
    (k : Fin F → ℕ) (hk : k ∈ h2Q3MBox (Function.update dims f m)) :
    ∑ n ∈ range (∏ g, dims g), m7Add mem x um cat (m7Lo dims f) (dims f) m n
        (h2Q3MRad (Function.update dims f m) k) =
      ∑ i ∈ range (dims f), (h2Q3MCnt mem um cat (k f) i : ℤ) * z (Function.update k f i) := by
  have hkb : ∀ g, k g < Function.update dims f m g := by
    intro g; exact Finset.mem_range.mp (Fintype.mem_piFinset.mp hk g)
  have hkf : k f < m := by simpa using hkb f
  have hkg : ∀ g, g ≠ f → k g < dims g := fun g hg => by
    simpa [Function.update_of_ne hg] using hkb g
  have hlo0 : 0 < m7Lo dims f := by
    unfold m7Lo
    refine Finset.prod_pos fun g hg => ?_
    have hg := Finset.mem_range.mp hg
    have := hkg ⟨g, by have := f.2; omega⟩ (fun h => by have := congrArg Fin.val h; simp at this; omega)
    simp [m7Dn, show g < F by have := f.2; omega]; omega
  by_cases hd0 : dims f = 0
  · simp [hd0, m7_prod_split dims f]
  have hd : 0 < dims f := Nat.pos_of_ne_zero hd0
  set lo := m7Lo dims f with hlo
  set L := m7L dims k f with hL
  set H := m7H dims k f with hH
  have hLlt : L < lo := by
    have := h2q3m7_mixed_lt (m7Dn dims) (m7Kn k) 0 f (by omega) (fun g _ hg => by
      have hgF : g < F := by have := f.2; omega
      have := hkg ⟨g, hgF⟩ (fun h => by have := congrArg Fin.val h; simp at this; omega)
      simpa [m7Dn, m7Kn, hgF] using this)
    simpa [hL, hlo, m7L, m7Lo] using this
  have hHlt : H < m7Hi dims f := by
    have := h2q3m7_mixed_lt (m7Dn dims) (m7Kn k) (f.val+1) F (by have := f.2; omega) (fun g h1 hg => by
      have := hkg ⟨g, hg⟩ (fun h => by have := congrArg Fin.val h; simp at this; omega)
      simpa [m7Dn, m7Kn, hg] using this)
    simpa [hH, m7H, m7Hi] using this
  have ho : h2Q3MRad (Function.update dims f m) k = L + lo*(k f + m*H) := m7_rad_dec dims k f m
  rw [m7_prod_split dims f, ho]
  have hre := h2q3m7_reindex lo (dims f) (m7Hi dims f) (fun l i h =>
    ∑ p ∈ range cat, if 0 ≤ mem (um+i*cat+p) ∧ l + lo*((mem (um+i*cat+p)).toNat + m*h) = L + lo*(k f + m*H)
      then x (l + lo*(i + dims f*h)) else 0)
  have hsum : ∑ n ∈ range (lo * dims f * m7Hi dims f), m7Add mem x um cat lo (dims f) m n (L + lo*(k f + m*H)) =
      ∑ n ∈ range (lo * dims f * m7Hi dims f), (fun l i h =>
    ∑ p ∈ range cat, if 0 ≤ mem (um+i*cat+p) ∧ l + lo*((mem (um+i*cat+p)).toNat + m*h) = L + lo*(k f + m*H)
      then x (l + lo*(i + dims f*h)) else 0) (n%lo) ((n/lo)%(dims f)) (n/(lo*dims f)) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    simp only [m7Add]
    have hid := m7_decomp_id n lo (dims f) hlo0 hd
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hid]
  rw [hsum, hre]
  have hbox : Function.update k f 0 ∈ h2Q3MBox dims → True := fun _ => trivial
  have key : ∀ h < m7Hi dims f, ∀ i < dims f, ∀ l < lo,
      (∑ p ∈ range cat, if 0 ≤ mem (um+i*cat+p) ∧
        l + lo*((mem (um+i*cat+p)).toNat + m*h) = L + lo*(k f + m*H)
        then x (l + lo*(i + dims f*h)) else 0) =
      if l = L ∧ h = H then (h2Q3MCnt mem um cat (k f) i : ℤ) * z (Function.update k f i) else 0 := by
    intro h hh i hi l hl
    have hmi : ∀ p < cat, mem (um+i*cat+p) < m := hmap i hi
    have hc : ∀ p ∈ range cat, (0 ≤ mem (um+i*cat+p) ∧
        l + lo*((mem (um+i*cat+p)).toNat + m*h) = L + lo*(k f + m*H)) ↔
        (l = L ∧ h = H ∧ mem (um+i*cat+p) = (k f : ℤ)) := by
      intro p hp
      have hp := Finset.mem_range.mp hp
      constructor
      · rintro ⟨h0, e⟩
        have hj : (mem (um+i*cat+p)).toNat < m := by have := hmi p hp; omega
        obtain ⟨e1, e2, e3⟩ := m7_uniq hl hLlt hj hkf e
        exact ⟨e1, e3, by omega⟩
      · rintro ⟨e1, e3, e2⟩
        subst e1; subst e3
        exact ⟨by omega, by rw [e2]; simp⟩
    rw [Finset.sum_congr rfl (fun p hp => by rw [if_congr (hc p hp) rfl rfl])]
    by_cases hlh : l = L ∧ h = H
    · obtain ⟨hl1, hh1⟩ := hlh
      subst hl1; subst hh1
      simp only [true_and, if_true]
      have hz : x (L + lo*(i + dims f*H)) = z (Function.update k f i) := by
        have hb : Function.update k f i ∈ h2Q3MBox dims := by
          rw [Fintype.mem_piFinset]; intro g
          by_cases hg : g = f
          · subst hg; simpa using hi
          · simpa [Function.update_of_ne hg] using hkg g hg
        have := hArr _ hb
        have e := m7_rad_dec dims (Function.update k f i) f (dims f)
        rw [Function.update_eq_self, (m7_L_upd dims k f i).1, (m7_L_upd dims k f i).2] at e
        rw [e] at this
        simpa using this
      rw [hz, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rfl
    · rw [if_neg hlh]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [if_neg]
      rintro ⟨e1, e2, -⟩; exact hlh ⟨e1, e2⟩
  rw [Finset.sum_congr rfl fun h hh => Finset.sum_congr rfl fun i hi =>
    Finset.sum_congr rfl fun l hl => key h (Finset.mem_range.mp hh) i (Finset.mem_range.mp hi) l
      (Finset.mem_range.mp hl)]
  simp [ite_and, Finset.sum_ite_eq', Finset.mem_range, hLlt, hHlt]

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `kpass` (M7): the code

Frame `[F, dp, f, m, um, cat, a, a']`; registers `8 h, 9 i, 10 l, 11 p, 12 lo, 13 hi, 14 din,
15 g, 16 Pn, 17 zero-flag`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- `v 17 := 1` iff `m = 0` or some other dimension is `0`. -/
def h2q3m7Z : Stmt :=
  .ite (v 3 =' k 0) (.set 17 (k 1)) (.set 17 (k 0)) ;;
  Stmt.for 15 (v 0) (.ite (v 15 =' v 2) .skip (.ite (M (v 1 +' v 15) =' k 0) (.set 17 (k 1)) .skip))

/-- The products below, at and above the unit. -/
def h2q3m7U : Stmt :=
  .set 12 (k 1) ;; .set 13 (k 1) ;; .set 14 (k 0) ;;
  Stmt.for 15 (v 0) (.ite (v 15 <' v 2) (.set 12 (v 12 *' M (v 1 +' v 15)))
    (.ite (v 15 =' v 2) (.set 14 (M (v 1 +' v 15))) (.set 13 (v 13 *' M (v 1 +' v 15)))))

/-- The slot of the `p`-th map entry of row `i`. -/
def h2q3m7J : Expr := M (v 4 +' v 9 *' v 5 +' v 11)

/-- The target cell. -/
def h2q3m7T : Expr := v 7 +' v 10 +' v 12 *' (h2q3m7J +' v 3 *' v 8)

def h2q3m7P : Stmt :=
  .ite (h2q3m7J <' k 0) .skip
    (.store h2q3m7T (M h2q3m7T +' M (v 6 +' v 10 +' v 12 *' (v 9 +' v 14 *' v 8))))

def h2q3m7S : Stmt :=
  Stmt.for 8 (v 13) (Stmt.for 9 (v 14) (Stmt.for 10 (v 12) (Stmt.for 11 (v 5) h2q3m7P)))

def h2q3m7Body : Stmt :=
  h2q3m7Z ;;
  .ite (v 17 =' k 0)
    (h2q3m7U ;; .store (v 1 +' v 2) (v 3) ;; .set 16 (v 12 *' v 3 *' v 13) ;;
      Stmt.for 8 (v 16) (.store (v 7 +' v 8) (k 0)) ;; h2q3m7S)
    (.store (v 1 +' v 2) (v 3))

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `kpass` (M7): one scatter step
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- The target cell of map entry `p` of row `i`, input cell `(l, i, h)`. -/
def m7Tg (mem : ℕ → ℤ) (a' um cat lo m h i l p : ℕ) : ℕ :=
  a'+l+lo*((mem (um+i*cat+p)).toNat+m*h)

def m7Pm (mem : ℕ → ℤ) (a a' um cat lo din m h i l p : ℕ) : ℕ → ℤ :=
  if 0 ≤ mem (um+i*cat+p) then
    Function.update mem (m7Tg mem a' um cat lo m h i l p)
      (mem (m7Tg mem a' um cat lo m h i l p) + mem (a+(l+lo*(i+din*h))))
  else mem

def m7Pr (mem : ℕ → ℤ) (r : Set ℤ) (a' um cat lo m h i l p : ℕ) : Set ℤ :=
  if 0 ≤ mem (um+i*cat+p) then insert ((m7Tg mem a' um cat lo m h i l p : ℕ) : ℤ) r else r

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem m7_pstep {σ : State} {r : Set ℤ} {a a' um cat lo din m h i l p : ℕ} (hS : Std lim)
    (e3 : σ.loc 3 = m) (e4 : σ.loc 4 = um) (e5 : σ.loc 5 = cat) (e6 : σ.loc 6 = a)
    (e7 : σ.loc 7 = a') (e8 : σ.loc 8 = h) (e9 : σ.loc 9 = i) (e10 : σ.loc 10 = l)
    (e11 : σ.loc 11 = p) (e12 : σ.loc 12 = lo) (e14 : σ.loc 14 = din)
    (hJ : ((um+i*cat+p : ℕ) : ℤ) ∈ r ∧ um+i*cat+p < lim.space)
    (hit : 0 ≤ σ.mem (um+i*cat+p) →
      (σ.mem (um+i*cat+p)).toNat < m ∧ 1 ≤ lo ∧
      m7Tg σ.mem a' um cat lo m h i l p < lim.space ∧
      ((m7Tg σ.mem a' um cat lo m h i l p : ℕ) : ℤ) ∈ r ∧
      a+(l+lo*(i+din*h)) < lim.space ∧ ((a+(l+lo*(i+din*h)) : ℕ) : ℤ) ∈ r ∧
      (l+lo*(i+din*h) < lim.space) ∧
      |σ.mem (m7Tg σ.mem a' um cat lo m h i l p) + σ.mem (a+(l+lo*(i+din*h)))| ≤ lim.word) :
    IEnds lim P d h2q3m7P σ r 150 fun σ' r' => σ'.loc = σ.loc ∧
      σ'.mem = m7Pm σ.mem a a' um cat lo din m h i l p ∧
      r' = m7Pr σ.mem r a' um cat lo m h i l p := by
  have hw := hS.const_le
  have hsw := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  have jw : ((um+i*cat+p : ℕ) : ℤ) ≤ lim.word := cS _ (by omega)
  have ic : ((i*cat : ℕ) : ℤ) ≤ lim.word := cS _ (by have := Nat.le_add_left (i*cat) um; omega)
  have uc : ((um+i*cat : ℕ) : ℤ) ≤ lim.word := cS _ (by omega)
  push_cast at jw ic uc
  have tJ : ((um : ℤ) + i*cat + p).toNat = um+i*cat+p := by omega
  have ic' : (i:ℤ)*cat ≤ lim.word := by exact_mod_cast ic
  have inn : 0 ≤ (i:ℤ)*cat := by positivity
  have hJ1 : (um:ℤ)+i*cat+p ∈ r := by have := hJ.1; push_cast at this; exact this
  unfold h2q3m7P h2q3m7J h2q3m7T
  refine IEnds.ite (by m5s [e4, e5, e9, e11, jw, ic', uc, inn]) (by m5s [e4, e5, e9, e11, tJ, hJ1, jw, ic', uc, inn]) (fun hc => ?_) (fun hc => ?_) (by simp [Cond.cost, Expr.cost])
  · -- miss
    have hmiss : ¬ 0 ≤ σ.mem (um+i*cat+p) := by
      simp only [Cond.Holds, Expr.val, Op.eval, e4, e5, e9, e11, tJ] at hc
      push_cast at hc; omega
    refine IEnds.skip ⟨rfl, ?_, ?_⟩
    · simp [m7Pm, hmiss]
    · simp [m7Pr, hmiss]
  · have hh : 0 ≤ σ.mem (um+i*cat+p) := by
      simp only [Cond.Holds, Expr.val, Op.eval, e4, e5, e9, e11, tJ] at hc
      push_cast at hc; omega
    obtain ⟨hj, hl1, htg, htr, hn1, hnr, hn2, hsum⟩ := hit hh
    obtain ⟨Jn, hJn⟩ : ∃ Jn : ℕ, σ.mem (um+i*cat+p) = Jn := ⟨_, (Int.toNat_of_nonneg hh).symm⟩
    have hJt : (σ.mem (um+i*cat+p)).toNat = Jn := by rw [hJn]; simp
    rw [hJt] at hj
    set tg := m7Tg σ.mem a' um cat lo m h i l p with htgd
    have htg' : tg = a'+l+lo*(Jn+m*h) := by simp [htgd, m7Tg, hJt]
    set nn := a+(l+lo*(i+din*h)) with hnn
    have hmh : m*h ≤ lo*(Jn+m*h) := by
      have := Nat.mul_le_mul_right (Jn+m*h) hl1; omega
    have hdh : din*h ≤ lo*(i+din*h) := by
      have := Nat.mul_le_mul_right (i+din*h) hl1; omega
    have hx1 : ((m*h : ℕ) : ℤ) ≤ lim.word := cS _ (by omega)
    have hx2 : ((Jn+m*h : ℕ) : ℤ) ≤ lim.word := cS _ (by nlinarith)
    have hx3 : ((lo*(Jn+m*h) : ℕ) : ℤ) ≤ lim.word := cS _ (by omega)
    have hx4 : ((a'+l : ℕ) : ℤ) ≤ lim.word := cS _ (by omega)
    have hx5 : ((tg : ℕ) : ℤ) ≤ lim.word := cS _ (by omega)
    have hy1 : ((din*h : ℕ) : ℤ) ≤ lim.word := cS _ (by omega)
    have hy2 : ((i+din*h : ℕ) : ℤ) ≤ lim.word := cS _ (by nlinarith)
    have hy3 : ((lo*(i+din*h) : ℕ) : ℤ) ≤ lim.word := cS _ (by omega)
    have hy4 : ((a+l : ℕ) : ℤ) ≤ lim.word := cS _ (by omega)
    have hy5 : ((nn : ℕ) : ℤ) ≤ lim.word := cS _ (by omega)
    push_cast at hx1 hx2 hx3 hx4 hx5 hy1 hy2 hy3 hy4 hy5
    have nx1 : (0:ℤ) ≤ (m:ℤ)*h := by positivity
    have tT : ((a':ℤ) + l + lo*(Jn+m*h)).toNat = tg := by
      have : (a':ℤ) + l + lo*(Jn+m*h) = ((a'+l+lo*(Jn+m*h) : ℕ):ℤ) := by push_cast; ring
      rw [this, Int.toNat_natCast, htg']
    have nT : ((a:ℤ) + l + lo*(i+din*h)).toNat = nn := by
      have : (a:ℤ) + l + lo*(i+din*h) = ((a+(l+lo*(i+din*h)) : ℕ):ℤ) := by push_cast; ring
      rw [this, Int.toNat_natCast]
    have hmem : σ.mem (um+i*cat+p) = (Jn:ℤ) := hJn
    have tgS : (tg : ℤ) < lim.space := by exact_mod_cast htg
    have tgI : ((tg:ℕ):ℤ) ∈ r := htr
    have nnS : (nn : ℤ) < lim.space := by exact_mod_cast hn1
    have nnI : ((nn:ℕ):ℤ) ∈ r := hnr
    push_cast at tgI nnI tgS nnS
    have tgI' : (a':ℤ)+l+lo*(Jn+m*h) ∈ r := by rw [htg'] at tgI; push_cast at tgI; exact tgI
    have nnI' : (a:ℤ)+l+lo*(i+din*h) ∈ r := by
      have : ((nn:ℕ):ℤ) = (a:ℤ)+l+lo*(i+din*h) := by rw [hnn]; push_cast; ring
      rw [← this]; exact hnr
    refine h2q3m5_lastStore (by m5s [e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e14, hmem, tJ, tT, nT, hsum, hx1, hx2, hx3, hx4, hx5, hy1, hy2, hy3, hy4, hy5, tgI', nnI', h2q3m7J, h2q3m7T, nx1, nnS, tgS, tgI, nnI, jw, ic', uc, inn, hJ1]) (by m5s [e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e14, hmem, tJ, tT, nT, hsum, hx1, hx2, hx3, hx4, hx5, hy1, hy2, hy3, hy4, hy5, tgI', nnI', h2q3m7J, h2q3m7T, nx1, nnS, tgS, tgI, nnI, jw, ic', uc, inn, hJ1]) (by m5s [e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e14, hmem, tJ, tT, nT, hsum, hx1, hx2, hx3, hx4, hx5, hy1, hy2, hy3, hy4, hy5, tgI', nnI', h2q3m7J, h2q3m7T, nx1, nnS, tgS, tgI, nnI, jw, ic', uc, inn, hJ1])
      (by m5s [e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e14, hmem, tJ, tT, nT, hsum, hx1, hx2, hx3, hx4, hx5, hy1, hy2, hy3, hy4, hy5, tgI', nnI', h2q3m7J, h2q3m7T, nx1, nnS, tgS, tgI, nnI, jw, ic', uc, inn, hJ1]) (by m5s [e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e14, hmem, tJ, tT, nT, hsum, hx1, hx2, hx3, hx4, hx5, hy1, hy2, hy3, hy4, hy5, tgI', nnI', h2q3m7J, h2q3m7T, nx1, nnS, tgS, tgI, nnI, jw, ic', uc, inn, hJ1]) (by simp [Expr.cost, Cond.cost, h2q3m7J, h2q3m7T]) ?_
    refine ⟨rfl, ?_, ?_⟩
    · simp only [h2q3m7J, h2q3m7T, Expr.val, Op.eval, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e14, tJ, hmem, tT, nT, m7Pm, hh, if_true]
      rfl
    · have hcast : (a':ℤ)+l+lo*(Jn+m*h) = (tg:ℤ) := by rw [htg']; push_cast; ring
      simp only [h2q3m7J, h2q3m7T, Expr.val, Op.eval, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e14, tJ, hmem, tT, m7Pr, hh, if_true]
      rw [if_pos (Int.natCast_nonneg _), hcast]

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
# H2 / Q3, marg `kpass` (M7): the scatter invariant
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Finset

section

variable (mem0 : ℕ → ℤ) (a um cat lo din m : ℕ)

/-- The input cells `(a+n)` as a function. -/
def m7X (n : ℕ) : ℤ := mem0 (a+n)

/-- The contribution of map entry `p` of the cell `n` to the output cell `o`. -/
def m7Tm (n p o : ℕ) : ℤ :=
  if 0 ≤ mem0 (um+(n/lo%din)*cat+p) ∧
    n%lo + lo*((mem0 (um+(n/lo%din)*cat+p)).toNat + m*(n/(lo*din))) = o then mem0 (a+n) else 0

def m7Q (n q o : ℕ) : ℤ := ∑ p ∈ range q, m7Tm mem0 a um cat lo din m n p o
def m7S (N o : ℕ) : ℤ := ∑ n ∈ range N, m7Q mem0 a um cat lo din m n cat o

theorem m7_Add_eq (n o : ℕ) : m7Add mem0 (m7X mem0 a) um cat lo din m n o =
    m7Q mem0 a um cat lo din m n cat o := rfl

theorem m7_dec (l i h : ℕ) (hl : l < lo) (hi : i < din) :
    (l + lo*(i+din*h)) % lo = l ∧ (l + lo*(i+din*h)) / lo % din = i ∧
      (l + lo*(i+din*h)) / (lo*din) = h := by
  have hlo : 0 < lo := by omega
  have hdin : 0 < din := by omega
  have e1 : (l + lo*(i+din*h))/lo = i + din*h := by
    rw [Nat.add_mul_div_left _ _ hlo, Nat.div_eq_of_lt hl]; simp
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt hl
  · rw [e1, Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt hi
  · rw [← Nat.div_div_eq_div_mul, e1, Nat.add_mul_div_left _ _ hdin,
      Nat.div_eq_of_lt hi]; simp

/-- The invariant: outside the output untouched, the output is the zero-filled scatter so far. -/
def M7I (r0 : Set ℤ) (a' Pn : ℕ) (μ : ℕ → ℤ) (r : Set ℤ) (N q : ℕ) : Prop :=
  (∀ y, (y < a' ∨ a'+Pn ≤ y) → μ y = mem0 y) ∧
  (∀ o < Pn, μ (a'+o) = m7S mem0 a um cat lo din m N o + m7Q mem0 a um cat lo din m N q o) ∧
  r0 ⊆ r ∧ (∀ o < Pn, ((a'+o : ℕ) : ℤ) ∈ r)

theorem m7_inv_step {r0 : Set ℤ} {a' Pn : ℕ} {μ : ℕ → ℤ} {r : Set ℤ} {N q l i h : ℕ}
    (hI : M7I mem0 a um cat lo din m r0 a' Pn μ r N q) (hN : N = l+lo*(i+din*h))
    (hl : l < lo) (hi : i < din)
    (hUm : um+i*cat+q < a' ∨ a'+Pn ≤ um+i*cat+q) (hIn : a+N < a' ∨ a'+Pn ≤ a+N)
    (hT : 0 ≤ mem0 (um+i*cat+q) → m7Tg mem0 a' um cat lo m h i l q < a'+Pn) :
    M7I mem0 a um cat lo din m r0 a' Pn
      (m7Pm μ a a' um cat lo din m h i l q) (m7Pr μ r a' um cat lo m h i l q) N (q+1) := by
  obtain ⟨h1, h2, h3, h4⟩ := hI
  obtain ⟨d1, d2, d3⟩ := m7_dec lo din l i h hl hi
  have hJ : μ (um+i*cat+q) = mem0 (um+i*cat+q) := h1 _ hUm
  have hX : μ (a+(l+lo*(i+din*h))) = mem0 (a+N) := by rw [← hN]; exact h1 _ hIn
  have hTm : ∀ o, m7Tm mem0 a um cat lo din m N q o =
      if 0 ≤ mem0 (um+i*cat+q) ∧ a'+o = m7Tg mem0 a' um cat lo m h i l q then mem0 (a+N) else 0 := by
    intro o
    simp only [m7Tm, hN, d1, d2, d3, m7Tg]
    refine if_congr ?_ rfl rfl
    constructor
    · rintro ⟨x, y⟩; exact ⟨x, by omega⟩
    · rintro ⟨x, y⟩; exact ⟨x, by omega⟩
  have hQ : ∀ o, m7Q mem0 a um cat lo din m N (q+1) o = m7Q mem0 a um cat lo din m N q o +
      m7Tm mem0 a um cat lo din m N q o := fun o => Finset.sum_range_succ _ _
  by_cases hh : 0 ≤ mem0 (um+i*cat+q)
  · have hcond : 0 ≤ μ (um+i*cat+q) := by rw [hJ]; exact hh
    have hlt := hT hh
    have hTg : m7Tg μ a' um cat lo m h i l q = m7Tg mem0 a' um cat lo m h i l q := by simp [m7Tg, hJ]
    simp only [m7Pm, m7Pr, hcond, hJ, hh, if_true, hTg]
    refine ⟨fun y hy => ?_, fun o ho => ?_, fun z hz => ?_, fun o ho => ?_⟩
    · rw [Function.update_of_ne (by unfold m7Tg at hlt ⊢; omega)]; exact h1 y hy
    · rw [hQ, hTm]
      simp only [hh, true_and]
      by_cases ho' : a'+o = m7Tg mem0 a' um cat lo m h i l q
      · rw [← ho', Function.update_self, if_pos rfl, h2 o ho, hX]; ring
      · rw [Function.update_of_ne ho', if_neg ho', h2 o ho]; ring
    · exact Set.mem_insert_of_mem _ (h3 hz)
    · exact Set.mem_insert_of_mem _ (h4 o ho)
  · have hcond : ¬ 0 ≤ μ (um+i*cat+q) := by rw [hJ]; exact hh
    simp only [m7Pm, m7Pr, hcond, if_false]
    refine ⟨h1, fun o ho => ?_, h3, h4⟩
    rw [hQ, hTm, h2 o ho]
    simp [hh]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `kpass` (M7): the scatter loops
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Finset Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

section

/-- The absolute scatter sum of the output cell `o` (the word bound). -/
def m7B (mem0 : ℕ → ℤ) (a um cat lo din m Pin o : ℕ) : ℤ :=
  ∑ n ∈ range Pin, ∑ p ∈ range cat,
    if 0 ≤ mem0 (um+(n/lo%din)*cat+p) ∧
      n%lo + lo*((mem0 (um+(n/lo%din)*cat+p)).toNat + m*(n/(lo*din))) = o then |mem0 (a+n)| else 0

/-- The static facts of a scatter. -/
structure M7Ctx (lim : Limits) (r0 : Set ℤ) (mem0 : ℕ → ℤ) (a a' um cat lo din m hi : ℕ) : Prop where
  hmap : ∀ i < din, ∀ p < cat, mem0 (um+i*cat+p) < m
  hUm : ∀ i < din, ∀ p < cat, ((um+i*cat+p : ℕ) : ℤ) ∈ r0 ∧ um+i*cat+p < lim.space ∧ um+i*cat+p < a'
  hIn : ∀ n < lo*din*hi, ((a+n : ℕ) : ℤ) ∈ r0 ∧ a+n < lim.space ∧ (a+n < a' ∨ a'+lo*m*hi ≤ a+n)
  hout : a'+lo*m*hi ≤ lim.space
  hlo : 1 ≤ lo
  hB : ∀ o < lo*m*hi, m7B mem0 a um cat lo din m (lo*din*hi) o ≤ lim.word

theorem m7_tg_lt {mem0 : ℕ → ℤ} {a' um cat lo din m hi h i l p : ℕ} (hh : h < hi) (hl : l < lo)
    (hj : (mem0 (um+i*cat+p)).toNat < m) :
    m7Tg mem0 a' um cat lo m h i l p < a'+lo*m*hi := by
  unfold m7Tg
  have h1 : (mem0 (um+i*cat+p)).toNat + m*h + 1 ≤ m*hi := by nlinarith
  have h2 : lo*((mem0 (um+i*cat+p)).toNat + m*h + 1) ≤ lo*(m*hi) := Nat.mul_le_mul_left _ h1
  have h3 : lo*((mem0 (um+i*cat+p)).toNat + m*h + 1) = lo*((mem0 (um+i*cat+p)).toNat + m*h) + lo := by ring
  have h4 : lo*m*hi = lo*(m*hi) := by ring
  omega

/-- A partial scatter sum is bounded by the absolute one. -/
theorem m7_partial {mem0 : ℕ → ℤ} {a um cat lo din m Pin o N q : ℕ} (hN : N < Pin) (hq : q ≤ cat) :
    |m7S mem0 a um cat lo din m N o + m7Q mem0 a um cat lo din m N q o| ≤
      m7B mem0 a um cat lo din m Pin o := by
  have habs : ∀ n p, |m7Tm mem0 a um cat lo din m n p o| = if 0 ≤ mem0 (um+(n/lo%din)*cat+p) ∧
      n%lo + lo*((mem0 (um+(n/lo%din)*cat+p)).toNat + m*(n/(lo*din))) = o then |mem0 (a+n)| else 0 := by
    intro n p; unfold m7Tm; split_ifs <;> simp
  have hnn : ∀ n p, 0 ≤ |m7Tm mem0 a um cat lo din m n p o| := fun n p => abs_nonneg _
  have e1 : |m7S mem0 a um cat lo din m N o + m7Q mem0 a um cat lo din m N q o| ≤
      (∑ n ∈ range N, ∑ p ∈ range cat, |m7Tm mem0 a um cat lo din m n p o|) +
        ∑ p ∈ range q, |m7Tm mem0 a um cat lo din m N p o| := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
      exact Finset.abs_sum_le_sum_abs _ _
    · exact Finset.abs_sum_le_sum_abs _ _
  refine e1.trans ?_
  have e2 : ∑ p ∈ range q, |m7Tm mem0 a um cat lo din m N p o| ≤
      ∑ p ∈ range cat, |m7Tm mem0 a um cat lo din m N p o| :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hq) fun p _ _ => hnn N p
  have e3 : (∑ n ∈ range N, ∑ p ∈ range cat, |m7Tm mem0 a um cat lo din m n p o|) +
      ∑ p ∈ range cat, |m7Tm mem0 a um cat lo din m N p o| =
      ∑ n ∈ range (N+1), ∑ p ∈ range cat, |m7Tm mem0 a um cat lo din m n p o| :=
    (Finset.sum_range_succ _ _).symm
  have e4 : ∑ n ∈ range (N+1), ∑ p ∈ range cat, |m7Tm mem0 a um cat lo din m n p o| ≤
      ∑ n ∈ range Pin, ∑ p ∈ range cat, |m7Tm mem0 a um cat lo din m n p o| :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN) fun n _ _ =>
      Finset.sum_nonneg fun p _ => hnn n p
  have e5 : (∑ n ∈ range Pin, ∑ p ∈ range cat, |m7Tm mem0 a um cat lo din m n p o|) =
      m7B mem0 a um cat lo din m Pin o := by
    unfold m7B
    exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun p _ => habs n p
  linarith

variable {lim : Limits} {P : Program} {d : ℕ}

theorem m7_Tm_hit (mem0 : ℕ → ℤ) (a a' um cat lo din m N q l i h : ℕ) (hN : N = l+lo*(i+din*h))
    (hl : l < lo) (hi : i < din) (o : ℕ) :
    m7Tm mem0 a um cat lo din m N q o =
      if 0 ≤ mem0 (um+i*cat+q) ∧ a'+o = m7Tg mem0 a' um cat lo m h i l q then mem0 (a+N) else 0 := by
  obtain ⟨d1, d2, d3⟩ := m7_dec lo din l i h hl hi
  simp only [m7Tm, hN, d1, d2, d3, m7Tg]
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨x, y⟩; exact ⟨x, by omega⟩
  · rintro ⟨x, y⟩; exact ⟨x, by omega⟩

theorem m7_ploop {σ : State} {r0 r : Set ℤ} {mem0 : ℕ → ℤ} {a a' um cat lo din m hi h i l N : ℕ}
    (hS : Std lim) (C : M7Ctx lim r0 mem0 a a' um cat lo din m hi)
    (e3 : σ.loc 3 = m) (e4 : σ.loc 4 = um) (e5 : σ.loc 5 = cat) (e6 : σ.loc 6 = a)
    (e7 : σ.loc 7 = a') (e8 : σ.loc 8 = h) (e9 : σ.loc 9 = i) (e10 : σ.loc 10 = l)
    (e12 : σ.loc 12 = lo) (e14 : σ.loc 14 = din) (hcat : (cat : ℤ) ≤ lim.word)
    (hh : h < hi) (hi' : i < din) (hl : l < lo) (hN : N = l+lo*(i+din*h))
    (hI : M7I mem0 a um cat lo din m r0 a' (lo*m*hi) σ.mem r N 0) :
    IEnds lim P d (Stmt.for 11 (v 5) h2q3m7P) σ r (cat*160+10) fun σ' r' =>
      (∀ x, x ≠ 11 → σ'.loc x = σ.loc x) ∧ M7I mem0 a um cat lo din m r0 a' (lo*m*hi) σ'.mem r' N cat := by
  have hw := hS.const_le
  have hNp : N < lo*din*hi := by
    subst hN
    have : l + lo*(i+din*h) < lo*din*hi := by
      have h1 : i + din*h + 1 ≤ din*hi := by nlinarith
      have h2 : lo*(i+din*h+1) ≤ lo*(din*hi) := Nat.mul_le_mul_left _ h1
      have h3 : lo*(i+din*h+1) = lo*(i+din*h) + lo := by ring
      have h4 : lo*din*hi = lo*(din*hi) := by ring
      omega
    exact this
  refine IEnds.for (fun j σ1 r1 => (∀ x, x ≠ 11 → σ1.loc x = σ.loc x) ∧
    M7I mem0 a um cat lo din m r0 a' (lo*m*hi) σ1.mem r1 N j) cat 150 ?_ ?_ ?_ ?_ hcat ?_
  · exact ⟨fun x hx => by simp [Function.update_apply, hx], hI⟩
  · rintro q σ1 r1 hq hl11 ⟨hloc, hI1⟩
    obtain ⟨hJr, hJs, hJa⟩ := C.hUm i hi' q hq
    have hr01 := hI1.2.2.1
    have hmj := C.hmap i hi' q hq
    have hJ1 : σ1.mem (um+i*cat+q) = mem0 (um+i*cat+q) := hI1.1 _ (Or.inl hJa)
    have hNs := C.hIn N hNp
    have hX1 : σ1.mem (a+(l+lo*(i+din*h))) = mem0 (a+N) := by
      rw [← hN]; exact hI1.1 _ (by have := hNs.2.2; omega)
    have hTg1 : m7Tg σ1.mem a' um cat lo m h i l q = m7Tg mem0 a' um cat lo m h i l q := by
      simp [m7Tg, hJ1]
    have hit : 0 ≤ σ1.mem (um+i*cat+q) →
        (σ1.mem (um+i*cat+q)).toNat < m ∧ 1 ≤ lo ∧
        m7Tg σ1.mem a' um cat lo m h i l q < lim.space ∧
        ((m7Tg σ1.mem a' um cat lo m h i l q : ℕ) : ℤ) ∈ r1 ∧
        a+(l+lo*(i+din*h)) < lim.space ∧ ((a+(l+lo*(i+din*h)) : ℕ) : ℤ) ∈ r1 ∧
        (l+lo*(i+din*h) < lim.space) ∧
        |σ1.mem (m7Tg σ1.mem a' um cat lo m h i l q) + σ1.mem (a+(l+lo*(i+din*h)))| ≤ lim.word := by
      intro hnn
      rw [hJ1] at hnn ⊢
      have hjm : (mem0 (um+i*cat+q)).toNat < m := by omega
      have hlt := m7_tg_lt (a' := a') (din := din) (hi := hi) hh hl hjm
      rw [hTg1]
      have hge : a' ≤ m7Tg mem0 a' um cat lo m h i l q := by unfold m7Tg; omega
      obtain ⟨o, ho, hoe⟩ : ∃ o, o < lo*m*hi ∧ a'+o = m7Tg mem0 a' um cat lo m h i l q :=
        ⟨m7Tg mem0 a' um cat lo m h i l q - a', by omega, by omega⟩
      have hI2 := hI1.2.1 o ho
      rw [hoe] at hI2
      have hxN : (a+(l+lo*(i+din*h))) = a+N := by rw [hN]
      refine ⟨hjm, C.hlo, by have := C.hout; omega, ?_, by rw [hxN]; exact hNs.2.1, ?_, by omega, ?_⟩
      · have := hI1.2.2.2 o ho
        rw [hoe] at this; exact this
      · rw [hxN]; exact hr01 hNs.1
      · rw [hI2, hX1]
        have hq' : m7Q mem0 a um cat lo din m N (q+1) o = m7Q mem0 a um cat lo din m N q o +
            m7Tm mem0 a um cat lo din m N q o := Finset.sum_range_succ _ _
        have hT2 := m7_Tm_hit mem0 a a' um cat lo din m N q l i h hN hl hi' o
        rw [if_pos ⟨hnn, hoe⟩] at hT2
        have : m7S mem0 a um cat lo din m N o + m7Q mem0 a um cat lo din m N q o + mem0 (a+N) =
            m7S mem0 a um cat lo din m N o + m7Q mem0 a um cat lo din m N (q+1) o := by
          rw [hq', hT2]; ring
        rw [this]
        exact (m7_partial hNp (by omega)).trans (C.hB o ho)
    have key := m7_pstep (P := P) (d := d) (σ := σ1) (r := r1) (a := a) (a' := a') (um := um)
      (cat := cat) (lo := lo) (din := din) (m := m) (h := h) (i := i) (l := l) (p := q) hS
      (by rw [hloc 3 (by omega)]; exact e3) (by rw [hloc 4 (by omega)]; exact e4)
      (by rw [hloc 5 (by omega)]; exact e5) (by rw [hloc 6 (by omega)]; exact e6)
      (by rw [hloc 7 (by omega)]; exact e7) (by rw [hloc 8 (by omega)]; exact e8)
      (by rw [hloc 9 (by omega)]; exact e9) (by rw [hloc 10 (by omega)]; exact e10)
      hl11 (by rw [hloc 12 (by omega)]; exact e12) (by rw [hloc 14 (by omega)]; exact e14)
      ⟨hr01 hJr, hJs⟩ hit
    refine key.mono (by omega) ?_
    rintro σ' r' ⟨hl', hm', hr'⟩
    refine ⟨by rw [hl']; exact hl11, fun x hx => ?_, ?_⟩
    · simp only [Function.update_apply]
      split_ifs with hx11
      · exact absurd hx11 hx
      · rw [hl']; exact hloc x hx
    · have hst := m7_inv_step mem0 a um cat lo din m (r0 := r0) (a' := a') (Pn := lo*m*hi) hI1 hN hl hi'
        (Or.inl hJa) (by have := hNs.2.2; omega)
        (fun hnn => m7_tg_lt (a' := a') (din := din) (hi := hi) hh hl (by have := C.hmap i hi' q hq; omega))
      simp only []
      rw [hm', hr']; exact hst
  · intro σ1 r1 hl11 h; exact h
  · rintro j σ1 r1 hj hl11 ⟨hloc, -⟩
    have e5' : σ1.loc 5 = cat := by rw [hloc 5 (by omega)]; exact e5
    exact ⟨trivial, by simpa [Expr.val] using e5', trivial⟩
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
# H2 / Q3, marg `kpass` (M7): the scatter loops over `l`, `i`, `h`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Finset Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem m7_inv_next {mem0 : ℕ → ℤ} {a um cat lo din m : ℕ} {r0 : Set ℤ} {a' Pn : ℕ}
    {μ : ℕ → ℤ} {r : Set ℤ} {N : ℕ} (hI : M7I mem0 a um cat lo din m r0 a' Pn μ r N cat) :
    M7I mem0 a um cat lo din m r0 a' Pn μ r (N+1) 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := hI
  refine ⟨h1, fun o ho => ?_, h3, h4⟩
  rw [h2 o ho]
  simp [m7S, m7Q, Finset.sum_range_succ]

/-- The facts of the scatter registers (not the loop variables). -/
structure M7Reg (σ : State) (m um cat a a' lo din : ℕ) : Prop where
  e3 : σ.loc 3 = m
  e4 : σ.loc 4 = um
  e5 : σ.loc 5 = cat
  e6 : σ.loc 6 = a
  e7 : σ.loc 7 = a'
  e12 : σ.loc 12 = lo
  e14 : σ.loc 14 = din

theorem m7_lloop {σ : State} {r0 r : Set ℤ} {mem0 : ℕ → ℤ} {a a' um cat lo din m hi h i N0 : ℕ}
    (hS : Std lim) (C : M7Ctx lim r0 mem0 a a' um cat lo din m hi) (R : M7Reg σ m um cat a a' lo din)
    (e8 : σ.loc 8 = h) (e9 : σ.loc 9 = i) (hcat : 0 < din → (cat : ℤ) ≤ lim.word) (hlw : (lo : ℤ) ≤ lim.word)
    (hh : h < hi) (hi' : i < din) (hN0 : N0 = lo*(i+din*h))
    (hI : M7I mem0 a um cat lo din m r0 a' (lo*m*hi) σ.mem r N0 0) :
    IEnds lim P d (Stmt.for 10 (v 12) (Stmt.for 11 (v 5) h2q3m7P)) σ r (lo*(cat*160+20)+10)
      fun σ' r' => (∀ x, x ≠ 10 → x ≠ 11 → σ'.loc x = σ.loc x) ∧
        M7I mem0 a um cat lo din m r0 a' (lo*m*hi) σ'.mem r' (N0+lo) 0 := by
  refine IEnds.for (fun j σ1 r1 => (∀ x, x ≠ 10 → x ≠ 11 → σ1.loc x = σ.loc x) ∧
    M7I mem0 a um cat lo din m r0 a' (lo*m*hi) σ1.mem r1 (N0+j) 0) lo (cat*160+10) ?_ ?_ ?_ ?_ hlw ?_
  · exact ⟨fun x h10 h11 => by simp [Function.update_apply, h10], hI⟩
  · rintro j σ1 r1 hj hl10 ⟨hloc, hI1⟩
    have hs : ∀ x, x ≠ 10 → x ≠ 11 → σ1.loc x = σ.loc x := hloc
    have key := m7_ploop (P := P) (d := d) (σ := σ1) (r0 := r0) (r := r1) (mem0 := mem0) (a := a)
      (a' := a') (um := um) (cat := cat) (lo := lo) (din := din) (m := m) (hi := hi) (h := h)
      (i := i) (l := j) (N := N0+j) hS C (by rw [hs 3 (by omega) (by omega)]; exact R.e3)
      (by rw [hs 4 (by omega) (by omega)]; exact R.e4) (by rw [hs 5 (by omega) (by omega)]; exact R.e5)
      (by rw [hs 6 (by omega) (by omega)]; exact R.e6) (by rw [hs 7 (by omega) (by omega)]; exact R.e7)
      (by rw [hs 8 (by omega) (by omega)]; exact e8) (by rw [hs 9 (by omega) (by omega)]; exact e9)
      hl10 (by rw [hs 12 (by omega) (by omega)]; exact R.e12)
      (by rw [hs 14 (by omega) (by omega)]; exact R.e14) (hcat (by omega)) hh hi' hj (by omega) hI1
    refine key.mono le_rfl ?_
    rintro σ' r' ⟨hl', hI'⟩
    refine ⟨by rw [hl' 10 (by omega)]; exact hl10, fun x h10 h11 => ?_, ?_⟩
    · simp only [Function.update_apply]
      split_ifs with hx
      · exact absurd hx h10
      · rw [hl' x h11]; exact hs x h10 h11
    · show M7I mem0 a um cat lo din m r0 a' (lo*m*hi) σ'.mem r' (N0+(j+1)) 0
      rw [← add_assoc]; exact m7_inv_next hI'
  · intro σ1 r1 hl10 h; exact h
  · rintro j σ1 r1 hj hl10 ⟨hloc, -⟩
    have e12' : σ1.loc 12 = lo := by rw [hloc 12 (by omega) (by omega)]; exact R.e12
    exact ⟨trivial, by simpa [Expr.val] using e12', trivial⟩
  · simp [Expr.cost]; nlinarith [Nat.zero_le lo, Nat.zero_le (lo*cat)]

theorem m7_iloop {σ : State} {r0 r : Set ℤ} {mem0 : ℕ → ℤ} {a a' um cat lo din m hi h N1 : ℕ}
    (hS : Std lim) (C : M7Ctx lim r0 mem0 a a' um cat lo din m hi) (R : M7Reg σ m um cat a a' lo din)
    (e8 : σ.loc 8 = h) (hcat : 0 < din → (cat : ℤ) ≤ lim.word) (hlw : (lo : ℤ) ≤ lim.word)
    (hdw : (din : ℤ) ≤ lim.word) (hh : h < hi) (hN1 : N1 = lo*(din*h))
    (hI : M7I mem0 a um cat lo din m r0 a' (lo*m*hi) σ.mem r N1 0) :
    IEnds lim P d (Stmt.for 9 (v 14) (Stmt.for 10 (v 12) (Stmt.for 11 (v 5) h2q3m7P))) σ r
      (din*(lo*(cat*160+20)+10+10)+10)
      fun σ' r' => (∀ x, x ≠ 9 → x ≠ 10 → x ≠ 11 → σ'.loc x = σ.loc x) ∧
        M7I mem0 a um cat lo din m r0 a' (lo*m*hi) σ'.mem r' (N1+lo*din) 0 := by
  refine IEnds.for (fun j σ1 r1 => (∀ x, x ≠ 9 → x ≠ 10 → x ≠ 11 → σ1.loc x = σ.loc x) ∧
    M7I mem0 a um cat lo din m r0 a' (lo*m*hi) σ1.mem r1 (N1+lo*j) 0) din (lo*(cat*160+20)+10) ?_ ?_ ?_ ?_ hdw ?_
  · exact ⟨fun x h9 h10 h11 => by simp [Function.update_apply, h9], by simpa using hI⟩
  · rintro j σ1 r1 hj hl9 ⟨hloc, hI1⟩
    have hs : ∀ x, x ≠ 9 → x ≠ 10 → x ≠ 11 → σ1.loc x = σ.loc x := hloc
    have key := m7_lloop (P := P) (d := d) (σ := σ1) (r0 := r0) (r := r1) (mem0 := mem0) (a := a)
      (a' := a') (um := um) (cat := cat) (lo := lo) (din := din) (m := m) (hi := hi) (h := h)
      (i := j) (N0 := N1+lo*j) hS C ⟨by rw [hs 3 (by omega) (by omega) (by omega)]; exact R.e3,
        by rw [hs 4 (by omega) (by omega) (by omega)]; exact R.e4,
        by rw [hs 5 (by omega) (by omega) (by omega)]; exact R.e5,
        by rw [hs 6 (by omega) (by omega) (by omega)]; exact R.e6,
        by rw [hs 7 (by omega) (by omega) (by omega)]; exact R.e7,
        by rw [hs 12 (by omega) (by omega) (by omega)]; exact R.e12,
        by rw [hs 14 (by omega) (by omega) (by omega)]; exact R.e14⟩
      (by rw [hs 8 (by omega) (by omega) (by omega)]; exact e8) hl9 (fun _ => hcat (by omega)) hlw hh hj
      (by rw [hN1]; ring) hI1
    refine key.mono le_rfl ?_
    rintro σ' r' ⟨hl', hI'⟩
    refine ⟨by rw [hl' 9 (by omega) (by omega)]; exact hl9, fun x h9 h10 h11 => ?_, ?_⟩
    · simp only [Function.update_apply]
      split_ifs with hx
      · exact absurd hx h9
      · rw [hl' x h10 h11]; exact hs x h9 h10 h11
    · show M7I mem0 a um cat lo din m r0 a' (lo*m*hi) σ'.mem r' (N1+lo*(j+1)) 0
      have : N1+lo*(j+1) = N1+lo*j+lo := by ring
      rw [this]; exact hI'
  · intro σ1 r1 hl9 h; exact h
  · rintro j σ1 r1 hj hl9 ⟨hloc, -⟩
    have e14' : σ1.loc 14 = din := by rw [hloc 14 (by omega) (by omega) (by omega)]; exact R.e14
    exact ⟨trivial, by simpa [Expr.val] using e14', trivial⟩
  · simp [Expr.cost]; nlinarith [Nat.zero_le din, Nat.zero_le (din*lo)]

theorem m7_hloop {σ : State} {r0 r : Set ℤ} {mem0 : ℕ → ℤ} {a a' um cat lo din m hi : ℕ}
    (hS : Std lim) (C : M7Ctx lim r0 mem0 a a' um cat lo din m hi) (R : M7Reg σ m um cat a a' lo din)
    (hcat : 0 < din → (cat : ℤ) ≤ lim.word) (hlw : (lo : ℤ) ≤ lim.word) (hdw : (din : ℤ) ≤ lim.word)
    (hhw : (hi : ℤ) ≤ lim.word) (e13 : σ.loc 13 = hi)
    (hI : M7I mem0 a um cat lo din m r0 a' (lo*m*hi) σ.mem r 0 0) :
    IEnds lim P d h2q3m7S σ r (hi*(din*(lo*(cat*160+20)+10+10)+10+10)+10)
      fun σ' r' => M7I mem0 a um cat lo din m r0 a' (lo*m*hi) σ'.mem r' (lo*din*hi) 0 := by
  unfold h2q3m7S
  refine IEnds.for (fun j σ1 r1 => (∀ x, x ≠ 8 → x ≠ 9 → x ≠ 10 → x ≠ 11 → σ1.loc x = σ.loc x) ∧
    M7I mem0 a um cat lo din m r0 a' (lo*m*hi) σ1.mem r1 (lo*din*j) 0) hi (din*(lo*(cat*160+20)+10+10)+10) ?_ ?_ ?_ ?_ hhw ?_
  · exact ⟨fun x h8 h9 h10 h11 => by simp [Function.update_apply, h8], by simpa using hI⟩
  · rintro j σ1 r1 hj hl8 ⟨hloc, hI1⟩
    have hs : ∀ x, x ≠ 8 → x ≠ 9 → x ≠ 10 → x ≠ 11 → σ1.loc x = σ.loc x := hloc
    have key := m7_iloop (P := P) (d := d) (σ := σ1) (r0 := r0) (r := r1) (mem0 := mem0) (a := a)
      (a' := a') (um := um) (cat := cat) (lo := lo) (din := din) (m := m) (hi := hi) (h := j)
      (N1 := lo*din*j) hS C ⟨by rw [hs 3 (by omega) (by omega) (by omega) (by omega)]; exact R.e3,
        by rw [hs 4 (by omega) (by omega) (by omega) (by omega)]; exact R.e4,
        by rw [hs 5 (by omega) (by omega) (by omega) (by omega)]; exact R.e5,
        by rw [hs 6 (by omega) (by omega) (by omega) (by omega)]; exact R.e6,
        by rw [hs 7 (by omega) (by omega) (by omega) (by omega)]; exact R.e7,
        by rw [hs 12 (by omega) (by omega) (by omega) (by omega)]; exact R.e12,
        by rw [hs 14 (by omega) (by omega) (by omega) (by omega)]; exact R.e14⟩
      hl8 hcat hlw hdw hj (by ring) hI1
    refine key.mono le_rfl ?_
    rintro σ' r' ⟨hl', hI'⟩
    refine ⟨by rw [hl' 8 (by omega) (by omega) (by omega)]; exact hl8, fun x h8 h9 h10 h11 => ?_, ?_⟩
    · simp only [Function.update_apply]
      split_ifs with hx
      · exact absurd hx h8
      · rw [hl' x h9 h10 h11]; exact hs x h8 h9 h10 h11
    · show M7I mem0 a um cat lo din m r0 a' (lo*m*hi) σ'.mem r' (lo*din*(j+1)) 0
      have : lo*din*(j+1) = lo*din*j+lo*din := by ring
      rw [this]; exact hI'
  · rintro σ1 r1 hl8 ⟨-, h⟩; exact h
  · rintro j σ1 r1 hj hl8 ⟨hloc, -⟩
    have e13' : σ1.loc 13 = hi := by rw [hloc 13 (by omega) (by omega) (by omega) (by omega)]; exact e13
    exact ⟨trivial, by simpa [Expr.val] using e13', trivial⟩
  · simp [Expr.cost]; nlinarith [Nat.zero_le hi, Nat.zero_le (hi*din)]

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
# H2 / Q3, marg `kpass` (M7): the zero fill of the output
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Finset Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem m7_zero {σ : State} {r : Set ℤ} {a' Pn : ℕ} (hS : Std lim)
    (l7 : σ.loc 7 = a') (l16 : σ.loc 16 = Pn) (hsp : a'+Pn ≤ lim.space) :
    IEnds lim P d (Stmt.for 8 (v 16) (.store (v 7 +' v 8) (k 0))) σ r (20*Pn+10) fun σ' r' =>
      (∀ x, x ≠ 8 → σ'.loc x = σ.loc x) ∧ (∀ y, (y < a' ∨ a'+Pn ≤ y) → σ'.mem y = σ.mem y) ∧
      (∀ o < Pn, σ'.mem (a'+o) = 0) ∧ r ⊆ r' ∧ (∀ o < Pn, ((a'+o : ℕ) : ℤ) ∈ r') := by
  have hw := hS.const_le
  have hsw := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  have hPw : (Pn : ℤ) ≤ lim.word := cS _ (by omega)
  refine IEnds.for (fun j σ1 r1 => (∀ x, x ≠ 8 → σ1.loc x = σ.loc x) ∧
    (∀ y, (y < a' ∨ a'+Pn ≤ y) → σ1.mem y = σ.mem y) ∧ (∀ o < j, σ1.mem (a'+o) = 0) ∧ r ⊆ r1 ∧
    (∀ o < j, ((a'+o : ℕ) : ℤ) ∈ r1)) Pn 8 ?_ ?_ ?_ ?_ hPw ?_
  · refine ⟨fun x h8 => by simp [Function.update_apply, h8], fun y _ => rfl, by simp, fun _ h => h, by simp⟩
  · rintro j σ1 r1 hj hl8 ⟨hloc, hout, hz, hr, hin⟩
    have e7 : σ1.loc 7 = a' := by rw [hloc 7 (by omega)]; exact l7
    have hta : ((a' : ℤ) + j).toNat = a'+j := by omega
    have hds : (a' : ℤ)+j < lim.space := by exact_mod_cast (by omega : a' + j < lim.space)
    have hdw : (a' : ℤ)+j ≤ lim.word := by have := cS (a'+j) (by omega); push_cast at this; exact this
    have hdp : (0:ℤ) ≤ a'+j := by positivity
    refine IEnds.store (by m5s [e7, hl8, hdw, hds, hdp]) (by m5s [hw]) (by m5s [e7, hl8, hds, hdp])
      (by m5s [e7, hl8, hdw, hds, hdp]) (by m5s [hw]) (by simp [Expr.cost]) ?_
    simp only [Expr.val, Op.eval, e7, hl8]
    have hne : ∀ y, (y < a' ∨ a'+Pn ≤ y) → y ≠ a'+j := fun y hy => by omega
    refine ⟨by simpa [Function.update_apply] using hl8, ⟨fun x h8 => by simp [Function.update_apply, h8, hloc x h8], ?_, ?_, ?_, ?_⟩⟩
    · intro y hy
      simp only [Function.update_apply]
      rw [if_neg (by have := hne y hy; omega)]
      exact hout y hy
    · intro o ho
      by_cases h : o = j
      · subst h; simp [hta]
      · simp only [Function.update_apply]
        rw [if_neg (by omega)]
        exact hz o (by omega)
    · exact fun z hz' => Set.mem_insert_of_mem _ (hr hz')
    · intro o ho
      by_cases h : o = j
      · subst h; simp
      · exact Set.mem_insert_of_mem _ (hin o (by omega))
  · rintro σ1 r1 hl8 ⟨hloc, hout, hz, hr, hin⟩ ; exact ⟨hloc, hout, hz, hr, hin⟩
  · rintro j σ1 r1 hj hl8 ⟨hloc, -⟩
    have e16 : σ1.loc 16 = Pn := by rw [hloc 16 (by omega)]; exact l16
    exact ⟨by m5s [e16, hPw], by simp [Expr.val, e16], reads_reg (by simp [oracleNativeRegisterExpr])⟩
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
# H2 / Q3, marg `kpass` (M7): the product scan (`h2q3m7U`)

`m7_U`: registers 12, 13, 14 get `∏_{g<f} dm g`, `∏_{f<g<F} dm g` and `dm f`, where `dm g` is
the dimension `mem (dp+g)`. All partial products are `≤` the finals (other dims `≥ 1`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Finset Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The invariant of the product scan at step `j`. -/
def M7UI (dm : ℕ → ℕ) (f : ℕ) (σ0 : State) (r0 : Set ℤ) (j : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  r = r0 ∧ σ.mem = σ0.mem ∧ (∀ x, x ≠ 12 → x ≠ 13 → x ≠ 14 → x ≠ 15 → σ.loc x = σ0.loc x) ∧
    σ.loc 12 = ((∏ g ∈ range (min j f), dm g : ℕ) : ℤ) ∧
    σ.loc 13 = ((∏ g ∈ Ico (f+1) j, dm g : ℕ) : ℤ) ∧
    σ.loc 14 = if f < j then (dm f : ℤ) else 0

theorem m7_Ufor {σ0 : State} {r0 : Set ℤ} {F dp f : ℕ} (dm : ℕ → ℕ) (hS : Std lim)
    (l0 : σ0.loc 0 = F) (l1 : σ0.loc 1 = dp) (l2 : σ0.loc 2 = f)
    (hsp : dp+F ≤ lim.space) (hl : ∀ j < F, ((dp+j : ℕ) : ℤ) ∈ r0) (hf : f < F)
    (hdm : ∀ g < F, σ0.mem (dp+g) = dm g) (hpos : ∀ g < F, g ≠ f → 1 ≤ dm g)
    (hLo : ((∏ g ∈ range f, dm g : ℕ) : ℤ) ≤ lim.word)
    (hHi : ((∏ g ∈ Ico (f+1) F, dm g : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for 15 (v 0) (.ite (v 15 <' v 2) (.set 12 (v 12 *' M (v 1 +' v 15)))
      (.ite (v 15 =' v 2) (.set 14 (M (v 1 +' v 15))) (.set 13 (v 13 *' M (v 1 +' v 15))))))
      { σ0 with loc := Function.update (Function.update (Function.update σ0.loc 12 1) 13 1) 14 0 } r0
      (40*F+50) fun σ' r' => M7UI dm f σ0 r0 F σ' r' := by
  have hw := hS.const_le
  have hsw := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  have hFw : (F : ℤ) ≤ lim.word := cS _ (by omega)
  refine IEnds.for (M7UI dm f σ0 r0) F 30 ?_ ?_ ?_ ?_ hFw ?_
  · refine ⟨rfl, rfl, fun x h12 h13 h14 h15 => ?_, ?_, ?_, ?_⟩
    · simp [Function.update_apply, h12, h13, h14, h15]
    · simp [Function.update_apply]
    · simp [Function.update_apply]
    · simp [Function.update_apply]
  · rintro j σ1 r1 hj hl15 ⟨hr1, hm1, hloc, h12, h13, h14⟩
    have e1 : σ1.loc 1 = dp := by rw [hloc 1 (by omega) (by omega) (by omega) (by omega)]; exact l1
    have e2 : σ1.loc 2 = f := by rw [hloc 2 (by omega) (by omega) (by omega) (by omega)]; exact l2
    have hds : ((dp+j : ℕ) : ℤ) < lim.space := by exact_mod_cast (by omega : dp + j < lim.space)
    have hds' : (dp : ℤ)+j < lim.space := by push_cast at hds; exact hds
    have hdw' : (dp : ℤ)+j ≤ lim.word := by have := cS (dp+j) (by omega); push_cast at this; exact this
    have hdp : (0:ℤ) ≤ dp+j := by positivity
    have hlj' : (dp : ℤ)+j ∈ r1 := by rw [hr1]; exact_mod_cast hl j hj
    have hT : ((dp : ℤ)+j).toNat = dp+j := by omega
    have hmj : σ1.mem (dp+j) = dm j := by rw [hm1]; exact hdm j hj
    have hjw : (j : ℤ) ≤ lim.word := cS _ (by omega)
    have hfin : ∀ σ2 : State, σ2.loc 15 = j → σ2.mem = σ1.mem →
        (∀ x, x ≠ 12 → x ≠ 13 → x ≠ 14 → x ≠ 15 → σ2.loc x = σ1.loc x) →
        σ2.loc 12 = ((∏ g ∈ range (min (j+1) f), dm g : ℕ) : ℤ) →
        σ2.loc 13 = ((∏ g ∈ Ico (f+1) (j+1), dm g : ℕ) : ℤ) →
        σ2.loc 14 = (if f < j+1 then (dm f : ℤ) else 0) →
        σ2.loc 15 = j ∧ M7UI dm f σ0 r0 (j+1)
          { σ2 with loc := Function.update σ2.loc 15 ((j : ℤ)+1) } r1 := by
      intro σ2 h15 hm2 hl2 a b c
      refine ⟨h15, hr1, by simp [hm2, hm1], fun x h12' h13' h14' h15' => ?_, ?_, ?_, ?_⟩
      · simp [Function.update_apply, h15', hl2 x h12' h13' h14' h15', hloc x h12' h13' h14' h15']
      · simpa [Function.update_apply] using a
      · simpa [Function.update_apply] using b
      · simpa [Function.update_apply] using c
    refine IEnds.ite (by m5s [e2, hl15, hjw]) (by m5s [e2, hl15, hjw]) (fun hc => ?_) (fun hc => ?_)
      (by simp [Cond.cost, Expr.cost])
    · have hjf : j < f := by simpa [Cond.Holds, Expr.val, e2, hl15] using hc
      have hpr : ((∏ g ∈ range (j+1), dm g : ℕ) : ℤ) ≤ lim.word := by
        have h1 : ∏ g ∈ range (j+1), dm g ≤ ∏ g ∈ range f, dm g :=
          Finset.prod_le_prod_of_subset_of_one_le' (Finset.range_mono (by omega))
          (fun g hg _ => hpos g (by have := Finset.mem_range.1 hg; omega) (by have := Finset.mem_range.1 hg; omega))
        exact le_trans (by exact_mod_cast h1) hLo
      have hk12 : σ1.loc 12 = ((∏ g ∈ range j, dm g : ℕ) : ℤ) := by rw [h12, min_eq_left (by omega)]
      have hnew : σ1.loc 12 * dm j = ((∏ g ∈ range (j+1), dm g : ℕ) : ℤ) := by
        rw [hk12, Finset.prod_range_succ]; push_cast; ring
      have hpr2 : |∏ i ∈ range (j+1), (dm i : ℤ)| ≤ lim.word := by
        rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ => by positivity)]; exact_mod_cast hpr
      have hnew2 : σ1.loc 12 * dm j = ∏ i ∈ range (j+1), (dm i : ℤ) := by rw [hnew]; push_cast; rfl
      refine IEnds.set (by m5s [e1, hl15, hmj, hT, hnew2, hpr2, hds', hdw', hdp, hw]) (by m5s [e1, hl15, hlj', hT]) (by simp [Expr.cost, Cond.cost]) ?_
      refine hfin _ (by simp [Function.update_apply, hl15]) rfl
        (fun x a b c e => by simp [Function.update_apply, a]) ?_ ?_ ?_
      · simp [Function.update_apply, Expr.val, Op.eval, e1, hl15, hT, hmj, hnew2, min_eq_left (show j+1 ≤ f by omega)]
      · simp [Function.update_apply, h13, Finset.Ico_eq_empty (show ¬ f+1 < j by omega),
          Finset.Ico_eq_empty (show ¬ f+1 < j+1 by omega)]
      · have := h14; simp [Function.update_apply, show ¬ f < j by omega, show ¬ f < j+1 by omega] at this ⊢
        exact this
    · have hfj : f ≤ j := by simpa [Cond.Holds, Expr.val, e2, hl15] using hc
      refine IEnds.ite (by m5s [e2, hl15, hjw]) (by m5s [e2, hl15, hjw]) (fun hc2 => ?_) (fun hc2 => ?_)
        (by simp [Cond.cost, Expr.cost])
      · have hjf : j = f := by simpa [Cond.Holds, Expr.val, e2, hl15] using hc2
        subst hjf
        refine IEnds.set (by m5s [e1, hl15, hmj, hT, hds', hdw', hdp, hw]) (by m5s [e1, hl15, hlj', hT]) (by simp [Expr.cost, Cond.cost]) ?_
        refine hfin _ (by simp [Function.update_apply, hl15]) rfl
          (fun x a b c e => by simp [Function.update_apply, c]) ?_ ?_ ?_
        · simp [Function.update_apply, h12]
        · simp [Function.update_apply, h13]
        · simp [Function.update_apply, Expr.val, e1, hl15, hT, hmj]
      · have hjf : f < j := by
          have : j ≠ f := fun h => hc2 (by simp [Cond.Holds, Expr.val, e2, hl15, h])
          omega
        have hk13 : σ1.loc 13 = ((∏ g ∈ Ico (f+1) j, dm g : ℕ) : ℤ) := h13
        have hnew : σ1.loc 13 * dm j = ((∏ g ∈ Ico (f+1) (j+1), dm g : ℕ) : ℤ) := by
          rw [hk13, Finset.prod_Ico_succ_top (by omega)]; push_cast; ring
        have hpr : ((∏ g ∈ Ico (f+1) (j+1), dm g : ℕ) : ℤ) ≤ lim.word := by
          have h1 : ∏ g ∈ Ico (f+1) (j+1), dm g ≤ ∏ g ∈ Ico (f+1) F, dm g :=
            Finset.prod_le_prod_of_subset_of_one_le' (by
              intro g hg; simp only [Finset.mem_Ico] at hg ⊢; omega)
              (fun g hg _ => hpos g (by have := Finset.mem_Ico.1 hg; omega)
                (by have := Finset.mem_Ico.1 hg; omega))
          exact le_trans (by exact_mod_cast h1) hHi
        have hpr2 : |∏ i ∈ Ico (f+1) (j+1), (dm i : ℤ)| ≤ lim.word := by
          rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ => by positivity)]; exact_mod_cast hpr
        have hnew2 : σ1.loc 13 * dm j = ∏ i ∈ Ico (f+1) (j+1), (dm i : ℤ) := by rw [hnew]; push_cast; rfl
        refine IEnds.set (by m5s [e1, hl15, hmj, hT, hnew2, hpr2, hds', hdw', hdp, hw]) (by m5s [e1, hl15, hlj', hT]) (by simp [Expr.cost, Cond.cost]) ?_
        refine hfin _ (by simp [Function.update_apply, hl15]) rfl
          (fun x a b c e => by simp [Function.update_apply, b]) ?_ ?_ ?_
        · simp [Function.update_apply, h12, min_eq_right (show f ≤ j by omega), min_eq_right (show f ≤ j+1 by omega)]
        · simp [Function.update_apply, Expr.val, Op.eval, e1, hl15, hT, hmj, hnew2]
        · have := h14; simp [Function.update_apply, show f < j by omega, show f < j+1 by omega] at this ⊢
          exact this
  · rintro σ1 r1 hl15 h; exact h
  · rintro j σ1 r1 hj hl15 ⟨hr1, hm1, hloc, h12, h13, h14⟩
    have e0 : σ1.loc 0 = F := by rw [hloc 0 (by omega) (by omega) (by omega) (by omega)]; exact l0
    refine ⟨by m5s [e0, hFw], by simp [Expr.val, e0], reads_reg (by simp [oracleNativeRegisterExpr])⟩
  · simp [Expr.cost]; omega

theorem m7_U {σ : State} {r : Set ℤ} {F dp f : ℕ} (dm : ℕ → ℕ) (hS : Std lim)
    (l0 : σ.loc 0 = F) (l1 : σ.loc 1 = dp) (l2 : σ.loc 2 = f)
    (hsp : dp+F ≤ lim.space) (hl : ∀ j < F, ((dp+j : ℕ) : ℤ) ∈ r) (hf : f < F)
    (hdm : ∀ g < F, σ.mem (dp+g) = dm g) (hpos : ∀ g < F, g ≠ f → 1 ≤ dm g)
    (hLo : ((∏ g ∈ range f, dm g : ℕ) : ℤ) ≤ lim.word)
    (hHi : ((∏ g ∈ Ico (f+1) F, dm g : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d h2q3m7U σ r (40*F+60) fun σ' r' =>
      r' = r ∧ σ'.mem = σ.mem ∧ (∀ x, x ≠ 12 → x ≠ 13 → x ≠ 14 → x ≠ 15 → σ'.loc x = σ.loc x) ∧
      σ'.loc 12 = ((∏ g ∈ range f, dm g : ℕ) : ℤ) ∧
      σ'.loc 13 = ((∏ g ∈ Ico (f+1) F, dm g : ℕ) : ℤ) ∧ σ'.loc 14 = dm f := by
  have hw := hS.const_le
  unfold h2q3m7U
  refine h2q3m5_seqSet (by m5s [hw]) (by m5s [hw]) (by simp [Expr.cost]) ?_
  refine h2q3m5_seqSet (by m5s [hw]) (by m5s [hw]) (by simp [Expr.cost]) ?_
  refine h2q3m5_seqSet (by m5s [hw]) (by m5s [hw]) (by simp [Expr.cost]) ?_
  refine (m7_Ufor (σ0 := σ) (r0 := r) dm hS l0 l1 l2 hsp hl hf hdm hpos hLo hHi).mono ?_ ?_
  · simp [Expr.cost]
  · rintro σ' r' ⟨hr, hm, hloc, h12, h13, h14⟩
    refine ⟨hr, hm, hloc, ?_, ?_, ?_⟩
    · simpa [min_eq_right hf.le] using h12
    · simpa using h13
    · simpa [hf] using h14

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
# H2 / Q3, marg `kpass` (M7): the main (nonzero) branch
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Finset Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The code of the main branch after the product scan. -/
def h2q3m7Main : Stmt :=
  .set 16 (v 12 *' v 3 *' v 13) ;; Stmt.for 8 (v 16) (.store (v 7 +' v 8) (k 0)) ;; h2q3m7S ;;
    .store (v 1 +' v 2) (v 3)

theorem m7_hloop' {σ : State} {r0 r : Set ℤ} {mem0 : ℕ → ℤ} {a a' um cat lo din m hi : ℕ}
    (hS : Std lim) (C : M7Ctx lim r0 mem0 a a' um cat lo din m hi) (R : M7Reg σ m um cat a a' lo din)
    (hcat : 0 < din → (cat : ℤ) ≤ lim.word) (hlw : (lo : ℤ) ≤ lim.word) (hdw : (din : ℤ) ≤ lim.word)
    (hhw : (hi : ℤ) ≤ lim.word) (e13 : σ.loc 13 = hi)
    (hI : M7I mem0 a um cat lo din m r0 a' (lo*m*hi) σ.mem r 0 0) :
    IEnds lim P d h2q3m7S σ r (hi*(din*(lo*(cat*160+20)+10+10)+10+10)+10)
      fun σ' r' => M7I mem0 a um cat lo din m r0 a' (lo*m*hi) σ'.mem r' (lo*din*hi) 0 ∧
        ∀ x, x ≠ 8 → x ≠ 9 → x ≠ 10 → x ≠ 11 → σ'.loc x = σ.loc x := by
  obtain ⟨σ', c, r', he, hc, hq⟩ := m7_hloop (P := P) (d := d) hS C R hcat hlw hdw hhw e13 hI
  refine ⟨σ', c, r', he, hc, hq, fun x h8 h9 h10 h11 => ?_⟩
  exact he.exec.loc_eq_of_notMem_assigns (by
    simp [Stmt.assigns, h2q3m7S, h2q3m7P, Stmt.for, h8, h9, h10, h11])

theorem m7_main {σ : State} {r : Set ℤ} {F dp f m um cat a a' lo hi din : ℕ} (hS : Std lim)
    (l1 : σ.loc 1 = dp) (l2 : σ.loc 2 = f) (l3 : σ.loc 3 = m) (l4 : σ.loc 4 = um)
    (l5 : σ.loc 5 = cat) (l6 : σ.loc 6 = a) (l7 : σ.loc 7 = a')
    (l12 : σ.loc 12 = lo) (l13 : σ.loc 13 = hi) (l14 : σ.loc 14 = din)
    (hf : f < F) (hdpa : dp+F ≤ a') (hm1 : 1 ≤ m) (hm : (m : ℤ) ≤ lim.word) (hlo : 1 ≤ lo) (hhi : 1 ≤ hi)
    (hout : a'+lo*m*hi ≤ lim.space) (hcw : 0 < din → (cat : ℤ) ≤ lim.word) (hdw : din ≤ lo*din*hi) (hPd : lo*din*hi ≤ lim.space)
    (hmap : ∀ i < din, ∀ p < cat, σ.mem (um+i*cat+p) < m)
    (hUm : ∀ i < din, ∀ p < cat, ((um+i*cat+p : ℕ) : ℤ) ∈ r ∧ um+i*cat+p < lim.space ∧ um+i*cat+p < a')
    (hIn : ∀ n < lo*din*hi, ((a+n : ℕ) : ℤ) ∈ r ∧ a+n < lim.space ∧ (a+n < a' ∨ a'+lo*m*hi ≤ a+n))
    (hB : ∀ o < lo*m*hi, m7B σ.mem a um cat lo din m (lo*din*hi) o ≤ lim.word) :
    IEnds lim P d h2q3m7Main σ r (10+(20*(lo*m*hi)+10)+(hi*(din*(lo*(cat*160+20)+10+10)+10+10)+10)+10)
      fun σ' r' => (∀ y, (y < a' ∨ a'+lo*m*hi ≤ y) → y ≠ dp+f → σ'.mem y = σ.mem y) ∧
        σ'.mem (dp+f) = m ∧
        (∀ o < lo*m*hi, σ'.mem (a'+o) = m7S σ.mem a um cat lo din m (lo*din*hi) o) ∧
        r ⊆ r' ∧ (∀ o < lo*m*hi, ((a'+o : ℕ) : ℤ) ∈ r') := by
  have hw := hS.const_le
  have hsw := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  have hPle : lo*m*hi ≤ lim.space := by omega
  have hlm : lo*m ≤ lo*m*hi := Nat.le_mul_of_pos_right _ hhi
  have hlo' : lo ≤ lo*m := Nat.le_mul_of_pos_right _ hm1
  have hhi' : hi ≤ lo*m*hi := by
    have := Nat.mul_le_mul_right hi (Nat.mul_le_mul hlo hm1); simpa using this
  have hlw : (lo : ℤ) ≤ lim.word := cS _ (by omega)
  have hhw : (hi : ℤ) ≤ lim.word := cS _ (by omega)
  have hPw : ((lo*m*hi : ℕ) : ℤ) ≤ lim.word := cS _ hPle
  have hlmw : ((lo*m : ℕ) : ℤ) ≤ lim.word := cS _ (by omega)
  have hlmw' : (lo : ℤ)*m ≤ lim.word := by exact_mod_cast hlmw
  have hPw' : (lo : ℤ)*m*hi ≤ lim.word := by exact_mod_cast hPw
  unfold h2q3m7Main
  refine h2q3m5_seqSet (by m5s [l12, l3, l13, hlmw', hPw', hw]) (by m5s [hw]) (by simp [Expr.cost]) ?_
  set σ1 : State := { σ with loc := Function.update σ.loc 16 ((v 12 *' v 3 *' v 13).val σ) } with hσ1
  have e16 : σ1.loc 16 = ((lo*m*hi : ℕ) : ℤ) := by
    simp [hσ1, Expr.val, Op.eval, l12, l3, l13]
  have e7 : σ1.loc 7 = a' := by simpa [hσ1, Function.update_apply] using l7
  refine IEnds.seq (20*(lo*m*hi)+10) (m7_zero (a' := a') (Pn := lo*m*hi) hS e7 (by simpa using e16) hout) ?_ (by simp [Expr.cost]; omega)
  rintro σ2 r2 ⟨hl2, hout2, hz2, hr2, hin2⟩
  have hI : M7I σ.mem a um cat lo din m r a' (lo*m*hi) σ2.mem r2 0 0 := by
    refine ⟨fun y hy => ?_, fun o ho => ?_, hr2, hin2⟩
    · rw [hout2 y hy]
    · rw [hz2 o ho]; simp [m7S, m7Q]
  have C : M7Ctx lim r σ.mem a a' um cat lo din m hi :=
    ⟨hmap, hUm, hIn, hout, hlo, hB⟩
  have R : M7Reg σ2 m um cat a a' lo din := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hl2 3 (by omega)]; simpa [hσ1, Function.update_apply] using l3
    · rw [hl2 4 (by omega)]; simpa [hσ1, Function.update_apply] using l4
    · rw [hl2 5 (by omega)]; simpa [hσ1, Function.update_apply] using l5
    · rw [hl2 6 (by omega)]; simpa [hσ1, Function.update_apply] using l6
    · rw [hl2 7 (by omega)]; exact e7
    · rw [hl2 12 (by omega)]; simpa [hσ1, Function.update_apply] using l12
    · rw [hl2 14 (by omega)]; simpa [hσ1, Function.update_apply] using l14
  have e13 : σ2.loc 13 = hi := by rw [hl2 13 (by omega)]; simpa [hσ1, Function.update_apply] using l13
  refine IEnds.seq (hi*(din*(lo*(cat*160+20)+10+10)+10+10)+10)
    (m7_hloop' (P := P) (d := d) hS C R (fun h => hcw h) hlw (cS _ (by omega)) hhw e13 hI) ?_ (by simp [Expr.cost]; omega)
  rintro σ3 r3 ⟨hI3, hl3⟩
  have g1 : σ3.loc 1 = dp := by rw [hl3 1 (by omega) (by omega) (by omega) (by omega), hl2 1 (by omega)]; simpa [hσ1, Function.update_apply] using l1
  have g2 : σ3.loc 2 = f := by rw [hl3 2 (by omega) (by omega) (by omega) (by omega), hl2 2 (by omega)]; simpa [hσ1, Function.update_apply] using l2
  have g3 : σ3.loc 3 = m := by rw [hl3 3 (by omega) (by omega) (by omega) (by omega)]; exact R.e3
  have hdf : dp+f < lim.space := by omega
  have hdf' : (dp : ℤ)+f < lim.space := by exact_mod_cast hdf
  have hdw' : (dp : ℤ)+f ≤ lim.word := by have := cS (dp+f) (by omega); push_cast at this; exact this
  have hr3 : ∀ j < F, True := fun _ _ => trivial
  have hT : ((dp : ℤ)+f).toNat = dp+f := by omega
  refine IEnds.store (by m5s [g1, g2, hdf', hdw', hw]) (by m5s [g3, hm]) (by m5s [g1, g2, hdf', hw])
    (by m5s [hw]) (by m5s [hw]) (by simp [Expr.cost]; omega) ?_
  obtain ⟨h1, h2, h3, h4⟩ := hI3
  simp only [Expr.val, Op.eval, g1, g2, g3, hT]
  refine ⟨fun y hy hne => ?_, by simp, fun o ho => ?_, fun z hz => ?_, fun o ho => ?_⟩
  · simp only [Function.update_apply]; rw [if_neg (by omega)]; exact h1 y hy
  · simp only [Function.update_apply]; rw [if_neg (by omega)]
    rw [h2 o ho]; simp [m7S, m7Q]
  · exact Set.mem_insert_of_mem _ (h3 hz)
  · exact Set.mem_insert_of_mem _ (h4 o ho)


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
# H2 / Q3, marg `kpass` (M7): `h2Q3MRad` is onto `range ∏ dims` (from the box)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Finset

theorem m7_mixed_exists (D : ℕ → ℕ) : ∀ F o, o < ∏ g ∈ range F, D g →
    ∃ K : ℕ → ℕ, (∀ g < F, K g < D g) ∧ ∑ g ∈ range F, K g * ∏ g' ∈ range g, D g' = o := by
  intro F
  induction F with
  | zero => intro o ho; simp at ho; exact ⟨fun _ => 0, by simp, by simp [ho]⟩
  | succ F ih =>
    intro o ho
    rw [Finset.prod_range_succ] at ho
    set P := ∏ g ∈ range F, D g with hP
    have hPpos : 0 < P := by
      rcases Nat.eq_zero_or_pos P with h | h
      · rw [h] at ho; simp at ho
      · exact h
    have hq : o % P < ∏ g ∈ range F, D g := Nat.mod_lt _ hPpos
    obtain ⟨K, hK, hs⟩ := ih (o % P) hq
    have ht : o / P < D F := by
      rw [Nat.div_lt_iff_lt_mul hPpos]; linarith
    refine ⟨fun g => if g < F then K g else o / P, fun g hg => ?_, ?_⟩
    · by_cases h : g < F
      · simp [h]; exact hK g h
      · have : g = F := by omega
        subst this; simpa using ht
    · rw [Finset.sum_range_succ]
      have : ∑ g ∈ range F, (if g < F then K g else o / P) * ∏ g' ∈ range g, D g' =
          ∑ g ∈ range F, K g * ∏ g' ∈ range g, D g' :=
        Finset.sum_congr rfl fun g hg => by simp [Finset.mem_range.1 hg]
      rw [this, hs]
      simp only [lt_irrefl, if_false]
      rw [← hP]
      have := Nat.mod_add_div o P
      linarith

theorem m7_rad_surj {F : ℕ} (dims : Fin F → ℕ) (o : ℕ) (ho : o < ∏ g, dims g) :
    ∃ k ∈ h2Q3MBox dims, h2Q3MRad dims k = o := by
  have h1 : ∏ g, dims g = ∏ g ∈ range F, m7Dn dims g := by
    rw [← Fin.prod_univ_eq_prod_range (fun g => m7Dn dims g) F]
    exact Finset.prod_congr rfl fun g _ => by simp [m7Dn, g.2]
  rw [h1] at ho
  obtain ⟨K, hK, hs⟩ := m7_mixed_exists (m7Dn dims) F o ho
  refine ⟨fun g => K g.val, ?_, ?_⟩
  · rw [Fintype.mem_piFinset]; intro g
    have := hK g.val g.2
    simpa [m7Dn, g.2] using this
  · rw [h2q3m9_rad]
    rw [← hs]
    refine Finset.sum_congr rfl fun g hg => ?_
    have hg := Finset.mem_range.1 hg
    simp [hg, m7Dn]

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `kpass` (M7): the word bound of the scatter from the spec's word bound
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Finset

section

variable {F : ℕ}

theorem m7_lo_upd (dims : Fin F → ℕ) (f : Fin F) (x : ℕ) :
    m7Lo (Function.update dims f x) f = m7Lo dims f ∧ m7Hi (Function.update dims f x) f = m7Hi dims f := by
  have hD : ∀ g, g ≠ f.val → m7Dn (Function.update dims f x) g = m7Dn dims g := by
    intro g hg
    by_cases h : g < F
    · have : (⟨g, h⟩ : Fin F) ≠ f := fun e => hg (by rw [← e])
      simp [m7Dn, h, Function.update_of_ne this]
    · simp [m7Dn, h]
  constructor
  · exact Finset.prod_congr rfl fun g hg => hD g (by have := Finset.mem_range.1 hg; omega)
  · exact Finset.prod_congr rfl fun g hg => hD g (by have := Finset.mem_Ico.1 hg; omega)

theorem m7_prod_upd (dims : Fin F → ℕ) (f : Fin F) (m : ℕ) :
    ∏ g, Function.update dims f m g = m7Lo dims f * m * m7Hi dims f := by
  rw [m7_prod_split (Function.update dims f m) f, (m7_lo_upd dims f m).1, (m7_lo_upd dims f m).2]
  simp

theorem m7_hB (mem : ℕ → ℤ) (a um cat m : ℕ) (dims : Fin F → ℕ) (z : (Fin F → ℕ) → ℤ) (f : Fin F)
    (W : ℤ) (hArr : ∀ k ∈ h2Q3MBox dims, mem (a+h2Q3MRad dims k) = z k)
    (hmap : ∀ i < dims f, ∀ p < cat, mem (um+i*cat+p) < m)
    (hW : ∀ k ∈ h2Q3MBox (Function.update dims f m), ∑ i ∈ Finset.range (dims f),
      (h2Q3MCnt mem um cat (k f) i : ℤ)*|z (Function.update k f i)| ≤ W)
    (o : ℕ) (ho : o < m7Lo dims f * m * m7Hi dims f) :
    m7B mem a um cat (m7Lo dims f) (dims f) m (m7Lo dims f * dims f * m7Hi dims f) o ≤ W := by
  obtain ⟨k, hk, hko⟩ := m7_rad_surj (Function.update dims f m) o (by rw [m7_prod_upd]; exact ho)
  have key := m7_final mem (fun n => |mem (a+n)|) um cat m dims (fun k => |z k|) f
    (by intro k hk; simp [hArr k hk]) hmap k hk
  rw [hko, m7_prod_split dims f] at key
  subst hko
  refine le_trans (le_of_eq ?_) (hW k hk)
  rw [← key]
  rfl

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `kpass` (M7): the postcondition pieces
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Finset Light ThreeSumApsp.WordRam APSPResearch.Mix

section

variable {F : ℕ}

theorem m7_rad_lt (dims : Fin F → ℕ) (k : Fin F → ℕ) (hk : k ∈ h2Q3MBox dims) :
    h2Q3MRad dims k < ∏ g, dims g := by
  have h1 : ∏ g, dims g = ∏ g ∈ range F, m7Dn dims g := by
    rw [← Fin.prod_univ_eq_prod_range (fun g => m7Dn dims g) F]
    exact Finset.prod_congr rfl fun g _ => by simp [m7Dn, g.2]
  rw [h1, h2q3m9_rad]
  have := h2q3m7_mixed_lt (m7Dn dims) (m7Kn k) 0 F (Nat.zero_le _) (fun g _ hg => by
    have := Finset.mem_range.1 (Fintype.mem_piFinset.1 hk ⟨g, hg⟩)
    simpa [m7Dn, m7Kn, hg] using this)
  simp only [Nat.Ico_zero_eq_range] at this
  exact this

theorem m7_post_arr (mem μ' : ℕ → ℤ) (a a' um cat m : ℕ) (dims : Fin F → ℕ) (z : (Fin F → ℕ) → ℤ)
    (f : Fin F) (hArr : ∀ k ∈ h2Q3MBox dims, mem (a+h2Q3MRad dims k) = z k)
    (hmap : ∀ i < dims f, ∀ p < cat, mem (um+i*cat+p) < m)
    (hS : ∀ o < ∏ g, Function.update dims f m g, μ' (a'+o) =
      m7S mem a um cat (m7Lo dims f) (dims f) m (m7Lo dims f * dims f * m7Hi dims f) o) :
    H2Q3MArr (Function.update dims f m)
      (fun k => ∑ i ∈ Finset.range (dims f), (h2Q3MCnt mem um cat (k f) i : ℤ)*z (Function.update k f i))
      μ' a' := by
  intro k hk
  rw [hS _ (m7_rad_lt _ k hk)]
  have := m7_final mem (m7X mem a) um cat m dims z f (fun k hk => by simpa [m7X] using hArr k hk) hmap k hk
  beta_reduce
  rw [← this, m7_prod_split dims f]
  unfold m7S
  exact Finset.sum_congr rfl fun n _ => (m7_Add_eq mem a um cat (m7Lo dims f) (dims f) m n _).symm

theorem m7_post_seg (mem μ' : ℕ → ℤ) (dp a' m : ℕ) (dims : Fin F → ℕ) (f : Fin F)
    (hseg : Seg mem dp (List.ofFn fun f => (dims f : ℤ))) (hdp : dp+F ≤ a')
    (h1 : ∀ y, y < a' → y ≠ dp+f.val → μ' y = mem y) (h2 : μ' (dp+f.val) = m) :
    Seg μ' dp (List.ofFn fun g => (Function.update dims f m g : ℤ)) := by
  intro i hi
  have hiF : i < F := by simpa using hi
  simp only [List.getElem_ofFn]
  by_cases h : i = f.val
  · subst h; simpa using h2
  · have hne : (⟨i, hiF⟩ : Fin F) ≠ f := fun e => h (by rw [← e])
    rw [h1 (dp+i) (by omega) (by omega), hseg i (by simpa using hiF), Function.update_of_ne hne]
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
# H2 / Q3, marg `kpass` (M7): the nonzero branch, from the spec's hypotheses
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Finset Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ} {F : ℕ}

theorem m7_pos (dims : Fin F → ℕ) (f : Fin F) (hpos : ∀ g : Fin F, g ≠ f → 1 ≤ dims g) :
    1 ≤ m7Lo dims f ∧ 1 ≤ m7Hi dims f := by
  constructor
  · show 0 < ∏ g ∈ range f, m7Dn dims g
    refine Finset.prod_pos fun g hg => ?_
    have := Finset.mem_range.1 hg
    have hgF : g < F := by have := f.2; omega
    have h1 := hpos ⟨g, hgF⟩ (fun e => by have := congrArg Fin.val e; simp at this; omega)
    simp only [m7Dn, hgF, dif_pos]; omega
  · show 0 < ∏ g ∈ Ico (f.val+1) F, m7Dn dims g
    refine Finset.prod_pos fun g hg => ?_
    have := Finset.mem_Ico.1 hg
    have h1 := hpos ⟨g, this.2⟩ (fun e => by have h3 := congrArg Fin.val e; simp at h3; omega)
    simp only [m7Dn, this.2, dif_pos]; omega

/-- The facts the main branch needs, from the spec's. -/
theorem m7_ctx {mem : ℕ → ℤ} {live : Set ℤ} {dims : Fin F → ℕ} {z : (Fin F → ℕ) → ℤ} {f : Fin F}
    {m um cat a a' top : ℕ} (hm1 : 1 ≤ m) (hpos : ∀ g : Fin F, g ≠ f → 1 ≤ dims g)
    (hmap : ∀ i < dims f, ∀ p < cat, mem (um+i*cat+p) < m) (hArr : H2Q3MArr dims z mem a)
    (hum : H2Q3SIn live 0 top um (dims f*cat)) (hin : oracleLightDenseSpan live a (∏ f, dims f) ∧ a+∏ f, dims f ≤ lim.space)
    (htop : top ≤ a') (hs : a'+∏ g, Function.update dims f m g ≤ lim.space)
    (hdis : (a'+∏ g, Function.update dims f m g ≤ a ∨ a+∏ g, dims g ≤ a')) 
    (hW : ∀ k ∈ h2Q3MBox (Function.update dims f m), ∑ i ∈ Finset.range (dims f),
      (h2Q3MCnt mem um cat (k f) i : ℤ)*|z (Function.update k f i)| ≤ lim.word) :
    M7Ctx lim live mem a a' um cat (m7Lo dims f) (dims f) m (m7Hi dims f) := by
  obtain ⟨hlo, hhi⟩ := m7_pos dims f hpos
  have hPn := m7_prod_upd dims f m
  refine ⟨hmap, fun i hi p hp => ?_, fun n hn => ?_, by rw [← hPn]; exact hs, hlo, ?_⟩
  · have hlt : um+i*cat+p < um+dims f*cat := by nlinarith
    have : um+dims f*cat ≤ top := hum.2.1
    refine ⟨?_, by omega, by omega⟩
    have := hum.2.2 (i*cat+p) (by positivity) (by exact_mod_cast (by nlinarith : i*cat+p < dims f*cat))
    simpa [add_assoc] using this
  · rw [← m7_prod_split] at hn
    have h1 := hin.2
    refine ⟨?_, by omega, ?_⟩
    · have := hin.1 n (by positivity) (by exact_mod_cast hn)
      simpa using this
    · rcases hdis with h | h
      · right; rw [hPn] at h; omega
      · left; omega
  · intro o ho
    exact m7_hB mem a um cat m dims z f lim.word hArr hmap hW o ho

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
# H2 / Q3, marg `kpass` (M7): the nonzero branch (U scan and main)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Finset Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ} {F : ℕ}

/-- The postcondition of the spec. -/
def M7Post (live : Set ℤ) (mem : ℕ → ℤ) (dims : Fin F → ℕ) (z : (Fin F → ℕ) → ℤ) (f : Fin F)
    (m dp um cat a a' : ℕ) (μ' : ℕ → ℤ) (r' : Set ℤ) : Prop :=
  SameOn (fun y => (y < a' ∨ a'+∏ g, Function.update dims f m g ≤ y) ∧ (y < dp ∨ dp+F ≤ y)) mem μ' ∧
    live ⊆ r' ∧ Seg μ' dp (List.ofFn fun g => (Function.update dims f m g : ℤ)) ∧
    H2Q3SIn r' 0 (a'+∏ g, Function.update dims f m g) a' (∏ g, Function.update dims f m g) ∧
    H2Q3MArr (Function.update dims f m)
      (fun k => ∑ i ∈ Finset.range (dims f), (h2Q3MCnt mem um cat (k f) i : ℤ)*z (Function.update k f i))
      μ' a'

/-- From the pointwise facts of the output to the spec's postcondition. -/
theorem m7_post {live : Set ℤ} {mem μ' : ℕ → ℤ} {dims : Fin F → ℕ} {z : (Fin F → ℕ) → ℤ} {f : Fin F}
    {m dp um cat a a' : ℕ} {r' : Set ℤ} (hseg : Seg mem dp (List.ofFn fun f => (dims f : ℤ)))
    (hdpa : dp+F ≤ a') (hArr : H2Q3MArr dims z mem a)
    (hmap : ∀ i < dims f, ∀ p < cat, mem (um+i*cat+p) < m)
    (h1 : ∀ y, (y < a' ∨ a'+∏ g, Function.update dims f m g ≤ y) → y ≠ dp+f.val → μ' y = mem y)
    (h2 : μ' (dp+f.val) = m)
    (h3 : ∀ o < ∏ g, Function.update dims f m g, μ' (a'+o) =
      m7S mem a um cat (m7Lo dims f) (dims f) m (m7Lo dims f * dims f * m7Hi dims f) o)
    (h4 : live ⊆ r') (h5 : ∀ o < ∏ g, Function.update dims f m g, ((a'+o : ℕ) : ℤ) ∈ r') :
    M7Post live mem dims z f m dp um cat a a' μ' r' := by
  refine ⟨fun y ⟨hy1, hy2⟩ => h1 y hy1 (by omega), h4,
    m7_post_seg mem μ' dp a' m dims f hseg hdpa (fun y hy hne => h1 y (Or.inl hy) hne) h2,
    ⟨Nat.zero_le _, le_rfl, fun i hi hil => ?_⟩, m7_post_arr mem μ' a a' um cat m dims z f hArr hmap h3⟩
  have := h5 i.toNat (by omega)
  simpa [Int.toNat_of_nonneg hi] using this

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
# H2 / Q3, marg `kpass` (M7): the nonzero branch, assembled
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Finset Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ} {F : ℕ}

theorem m7_nz {σ : State} {mem : ℕ → ℤ} {live : Set ℤ} {dims : Fin F → ℕ} {z : (Fin F → ℕ) → ℤ}
    {f : Fin F} {m dp um cat a a' top : ℕ} (hS : Std lim) (hm : (m : ℤ) ≤ lim.word)
    (hseg : Seg mem dp (List.ofFn fun f => (dims f : ℤ))) (hdspan : oracleLightDenseSpan live dp F)
    (hum : H2Q3SIn live 0 top um (dims f*cat))
    (hmap : ∀ i < dims f, ∀ p < cat, mem (um+i*cat+p) < m) (hArr : H2Q3MArr dims z mem a)
    (hin : oracleLightDenseSpan live a (∏ f, dims f) ∧ a+∏ f, dims f ≤ lim.space) (htop : top ≤ a')
    (hs : a'+∏ g, Function.update dims f m g ≤ lim.space)
    (hdis : (a'+∏ g, Function.update dims f m g ≤ a ∨ a+∏ g, dims g ≤ a')) (hdpa : dp+F ≤ a')
    (hW : ∀ k ∈ h2Q3MBox (Function.update dims f m), ∑ i ∈ Finset.range (dims f),
      (h2Q3MCnt mem um cat (k f) i : ℤ)*|z (Function.update k f i)| ≤ lim.word)
    (hm1 : 1 ≤ m) (hpos : ∀ g : Fin F, g ≠ f → 1 ≤ dims g) (hmem : σ.mem = mem)
    (l0 : σ.loc 0 = F) (l1 : σ.loc 1 = dp) (l2 : σ.loc 2 = f.val) (l3 : σ.loc 3 = m)
    (l4 : σ.loc 4 = um) (l5 : σ.loc 5 = cat) (l6 : σ.loc 6 = a) (l7 : σ.loc 7 = a') :
    IEnds lim P d (h2q3m7U ;; h2q3m7Main) σ live
      (40*F+60 + (10+(20*(m7Lo dims f*m*m7Hi dims f)+10)+(m7Hi dims f*(dims f*(m7Lo dims f*(cat*160+20)+10+10)+10+10)+10)+10))
      (fun σ' r' => M7Post live mem dims z f m dp um cat a a' σ'.mem r') := by
  have hw := hS.const_le
  have hsw := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  have hctx := m7_ctx (lim := lim) (live := live) hm1 hpos hmap hArr hum hin htop hs hdis hW
  obtain ⟨hlo, hhi⟩ := m7_pos dims f hpos
  have hPn := m7_prod_upd dims f m
  have hpd := m7_prod_split dims f
  have hfF := f.2
  have hdf : m7Dn dims f.val = dims f := by simp [m7Dn, hfF]
  have hPle : m7Lo dims f * m * m7Hi dims f ≤ lim.space := by rw [← hPn]; omega
  have hlom : m7Lo dims f ≤ m7Lo dims f * m * m7Hi dims f := by
    have := Nat.mul_le_mul_right (m7Hi dims f) (Nat.mul_le_mul_left (m7Lo dims f) hm1)
    nlinarith
  have hhim : m7Hi dims f ≤ m7Lo dims f * m * m7Hi dims f := by
    have := Nat.mul_le_mul_right (m7Hi dims f) (Nat.mul_le_mul hlo hm1); simpa using this
  have hdm : ∀ g < F, σ.mem (dp+g) = ((m7Dn dims g : ℕ) : ℤ) := fun g hg => by
    rw [hmem, hseg g (by simpa using hg)]; simp [m7Dn, hg]
  have hsp : dp+F ≤ lim.space := by omega
  have hdl : ∀ j < F, ((dp+j : ℕ) : ℤ) ∈ live := fun j hj => by
    have := hdspan j (by positivity) (by exact_mod_cast hj); simpa using this
  refine IEnds.seq (40*F+60) (m7_U (m7Dn dims) hS l0 l1 l2 hsp hdl hfF hdm (fun g hg hne => ?_) ?_ ?_) ?_ (by omega)
  · have h1 := hpos ⟨g, hg⟩ (fun e => hne (by simpa using congrArg Fin.val e))
    simp only [m7Dn, hg, dif_pos]; omega
  · exact le_trans (by exact_mod_cast hlom) (cS _ hPle)
  · exact le_trans (by exact_mod_cast hhim) (cS _ hPle)
  rintro σ2 r2 ⟨hr, hm2, hloc, h12, h13, h14⟩
  subst hr
  have hmem2 : σ2.mem = mem := hm2.trans hmem
  have key := m7_main (P := P) (d := d) (σ := σ2) (r := r2) (F := F) (dp := dp) (f := f.val) (m := m) (um := um) (cat := cat)
    (a := a) (a' := a') (lo := m7Lo dims f) (hi := m7Hi dims f) (din := dims f) hS
    (by rw [hloc 1 (by omega) (by omega) (by omega) (by omega)]; exact l1)
    (by rw [hloc 2 (by omega) (by omega) (by omega) (by omega)]; exact l2)
    (by rw [hloc 3 (by omega) (by omega) (by omega) (by omega)]; exact l3)
    (by rw [hloc 4 (by omega) (by omega) (by omega) (by omega)]; exact l4)
    (by rw [hloc 5 (by omega) (by omega) (by omega) (by omega)]; exact l5)
    (by rw [hloc 6 (by omega) (by omega) (by omega) (by omega)]; exact l6)
    (by rw [hloc 7 (by omega) (by omega) (by omega) (by omega)]; exact l7)
    (by simpa [m7Lo] using h12) (by simpa [m7Hi] using h13) (by simpa [hdf] using h14)
    hfF hdpa hm1 hm hlo hhi (by rw [← hPn]; exact hs)
    (fun h => by
      have : cat ≤ dims f*cat := Nat.le_mul_of_pos_left _ h
      have := hum.2.1; exact cS _ (by omega))
    (by have := Nat.mul_le_mul (Nat.mul_le_mul hlo (le_refl (dims f))) hhi; simpa using this) (by rw [← hpd]; have := hin.2; omega)
    (by rw [hmem2]; exact hctx.hmap) hctx.hUm hctx.hIn
    (by rw [hmem2]; exact hctx.hB)
  rw [hmem2] at key
  refine key.mono (by omega) ?_
  rintro σ' r' ⟨h1, h2, h3, h4, h5⟩
  rw [← hPn] at h1 h3 h5
  have h4 : r2 ⊆ r' := h4
  exact m7_post hseg hdpa hArr hmap h1 h2 h3 h4 h5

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
# H2 / Q3, marg `kpass` (M7): the flag scan and the zero fill
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Finset Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem m7_Z {σ : State} {r : Set ℤ} {F dp f m : ℕ} (hS : Std lim)
    (l0 : σ.loc 0 = F) (l1 : σ.loc 1 = dp) (l2 : σ.loc 2 = f) (l3 : σ.loc 3 = m)
    (hsp : dp+F ≤ lim.space) (hl : ∀ j < F, ((dp+j : ℕ) : ℤ) ∈ r) (hf : f < F)
    (hm : (m : ℤ) ≤ lim.word) :
    IEnds lim P d h2q3m7Z σ r (40*F+60) fun σ' r' =>
      (∀ x, x ≠ 15 → x ≠ 17 → σ'.loc x = σ.loc x) ∧ σ'.mem = σ.mem ∧ r' = r ∧
      σ'.loc 17 = if (m = 0 ∨ ∃ g < F, g ≠ f ∧ σ.mem (dp+g) = 0) then 1 else 0 := by
  have hw := hS.const_le
  have hsw := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  unfold h2q3m7Z
  have hFw : (F : ℤ) ≤ lim.word := cS _ (by omega)
  refine IEnds.seq 10 (Q₁ := fun σ' r' => r' = r ∧ σ'.mem = σ.mem ∧
      (∀ x, x ≠ 17 → σ'.loc x = σ.loc x) ∧ σ'.loc 17 = if m = 0 then 1 else 0)
    (IEnds.ite (c := v 3 =' k 0) (by m5s [l3, hm]) (by m5s [l3, hm])
    (fun hc => ?_) (fun hc => ?_) (by simp [Cond.cost, Expr.cost])) ?_ (by omega)
  · refine IEnds.set (by m5s [hw]) (by m5s [hw]) (by simp [Expr.cost, Cond.cost]) ?_
    have : m = 0 := by simpa [Cond.Holds, Expr.val, l3] using hc
    refine ⟨rfl, rfl, fun x hx => ?_, ?_⟩
    · simp [Function.update_apply, hx]
    · simp [this, Function.update_apply, Expr.val]
  · refine IEnds.set (by m5s [hw]) (by m5s [hw]) (by simp [Expr.cost, Cond.cost]) ?_
    have : m ≠ 0 := by intro h; apply hc; simp [Cond.Holds, Expr.val, l3, h]
    refine ⟨rfl, rfl, fun x hx => ?_, ?_⟩
    · simp [Function.update_apply, hx]
    · simp [this, Function.update_apply, Expr.val]
  rintro σ0 r0 ⟨rfl, hm0, hl0, h17⟩
  have k0 : ∀ x, x ≠ 17 → σ0.loc x = σ.loc x := hl0
  refine (IEnds.for (σ := σ0) (r := r0) (i := 15) (hi := v 0) (body := .ite (v 15 =' v 2) .skip
      (.ite (M (v 1 +' v 15) =' k 0) (.set 17 (k 1)) .skip)) (T := 40*F+60-10)
    (fun j σ1 r1 => r1 = r0 ∧ σ1.mem = σ.mem ∧ (∀ x, x ≠ 15 → x ≠ 17 → σ1.loc x = σ.loc x) ∧
      σ1.loc 17 = if (m = 0 ∨ ∃ g < j, g ≠ f ∧ σ.mem (dp+g) = 0) then 1 else 0) F 30 ?_ ?_ ?_ ?_
    hFw ?_)
  · refine ⟨rfl, hm0, fun x h15 h17' => ?_, ?_⟩
    · simp [Function.update_apply, h15, h17', k0]
    · simp [Function.update_apply, h17]
  · rintro j σ1 r1 hj hl15 ⟨hr1, hm1, hloc, h171⟩
    have e1 : σ1.loc 1 = dp := by rw [hloc 1 (by omega) (by omega)]; exact l1
    have e2 : σ1.loc 2 = f := by rw [hloc 2 (by omega) (by omega)]; exact l2
    have hjw : (j : ℤ) ≤ lim.word := cS _ (by omega)
    have hdw : ((dp + j : ℕ) : ℤ) ≤ lim.word := cS _ (by omega)
    have hds : ((dp+j : ℕ) : ℤ) < lim.space := by exact_mod_cast (by omega : dp + j < lim.space)
    have hlj' : (dp : ℤ)+j ∈ r1 := by rw [hr1]; exact_mod_cast hl j hj
    have hds' : (dp : ℤ)+j < lim.space := by push_cast at hds; exact hds
    have hdw' : (dp : ℤ)+j ≤ lim.word := by push_cast at hdw; exact hdw
    have hdp : (0:ℤ) ≤ dp+j := by positivity
    have hlj : ((dp + j : ℕ) : ℤ) ∈ r1 := by rw [hr1]; exact hl j hj
    have hfin : ∀ b : Prop, ∀ [Decidable b], ∀ σ2 : State, (σ2.loc 15 = j) →
        (∀ x, x ≠ 15 → x ≠ 17 → σ2.loc x = σ.loc x) → σ2.mem = σ.mem →
        σ2.loc 17 = (if (m = 0 ∨ ∃ g < j, g ≠ f ∧ σ.mem (dp+g) = 0) ∨ b then 1 else 0) →
        (b ↔ (j ≠ f ∧ σ.mem (dp+j) = 0)) →
        σ2.loc 15 = j ∧ (r1 = r0 ∧ { σ2 with loc := Function.update σ2.loc 15 ((j : ℤ)+1) }.mem = σ.mem ∧
          (∀ x, x ≠ 15 → x ≠ 17 → { σ2 with loc := Function.update σ2.loc 15 ((j : ℤ)+1) }.loc x = σ.loc x) ∧
          { σ2 with loc := Function.update σ2.loc 15 ((j : ℤ)+1) }.loc 17 =
            if (m = 0 ∨ ∃ g < j+1, g ≠ f ∧ σ.mem (dp+g) = 0) then 1 else 0) := by
      intro b _ σ2 h15 hl2 hm2 h172 hb
      refine ⟨h15, hr1, hm2, fun x h15' h17' => ?_, ?_⟩
      · simp [Function.update_apply, h15', hl2 x h15' h17']
      · simp only [Function.update_apply]
        rw [if_neg (by omega), h172]
        refine if_congr ?_ rfl rfl
        constructor
        · rintro ((h | ⟨g, hg, h⟩) | h)
          · exact Or.inl h
          · exact Or.inr ⟨g, by omega, h⟩
          · exact Or.inr ⟨j, by omega, hb.1 h⟩
        · rintro (h | ⟨g, hg, h⟩)
          · exact Or.inl (Or.inl h)
          · rcases Nat.lt_succ_iff_lt_or_eq.1 hg with hg | hg
            · exact Or.inl (Or.inr ⟨g, hg, h⟩)
            · subst hg; exact Or.inr (hb.2 h)
    refine IEnds.ite (by m5s [e2, hl15, hjw]) (by m5s [e2, hl15, hjw]) (fun hc => ?_) (fun hc => ?_)
      (by simp [Cond.cost, Expr.cost])
    · have hjf : j = f := by simpa [Cond.Holds, Expr.val, e2, hl15] using hc
      refine IEnds.skip (hfin False σ1 hl15 hloc hm1 (by simpa using h171) ?_)
      simp [hjf]
    · have hjf : j ≠ f := by intro h; apply hc; simp [Cond.Holds, Expr.val, e2, hl15, h]
      refine IEnds.ite (by m5s [e1, hl15, hdw, hjw, e2, hds, hdw', hds', hdp, hlj']) ?_ (fun hc2 => ?_) (fun hc2 => ?_)
        (by simp [Cond.cost, Expr.cost])
      · m5s [e1, hl15, hlj, hm1]
      · have h0 : σ1.mem (dp+j) = 0 := by
          simpa [Cond.Holds, Expr.val, e1, hl15, hm1] using hc2
        refine IEnds.set (by m5s [hw]) (by m5s [hw]) (by simp [Expr.cost, Cond.cost]) ?_
        refine hfin True _ (by simpa [Function.update_apply] using hl15)
          (fun x h15 h17 => by simp [Function.update_apply, h17, hloc x h15 h17]) hm1
          (by simp [Function.update_apply, Expr.val]) ?_
        simp [hjf, ← hm1, h0]
      · have h0 : σ1.mem (dp+j) ≠ 0 := by
          intro h; apply hc2; simpa [Cond.Holds, Expr.val, e1, hl15, hm1] using h
        refine IEnds.skip (hfin False σ1 hl15 hloc hm1 (by simpa using h171) ?_)
        simp [hjf, ← hm1, h0]
  · rintro σ1 r1 hl15 ⟨hr1, hm1, hloc, h171⟩
    exact ⟨hloc, hm1, hr1, h171⟩
  · rintro j σ1 r1 hj hl15 ⟨hr1, hm1, hloc, h171⟩
    have e0 : σ1.loc 0 = F := by rw [hloc 0 (by omega) (by omega)]; exact l0
    refine ⟨by m5s [e0, hFw], by simp [Expr.val, e0], reads_reg (by simp [oracleNativeRegisterExpr])⟩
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
# H2 / Q3, marg `kron` (M8): the partial Kronecker products
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Finset

section

variable {F : ℕ} (din dout : Fin F → ℕ)

theorem m8_dims_insert {S : Finset (Fin F)} {f : Fin F} (hf : f ∉ S) :
    h2Q3MDims din dout (insert f S) = Function.update (h2Q3MDims din dout S) f (dout f) := by
  funext g
  by_cases h : g = f
  · subst h; simp [h2Q3MDims]
  · simp [h2Q3MDims, h, Function.update_of_ne h]

theorem m8_Kr_empty (A : Fin F → ℕ → ℕ → ℕ) (x : (Fin F → ℕ) → ℤ) {k : Fin F → ℕ}
    (hk : k ∈ h2Q3MBox din) : h2Q3MKr din A ∅ x k = x k := by
  unfold h2Q3MKr
  rw [Finset.sum_eq_single k]
  · simp
  · intro i hi hne
    rw [if_neg]; intro h; apply hne; funext g; exact h g (by simp)
  · intro h; exact absurd hk h

theorem m8_Kr_step (A : Fin F → ℕ → ℕ → ℕ) (x : (Fin F → ℕ) → ℤ) {S : Finset (Fin F)}
    {f : Fin F} (hf : f ∉ S) (k : Fin F → ℕ) :
    h2Q3MKr din A (insert f S) x k =
      ∑ i ∈ range (din f), (A f (k f) i : ℤ) * h2Q3MKr din A S x (Function.update k f i) := by
  unfold h2Q3MKr
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i' hi' => ?_
  have hlt : i' f < din f := by
    have := Fintype.mem_piFinset.mp hi' f; simpa using this
  rw [Finset.sum_eq_single (i' f)]
  · by_cases hc : ∀ g ∉ insert f S, i' g = k g
    · have h2 : ∀ g ∉ S, i' g = Function.update k f (i' f) g := by
        intro g hg
        by_cases h : g = f
        · subst h; simp
        · rw [Function.update_of_ne h]; exact hc g (by simp [h, hg])
      rw [if_pos hc, if_pos h2, Finset.prod_insert hf]
      have : ∀ g ∈ S, A g (Function.update k f (i' f) g) (i' g) = A g (k g) (i' g) := by
        intro g hg
        rw [Function.update_of_ne (by rintro rfl; exact hf hg)]
      have e : ∏ g ∈ S, ((A g (Function.update k f (i' f) g) (i' g) : ℕ) : ℤ) =
          ∏ g ∈ S, ((A g (k g) (i' g) : ℕ) : ℤ) :=
        Finset.prod_congr rfl (fun g hg => by rw [this g hg])
      push_cast; rw [e]; ring
    · rw [if_neg hc, if_neg]; · simp
      intro h2; apply hc; intro g hg
      have hgf : g ≠ f := fun h => hg (by simp [h])
      have := h2 g (fun h => hg (by simp [h]))
      rwa [Function.update_of_ne hgf] at this
  · intro i _ hne
    rw [if_neg]; · simp
    intro h2; apply hne
    have := h2 f hf; simpa using this.symm
  · intro h; exact absurd (Finset.mem_range.mpr hlt) h

theorem m8_Kr_abs_le (A : Fin F → ℕ → ℕ → ℕ) (hA : ∀ f j, ∀ i < din f, A f j i ≤ 1) (x : (Fin F → ℕ) → ℤ)
    (S : Finset (Fin F)) (k : Fin F → ℕ) :
    |h2Q3MKr din A S x k| ≤
      ∑ i ∈ h2Q3MBox din, if ∀ f ∉ S, i f = k f then |x i| else 0 := by
  unfold h2Q3MKr
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have hlt : ∀ g, i g < din g := fun g => by
    have := Fintype.mem_piFinset.mp hi g; simpa using this
  by_cases h : ∀ f ∉ S, i f = k f
  · simp only [if_pos h, abs_mul]
    have h1 : |∏ f ∈ S, (A f (k f) (i f) : ℤ)| ≤ 1 := by
      rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ => by positivity)]
      exact Finset.prod_le_one (fun _ _ => by positivity) fun g _ => by exact_mod_cast hA _ _ _ (hlt g)
    calc _ ≤ 1 * |x i| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ = _ := one_mul _
  · simp [h]

/-- The word bound `kpass` asks for. -/
theorem m8_wordbd (A : Fin F → ℕ → ℕ → ℕ) (hA : ∀ f j, ∀ i < din f, A f j i ≤ 1) (x : (Fin F → ℕ) → ℤ)
    {S : Finset (Fin F)} {f : Fin F} (hf : f ∉ S) (k : Fin F → ℕ) :
    ∑ i ∈ range (din f), (A f (k f) i : ℤ) * |h2Q3MKr din A S x (Function.update k f i)| ≤
      ∑ i ∈ h2Q3MBox din, |x i| := by
  have h1 : ∀ i ∈ range (din f), (A f (k f) i : ℤ) * |h2Q3MKr din A S x (Function.update k f i)| ≤
      ∑ i' ∈ h2Q3MBox din, if i' f = i then |x i'| else 0 := by
    intro i hi
    have hA1 : (A f (k f) i : ℤ) ≤ 1 := by exact_mod_cast hA _ _ _ (Finset.mem_range.mp hi)
    refine le_trans (mul_le_of_le_one_left (abs_nonneg _) hA1) ?_
    refine (m8_Kr_abs_le din A hA x S _).trans (Finset.sum_le_sum fun i' _ => ?_)
    by_cases h : ∀ g ∉ S, i' g = Function.update k f i g
    · rw [if_pos h, if_pos]; have := h f hf; simpa using this
    · rw [if_neg h]; split_ifs <;> simp
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i' hi' => ?_
  have hlt : i' f < din f := by
    have := Fintype.mem_piFinset.mp hi' f; simpa using this
  rw [Finset.sum_ite_eq]; simp [hlt]

end

end Frontier
end APSPResearch

end
