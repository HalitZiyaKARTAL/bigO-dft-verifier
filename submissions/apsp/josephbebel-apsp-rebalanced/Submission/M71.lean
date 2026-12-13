import Submission.M4
import Submission.M41
import Submission.M6
import Submission.M65
import Submission.M69
import Submission.M70
import Submission.M74

set_option autoImplicit true
set_option maxHeartbeats 800000

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / C5Q_stage (part c2): operand staging from format E2

`frontierH2Q2_stage_done`: the generic staging library. The main procedure loads the E2 record,
zero-fills the region `[lo,hi)`, copies the spec table to `fr+9`, writes the format C record at
`fr` and stages every job (`job_spec`).
-/

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.multiGoal false

namespace APSPResearch
namespace Frontier
namespace H2QS

open Light

/-- Arguments `[a₀,r,fr]`. Locals: 3 `src`, 4 `total`, 5 raw `hi`, 6 `spc`, 7 Light `lo`,
8 loop, 9 `w`, 10 `base`, 11 `stage`, 12 `width`, 13 scratch, 14 `org`, 15 raw `lo`,
16 Light `hi`. -/
def mainBody (pj : ℕ) : Stmt :=
  .set 3 (M (v 1 +' k 1)) ;; .set 4 (M (v 1 +' k 3)) ;; .set 5 (M (v 1 +' k 5)) ;;
  .set 6 (M (v 1 +' k 8)) ;; .set 9 (M (v 1 +' k 2)) ;; .set 10 (M (v 1 +' k 4)) ;;
  .set 11 (M (v 1 +' k 6)) ;; .set 12 (M (v 1 +' k 7)) ;; .set 14 (M (v 1 +' k 9)) ;;
  .set 7 ((v 2 +' k 9) +' (k 20 *' v 4)) ;;
  .set 15 (v 7 -' v 14) ;; .set 16 (v 14 +' v 5) ;;
  Stmt.for 8 (v 16 -' v 7) (.store (v 7 +' v 8) (k 0)) ;;
  Stmt.for 8 (k 20 *' v 4) (.store ((v 2 +' k 9) +' v 8) (M (v 6 +' v 8))) ;;
  .store (v 2) (v 7) ;; .store (v 2 +' k 1) (v 9) ;; .store (v 2 +' k 2) (v 4) ;;
  .store (v 2 +' k 3) (v 10) ;; .store (v 2 +' k 4) (v 2 +' k 9) ;; .store (v 2 +' k 5) (v 15) ;;
  .store (v 2 +' k 6) (v 5) ;; .store (v 2 +' k 7) (v 11) ;; .store (v 2 +' k 8) (v 12) ;;
  Stmt.for 8 (v 4) (.call pj [v 3 +' (k 4 *' v 8), (v 2 +' k 9) +' (k 20 *' v 8), v 14] 13) ;;
  .set 0 (v 2)

/-- The library: main, job, pack, lvl, blk. -/
def stageLib (base : ℕ) : Program :=
  [mainBody (base+1), jobBody (base+2), packBody (base+3), lvlBody (base+4), blkBody]

/-- Light data cells of the first `n` jobs. -/
def h2qsU (T : H2QTiles) (o n : ℕ) : Set ℕ :=
  {z | ∃ i < n, z ∈ h2qsLight o (h2QDataCells (T.jobs i))}

theorem ovl_U (T : H2QTiles) (o n : ℕ) (g μ : ℕ → ℤ) :
    ovl (h2qsLight o (h2QDataCells (T.jobs n))) g (ovl (h2qsU T o n) g μ) =
      ovl (h2qsU T o (n+1)) g μ := by
  funext z
  by_cases h : z ∈ h2qsLight o (h2QDataCells (T.jobs n))
  · rw [ovl_mem h, ovl_mem (show z ∈ h2qsU T o (n+1) from ⟨n, by omega, h⟩)]
  · rw [ovl_not h]
    by_cases h' : z ∈ h2qsU T o n
    · obtain ⟨i, hi, hz⟩ := h'
      rw [ovl_mem (show z ∈ h2qsU T o n from ⟨i, hi, hz⟩),
        ovl_mem (show z ∈ h2qsU T o (n+1) from ⟨i, by omega, hz⟩)]
    · rw [ovl_not h', ovl_not]
      rintro ⟨i, hi, hz⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact h' ⟨i, hi, hz⟩
      · exact h hz

theorem h2qs_specLen {w : ℕ} (J : SelectorTileScheduledJob w) (row act : ℕ) :
    (h2QSpecWords J row act).length = 20 := by
  simp [h2QSpecWords, SelectorTileScheduledJob.dispatchRowArgs]

theorem h2qs_dense_lt {a b n : ℕ} (u : Fin n → Fin a) (c : Fin n → Fin b) :
    h2QDenseIndex u c < (a*b)^n := by
  unfold h2QDenseIndex
  have e1 := (finFunctionFinEquiv u).2
  have e2 := (finFunctionFinEquiv c).2
  rw [mul_pow]
  calc (finFunctionFinEquiv u : ℕ)*b^n+(finFunctionFinEquiv c : ℕ)
      < (finFunctionFinEquiv u : ℕ)*b^n+b^n := by omega
    _ = ((finFunctionFinEquiv u : ℕ)+1)*b^n := by ring
    _ ≤ a^n*b^n := Nat.mul_le_mul_right _ e1

/-- Per-job clock of the staging loop. -/
def h2qsJobTime (T : H2QTiles) (j : ℕ) : ℕ :=
  1000*(((T.jobs j).p.rows*(T.jobs j).p.inner)^(T.jobs j).p.depth+
    ((T.jobs j).p.inner*(T.jobs j).p.cols)^(T.jobs j).p.depth+(T.jobs j).b.count+1)

theorem main_jobs {lim : Limits} {P : Program} {d pj pp pl pb : ℕ}
    (hj : P[pj]? = some (jobBody pp)) (hp : P[pp]? = some (packBody pl))
    (hl : P[pl]? = some (lvlBody pb)) (hb : P[pb]? = some blkBody)
    (T : H2QTiles) (src fr o LL hi : ℕ) (aPtr bPtr reqPtr offPtr : ℕ → ℕ)
    (L : ℕ → ℤ) (hL2 : L 2 = fr) (hL3 : L 3 = src) (hL4 : L 4 = T.total) (hL14 : L 14 = o)
    (μ g : ℕ → ℤ) (r : Set ℤ)
    (hlo : LL = fr+9+20*T.total)
    (hspec : ∀ j < T.total, Seg μ (fr+9+20*j) (h2QSpecWords (T.jobs j) (T.base+11*j) (T.action j)))
    (hspecL : ∀ i < 20*T.total, ((fr+9+i : ℕ) : ℤ) ∈ r)
    (hsrc : ∀ j < T.total, Seg μ (src+4*j) [(aPtr j : ℤ),(bPtr j : ℤ),(reqPtr j : ℤ),(offPtr j : ℤ)])
    (hsrcL : ∀ i < 4*T.total, ((src+i : ℕ) : ℤ) ∈ r) (hsrcLo : src+4*T.total ≤ fr)
    (hLI : ∀ j < T.total, (T.jobs j).p.leftInput = (T.jobs j).p.metadata.start+51)
    (hdense : ∀ j < T.total, let J := T.jobs j
      (∀ (u : Fin J.p.depth → Fin J.p.rows) (c : Fin J.p.depth → Fin J.p.inner),
        μ (aPtr j+h2QDenseIndex u c) = J.A u c) ∧
      (∀ (c : Fin J.p.depth → Fin J.p.inner) (v : Fin J.p.depth → Fin J.p.cols),
        μ (bPtr j+h2QDenseIndex c v) = J.B c v) ∧
      (∀ i < J.b.count, μ (reqPtr j+i) = J.request i ∧ μ (offPtr j+i) = J.offset i) ∧
      aPtr j+(J.p.rows*J.p.inner)^J.p.depth ≤ fr ∧ bPtr j+(J.p.inner*J.p.cols)^J.p.depth ≤ fr ∧
      reqPtr j+J.b.count ≤ fr ∧ offPtr j+J.b.count ≤ fr ∧
      (∀ i < (J.p.rows*J.p.inner)^J.p.depth, ((aPtr j+i : ℕ) : ℤ) ∈ r) ∧
      (∀ i < (J.p.inner*J.p.cols)^J.p.depth, ((bPtr j+i : ℕ) : ℤ) ∈ r) ∧
      (∀ i < J.b.count, ((reqPtr j+i : ℕ) : ℤ) ∈ r) ∧ (∀ i < J.b.count, ((offPtr j+i : ℕ) : ℤ) ∈ r))
    (hcells : ∀ j < T.total, ∀ z ∈ h2QDataCells (T.jobs j), LL ≤ o+z ∧ o+z < hi)
    (hregion : ∀ z : ℕ, LL ≤ z → z < hi → (z : ℤ) ∈ r)
    (hready : ∀ j < T.total, H2QDataReady (T.jobs j) (fun a => g (o+a)))
    (hhi : hi ≤ lim.space) (hw : (lim.space : ℤ) ≤ lim.word) (h128 : 128 ≤ LL)
    (hlohi : LL ≤ hi) (hwide : (2 : ℤ)^(T.w-1) ≤ lim.word) (hd : d+3 < lim.depth) :
    IEnds lim P d (Stmt.for 8 (v 4) (.call pj [v 3 +' (k 4 *' v 8), (v 2 +' k 9) +' (k 20 *' v 8), v 14] 13))
      ⟨L, μ⟩ r (∑ j ∈ Finset.range T.total, (h2qsJobTime T j+30)+10)
      (fun σ' r' => σ'.loc 2 = fr ∧ σ'.mem = ovl (h2qsU T o T.total) g μ ∧ r ⊆ r') := by
  have hspace : ∀ n : ℕ, n < hi → |(n : ℤ)| ≤ lim.word := fun n hn => by
    rw [abs_of_nonneg (by positivity)]
    have : (n : ℤ) < lim.space := by exact_mod_cast (by omega : n < lim.space)
    omega
  have hUlo : ∀ n, n ≤ T.total → ∀ z ∈ h2qsU T o n, LL ≤ z := by
    rintro n hn z ⟨i, hi, y, hy, rfl⟩
    exact (hcells i (by omega) y hy).1
  have htw : (T.total : ℤ) ≤ lim.word := by
    have := hspace T.total (by omega); rw [abs_of_nonneg (by positivity)] at this; exact this
  let I : ℕ → State → Set ℤ → Prop := fun j σ r' =>
    σ.loc 2 = fr ∧ σ.loc 3 = src ∧ σ.loc 4 = T.total ∧ σ.loc 14 = o ∧
      σ.mem = ovl (h2qsU T o j) g μ ∧ r ⊆ r'
  refine IEnds.forSum (i := 8) (hi := v 4) I T.total (fun j => h2qsJobTime T j+20) ?_ ?_ ?_ ?_ htw ?_
  · refine ⟨?_, ?_, ?_, ?_, ?_, le_rfl⟩
    · simp [Function.update_of_ne, hL2]
    · simp [Function.update_of_ne, hL3]
    · simp [Function.update_of_ne, hL4]
    · simp [Function.update_of_ne, hL14]
    · funext z; simp [ovl, h2qsU]
  · rintro j σ r' hj' h8 ⟨h2, h3, h4, h14, hm, hr⟩
    obtain ⟨σl, σm⟩ := σ
    simp only at h2 h3 h4 h14 h8 hm
    subst hm
    obtain ⟨hA, hB, hRO, haLo, hbLo, hqLo, hoLo, haL, hbL, hqL, hoL⟩ := hdense j hj'
    have hjs := job_spec hj hp hl hb (T.jobs j) (T.base+11*j) (T.action j) (src+4*j) (fr+9+20*j) o
      (aPtr j) (bPtr j) (reqPtr j) (offPtr j) LL hi (ovl (h2qsU T o j) g μ) g r'
      (fun i hi' => by
        rw [ovl_not (fun h => by have := hUlo j hj'.le _ h; rw [h2qs_specLen] at hi'; omega)]
        exact hspec j hj' i hi')
      (fun i hi' => hr (by have := hspecL (20*j+i) (by omega); rwa [← add_assoc] at this))
      (fun i hi' => by
        rw [ovl_not (fun h => by have := hUlo j hj'.le _ h; simp only [List.length_cons, List.length_nil] at hi'; omega)]
        exact hsrc j hj' i hi')
      (fun i hi' => hr (by have := hsrcL (4*j+i) (by omega); rwa [← add_assoc] at this))
      (by omega) (by omega) (hLI j hj')
      (fun u c => by
        rw [ovl_not (fun h => by
          have h1 := hUlo j hj'.le _ h
          have h2 := h2qsOff_lt (X := (T.jobs j).p.rows) (Y := (T.jobs j).p.inner)
            (D := (T.jobs j).p.depth) (i := 0)
          have : h2QDenseIndex u c < ((T.jobs j).p.rows*(T.jobs j).p.inner)^(T.jobs j).p.depth :=
            h2qs_dense_lt _ _
          omega)]
        exact hA u c)
      (fun c v => by
        rw [ovl_not (fun h => by
          have h1 := hUlo j hj'.le _ h
          have : h2QDenseIndex c v < ((T.jobs j).p.inner*(T.jobs j).p.cols)^(T.jobs j).p.depth :=
            h2qs_dense_lt _ _
          omega)]
        exact hB c v)
      (fun i hi' => by
        rw [ovl_not (fun h => by have := hUlo j hj'.le _ h; omega),
          ovl_not (fun h => by have := hUlo j hj'.le _ h; omega)]
        exact hRO i hi')
      (by omega) (by omega) (by omega) (by omega)
      (fun i hi' => hr (haL i hi')) (fun i hi' => hr (hbL i hi'))
      (fun i hi' => hr (hqL i hi')) (fun i hi' => hr (hoL i hi'))
      (hcells j hj') (fun z h1 h2 => hr (hregion z h1 h2)) (hready j hj')
      hhi hw hwide (by omega)
    have h4w : ((4 : ℕ) : ℤ) ≤ lim.word := (le_abs_self _).trans (hspace 4 (by omega))
    have h20w : ((20 : ℕ) : ℤ) ≤ lim.word := (le_abs_self _).trans (hspace 20 (by omega))
    have h9w : ((9 : ℕ) : ℤ) ≤ lim.word := (le_abs_self _).trans (hspace 9 (by omega))
    have e1 : (k 4 *' v 8).Gives lim ⟨σl, ovl (h2qsU T o j) g μ⟩ ((4*j : ℕ) : ℤ) :=
      gnat (gmul (gk h4w) (gv 8) (by
        show |((4 : ℕ) : ℤ)*σl 8| ≤ lim.word
        rw [h8]; exact_mod_cast hspace (4*j) (by omega)))
        (by show ((4 : ℕ) : ℤ)*σl 8 = _; rw [h8]; push_cast; ring)
    have e2 : (v 3 +' (k 4 *' v 8)).Gives lim ⟨σl, ovl (h2qsU T o j) g μ⟩ ((src+4*j : ℕ) : ℤ) :=
      gnat (gadd (gv 3) e1 (by
        show |σl 3+((4*j : ℕ) : ℤ)| ≤ lim.word
        rw [h3]; exact_mod_cast hspace (src+4*j) (by omega)))
        (by show σl 3+((4*j : ℕ) : ℤ) = _; rw [h3]; push_cast; ring)
    have e3 : (v 2 +' k 9).Gives lim ⟨σl, ovl (h2qsU T o j) g μ⟩ ((fr+9 : ℕ) : ℤ) :=
      gnat (gadd (gv 2) (gk h9w) (by
        show |σl 2+((9 : ℕ) : ℤ)| ≤ lim.word
        rw [h2]; exact_mod_cast hspace (fr+9) (by omega)))
        (by show σl 2+((9 : ℕ) : ℤ) = _; rw [h2]; push_cast; ring)
    have e4 : (k 20 *' v 8).Gives lim ⟨σl, ovl (h2qsU T o j) g μ⟩ ((20*j : ℕ) : ℤ) :=
      gnat (gmul (gk h20w) (gv 8) (by
        show |((20 : ℕ) : ℤ)*σl 8| ≤ lim.word
        rw [h8]; exact_mod_cast hspace (20*j) (by omega)))
        (by show ((20 : ℕ) : ℤ)*σl 8 = _; rw [h8]; push_cast; ring)
    have e5 : ((v 2 +' k 9) +' (k 20 *' v 8)).Gives lim ⟨σl, ovl (h2qsU T o j) g μ⟩
        ((fr+9+20*j : ℕ) : ℤ) :=
      gnat (gadd e3 e4 (by exact_mod_cast hspace (fr+9+20*j) (by omega))) (by push_cast; ring)
    have ha := gargs (σ := ⟨σl, ovl (h2qsU T o j) g μ⟩) (lim := lim)
      (args := [v 3 +' (k 4 *' v 8), (v 2 +' k 9) +' (k 20 *' v 8), v 14])
      (vals := [((src+4*j : ℕ) : ℤ), ((fr+9+20*j : ℕ) : ℤ), ((o : ℕ) : ℤ)])
      (.cons e2 (.cons e5 (.cons (gnat (gv 14) h14) .nil)))
    refine IEnds.call (x := 13) hjs ha.1 ha.2 (rargs (by decide)) (by omega) ?_ ?_
    · simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2qsJobTime]; omega
    · rintro ret μ' r'' ⟨rfl, hr''⟩
      refine ⟨by simp [Function.update_of_ne, h8], ?_, ?_, ?_, ?_, ovl_U T o j g μ, hr.trans hr''⟩ <;>
        simp [Function.update_of_ne, h2, h3, h4, h14]
  · rintro σ r' - ⟨h2, -, -, -, hm, hr⟩
    exact ⟨h2, hm, hr⟩
  · rintro j σ r' - - ⟨-, -, h4, -, -, -⟩
    exact ⟨trivial, h4, trivial⟩
  · have : ∀ j ∈ Finset.range T.total, (v 4).cost+(h2qsJobTime T j+20)+7 ≤ h2qsJobTime T j+30 :=
      fun j _ => by simp only [Expr.cost]; omega
    have := Finset.sum_le_sum this
    simp only [Expr.cost] at this ⊢
    omega

/-- Zero-fill of `[lo,hi)`. -/
def fillMem (μ : ℕ → ℤ) (lo hi : ℕ) : ℕ → ℤ := fun z => if lo ≤ z ∧ z < hi then 0 else μ z

/-- Copy of `n` words from `src` to `dst`. -/
def copyMem (μ : ℕ → ℤ) (dst src n : ℕ) : ℕ → ℤ :=
  fun z => if dst ≤ z ∧ z < dst+n then μ (src+(z-dst)) else μ z

theorem main_fill {lim : Limits} {P : Program} {d : ℕ} (L : ℕ → ℤ) (lo hi : ℕ)
    (hL5 : L 16 = hi) (hL7 : L 7 = lo) (μ : ℕ → ℤ) (r : Set ℤ) (hlohi : lo ≤ hi)
    (hhi : hi ≤ lim.space) (hw : (lim.space : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for 8 (v 16 -' v 7) (.store (v 7 +' v 8) (k 0))) ⟨L, μ⟩ r
      (20*(hi-lo)+20)
      (fun σ' r' => σ' = ⟨Function.update L 8 (hi-lo : ℕ), fillMem μ lo hi⟩ ∧ r ⊆ r' ∧
        ∀ z : ℕ, lo ≤ z → z < hi → (z : ℤ) ∈ r') := by
  have hspace : ∀ n : ℕ, n ≤ lim.space → |(n : ℤ)| ≤ lim.word := fun n hn => by
    rw [abs_of_nonneg (by positivity)]
    have : (n : ℤ) ≤ lim.space := by exact_mod_cast hn
    omega
  let I : ℕ → State → Set ℤ → Prop := fun t σ r' =>
    σ = ⟨Function.update L 8 t, fillMem μ lo (lo+t)⟩ ∧ r ⊆ r' ∧
      ∀ z : ℕ, lo ≤ z → z < lo+t → (z : ℤ) ∈ r'
  have h8 : ∀ x, (8 : ℕ) ≠ x → x ≠ 8 := fun x h => Ne.symm h
  refine IEnds.for (i := 8) (hi := v 16 -' v 7) I (hi-lo) 6 ?_ ?_ ?_ ?_
    (hspace _ (by omega) |>.trans' (le_abs_self _)) (by simp only [Expr.cost]; omega)
  · refine ⟨?_, le_rfl, fun z h1 h2 => by omega⟩
    congr 1
    funext z; simp [fillMem]
  · rintro t σ r' ht - ⟨rfl, hr, hz⟩
    refine IEnds.storeG (lo+t) 0 (gnat (gadd (gv 7) (gv 8) ?_) ?_) (gk (by
        have := hspace 0 (by omega); simpa using this)) (by omega) (rop (rv _) (rv _)) (rk _)
      (by simp only [Expr.cost]; omega) ⟨by simp, ?_, ?_, ?_⟩
    · simp only [Function.update_of_ne (show (7 : ℕ) ≠ 8 by decide), hL7, Function.update_self]
      exact_mod_cast hspace (lo+t) (by omega)
    · simp only [Function.update_of_ne (show (7 : ℕ) ≠ 8 by decide), hL7, Function.update_self]
      push_cast; ring
    · simp only [Function.update_idem]
      congr 1
      funext z
      simp only [Function.update_apply, fillMem]
      split_ifs <;> first | rfl | omega
    · exact hr.trans (Set.subset_insert _ _)
    · intro z h1 h2
      by_cases hz' : z = lo+t
      · subst hz'; push_cast; exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (hz z h1 (by omega))
  · rintro σ r' h8' ⟨rfl, hr, hz⟩
    refine ⟨?_, hr, fun z h1 h2 => hz z h1 (by omega)⟩
    congr 1
    funext z; simp only [fillMem]; split_ifs <;> first | rfl | omega
  · rintro t σ r' ht - ⟨rfl, -, -⟩
    refine ⟨⟨trivial, trivial, ?_⟩, ?_, ⟨trivial, trivial⟩⟩
    · simp only [Op.eval, Expr.val, Function.update_of_ne (show (16 : ℕ) ≠ 8 by decide),
        Function.update_of_ne (show (7 : ℕ) ≠ 8 by decide), hL5, hL7]
      rw [abs_le]; constructor <;> push_cast <;> omega
    · simp only [Op.eval, Expr.val, Function.update_of_ne (show (16 : ℕ) ≠ 8 by decide),
        Function.update_of_ne (show (7 : ℕ) ≠ 8 by decide), hL5, hL7]
      push_cast [hlohi]; ring

theorem main_copy {lim : Limits} {P : Program} {d : ℕ} (L : ℕ → ℤ) (fr spc total : ℕ)
    (hL2 : L 2 = fr) (hL4 : L 4 = total) (hL6 : L 6 = spc) (μ : ℕ → ℤ) (r : Set ℤ)
    (hspc : spc+20*total ≤ fr) (hspcL : ∀ i < 20*total, ((spc+i : ℕ) : ℤ) ∈ r)
    (hroom : fr+9+20*total ≤ lim.space) (hbig : 128 ≤ lim.space) (hw : (lim.space : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for 8 (k 20 *' v 4) (.store ((v 2 +' k 9) +' v 8) (M (v 6 +' v 8)))) ⟨L, μ⟩ r
      (40*(20*total)+20)
      (fun σ' r' => σ' = ⟨Function.update L 8 (20*total : ℕ), copyMem μ (fr+9) spc (20*total)⟩ ∧
        r ⊆ r' ∧ ∀ i < 20*total, ((fr+9+i : ℕ) : ℤ) ∈ r') := by
  have hspace : ∀ n : ℕ, n ≤ lim.space → |(n : ℤ)| ≤ lim.word := fun n hn => by
    rw [abs_of_nonneg (by positivity)]
    have : (n : ℤ) ≤ lim.space := by exact_mod_cast hn
    omega
  let I : ℕ → State → Set ℤ → Prop := fun t σ r' =>
    σ = ⟨Function.update L 8 t, copyMem μ (fr+9) spc t⟩ ∧ r ⊆ r' ∧
      ∀ i < t, ((fr+9+i : ℕ) : ℤ) ∈ r'
  have h20 : ((20 : ℕ) : ℤ) ≤ lim.word := (le_abs_self _).trans (hspace 20 (by omega))
  have h9 : ((9 : ℕ) : ℤ) ≤ lim.word := (le_abs_self _).trans (hspace 9 (by omega))
  refine IEnds.for (i := 8) (hi := k 20 *' v 4) I (20*total) 20 ?_ ?_ ?_ ?_
    (hspace _ (by omega) |>.trans' (le_abs_self _)) (by simp only [Expr.cost]; omega)
  · refine ⟨?_, le_rfl, fun i h => by omega⟩
    congr 1
    funext z; simp [copyMem]
  · rintro t σ r' ht - ⟨rfl, hr, hz⟩
    have hm : copyMem μ (fr+9) spc t (spc+t) = μ (spc+t) := by
      simp only [copyMem]; rw [if_neg (by omega)]
    refine IEnds.storeG (fr+9+t) (μ (spc+t))
      (gnat (gadd (gnat (n := fr+9) (gadd (gv 2) (gk h9) ?_) ?_) (gv 8) ?_) ?_)
      (gload (n := spc+t) (gnat (gadd (gv 6) (gv 8) ?_) ?_) (by omega) hm) (by omega)
      (rop (rop (rv _) (rk _)) (rv _)) (rload (rop (rv _) (rv _)) ?_ (hr (hspcL t ht)))
      (by simp only [Expr.cost]; omega) ⟨by simp, ?_, ?_, ?_⟩
    all_goals try simp only [Function.update_of_ne (show (2 : ℕ) ≠ 8 by decide),
      Function.update_of_ne (show (6 : ℕ) ≠ 8 by decide), hL2, hL6, Function.update_self,
      Expr.val, Op.eval]
    · exact_mod_cast hspace (fr+9) (by omega)
    · push_cast; ring
    · exact_mod_cast hspace (fr+9+t) (by omega)
    · push_cast; ring
    · exact_mod_cast hspace (spc+t) (by omega)
    · push_cast; ring
    · push_cast; ring
    · simp only [Function.update_idem]
      congr 1
      funext z
      simp only [Function.update_apply, copyMem]
      split_ifs with h1 h2 h2 <;> first | omega | (subst h1; congr 1; omega) | rfl
    · exact hr.trans (Set.subset_insert _ _)
    · intro i hi
      by_cases hi' : i = t
      · subst hi'; push_cast; exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (hz i (by omega))
  · rintro σ r' h8' ⟨rfl, hr, hz⟩
    exact ⟨rfl, hr, hz⟩
  · rintro t σ r' ht - ⟨rfl, -, -⟩
    refine ⟨⟨h20, trivial, ?_⟩, ?_, ⟨trivial, trivial⟩⟩
    · simp only [Op.eval, Expr.val, Function.update_of_ne (show (4 : ℕ) ≠ 8 by decide), hL4]
      exact_mod_cast hspace (20*total) (by omega)
    · simp only [Op.eval, Expr.val, Function.update_of_ne (show (4 : ℕ) ≠ 8 by decide), hL4]
      push_cast; ring

theorem h2qs_ready_transfer {w : ℕ} (J : SelectorTileScheduledJob w) (g μ : ℕ → ℤ)
    (hg : H2QDataReady J g) (h : ∀ z ∈ h2QDataCells J, μ z = g z) : H2QDataReady J μ := by
  obtain ⟨h1, h2, h3, h4⟩ := hg
  refine ⟨fun word => ?_, fun word => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · rw [h _ (Or.inl (Or.inl ⟨Nat.le_add_right _ _,
      Nat.add_lt_add_left (finFunctionFinEquiv word).2 _⟩))]
    exact h1 word
  · rw [h _ (Or.inl (Or.inr ⟨Nat.le_add_right _ _,
      Nat.add_lt_add_left (finFunctionFinEquiv word).2 _⟩))]
    exact h2 word
  · rw [h _ (Or.inr ⟨j, hj, Or.inl rfl⟩)]; exact h3 j hj
  · rw [h _ (Or.inr ⟨j, hj, Or.inr rfl⟩)]; exact h4 j hj

theorem h2qs_wide {T : H2QTiles} {lim : Limits}
    (h : 4*((2^T.w : ℕ) : ℤ)^2+4*(2^T.w : ℕ)+16 ≤ lim.word) : (2 : ℤ)^(T.w-1) ≤ lim.word := by
  have h1 : (2 : ℤ)^(T.w-1) ≤ ((2^T.w : ℕ) : ℤ) := by
    push_cast; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h2 : (0 : ℤ) ≤ ((2^T.w : ℕ) : ℤ) := by positivity
  nlinarith

/-- The postcondition of the main procedure. -/
def MainPost (menu : List SelectorArenaMenuAction) (T : H2QTiles) (lim : Limits) (mem : ℕ → ℤ)
    (fr : ℕ) (ret : ℤ) (μ' : ℕ → ℤ) (r' : Set ℤ) : Prop :=
  ret = fr ∧ μ' fr = ((T.org+T.lo : ℕ) : ℤ) ∧ ((fr : ℕ) : ℤ) ∈ r' ∧ (∀ z < fr, μ' z = mem z) ∧
    H2QTileIn menu T lim μ' r' fr (T.org+T.lo)

theorem main_tail {lim : Limits} {P : Program} {d pj pp pl pb : ℕ}
    (hj : P[pj]? = some (jobBody pp)) (hp : P[pp]? = some (packBody pl))
    (hl : P[pl]? = some (lvlBody pb)) (hb : P[pb]? = some blkBody)
    (menu : List SelectorArenaMenuAction) (T : H2QTiles) (mem : ℕ → ℤ) (live : Set ℤ)
    (fr src spc : ℕ) (aPtr bPtr reqPtr offPtr : ℕ → ℕ)
    (hspec : T.spec = fr+9) (hlo : T.org+T.lo = T.spec+20*T.total) (hpure : H2QTilePure menu T lim)
    (hspcSeg : ∀ j < T.total, Seg mem (spc+20*j) (h2QSpecWords (T.jobs j) (T.base+11*j) (T.action j)))
    (hspcLo : spc+20*T.total ≤ fr)
    (hLI : ∀ j < T.total, (T.jobs j).p.leftInput = (T.jobs j).p.metadata.start+51)
    (hsrcSeg : ∀ j < T.total, Seg mem (src+4*j) [(aPtr j : ℤ),(bPtr j : ℤ),(reqPtr j : ℤ),(offPtr j : ℤ)])
    (hsrcLo : src+4*T.total ≤ fr) (hsrcL : oracleLightDenseSpan live src (4*T.total))
    (hjobs : ∀ j < T.total, let J := T.jobs j
      (∀ (u : Fin J.p.depth → Fin J.p.rows) (c : Fin J.p.depth → Fin J.p.inner),
        mem (aPtr j+h2QDenseIndex u c) = J.A u c) ∧
      (∀ (c : Fin J.p.depth → Fin J.p.inner) (v : Fin J.p.depth → Fin J.p.cols),
        mem (bPtr j+h2QDenseIndex c v) = J.B c v) ∧
      (∀ i < J.b.count, mem (reqPtr j+i) = J.request i ∧ mem (offPtr j+i) = J.offset i) ∧
      aPtr j+(J.p.rows*J.p.inner)^J.p.depth ≤ fr ∧ bPtr j+(J.p.inner*J.p.cols)^J.p.depth ≤ fr ∧
      reqPtr j+J.b.count ≤ fr ∧ offPtr j+J.b.count ≤ fr ∧
      oracleLightDenseSpan live (aPtr j) ((J.p.rows*J.p.inner)^J.p.depth) ∧
      oracleLightDenseSpan live (bPtr j) ((J.p.inner*J.p.cols)^J.p.depth) ∧
      oracleLightDenseSpan live (reqPtr j) J.b.count ∧ oracleLightDenseSpan live (offPtr j) J.b.count)
    (L : ℕ → ℤ) (hL2 : L 2 = fr) (hL3 : L 3 = src) (hL4 : L 4 = T.total) (hL14 : L 14 = T.org)
    (μR : ℕ → ℤ) (rR : Set ℤ)
    (F1 : ∀ z < fr, μR z = mem z)
    (F2 : Seg μR fr [((T.org+T.lo : ℕ) : ℤ),(T.w : ℤ),(T.total : ℤ),(T.base : ℤ),(T.spec : ℤ),
      (T.lo : ℤ),(T.hi : ℤ),(T.stage : ℤ),(T.width : ℤ)])
    (F3 : ∀ i < 20*T.total, μR (fr+9+i) = mem (spc+i))
    (F4 : ∀ z : ℕ, T.org+T.lo ≤ z → z < T.org+T.hi → μR z = 0)
    (G1 : live ⊆ rR) (G2 : ∀ i < 9, ((fr+i : ℕ) : ℤ) ∈ rR)
    (G3 : ∀ i < 20*T.total, ((fr+9+i : ℕ) : ℤ) ∈ rR)
    (G4 : ∀ z : ℕ, T.org+T.lo ≤ z → z < T.org+T.hi → (z : ℤ) ∈ rR)
    (hd : d+4 ≤ lim.depth) (hhi : T.org+T.hi ≤ lim.space) (hw : (lim.space : ℤ) ≤ lim.word)
    (Tb : ℕ) (hTb : ∑ j ∈ Finset.range T.total, (h2qsJobTime T j+30)+10+2 ≤ Tb) :
    IEnds lim P d
      (Stmt.for 8 (v 4) (.call pj [v 3 +' (k 4 *' v 8), (v 2 +' k 9) +' (k 20 *' v 8), v 14] 13) ;;
        .set 0 (v 2)) ⟨L, μR⟩ rR Tb
      (fun σ' r' => MainPost menu T lim mem fr (σ'.loc 0) σ'.mem r') := by
  obtain ⟨p128, plohi, pw, phi, pword, psigned, pmenu, pprep, pjobcells, pdisj1, pdisj2, pdesc,
    ⟨g, hgready, hgsigned⟩, pbase, pstage, prow⟩ := hpure
  have hcells : ∀ j < T.total, ∀ z ∈ h2QDataCells (T.jobs j), T.lo ≤ z ∧ z < T.hi := by
    intro j hj z hz
    apply pprep j hj z
    rcases hz with (h | h) | h
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  set g' : ℕ → ℤ := fun z => g (z-T.org) with hg'
  have hg'o : ∀ a, g' (T.org+a) = g a := fun a => by simp [hg']
  have hready' : ∀ j < T.total, H2QDataReady (T.jobs j) (fun a => g' (T.org+a)) := fun j hj => by
    simp only [hg'o]; exact hgready j hj
  have hU : ∀ z ∈ h2qsU T T.org T.total, T.org+T.lo ≤ z ∧ z < T.org+T.hi := by
    rintro z ⟨i, hi, y, hy, rfl⟩
    have := hcells i hi y hy; omega
  refine IEnds.seq _ (main_jobs hj hp hl hb T src fr T.org (T.org+T.lo) (T.org+T.hi) aPtr bPtr
    reqPtr offPtr L hL2 hL3 hL4 hL14 μR g' rR (by omega)
    (fun j hj i hi => by
      rw [h2qs_specLen] at hi
      rw [show fr+9+20*j+i = fr+9+(20*j+i) by ring, F3 _ (by omega),
        show spc+(20*j+i) = spc+20*j+i by ring]
      exact hspcSeg j hj i (by rw [h2qs_specLen]; exact hi))
    G3
    (fun j hj i hi => by
      simp only [List.length_cons, List.length_nil] at hi
      rw [F1 _ (by omega)]; exact hsrcSeg j hj i (by simp; omega))
    (fun i hi => G1 (h2qs_span hsrcL i hi)) hsrcLo hLI
    (fun j hj => by
      obtain ⟨hA, hB, hRO, haLo, hbLo, hqLo, hoLo, haL, hbL, hqL, hoL⟩ := hjobs j hj
      refine ⟨fun u c => ?_, fun c v => ?_, fun i hi => ?_, haLo, hbLo, hqLo, hoLo,
        fun i hi => G1 (h2qs_span haL i hi), fun i hi => G1 (h2qs_span hbL i hi),
        fun i hi => G1 (h2qs_span hqL i hi), fun i hi => G1 (h2qs_span hoL i hi)⟩
      · rw [F1 _ ?_]; exact hA u c
        have : h2QDenseIndex u c < ((T.jobs j).p.rows*(T.jobs j).p.inner)^(T.jobs j).p.depth :=
          h2qs_dense_lt _ _
        omega
      · rw [F1 _ ?_]; exact hB c v
        have : h2QDenseIndex c v < ((T.jobs j).p.inner*(T.jobs j).p.cols)^(T.jobs j).p.depth :=
          h2qs_dense_lt _ _
        omega
      · rw [F1 _ (by omega), F1 _ (by omega)]; exact hRO i hi)
    (fun j hj z hz => by have := hcells j hj z hz; omega) G4 hready' hhi hw (by omega)
    (by omega) (h2qs_wide pword) (by omega)) ?_ (by omega)
  rintro σ r' ⟨h2, hm, hr'⟩
  refine IEnds.set trivial trivial (by simp only [Expr.cost]; omega) ?_
  obtain ⟨σl, σm⟩ := σ
  simp only at h2 hm
  subst hm
  have hrR : rR ⊆ r' := hr'
  set μF := ovl (h2qsU T T.org T.total) g' μR with hμF
  have hlow : ∀ z < T.org+T.lo, μF z = μR z := fun z hz =>
    ovl_not (fun h => by have := (hU z h).1; omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [Expr.val, h2]
  · show μF fr = _
    rw [hlow _ (by omega)]; simpa using F2 0 (by simp)
  · show ((fr : ℕ) : ℤ) ∈ r'
    exact hrR (by simpa using G2 0 (by norm_num))
  · intro z hz
    show μF z = mem z
    rw [hlow _ (by omega), F1 z hz]
  · show H2QTileIn menu T lim μF r' fr (T.org+T.lo)
    refine ⟨fun i hi => ?_, fun i h0 hi => ?_, by omega, by omega, rfl, p128, plohi, pw, phi, pword,
      fun j hj => ⟨fun i hi => ?_, psigned j hj⟩, fun i h0 hi => ?_, pmenu,
      fun j hj => h2qs_ready_transfer _ g (fun a => μF (T.org+a)) (hgready j hj)
        (fun z hz => by
          show μF (T.org+z) = g z
          rw [hμF, ovl_mem (show T.org+z ∈ h2qsU T T.org T.total from ⟨j, hj, z, hz, rfl⟩), hg'o]),
      pprep, pjobcells, pdisj1, pdisj2, pdesc, fun a h1 h2 => ⟨hrR (G4 _ (by omega) (by omega)), ?_⟩,
      pbase, pstage, prow⟩
    · simp only [List.length_cons, List.length_nil] at hi
      rw [hlow _ (by omega)]; exact F2 i (by simpa using hi)
    · lift i to ℕ using h0
      have : i < 9 := by exact_mod_cast hi
      simpa using hrR (G2 i this)
    · rw [h2qs_specLen] at hi
      rw [hlow _ (by omega), hspec, show fr+9+20*j+i = fr+9+(20*j+i) by ring, F3 _ (by omega),
        show spc+(20*j+i) = spc+20*j+i by ring]
      exact hspcSeg j hj i (by rw [h2qs_specLen]; exact hi)
    · lift i to ℕ using h0
      have : i < 20*T.total := by exact_mod_cast hi
      have := hrR (G3 i this)
      rw [hspec]; push_cast at this ⊢; exact this
    · by_cases ha : T.org+a ∈ h2qsU T T.org T.total
      · rw [hμF, ovl_mem ha, hg'o]; exact hgsigned a h1 h2
      · rw [hμF, ovl_not ha, F4 _ (by omega) (by omega)]
        constructor
        · have : (0 : ℤ) ≤ 2^(T.w-1) := by positivity
          linarith
        · positivity

theorem IEnds.storeGThen {lim : Limits} {P : Program} {d : ℕ} {σ : State} {r : Set ℤ} {T : ℕ}
    {a e : Expr} {s : Stmt} {Q : State → Set ℤ → Prop} (b : ℕ) (z : ℤ)
    (ha : a.Gives lim σ b) (he : e.Gives lim σ z) (hb : b < lim.space)
    (hra : OracleNativeExpressionReads σ r a) (hre : OracleNativeExpressionReads σ r e)
    (hT : a.cost+e.cost+1 ≤ T)
    (h : IEnds lim P d s ⟨σ.loc, Function.update σ.mem b z⟩ (insert (b : ℤ) r)
      (T-(a.cost+e.cost+1)) Q) :
    IEnds lim P d (.store a e ;; s) σ r T Q :=
  IEnds.seq _ (IEnds.storeG (Q := fun σ' r' => σ' = ⟨σ.loc, Function.update σ.mem b z⟩ ∧
    r' = insert (b : ℤ) r) b z ha he hb hra hre le_rfl ⟨rfl, rfl⟩)
    (by rintro _ _ ⟨rfl, rfl⟩; exact h) hT

theorem main_rec {lim : Limits} {P : Program} {d pj pp pl pb : ℕ}
    (hj : P[pj]? = some (jobBody pp)) (hp : P[pp]? = some (packBody pl))
    (hl : P[pl]? = some (lvlBody pb)) (hb : P[pb]? = some blkBody)
    (menu : List SelectorArenaMenuAction) (T : H2QTiles) (mem : ℕ → ℤ) (live : Set ℤ)
    (fr src spc : ℕ) (aPtr bPtr reqPtr offPtr : ℕ → ℕ)
    (hspec : T.spec = fr+9) (hlo : T.org+T.lo = T.spec+20*T.total) (hpure : H2QTilePure menu T lim)
    (hspcSeg : ∀ j < T.total, Seg mem (spc+20*j) (h2QSpecWords (T.jobs j) (T.base+11*j) (T.action j)))
    (hspcLo : spc+20*T.total ≤ fr)
    (hLI : ∀ j < T.total, (T.jobs j).p.leftInput = (T.jobs j).p.metadata.start+51)
    (hsrcSeg : ∀ j < T.total, Seg mem (src+4*j) [(aPtr j : ℤ),(bPtr j : ℤ),(reqPtr j : ℤ),(offPtr j : ℤ)])
    (hsrcLo : src+4*T.total ≤ fr) (hsrcL : oracleLightDenseSpan live src (4*T.total))
    (hjobs : ∀ j < T.total, let J := T.jobs j
      (∀ (u : Fin J.p.depth → Fin J.p.rows) (c : Fin J.p.depth → Fin J.p.inner),
        mem (aPtr j+h2QDenseIndex u c) = J.A u c) ∧
      (∀ (c : Fin J.p.depth → Fin J.p.inner) (v : Fin J.p.depth → Fin J.p.cols),
        mem (bPtr j+h2QDenseIndex c v) = J.B c v) ∧
      (∀ i < J.b.count, mem (reqPtr j+i) = J.request i ∧ mem (offPtr j+i) = J.offset i) ∧
      aPtr j+(J.p.rows*J.p.inner)^J.p.depth ≤ fr ∧ bPtr j+(J.p.inner*J.p.cols)^J.p.depth ≤ fr ∧
      reqPtr j+J.b.count ≤ fr ∧ offPtr j+J.b.count ≤ fr ∧
      oracleLightDenseSpan live (aPtr j) ((J.p.rows*J.p.inner)^J.p.depth) ∧
      oracleLightDenseSpan live (bPtr j) ((J.p.inner*J.p.cols)^J.p.depth) ∧
      oracleLightDenseSpan live (reqPtr j) J.b.count ∧ oracleLightDenseSpan live (offPtr j) J.b.count)
    (L : ℕ → ℤ) (hL2 : L 2 = fr) (hL3 : L 3 = src) (hL4 : L 4 = T.total) (hL5 : L 5 = T.hi)
    (hL7 : L 7 = ((T.org+T.lo : ℕ) : ℤ)) (hL14 : L 14 = T.org) (hL15 : L 15 = T.lo) (hL9 : L 9 = T.w) (hL10 : L 10 = T.base) (hL11 : L 11 = T.stage)
    (hL12 : L 12 = T.width)
    (μC : ℕ → ℤ) (rC : Set ℤ)
    (C1 : ∀ z < fr, μC z = mem z) (C3 : ∀ i < 20*T.total, μC (fr+9+i) = mem (spc+i))
    (C4 : ∀ z : ℕ, T.org+T.lo ≤ z → z < T.org+T.hi → μC z = 0)
    (G1 : live ⊆ rC) (G3 : ∀ i < 20*T.total, ((fr+9+i : ℕ) : ℤ) ∈ rC)
    (G4 : ∀ z : ℕ, T.org+T.lo ≤ z → z < T.org+T.hi → (z : ℤ) ∈ rC)
    (hd : d+4 ≤ lim.depth) (hhi : T.org+T.hi ≤ lim.space) (hw : (lim.space : ℤ) ≤ lim.word)
    (Tb : ℕ) (hTb : ∑ j ∈ Finset.range T.total, (h2qsJobTime T j+30)+12+100 ≤ Tb) :
    IEnds lim P d
      (.store (v 2) (v 7) ;; .store (v 2 +' k 1) (v 9) ;; .store (v 2 +' k 2) (v 4) ;;
        .store (v 2 +' k 3) (v 10) ;; .store (v 2 +' k 4) (v 2 +' k 9) ;; .store (v 2 +' k 5) (v 15) ;;
        .store (v 2 +' k 6) (v 5) ;; .store (v 2 +' k 7) (v 11) ;; .store (v 2 +' k 8) (v 12) ;;
        Stmt.for 8 (v 4) (.call pj [v 3 +' (k 4 *' v 8), (v 2 +' k 9) +' (k 20 *' v 8), v 14] 13) ;;
        .set 0 (v 2)) ⟨L, μC⟩ rC Tb
      (fun σ' r' => MainPost menu T lim mem fr (σ'.loc 0) σ'.mem r') := by
  have p128 := hpure.1
  have plohi := hpure.2.1
  have hspace : ∀ n : ℕ, n ≤ lim.space → |(n : ℤ)| ≤ lim.word := fun n hn => by
    rw [abs_of_nonneg (by positivity)]
    have : (n : ℤ) ≤ lim.space := by exact_mod_cast hn
    omega
  have ga : ∀ i ≤ 9, ∀ m : ℕ → ℤ, (v 2 +' k i).Gives lim ⟨L, m⟩ ((fr+i : ℕ) : ℤ) := fun i hi m =>
    gnat (gadd (gv 2) (gk ((le_abs_self _).trans (hspace i (by omega)))) (by
      show |L 2+((i : ℕ) : ℤ)| ≤ lim.word
      rw [hL2]; exact_mod_cast hspace (fr+i) (by omega)))
      (by show L 2+((i : ℕ) : ℤ) = _; rw [hL2]; push_cast; ring)
  have ga0 : ∀ m : ℕ → ℤ, (v 2).Gives lim ⟨L, m⟩ ((fr+0 : ℕ) : ℤ) := fun m =>
    gnat (gv 2) (by show L 2 = _; rw [hL2]; simp)
  have rr : ∀ (e : Expr) (m : ℕ → ℤ) (r : Set ℤ), oracleNativeRegisterExpr e = true →
      OracleNativeExpressionReads ⟨L, m⟩ r e := fun e m r h => oracleNativeRegisterExpr_reads h _ r
  refine IEnds.storeGThen (fr+0) ((T.org+T.lo : ℕ) : ℤ) (ga0 _) (gnat (gv _) hL7) (by omega)
    (rr _ _ _ (by decide)) (rr _ _ _ (by decide)) (by simp only [Expr.cost]; omega) ?_
  refine IEnds.storeGThen (fr+1) ((T.w : ℕ) : ℤ) (ga 1 (by norm_num) _) (gnat (gv _) hL9) (by omega)
    (rr _ _ _ (by decide)) (rr _ _ _ (by decide)) (by simp only [Expr.cost]; omega) ?_
  refine IEnds.storeGThen (fr+2) ((T.total : ℕ) : ℤ) (ga 2 (by norm_num) _) (gnat (gv _) hL4) (by omega)
    (rr _ _ _ (by decide)) (rr _ _ _ (by decide)) (by simp only [Expr.cost]; omega) ?_
  refine IEnds.storeGThen (fr+3) ((T.base : ℕ) : ℤ) (ga 3 (by norm_num) _) (gnat (gv _) hL10) (by omega)
    (rr _ _ _ (by decide)) (rr _ _ _ (by decide)) (by simp only [Expr.cost]; omega) ?_
  refine IEnds.storeGThen (fr+4) ((fr+9 : ℕ) : ℤ) (ga 4 (by norm_num) _) (ga 9 (by norm_num) _) (by omega)
    (rr _ _ _ (by decide)) (rr _ _ _ (by decide)) (by simp only [Expr.cost]; omega) ?_
  refine IEnds.storeGThen (fr+5) ((T.lo : ℕ) : ℤ) (ga 5 (by norm_num) _) (gnat (gv _) hL15) (by omega)
    (rr _ _ _ (by decide)) (rr _ _ _ (by decide)) (by simp only [Expr.cost]; omega) ?_
  refine IEnds.storeGThen (fr+6) ((T.hi : ℕ) : ℤ) (ga 6 (by norm_num) _) (gnat (gv _) hL5) (by omega)
    (rr _ _ _ (by decide)) (rr _ _ _ (by decide)) (by simp only [Expr.cost]; omega) ?_
  refine IEnds.storeGThen (fr+7) ((T.stage : ℕ) : ℤ) (ga 7 (by norm_num) _) (gnat (gv _) hL11) (by omega)
    (rr _ _ _ (by decide)) (rr _ _ _ (by decide)) (by simp only [Expr.cost]; omega) ?_
  refine IEnds.storeGThen (fr+8) ((T.width : ℕ) : ℤ) (ga 8 (by norm_num) _) (gnat (gv _) hL12) (by omega)
    (rr _ _ _ (by decide)) (rr _ _ _ (by decide)) (by simp only [Expr.cost]; omega) ?_
  refine main_tail hj hp hl hb menu T mem live fr src spc aPtr bPtr reqPtr offPtr hspec hlo hpure
    hspcSeg hspcLo hLI hsrcSeg hsrcLo hsrcL hjobs L hL2 hL3 hL4 hL14 _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hd hhi hw
    _ (by simp only [Expr.cost] at hTb ⊢; omega)
  · intro z hz
    simp only [Function.update_apply]
    split_ifs <;> first | omega | exact C1 z hz
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    interval_cases i <;> simp [hspec]
  · intro i hi
    dsimp only
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
    exact C3 i hi
  · intro z h1 h2
    dsimp only
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
    exact C4 z h1 h2
  · intro z hz; simp only [Set.mem_insert_iff]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (G1 hz)))))))))
  · intro i hi
    simp only [Set.mem_insert_iff]
    interval_cases i <;> simp
  · intro i hi
    simp only [Set.mem_insert_iff]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (G3 i hi)))))))))
  · intro z h1 h2
    simp only [Set.mem_insert_iff]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (G4 z h1 h2)))))))))

theorem stage_time (T : H2QTiles) :
    ∑ j ∈ Finset.range T.total, (h2qsJobTime T j+30)+800*T.total+1000*(T.hi-T.lo)+1000 ≤
      1000*h2QDenseTime T := by
  unfold h2QDenseTime
  rw [mul_add, mul_add, Finset.mul_sum]
  have : 800*T.total = ∑ j ∈ Finset.range T.total, 800 := by simp [mul_comm]
  rw [this, ← Finset.sum_add_distrib]
  have h := Finset.sum_le_sum (s := Finset.range T.total)
    (f := fun j => h2qsJobTime T j+30+800)
    (g := fun j => 1000*(let J := T.jobs j
      ((J.p.rows*J.p.inner)^J.p.depth+(J.p.inner*J.p.cols)^J.p.depth+2*J.b.count+20)))
    (fun j _ => by simp only [h2qsJobTime]; omega)
  omega

theorem main_spec {lim : Limits} {P : Program} {d base : ℕ} (hP : Installed P base (stageLib base))
    (menu : List SelectorArenaMenuAction) (T : H2QTiles) (mem : ℕ → ℤ) (live : Set ℤ) (a₀ : ℤ)
    (r fr : ℕ) (hin : H2QDenseIn2 menu T lim mem live r fr)
    (hd : d+4 ≤ lim.depth) (hhi : T.org+T.hi ≤ lim.space) (hw : (lim.space : ℤ) ≤ lim.word) :
    IMeets lim P base d [a₀, (r : ℤ), (fr : ℤ)] mem live (2000*h2QDenseTime T+2000)
      (fun ret μ' r' => MainPost menu T lim mem fr ret μ' r') := by
  have hP0 : P[base]? = some (mainBody (base+1)) := by
    simpa [stageLib] using hP 0 (by simp [stageLib])
  have hP1 : P[base+1]? = some (jobBody (base+2)) := by
    simpa [stageLib] using hP 1 (by simp [stageLib])
  have hP2 : P[base+2]? = some (packBody (base+3)) := by
    simpa [stageLib] using hP 2 (by simp [stageLib])
  have hP3 : P[base+3]? = some (lvlBody (base+4)) := by
    simpa [stageLib] using hP 3 (by simp [stageLib])
  have hP4 : P[base+4]? = some blkBody := by
    simpa [stageLib] using hP 4 (by simp [stageLib])
  obtain ⟨src, spc, aPtr, bPtr, reqPtr, offPtr, hrec, hrecL, hr10, hspec, hlo, hpure, hspcSeg,
    hspcLo, hspcL, hLI, hsrcSeg, hsrcLo, hsrcL, hjobs⟩ := hin
  have p128 := hpure.1
  have plohi := hpure.2.1
  have htime := stage_time T
  have hspace : ∀ n : ℕ, n ≤ lim.space → |(n : ℤ)| ≤ lim.word := fun n hn => by
    rw [abs_of_nonneg (by positivity)]
    have : (n : ℤ) ≤ lim.space := by exact_mod_cast hn
    omega
  have hk : ∀ n : ℕ, n ≤ 128 → ((n : ℕ) : ℤ) ≤ lim.word := fun n hn =>
    (le_abs_self _).trans (hspace n (by omega))
  have hload : ∀ i < 10, ∀ (σl : List ℤ) (m : ℕ → ℤ), frame σl 1 = (r : ℤ) → ∀ z : ℤ, m (r+i) = z →
      (M (v 1 +' k i)).Gives lim ⟨frame σl, m⟩ z := fun i hi σl m hσ z hm => by
    refine gload (n := r+i) (gnat (gadd (gv 1) (gk (hk i (by omega))) ?_) ?_) (by omega) hm
    · show |frame σl 1+((i : ℕ) : ℤ)| ≤ lim.word
      rw [hσ]; exact_mod_cast hspace (r+i) (by omega)
    · show frame σl 1+((i : ℕ) : ℤ) = ((r+i : ℕ) : ℤ)
      rw [hσ]; push_cast; ring
  have hloadR : ∀ i < 10, ∀ (σl : List ℤ) (m : ℕ → ℤ), frame σl 1 = (r : ℤ) →
      OracleNativeExpressionReads ⟨frame σl, m⟩ live (M (v 1 +' k i)) := fun i hi σl m hσ =>
    rload (rop (rv _) (rk _)) (n := r+i)
      (by show frame σl 1+((i : ℕ) : ℤ) = ((r+i : ℕ) : ℤ); rw [hσ]; push_cast; ring)
      (by simpa using hrecL i (by positivity) (by exact_mod_cast hi))
  have hlo7 : ∀ (σl : List ℤ) (m : ℕ → ℤ), frame σl 2 = (fr : ℤ) → frame σl 4 = (T.total : ℤ) →
      ((v 2 +' k 9) +' (k 20 *' v 4)).Gives lim ⟨frame σl, m⟩ ((T.org+T.lo : ℕ) : ℤ) :=
    fun σl m h2 h4 => gnat (gadd
      (gnat (n := fr+9) (gadd (gv 2) (gk (hk 9 (by norm_num))) (by
        show |frame σl 2+((9 : ℕ) : ℤ)| ≤ lim.word
        rw [h2]; exact_mod_cast hspace (fr+9) (by omega)))
        (by show frame σl 2+((9 : ℕ) : ℤ) = _; rw [h2]; push_cast; ring))
      (gnat (n := 20*T.total) (gmul (gk (hk 20 (by norm_num))) (gv 4) (by
        show |((20 : ℕ) : ℤ)*frame σl 4| ≤ lim.word
        rw [h4]; exact_mod_cast hspace (20*T.total) (by omega)))
        (by show ((20 : ℕ) : ℤ)*frame σl 4 = _; rw [h4]; push_cast; ring))
      (by exact_mod_cast hspace (fr+9+20*T.total) (by omega)))
      (by rw [hlo, hspec]; push_cast; ring)
  have hsub15 : ∀ (σl : List ℤ) (m : ℕ → ℤ), frame σl 7 = ((T.org+T.lo : ℕ) : ℤ) →
      frame σl 14 = (T.org : ℤ) → (v 7 -' v 14).Gives lim ⟨frame σl, m⟩ ((T.lo : ℕ) : ℤ) :=
    fun σl m h7 h14 => gnat (gsub (gv 7) (gv 14) (by
        show |frame σl 7-frame σl 14| ≤ lim.word
        rw [h7, h14]; push_cast; simpa using hspace T.lo (by omega)))
      (by show frame σl 7-frame σl 14 = _; rw [h7, h14]; push_cast; ring)
  have hadd16 : ∀ (σl : List ℤ) (m : ℕ → ℤ), frame σl 14 = (T.org : ℤ) →
      frame σl 5 = (T.hi : ℤ) → (v 14 +' v 5).Gives lim ⟨frame σl, m⟩ ((T.org+T.hi : ℕ) : ℤ) :=
    fun σl m h14 h5 => gnat (gadd (gv 14) (gv 5) (by
        show |frame σl 14+frame σl 5| ≤ lim.word
        rw [h14, h5]; have := hspace (T.org+T.hi) hhi; push_cast at this; exact this))
      (by show frame σl 14+frame σl 5 = _; rw [h14, h5]; push_cast; ring)
  have m1 : mem (r+1) = (src : ℤ) := by simpa using hrec 1 (by simp)
  have m2 : mem (r+2) = (T.w : ℤ) := by simpa using hrec 2 (by simp)
  have m3 : mem (r+3) = (T.total : ℤ) := by simpa using hrec 3 (by simp)
  have m4 : mem (r+4) = (T.base : ℤ) := by simpa using hrec 4 (by simp)
  have m5 : mem (r+5) = (T.hi : ℤ) := by simpa using hrec 5 (by simp)
  have m6 : mem (r+6) = (T.stage : ℤ) := by simpa using hrec 6 (by simp)
  have m7 : mem (r+7) = (T.width : ℤ) := by simpa using hrec 7 (by simp)
  have m8 : mem (r+8) = (spc : ℤ) := by simpa using hrec 8 (by simp)
  have m9 : mem (r+9) = (T.org : ℤ) := by simpa using hrec 9 (by simp)
  refine IMeets.of_body hP0 ?_
  unfold mainBody
  refine IEnds.setToThen _ (hload 1 (by norm_num) _ mem rfl _ m1) (hloadR 1 (by norm_num) _ mem rfl)
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at *; omega) ?_
  simp only [setLocal]
  refine IEnds.setToThen _ (hload 3 (by norm_num) _ mem rfl _ m3) (hloadR 3 (by norm_num) _ mem rfl)
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at *; omega) ?_
  simp only [setLocal]
  refine IEnds.setToThen _ (hload 5 (by norm_num) _ mem rfl _ m5) (hloadR 5 (by norm_num) _ mem rfl)
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at *; omega) ?_
  simp only [setLocal]
  refine IEnds.setToThen _ (hload 8 (by norm_num) _ mem rfl _ m8) (hloadR 8 (by norm_num) _ mem rfl)
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at *; omega) ?_
  simp only [setLocal]
  refine IEnds.setToThen _ (hload 2 (by norm_num) _ mem rfl _ m2) (hloadR 2 (by norm_num) _ mem rfl)
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at *; omega) ?_
  simp only [setLocal]
  refine IEnds.setToThen _ (hload 4 (by norm_num) _ mem rfl _ m4) (hloadR 4 (by norm_num) _ mem rfl)
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at *; omega) ?_
  simp only [setLocal]
  refine IEnds.setToThen _ (hload 6 (by norm_num) _ mem rfl _ m6) (hloadR 6 (by norm_num) _ mem rfl)
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at *; omega) ?_
  simp only [setLocal]
  refine IEnds.setToThen _ (hload 7 (by norm_num) _ mem rfl _ m7) (hloadR 7 (by norm_num) _ mem rfl)
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at *; omega) ?_
  simp only [setLocal]
  refine IEnds.setToThen _ (hload 9 (by norm_num) _ mem rfl _ m9) (hloadR 9 (by norm_num) _ mem rfl)
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at *; omega) ?_
  simp only [setLocal]
  refine IEnds.setToThen _ (hlo7 _ mem rfl rfl) (rop (rop (rv _) (rk _)) (rop (rk _) (rv _))) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at *; omega) ?_
  simp only [setLocal]
  refine IEnds.setToThen _ (hsub15 _ mem rfl rfl) (rop (rv _) (rv _)) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at *; omega) ?_
  simp only [setLocal]
  refine IEnds.setToThen _ (hadd16 _ mem rfl rfl) (rop (rv _) (rv _)) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at *; omega) ?_
  simp only [setLocal]
  refine IEnds.seq _ (main_fill _ (T.org+T.lo) (T.org+T.hi) rfl rfl mem live (by omega) hhi hw) ?_ (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at *; omega)
  rintro σ1 r1 ⟨rfl, hr1, hreg⟩
  refine IEnds.seq _ (main_copy _ fr spc T.total (by rw [Function.update_of_ne (by decide)]; rfl)
    (by rw [Function.update_of_ne (by decide)]; rfl) (by rw [Function.update_of_ne (by decide)]; rfl)
    (fillMem mem (T.org+T.lo) (T.org+T.hi)) r1 hspcLo (fun i hi => hr1 (h2qs_span hspcL i hi)) (by omega)
    (by omega) hw) ?_ (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at *; omega)
  rintro σ2 r2 ⟨rfl, hr2, hcp⟩
  refine main_rec hP1 hP2 hP3 hP4 menu T mem live fr src spc aPtr bPtr reqPtr offPtr hspec hlo hpure
    hspcSeg hspcLo hLI hsrcSeg hsrcLo hsrcL hjobs _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ r2 ?_ ?_ ?_
    (hr1.trans hr2) hcp (fun z h1 h2 => hr2 (hreg z h1 h2)) hd hhi hw _ ?_
  all_goals try (simp only [Function.update_of_ne (show (2 : ℕ) ≠ 8 by decide),
    Function.update_of_ne (show (3 : ℕ) ≠ 8 by decide), Function.update_of_ne (show (4 : ℕ) ≠ 8 by decide),
    Function.update_of_ne (show (5 : ℕ) ≠ 8 by decide), Function.update_of_ne (show (7 : ℕ) ≠ 8 by decide),
    Function.update_of_ne (show (9 : ℕ) ≠ 8 by decide), Function.update_of_ne (show (10 : ℕ) ≠ 8 by decide),
    Function.update_of_ne (show (11 : ℕ) ≠ 8 by decide),
    Function.update_of_ne (show (12 : ℕ) ≠ 8 by decide),
    Function.update_of_ne (show (14 : ℕ) ≠ 8 by decide),
    Function.update_of_ne (show (15 : ℕ) ≠ 8 by decide)]; rfl)
  · intro z hz
    simp only [copyMem, fillMem]
    rw [if_neg (by omega), if_neg (by omega)]
  · intro i hi
    simp only [copyMem, fillMem]
    rw [if_pos (by omega), if_neg (by omega)]
    congr 1; omega
  · intro z h1 h2
    simp only [copyMem, fillMem]
    rw [if_neg (by omega), if_pos ⟨h1, h2⟩]
  · simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at *
    omega

theorem frontierH2Q2_stage_done : stub_pi% @APSPResearch.Frontier.frontierH2Q2_stage.stmt := by
  intro menu
  refine ⟨{ lib := stageLib, entry := 0, C := 2000, depth := 4, scratch := 0, spec := ?_ }⟩
  intro base P hP lim d T mem live a₀ r fr hin hd hsp hw
  obtain ⟨body, hbody, σ', c, r', he, hc, hq⟩ :=
    main_spec hP menu T mem live a₀ r fr hin hd (by omega) hw
  obtain ⟨hret, h1, h2, h3, h4⟩ := hq
  exact ⟨body, by simpa using hbody, σ', c, r', hc, he, hret, h1, h2, h3, h4⟩

end H2QS
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / C5Q_tiles (part d): the relocated metadata generator

Copies of `selectorArenaMetadata_meets`, `selectorArenaMetadataFromShapes_meets` and
`selectorArenaGenerateMetadata_meets` that write the 51 raw metadata words of an arena at the
Light address `org+metadata.start` (the shadow), while the words themselves stay raw. The
origin `org` is read from the scratch word `scratch+9`; the emitter takes it as its 26th
argument and stores at `v 0 +' v 25`.
-/

namespace APSPResearch
namespace Frontier
namespace H2QT

open Light ThreeSumApsp

/-- `selectorArenaMetadataFields`, written out (its helper is private). -/
def h2qtMetaFields : List Expr :=
  [v 0 +' k 15,v 1,v 2,v 3,k 1,v 8,v 9,v 10,v 11,v 12,v 16,v 19,v 15,v 20,v 21] ++
  [v 0 +' k 30,v 1,v 4,v 5,k 1,v 8,v 9,v 10,v 11,v 13,v 17,v 19,v 15,v 20,v 21] ++
  [v 22,v 23,v 7,k 0 -' v 24,k 1,k 0 -' k 1] ++
  [v 0 +' k 51,v 1,v 6,v 7,k 1,v 8,v 9,v 10,v 11,v 15,v 18,v 19,v 14,v 20,v 21]

theorem h2qtMetaFields_eq : h2qtMetaFields = selectorArenaMetadataFields := rfl

/-- The relocated emitter: arguments `headerScalars ++ [org]`. -/
def h2qtMetaEmitBody : Stmt := selectorArenaEmit (v 0 +' v 25) 0 h2qtMetaFields

def h2qtMetaTime : ℕ := selectorArenaEmitTime (v 0 +' v 25) h2qtMetaFields

set_option maxHeartbeats 2400000 in
/-- Emit the complete 51-word arena descriptor from its runtime scalar
geometry. Coefficients, operands, and caller tables are preserved. -/
theorem h2qt_metaEmit_meets {w : ℕ} {lim : Limits} {P : Program}
    {d entry : ℕ} {μ : ℕ → ℤ} (p : SelectorTileArena) (h : p.Fits w) (org : ℕ)
    (hentry : P[entry]? = some h2qtMetaEmitBody)
    (hRoom : org+p.metadata.start+51 ≤ lim.space) (hw : (lim.space : ℤ) ≤ lim.word)
    (hScalars : ∀ x ∈ p.headerScalars h, |x| ≤ lim.word) :
    Meets lim P entry d (p.headerScalars h ++ [(org : ℤ)]) μ h2qtMetaTime fun _ out =>
      Seg out (org+p.metadata.start) (p.packedMetadata h) ∧
        SameOutside μ out (org+p.metadata.start) 51 := by
  apply Meets.of_body hentry
  unfold h2qtMetaEmitBody h2qtMetaTime
  have hword51 : (51 : ℤ) ≤ lim.word := by omega
  have hBase (mem : ℕ → ℤ) :
      (v 0 +' v 25).Gives lim ⟨frame (p.headerScalars h ++ [(org : ℤ)]),mem⟩
        ((org+p.metadata.start : ℕ) : ℤ) := by
    light_side [SelectorTileArena.headerScalars]
  have hfLen : h2qtMetaFields.length = 51 := rfl
  have hlen : h2qtMetaFields.length = (p.packedMetadata h).length := by
    rw [p.packedMetadata_length h,hfLen]
  have hWords (i : ℕ) (hi : i < h2qtMetaFields.length) (mem : ℕ → ℤ) :
      h2qtMetaFields[i].Gives lim ⟨frame (p.headerScalars h ++ [(org : ℤ)]),mem⟩
        ((p.packedMetadata h).get ⟨i,by omega⟩) := by
    have hidx : i < 51 := hi
    have hw0 : |((p.metadata.start : ℕ) : ℤ)| ≤ lim.word :=
      hScalars _ (by simp only [SelectorTileArena.headerScalars,List.mem_cons]; tauto)
    have hw1 : |((p.temp : ℕ) : ℤ)| ≤ lim.word :=
      hScalars _ (by simp only [SelectorTileArena.headerScalars,List.mem_cons]; tauto)
    have hw2 : |((p.leftWork : ℕ) : ℤ)| ≤ lim.word :=
      hScalars _ (by simp only [SelectorTileArena.headerScalars,List.mem_cons]; tauto)
    have hw3 : |((p.leftInput : ℕ) : ℤ)| ≤ lim.word :=
      hScalars _ (by simp only [SelectorTileArena.headerScalars,List.mem_cons]; tauto)
    have hw4 : |((p.rightWork : ℕ) : ℤ)| ≤ lim.word :=
      hScalars _ (by simp only [SelectorTileArena.headerScalars,List.mem_cons]; tauto)
    have hw5 : |((p.rightInput : ℕ) : ℤ)| ≤ lim.word :=
      hScalars _ (by simp only [SelectorTileArena.headerScalars,List.mem_cons]; tauto)
    have hw6 : |((p.outputWork : ℕ) : ℤ)| ≤ lim.word :=
      hScalars _ (by simp only [SelectorTileArena.headerScalars,List.mem_cons]; tauto)
    have hw7 : |((p.products : ℕ) : ℤ)| ≤ lim.word :=
      hScalars _ (by simp only [SelectorTileArena.headerScalars,List.mem_cons]; tauto)
    have hw8 : |((p.depth : ℕ) : ℤ)| ≤ lim.word :=
      hScalars _ (by simp only [SelectorTileArena.headerScalars,List.mem_cons]; tauto)
    have hw9 : |((p.stack : ℕ) : ℤ)| ≤ lim.word :=
      hScalars _ (by simp only [SelectorTileArena.headerScalars,List.mem_cons]; tauto)
    have hw10 : |((p.space : ℕ) : ℤ)| ≤ lim.word :=
      hScalars _ (by simp only [SelectorTileArena.headerScalars,List.mem_cons]; tauto)
    have hw11 : |((p.offset : ℕ) : ℤ)| ≤ lim.word :=
      hScalars _ (by simp only [SelectorTileArena.headerScalars,List.mem_cons]; tauto)
    have hw12 : |((p.leftWidth : ℕ) : ℤ)| ≤ lim.word :=
      hScalars _ (by simp only [SelectorTileArena.headerScalars,List.mem_cons]; tauto)
    have hw13 : |((p.rightWidth : ℕ) : ℤ)| ≤ lim.word :=
      hScalars _ (by simp only [SelectorTileArena.headerScalars,List.mem_cons]; tauto)
    have hw14 : |((p.outWidth : ℕ) : ℤ)| ≤ lim.word :=
      hScalars _ (by simp only [SelectorTileArena.headerScalars,List.mem_cons]; tauto)
    have hw15 : |((p.rank : ℕ) : ℤ)| ≤ lim.word :=
      hScalars _ (by simp only [SelectorTileArena.headerScalars,List.mem_cons]; tauto)
    have hw16 : |((p.leftCoef : ℕ) : ℤ)| ≤ lim.word :=
      hScalars _ (by simp only [SelectorTileArena.headerScalars,List.mem_cons]; tauto)
    have hw17 : |((p.rightCoef : ℕ) : ℤ)| ≤ lim.word :=
      hScalars _ (by simp only [SelectorTileArena.headerScalars,List.mem_cons]; tauto)
    have hw18 : |((p.outCoef : ℕ) : ℤ)| ≤ lim.word :=
      hScalars _ (by simp only [SelectorTileArena.headerScalars,List.mem_cons]; tauto)
    have hw19 : |((p.zero : ℕ) : ℤ)| ≤ lim.word :=
      hScalars _ (by simp only [SelectorTileArena.headerScalars,List.mem_cons]; tauto)
    have hw20 : |((p.power : ℕ) : ℤ)| ≤ lim.word :=
      hScalars _ (by simp only [SelectorTileArena.headerScalars,List.mem_cons]; tauto)
    have hw21 : |((p.records : ℕ) : ℤ)| ≤ lim.word :=
      hScalars _ (by simp only [SelectorTileArena.headerScalars,List.mem_cons]; tauto)
    have hw22 : |(((p.leftPhase h).outputStart : ℕ) : ℤ)| ≤ lim.word :=
      hScalars _ (by simp only [SelectorTileArena.headerScalars,List.mem_cons]; tauto)
    have hw23 : |(((p.rightPhase h).outputStart : ℕ) : ℤ)| ≤ lim.word :=
      hScalars _ (by simp only [SelectorTileArena.headerScalars,List.mem_cons]; tauto)
    have hw24 : |((p.rank^p.depth : ℕ) : ℤ)| ≤ lim.word :=
      hScalars _ (by simp only [SelectorTileArena.headerScalars,List.mem_cons]; tauto)
    have hPow : (p.rank : ℤ)^p.depth ≤ lim.word := by
      exact_mod_cast (le_abs_self _).trans hw24
    refine ⟨?_,?_⟩
    · interval_cases i <;>
        light_side [h2qtMetaFields,SelectorTileArena.headerScalars]
    · interval_cases i <;>
        first | rfl | simp [h2qtMetaFields,SelectorTileArena.headerScalars,
          SelectorTileArena.packedMetadata,SelectorTileArena.leftHeader,SelectorTileArena.rightHeader,
          SelectorTileArena.productsHeader,SelectorTileArena.outputHeader,SelectorGeneratorConfig.descriptorWithPointer,
          SelectorGeneratorConfig.descriptor,selectorProductDescriptorWords,SelectorTileMetadataLayout.leftPointer,
          SelectorTileMetadataLayout.rightPointer,SelectorTileMetadataLayout.outputPointer] <;> try rfl
  refine (selectorArenaEmit_ends (p.headerScalars h ++ [(org : ℤ)]) (v 0 +' v 25)
    (org+p.metadata.start) 0 h2qtMetaFields (p.packedMetadata h) μ hlen
    (by simpa only [hfLen,add_zero] using hRoom) hw hBase hWords).mono le_rfl ?_
  intro out ho
  simpa only [hfLen,add_zero] using ho


def h2qtPlaceBody (pEmit : ℕ) : Stmt :=
  .set 7 (v 2 *' v 3) ;;
  .set 8 (v 3 *' v 4) ;;
  .set 9 (v 2 *' v 4) ;;
  .set 10 (M (v 6 +' k 1)) ;;
  .set 11 (M (v 6 +' k 2)) ;;
  .set 12 (M (v 6 +' k 4)) ;;
  .set 13 (M (v 6 +' k 5)) ;;
  .set 14 (M (v 6)) ;;
  .set 15 (M (v 6 +' k 8)) ;;
  .set 16 (v 0 +' k 1) ;;
  .set 17 (v 16 +' k 1) ;;
  .set 18 (v 17 +' v 5 *' v 7) ;;
  .set 19 (v 18 +' v 5 *' v 8) ;;
  .set 20 (v 19 +' v 9 *' v 5) ;;
  .set 21 (v 20 +' k 51) ;;
  .set 22 (v 21 +' v 10) ;;
  .set 23 (v 22 +' v 12) ;;
  .set 24 (v 23 +' v 11) ;;
  .set 25 (v 24 +' v 13) ;;
  .set 26 (v 25 +' v 14) ;;
  .set 27 (v 26 +' v 15) ;;
  .set 28 (v 27 +' v 1) ;;
  .set 29 (v 28 +' v 1) ;;
  .set 30 (v 29 +' v 1) ;;
  .set 31 (v 30 +' k 6 *' (k 2 *' v 1 +' k 1)) ;;
  .set 32 (v 24 -' v 14) ;;
  .set 33 (v 25 -' v 14) ;;
  .set 34 (M (v 6 +' k 9)) ;;
  .call pEmit [v 20,v 16,v 23,v 21,v 24,v 22,v 26,v 25,v 1,v 30,v 28,v 29,
    v 7,v 8,v 9,v 5,v 17,v 18,v 19,v 0,v 27,v 31,v 32,v 33,v 14,v 34] 0

theorem h2qt_shapeLimit (p : SelectorTileArena) : p.metadata.start+51 ≤ p.endAddress := by
  simp only [SelectorTileArena.endAddress, SelectorTileArena.records, SelectorTileArena.stack, SelectorTileArena.offset, SelectorTileArena.space, SelectorTileArena.power, SelectorTileArena.outputWork, SelectorTileArena.products, SelectorTileArena.rightWork, SelectorTileArena.leftWork,
    SelectorTileArena.rightInput, SelectorTileArena.leftInput, SelectorTileArena.metadata, SelectorTileArena.leftCoef, SelectorTileArena.rightCoef, SelectorTileArena.outCoef, SelectorTileMetadataLayout.limit]
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
/-- From the nine generated shape words, the fixed program computes all
arena addresses and emits the descriptor used by the runtime dispatcher. -/
theorem h2qt_place_meets {w : ℕ} {lim : Limits} {P : Program}
    {d entry pEmit scratch : ℕ} {μ : ℕ → ℤ} (p : SelectorTileArena) (h : p.Fits w) (org : ℕ)
    (hentry : P[entry]? = some (h2qtPlaceBody pEmit))
    (hEmit : P[pEmit]? = some h2qtMetaEmitBody)
    (hShapes : Seg μ scratch p.shapeWords) (hOrg : μ (scratch+9) = org)
    (hScratch : scratch+10 ≤ lim.space)
    (hArena : p.endAddress ≤ lim.space) (hRoomOrg : org+p.metadata.start+51 ≤ lim.space)
    (hw : (lim.space : ℤ) ≤ lim.word) (hDepth : d < lim.depth) :
    Meets lim P entry d [p.start,p.depth,p.rows,p.inner,p.cols,p.rank,scratch] μ
      (h2qtMetaTime+270) fun _ out =>
      Seg out (org+p.metadata.start) (p.packedMetadata h) ∧
        SameOutside μ out (org+p.metadata.start) 51 := by
  apply Meets.of_body hentry
  unfold h2qtPlaceBody
  have hEnd : (p.endAddress : ℤ) ≤ lim.word := (by exact_mod_cast hArena :
    (p.endAddress : ℤ) ≤ (lim.space : ℤ)).trans hw
  have hRoom := (h2qt_shapeLimit p).trans hArena
  have hL : p.leftWidth ≤ p.endAddress := by simp [SelectorTileArena.endAddress]; omega
  have hR : p.rightWidth ≤ p.endAddress := by simp [SelectorTileArena.endAddress]; omega
  have hO : p.outWidth ≤ p.endAddress := by simp [SelectorTileArena.endAddress]; omega
  have hRows := Nat.le_mul_of_pos_right p.rows h.inner
  have hInner := Nat.le_mul_of_pos_left p.inner h.rows
  have hCols := Nat.le_mul_of_pos_left p.cols h.inner
  have hRank : p.rank ≤ p.endAddress := by simp [SelectorTileArena.endAddress]; omega
  have hDepthNat : p.depth ≤ p.endAddress := by simp [SelectorTileArena.endAddress,SelectorTileArena.records,
    SelectorTileArena.stack,SelectorTileArena.offset]; omega
  have hLeftOutput : (p.leftPhase h).outputStart+p.rank^p.depth = p.rightWork := by
    change p.leftWork+selectorTraceOffset p.rank p.leftWidth p.depth+p.rank^p.depth = p.rightWork
    unfold SelectorTileArena.rightWork
    cases p.depth <;> simp [selectorTraceOffset,selectorTraceSpace,Nat.add_assoc]
  have hRightOutput : (p.rightPhase h).outputStart+p.rank^p.depth = p.products := by
    change p.rightWork+selectorTraceOffset p.rank p.rightWidth p.depth+p.rank^p.depth = p.products
    unfold SelectorTileArena.products
    cases p.depth <;> simp [selectorTraceOffset,selectorTraceSpace,Nat.add_assoc]
  have hRoomInt : (p.metadata.start : ℤ)+51 ≤ lim.word := by omega
  have hb10 : (p.leftWidth^p.depth : ℕ) ≤ p.endAddress := by
    simp only [SelectorTileArena.endAddress, SelectorTileArena.records, SelectorTileArena.stack, SelectorTileArena.offset, SelectorTileArena.space, SelectorTileArena.power, SelectorTileArena.outputWork, SelectorTileArena.products, SelectorTileArena.rightWork, SelectorTileArena.leftWork,
    SelectorTileArena.rightInput, SelectorTileArena.leftInput, SelectorTileArena.metadata, SelectorTileArena.leftCoef, SelectorTileArena.rightCoef, SelectorTileArena.outCoef, SelectorTileMetadataLayout.limit, SelectorTileArena.temp]
    omega
  have hb11 : (selectorTraceSpace p.rank p.leftWidth p.depth : ℕ) ≤ p.endAddress := by
    simp only [SelectorTileArena.endAddress, SelectorTileArena.records, SelectorTileArena.stack, SelectorTileArena.offset, SelectorTileArena.space, SelectorTileArena.power, SelectorTileArena.outputWork, SelectorTileArena.products, SelectorTileArena.rightWork, SelectorTileArena.leftWork,
    SelectorTileArena.rightInput, SelectorTileArena.leftInput, SelectorTileArena.metadata, SelectorTileArena.leftCoef, SelectorTileArena.rightCoef, SelectorTileArena.outCoef, SelectorTileMetadataLayout.limit, SelectorTileArena.temp]
    omega
  have hb12 : (p.rightWidth^p.depth : ℕ) ≤ p.endAddress := by
    simp only [SelectorTileArena.endAddress, SelectorTileArena.records, SelectorTileArena.stack, SelectorTileArena.offset, SelectorTileArena.space, SelectorTileArena.power, SelectorTileArena.outputWork, SelectorTileArena.products, SelectorTileArena.rightWork, SelectorTileArena.leftWork,
    SelectorTileArena.rightInput, SelectorTileArena.leftInput, SelectorTileArena.metadata, SelectorTileArena.leftCoef, SelectorTileArena.rightCoef, SelectorTileArena.outCoef, SelectorTileMetadataLayout.limit, SelectorTileArena.temp]
    omega
  have hb13 : (selectorTraceSpace p.rank p.rightWidth p.depth : ℕ) ≤ p.endAddress := by
    simp only [SelectorTileArena.endAddress, SelectorTileArena.records, SelectorTileArena.stack, SelectorTileArena.offset, SelectorTileArena.space, SelectorTileArena.power, SelectorTileArena.outputWork, SelectorTileArena.products, SelectorTileArena.rightWork, SelectorTileArena.leftWork,
    SelectorTileArena.rightInput, SelectorTileArena.leftInput, SelectorTileArena.metadata, SelectorTileArena.leftCoef, SelectorTileArena.rightCoef, SelectorTileArena.outCoef, SelectorTileMetadataLayout.limit, SelectorTileArena.temp]
    omega
  have hb15 : (selectorTraceSpace p.outWidth p.rank p.depth : ℕ) ≤ p.endAddress := by
    simp only [SelectorTileArena.endAddress, SelectorTileArena.records, SelectorTileArena.stack, SelectorTileArena.offset, SelectorTileArena.space, SelectorTileArena.power, SelectorTileArena.outputWork, SelectorTileArena.products, SelectorTileArena.rightWork, SelectorTileArena.leftWork,
    SelectorTileArena.rightInput, SelectorTileArena.leftInput, SelectorTileArena.metadata, SelectorTileArena.leftCoef, SelectorTileArena.rightCoef, SelectorTileArena.outCoef, SelectorTileMetadataLayout.limit, SelectorTileArena.temp]
    omega
  have hb16 : (p.temp : ℕ) ≤ p.endAddress := by
    simp only [SelectorTileArena.endAddress, SelectorTileArena.records, SelectorTileArena.stack, SelectorTileArena.offset, SelectorTileArena.space, SelectorTileArena.power, SelectorTileArena.outputWork, SelectorTileArena.products, SelectorTileArena.rightWork, SelectorTileArena.leftWork,
    SelectorTileArena.rightInput, SelectorTileArena.leftInput, SelectorTileArena.metadata, SelectorTileArena.leftCoef, SelectorTileArena.rightCoef, SelectorTileArena.outCoef, SelectorTileMetadataLayout.limit, SelectorTileArena.temp]
    omega
  have hb17 : (p.leftCoef : ℕ) ≤ p.endAddress := by
    simp only [SelectorTileArena.endAddress, SelectorTileArena.records, SelectorTileArena.stack, SelectorTileArena.offset, SelectorTileArena.space, SelectorTileArena.power, SelectorTileArena.outputWork, SelectorTileArena.products, SelectorTileArena.rightWork, SelectorTileArena.leftWork,
    SelectorTileArena.rightInput, SelectorTileArena.leftInput, SelectorTileArena.metadata, SelectorTileArena.leftCoef, SelectorTileArena.rightCoef, SelectorTileArena.outCoef, SelectorTileMetadataLayout.limit, SelectorTileArena.temp]
    omega
  have hb18 : (p.rightCoef : ℕ) ≤ p.endAddress := by
    simp only [SelectorTileArena.endAddress, SelectorTileArena.records, SelectorTileArena.stack, SelectorTileArena.offset, SelectorTileArena.space, SelectorTileArena.power, SelectorTileArena.outputWork, SelectorTileArena.products, SelectorTileArena.rightWork, SelectorTileArena.leftWork,
    SelectorTileArena.rightInput, SelectorTileArena.leftInput, SelectorTileArena.metadata, SelectorTileArena.leftCoef, SelectorTileArena.rightCoef, SelectorTileArena.outCoef, SelectorTileMetadataLayout.limit, SelectorTileArena.temp]
    omega
  have hb19 : (p.outCoef : ℕ) ≤ p.endAddress := by
    simp only [SelectorTileArena.endAddress, SelectorTileArena.records, SelectorTileArena.stack, SelectorTileArena.offset, SelectorTileArena.space, SelectorTileArena.power, SelectorTileArena.outputWork, SelectorTileArena.products, SelectorTileArena.rightWork, SelectorTileArena.leftWork,
    SelectorTileArena.rightInput, SelectorTileArena.leftInput, SelectorTileArena.metadata, SelectorTileArena.leftCoef, SelectorTileArena.rightCoef, SelectorTileArena.outCoef, SelectorTileMetadataLayout.limit, SelectorTileArena.temp]
    omega
  have hb20 : (p.metadata.start : ℕ) ≤ p.endAddress := by
    simp only [SelectorTileArena.endAddress, SelectorTileArena.records, SelectorTileArena.stack, SelectorTileArena.offset, SelectorTileArena.space, SelectorTileArena.power, SelectorTileArena.outputWork, SelectorTileArena.products, SelectorTileArena.rightWork, SelectorTileArena.leftWork,
    SelectorTileArena.rightInput, SelectorTileArena.leftInput, SelectorTileArena.metadata, SelectorTileArena.leftCoef, SelectorTileArena.rightCoef, SelectorTileArena.outCoef, SelectorTileMetadataLayout.limit, SelectorTileArena.temp]
    omega
  have hb21 : (p.leftInput : ℕ) ≤ p.endAddress := by
    simp only [SelectorTileArena.endAddress, SelectorTileArena.records, SelectorTileArena.stack, SelectorTileArena.offset, SelectorTileArena.space, SelectorTileArena.power, SelectorTileArena.outputWork, SelectorTileArena.products, SelectorTileArena.rightWork, SelectorTileArena.leftWork,
    SelectorTileArena.rightInput, SelectorTileArena.leftInput, SelectorTileArena.metadata, SelectorTileArena.leftCoef, SelectorTileArena.rightCoef, SelectorTileArena.outCoef, SelectorTileMetadataLayout.limit, SelectorTileArena.temp]
    omega
  have hb22 : (p.rightInput : ℕ) ≤ p.endAddress := by
    simp only [SelectorTileArena.endAddress, SelectorTileArena.records, SelectorTileArena.stack, SelectorTileArena.offset, SelectorTileArena.space, SelectorTileArena.power, SelectorTileArena.outputWork, SelectorTileArena.products, SelectorTileArena.rightWork, SelectorTileArena.leftWork,
    SelectorTileArena.rightInput, SelectorTileArena.leftInput, SelectorTileArena.metadata, SelectorTileArena.leftCoef, SelectorTileArena.rightCoef, SelectorTileArena.outCoef, SelectorTileMetadataLayout.limit, SelectorTileArena.temp]
    omega
  have hb23 : (p.leftWork : ℕ) ≤ p.endAddress := by
    simp only [SelectorTileArena.endAddress, SelectorTileArena.records, SelectorTileArena.stack, SelectorTileArena.offset, SelectorTileArena.space, SelectorTileArena.power, SelectorTileArena.outputWork, SelectorTileArena.products, SelectorTileArena.rightWork, SelectorTileArena.leftWork,
    SelectorTileArena.rightInput, SelectorTileArena.leftInput, SelectorTileArena.metadata, SelectorTileArena.leftCoef, SelectorTileArena.rightCoef, SelectorTileArena.outCoef, SelectorTileMetadataLayout.limit, SelectorTileArena.temp]
    omega
  have hb24 : (p.rightWork : ℕ) ≤ p.endAddress := by
    simp only [SelectorTileArena.endAddress, SelectorTileArena.records, SelectorTileArena.stack, SelectorTileArena.offset, SelectorTileArena.space, SelectorTileArena.power, SelectorTileArena.outputWork, SelectorTileArena.products, SelectorTileArena.rightWork, SelectorTileArena.leftWork,
    SelectorTileArena.rightInput, SelectorTileArena.leftInput, SelectorTileArena.metadata, SelectorTileArena.leftCoef, SelectorTileArena.rightCoef, SelectorTileArena.outCoef, SelectorTileMetadataLayout.limit, SelectorTileArena.temp]
    omega
  have hb25 : (p.products : ℕ) ≤ p.endAddress := by
    simp only [SelectorTileArena.endAddress, SelectorTileArena.records, SelectorTileArena.stack, SelectorTileArena.offset, SelectorTileArena.space, SelectorTileArena.power, SelectorTileArena.outputWork, SelectorTileArena.products, SelectorTileArena.rightWork, SelectorTileArena.leftWork,
    SelectorTileArena.rightInput, SelectorTileArena.leftInput, SelectorTileArena.metadata, SelectorTileArena.leftCoef, SelectorTileArena.rightCoef, SelectorTileArena.outCoef, SelectorTileMetadataLayout.limit, SelectorTileArena.temp]
    omega
  have hb26 : (p.outputWork : ℕ) ≤ p.endAddress := by
    simp only [SelectorTileArena.endAddress, SelectorTileArena.records, SelectorTileArena.stack, SelectorTileArena.offset, SelectorTileArena.space, SelectorTileArena.power, SelectorTileArena.outputWork, SelectorTileArena.products, SelectorTileArena.rightWork, SelectorTileArena.leftWork,
    SelectorTileArena.rightInput, SelectorTileArena.leftInput, SelectorTileArena.metadata, SelectorTileArena.leftCoef, SelectorTileArena.rightCoef, SelectorTileArena.outCoef, SelectorTileMetadataLayout.limit, SelectorTileArena.temp]
    omega
  have hb27 : (p.power : ℕ) ≤ p.endAddress := by
    simp only [SelectorTileArena.endAddress, SelectorTileArena.records, SelectorTileArena.stack, SelectorTileArena.offset, SelectorTileArena.space, SelectorTileArena.power, SelectorTileArena.outputWork, SelectorTileArena.products, SelectorTileArena.rightWork, SelectorTileArena.leftWork,
    SelectorTileArena.rightInput, SelectorTileArena.leftInput, SelectorTileArena.metadata, SelectorTileArena.leftCoef, SelectorTileArena.rightCoef, SelectorTileArena.outCoef, SelectorTileMetadataLayout.limit, SelectorTileArena.temp]
    omega
  have hb28 : (p.space : ℕ) ≤ p.endAddress := by
    simp only [SelectorTileArena.endAddress, SelectorTileArena.records, SelectorTileArena.stack, SelectorTileArena.offset, SelectorTileArena.space, SelectorTileArena.power, SelectorTileArena.outputWork, SelectorTileArena.products, SelectorTileArena.rightWork, SelectorTileArena.leftWork,
    SelectorTileArena.rightInput, SelectorTileArena.leftInput, SelectorTileArena.metadata, SelectorTileArena.leftCoef, SelectorTileArena.rightCoef, SelectorTileArena.outCoef, SelectorTileMetadataLayout.limit, SelectorTileArena.temp]
    omega
  have hb29 : (p.offset : ℕ) ≤ p.endAddress := by
    simp only [SelectorTileArena.endAddress, SelectorTileArena.records, SelectorTileArena.stack, SelectorTileArena.offset, SelectorTileArena.space, SelectorTileArena.power, SelectorTileArena.outputWork, SelectorTileArena.products, SelectorTileArena.rightWork, SelectorTileArena.leftWork,
    SelectorTileArena.rightInput, SelectorTileArena.leftInput, SelectorTileArena.metadata, SelectorTileArena.leftCoef, SelectorTileArena.rightCoef, SelectorTileArena.outCoef, SelectorTileMetadataLayout.limit, SelectorTileArena.temp]
    omega
  have hb30 : (p.stack : ℕ) ≤ p.endAddress := by
    simp only [SelectorTileArena.endAddress, SelectorTileArena.records, SelectorTileArena.stack, SelectorTileArena.offset, SelectorTileArena.space, SelectorTileArena.power, SelectorTileArena.outputWork, SelectorTileArena.products, SelectorTileArena.rightWork, SelectorTileArena.leftWork,
    SelectorTileArena.rightInput, SelectorTileArena.leftInput, SelectorTileArena.metadata, SelectorTileArena.leftCoef, SelectorTileArena.rightCoef, SelectorTileArena.outCoef, SelectorTileMetadataLayout.limit, SelectorTileArena.temp]
    omega
  have hb31 : (p.records : ℕ) ≤ p.endAddress := by
    simp only [SelectorTileArena.endAddress, SelectorTileArena.records, SelectorTileArena.stack, SelectorTileArena.offset, SelectorTileArena.space, SelectorTileArena.power, SelectorTileArena.outputWork, SelectorTileArena.products, SelectorTileArena.rightWork, SelectorTileArena.leftWork,
    SelectorTileArena.rightInput, SelectorTileArena.leftInput, SelectorTileArena.metadata, SelectorTileArena.leftCoef, SelectorTileArena.rightCoef, SelectorTileArena.outCoef, SelectorTileMetadataLayout.limit, SelectorTileArena.temp]
    omega
  have hb14 : p.rank^p.depth ≤ p.endAddress := by omega
  have hb32 : (p.leftPhase h).outputStart ≤ p.endAddress := by omega
  have hb33 : (p.rightPhase h).outputStart ≤ p.endAddress := by omega
  have hRec : 6*(2*p.depth+1) ≤ p.endAddress := by simp [SelectorTileArena.endAddress,SelectorTileArena.records]; omega
  have shape10 := hShapes 1 (by simp)
  change μ (scratch+1) = ((p.leftWidth^p.depth : ℕ) : ℤ) at shape10
  have shape11 := hShapes 2 (by simp)
  change μ (scratch+2) = ((selectorTraceSpace p.rank p.leftWidth p.depth : ℕ) : ℤ) at shape11
  have shape12 := hShapes 4 (by simp)
  change μ (scratch+4) = ((p.rightWidth^p.depth : ℕ) : ℤ) at shape12
  have shape13 := hShapes 5 (by simp)
  change μ (scratch+5) = ((selectorTraceSpace p.rank p.rightWidth p.depth : ℕ) : ℤ) at shape13
  have shape14 := hShapes 0 (by simp)
  change μ (scratch+0) = ((p.rank^p.depth : ℕ) : ℤ) at shape14
  have shape15 := hShapes 8 (by simp)
  change μ (scratch+8) = ((selectorTraceSpace p.outWidth p.rank p.depth : ℕ) : ℤ) at shape15
  simp only [add_zero] at shape14
  have asWord (n : ℕ) (hn : n ≤ p.endAddress) : (n : ℤ) ≤ lim.word := by omega
  have hw7 : (p.rows : ℤ)*p.inner ≤ lim.word := by exact_mod_cast asWord _ hL
  have hw8 : (p.inner : ℤ)*p.cols ≤ lim.word := by exact_mod_cast asWord _ hR
  have hw9 : (p.rows : ℤ)*p.cols ≤ lim.word := by exact_mod_cast asWord _ hO
  have hN7 : (0 : ℤ) ≤ (p.rows : ℤ)*p.inner := by positivity
  have hN8 : (0 : ℤ) ≤ (p.inner : ℤ)*p.cols := by positivity
  have hN9 : (0 : ℤ) ≤ (p.rows : ℤ)*p.cols := by positivity
  have hpL' : p.rank*p.leftWidth ≤ p.endAddress := by
    have hL : p.rank*p.leftWidth ≤ p.rightCoef := Nat.le_add_left _ _
    exact hL.trans hb18
  have hpR' : p.rank*p.rightWidth ≤ p.endAddress := by
    have hR : p.rank*p.rightWidth ≤ p.outCoef := Nat.le_add_left _ _
    exact hR.trans hb19
  have hpO' : p.outWidth*p.rank ≤ p.endAddress := by
    have hO : p.outWidth*p.rank ≤ p.metadata.start := Nat.le_add_left _ _
    exact hO.trans hb20
  have hpL : (p.rank : ℤ)*p.leftWidth ≤ lim.word := by exact_mod_cast asWord _ hpL'
  have hpR : (p.rank : ℤ)*p.rightWidth ≤ lim.word := by exact_mod_cast asWord _ hpR'
  have hpO : (p.outWidth : ℤ)*p.rank ≤ lim.word := by exact_mod_cast asWord _ hpO'
  have hPL : (0 : ℤ) ≤ (p.rank : ℤ)*p.leftWidth := by positivity
  have hPR : (0 : ℤ) ≤ (p.rank : ℤ)*p.rightWidth := by positivity
  have hPO : (0 : ℤ) ≤ (p.outWidth : ℤ)*p.rank := by positivity
  have hRecW : (6 : ℤ)*(2*p.depth+1) ≤ lim.word := by exact_mod_cast asWord _ hRec
  have hRecN : 0 ≤ (6 : ℤ)*(2*p.depth+1) := by positivity
  have hRecMid : (2 : ℤ)*p.depth+1 ≤ lim.word := by omega
  have hLeftEq : ((p.leftPhase h).outputStart : ℤ)+(p.rank : ℤ)^p.depth = p.rightWork := by
    exact_mod_cast hLeftOutput
  have hRightEq : ((p.rightPhase h).outputStart : ℤ)+(p.rank : ℤ)^p.depth = p.products := by
    exact_mod_cast hRightOutput
  have hw32 := asWord _ hb32
  have hw33 := asWord _ hb33
  have hwLPower : (p.leftWidth : ℤ)^p.depth ≤ lim.word := by exact_mod_cast asWord _ hb10
  have hwRPower : (p.rightWidth : ℤ)^p.depth ≤ lim.word := by exact_mod_cast asWord _ hb12
  have hwRankPower : (p.rank : ℤ)^p.depth ≤ lim.word := by exact_mod_cast asWord _ hb14
  have hNLPower : (0 : ℤ) ≤ (p.leftWidth : ℤ)^p.depth := by positivity
  have hNRPower : (0 : ℤ) ≤ (p.rightWidth : ℤ)^p.depth := by positivity
  have hNRankPower : (0 : ℤ) ≤ (p.rank : ℤ)^p.depth := by positivity
  simp only [Nat.cast_pow] at shape10 shape12 shape14
  have hwGeom16 := asWord _ hb16
  simp only [SelectorTileArena.temp,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hwGeom16
  have hwGeom17 := asWord _ hb17
  simp only [SelectorTileArena.leftCoef,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hwGeom17
  have hwGeom18 := asWord _ hb18
  simp only [SelectorTileArena.rightCoef,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hwGeom18
  have hwGeom19 := asWord _ hb19
  simp only [SelectorTileArena.outCoef,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hwGeom19
  have hwGeom20 := asWord _ hb20
  simp only [SelectorTileArena.metadata,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hwGeom20
  have hwGeom21 := asWord _ hb21
  simp only [SelectorTileArena.leftInput,SelectorTileMetadataLayout.limit,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hwGeom21
  have hwGeom22 := asWord _ hb22
  simp only [SelectorTileArena.rightInput,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hwGeom22
  have hwGeom23 := asWord _ hb23
  simp only [SelectorTileArena.leftWork,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hwGeom23
  have hwGeom24 := asWord _ hb24
  simp only [SelectorTileArena.rightWork,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hwGeom24
  have hwGeom25 := asWord _ hb25
  simp only [SelectorTileArena.products,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hwGeom25
  have hwGeom26 := asWord _ hb26
  simp only [SelectorTileArena.outputWork,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hwGeom26
  have hwGeom27 := asWord _ hb27
  simp only [SelectorTileArena.power,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hwGeom27
  have hwGeom28 := asWord _ hb28
  simp only [SelectorTileArena.space,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hwGeom28
  have hwGeom29 := asWord _ hb29
  simp only [SelectorTileArena.offset,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hwGeom29
  have hwGeom30 := asWord _ hb30
  simp only [SelectorTileArena.stack,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hwGeom30
  have hwGeom31 := asWord _ hb31
  simp only [SelectorTileArena.records,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hwGeom31
  have hScratch2 : ((scratch : ℤ)+2).toNat = scratch+2 := by omega
  have hScratch4 : ((scratch : ℤ)+4).toNat = scratch+4 := by omega
  have hScratch5 : ((scratch : ℤ)+5).toNat = scratch+5 := by omega
  have hScratch8 : ((scratch : ℤ)+8).toNat = scratch+8 := by omega
  light_set ((p.leftWidth : ℕ) : ℤ) using Nat.cast_add,Nat.cast_mul,SelectorTileArena.leftWidth
  light_set ((p.rightWidth : ℕ) : ℤ) using Nat.cast_add,Nat.cast_mul,SelectorTileArena.rightWidth
  light_set ((p.outWidth : ℕ) : ℤ) using Nat.cast_add,Nat.cast_mul,SelectorTileArena.outWidth
  light_set ((p.leftWidth^p.depth : ℕ) : ℤ) using Nat.cast_add,Nat.cast_mul
  light_set ((selectorTraceSpace p.rank p.leftWidth p.depth : ℕ) : ℤ) using Nat.cast_add,Nat.cast_mul,hScratch2
  light_set ((p.rightWidth^p.depth : ℕ) : ℤ) using Nat.cast_add,Nat.cast_mul,hScratch4
  light_set ((selectorTraceSpace p.rank p.rightWidth p.depth : ℕ) : ℤ) using Nat.cast_add,Nat.cast_mul,hScratch5
  light_set ((p.rank^p.depth : ℕ) : ℤ) using Nat.cast_add,Nat.cast_mul
  light_set ((selectorTraceSpace p.outWidth p.rank p.depth : ℕ) : ℤ) using Nat.cast_add,Nat.cast_mul,hScratch8
  light_set ((p.temp : ℕ) : ℤ) using Nat.cast_add,Nat.cast_mul,SelectorTileArena.temp
  light_set ((p.leftCoef : ℕ) : ℤ) using Nat.cast_add,Nat.cast_mul,SelectorTileArena.leftCoef,SelectorTileArena.temp
  light_set ((p.rightCoef : ℕ) : ℤ) using Nat.cast_add,Nat.cast_mul,SelectorTileArena.rightCoef
  light_set ((p.outCoef : ℕ) : ℤ) using Nat.cast_add,Nat.cast_mul,SelectorTileArena.outCoef
  light_set ((p.metadata.start : ℕ) : ℤ) using Nat.cast_add,Nat.cast_mul,SelectorTileArena.metadata
  light_set ((p.leftInput : ℕ) : ℤ) using Nat.cast_add,Nat.cast_mul,SelectorTileArena.leftInput,SelectorTileMetadataLayout.limit
  light_set ((p.rightInput : ℕ) : ℤ) using Nat.cast_add,Nat.cast_mul,SelectorTileArena.rightInput
  light_set ((p.leftWork : ℕ) : ℤ) using Nat.cast_add,Nat.cast_mul,SelectorTileArena.leftWork
  light_set ((p.rightWork : ℕ) : ℤ) using Nat.cast_add,Nat.cast_mul,SelectorTileArena.rightWork
  light_set ((p.products : ℕ) : ℤ) using Nat.cast_add,Nat.cast_mul,SelectorTileArena.products
  light_set ((p.outputWork : ℕ) : ℤ) using Nat.cast_add,Nat.cast_mul,SelectorTileArena.outputWork
  light_set ((p.power : ℕ) : ℤ) using Nat.cast_add,Nat.cast_mul,SelectorTileArena.power
  light_set ((p.space : ℕ) : ℤ) using Nat.cast_add,Nat.cast_mul,SelectorTileArena.space
  light_set ((p.offset : ℕ) : ℤ) using Nat.cast_add,Nat.cast_mul,SelectorTileArena.offset
  light_set ((p.stack : ℕ) : ℤ) using Nat.cast_add,Nat.cast_mul,SelectorTileArena.stack
  light_set ((p.records : ℕ) : ℤ) using Nat.cast_add,Nat.cast_mul,SelectorTileArena.records
  light_set (((p.leftPhase h).outputStart : ℕ) : ℤ) using Nat.cast_add,Nat.cast_mul
  light_set (((p.rightPhase h).outputStart : ℕ) : ℤ) using Nat.cast_add,Nat.cast_mul
  have hScalars : ∀ x ∈ p.headerScalars h, |x| ≤ lim.word := by
    intro x hx
    simp only [SelectorTileArena.headerScalars,List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [SelectorTileArena.zero] <;> omega
  have hScratch9 : ((scratch : ℤ)+9).toNat = scratch+9 := by omega
  have hOrgW : (org : ℤ) ≤ lim.word := by
    have : ((org : ℕ) : ℤ) ≤ (lim.space : ℤ) := by exact_mod_cast (by omega : org ≤ lim.space)
    omega
  light_set (org : ℤ) using hScratch9,hOrg
  refine Ends.callTo (h2qt_metaEmit_meets p h org hEmit hRoomOrg hw hScalars) ?_ ?_ hDepth ?_
  · intro _ _ hh
    exact hh
  · light_side [SelectorTileArena.headerScalars,SelectorTileArena.zero]
  · light_time


set_option maxRecDepth 4096 in
theorem h2qt_gen_meets {w : ℕ} {lim : Limits} {P : Program}
    {d entry pShapes pShape pPlace pEmit scratch : ℕ} {μ : ℕ → ℤ}
    (p : SelectorTileArena) (h : p.Fits w) (org : ℕ)
    (hentry : P[entry]? = some (selectorArenaGenerateMetadataBody pShapes pPlace))
    (hShapes : P[pShapes]? = some (selectorArenaShapesBody pShape))
    (hShape : P[pShape]? = some selectorArenaShapeBody)
    (hPlace : P[pPlace]? = some (h2qtPlaceBody pEmit))
    (hEmit : P[pEmit]? = some h2qtMetaEmitBody)
    (hOrg : μ (scratch+9) = org)
    (hScratch : scratch+10 ≤ lim.space) (hArena : p.endAddress ≤ lim.space)
    (hRoomOrg : org+p.metadata.start+51 ≤ lim.space)
    (hw : (lim.space : ℤ) ≤ lim.word) (hDepth : d+1 < lim.depth) :
    Meets lim P entry d [p.start,p.depth,p.rows,p.inner,p.cols,p.rank,scratch] μ
      (3*selectorArenaShapeTime p.depth+h2qtMetaTime+470) fun _ out =>
      Seg out (org+p.metadata.start) (p.packedMetadata h) ∧
      ∀ z, Outside scratch 9 z → Outside (org+p.metadata.start) 51 z → out z = μ z := by
  apply Meets.of_body hentry
  unfold selectorArenaGenerateMetadataBody
  have hEnd : (p.endAddress : ℤ) ≤ lim.word := by omega
  have hn : p.depth ≤ p.endAddress := by
    simp [SelectorTileArena.endAddress,SelectorTileArena.records,SelectorTileArena.stack,SelectorTileArena.offset]
    omega
  have hrank : p.rank ≤ p.endAddress := by simp [SelectorTileArena.endAddress]; omega
  have hleft : p.leftWidth ≤ p.endAddress := by simp [SelectorTileArena.endAddress]; omega
  have hright : p.rightWidth ≤ p.endAddress := by simp [SelectorTileArena.endAddress]; omega
  have hout : p.outWidth ≤ p.endAddress := by simp [SelectorTileArena.endAddress]; omega
  have hRows := Nat.le_mul_of_pos_right p.rows h.inner
  have hInner := Nat.le_mul_of_pos_left p.inner h.rows
  have hCols := Nat.le_mul_of_pos_left p.cols h.inner
  have hRankPow : p.rank^p.depth ≤ p.endAddress := by
    simp [SelectorTileArena.endAddress,SelectorTileArena.records,SelectorTileArena.stack,SelectorTileArena.offset,
      SelectorTileArena.space,SelectorTileArena.power,SelectorTileArena.outputWork]
    omega
  have hOutPow : p.outWidth^p.depth ≤ selectorTraceSpace p.outWidth p.rank p.depth := by
    cases p.depth <;> simp [selectorTraceSpace]
  have hTotals : p.leftWidth^p.depth ≤ p.endAddress ∧ p.rightWidth^p.depth ≤ p.endAddress ∧
      selectorTraceSpace p.rank p.leftWidth p.depth ≤ p.endAddress ∧
      selectorTraceSpace p.rank p.rightWidth p.depth ≤ p.endAddress ∧
      selectorTraceSpace p.outWidth p.rank p.depth ≤ p.endAddress := by
    simp [SelectorTileArena.endAddress,SelectorTileArena.records,SelectorTileArena.stack,SelectorTileArena.offset,
      SelectorTileArena.space,SelectorTileArena.power,SelectorTileArena.outputWork,SelectorTileArena.products,
      SelectorTileArena.rightWork,SelectorTileArena.leftWork,SelectorTileArena.rightInput]
    omega
  obtain ⟨hlp,hrp,htl,htr,hto⟩ := hTotals
  have asWord (n : ℕ) (hn : n ≤ p.endAddress) : (n : ℤ) ≤ lim.word := by omega
  have hpRank : (p.rank : ℤ)^p.depth ≤ lim.word := by exact_mod_cast asWord _ hRankPow
  have hpL : (p.leftWidth : ℤ)^p.depth ≤ lim.word := by exact_mod_cast asWord _ hlp
  have hpR : (p.rightWidth : ℤ)^p.depth ≤ lim.word := by exact_mod_cast asWord _ hrp
  have hpONat : p.outWidth^p.depth ≤ p.endAddress := hOutPow.trans hto
  have hpO : (p.outWidth : ℤ)^p.depth ≤ lim.word := by exact_mod_cast asWord _ hpONat
  have hwL : (p.rows : ℤ)*p.inner ≤ lim.word := by exact_mod_cast asWord _ hleft
  have hwR : (p.inner : ℤ)*p.cols ≤ lim.word := by exact_mod_cast asWord _ hright
  have hwO : (p.rows : ℤ)*p.cols ≤ lim.word := by exact_mod_cast asWord _ hout
  have hLpos : 0 ≤ (p.rows : ℤ)*p.inner := by positivity
  have hRpos : 0 ≤ (p.inner : ℤ)*p.cols := by positivity
  have hOpos : 0 ≤ (p.rows : ℤ)*p.cols := by positivity
  have hValues : ∀ x ∈ p.shapeWords, x ≤ lim.word := by
    intro x hx
    simp only [SelectorTileArena.shapeWords,List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  refine Ends.callToThen (selectorArenaShapes_meets (scratch := scratch) p h hShapes hShape (by omega) hw
    (by omega) (by omega) (by omega) (by omega) (by omega) hValues (by omega)) ?_ ?_ (by omega) ?_
  · rintro _ mid ⟨hShapeWords,hFrame⟩
    have hOrg' : mid (scratch+9) = org := (hFrame _ (Or.inr le_rfl)).trans hOrg
    refine Ends.callTo (h2qt_place_meets p h org hPlace hEmit hShapeWords hOrg'
      hScratch hArena hRoomOrg hw (by omega)) ?_ ?_ (by omega) ?_
    · rintro _ out ⟨hPacked,hPreserved⟩
      exact ⟨hPacked,fun z hs hm => (hPreserved z hm).trans (hFrame z hs)⟩
    · light_side
    · light_time
  · light_side [Nat.cast_mul,SelectorTileArena.leftWidth,SelectorTileArena.rightWidth,SelectorTileArena.outWidth]
  · light_time

end H2QT
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / C5Q_tiles (part d): the code and its leaf procedures

The tile library `h2qtLib menu base`, at relative indices

```
 0 main            5 row writer          10 metadata from shapes
 1 descriptors     6 scatter writer      11 metadata emitter
 2 one job         7 metadata generator  12 menu dispatch chain
 3 image dump      8 shapes              13+i coefficients of menu action i
 4 power of two    9 one shape
```

and the initialized runs (`IMeets`) of the leaf procedures: row, scatter, coefficient install,
the menu chain and the metadata generator (whose second half reads its 9-word scratch).
-/

namespace APSPResearch
namespace Frontier
namespace H2QT

open Light

/-! ## Code -/

/-- Spec-word loads `M (v 0 +' k i)`. -/
def h2qtSpecArgs (idx : List ℕ) : List Expr := idx.map (fun i => M (v 0 +' k i))

/-- One job. Arguments `[spec,scratch,org]`: the 20 raw spec words are at `spec`; every
descriptor is written at `org` plus its raw address (the scratch word `scratch+9` holds `org`
for the metadata generator). -/
def h2qtJobBody (pRow pGen pMenu pScatter : ℕ) : Stmt :=
  .call pRow ((M (v 0 +' k 0) +' v 2) :: h2qtSpecArgs [1,2,3,4,5,6,7,8,9,10,11]) 3 ;;
  .call pGen (h2qtSpecArgs [12,13,14,15,16,17] ++ [v 1]) 3 ;;
  .call pMenu [M (v 0 +' k 18), M (v 0 +' k 12) +' v 2] 3 ;;
  .call pScatter ((M (v 0 +' k 11) +' v 2) :: h2qtSpecArgs [2,6,19,7]) 3 ;;
  .set 0 (k 0)

/-- Menu dispatch. Arguments `[act,start]`: installs the coefficients of action `act`. -/
def h2qtMenuChain (pInst : ℕ) : ℕ → Stmt
  | 0 => .set 0 (k 0)
  | n+1 => .ite (v 0 =' k 0) (.call pInst [v 1] 0)
      (.set 0 (v 0 -' k 1) ;; h2qtMenuChain (pInst+1) n)

/-- Nine zero stores at `v 2`. -/
def h2qtZeros : ℕ → Stmt
  | 0 => .skip
  | n+1 => h2qtZeros n ;; .store (v 2 +' k n) (k 0)

/-- Descriptors. Arguments `[total,spec,scratch,org]`. -/
def h2qtDescBody (pJob : ℕ) : Stmt :=
  h2qtZeros 9 ;;
  .store (v 2 +' k 9) (v 3) ;;
  Stmt.for 4 (v 0) (.call pJob [v 1 +' k 20 *' v 4, v 2, v 3] 5) ;;
  .set 0 (k 0)

/-- The image dump. Arguments `[lo,hi,ip,base,total,org]`: the pairs `(a, mem (org+a))`. -/
def h2qtDumpBody : Stmt :=
  Stmt.for 6 (v 1 -' v 0)
    (.store (v 2 +' v 6 +' v 6) (v 0 +' v 6) ;;
     .store (v 2 +' v 6 +' v 6 +' k 1) (M (v 5 +' v 0 +' v 6))) ;;
  .set 7 (v 2 +' (v 1 -' v 0) +' (v 1 -' v 0)) ;;
  .store (v 7) (k 100) ;;
  .store (v 7 +' k 1) (v 3) ;;
  .store (v 7 +' k 2) (k 101) ;;
  .store (v 7 +' k 3) (v 4) ;;
  .set 0 (k 0)

/-- `2^n`. Arguments `[n]`. -/
def h2qtPowBody : Stmt :=
  .set 1 (k 1) ;;
  Stmt.for 2 (v 0) (.set 1 (v 1 +' v 1)) ;;
  .set 0 (v 1)

/-- Main. Arguments `[a₀,r,fr]`. Locals: 3 w, 4 total, 5 base, 6 spec, 7 lo, 8 hi, 9 stage,
10 width, 11 `org = fr-lo`, 12 `hiL = org+hi` (the output record), 13 ip, 14 len, 15 lower,
16 `2^(w-1)`, 17 bias, 18 bound. -/
def h2qtMainBody (pDesc pDump pPow : ℕ) : Stmt :=
  .set 3 (M (v 1 +' k 1)) ;;
  .set 4 (M (v 1 +' k 2)) ;;
  .set 5 (M (v 1 +' k 3)) ;;
  .set 6 (M (v 1 +' k 4)) ;;
  .set 7 (M (v 1 +' k 5)) ;;
  .set 8 (M (v 1 +' k 6)) ;;
  .set 9 (M (v 1 +' k 7)) ;;
  .set 10 (M (v 1 +' k 8)) ;;
  .set 11 (v 2 -' v 7) ;;
  .set 12 (v 11 +' v 8) ;;
  .set 13 (v 12 +' k 9) ;;
  .set 14 (v 8 -' v 7 +' k 2) ;;
  .set 15 (v 13 +' v 14 +' v 14) ;;
  .call pDesc [v 4, v 6, v 15, v 11] 16 ;;
  .call pDump [v 7, v 8, v 13, v 5, v 4, v 11] 16 ;;
  .call pPow [v 3 -' k 1] 16 ;;
  .set 17 (v 15 +' v 16) ;;
  .set 18 (v 17 +' v 16) ;;
  .store (v 12) (v 18) ;;
  .store (v 12 +' k 1) (v 17) ;;
  .store (v 12 +' k 2) (v 18) ;;
  .store (v 12 +' k 3) (v 16) ;;
  .store (v 12 +' k 4) (v 16 +' v 16) ;;
  .store (v 12 +' k 5) (v 17 +' v 9) ;;
  .store (v 12 +' k 6) (v 10) ;;
  .store (v 12 +' k 7) (v 13) ;;
  .store (v 12 +' k 8) (v 14) ;;
  .set 0 (v 12)

def h2qtLib (menu : List SelectorArenaMenuAction) (base : ℕ) : Program :=
  [h2qtMainBody (base+1) (base+3) (base+4), h2qtDescBody (base+2),
    h2qtJobBody (base+5) (base+7) (base+12) (base+6), h2qtDumpBody, h2qtPowBody,
    selectorJobDispatchRowBody, selectorJobScatterBody,
    selectorArenaGenerateMetadataBody (base+8) (base+10), selectorArenaShapesBody (base+9),
    selectorArenaShapeBody, h2qtPlaceBody (base+11),
    h2qtMetaEmitBody, h2qtMenuChain (base+13) menu.length] ++
  menu.map (fun a => selectorArenaInstallCoefficientsBody a.words)

/-- The procedures of the library at their indices. -/
structure H2qtAt (menu : List SelectorArenaMenuAction) (P : Program) (base : ℕ) : Prop where
  main : P[base+0]? = some (h2qtMainBody (base+1) (base+3) (base+4))
  desc : P[base+1]? = some (h2qtDescBody (base+2))
  job : P[base+2]? = some (h2qtJobBody (base+5) (base+7) (base+12) (base+6))
  dump : P[base+3]? = some h2qtDumpBody
  pow : P[base+4]? = some h2qtPowBody
  row : P[base+5]? = some selectorJobDispatchRowBody
  scatter : P[base+6]? = some selectorJobScatterBody
  gen : P[base+7]? = some (selectorArenaGenerateMetadataBody (base+8) (base+10))
  shapes : P[base+8]? = some (selectorArenaShapesBody (base+9))
  shape : P[base+9]? = some selectorArenaShapeBody
  place : P[base+10]? = some (h2qtPlaceBody (base+11))
  emit : P[base+11]? = some h2qtMetaEmitBody
  chain : P[base+12]? = some (h2qtMenuChain (base+13) menu.length)
  inst : ∀ i (hi : i < menu.length),
    P[base+13+i]? = some (selectorArenaInstallCoefficientsBody menu[i].words)

theorem h2qtAt_of_installed {menu : List SelectorArenaMenuAction} {P : Program} {base : ℕ}
    (h : Installed P base (h2qtLib menu base)) : H2qtAt menu P base := by
  have g (i : ℕ) (hi : i < 13) : P[base+i]? = (h2qtLib menu base)[i]? :=
    h i (by simp [h2qtLib]; omega)
  refine ⟨g 0 (by omega), g 1 (by omega), g 2 (by omega), g 3 (by omega), g 4 (by omega),
    g 5 (by omega), g 6 (by omega), g 7 (by omega), g 8 (by omega), g 9 (by omega),
    g 10 (by omega), g 11 (by omega), g 12 (by omega), fun i hi => ?_⟩
  have := h (13+i) (by simp [h2qtLib]; omega)
  rw [← Nat.add_assoc] at this
  rw [this, h2qtLib, List.getElem?_append_right (by simp)]
  simp [hi]

/-! ## Leaf procedures -/

section Leaves

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2qt_noHeap_single {p : ℕ} {s : Stmt} (hp : P[p]? = some s)
    (hs : ∀ allowed, oracleNativeNoHeapReads allowed s = true) :
    ∀ q body, (fun x => decide (x = p)) q = true → P[q]? = some body →
      oracleNativeNoHeapReads (fun x => decide (x = p)) body = true := by
  intro q body hq hb
  obtain rfl := of_decide_eq_true hq
  rw [hp, Option.some.injEq] at hb
  subst hb
  exact hs _

theorem h2qt_row_imeets {w : ℕ} {p row : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    (J : SelectorTileScheduledJob w) (hp : P[p]? = some selectorJobDispatchRowBody)
    (hRoom : row+11 ≤ lim.space) (hw : (lim.space : ℤ) ≤ lim.word)
    (hWords : ∀ z ∈ J.dispatchRowArgs row, |z| ≤ lim.word)
    (hScatterEnd : |J.scatter.desc+6| ≤ lim.word) :
    IMeets lim P p d (J.dispatchRowArgs row) μ r selectorJobDispatchRowTime fun _ μ' r' =>
      (Seg μ' row J.rowWords ∧ SameOutside μ μ' row 11) ∧ r ⊆ r' :=
  IMeets.of_meets_noHeap (selectorJobDispatchRow_meets J hp hRoom hw hWords hScatterEnd)
    (h2qt_noHeap_single hp (fun _ => h2qt_emit_noHeap _ _ _ _ rfl (by decide))) (by simp)

theorem h2qt_scatter_imeets {w : ℕ} {p desc : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    (J : SelectorTileScheduledJob w) (hp : P[p]? = some selectorJobScatterBody)
    (hRoom : desc+6 ≤ lim.space) (hw : (lim.space : ℤ) ≤ lim.word)
    (hIds : |J.ids| ≤ lim.word) (hResults : |J.b.results| ≤ lim.word)
    (hBase : |J.scatter.base| ≤ lim.word) (hCount : (J.b.count : ℤ) ≤ lim.word) :
    IMeets lim P p d [desc,J.ids,J.b.results,J.scatter.base,J.b.count] μ r selectorJobScatterTime
      fun _ μ' r' => (Seg μ' desc J.scatterWords ∧ SameOutside μ μ' desc 6) ∧ r ⊆ r' :=
  IMeets.of_meets_noHeap (selectorJobScatter_meets J hp hRoom hw hIds hResults hBase hCount)
    (h2qt_noHeap_single hp (fun _ => h2qt_emit_noHeap _ _ _ _ rfl (by decide))) (by simp)

theorem h2qt_install_imeets {p start : ℕ} {μ : ℕ → ℤ} {r : Set ℤ} (words : List ℤ)
    (hp : P[p]? = some (selectorArenaInstallCoefficientsBody words))
    (hRoom : start+2+words.length ≤ lim.space) (hw : (lim.space : ℤ) ≤ lim.word)
    (hWords : ∀ z ∈ words, |z| ≤ lim.word) :
    IMeets lim P p d [start] μ r (selectorArenaInstallCoefficientsTime words) fun _ μ' r' =>
      (Seg μ' (start+2) words ∧ SameOutside μ μ' (start+2) words.length) ∧ r ⊆ r' :=
  IMeets.of_meets_noHeap (selectorArenaInstallCoefficients_meets words hp hRoom hw hWords)
    (h2qt_noHeap_single hp (fun a => h2qt_install_noHeap a words)) (by simp)

/-- The menu chain, from position `i` of the remaining `n` actions. -/
theorem h2qt_chain_iends {start : ℕ} {r : Set ℤ} (W : List ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d < lim.depth) (hOne : (1 : ℤ) ≤ lim.word)
    (hRoom : start+2+W.length ≤ lim.space) (hWords : ∀ z ∈ W, |z| ≤ lim.word) :
    ∀ (i n pInst : ℕ) (μ : ℕ → ℤ), i < n → (i : ℤ) ≤ lim.word →
      P[pInst+i]? = some (selectorArenaInstallCoefficientsBody W) →
      IEnds lim P d (h2qtMenuChain pInst n) ⟨frame [(i : ℤ), start], μ⟩ r
        (10*i+selectorArenaInstallCoefficientsTime W+10) fun σ' r' =>
        (Seg σ'.mem (start+2) W ∧ SameOutside μ σ'.mem (start+2) W.length) ∧ r ⊆ r' := by
  intro i
  induction i with
  | zero =>
    intro n pInst μ hn _ hp
    obtain ⟨n, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
    simp only [h2qtMenuChain]
    refine IEnds.ite ⟨by simp [Expr.Safe] <;> omega, by simp [Expr.Safe] <;> omega⟩
      ⟨trivial, trivial⟩ ?_ (fun h => absurd (by simp [Cond.Holds, Expr.val]) h)
      (by simp [Cond.cost, Expr.cost])
    intro _
    refine IEnds.callTo (h2qt_install_imeets W (by simpa using hp) hRoom hw hWords)
      ⟨by simp [Expr.Safe], by simp [Expr.val]⟩ (by simp [OracleNativeExpressionReads]) hd ?_
      (fun _ _ _ h => h)
    simp [Cond.cost, Expr.cost]
    omega
  | succ i ih =>
    intro n pInst μ hn hi hp
    obtain ⟨n, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
    simp only [h2qtMenuChain]
    refine IEnds.ite ⟨by simp [Expr.Safe] <;> omega, by simp [Expr.Safe] <;> omega⟩
      ⟨trivial, trivial⟩ (fun h => absurd h (by simp [Cond.Holds, Expr.val]; omega)) ?_
      (by simp [Cond.cost, Expr.cost])
    intro _
    refine IEnds.setToThen (i : ℤ) ⟨by simp [Expr.Safe]; push_cast at hi; omega,
      by simp [Expr.val, Op.eval]⟩ ⟨trivial, trivial⟩ (by simp [Expr.cost]) ?_
    have h := ih n (pInst+1) μ (by omega) (by push_cast at hi; omega)
      (by rw [Nat.add_right_comm, Nat.add_assoc]; exact hp)
    simp only [setLocal]
    refine h.mono ?_ (fun _ _ h => h)
    simp [Cond.cost, Expr.cost]
    omega

/-- The metadata generator, whose second half reads its scratch. -/
theorem h2qt_gen_imeets {w : ℕ} {pGen pShapes pShape pPlace pEmit scratch : ℕ}
    {μ : ℕ → ℤ} {r : Set ℤ} (p : SelectorTileArena) (h : p.Fits w)
    (hentry : P[pGen]? = some (selectorArenaGenerateMetadataBody pShapes pPlace))
    (hShapes : P[pShapes]? = some (selectorArenaShapesBody pShape))
    (hShape : P[pShape]? = some selectorArenaShapeBody)
    (hPlace : P[pPlace]? = some (h2qtPlaceBody pEmit))
    (hEmit : P[pEmit]? = some h2qtMetaEmitBody) (org : ℕ) (hOrg : μ (scratch+9) = org)
    (hScratch : scratch+10 ≤ lim.space) (hArena : p.endAddress ≤ lim.space)
    (hRoomOrg : org+p.metadata.start+51 ≤ lim.space)
    (hw : (lim.space : ℤ) ≤ lim.word) (hDepth : d+1 < lim.depth)
    (hLive : ∀ j : ℕ, j < 10 → (scratch : ℤ)+(j : ℤ) ∈ r) :
    IMeets lim P pGen d [p.start,p.depth,p.rows,p.inner,p.cols,p.rank,scratch] μ r
      (3*selectorArenaShapeTime p.depth+h2qtMetaTime+470) fun _ μ' r' =>
      (Seg μ' (org+p.metadata.start) (p.packedMetadata h) ∧
        ∀ z, Outside scratch 9 z → Outside (org+p.metadata.start) 51 z → μ' z = μ z) ∧ r ⊆ r' := by
  refine IMeets.of_meets (Rl := fun _ r' => r ⊆ r')
    (h2qt_gen_meets p h org hentry hShapes hShape hPlace hEmit hOrg hScratch hArena hRoomOrg
      hw hDepth) ?_
  intro body out t hb he
  rw [hentry, Option.some.injEq] at hb
  subst hb
  unfold selectorArenaGenerateMetadataBody at he
  cases he with | seq h1 h2 =>
  cases h1 with | call ha1 hp1 hd1 he1 =>
  cases h2 with | call ha2 hp2 hd2 he2 =>
  have e1 := hp1
  rw [hShapes, Option.some.injEq] at e1
  subst e1
  have e2 := hp2
  rw [hPlace, Option.some.injEq] at e2
  subst e2
  let al1 : ℕ → Bool := fun x => decide (x = pShapes ∨ x = pShape)
  have hProc1 : ∀ q body, al1 q = true → P[q]? = some body →
      oracleNativeNoHeapReads al1 body = true := by
    intro q body hq hb
    rcases of_decide_eq_true hq with rfl | rfl
    · rw [hShapes, Option.some.injEq] at hb
      subst hb
      simp [selectorArenaShapesBody, oracleNativeNoHeapReads, al1, oracleNativeRegisterExpr]
    · rw [hShape, Option.some.injEq] at hb
      subst hb
      simp [selectorArenaShapeBody, selectorArenaShapeRound, Stmt.for, oracleNativeNoHeapReads,
        oracleNativeRegisterExpr, oracleNativeRegisterCond]
  obtain ⟨r₁, hr₁⟩ := oracleNativeInitializedExec_of_noHeapReads he1 hProc1
    (by simp [selectorArenaShapesBody, oracleNativeNoHeapReads, al1, oracleNativeRegisterExpr]) r
  have hProc2 := h2qt_noHeap_single hEmit (fun _ => h2qt_emit_noHeap _ _ _ _ rfl (by decide))
  obtain ⟨r₂, hr₂, -⟩ := h2qt_baseReads_initialized (b := 6) (n := 10) he2 hProc2
    (by simp [h2qtPlaceBody, h2qtBaseStmt, h2qtBaseExpr, h2qtBaseLoad])
    (scratch : ℤ) (by simp [frame, Expr.val]) r₁ (fun j hj => hr₁.keeps (hLive j hj))
  refine ⟨r₂, .seq (.call ha1 (fun e he => ?_) hShapes hd1 hr₁)
    (.call ha2 (fun e he => ?_) hPlace hd2 hr₂), hr₁.keeps.trans hr₂.keeps⟩
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> exact reads_reg rfl
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact reads_reg rfl

end Leaves

end H2QT
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / C5Q_tiles (part d): one job

`h2qt_job_imeets`: the job procedure writes the row, the packed metadata, the menu coefficients
and the scatter words of one job, changing nothing else outside the 9-word scratch.
-/

namespace APSPResearch
namespace Frontier
namespace H2QT

open Light

/-- The four descriptor writes of a job (at `org` plus their raw addresses) compose: each
block survives the later writes. -/
theorem h2qt_job_frames {w : ℕ} (J : SelectorTileScheduledJob w) (row org scratch : ℕ)
    {μ μ₁ μ₂ μ₃ μ₄ : ℕ → ℤ}
    (h1 : Seg μ₁ (org+row) J.rowWords) (f1 : SameOutside μ μ₁ (org+row) 11)
    (h2 : Seg μ₂ (org+J.p.metadata.start) (J.p.packedMetadata J.h))
    (f2 : ∀ z, Outside scratch 9 z → Outside (org+J.p.metadata.start) 51 z → μ₂ z = μ₁ z)
    (h3 : Seg μ₃ (org+J.p.leftCoef) (J.p.coefficientWords J.F))
    (f3 : SameOutside μ₂ μ₃ (org+J.p.leftCoef) (J.p.coefficientWords J.F).length)
    (h4 : Seg μ₄ (org+J.scatter.desc.toNat) J.scatterWords)
    (f4 : SameOutside μ₃ μ₄ (org+J.scatter.desc.toNat) 6)
    (hBelow : ∀ z ∈ h2QDescCells J row, org+z < scratch)
    (hRow : ∀ z : ℕ, row ≤ z → z < row+11 →
      (z < J.p.leftCoef ∨ J.p.metadata.start+51 ≤ z) ∧
      ((z : ℤ) < J.scatter.desc ∨ J.scatter.desc+6 ≤ z)) :
    Seg μ₄ (org+row) J.rowWords ∧ Seg μ₄ (org+J.p.metadata.start) (J.p.packedMetadata J.h) ∧
      Seg μ₄ (org+J.p.leftCoef) (J.p.coefficientWords J.F) ∧
      Seg μ₄ (org+J.scatter.desc.toNat) J.scatterWords ∧
      ∀ z, (∀ y ∈ h2QDescCells J row, z ≠ org+y) → Outside scratch 9 z → μ₄ z = μ z := by
  have hEnd := J.p.coefficientWords_end J.F
  have hML := J.p.packedMetadata_length J.h
  have hRL : J.rowWords.length = 11 := by simp [SelectorTileScheduledJob.rowWords]
  have hSL : J.scatterWords.length = 6 := by simp [SelectorTileScheduledJob.scatterWords]
  have hDesc0 := J.scatterLower
  have hDs : ((J.scatter.desc.toNat : ℕ) : ℤ) = J.scatter.desc := Int.toNat_of_nonneg (by omega)
  have hSc (i : ℕ) (hi : i < 6) : J.scatter.desc.toNat+i < J.p.start := by
    have := (J.scatter.descriptor i hi).2.1
    omega
  have hLc : J.p.leftCoef = J.p.start+2 := rfl
  have hRowCell (i : ℕ) (hi : i < 11) : org+(row+i) < scratch :=
    hBelow _ (Or.inl (Or.inl (Or.inl ⟨by omega, by rw [hRL]; omega⟩)))
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, h4, fun z hz hs => ?_⟩
  · rw [hRL] at hi
    obtain ⟨hA, hB⟩ := hRow (row+i) (by omega) (by omega)
    rw [f4 _ (by unfold Outside; omega), f3 _ (by unfold Outside; omega),
      f2 _ (by have := hRowCell i hi; unfold Outside; omega) (by unfold Outside; omega)]
    exact h1 i (by rw [hRL]; exact hi)
  · rw [hML] at hi
    have := hSc 5 (by omega)
    rw [f4 _ (by unfold Outside; omega), f3 _ (by unfold Outside; omega)]
    exact h2 i (by rw [hML]; exact hi)
  · have := hSc 5 (by omega)
    rw [f4 _ (by unfold Outside; omega)]
    exact h3 i hi
  · have o4 : Outside (org+J.scatter.desc.toNat) 6 z := by
      unfold Outside; by_contra hc; push_neg at hc
      exact hz (z-org) (Or.inr ⟨by omega, by rw [hSL]; omega⟩) (by omega)
    have o3 : Outside (org+J.p.leftCoef) (J.p.coefficientWords J.F).length z := by
      unfold Outside; by_contra hc; push_neg at hc
      exact hz (z-org) (Or.inl (Or.inr ⟨by omega, by omega⟩)) (by omega)
    have o2 : Outside (org+J.p.metadata.start) 51 z := by
      unfold Outside; by_contra hc; push_neg at hc
      exact hz (z-org) (Or.inl (Or.inl (Or.inr ⟨by omega, by rw [hML]; omega⟩))) (by omega)
    have o1 : Outside (org+row) 11 z := by
      unfold Outside; by_contra hc; push_neg at hc
      exact hz (z-org) (Or.inl (Or.inl (Or.inl ⟨by omega, by rw [hRL]; omega⟩))) (by omega)
    rw [f4 _ o4, f3 _ o3, f2 _ hs o2, f1 _ o1]

/-- Loading spec words: safety, values and initialized reads. -/
theorem h2qt_specArgs_ok {lim : Limits} {μ : ℕ → ℤ} {r : Set ℤ} {spec : ℕ} {rest : List ℤ}
    {L : List ℤ} (hSeg : Seg μ spec L) (hL : L.length = 20) (hRoom : spec+20 ≤ lim.space)
    (hw : (lim.space : ℤ) ≤ lim.word) (hLive : ∀ i : ℕ, i < 20 → (spec : ℤ)+(i : ℤ) ∈ r)
    (idx : List ℕ) (hidx : ∀ i ∈ idx, i < 20) :
    ((∀ e ∈ h2qtSpecArgs idx, e.Safe lim ⟨frame ((spec : ℤ) :: rest), μ⟩) ∧
      (h2qtSpecArgs idx).map (·.val ⟨frame ((spec : ℤ) :: rest), μ⟩) =
        idx.map (fun i => L.getD i 0)) ∧
    ∀ e ∈ h2qtSpecArgs idx, OracleNativeExpressionReads ⟨frame ((spec : ℤ) :: rest), μ⟩ r e := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro e he
    simp only [h2qtSpecArgs, List.mem_map] at he
    obtain ⟨i, hi, rfl⟩ := he
    have := hidx i hi
    simp only [Expr.Safe, Expr.val, Op.eval, frame, List.getD_cons_zero, Limits.Addr]
    refine ⟨⟨trivial, by omega, ?_⟩, by omega, by omega⟩
    rw [abs_of_nonneg (by omega)]
    omega
  · simp only [h2qtSpecArgs, List.map_map]
    refine List.map_congr_left (fun i hi => ?_)
    have := hidx i hi
    simp only [Function.comp_apply, Expr.val, Op.eval, frame, List.getD_cons_zero,
      toNat_natCast_add_natCast]
    rw [hSeg i (by omega), List.getD_eq_getElem _ _ (by omega)]
  · intro e he
    simp only [h2qtSpecArgs, List.mem_map] at he
    obtain ⟨i, hi, rfl⟩ := he
    refine ⟨⟨trivial, trivial⟩, ?_⟩
    simpa [Expr.val, Op.eval, frame] using hLive i (hidx i hi)

/-- A spec word plus the origin (local 2). -/
theorem h2qt_specOrg_ok {lim : Limits} {μ : ℕ → ℤ} {r : Set ℤ} {spec scr org : ℕ}
    {rest : List ℤ} {L : List ℤ} (hSeg : Seg μ spec L) (hL : L.length = 20)
    (hRoom : spec+20 ≤ lim.space) (hw : (lim.space : ℤ) ≤ lim.word)
    (hLive : ∀ i : ℕ, i < 20 → (spec : ℤ)+(i : ℤ) ∈ r) (j : ℕ) (hj : j < 20) (z : ℤ)
    (hz : L.getD j 0+org = z) (hzw : |z| ≤ lim.word) :
    (M (v 0 +' k j) +' v 2).Gives lim
        ⟨frame ((spec : ℤ) :: (scr : ℤ) :: (org : ℤ) :: rest), μ⟩ z ∧
      OracleNativeExpressionReads ⟨frame ((spec : ℤ) :: (scr : ℤ) :: (org : ℤ) :: rest), μ⟩ r
        (M (v 0 +' k j) +' v 2) := by
  obtain ⟨⟨hs, hv⟩, hr⟩ := h2qt_specArgs_ok (rest := (scr : ℤ) :: (org : ℤ) :: rest) hSeg hL
    hRoom hw hLive [j] (by simpa using hj)
  simp only [h2qtSpecArgs, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hv
  have hs' := hs (M (v 0 +' k j)) (by simp [h2qtSpecArgs])
  have hr' := hr (M (v 0 +' k j)) (by simp [h2qtSpecArgs])
  refine ⟨⟨⟨hs', trivial, ?_⟩, ?_⟩, ⟨hr', trivial⟩⟩
  · simp only [Expr.val, Op.eval] at hv ⊢
    rw [hv]; simpa [frame, ← hz] using hzw
  · simp only [Expr.val, Op.eval] at hv ⊢
    rw [hv]; simpa [frame] using hz

/-- Clock of one job call (inside the job procedure). -/
def h2qtJobTime {w : ℕ} (J : SelectorTileScheduledJob w) (act : ℕ) : ℕ :=
  selectorJobDispatchRowTime+(3*selectorArenaShapeTime J.p.depth+h2qtMetaTime+470)+
    (10*act+selectorArenaInstallCoefficientsTime (J.p.coefficientWords J.F)+10)+
    selectorJobScatterTime+250

/-- What a job leaves (descriptor blocks at `org` plus their raw addresses). -/
def H2qtJobDone {w : ℕ} (J : SelectorTileScheduledJob w) (row org scratch : ℕ) (μ μ' : ℕ → ℤ) :
    Prop :=
  Seg μ' (org+row) J.rowWords ∧ Seg μ' (org+J.p.metadata.start) (J.p.packedMetadata J.h) ∧
    Seg μ' (org+J.p.leftCoef) (J.p.coefficientWords J.F) ∧
    Seg μ' (org+J.scatter.desc.toNat) J.scatterWords ∧
    ∀ z, (∀ y ∈ h2QDescCells J row, z ≠ org+y) → Outside scratch 9 z → μ' z = μ z

set_option maxHeartbeats 2000000 in
theorem h2qt_job_imeets {menu : List SelectorArenaMenuAction} {lim : Limits} {P : Program}
    {base d : ℕ} (hAt : H2qtAt menu P base) {w : ℕ} (J : SelectorTileScheduledJob w)
    {row act spec scratch org : ℕ} {a : SelectorArenaMenuAction} {μ : ℕ → ℤ} {r : Set ℤ}
    (hSpec : Seg μ spec (h2QSpecWords J row act))
    (hSpecLive : ∀ i : ℕ, i < 20 → (spec : ℤ)+(i : ℤ) ∈ r)
    (hSpecW : ∀ z ∈ h2QSpecWords J row act, |z| ≤ lim.word)
    (hDescW : ∀ z ∈ h2QDescWords J, |z| ≤ lim.word)
    (hMenu : menu[act]? = some a) (hCoef : J.p.coefficientWords J.F = a.words)
    (hScrLive : ∀ j : ℕ, j < 10 → (scratch : ℤ)+(j : ℤ) ∈ r) (hOrg : μ (scratch+9) = org)
    (hScr : scratch+10 ≤ lim.space) (hBelow : ∀ z ∈ h2QDescCells J row, org+z < scratch)
    (hArena : org+J.p.endAddress < scratch)
    (hSpecApart : ∀ i < 20, (∀ y ∈ h2QDescCells J row, spec+i < org+y) ∧ spec+i < scratch)
    (hRow : ∀ z : ℕ, row ≤ z → z < row+11 →
      (z < J.p.leftCoef ∨ J.p.metadata.start+51 ≤ z) ∧
      ((z : ℤ) < J.scatter.desc ∨ J.scatter.desc+6 ≤ z))
    (hw : (lim.space : ℤ) ≤ lim.word) (hOne : (1 : ℤ) ≤ lim.word) (hd : d+3 < lim.depth) :
    IMeets lim P (base+2) d [(spec : ℤ), (scratch : ℤ), (org : ℤ)] μ r (h2qtJobTime J act)
      fun _ μ' r' => H2qtJobDone J row org scratch μ μ' ∧ r ⊆ r' := by
  have hL : (h2QSpecWords J row act).length = 20 := by
    simp [h2QSpecWords, SelectorTileScheduledJob.dispatchRowArgs]
  have hRL : J.rowWords.length = 11 := by simp [SelectorTileScheduledJob.rowWords]
  have hML := J.p.packedMetadata_length J.h
  have hSL : J.scatterWords.length = 6 := by simp [SelectorTileScheduledJob.scatterWords]
  have hEnd := J.p.coefficientWords_end J.F
  have hDesc0 := J.scatterLower
  have hDs : ((J.scatter.desc.toNat : ℕ) : ℤ) = J.scatter.desc := Int.toNat_of_nonneg (by omega)
  have hSpecRoom : spec+20 ≤ lim.space := by have := (hSpecApart 19 (by omega)).2; omega
  have hRowEnd : org+(row+10) < scratch :=
    hBelow _ (Or.inl (Or.inl (Or.inl ⟨by omega, by rw [hRL]; omega⟩)))
  have hMetaEnd : org+J.p.metadata.start < scratch :=
    hBelow _ (Or.inl (Or.inl (Or.inr ⟨le_rfl, by rw [hML]; omega⟩)))
  have hScEnd : org+(J.scatter.desc.toNat+5) < scratch :=
    hBelow _ (Or.inr ⟨by omega, by rw [hSL]; omega⟩)
  have hSc5 : J.scatter.desc.toNat+5 < J.p.start := by
    have := (J.scatter.descriptor 5 (by omega)).2.1
    omega
  have hLc : J.p.leftCoef = J.p.start+2 := rfl
  have hSW : ((scratch : ℕ) : ℤ) ≤ lim.word := by
    have : ((scratch : ℕ) : ℤ) ≤ (lim.space : ℤ) := by exact_mod_cast (by omega : scratch ≤ lim.space)
    omega
  have hMetaRoom : org+J.p.metadata.start+51 ≤ lim.space := by
    have := h2qt_shapeLimit J.p
    omega
  -- the spec words
  have hW (i : ℕ) (hi : i < 20) : |(h2QSpecWords J row act).getD i 0| ≤ lim.word :=
    hSpecW _ (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
  have hDW (z : ℤ) (hz : z ∈ J.rowWords ∨ z ∈ J.p.coefficientWords J.F) : |z| ≤ lim.word :=
    hDescW z (by
      simp only [h2QDescWords, List.mem_append]
      rcases hz with hz | hz
      · exact Or.inl (Or.inl (Or.inl hz))
      · exact Or.inl (Or.inr hz))
  -- spec cells survive the job's writes
  have hKeepSpec {μ' : ℕ → ℤ}
      (h : ∀ z, (∀ y ∈ h2QDescCells J row, z ≠ org+y) → Outside scratch 9 z → μ' z = μ z) :
      Seg μ' spec (h2QSpecWords J row act) := by
    intro i hi
    rw [hL] at hi
    rw [h _ (fun y hy => by have := (hSpecApart i hi).1 y hy; omega)
      (Or.inl (hSpecApart i hi).2)]
    exact hSpec i (by rw [hL]; exact hi)
  have hAct : act < menu.length := (List.getElem?_eq_some_iff.mp hMenu).1
  have hActEq : menu[act] = a := (List.getElem?_eq_some_iff.mp hMenu).2
  have hInst : P[base+13+act]? = some (selectorArenaInstallCoefficientsBody a.words) := by
    have := hAt.inst act hAct
    rw [hActEq] at this
    simpa [Nat.add_assoc] using this
  have hActW : (act : ℤ) ≤ lim.word := by
    simpa [h2QSpecWords, SelectorTileScheduledJob.dispatchRowArgs] using hW 18 (by omega)
  have hWi (i : ℕ) (hi : i < 20) := hW i hi
  simp only [h2QSpecWords, SelectorTileScheduledJob.dispatchRowArgs] at hWi
  refine IMeets.of_body hAt.job ?_
  unfold h2qtJobBody
  -- row
  obtain ⟨⟨hs1, hv1⟩, hr1⟩ := h2qt_specArgs_ok (rest := [(scratch : ℤ), (org : ℤ)]) hSpec hL
    hSpecRoom hw hSpecLive [1,2,3,4,5,6,7,8,9,10,11] (by simp)
  obtain ⟨g0, r0⟩ := h2qt_specOrg_ok (scr := scratch) (org := org) (rest := []) hSpec hL hSpecRoom hw hSpecLive 0 (by omega)
    ((org+row : ℕ) : ℤ) (by simp [h2QSpecWords, SelectorTileScheduledJob.dispatchRowArgs]; ring)
    (by rw [abs_of_nonneg (by omega)]; omega)
  have hv1' : ([1,2,3,4,5,6,7,8,9,10,11] : List ℕ).map
      (fun i => (h2QSpecWords J row act).getD i 0) = (J.dispatchRowArgs (org+row)).tail := by
    simp [h2QSpecWords, SelectorTileScheduledJob.dispatchRowArgs]
  rw [hv1'] at hv1
  refine IEnds.callToThen (h2qt_row_imeets (r := r) (row := org+row) J hAt.row (by omega) hw
      (fun z hz => by
        simp only [SelectorTileScheduledJob.dispatchRowArgs, List.mem_cons] at hz
        rcases hz with rfl | hz
        · rw [abs_of_nonneg (by omega)]; push_cast; omega
        · exact hSpecW z (by
            simp only [h2QSpecWords, SelectorTileScheduledJob.dispatchRowArgs, List.mem_append,
              List.mem_cons]
            tauto))
      (hDW _ (Or.inl (by simp [SelectorTileScheduledJob.rowWords, selectorTileBatchRowWords]))))
    ⟨fun e he => ?_, ?_⟩ (fun e he => ?_) (by omega) ?_ ?_
  · simp only [List.mem_cons] at he
    rcases he with rfl | he
    · exact g0.1
    · exact hs1 e he
  · simp only [List.map_cons, hv1, g0.2]
    simp [SelectorTileScheduledJob.dispatchRowArgs]
  · simp only [List.mem_cons] at he
    rcases he with rfl | he
    · exact r0
    · exact hr1 e he
  · simp [h2qtSpecArgs, Expr.cost, h2qtJobTime]
    omega
  rintro ret1 μ₁ r₁ ⟨⟨g1, f1⟩, k1⟩
  simp only [setLocal]
  have hSpec₁ : Seg μ₁ spec (h2QSpecWords J row act) := hKeepSpec (fun z hz _ => f1 z (by
    unfold Outside
    by_contra hc; push_neg at hc
    exact hz (z-org) (Or.inl (Or.inl (Or.inl ⟨by omega, by rw [hRL]; omega⟩))) (by omega)))
  have hOrg₁ : μ₁ (scratch+9) = org := by
    rw [f1 _ (by unfold Outside; omega)]; exact hOrg
  -- metadata
  obtain ⟨⟨hs2, hv2⟩, hr2⟩ := h2qt_specArgs_ok (rest := [(scratch : ℤ), (org : ℤ), ret1]) hSpec₁
    hL hSpecRoom hw (fun i hi => k1 (hSpecLive i hi)) [12,13,14,15,16,17] (by simp)
  have hv2' : ([12,13,14,15,16,17] : List ℕ).map (fun i => (h2QSpecWords J row act).getD i 0) =
      [(J.p.start : ℤ), J.p.depth, J.p.rows, J.p.inner, J.p.cols, J.p.rank] := by
    simp [h2QSpecWords, SelectorTileScheduledJob.dispatchRowArgs]
  rw [hv2'] at hv2
  refine IEnds.callToThen (h2qt_gen_imeets (r := r₁) (scratch := scratch) J.p J.h hAt.gen
      hAt.shapes hAt.shape hAt.place hAt.emit org hOrg₁ hScr (by omega) hMetaRoom hw (by omega)
      (fun j hj => k1 (hScrLive j hj))) ?_ ?_ (by omega) ?_ ?_
  · refine ⟨fun e he => ?_, ?_⟩
    · simp only [List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · exact hs2 e he
      · trivial
    · rw [List.map_append, hv2]
      simp [Expr.val, frame]
  · intro e he
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact hr2 e he
    · trivial
  · simp [h2qtSpecArgs, Expr.cost, h2qtJobTime]
    omega
  rintro ret2 μ₂ r₂ ⟨⟨g2, f2⟩, k2⟩
  simp only [setLocal]
  have hSpec₂ : Seg μ₂ spec (h2QSpecWords J row act) := hKeepSpec (fun z hz hs => by
    rw [f2 z hs (by
      unfold Outside
      by_contra hc; push_neg at hc
      exact hz (z-org) (Or.inl (Or.inl (Or.inr ⟨by omega, by rw [hML]; omega⟩))) (by omega))]
    exact f1 z (by
      unfold Outside
      by_contra hc; push_neg at hc
      exact hz (z-org) (Or.inl (Or.inl (Or.inl ⟨by omega, by rw [hRL]; omega⟩))) (by omega)))
  -- coefficients
  obtain ⟨⟨hs3, hv3⟩, hr3⟩ := h2qt_specArgs_ok (rest := [(scratch : ℤ), (org : ℤ), ret2]) hSpec₂
    hL hSpecRoom hw (fun i hi => k2 (k1 (hSpecLive i hi))) [18] (by simp)
  obtain ⟨g12, r12⟩ := h2qt_specOrg_ok (scr := scratch) (org := org) (rest := [ret2]) hSpec₂ hL hSpecRoom hw
    (fun i hi => k2 (k1 (hSpecLive i hi))) 12 (by omega) ((org+J.p.start : ℕ) : ℤ)
    (by simp [h2QSpecWords, SelectorTileScheduledJob.dispatchRowArgs]; ring)
    (by rw [abs_of_nonneg (by omega)]; omega)
  have hv3' : ([18] : List ℕ).map (fun i => (h2QSpecWords J row act).getD i 0) = [(act : ℤ)] := by
    simp [h2QSpecWords, SelectorTileScheduledJob.dispatchRowArgs]
  rw [hv3'] at hv3
  have hChain := h2qt_chain_iends (lim := lim) (P := P) (d := d+1) (start := org+J.p.start)
    (r := r₂) a.words hw (by omega) hOne (by rw [← hCoef]; omega)
    (fun z hz => hDW z (Or.inr (by rw [hCoef]; exact hz)))
    act menu.length (base+13) μ₂ hAct hActW hInst
  refine IEnds.callToThen (IMeets.of_body (R := fun _ μ' r' => (Seg μ' (org+J.p.start+2) a.words ∧
      SameOutside μ₂ μ' (org+J.p.start+2) a.words.length) ∧ r₂ ⊆ r') hAt.chain hChain)
    ⟨fun e he => ?_, ?_⟩ (fun e he => ?_) (by omega) ?_ ?_
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl
    · exact hs3 _ (by simp [h2qtSpecArgs])
    · exact g12.1
  · simp only [h2qtSpecArgs, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hv3
    simp only [List.map_cons, List.map_nil, hv3, g12.2]
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl
    · exact hr3 _ (by simp [h2qtSpecArgs])
    · exact r12
  · simp [h2qtSpecArgs, Expr.cost, h2qtJobTime]
    rw [← hCoef]
    omega
  rintro ret3 μ₃ r₃ ⟨⟨g3, f3⟩, k3⟩
  rw [← hCoef, show org+J.p.start+2 = org+J.p.leftCoef by rw [hLc]; ring] at g3 f3
  simp only [setLocal]
  have hSpec₃ : Seg μ₃ spec (h2QSpecWords J row act) := by
    intro i hi
    rw [hL] at hi
    have hn := (hSpecApart i hi).1
    rw [f3 _ (by
      unfold Outside
      by_contra hc; push_neg at hc
      have := hn J.p.leftCoef (Or.inl (Or.inr ⟨le_rfl, by omega⟩))
      omega)]
    exact hSpec₂ i (by rw [hL]; exact hi)
  -- scatter
  obtain ⟨⟨hs4, hv4⟩, hr4⟩ := h2qt_specArgs_ok (rest := [(scratch : ℤ), (org : ℤ), ret3]) hSpec₃
    hL hSpecRoom hw (fun i hi => k3 (k2 (k1 (hSpecLive i hi)))) [2,6,19,7] (by simp)
  obtain ⟨g11, r11⟩ := h2qt_specOrg_ok (scr := scratch) (org := org) (rest := [ret3]) hSpec₃ hL hSpecRoom hw
    (fun i hi => k3 (k2 (k1 (hSpecLive i hi)))) 11 (by omega)
    ((org+J.scatter.desc.toNat : ℕ) : ℤ)
    (by simp [h2QSpecWords, SelectorTileScheduledJob.dispatchRowArgs]; omega)
    (by rw [abs_of_nonneg (by omega)]; omega)
  have hv4' : ([2,6,19,7] : List ℕ).map (fun i => (h2QSpecWords J row act).getD i 0) =
      [J.ids, J.b.results, J.scatter.base, (J.b.count : ℤ)] := by
    simp [h2QSpecWords, SelectorTileScheduledJob.dispatchRowArgs]
  rw [hv4'] at hv4
  refine IEnds.callToThen (h2qt_scatter_imeets (r := r₃) (desc := org+J.scatter.desc.toNat) J
      hAt.scatter (by omega) hw (by simpa using hWi 2 (by omega)) (by simpa using hWi 6 (by omega))
      (by simpa using hWi 19 (by omega))
      (by simpa using hWi 7 (by omega)))
    ⟨fun e he => ?_, ?_⟩ (fun e he => ?_) (by omega) ?_ ?_
  · simp only [List.mem_cons] at he
    rcases he with rfl | he
    · exact g11.1
    · exact hs4 e he
  · simp only [List.map_cons, hv4, g11.2]
  · simp only [List.mem_cons] at he
    rcases he with rfl | he
    · exact r11
    · exact hr4 e he
  · simp [h2qtSpecArgs, Expr.cost, h2qtJobTime, ← hCoef]
    omega
  rintro - μ₄ r₄ ⟨⟨g4, f4⟩, k4⟩
  refine IEnds.set (by simp [Expr.Safe]; omega) trivial
    (by simp [Expr.cost, h2qtSpecArgs, h2qtJobTime, ← hCoef]; omega) ?_
  refine ⟨h2qt_job_frames J row org scratch g1 f1 g2 f2 g3 f3 g4 f4 hBelow hRow,
    k1.trans (k2.trans (k3.trans k4))⟩

end H2QT
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / C5Q_tiles (part d): the descriptor loop

`h2qt_desc_imeets`: the descriptor procedure zeroes the 9-word scratch, then runs the job
procedure for every job. Afterwards every job's four descriptor blocks are in place and every
other cell outside the scratch is unchanged.
-/

namespace APSPResearch
namespace Frontier
namespace H2QT

open Light

/-! ## Loops with per-round bounds -/

section Loops

variable {lim : Limits} {P : Program} {d : ℕ}

theorem IEnds.whileSum {σ : State} {r : Set ℤ} {c : Cond} {s : Stmt} {Q : State → Set ℤ → Prop}
    (I : ℕ → State → Set ℤ → Prop) (n : ℕ) (b : ℕ → ℕ) (hI : I 0 σ r)
    (hs : ∀ i σ r, i < n → I i σ r → c.Safe lim σ ∧ c.Holds σ ∧
      OracleNativeConditionReads σ r c ∧ IEnds lim P d s σ r (b i) (I (i+1)))
    (hn : ∀ σ r, I n σ r → c.Safe lim σ ∧ ¬ c.Holds σ ∧ OracleNativeConditionReads σ r c ∧
      Q σ r) :
    IEnds lim P d (.while c s) σ r ((∑ j ∈ Finset.range n, (c.cost+1+b j))+(c.cost+1)) Q := by
  have aux : ∀ m i σ r, i+m = n → I i σ r →
      IEnds lim P d (.while c s) σ r ((∑ j ∈ Finset.range m, (c.cost+1+b (i+j)))+(c.cost+1)) Q := by
    intro m
    induction m with
    | zero =>
      intro i σ r hij hi
      obtain rfl : i = n := by omega
      obtain ⟨h1, h2, h3, h4⟩ := hn σ r hi
      exact ⟨σ, _, r, .whileFalse h1 h2 h3, by simp, h4⟩
    | succ m ih =>
      intro i σ r hij hi
      obtain ⟨h1, h2, h3, σ', k₁, r', he₁, hk₁, hi'⟩ := hs i σ r (by omega) hi
      obtain ⟨σ'', k₂, r'', he₂, hk₂, hq⟩ := ih (i+1) σ' r' (by omega) hi'
      refine ⟨σ'', _, r'', .whileTrue h1 h2 h3 he₁ he₂, ?_, hq⟩
      rw [Finset.sum_range_succ']
      have : ∑ j ∈ Finset.range m, (c.cost+1+b (i+(j+1))) =
          ∑ j ∈ Finset.range m, (c.cost+1+b (i+1+j)) :=
        Finset.sum_congr rfl (fun j _ => by rw [show i+(j+1) = i+1+j by omega])
      rw [this]
      simp only [Nat.add_zero]
      omega
  simpa using aux n 0 σ r (by omega) hI

/-- Counting loops with a per-round bound `b j`. -/
theorem IEnds.forSum {σ : State} {r : Set ℤ} {i : ℕ} {hi : Expr} {body : Stmt} {T : ℕ}
    {Q : State → Set ℤ → Prop}
    (I : ℕ → State → Set ℤ → Prop) (n : ℕ) (b : ℕ → ℕ)
    (start : I 0 { σ with loc := Function.update σ.loc i 0 } r)
    (round : ∀ (j : ℕ) (σ : State) (r : Set ℤ), j < n → σ.loc i = j → I j σ r →
      IEnds lim P d body σ r (b j) fun σ' r' =>
        σ'.loc i = j ∧ I (j+1) { σ' with loc := Function.update σ'.loc i ((j : ℤ)+1) } r')
    (done : ∀ σ r, σ.loc i = (n : ℤ) → I n σ r → Q σ r)
    (bound : ∀ (j : ℕ) (σ : State) (r : Set ℤ), j ≤ n → σ.loc i = j → I j σ r →
      hi.Safe lim σ ∧ hi.val σ = n ∧ OracleNativeExpressionReads σ r hi)
    (hn : (n : ℤ) ≤ lim.word)
    (hT : (∑ j ∈ Finset.range n, (hi.cost+b j+7))+hi.cost+5 ≤ T) :
    IEnds lim P d (Stmt.for i hi body) σ r T Q := by
  have h0 : (0 : ℤ) ≤ lim.word := le_trans (Int.natCast_nonneg n) hn
  refine IEnds.seq 2 (IEnds.set (e := k 0) (by simpa using h0) trivial (by simp) (Q := fun σ' r' =>
    σ' = { σ with loc := Function.update σ.loc i 0 } ∧ r' = r) ⟨by simp [Expr.val], rfl⟩) ?_ (by omega)
  rintro σ₀ r₀ ⟨rfl, rfl⟩
  have hW := IEnds.whileSum (lim := lim) (P := P) (d := d) (c := v i <' hi)
    (s := body ;; .set i (v i +' k 1)) (Q := Q)
    (fun j σ r => σ.loc i = j ∧ I j σ r) n (fun j => b j+4) ⟨by simp, start⟩ ?_ ?_
  · refine hW.mono ?_ (fun _ _ h => h)
    simp only [Cond.cost, Expr.cost]
    have : ∑ j ∈ Finset.range n, (1+hi.cost+1+1+(b j+4)) = ∑ j ∈ Finset.range n, (hi.cost+b j+7) :=
      Finset.sum_congr rfl (fun j _ => by ring)
    rw [this]
    omega
  · rintro j σ r hj ⟨hc, hI⟩
    obtain ⟨hs, hv, hrd⟩ := bound j σ r hj.le hc hI
    refine ⟨⟨trivial, hs⟩, ?_, ⟨trivial, hrd⟩, ?_⟩
    · change σ.loc i < hi.val σ
      rw [hc, hv]
      exact_mod_cast hj
    · refine IEnds.seq (b j) ((round j σ r hj hc hI).mono le_rfl (fun _ _ h => h)) ?_ (by omega)
      rintro σ' r' ⟨hc', hI'⟩
      have hval : (v i +' k 1).val σ' = (j : ℤ)+1 := by simp [Expr.val, Op.eval, hc']
      have hj' : (j : ℤ)+1 ≤ n := by exact_mod_cast hj
      refine IEnds.set ⟨trivial, ?_, ?_⟩ ⟨trivial, trivial⟩ (by simp [Expr.cost]) ⟨?_, ?_⟩
      · change ((1 : ℕ) : ℤ) ≤ lim.word
        push_cast
        omega
      · change |(v i +' k 1).val σ'| ≤ lim.word
        rw [hval, abs_of_nonneg (by omega)]
        omega
      · simp [hc']
      · rw [hval]
        exact_mod_cast hI'
  · rintro σ r ⟨hc, hI⟩
    obtain ⟨hs, hv, hrd⟩ := bound n σ r le_rfl hc hI
    refine ⟨⟨trivial, hs⟩, ?_, ⟨trivial, hrd⟩, done σ r hc hI⟩
    change ¬ σ.loc i < hi.val σ
    rw [hc, hv]
    exact lt_irrefl _

/-- Zero stores at `v 2+j`, `j < n`. -/
theorem h2qt_zeros_iends {σ : State} {r : Set ℤ} {scratch : ℕ} (hS : σ.loc 2 = scratch)
    (hw : (lim.space : ℤ) ≤ lim.word) :
    ∀ n, scratch+n ≤ lim.space →
      IEnds lim P d (h2qtZeros n) σ r (5*n) fun σ' r' =>
        σ'.loc = σ.loc ∧ (∀ z, Outside scratch n z → σ'.mem z = σ.mem z) ∧ r ⊆ r' ∧
        ∀ j : ℕ, j < n → (scratch : ℤ)+(j : ℤ) ∈ r' := by
  intro n
  induction n with
  | zero =>
    intro _
    exact IEnds.skip ⟨rfl, fun _ _ => rfl, le_rfl, fun j hj => absurd hj (by omega)⟩
  | succ n ih =>
    intro hn
    refine IEnds.seq (5*n) (ih (by omega)) ?_ (by omega)
    rintro σ' r' ⟨hl, hm, hk, hj⟩
    have h2 : σ'.loc 2 = scratch := by rw [hl, hS]
    refine IEnds.store ⟨trivial, by simp; omega, ?_⟩ (by simp [Expr.Safe]; omega) ?_ ⟨trivial, trivial⟩
      trivial (by simp [Expr.cost]; omega) ⟨hl, fun z hz => ?_, ?_, fun j hjn => ?_⟩
    · simp only [Expr.val, Op.eval, h2]; rw [abs_of_nonneg (by omega)]; omega
    · simp only [Expr.val, Op.eval, h2, Limits.Addr]; constructor <;> omega
    · simp only [Expr.val, Op.eval, h2]
      rw [Function.update_of_ne (by unfold Outside at hz; omega)]
      exact hm z (by unfold Outside at hz ⊢; omega)
    · exact hk.trans (Set.subset_insert _ _)
    · simp only [Expr.val, Op.eval, h2]
      by_cases hjn' : j < n
      · exact Set.mem_insert_of_mem _ (hj j hjn')
      · rw [show j = n by omega]; exact Set.mem_insert _ _

end Loops

/-! ## The four blocks of a job -/

def H2qtSegs {w : ℕ} (J : SelectorTileScheduledJob w) (row : ℕ) (μ : ℕ → ℤ) : Prop :=
  Seg μ row J.rowWords ∧ Seg μ J.p.metadata.start (J.p.packedMetadata J.h) ∧
    Seg μ J.p.leftCoef (J.p.coefficientWords J.F) ∧ Seg μ J.scatter.desc.toNat J.scatterWords

theorem H2qtSegs.transport {w : ℕ} {J : SelectorTileScheduledJob w} {row : ℕ} {μ μ' : ℕ → ℤ}
    (h : H2qtSegs J row μ) (hSame : ∀ z ∈ h2QDescCells J row, μ' z = μ z) :
    H2qtSegs J row μ' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rw [hSame _ (Or.inl (Or.inl (Or.inl ⟨by omega, by omega⟩)))]; exact h1 i hi
  · rw [hSame _ (Or.inl (Or.inl (Or.inr ⟨by omega, by omega⟩)))]; exact h2 i hi
  · rw [hSame _ (Or.inl (Or.inr ⟨by omega, by omega⟩))]; exact h3 i hi
  · rw [hSame _ (Or.inr ⟨by omega, by omega⟩)]; exact h4 i hi

theorem h2qt_seg_shift {μ : ℕ → ℤ} {org a : ℕ} {L : List ℤ} (h : Seg μ (org+a) L) :
    Seg (fun x => μ (org+x)) a L := fun i hi => by
  simp only
  rw [← Nat.add_assoc]; exact h i hi

/-- The memory facts the descriptor loop needs (from `H2QTileIn`, with the scratch at
`scratch ≥ org+hi`). -/
structure H2qtDescIn (menu : List SelectorArenaMenuAction) (T : H2QTiles) (lim : Limits)
    (μ : ℕ → ℤ) (r : Set ℤ) (scratch : ℕ) : Prop where
  spec : ∀ j < T.total, Seg μ (T.spec+20*j) (h2QSpecWords (T.jobs j) (T.base+11*j) (T.action j))
  specLive : oracleLightDenseSpan r T.spec (20*T.total)
  specW : ∀ j < T.total, ∀ z ∈ h2QSpecWords (T.jobs j) (T.base+11*j) (T.action j), |z| ≤ lim.word
  descW : ∀ j < T.total, ∀ z ∈ h2QDescWords (T.jobs j), |z| ≤ lim.word
  menu : ∀ j < T.total, ∃ a, menu[T.action j]? = some a ∧
    (T.jobs j).p.coefficientWords (T.jobs j).F = a.words
  descIn : ∀ j < T.total, ∀ z ∈ h2QDescCells (T.jobs j) (T.base+11*j), T.lo ≤ z ∧ z < T.hi
  arena : ∀ j < T.total, (T.jobs j).p.endAddress < T.hi
  specLo : T.spec+20*T.total ≤ T.org+T.lo
  loHi : T.lo ≤ T.hi
  hiScratch : T.org+T.hi ≤ scratch
  scratchRoom : scratch+10 ≤ lim.space
  apart : ∀ i < T.total, ∀ j < T.total, i ≠ j →
    Disjoint (h2QDescCells (T.jobs i) (T.base+11*i)) (h2QDescCells (T.jobs j) (T.base+11*j))
  row : ∀ j < T.total, ∀ z : ℕ, T.base+11*j ≤ z → z < T.base+11*j+11 →
    (z < (T.jobs j).p.leftCoef ∨ (T.jobs j).p.metadata.start+51 ≤ z) ∧
    ((z : ℤ) < (T.jobs j).scatter.desc ∨ (T.jobs j).scatter.desc+6 ≤ z)
  totalW : (T.total : ℤ) ≤ lim.word

/-- Clock of the descriptor procedure. -/
def h2qtDescTime (T : H2QTiles) : ℕ :=
  (∑ j ∈ Finset.range T.total, (h2qtJobTime (T.jobs j) (T.action j)+30))+120

theorem h2qt_desc_imeets {menu : List SelectorArenaMenuAction} {lim : Limits} {P : Program}
    {base d : ℕ} (hAt : H2qtAt menu P base) {T : H2QTiles} {μ : ℕ → ℤ} {r : Set ℤ}
    {scratch : ℕ} (hIn : H2qtDescIn menu T lim μ r scratch)
    (hw : (lim.space : ℤ) ≤ lim.word) (hOne : (1 : ℤ) ≤ lim.word) (hd : d+4 < lim.depth) :
    IMeets lim P (base+1) d [(T.total : ℤ), (T.spec : ℤ), (scratch : ℤ), (T.org : ℤ)] μ r
      (h2qtDescTime T) fun _ μ' r' =>
        (∀ j < T.total, H2qtSegs (T.jobs j) (T.base+11*j) (fun a => μ' (T.org+a))) ∧
        (∀ z, (∀ j < T.total, ∀ y ∈ h2QDescCells (T.jobs j) (T.base+11*j), z ≠ T.org+y) →
          Outside scratch 10 z → μ' z = μ z) ∧ r ⊆ r' := by
  refine IMeets.of_body hAt.desc ?_
  unfold h2qtDescBody
  have h1 : ∑ j ∈ Finset.range T.total, (h2qtJobTime (T.jobs j) (T.action j)+29) ≤
      ∑ j ∈ Finset.range T.total, (h2qtJobTime (T.jobs j) (T.action j)+30) :=
    Finset.sum_le_sum (fun j _ => by omega)
  have hSR := hIn.scratchRoom
  have hSW : ((scratch+9 : ℕ) : ℤ) ≤ lim.word := by
    have : ((scratch+9 : ℕ) : ℤ) ≤ (lim.space : ℤ) := by exact_mod_cast (by omega : scratch+9 ≤ lim.space)
    omega
  have hOW : ((T.org : ℕ) : ℤ) ≤ lim.word := by
    have := hIn.hiScratch
    have : ((T.org : ℕ) : ℤ) ≤ (lim.space : ℤ) := by exact_mod_cast (by omega : T.org ≤ lim.space)
    omega
  refine IEnds.seq 45 (h2qt_zeros_iends (scratch := scratch) (by simp [frame]) hw 9
    (by omega)) ?_ (by simp [h2qtDescTime])
  rintro σ₀ r₀ ⟨hl₀, hm₀, hk₀, hz₀⟩
  have e2 : σ₀.loc 2 = scratch := by simp [hl₀, frame]
  have e3 : σ₀.loc 3 = T.org := by simp [hl₀, frame]
  refine IEnds.seq 7 (IEnds.store (Q := fun σ' r' => σ' = ⟨σ₀.loc,
      Function.update σ₀.mem (scratch+9) (T.org : ℤ)⟩ ∧ r' = insert ((scratch+9 : ℕ) : ℤ) r₀)
    ⟨trivial, by simp; omega, by simp [Expr.val, Op.eval, e2]; rw [abs_of_nonneg (by omega)]; push_cast; omega⟩
    trivial (by simp [Expr.val, Op.eval, e2, Limits.Addr]; push_cast; omega) ⟨trivial, trivial⟩
    trivial (by simp [Expr.cost]) ⟨by simp [Expr.val, Op.eval, e2, e3] <;> push_cast <;> rfl,
      by simp [Expr.val, Op.eval, e2]⟩) ?_ (by simp [h2qtDescTime] <;> omega)
  rintro σ₁ r₁ ⟨rfl, rfl⟩
  -- the loop
  let Inv : ℕ → State → Set ℤ → Prop := fun j σ r' =>
    σ.loc 0 = T.total ∧ σ.loc 1 = T.spec ∧ σ.loc 2 = scratch ∧ σ.loc 3 = T.org ∧
    σ.mem (scratch+9) = T.org ∧
    (∀ i < j, H2qtSegs (T.jobs i) (T.base+11*i) (fun a => σ.mem (T.org+a))) ∧
    (∀ z, (∀ i < j, ∀ y ∈ h2QDescCells (T.jobs i) (T.base+11*i), z ≠ T.org+y) →
      Outside scratch 10 z → σ.mem z = μ z) ∧ r ⊆ r' ∧
    (∀ j : ℕ, j < 10 → (scratch : ℤ)+(j : ℤ) ∈ r')
  refine IEnds.seq ((∑ j ∈ Finset.range T.total, (h2qtJobTime (T.jobs j) (T.action j)+29))+6)
    (IEnds.forSum (i := 4) (hi := v 0) (Q := fun σ r' => Inv T.total σ r') Inv T.total
      (fun j => h2qtJobTime (T.jobs j) (T.action j)+21) ?_ ?_ (fun σ r' _ h => h) ?_ hIn.totalW ?_)
    ?_ ?_
  · refine ⟨by simp [hl₀, frame], by simp [hl₀, frame], by simp [hl₀, frame],
      by simp [hl₀, frame], by simp, fun i hi => absurd hi (by omega), fun z _ hs => ?_,
      hk₀.trans (Set.subset_insert _ _), fun j hj => ?_⟩
    · simp only
      rw [Function.update_of_ne (by unfold Outside at hs; omega)]
      exact (hm₀ z (by unfold Outside at hs ⊢; omega))
    · by_cases hj9 : j < 9
      · exact Set.mem_insert_of_mem _ (hz₀ j hj9)
      · rw [show j = 9 by omega]; push_cast; exact Set.mem_insert _ _
  · rintro j σ r' hj hc ⟨g0, g1, g2, g3, gO, gS, gF, gK, gZ⟩
    obtain ⟨a, ha, hca⟩ := hIn.menu j hj
    have hlohi := hIn.loHi
    have hsl := hIn.specLo
    have hhs := hIn.hiScratch
    have hDescIn := hIn.descIn j hj
    have hSpecIn : Seg σ.mem (T.spec+20*j) (h2QSpecWords (T.jobs j) (T.base+11*j) (T.action j)) := by
      intro i hi
      have hL : (h2QSpecWords (T.jobs j) (T.base+11*j) (T.action j)).length = 20 := by
        simp [h2QSpecWords, SelectorTileScheduledJob.dispatchRowArgs]
      rw [hL] at hi
      rw [gF _ (fun i' hi' y hy => by
          have := (hIn.descIn i' (by omega) _ hy).1
          omega)
        (by unfold Outside; omega)]
      exact hIn.spec j hj i (by rw [hL]; exact hi)
    have hJob := h2qt_job_imeets (d := d+1) hAt (T.jobs j) (row := T.base+11*j) (act := T.action j)
      (spec := T.spec+20*j) (scratch := scratch) (org := T.org) (μ := σ.mem) (r := r') hSpecIn
      (fun i hi => by
        have := hIn.specLive (20*j+i) (by omega) (by push_cast; omega)
        have h := gK this
        push_cast at h ⊢
        convert h using 1
        ring)
      (hIn.specW j hj) (hIn.descW j hj) ha hca gZ gO hIn.scratchRoom
      (fun z hz => by have := (hDescIn z hz).2; omega)
      (by have := hIn.arena j hj; omega)
      (fun i hi => ⟨fun y hy => by have := (hDescIn _ hy).1; omega, by omega⟩)
      (hIn.row j hj) hw hOne (by omega)
    refine IEnds.call hJob (by
        intro e he
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
        rcases he with rfl | rfl | rfl
        · simp only [Expr.Safe, Expr.val, Op.eval, g1, hc]
          refine ⟨trivial, ⟨by push_cast; omega, trivial, ?_⟩, ?_⟩
          · rw [abs_of_nonneg (by omega)]; push_cast; omega
          · rw [abs_of_nonneg (by omega)]; push_cast; omega
        · trivial
        · trivial)
      (by simp [Expr.val, Op.eval, g1, g2, g3, hc]) (by
        intro e he
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
        rcases he with rfl | rfl | rfl <;> exact reads_reg rfl) (by omega)
      (by simp [Expr.cost]; omega) ?_
    rintro - μ' r'' ⟨⟨g1', g2', g3', g4', gF'⟩, gK'⟩
    refine ⟨by simp [hc], by simp [g0], by simp [g1], by simp [g2], by simp [g3], ?_,
      fun i hi => ?_, fun z hz hs => ?_, gK.trans gK', fun j' hj' => gK' (gZ j' hj')⟩
    · change μ' (scratch+9) = T.org
      rw [gF' _ (fun y hy => by have := (hDescIn y hy).2; omega) (by unfold Outside; omega)]
      exact gO
    · by_cases hij : i = j
      · subst hij
        exact ⟨h2qt_seg_shift g1', h2qt_seg_shift g2', h2qt_seg_shift g3', h2qt_seg_shift g4'⟩
      · refine (gS i (by omega)).transport (fun z hz => ?_)
        simp only
        refine gF' (T.org+z) (fun y hy he => Set.disjoint_left.mp (hIn.apart i (by omega) j hj hij)
          hz (by rw [show z = y by omega]; exact hy))
          (by have := (hIn.descIn i (by omega) z hz).2
              unfold Outside; omega)
    · change μ' z = μ z
      rw [gF' z (hz j (by omega)) (by unfold Outside at hs ⊢; omega)]
      exact gF z (fun i hi => hz i (by omega)) hs
  · rintro j σ r' hj hc ⟨g0, -, -, -, -, -, -, -, -⟩
    exact ⟨trivial, by simp [Expr.val, g0], trivial⟩
  · simp only [Expr.cost]
    have : ∑ j ∈ Finset.range T.total, (1+(h2qtJobTime (T.jobs j) (T.action j)+21)+7) =
        ∑ j ∈ Finset.range T.total, (h2qtJobTime (T.jobs j) (T.action j)+29) :=
      Finset.sum_congr rfl (fun j _ => by ring)
    rw [this]
  · rintro σ r' ⟨-, -, -, -, -, gS, gF, gK, -⟩
    exact IEnds.set (by simp [Expr.Safe]; omega) trivial
      (by simp only [Expr.cost, h2qtDescTime]; omega) ⟨gS, gF, gK⟩
  · simp only [h2qtDescTime]
    omega

end H2QT
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / C5Q_tiles (part d): the image dump and the power of two

* `h2qt_dump_imeets`: the dump writes `h2ImageWords (h2QRegionImage μ lo hi base total)` at `ip`.
* `h2qt_pow_imeets`: `2^n`, without touching memory.
-/

namespace APSPResearch
namespace Frontier
namespace H2QT

open Light

theorem h2qt_seg_imageWords {μ : ℕ → ℤ} :
    ∀ (img : List (ℕ × ℤ)) (ip : ℕ),
      (∀ i (hi : i < img.length), μ (ip+2*i) = (img[i].1 : ℤ) ∧ μ (ip+2*i+1) = img[i].2) →
      Seg μ ip (h2ImageWords img) := by
  intro img
  induction img with
  | nil => intro ip _; simp [h2ImageWords, Seg]
  | cons p img ih =>
    intro ip h
    have hT := ih (ip+2) (fun i hi => by
      have := h (i+1) (by simp; omega)
      simp only [List.getElem_cons_succ] at this
      rw [show ip+2+2*i = ip+2*(i+1) by ring]
      exact this)
    have h0 := h 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.mul_zero, Nat.add_zero] at h0
    intro i hi
    simp only [h2ImageWords, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at hi ⊢
    rcases i with _ | _ | i
    · simpa using h0.1
    · simpa using h0.2
    · simp only [List.cons_append, List.nil_append, List.getElem_cons_succ]
      have := hT i (by simp only [h2ImageWords] at *; omega)
      rw [show ip+(i+1+1) = ip+2+i by ring]
      exact this

theorem h2qt_regionImage_get {μ : ℕ → ℤ} {lo hi base total i : ℕ}
    (hi' : i < (h2QRegionImage μ lo hi base total).length) :
    (h2QRegionImage μ lo hi base total)[i] =
      if i < hi-lo then (lo+i, μ (lo+i)) else if i = hi-lo then (100, (base : ℤ))
        else (101, (total : ℤ)) := by
  rw [h2QRegionImage_length] at hi'
  simp only [h2QRegionImage]
  by_cases h : i < hi-lo
  · rw [List.getElem_append_left (by simpa using h)]
    simp [h]
  · rw [List.getElem_append_right (by simpa using h)]
    simp only [List.length_map, List.length_range, h, ite_false]
    by_cases h' : i = hi-lo
    · simp [h']
    · have : i-(hi-lo) = 1 := by omega
      simp [this, h']

section Dump

variable {lim : Limits} {P : Program} {d : ℕ}

theorem IEnds.storeAtThen {σ : State} {r : Set ℤ} {T : ℕ} {a e : Expr} {s : Stmt}
    {Q : State → Set ℤ → Prop} (A : ℕ) (z : ℤ)
    (ha : a.Safe lim σ) (he : e.Safe lim σ) (hav : a.val σ = A) (hev : e.val σ = z)
    (hA : A < lim.space) (hra : OracleNativeExpressionReads σ r a)
    (hre : OracleNativeExpressionReads σ r e) (hT : a.cost+e.cost+1 ≤ T)
    (h : IEnds lim P d s ⟨σ.loc, Function.update σ.mem A z⟩ (insert (A : ℤ) r)
      (T-(a.cost+e.cost+1)) Q) :
    IEnds lim P d (.store a e ;; s) σ r T Q :=
  IEnds.seq _ (IEnds.store (Q := fun σ' r' => σ' = ⟨σ.loc, Function.update σ.mem A z⟩ ∧
      r' = insert (A : ℤ) r) ha he (by rw [hav]; exact ⟨by omega, by exact_mod_cast hA⟩) hra hre
    le_rfl ⟨by rw [hav, hev, Int.toNat_natCast], by rw [hav]⟩) (by rintro _ _ ⟨rfl, rfl⟩; exact h) hT

theorem IEnds.setAtThen {σ : State} {r : Set ℤ} {T x : ℕ} {e : Expr} {s : Stmt}
    {Q : State → Set ℤ → Prop} (z : ℤ) (he : e.Safe lim σ) (hev : e.val σ = z)
    (hre : OracleNativeExpressionReads σ r e) (hT : e.cost+1 ≤ T)
    (h : IEnds lim P d s ⟨Function.update σ.loc x z, σ.mem⟩ r (T-(e.cost+1)) Q) :
    IEnds lim P d (.set x e ;; s) σ r T Q :=
  IEnds.seq _ (IEnds.set (Q := fun σ' r' => σ' = ⟨Function.update σ.loc x z, σ.mem⟩ ∧ r' = r)
    he hre le_rfl ⟨by rw [hev], rfl⟩) (by rintro _ _ ⟨rfl, rfl⟩; exact h) hT

def h2qtDumpTime (lo hi : ℕ) : ℕ := 40*(hi-lo)+60

set_option maxHeartbeats 1000000 in
theorem h2qt_dump_imeets {p lo hi ip base total org : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    (hp : P[p]? = some h2qtDumpBody) (hLoHi : lo ≤ hi) (hHiIp : org+hi ≤ ip)
    (hRoom : ip+2*(hi-lo)+4 ≤ lim.space) (hw : (lim.space : ℤ) ≤ lim.word)
    (h101 : (101 : ℤ) ≤ lim.word) (hBase : (base : ℤ) ≤ lim.word) (hTotal : (total : ℤ) ≤ lim.word)
    (hLive : ∀ a, lo ≤ a → a < hi → ((org+a : ℕ) : ℤ) ∈ r) :
    IMeets lim P p d [(lo : ℤ), (hi : ℤ), (ip : ℤ), (base : ℤ), (total : ℤ), (org : ℤ)] μ r
      (h2qtDumpTime lo hi) fun _ μ' r' =>
      Seg μ' ip (h2ImageWords (h2QRegionImage (fun a => μ (org+a)) lo hi base total)) ∧
      SameOutside μ μ' ip (2*(hi-lo)+4) ∧
      oracleLightDenseSpan r' ip
        (2*(h2QRegionImage (fun a => μ (org+a)) lo hi base total).length) ∧ r ⊆ r' := by
  refine IMeets.of_body hp ?_
  unfold h2qtDumpBody
  set n := hi-lo with hn
  have hipW : ((ip+2*n+4 : ℕ) : ℤ) ≤ lim.word := by
    have : ((ip+2*n+4 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hRoom
    omega
  let Inv : ℕ → State → Set ℤ → Prop := fun j σ r' =>
    σ.loc 0 = lo ∧ σ.loc 1 = hi ∧ σ.loc 2 = ip ∧ σ.loc 3 = base ∧ σ.loc 4 = total ∧
    σ.loc 5 = org ∧
    (∀ i < j, σ.mem (ip+2*i) = ((lo+i : ℕ) : ℤ) ∧ σ.mem (ip+2*i+1) = μ (org+(lo+i))) ∧
    (∀ z, Outside ip (2*j) z → σ.mem z = μ z) ∧ r ⊆ r' ∧
    (∀ t : ℕ, t < 2*j → (ip : ℤ)+(t : ℤ) ∈ r')
  refine IEnds.seq (n*((v 1 -' v 0).cost+26+7)+(v 1 -' v 0).cost+5)
    (IEnds.for (i := 6) (hi := v 1 -' v 0) (Q := fun σ r' => Inv n σ r') Inv n 26 ?_ ?_
      (fun σ r' _ h => h) ?_ (by omega) le_rfl) ?_ (by simp [Expr.cost, h2qtDumpTime]; omega)
  · refine ⟨by simp [frame], by simp [frame], by simp [frame], by simp [frame], by simp [frame],
      by simp [frame], fun i hi => absurd hi (by omega), fun z _ => rfl, le_rfl, fun t ht => absurd ht (by omega)⟩
  · rintro j σ r' hj hc ⟨g0, g1, g2, g3, g4, g5, gD, gF, gK, gL⟩
    have hlo : σ.mem (org+(lo+j)) = μ (org+(lo+j)) := gF _ (by unfold Outside; omega)
    have hrd : ((org : ℤ)+(lo : ℤ)+(j : ℤ)) ∈ r' := by
      have := gK (hLive (lo+j) (by omega) (by omega)); push_cast at this
      rw [add_assoc]; exact this
    have hS : ((ip+2*n+4 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hRoom
    push_cast at hS hipW
    have ea1 : (v 2 +' v 6 +' v 6).val σ = ((ip+2*j : ℕ) : ℤ) := by
      simp only [Expr.val, Op.eval, g2, hc]; push_cast; ring
    have ee1 : (v 0 +' v 6).val σ = ((lo+j : ℕ) : ℤ) := by
      simp only [Expr.val, Op.eval, g0, hc]; push_cast; ring
    refine IEnds.seq 11 (IEnds.store (Q := fun σ' r'' =>
        σ' = ⟨σ.loc, Function.update σ.mem (ip+2*j) ((lo+j : ℕ) : ℤ)⟩ ∧
          r'' = insert ((ip+2*j : ℕ) : ℤ) r') ?_ ?_ ?_ (reads_reg rfl) (reads_reg rfl)
      (by simp [Expr.cost]) ?_) ?_ (by omega)
    · simp only [Expr.Safe, Expr.val, Op.eval, g2, hc, abs_le, true_and]; push_cast; omega
    · simp only [Expr.Safe, Expr.val, Op.eval, g0, hc, abs_le, true_and]; push_cast; omega
    · rw [ea1]; simp only [Limits.Addr]; push_cast; omega
    · rw [ea1, ee1, Int.toNat_natCast]; exact ⟨rfl, rfl⟩
    rintro σ1 r1 ⟨rfl, rfl⟩
    have hm1 : (Function.update σ.mem (ip+2*j) ((lo+j : ℕ) : ℤ)) (org+(lo+j)) = μ (org+(lo+j)) := by
      rw [Function.update_of_ne (by omega), hlo]
    have ea2 : (v 2 +' v 6 +' v 6 +' k 1).val ⟨σ.loc, Function.update σ.mem (ip+2*j)
        ((lo+j : ℕ) : ℤ)⟩ = ((ip+2*j+1 : ℕ) : ℤ) := by
      simp only [Expr.val, Op.eval, g2, hc]; push_cast; ring
    have ee2 : (M (v 5 +' v 0 +' v 6)).val ⟨σ.loc, Function.update σ.mem (ip+2*j)
        ((lo+j : ℕ) : ℤ)⟩ = μ (org+(lo+j)) := by
      simp only [Expr.val, Op.eval, g0, g5, hc]
      rw [show ((org : ℤ)+(lo : ℤ)+(j : ℤ)).toNat = org+(lo+j) by omega, hm1]
    refine IEnds.store ?_ ?_ ?_ (reads_reg rfl) ⟨reads_reg rfl, ?_⟩ (by simp [Expr.cost]) ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, g2, hc, abs_le, true_and]; push_cast; omega
    · simp only [Expr.Safe, Expr.val, Op.eval, g0, g5, hc, abs_le, true_and, Limits.Addr]
      push_cast; omega
    · rw [ea2]; simp only [Limits.Addr]; push_cast; omega
    · simp only [Expr.val, Op.eval, g0, g5, hc]
      exact Set.mem_insert_of_mem _ hrd
    rw [ea2, ee2, Int.toNat_natCast]
    refine ⟨by simp [hc], by simp [g0], by simp [g1], by simp [g2], by simp [g3], by simp [g4],
      by simp [g5], fun i hi => ?_, fun z hz => ?_, ?_, fun t ht => ?_⟩
    · by_cases hij : i = j
      · subst hij
        refine ⟨?_, by simp⟩
        simp only
        rw [Function.update_of_ne (by omega), Function.update_self]
      · obtain ⟨a1, a2⟩ := gD i (by omega)
        simp only
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), a1,
          Function.update_of_ne (by omega), Function.update_of_ne (by omega), a2]
        exact ⟨rfl, rfl⟩
    · unfold Outside at hz
      simp only
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact gF z (by unfold Outside; omega)
    · exact gK.trans ((Set.subset_insert _ _).trans (Set.subset_insert _ _))
    · by_cases ht1 : t < 2*j
      · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (gL t ht1))
      · by_cases ht2 : t = 2*j
        · subst ht2
          refine Set.mem_insert_of_mem _ ?_
          have : ((ip+2*j : ℕ) : ℤ) = (ip : ℤ)+((2*j : ℕ) : ℤ) := by push_cast; ring
          rw [← this]; exact Set.mem_insert _ _
        · have : ((ip+2*j+1 : ℕ) : ℤ) = (ip : ℤ)+(t : ℤ) := by push_cast; omega
          rw [← this]; exact Set.mem_insert _ _
  · rintro j σ r' hj hc ⟨g0, g1, -, -, -, -, -, -, -, -⟩
    refine ⟨⟨trivial, trivial, ?_⟩, by simp [Expr.val, Op.eval, g0, g1]; omega, ⟨trivial, trivial⟩⟩
    simp only [Expr.val, Op.eval, g0, g1]; rw [abs_le]; constructor <;> omega
  · rintro σ r' ⟨g0, g1, g2, g3, g4, g5, gD, gF, gK, gL⟩
    have hS : ((ip+2*n+4 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hRoom
    push_cast at hS hipW
    refine IEnds.setAtThen ((ip+2*n : ℕ) : ℤ) ?_ ?_ (reads_reg rfl)
      (by simp [Expr.cost, h2qtDumpTime]; omega) ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, g0, g1, g2, abs_le, true_and]; push_cast; omega
    · simp only [Expr.val, Op.eval, g0, g1, g2]; push_cast; omega
    refine IEnds.storeAtThen (ip+2*n) 100 (by simp [Expr.Safe] <;> omega) (by simp [Expr.Safe] <;> omega)
      (by simp [Expr.val]) (by simp [Expr.val]) (by omega) (reads_reg rfl) (reads_reg rfl)
      (by simp [Expr.cost, h2qtDumpTime]; omega) ?_
    refine IEnds.storeAtThen (ip+2*n+1) base ?_ (by simp [Expr.Safe])
      (by simp [Expr.val, Op.eval]) (by simp [Expr.val, g3]) (by omega) (reads_reg rfl)
      (reads_reg rfl) (by simp [Expr.cost, h2qtDumpTime]; omega) ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, abs_le, true_and, Function.update_self]
      push_cast; omega
    refine IEnds.storeAtThen (ip+2*n+2) 101 ?_ (by simp [Expr.Safe] <;> omega)
      (by simp [Expr.val, Op.eval]) (by simp [Expr.val]) (by omega) (reads_reg rfl)
      (reads_reg rfl) (by simp [Expr.cost, h2qtDumpTime]; omega) ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, abs_le, true_and, Function.update_self]
      push_cast; omega
    refine IEnds.storeAtThen (ip+2*n+3) total ?_ (by simp [Expr.Safe])
      (by simp [Expr.val, Op.eval]) (by simp [Expr.val, g4]) (by omega) (reads_reg rfl)
      (reads_reg rfl) (by simp [Expr.cost, h2qtDumpTime]; omega) ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, abs_le, true_and, Function.update_self]
      push_cast; omega
    refine IEnds.set (by simp [Expr.Safe] <;> omega) trivial
      (by simp [Expr.cost, h2qtDumpTime]; omega) ⟨?_, fun z hz => ?_, fun t h0 h1 => ?_, ?_⟩
    · simp only
      refine h2qt_seg_imageWords _ ip (fun i hi' => ?_)
      rw [h2qt_regionImage_get hi']
      rw [h2QRegionImage_length] at hi'
      by_cases h1 : i < n
      · rw [if_pos (by omega)]
        obtain ⟨a1, a2⟩ := gD i h1
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega), a1,
          Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega), a2]
        exact ⟨rfl, rfl⟩
      · by_cases h2 : i = n
        · subst h2
          rw [if_neg (by omega), if_pos (by omega)]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_self,
            Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            show ip+2*n+1 = ip+2*n+1 from rfl, Function.update_self]
          exact ⟨by norm_num, rfl⟩
        · have h3 : i = n+1 := by omega
          subst h3
          rw [if_neg (by omega), if_neg (by omega)]
          rw [Function.update_of_ne (by omega), show ip+2*(n+1) = ip+2*n+2 by ring,
            Function.update_self, show ip+2*n+2+1 = ip+2*n+3 by ring,
            Function.update_self]
          exact ⟨by norm_num, rfl⟩
    · unfold Outside at hz
      simp only
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact gF z (by unfold Outside; omega)
    · rw [h2QRegionImage_length] at h1
      obtain ⟨t, rfl⟩ := Int.eq_ofNat_of_zero_le h0
      have h1' : t < 2*n+4 := by omega
      by_cases ht : t < 2*n
      · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
          (Set.mem_insert_of_mem _ (gL t ht))))
      · have : t = 2*n ∨ t = 2*n+1 ∨ t = 2*n+2 ∨ t = 2*n+3 := by omega
        rcases this with rfl | rfl | rfl | rfl
        · refine Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ?_))
          convert Set.mem_insert _ _ using 1; push_cast; ring
        · refine Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ?_)
          convert Set.mem_insert _ _ using 1; push_cast; ring
        · refine Set.mem_insert_of_mem _ ?_
          convert Set.mem_insert _ _ using 1; push_cast; ring
        · convert Set.mem_insert _ _ using 1; push_cast; ring
    · exact gK.trans (fun x hx => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hx))))

theorem h2qt_pow_imeets {p n : ℕ} {μ : ℕ → ℤ} {r : Set ℤ} (hp : P[p]? = some h2qtPowBody)
    (hW : ((2^n : ℕ) : ℤ) ≤ lim.word) :
    IMeets lim P p d [(n : ℤ)] μ r (12*n+20) fun ret μ' r' =>
      ret = ((2^n : ℕ) : ℤ) ∧ μ' = μ ∧ r' = r := by
  refine IMeets.of_body hp ?_
  unfold h2qtPowBody
  have hn : (n : ℤ) ≤ lim.word := by
    have : n < 2^n := Nat.lt_two_pow_self
    have : (n : ℤ) < ((2^n : ℕ) : ℤ) := by exact_mod_cast this
    omega
  have h1 : (1 : ℤ) ≤ lim.word := by
    have : 1 ≤ 2^n := Nat.one_le_two_pow
    have : (1 : ℤ) ≤ ((2^n : ℕ) : ℤ) := by exact_mod_cast this
    omega
  refine IEnds.setAtThen 1 (by simpa [Expr.Safe] using h1) (by simp [Expr.val]) trivial
    (by simp [Expr.cost]) ?_
  let J : ℕ → State → Set ℤ → Prop := fun u σ r' =>
    σ.loc 0 = n ∧ σ.loc 1 = ((2^u : ℕ) : ℤ) ∧ σ.mem = μ ∧ r' = r
  refine IEnds.seq (n*((v 0).cost+4+7)+(v 0).cost+5)
    (IEnds.for (i := 2) (hi := v 0) (Q := fun σ r' => J n σ r') J n 4 ?_ ?_ (fun σ r' _ h => h) ?_
      hn le_rfl) ?_ (by simp [Expr.cost]; omega)
  · exact ⟨by simp [frame], by simp, rfl, rfl⟩
  · rintro u σ r' hu hc ⟨g0, g1, gm, rfl⟩
    have hpu : 2^(u+1) ≤ 2^n := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpu' : ((2^u : ℕ) : ℤ)+((2^u : ℕ) : ℤ) ≤ lim.word := by
      have : ((2^(u+1) : ℕ) : ℤ) ≤ ((2^n : ℕ) : ℤ) := by exact_mod_cast hpu
      push_cast at this hW ⊢; rw [pow_succ] at this; omega
    refine IEnds.set ⟨trivial, trivial, ?_⟩ ⟨trivial, trivial⟩ (by simp [Expr.cost]) ⟨?_, ?_⟩
    · simp only [Expr.val, Op.eval, g1]
      rw [abs_of_nonneg (by positivity)]; exact hpu'
    · simp [hc]
    · refine ⟨by simp [g0], ?_, gm, rfl⟩
      simp only [Function.update_apply, show (1 : ℕ) ≠ 2 by decide, ite_false, Expr.val, Op.eval,
        g1, ite_true]
      push_cast; ring
  · rintro u σ r' hu hc ⟨g0, -, -, -⟩
    exact ⟨trivial, by simp [Expr.val, g0], trivial⟩
  · rintro σ r' ⟨g0, g1, gm, rfl⟩
    exact IEnds.set trivial trivial (by simp [Expr.cost]; omega) ⟨by simp [Expr.val, g1], gm, rfl⟩

end Dump

end H2QT
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / C5Q_tiles (part d): the tile library

`frontierH2C5Q_tiles_done : type_of% @frontierH2C5Q_tiles`.

The main procedure (`h2qtMainBody`) reads the record `[fr,w,total,base,spec,lo,hi,stage,width]`,
computes the origin `org = fr-lo` (the shadow of raw address `a` is the Light cell `org+a`),
writes every job's descriptors in the shadow (`h2qt_desc_imeets`, scratch at `lower`), dumps the
pairs `(a, mem (org+a))` for `a ∈ [lo,hi)` and the cells 100/101 as the image at `ip = org+hi+9`
(`h2qt_dump_imeets`), computes `2^(w-1)` (`h2qt_pow_imeets`) and writes the record `[bound]` at
`r' = org+hi` and the header `[bias,bound,2^(w-1),2^w,bias+stage,width,ip,len]` at `r'+1`.
Light layout:

```
org+hi : record   +1..+8 : header   ip = org+hi+9 : image (2·len words)
lower = ip+2·len : window bottom (scratch: 10 words)   bias = lower+2^(w-1)   bound = bias+2^(w-1)
```
-/

namespace APSPResearch
namespace Frontier
namespace H2QT

open Light

/-! ## Helpers -/

theorem h2qt_signed_abs {w : ℕ} {lim : Limits} {z : ℤ} (h : h2QSigned w z)
    (hW : (2 : ℤ)^(w-1) ≤ lim.word) : |z| ≤ lim.word := by
  obtain ⟨h1, h2⟩ := h
  rw [abs_le]; constructor <;> omega

theorem h2qt_segs_mem {w : ℕ} {J : SelectorTileScheduledJob w} {row : ℕ} {μ : ℕ → ℤ} {a : ℕ}
    (h : H2qtSegs J row μ) (ha : a ∈ h2QDescCells J row) : μ a ∈ h2QDescWords J := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [h2QDescWords, List.mem_append]
  rcases ha with ((ha | ha) | ha) | ha
  · obtain ⟨a0, a1⟩ := ha
    have := h1 (a-row) (by omega)
    rw [Nat.add_sub_cancel' a0] at this
    rw [this]; exact Or.inl (Or.inl (Or.inl (List.getElem_mem _)))
  · obtain ⟨a0, a1⟩ := ha
    have := h2 (a-J.p.metadata.start) (by omega)
    rw [Nat.add_sub_cancel' a0] at this
    rw [this]; exact Or.inl (Or.inl (Or.inr (List.getElem_mem _)))
  · obtain ⟨a0, a1⟩ := ha
    have := h3 (a-J.p.leftCoef) (by omega)
    rw [Nat.add_sub_cancel' a0] at this
    rw [this]; exact Or.inl (Or.inr (List.getElem_mem _))
  · obtain ⟨a0, a1⟩ := ha
    have := h4 (a-J.scatter.desc.toNat) (by omega)
    rw [Nat.add_sub_cancel' a0] at this
    rw [this]; exact Or.inr (List.getElem_mem _)

theorem h2qt_desc_prep {w : ℕ} {J : SelectorTileScheduledJob w} {row a : ℕ}
    (ha : a ∈ h2QDescCells J row) : a ∈ h2PreparedCells J row := by
  rcases ha with ((ha | ha) | ha) | ha
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ha)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ha)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ha))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr ha)))

theorem h2qt_data_prep {w : ℕ} {J : SelectorTileScheduledJob w} {row a : ℕ}
    (ha : a ∈ h2QDataCells J) : a ∈ h2PreparedCells J row := by
  rcases ha with (ha | ha) | ha
  · exact Or.inl (Or.inl (Or.inr ha))
  · exact Or.inl (Or.inr ha)
  · exact Or.inr ha

theorem h2qt_log_sq {w : ℕ} (hw : 1 ≤ w) : Nat.log 2 ((2^w)^2+1) = 2*w := by
  have e : (2^w)^2 = 2^(2*w) := by rw [← pow_mul, Nat.mul_comm]
  have h1 : 2 ≤ 2^(2*w) := by
    calc 2 = 2^1 := rfl
      _ ≤ 2^(2*w) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2^(2*w+1) = 2^(2*w)*2 := pow_succ 2 (2*w)
  have a1 : 2^(2*w) ≤ (2^w)^2+1 := by rw [e]; exact Nat.le_succ _
  have a2 : (2^w)^2+1 < 2^(2*w+1) := by
    rw [e, h2]
    linarith
  exact Nat.log_eq_of_pow_le_of_lt_pow a1 a2

/-- Shadow preparation from the descriptor blocks and the operands. -/
theorem h2qt_virtual {w : ℕ} {J : SelectorTileScheduledJob w} {row : ℕ} {μ μ' : ℕ → ℤ}
    (hSegs : H2qtSegs J row μ') (hData : H2QDataReady J μ)
    (hSame : ∀ a ∈ h2QDataCells J, μ' a = μ a) : H2VirtualPrepared J 0 μ' row := by
  obtain ⟨h1, h2, h3, h4⟩ := hSegs
  obtain ⟨dL, dR, dI, dO⟩ := hData
  refine ⟨by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h4,
    fun word => ?_, fun word => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · have := (finFunctionFinEquiv word).isLt
    rw [Nat.zero_add, hSame _ (Or.inl (Or.inl ⟨by omega, by omega⟩))]
    exact dL word
  · have := (finFunctionFinEquiv word).isLt
    rw [Nat.zero_add, hSame _ (Or.inl (Or.inr ⟨by omega, by omega⟩))]
    exact dR word
  · rw [Nat.zero_add, hSame _ (Or.inr ⟨j, hj, Or.inl rfl⟩)]
    exact dI j hj
  · rw [Nat.zero_add, hSame _ (Or.inr ⟨j, hj, Or.inr rfl⟩)]
    exact dO j hj

theorem h2qt_load_gives {lim : Limits} {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {x j a : ℕ}
    (hx : frame l x = a) (hA : a+j < lim.space) (hw : (lim.space : ℤ) ≤ lim.word) {z : ℤ}
    (hz : μ (a+j) = z) (hr : (a : ℤ)+(j : ℤ) ∈ r) :
    (M (v x +' k j)).Gives lim ⟨frame l, μ⟩ z ∧
      OracleNativeExpressionReads ⟨frame l, μ⟩ r (M (v x +' k j)) := by
  have hA' : ((a+j : ℕ) : ℤ) < lim.space := by exact_mod_cast hA
  push_cast at hA'
  refine ⟨⟨⟨⟨trivial, by simp; omega, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · simp only [Expr.val, Op.eval, hx]; rw [abs_of_nonneg (by omega)]; omega
  · simp only [Expr.val, Op.eval, hx, Limits.Addr]; constructor <;> omega
  · simp only [Expr.val, Op.eval, hx]
    rw [show ((a : ℤ)+(j : ℤ)).toNat = a+j by omega, hz]
  · simp only [OracleNativeExpressionReads, Expr.val, Op.eval, hx]
    exact ⟨⟨trivial, trivial⟩, hr⟩

theorem IEnds.loadToThen {lim : Limits} {P : Program} {d : ℕ} {l : List ℤ} {μ : ℕ → ℤ}
    {r : Set ℤ} {T x y j a : ℕ} {s : Stmt} {Q : State → Set ℤ → Prop} {z : ℤ}
    (hx : frame l x = a) (hA : a+j < lim.space) (hw : (lim.space : ℤ) ≤ lim.word)
    (hz : μ (a+j) = z) (hr : (a : ℤ)+(j : ℤ) ∈ r) (hT : 5 ≤ T)
    (h : IEnds lim P d s ⟨frame (setLocal l y z), μ⟩ r (T-5) Q) :
    IEnds lim P d (.set y (M (v x +' k j)) ;; s) ⟨frame l, μ⟩ r T Q := by
  obtain ⟨g, rd⟩ := h2qt_load_gives (r := r) hx hA hw hz hr
  exact IEnds.setToThen z g rd (by simp [Expr.cost]; omega) h

/-! ## The main procedure -/

/-- The window bottom `lower = ip+2·len` with `ip = org+hi+9`, `len = hi-lo+2`. -/
def h2qtLower (T : H2QTiles) : ℕ := T.org+T.hi+13+2*(T.hi-T.lo)

/-- The memory after the header stores. -/
def h2qtHdr (T : H2QTiles) (pw : ℕ) (μ : ℕ → ℤ) : ℕ → ℤ :=
  let bias := h2qtLower T+pw
  let bound := bias+pw
  Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update (Function.update μ (T.org+T.hi)
      (bound : ℤ)) (T.org+T.hi+1) (bias : ℤ)) (T.org+T.hi+2) (bound : ℤ)) (T.org+T.hi+3) (pw : ℤ))
      (T.org+T.hi+4) ((pw : ℤ)+pw)) (T.org+T.hi+5) ((bias : ℤ)+T.stage)) (T.org+T.hi+6)
      (T.width : ℤ)) (T.org+T.hi+7) ((T.org+T.hi+9 : ℕ) : ℤ)) (T.org+T.hi+8) ((T.hi-T.lo+2 : ℕ) : ℤ)

/-- Clock of the main procedure. -/
def h2qtMainTime (T : H2QTiles) : ℕ :=
  h2qtDescTime T+h2qtDumpTime T.lo T.hi+(12*(T.w-1)+20)+400

/-- The program part: what the main procedure computes. -/
def H2qtMainPost (T : H2QTiles) (mem : ℕ → ℤ) (live : Set ℤ) (ret : ℤ) (μ' : ℕ → ℤ)
    (r' : Set ℤ) : Prop :=
  ret = ((T.org+T.hi : ℕ) : ℤ) ∧ ∃ μ₁ μ₂ : ℕ → ℤ,
    (∀ j < T.total, H2qtSegs (T.jobs j) (T.base+11*j) (fun a => μ₁ (T.org+a))) ∧
    (∀ z, (∀ j < T.total, ∀ y ∈ h2QDescCells (T.jobs j) (T.base+11*j), z ≠ T.org+y) →
      Outside (h2qtLower T) 10 z → μ₁ z = mem z) ∧
    Seg μ₂ (T.org+T.hi+9)
      (h2ImageWords (h2QRegionImage (fun a => μ₁ (T.org+a)) T.lo T.hi T.base T.total)) ∧
    SameOutside μ₁ μ₂ (T.org+T.hi+9) (2*(T.hi-T.lo)+4) ∧
    μ' = h2qtHdr T (2^(T.w-1)) μ₂ ∧ live ⊆ r' ∧
    oracleLightDenseSpan r' (T.org+T.hi+9)
      (2*(h2QRegionImage (fun a => μ₁ (T.org+a)) T.lo T.hi T.base T.total).length) ∧
    (∀ i : ℕ, i < 9 → ((T.org+T.hi : ℕ) : ℤ)+(i : ℤ) ∈ r')

set_option maxHeartbeats 4000000 in
theorem h2qt_main_imeets {menu : List SelectorArenaMenuAction} {lim : Limits} {P : Program}
    {base d : ℕ} (hAt : H2qtAt menu P base) {T : H2QTiles} {mem : ℕ → ℤ} {live : Set ℤ}
    {a₀ : ℤ} {r fr : ℕ} (hIn : H2QTileIn menu T lim mem live r fr) (hd : d+6 ≤ lim.depth)
    (hSp : fr+h2QTileCells T ≤ lim.space) (hW : (lim.space : ℤ) ≤ lim.word) :
    IMeets lim P (base+0) d [a₀, (r : ℤ), (fr : ℤ)] mem live (h2qtMainTime T)
      (H2qtMainPost T mem live) := by
  obtain ⟨hSeg, hRLive, hRSpec, hSpecLo, hLoFr, h128, hLoHi, hw1, hHiW, hWord, hSpecs, hSpecLive,
    hMenu, hData, hPrepIn, hJobIn, hApart, hDataApart, hDescSigned, hRegion, hBase, hStage,
    hRow⟩ := hIn
  subst hLoFr
  -- the powers
  obtain ⟨pw, hpw⟩ : ∃ pw, pw = 2^(T.w-1) := ⟨_, rfl⟩
  have hP2 : 2^T.w = 2*pw := by
    rw [hpw, ← pow_succ']; congr 1; omega
  rw [← hpw] at hHiW hBase hStage
  have hP2Z : ((2^T.w : ℕ) : ℤ) = 2*(pw : ℤ) := by rw [hP2]; push_cast; ring
  rw [hP2Z] at hWord
  have hpwZ : (2 : ℤ)^(T.w-1) = (pw : ℤ) := by rw [hpw]; push_cast; rfl
  have hpw128 : 128 ≤ pw := by omega
  have hWpw : 4*(pw : ℤ) ≤ lim.word := by nlinarith
  have hCells : h2QTileCells T = 3*(T.hi-T.lo)+2*pw+4*T.w+64 := by
    simp only [h2QTileCells, hP2]
  rw [hCells] at hSp
  have hSpZ : ((T.org+T.lo+(3*(T.hi-T.lo)+2*pw+4*T.w+64) : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast hSp) hW
  push_cast at hSpZ
  have hLower : h2qtLower T = T.org+T.hi+13+2*(T.hi-T.lo) := rfl
  -- record words
  have m (i : ℕ) (hi : i < 9) := hSeg i (by simp; omega)
  have m1 : mem (r+1) = T.w := m 1 (by omega)
  have m2 : mem (r+2) = T.total := m 2 (by omega)
  have m3 : mem (r+3) = T.base := m 3 (by omega)
  have m4 : mem (r+4) = T.spec := m 4 (by omega)
  have m5 : mem (r+5) = T.lo := m 5 (by omega)
  have m6 : mem (r+6) = T.hi := m 6 (by omega)
  have m7 : mem (r+7) = T.stage := m 7 (by omega)
  have m8 : mem (r+8) = T.width := m 8 (by omega)
  have rl (i : ℕ) (hi : i < 9) : (r : ℤ)+(i : ℤ) ∈ live := hRLive i (by omega) (by exact_mod_cast hi)
  have hrsp : r+9 < lim.space := by omega
  have hSigAbs (z : ℤ) (hz : h2QSigned T.w z) : |z| ≤ lim.word :=
    h2qt_signed_abs hz (by rw [hpwZ]; omega)
  have hEndA (j : ℕ) (hj : j < T.total) : (T.jobs j).p.endAddress < T.hi := by
    have hse : (T.jobs j).p.start ≤ (T.jobs j).p.endAddress := by
      simp only [SelectorTileArena.endAddress, SelectorTileArena.records, SelectorTileArena.stack,
        SelectorTileArena.offset, SelectorTileArena.space, SelectorTileArena.power,
        SelectorTileArena.outputWork, SelectorTileArena.products, SelectorTileArena.rightWork,
        SelectorTileArena.leftWork, SelectorTileArena.rightInput, SelectorTileArena.leftInput,
        SelectorTileArena.metadata, SelectorTileArena.leftCoef, SelectorTileArena.rightCoef,
        SelectorTileArena.outCoef, SelectorTileMetadataLayout.limit]
      omega
    have := hJobIn ((T.jobs j).p.endAddress : ℤ)
      (Or.inr ⟨j, hj, Or.inr (Or.inl ⟨by exact_mod_cast hse, le_rfl⟩)⟩)
    omega
  have hDescIn : H2qtDescIn menu T lim mem live (h2qtLower T) :=
    { spec := fun j hj => (hSpecs j hj).1
      specLive := hSpecLive
      specW := fun j hj z hz => hSigAbs z ((hSpecs j hj).2 z hz)
      descW := fun j hj z hz => hSigAbs z (hDescSigned j hj z hz)
      menu := hMenu
      descIn := fun j hj z hz => hPrepIn j hj z (h2qt_desc_prep hz)
      arena := hEndA
      specLo := hSpecLo
      loHi := hLoHi
      hiScratch := by rw [hLower]; omega
      scratchRoom := by rw [hLower]; omega
      apart := hApart
      row := hRow
      totalW := by omega }
  refine IMeets.of_body hAt.main ?_
  unfold h2qtMainBody
  -- the record
  refine IEnds.loadToThen (by simp [frame]) (by omega) hW m1 (rl 1 (by omega))
    (by simp [h2qtMainTime] <;> omega) ?_
  refine IEnds.loadToThen (by simp [frame]) (by omega) hW m2 (rl 2 (by omega))
    (by simp [h2qtMainTime] <;> omega) ?_
  refine IEnds.loadToThen (by simp [frame]) (by omega) hW m3 (rl 3 (by omega))
    (by simp [h2qtMainTime] <;> omega) ?_
  refine IEnds.loadToThen (by simp [frame]) (by omega) hW m4 (rl 4 (by omega))
    (by simp [h2qtMainTime] <;> omega) ?_
  refine IEnds.loadToThen (by simp [frame]) (by omega) hW m5 (rl 5 (by omega))
    (by simp [h2qtMainTime] <;> omega) ?_
  refine IEnds.loadToThen (by simp [frame]) (by omega) hW m6 (rl 6 (by omega))
    (by simp [h2qtMainTime] <;> omega) ?_
  refine IEnds.loadToThen (by simp [frame]) (by omega) hW m7 (rl 7 (by omega))
    (by simp [h2qtMainTime] <;> omega) ?_
  refine IEnds.loadToThen (by simp [frame]) (by omega) hW m8 (rl 8 (by omega))
    (by simp [h2qtMainTime] <;> omega) ?_
  -- org, org+hi, ip, len, lower
  refine IEnds.setToThen (T.org : ℤ) (by simp [frame, abs_le] <;> omega) (reads_reg rfl)
    (by simp [Expr.cost, h2qtMainTime] <;> omega) ?_
  refine IEnds.setToThen ((T.org+T.hi : ℕ) : ℤ) (by simp [frame, abs_le] <;> omega)
    (reads_reg rfl) (by simp [Expr.cost, h2qtMainTime] <;> omega) ?_
  refine IEnds.setToThen ((T.org+T.hi+9 : ℕ) : ℤ) (by simp [frame, abs_le] <;> omega)
    (reads_reg rfl) (by simp [Expr.cost, h2qtMainTime] <;> omega) ?_
  refine IEnds.setToThen ((T.hi-T.lo+2 : ℕ) : ℤ) (by simp [frame, abs_le] <;> omega)
    (reads_reg rfl) (by simp [Expr.cost, h2qtMainTime] <;> omega) ?_
  refine IEnds.setToThen ((h2qtLower T : ℕ) : ℤ) (by simp [frame, abs_le, hLower] <;> omega)
    (reads_reg rfl) (by simp [Expr.cost, h2qtMainTime] <;> omega) ?_
  -- descriptors
  refine IEnds.callToThen (h2qt_desc_imeets (d := d+1) hAt hDescIn hW (by omega) (by omega))
    ⟨by simp [Expr.Safe], by simp [frame]⟩ (by simp [OracleNativeExpressionReads]) (by omega)
    (by simp [Expr.cost, h2qtMainTime] <;> omega) ?_
  rintro - μ₁ r₁ ⟨hSegs₁, hF₁, hK₁⟩
  -- dump
  refine IEnds.callToThen (h2qt_dump_imeets (d := d+1) (lo := T.lo) (hi := T.hi)
      (ip := T.org+T.hi+9) (base := T.base) (total := T.total) (org := T.org) (μ := μ₁) (r := r₁)
      hAt.dump hLoHi (by omega)
      (by omega) hW (by omega) (by omega) (by omega)
      (fun a h0 h1 => hK₁ (hRegion a h0 h1).1))
    ⟨by simp [Expr.Safe], by simp [frame]⟩ (by simp [OracleNativeExpressionReads]) (by omega)
    (by simp [Expr.cost, h2qtMainTime] <;> omega) ?_
  rintro - μ₂ r₂ ⟨hImg₂, hF₂, hL₂, hK₂⟩
  -- 2^(w-1)
  refine IEnds.callToThen (h2qt_pow_imeets (d := d+1) (n := T.w-1) (μ := μ₂) (r := r₂) hAt.pow
      (by rw [← hpw]; omega))
    ⟨by simp [Expr.Safe, frame, abs_le] <;> omega, by simp [frame]; omega⟩
    (by simp [OracleNativeExpressionReads]) (by omega)
    (by simp [Expr.cost, h2qtMainTime] <;> omega) ?_
  rintro ret μ₃ r₃ ⟨hret, rfl, rfl⟩
  rw [← hpw] at hret
  subst hret
  simp only [setLocal]
  have hpwS : (pw : ℤ) ≤ lim.word := by omega
  refine IEnds.setToThen ((h2qtLower T+pw : ℕ) : ℤ)
    (by simp [Expr.Gives, Expr.Safe, Expr.val, Op.eval, frame, abs_le, hLower] <;> omega)
    (reads_reg rfl) (by simp [Expr.cost, h2qtMainTime] <;> omega) ?_
  simp only [setLocal]
  refine IEnds.setToThen ((h2qtLower T+pw+pw : ℕ) : ℤ)
    (by simp [Expr.Gives, Expr.Safe, Expr.val, Op.eval, frame, abs_le, hLower] <;> omega)
    (reads_reg rfl) (by simp [Expr.cost, h2qtMainTime] <;> omega) ?_
  simp only [setLocal]
  refine IEnds.storeToThen (T.org+T.hi) ((h2qtLower T+pw+pw : ℕ) : ℤ)
    (by simp [Expr.Gives, Expr.Safe, Expr.val, Op.eval, frame, abs_le, hLower] <;> omega)
    (reads_reg rfl) (reads_reg rfl) (by simp [Expr.cost, h2qtMainTime] <;> omega) ?_
  refine IEnds.storeToThen (T.org+T.hi+1) ((h2qtLower T+pw : ℕ) : ℤ)
    (by simp [Expr.Gives, Expr.Safe, Expr.val, Op.eval, frame, abs_le, hLower] <;> omega)
    (reads_reg rfl) (reads_reg rfl) (by simp [Expr.cost, h2qtMainTime] <;> omega) ?_
  refine IEnds.storeToThen (T.org+T.hi+2) ((h2qtLower T+pw+pw : ℕ) : ℤ)
    (by simp [Expr.Gives, Expr.Safe, Expr.val, Op.eval, frame, abs_le, hLower] <;> omega)
    (reads_reg rfl) (reads_reg rfl) (by simp [Expr.cost, h2qtMainTime] <;> omega) ?_
  refine IEnds.storeToThen (T.org+T.hi+3) (pw : ℤ)
    (by simp [Expr.Gives, Expr.Safe, Expr.val, Op.eval, frame, abs_le, hLower] <;> omega)
    (reads_reg rfl) (reads_reg rfl) (by simp [Expr.cost, h2qtMainTime] <;> omega) ?_
  refine IEnds.storeToThen (T.org+T.hi+4) ((pw : ℤ)+pw)
    (by simp [Expr.Gives, Expr.Safe, Expr.val, Op.eval, frame, abs_le, hLower] <;> omega)
    (reads_reg rfl) ⟨trivial, trivial⟩ (by simp [Expr.cost, h2qtMainTime] <;> omega) ?_
  refine IEnds.storeToThen (T.org+T.hi+5) (((h2qtLower T+pw : ℕ) : ℤ)+T.stage)
    (by simp [Expr.Gives, Expr.Safe, Expr.val, Op.eval, frame, abs_le, hLower] <;> omega)
    (reads_reg rfl) ⟨trivial, trivial⟩ (by simp [Expr.cost, h2qtMainTime] <;> omega) ?_
  refine IEnds.storeToThen (T.org+T.hi+6) (T.width : ℤ)
    (by simp [Expr.Gives, Expr.Safe, Expr.val, Op.eval, frame, abs_le, hLower] <;> omega)
    (reads_reg rfl) (reads_reg rfl) (by simp [Expr.cost, h2qtMainTime] <;> omega) ?_
  refine IEnds.storeToThen (T.org+T.hi+7) ((T.org+T.hi+9 : ℕ) : ℤ)
    (by simp [Expr.Gives, Expr.Safe, Expr.val, Op.eval, frame, abs_le, hLower] <;> omega)
    (reads_reg rfl) (reads_reg rfl) (by simp [Expr.cost, h2qtMainTime] <;> omega) ?_
  refine IEnds.storeToThen (T.org+T.hi+8) ((T.hi-T.lo+2 : ℕ) : ℤ)
    (by simp [Expr.Gives, Expr.Safe, Expr.val, Op.eval, frame, abs_le, hLower] <;> omega)
    (reads_reg rfl) (reads_reg rfl) (by simp [Expr.cost, h2qtMainTime] <;> omega) ?_
  refine IEnds.setTo ((T.org+T.hi : ℕ) : ℤ) (by simp [Expr.Gives, Expr.Safe, Expr.val, frame])
    (reads_reg rfl) (by simp [Expr.cost, h2qtMainTime] <;> omega) ?_
  refine ⟨by simp [setLocal, frame], μ₁, μ₃, hSegs₁, hF₁, hImg₂, hF₂, ?_, ?_, ?_, ?_⟩
  · rw [← hpw]; rfl
  · intro x hx
    have := hK₂ (hK₁ hx)
    simp only [Set.mem_insert_iff]; tauto
  · intro t h0 h1
    have := hL₂ t h0 h1
    simp only [Set.mem_insert_iff]; tauto
  · intro i hi
    simp only [Set.mem_insert_iff]
    interval_cases i <;> simp


end H2QT
end Frontier
end APSPResearch

namespace APSPResearch
namespace Frontier
namespace H2QT

open Light

theorem h2qtHdr_at (T : H2QTiles) (pw : ℕ) (μ : ℕ → ℤ) :
    h2qtHdr T pw μ (T.org+T.hi) = ((h2qtLower T+pw+pw : ℕ) : ℤ) ∧
    Seg (h2qtHdr T pw μ) (T.org+T.hi+1) [((h2qtLower T+pw : ℕ) : ℤ),
      ((h2qtLower T+pw+pw : ℕ) : ℤ), (pw : ℤ), (pw : ℤ)+pw, ((h2qtLower T+pw : ℕ) : ℤ)+T.stage,
      (T.width : ℤ), ((T.org+T.hi+9 : ℕ) : ℤ), ((T.hi-T.lo+2 : ℕ) : ℤ)] := by
  refine ⟨by simp [h2qtHdr, Function.update_apply], fun i hi => ?_⟩
  simp only [List.length_cons, List.length_nil] at hi
  interval_cases i <;> simp [h2qtHdr, Function.update_apply]

theorem h2qtHdr_other (T : H2QTiles) (pw : ℕ) (μ : ℕ → ℤ) {z : ℕ}
    (hz : z < T.org+T.hi ∨ T.org+T.hi+9 ≤ z) :
    h2qtHdr T pw μ z = μ z := by
  simp only [h2qtHdr]
  rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
    Function.update_of_ne (by omega), Function.update_of_ne (by omega),
    Function.update_of_ne (by omega), Function.update_of_ne (by omega),
    Function.update_of_ne (by omega), Function.update_of_ne (by omega),
    Function.update_of_ne (by omega)]

/-- The relocated emitter costs at most four more steps per field. -/
theorem h2qt_metaTime_le : h2qtMetaTime ≤ selectorArenaMetadataTime+204 := by
  unfold h2qtMetaTime selectorArenaMetadataTime
  rw [← h2qtMetaFields_eq]
  have key : ∀ es : List Expr, selectorArenaEmitTime (v 0 +' v 25) es ≤
      selectorArenaEmitTime (v 0) es+4*es.length := by
    intro es
    induction es with
    | nil => simp [selectorArenaEmitTime]
    | cons e es ih =>
      simp only [selectorArenaEmitTime, List.length_cons, Expr.cost] at ih ⊢
      omega
  have := key h2qtMetaFields
  have hl : h2qtMetaFields.length = 51 := rfl
  omega

/-- The per-job slack constant. -/
def h2qtK (menu : List SelectorArenaMenuAction) : ℕ := 10*menu.length+selectorJobScatterTime+400

theorem h2qt_time_le (menu : List SelectorArenaMenuAction) (T : H2QTiles)
    (hMenu : ∀ j < T.total, ∃ a, menu[T.action j]? = some a ∧
      (T.jobs j).p.coefficientWords (T.jobs j).F = a.words) :
    h2qtMainTime T ≤ (h2qtK menu+500)*h2QTileTime T+(h2qtK menu+500) := by
  have hj : ∀ j ∈ Finset.range T.total, h2qtJobTime (T.jobs j) (T.action j)+30 ≤
      h2qtK menu*h2QJobDescTime (T.jobs j) := by
    intro j hj
    rw [Finset.mem_range] at hj
    obtain ⟨a, ha, -⟩ := hMenu j hj
    have hact : T.action j < menu.length := (List.getElem?_eq_some_iff.1 ha).1
    have hI := selectorArenaInstallCoefficientsTime_le ((T.jobs j).p.coefficientWords (T.jobs j).F)
    have hM := h2qt_metaTime_le
    have h1 : h2qtJobTime (T.jobs j) (T.action j)+30 ≤
        h2QJobDescTime (T.jobs j)+(h2qtK menu-1) := by
      simp only [h2qtJobTime, h2QJobDescTime, h2qtK]; omega
    have h2 : 1 ≤ h2QJobDescTime (T.jobs j) := by simp only [h2QJobDescTime]; omega
    have h3 : 1 ≤ h2qtK menu := by simp only [h2qtK]; omega
    have : h2qtK menu*h2QJobDescTime (T.jobs j) =
        h2QJobDescTime (T.jobs j)+(h2qtK menu-1)*h2QJobDescTime (T.jobs j) := by
      conv_lhs => rw [show h2qtK menu = 1+(h2qtK menu-1) by omega]
      ring
    have : h2qtK menu-1 ≤ (h2qtK menu-1)*h2QJobDescTime (T.jobs j) := Nat.le_mul_of_pos_right _ h2
    omega
  have hS := Finset.sum_le_sum hj
  rw [← Finset.mul_sum] at hS
  simp only [h2qtMainTime, h2qtDescTime, h2qtDumpTime, h2QTileTime] at hS ⊢
  set S := ∑ j ∈ Finset.range T.total, h2QJobDescTime (T.jobs j)
  set S' := ∑ j ∈ Finset.range T.total, (h2qtJobTime (T.jobs j) (T.action j)+30)
  set K := h2qtK menu
  have hK4 : 400 ≤ K := by simp only [K, h2qtK]; omega
  have e : (K+500)*(T.hi-T.lo+2+T.w+S) = K*S+500*S+(K+500)*(T.hi-T.lo)+(K+500)*(2+T.w) := by ring
  rw [e]
  have : 40*(T.hi-T.lo) ≤ (K+500)*(T.hi-T.lo) := Nat.mul_le_mul_right _ (by omega)
  have : 12*(T.w-1) ≤ (K+500)*(2+T.w) := by
    calc 12*(T.w-1) ≤ 12*(2+T.w) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ (K+500)*(2+T.w) := Nat.mul_le_mul_right _ (by omega)
  omega

end H2QT
end Frontier
end APSPResearch

namespace APSPResearch
namespace Frontier
namespace H2QT

open Light

set_option maxHeartbeats 4000000 in
/-- The tile library. -/
def h2qtTileLib (menu : List SelectorArenaMenuAction) : H2QTileLib menu where
  lib := h2qtLib menu
  entry := 0
  C := h2qtK menu+500
  depth := 6
  scratch := 0
  spec := by
    intro base P hInst lim d T mem live a₀ r fr hIn hd hSp hW
    have hAt := h2qtAt_of_installed hInst
    obtain ⟨body, hb, σ', c, r', hex, hc, hpost⟩ :=
      h2qt_main_imeets hAt hIn hd (by simpa using hSp) hW
    obtain ⟨hret, μ₁, μ₂, hSegs, hF₁, hImg, hF₂, hμ', hK, hL, hH⟩ := hpost
    set ν : ℕ → ℤ := fun a => μ₁ (T.org+a) with hν
    have hIn' := hIn
    obtain ⟨hSeg, hRLive, hRSpec, hSpecLo, hLoFr, h128, hLoHi, hw1, hHiW, hWord, hSpecs, hSpecLive,
      hMenu, hData, hPrepIn, hJobIn, hApart, hDataApart, hDescSigned, hRegion, hBase, hStage,
      hRow⟩ := hIn'
    subst hLoFr
    obtain ⟨pw, hpw⟩ : ∃ pw, pw = 2^(T.w-1) := ⟨_, rfl⟩
    have hP2 : 2^T.w = 2*pw := by
      rw [hpw, ← pow_succ']; congr 1; omega
    rw [← hpw] at hμ' hHiW hBase hStage
    have hpwZ : (2 : ℤ)^(T.w-1) = (pw : ℤ) := by rw [hpw]; push_cast; rfl
    have hLower : h2qtLower T = T.org+T.hi+13+2*(T.hi-T.lo) := rfl
    have hCells : h2QTileCells T = 3*(T.hi-T.lo)+2*pw+4*T.w+64 := by
      simp only [h2QTileCells, hP2]
    have hTot : T.total < pw := by
      rcases Nat.eq_zero_or_pos T.total with h0 | h0
      · omega
      · have := (hPrepIn (T.total-1) (by omega) (T.base+11*(T.total-1))
          (h2qt_desc_prep (Or.inl (Or.inl (Or.inl ⟨le_rfl, by
            simp [SelectorTileScheduledJob.rowWords]⟩))))).2
        omega
    -- the cells below the free pointer and the image cells keep / take their values
    have hOut : ∀ z, z < T.org+T.hi →
        (∀ j < T.total, ∀ y ∈ h2QDescCells (T.jobs j) (T.base+11*j), z ≠ T.org+y) →
        μ₁ z = mem z := fun z hz hn => hF₁ z hn (by unfold Outside; rw [hLower]; omega)
    have hNotDesc : ∀ z, z < T.org+T.lo →
        ∀ j < T.total, ∀ y ∈ h2QDescCells (T.jobs j) (T.base+11*j), z ≠ T.org+y :=
      fun z hz j hj y hy => by have := hPrepIn j hj y (h2qt_desc_prep hy); omega
    have hμ₂ : ∀ z, z < T.org+T.hi+9 → μ₂ z = μ₁ z := fun z hz =>
      hF₂ z (by unfold Outside; omega)
    have hVal : ∀ a, T.lo ≤ a → a < T.hi → h2QSigned T.w (ν a) := by
      intro a h0 h1
      by_cases hc : ∃ j < T.total, a ∈ h2QDescCells (T.jobs j) (T.base+11*j)
      · obtain ⟨j, hj, ha⟩ := hc
        exact hDescSigned j hj _ (h2qt_segs_mem (hSegs j hj) ha)
      · push_neg at hc
        rw [hν]
        simp only
        rw [hOut (T.org+a) (by omega) (fun j hj y hy he => hc j hj (by
          rw [show a = y by omega]; exact hy))]
        exact (hRegion a h0 h1).2
    have hPrep : ∀ j < T.total, H2VirtualPrepared (T.jobs j) 0 ν (T.base+11*j) := by
      intro j hj
      refine h2qt_virtual (hSegs j hj) (hData j hj) (fun a ha => ?_)
      have := hPrepIn j hj a (h2qt_data_prep ha)
      exact hOut (T.org+a) (by omega) (fun i hi y hy he => Set.disjoint_left.1
        (hDataApart i hi j hj) hy (by rw [show y = a by omega]; exact ha))
    obtain ⟨hR0, hHdr⟩ := h2qtHdr_at T pw μ₂
    rw [← hμ'] at hR0 hHdr
    have hLen := h2QRegionImage_length ν T.lo T.hi T.base T.total
    refine ⟨body, hb, σ', c, r', T.org+T.hi, h2qtLower T+pw+pw, ?_, hex, hret, by omega, by omega,
      by rw [hCells, hLower]; omega, hR0, by simpa using hH 0 (by omega), fun z hz => ?_, ?_⟩
    · exact hc.trans (h2qt_time_le menu T hMenu)
    · rw [hμ', h2qtHdr_other T pw μ₂ (by omega), hμ₂ z (by omega)]
      exact hOut z (by omega) (hNotDesc z hz)
    refine ⟨(2^T.w)^2, h2qtLower T+pw, h2qtLower T, h2qtLower T+pw+pw, T.org+T.hi+9,
      h2QRegionImage ν T.lo T.hi T.base T.total, ⟨Nat.one_le_two_pow, hW, ?_, ?_⟩, le_rfl,
      le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · push_cast at hWord ⊢; linarith
    · have hSp' := hSp
      rw [hCells] at hSp'
      rw [h2qt_log_sq (by omega), hLower]
      simp only [Nat.add_zero] at hSp'; omega
    · rw [hLen, hLower]; omega
    · rw [hpw]
    · rw [hpw]
    · intro i hi
      have := hHdr i (by simpa using hi)
      simp only [List.length_cons, List.length_nil] at hi
      rw [this]
      interval_cases i <;> simp [hP2, hLen, ← hpw] <;> ring
    · intro t h0 h1
      obtain ⟨t, rfl⟩ := Int.eq_ofNat_of_zero_le h0
      have := hH (t+1) (by omega)
      convert this using 1; push_cast; ring
    · intro i hi
      rw [hμ', h2qtHdr_other T pw μ₂ (by omega)]
      exact hImg i hi
    · exact hL
    · exact h2QRegionImage_nodup (by omega)
    · exact h2QRegionImage_range (by rw [← hpw]; exact hHiW) (by omega) hLoHi
        (by rw [← hpw]; exact hBase) (by rw [← hpw]; exact hTot) hVal
    · exact h2QRegionImage_realizes (by omega) hPrep (hPrepIn)
    · exact h2QRegionImage_jobCells hJobIn
    · exact ⟨_, h2QRegionImage_100⟩
    · exact ⟨_, h2QRegionImage_101⟩
    · rw [hLen]

end H2QT

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / C5Q_tiles (part d): the tile library

`frontierH2C5Q_tiles_done : type_of% @frontierH2C5Q_tiles`.
-/

namespace APSPResearch
namespace Frontier

theorem frontierH2C5Q_tiles_done : stub_pi% @APSPResearch.Frontier.frontierH2C5Q_tiles.stmt :=
  fun menu => ⟨H2QT.h2qtTileLib menu⟩

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
`frontierH2C5P_plan_of_anchor_mix (C : MixCert) (hBr : H2AnchorBridge) : type_of% @frontierH2C5P_plan`
is proved here. Its inputs are:
* the three swapped parts `frontierH2Q3_dict`, `frontierH2Q3_owner` and `frontierH2Q3_csr`;
* the proved staging library `H2QS.frontierH2Q2_stage_done`;
* the proved tile library `frontierH2C5Q_tiles_done`.

**Order of constants.** The packing constants `Cp, Cs` belong to a2 and come first. With them
`h2Mix_owner C Cp Cs` fixes the menu, so b2 states `U = M.U`, `η = ε/4`, `F` and `Nh`. a2 then
gives a threshold `N`, and b2 returns a menu `M` with `M.N ≥ N`, which only raises the menu's
regularity threshold.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The column-exponent cap of `H2MMenu.hUcap`. -/
abbrev h2MUCap : ℝ := (1-fullFoldWitnessBlockExponent)/(2*fullFoldWitnessBlockExponent)-1/10^11

/-! ## The swapped parts -/

set_option linter.unusedVariables false in
/-- (a2', XL) The zeta bank and its native descriptor, plus the partitioned geometry. Its
procedures:
* reduce the source mod `p` once (this is paid by `h2EnvU`);
* decode `(i,j)`, compute the physical suffixes, query words, tags and columns;
* compute the caps and the seeded zeta columns;
* run the balanced partition search and `pick`.
-/
def frontierH2Q3_dict.stmt (C : MixCert) (ps : PlanStage) (hpc : ps.pairC ≤ planPairC) (_ :
    ∃ Cp Cs : ℝ, 0 < Cp ∧ 0 < Cs ∧ ∀ (U η : ℝ) (F Nh : ℕ), 0 < η → η ≤ h2MEtaMax → 0 ≤ U → U ≤ h2MUCap → 0 < F →
      (∃ q : ℚ, U = q) → ∃ N : ℕ, Nonempty (H2QStage (h2QStart ps) (H2ADicted' C ⟨U,Cp,Cs,η,F,Nh,N⟩ ps))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (b2', XL) The mixture owner. Its procedures: unit catalogs and shells; class digits; the
computable policy and entry rule; greedy samples; routes, anchor owners and key slots; the
marginal tables (compressed operands). -/
def frontierH2Q3_owner.stmt (C : MixCert) (ps : PlanStage) (Cp Cs : ℝ) (hCp : 0 < Cp)
    (hCs : 0 < Cs) (_ :
    ∃ (U η : ℝ) (F Nh : ℕ), 0 < η ∧ η ≤ h2MEtaMax ∧ 0 ≤ U ∧ U ≤ h2MUCap ∧ 0 < F ∧ (∃ q : ℚ, U = q) ∧
      ∀ N : ℕ, ∃ M : H2MMenu,
        Nonempty (H2QStage (H2ADicted' C ⟨U,Cp,Cs,η,F,Nh,N⟩ ps) (H2MOwned' M ps))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (c1', L) Rows, jobs and dense operands from the owner tables. Its procedures: merge rows by
word id per group; decide the jobs per (group, tag) from the entry's tile; gather the `A`
selectors from the anchor lists and the `B` panels from the compressed operands; write the
spec words and the E2 header. -/
def frontierH2Q3_csr.stmt (ps : PlanStage) (M : H2MMenu) (_ :
    ∃ B : H2QBudget, B.menu = M.tiles ∧ Nonempty (H2QStage (H2MOwned' M ps) (H2QDensed2 B))) :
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
# H2 / Q3, part a2': sub-skeleton of `frontierH2Q3_dict`

| part | stage | size |
|---|---|---|
| `frontierH2Q3D_reduce` | `h2QStart → H2Q3DRed`.  This is the only stage that runs `emod`. Its clock `3n²·emodTime ≤ K·h2EnvU` is pitfall 5. | S/M |
| `frontierH2Q3D_words` | `H2Q3DRed → H2Q3DWords`. Decode `(i,j)` of `b`. For every request `(q,r)`: positions from the reduced target, the physical suffixes `h2ALeft/h2ARight`, the query word. Then word ids, tags and columns (`cols ≈ Dm^U`), the site groups and caps, and the anchor. Writes the descriptor `H2ADictNat`. Proves `AnchorsCapped` and, on the regular set, `H2MDictPack`. | L |
| `frontierH2Q3D_bank` | `H2Q3DWords → H2Q3DBanked`. The seeded zeta columns (`h2ASeed` from the reduced bands) into the bank `[bank, bank+tags·cols·count)`, via `oracleLightHighSeededZetaBank_fromWorkers_meets`. Writes format A2 (`H2ADictAt`). | XL |
| `frontierH2Q3D_geom` | `H2Q3DBanked → H2ADicted'`. `F_eff = min(F, Fcap n)`. The unit sizes `propShare`, the `T` partitions by recursive cyclic-window search, `pick` per request (first balanced partition, checked), and the unit specs. Writes `H2MGeomAt` and the header `[fr,ra,dsc,geo]`. Proves `G.anch` (balance), and `F = Q.F`, `Sized`, `Nh` and `UnitMatches` on the regular set. | L |

Math the stages use (separate parts):
* `h2Q3D_pack` (M): the packing facts of the chosen `tags, cols, count`; `η` absorbs `runs·poly(M)`.
* `h2Q3D_sized` (M): the explicit geometry is sized and matches `C`. This covers
  `|anchor − v·mass| ≤ 2`, `n_f ≈ c·h_f`, `nmax ≤ 11·mass+2` and `baseCount ≤ count`, from the
  good catalog's density and `anchor = ⌊v·2mid⌉`.
* `h2Q3D_fcap` (S): on the regular set `Fcap n ≥ F` and the units have size `≥ Nh`.
* The frame lemmas `H2ADictAt.frame`, `H2ADictNat.frame`, `H2MGeomAt.frame` and `H2Q3RedAt.frame`
  (S). They hold because the formats only read cells below their `fr` and grow with `live`;
  `H2ADictAt.frame` uses `frontierH2C5Q_passFrame`.

Thresholds: `frontierH2Q3D_words` and `frontierH2Q3D_geom` each need large instances. They give
`N₀` and hold for every `N ≥ N₀`, so the composition takes the maximum.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## Intermediate formats -/

/-- Base address of input matrix `m` (`0 = ab` (target), `1 = bc` (left), `2 = ac` (right)). -/
def h2Q3Mat (x : OracleInst) (m : Fin 3) : ℕ := ![x.ab, x.bc, x.ac] m

/-- The reduced input at `red`: entry `(m,i,j)` at `red+m·n²+i·n+j` is the source entry mod `p`. -/
def H2Q3RedAt (x : OracleInst) (source mem : ℕ → ℤ) (live : Set ℤ) (red fr : ℕ) : Prop :=
  red+3*(x.n*x.n) ≤ fr ∧ oracleLightDenseSpan live red (3*(x.n*x.n)) ∧
  ∀ (m : Fin 3) (i j : Fin x.n),
    mem (red+m.val*(x.n*x.n)+i.val*x.n+j.val) = source (h2Q3Mat x m+i.val*x.n+j.val) % (x.p : ℤ)

/-- After `reduce`: record `[fr,ctx,red]`, the pass context at `ctx`, the reduced input. -/
def H2Q3DRed (ps : PlanStage) : H2QPred := fun lim x _ hp hn source plan b _ mem live r fr =>
  ∃ ctx red : ℕ, Seg mem r [(fr : ℤ),(ctx : ℤ),(red : ℤ)] ∧ oracleLightDenseSpan live r 3 ∧
    ctx+14 ≤ r ∧ r+3 ≤ fr ∧ H2QCtxOk ps lim x hp hn source plan b mem live ctx ∧
    H2Q3RedAt x source mem live red fr

/-- The dictionary facts of format A2 that do not involve the bank: the physical suffixes, the
tag/column bounds, the anchor cutoff and the capped anchors. -/
def H2Q3DictFacts {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp) (hn : 0 < x.n)
    (source : ℕ → ℤ) : Prop :=
  (∀ z, D.request z < D.tags ∧ D.job z < D.cols) ∧
  D.anchor ≤ selectorLowFullFoldCutoff (mid x hp) ∧
  selectorLowFullFoldCutoff (mid x hp) ≤ D.anchor+1 ∧ D.AnchorsCapped ∧
  ∀ (q : Fin x.len) (r : Fin (runs x hp)), let z := finProdFinEquiv (q,r)
    D.QL z = (oracleUnitPackedLayout x q.val hp).h2ALeft (outer x hp) source hn ∧
    D.QR z = (oracleUnitPackedLayout x q.val hp).h2ARight (outer x hp) source hn

/-- The observation (`h2AObserve`) of request `z = (q, ρ)` on the words over `I` (coordinates
through `position`). The zeta seed of `z` (`h2ASeed`, as in `H2ADictAt`) is a function of this
observation and the anchor only. -/
def h2Q3DObs {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n) (source : ℕ → ℤ)
    (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length) {I : Type}
    (position : (Fin (mid x hp+outer x hp) ⊕ Fin (mid x hp+outer x hp)) ≃ I)
    (z : Fin (h2QReqs x hp)) : (I → Option (Bool × Bool)) → ℤ :=
  (oracleUnitPackedLayout x (finProdFinEquiv.symm z).1.val hp).h2AObserve source hn plan position
    (finProdFinEquiv.symm ⟨b,hb⟩).1 (finProdFinEquiv.symm ⟨b,hb⟩).2
    (((finProdFinEquiv.symm z).2.val : ℤ)-((mid x hp+outer x hp : ℕ) : ℤ))

/-- **Column consistency.** Two requests in the same bank column `(tag, job)` have the same
observation, hence the same zeta column. (For the tag scheme of the words stage a column is a
seed `(band pair, block, run)`, and the observation depends on the request only through it.)
Without it `H2ADictAt` would ask one column for two different zeta tables. -/
def H2Q3DColOK {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp) (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) : Prop :=
  ∀ z z' : Fin (h2QReqs x hp), D.request z = D.request z' → D.job z = D.job z' →
    h2Q3DObs hn source plan b hb D.position z = h2Q3DObs hn source plan b hb D.position z'

/-- After `words`: record `[fr,r₁,dsc,tags,cols]`, where `r₁` is the `H2Q3DRed` record (below
`fr₁ ≤ r`). It holds a descriptor for a dictionary with the A2 facts that do not involve the
bank, the bank shape `tags, cols` (in the record, so the bank stage can read them), column
consistency (`H2Q3DColOK`), the bank volume cap `tags·cols·count ≤ polyBound h2Q3ValK h2Q3ValK
pars` on **every** input (the bank stage's cells), and on the regular set the packing facts
(its `bank` field is not yet meaningful). -/
def H2Q3DWords (Q : H2MDictReq) (ps : PlanStage) : H2QPred :=
  fun lim x _ hp hn source plan b hb mem live r fr =>
  ∃ (r₁ fr₁ dsc : ℕ) (D : H2ADict x hp) (e : D.I ≃ Fin (h2QSites x hp)),
    Seg mem r [(fr : ℤ),(r₁ : ℤ),(dsc : ℤ),(D.tags : ℤ),(D.cols : ℤ)] ∧
    oracleLightDenseSpan live r 5 ∧ fr₁ ≤ r ∧ r+5 ≤ fr ∧
    H2Q3DRed ps lim x hp hn source plan b hb mem live r₁ fr₁ ∧
    H2ADictNat D e mem live dsc r ∧ H2Q3DictFacts D hn source ∧
    H2Q3DColOK D hn source plan b hb ∧
    D.tags*(D.cols*D.count) ≤ polyBound h2Q3ValK h2Q3ValK [x.n] ∧
    (h2Regular Q.N (foldedScratchOracleTask.pars x) → H2MDictPack Q.U Q.Cp Q.Cs Q.η D)

/-- After `bank`: record `[fr,ra,dsc]` with format A2 at `ra`, the descriptor of the same
dictionary, the bank-cell cap on **every** cell of the bank (`H2ADictCellCap`, for every input),
and the packing facts on the regular set. -/
def H2Q3DBanked (Q : H2MDictReq) (ps : PlanStage) : H2QPred :=
  fun lim x _ hp hn source plan b hb mem live r fr =>
  ∃ (ra fra dsc : ℕ) (D : H2ADict x hp) (e : D.I ≃ Fin (h2QSites x hp)),
    Seg mem r [(fr : ℤ),(ra : ℤ),(dsc : ℤ)] ∧ oracleLightDenseSpan live r 3 ∧ fra ≤ r ∧ r+3 ≤ fr ∧
    H2ADictAt ps D lim hn source plan b hb mem live ra fra ∧ H2ADictNat D e mem live dsc r ∧
    H2ADictCellCap D mem r ∧ selectorLowFullFoldCutoff (mid x hp) ≤ D.anchor+1 ∧
    (h2Regular Q.N (foldedScratchOracleTask.pars x) → H2MDictPack Q.U Q.Cp Q.Cs Q.η D)

/-! ## The native stages -/

set_option linter.unusedVariables false in
/-- (reduce, native S/M) `3n²` calls of `emod` (one per input entry) into the table `red`. The
clock is `3n²·(43(log₂(U+1)+1)+34) ≤ K·h2EnvU`. No later stage runs `emod`; every read of the
source mod `p` goes through `red`. -/
def frontierH2Q3D_reduce.stmt (ps : PlanStage) (_ : Nonempty (H2QStage (h2QStart ps) (H2Q3DRed ps))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (words, native L) The query words, the descriptor and the column chunking. The packing
constants `Cp, Cs` are fixed here, independently of `U` and `η`. `U` is rational: `cols` must
lie in the window `[Dm^U/2, Dm^U]`, whose width in the exponent tends to `0`, so the program
computes `cols` from the fixed numerator and denominator of `U` (one program per `U`). `Cp`,
`Cs` and `η` only bound from above and stay real. -/
def frontierH2Q3D_words.stmt (ps : PlanStage) (_ :
    ∃ Cp Cs : ℝ, 0 < Cp ∧ 0 < Cs ∧ ∀ Q : H2MDictReq, Q.Cp = Cp → Q.Cs = Cs → 0 < Q.η →
      0 ≤ Q.U → Q.U ≤ h2MUCap → (∃ q : ℚ, Q.U = q) → ∃ N₀ : ℕ, ∀ N, N₀ ≤ N →
        Nonempty (H2QStage (H2Q3DRed ps) (H2Q3DWords { Q with N := N } ps))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (bank, native XL) The seeded zeta bank of the descriptor's dictionary. -/
def frontierH2Q3D_bank.stmt (Q : H2MDictReq) (ps : PlanStage) (hη : 0 < Q.η)
    (hηM : Q.η ≤ h2MEtaMax) (hpc : ps.pairC ≤ planPairC) (_ :
    Nonempty (H2QStage (H2Q3DWords Q ps) (H2Q3DBanked Q ps))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (geom, native L) The partitioned geometry with its tables, and the a2 output. The output
`H2ADictedAt'` includes the size cap `H2MGeoCap C G` **for every input**:
* `F ≤ sites`;
* `L+1 ≤ |C.g.sizes|`;
* `T·(nmax+1)^(F(L+1)) ≤ n+sites+1`.
On the regular set it holds above the threshold `N₀`, because the left side is `polylog(n)`. On
every other input the stage must fall back to a cheap geometry, for example `F = T = 1`, `L = 0`
(one unit holding all sites, `sizes = 0`), which gives `nmax+1 ≤ sites+1`. The stage tests the
cap natively and falls back when it fails. -/
def frontierH2Q3D_geom.stmt (C : MixCert) (ps : PlanStage) (Q : H2MDictReq) (hF : 0 < Q.F)
    (hUq : ∃ q : ℚ, Q.U = q) (_ :
    ∃ N₀ : ℕ, ∀ N, N₀ ≤ N →
      Nonempty (H2QStage (H2Q3DBanked { Q with N := N } ps) (H2ADicted' C { Q with N := N } ps))) :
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
# H2 / Q3, a2' `bank`: sub-skeleton of `frontierH2Q3D_bank`

The bank of format A2 must be written by **one** stage: every later stage keeps the cells below
its `fr`, and the zeta transform rewrites every column. So the static tables come first, then
the fill stage writes the A2 header and the whole bank, then a small pack stage writes the record.

| part | stage | size |
|---|---|---|
| `frontierH2Q3K_tabs` | `H2Q3DWords → H2Q3KTabs`. The column representatives (`repT`, one pass over the requests), the orders, the mask-block offsets and the LCM powers. | M |
| `frontierH2Q3K_fill` | `H2Q3KTabs → H2Q3KFilled`. The A2 header `[fra,ctx,bank,tags,cols,count]` at `ra`, then the bank right above it: for every column `(t,c)` with a representative `z`, the seeded zeta column of `z`; every other column is zero.
| `frontierH2Q3K_pack` | `H2Q3KFilled → H2Q3DBanked`. The record `[fr,ra,dsc]`; `H2ADictNat` from the words record (frame); the cell cap by `h2Q3K_cellCap`; the packing facts (`H2MDictPack` does not read `bank`). | S |

The sizes
`h2Q3KColWs`, `h2Q3KFillWork`, `h2Q3KFillCells` are defined below.

* `h2Q3K_cellCap` (M): every-input bound of a zeta cell, from `(s·p)^4 ≤ n` (`InputFacts`).
* `h2Q3K_guard` (S): `H2QCtxOk` gives `p ≤ n` and `(s·p)^4 ≤ n`.
* `h2Q3K_fillCost` (M): the fill work on the regular set.
* `h2Q3K_obsZeta` (S): column consistency turns a representative's zeta column into the zeta
  column of every request in it.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## Objects -/

open Classical in
/-- The capped base of rank `j` (the leaf order of the bank rows). -/
def h2Q3KLeaf {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp) (j : Fin D.count) :
    D.I → Option (Bool × Bool) :=
  letI := D.fin
  letI := D.ord
  ((alignedCappedBaseOffsetRank D.sites D.cap (alignedBlockOffsets _) rfl).symm j).val

/-- The zeta seed of request `z` (as in `H2ADictAt`). -/
def h2Q3KSeed {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp) (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (z : Fin (h2QReqs x hp)) : (D.I → Option (Bool × Bool)) → ℤ :=
  letI := D.fin
  (oracleUnitPackedLayout x (finProdFinEquiv.symm z).1.val hp).h2ASeed source hn plan D.position
    (finProdFinEquiv.symm ⟨b,hb⟩).1 (finProdFinEquiv.symm ⟨b,hb⟩).2
    (((finProdFinEquiv.symm z).2.val : ℤ)-((mid x hp+outer x hp : ℕ) : ℤ)) D.anchor

open Classical in
/-- The zeta column of request `z`, at rank `j`. -/
def h2Q3KZeta {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp) (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (z : Fin (h2QReqs x hp)) (j : Fin D.count) : ℤ :=
  letI := D.fin
  letI := D.ord
  (alignedCappedZetaTable D.sites D.cap (h2Q3KSeed D hn source plan b hb z)).get j

/-- The body of `H2Q3DWords` for explicit objects (record `[fr,r₁,dsc,tags,cols]` at `r`). -/
def H2Q3KWordsAt (Q : H2MDictReq) (ps : PlanStage) (lim : Limits) (x : OracleInst) [NeZero x.p]
    (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
    (D : H2ADict x hp) (e : D.I ≃ Fin (h2QSites x hp)) (r₁ fr₁ dsc r fr : ℕ) : Prop :=
  Seg mem r [(fr : ℤ),(r₁ : ℤ),(dsc : ℤ),(D.tags : ℤ),(D.cols : ℤ)] ∧
    oracleLightDenseSpan live r 5 ∧ fr₁ ≤ r ∧ r+5 ≤ fr ∧
    H2Q3DRed ps lim x hp hn source plan b hb mem live r₁ fr₁ ∧
    H2ADictNat D e mem live dsc r ∧ H2Q3DictFacts D hn source ∧
    H2Q3DColOK D hn source plan b hb ∧
    D.tags*(D.cols*D.count) ≤ polyBound h2Q3ValK h2Q3ValK [x.n] ∧
    (h2Regular Q.N (foldedScratchOracleTask.pars x) → H2MDictPack Q.U Q.Cp Q.Cs Q.η D)

/-- `H2Q3DWords` is `H2Q3KWordsAt` for some objects. -/
theorem h2Q3K_words_iff {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {x : OracleInst}
    [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ} {r fr : ℕ} :
    H2Q3DWords Q ps lim x hp hn source plan b hb mem live r fr ↔
      ∃ (r₁ fr₁ dsc : ℕ) (D : H2ADict x hp) (e : D.I ≃ Fin (h2QSites x hp)),
        H2Q3KWordsAt Q ps lim x hp hn source plan b hb mem live D e r₁ fr₁ dsc r fr :=
  Iff.rfl

/-! ## Intermediate formats -/

/-- The column representatives at `repT` (`tags·cols` cells, row-major `t·cols+c`): `-1` if no
request uses column `(t,c)`, else some request `z` of that column. -/
def H2Q3KRepAt {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp) (mem : ℕ → ℤ)
    (live : Set ℤ) (repT fr : ℕ) : Prop :=
  repT+D.tags*D.cols ≤ fr ∧ oracleLightDenseSpan live repT (D.tags*D.cols) ∧
  ∀ t < D.tags, ∀ c < D.cols,
    (mem (repT+t*D.cols+c) = -1 ∧ ∀ z, ¬ (D.request z = t ∧ D.job z = c)) ∨
    ∃ z : Fin (h2QReqs x hp), mem (repT+t*D.cols+c) = (z.val : ℤ) ∧ D.request z = t ∧ D.job z = c

open Classical in
/-- The static tables of the seed/zeta worker:
* `ordT`: `count` cells, `|ordinaryLeafSites (leaf j)| − 2·outer` (the baseline of every query,
  `highWalshQuery_sharedCounts`);
* `offT`: the `2^sites+1` mask-block offsets `alignedBlockOffsets` of the caps;
* `powT`: `powList 2 (walshRedistributionWeightBits (2·mid))`. -/
def H2Q3KStaticAt {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp) (mem : ℕ → ℤ)
    (live : Set ℤ) (ordT offT powT fr : ℕ) : Prop :=
  letI := D.fin
  letI := D.ord
  ordT+D.count ≤ fr ∧ oracleLightDenseSpan live ordT D.count ∧
  (∀ j : Fin D.count, mem (ordT+j.val) =
    (((ordinaryLeafSites (h2Q3KLeaf D j)).card-2*outer x hp : ℕ) : ℤ)) ∧
  offT+(2^h2QSites x hp+1) ≤ fr ∧ oracleLightDenseSpan live offT (2^h2QSites x hp+1) ∧
  (∀ m < 2^h2QSites x hp+1, mem (offT+m) =
    (((alignedBlockOffsets (alignedMaskBlockSize D.sites D.cap)).toList.getD m 0 : ℕ) : ℤ)) ∧
  powT+walshRedistributionWeightBits (2*mid x hp) ≤ fr ∧
  oracleLightDenseSpan live powT (walshRedistributionWeightBits (2*mid x hp)) ∧
  Seg mem powT (powList 2 (walshRedistributionWeightBits (2*mid x hp)))

/-- After `tabs`: record `[fr,rw,repT,ordT,offT,powT,count,mid,cut,b]` with the words record at
`rw`; `count = D.count`, `mid = mid x hp` and `cut = selectorLowFullFoldCutoff mid` are stored so
that the fill driver reads them (no recomputation, no hidden `∃`). -/
def H2Q3KTabs (Q : H2MDictReq) (ps : PlanStage) : H2QPred :=
  fun lim x _ hp hn source plan b hb mem live r fr =>
  ∃ (rw frw r₁ fr₁ dsc repT ordT offT powT : ℕ) (D : H2ADict x hp) (e : D.I ≃ Fin (h2QSites x hp)),
    Seg mem r [(fr : ℤ),(rw : ℤ),(repT : ℤ),(ordT : ℤ),(offT : ℤ),(powT : ℤ),(D.count : ℤ),
      (mid x hp : ℤ),(selectorLowFullFoldCutoff (mid x hp) : ℤ),(b : ℤ)] ∧
    oracleLightDenseSpan live r 10 ∧ frw ≤ r ∧ r+10 ≤ fr ∧
    H2Q3KWordsAt Q ps lim x hp hn source plan b hb mem live D e r₁ fr₁ dsc rw frw ∧
    H2Q3KRepAt D mem live repT r ∧ H2Q3KStaticAt D mem live ordT offT powT r

/-- After `fill`: record `[fr,rw,ra]`. Format A2 at `ra` for the words dictionary with the new
`bank` (`ra+6 ≤ bank`, the bank right below the record), and every column no request uses is
zero. The words record stays at `rw` (below `frw ≤ ra`). -/
def H2Q3KFilled (Q : H2MDictReq) (ps : PlanStage) : H2QPred :=
  fun lim x _ hp hn source plan b hb mem live r fr =>
  ∃ (rw frw r₁ fr₁ dsc ra fra bank : ℕ) (D : H2ADict x hp) (e : D.I ≃ Fin (h2QSites x hp)),
    Seg mem r [(fr : ℤ),(rw : ℤ),(ra : ℤ)] ∧ oracleLightDenseSpan live r 3 ∧
    frw ≤ ra ∧ fra ≤ r ∧ r+3 ≤ fr ∧
    H2Q3KWordsAt Q ps lim x hp hn source plan b hb mem live D e r₁ fr₁ dsc rw frw ∧
    H2ADictAt ps { D with bank := bank } lim hn source plan b hb mem live ra fra ∧
    ∀ t < D.tags, ∀ c < D.cols, (∀ z, ¬ (D.request z = t ∧ D.job z = c)) →
      ∀ i < D.count, mem ({ D with bank := bank }.cell t i c) = 0

/-! ## Sizes of the fill stage -/

/-- The workspace of one heavy call of the fill (one operand context, one dictionary, or the link
generator): `64·(count+1)·(sites+8)² + 4096·(sites+8)²`. It covers the raw tables of the
dictionary pipeline (`(2L+8)·12^L` cells, `12^L ≤ count` by
`selectorHighDictionaryRawRows_le_cappedCount`), its capped layers and the reader scratch. -/
def h2Q3KColWs {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp) : ℕ :=
  64*(D.count+1)*(h2QSites x hp+8)^2+4096*(h2QSites x hp+8)^2

/-- The unit of one heavy call: `(count+1)·(sites+1)^4` plus `log₂ n+1`. The `log n` term pays the
`Θ(log n)` divisions (`z ↦ (q,ρ)`, slab, band number) that `+,−,×` alone cannot do in `O(1)`. -/
def h2Q3KY {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp) : ℕ :=
  (D.count+1)*(h2QSites x hp+1)^4+(Nat.log 2 x.n+1)

/-- The fill work: per bank column (and once for the links) `h2Q3KY D`
(`(count+1)·(sites+1)^4+log₂ n+1`), plus the zeroing of the bank. -/
def h2Q3KFillWork {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp) : ℕ :=
  (D.tags*D.cols+1)*h2Q3KY D+D.tags*(D.cols*D.count)

/-- The fill cells: the header, the bank, the record, and the column workspace (zero cell, values,
links, weights, the clobber area of the weight sweep, the zeta arena and four `h2Q3KColWs`). -/
def h2Q3KFillCells {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp) : ℕ :=
  D.tags*(D.cols*D.count)+4*h2Q3KColWs D+(2*mid x hp+1)^2+20*mid x hp+64

/-! ## The native stages -/

set_option linter.unusedVariables false in
/-- (tabs, native M) Record `[fr,rw,repT,ordT,offT,powT,count,mid,cut]` (`count = offT[2^sites]`;
`mid`, `cut = selectorLowFullFoldCutoff mid` as in the words stage).
* `repT`: fill `tags·cols` cells with `-1` (the strides `t·cols` by an accumulator, no
  multiplication of unbounded words: `tags·cols ≤ polyBound` by the volume cap), then for every
  request `z` set `repT[req z·cols+job z] := z`; the last writer wins.
* `ordT`: for every rank `j`, the base `leaf j` from the rank decoder (the mask-block offsets
  `offT`, then the block-local digits base 4 by an odometer), and its count of resolved sites
  minus `2·outer`.
* `offT`: the prefix sums of `alignedMaskBlockSize` over the `2^sites` masks (masks by an
  odometer over the site bits; the block size is `4^|mask|` when every group count is within
  its cap (site table `siteTab`, caps `capTab` of `H2ADictNat`), else `0`).
* `powT`: `powList 2 (10·(2·mid)+3)` by doubling.
Clock `c·(reqs+tags·cols+2^sites·(sites+1)·(nG+1)+count·(sites+1)+mid+1)`; on the regular set
`2^sites ≤ count` and `nG ≤ sites` (`h2Q3K_fillCost` covers it); off it the volume cap and
`5^sites ≤ polyBound` bound it. Cells: the tables. -/
def frontierH2Q3K_tabs.stmt (Q : H2MDictReq) (ps : PlanStage) (hη : 0 < Q.η)
    (hηM : Q.η ≤ h2MEtaMax) (_ :
    Nonempty (H2QStage (H2Q3DWords Q ps) (H2Q3KTabs Q ps))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (pack, native S) Write `[fr',ra,dsc]`. `H2ADictAt` is the fill's; `H2ADictNat` is the words
record's (frame, `H2ADictNat.frame`; it does not read `bank`); the cell cap `H2ADictCellCap` at
the new record: a request column is a zeta column, bounded by `h2Q3K_cellCap` with
`h2Q3K_guard`; other columns are zero; the packing facts carry over (`H2MDictPack` does not read
`bank`). -/
def frontierH2Q3K_pack.stmt (Q : H2MDictReq) (ps : PlanStage) (_ :
    Nonempty (H2QStage (H2Q3KFilled Q ps) (H2Q3DBanked Q ps))) :
    Prop := True

/-! ## The math parts -/

set_option linter.unusedVariables false in
/-- (guard, math S) The pass context gives the input guard: `p ≤ n` and `(s·p)^4 ≤ n`
(`H2PassInput` → `InputFacts.guard`, `oracleLightPhysicalTrialFits 4`). -/
def h2Q3K_guard.stmt {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {mem : ℕ → ℤ} {live : Set ℤ}
    {ctx : ℕ} (h : H2QCtxOk ps lim x hp hn source plan b mem live ctx) (_ :
    x.p ≤ x.n ∧ (x.s*x.p)^4 ≤ x.n) :
    Prop := True



set_option linter.unusedVariables false in
/-- (cost, math M) **The fill and tabs work on the regular set.** `tags·cols·count ≤
Cs·reqs·p·Dm^(η−G)` (`H2MDictPack`), `(sites+1)^4 ≤ Dm^(η/2)` eventually (`sites = O(log n)`),
`Dm^η ≤ n^{(b+phase)·η} ≤ n^{h2EnvSlack/10}` by `η ≤ h2MEtaMax` (`Dm ≤ 4·s·p`), so the pack bound
fits the startup term within the envelope slack, `2^sites ≤ 12^(sites/2) ≤ count` (`selectorHighDictionaryRawRows_le_cappedCount`), so
`h2Q3KFillWork` and the tabs work are at most `K·(h2Env pars+1)`, as the old witness phase
(`selectorHighDictionaryWitnessPhaseTime_le`). The `+1` column (the link table) is covered by
`count ≤ tags·cols·count` when `tags·cols ≥ 1`, else by `count·(sites+1)^4 ≤ Dm^η` alone. -/
def h2Q3K_fillCost.stmt (Q : H2MDictReq) (hη : 0 < Q.η) (hηM : Q.η ≤ h2MEtaMax) (_ :
    ∃ K N₀ : ℕ, ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (D : H2ADict x hp),
      h2Regular (max N₀ Q.N) (foldedScratchOracleTask.pars x) →
      H2MDictPack Q.U Q.Cp Q.Cs Q.η D → @Fintype.card D.I D.fin = h2QSites x hp →
      h2Q3KFillWork D+2^h2QSites x hp*(h2QSites x hp+1)^2+h2QReqs x hp ≤
        K*(h2Env (foldedScratchOracleTask.pars x)+1)) :
    Prop := True

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Stub P: the plan stage (skeleton v2)

The plan stage stores the **one-region design** with a runtime greedy cover. The design is:
* `regions = {0}` and `sites 0 = univ`;
* `capL = capR = ⌊M/2⌋`;
* `shiftsL = shiftsR = shifts`, where `shifts` is one cover list covering every
  `(Q,q)`, `Q ∈ selectorPhysicalGoodCatalog M k`, under the half cap.

`frontierP_designGood` shows that any such cover list of length `≤ min (2^M) (18(log₂ n+1))`
gives `PlanGood … planPairC`. `frontierP_cover_exists` shows that such a list exists under the
guard, so the cover-writer target is satisfiable.

The program `frontierPBody` (ABI: the slab frame, `r12 = F = freeBase`) runs in this order:
1. `r13 := cover(…, F+6)`: the cover writer stores the ranks at `[F+6, F+6+len)`.
2. `copy(F+6, F+6+len, len)`: the right list.
3. `r15 := F+6+2len`; `param(s, p, r15+3)` stores `[⌊M/2⌋, 2^(M+k)-1]` at `r15+3`.
4. The region triple `[2^(M+k)-1, ⌊M/2⌋, ⌊M/2⌋]` at `r15`.
5. The header `[len, len, F+6, F+6+len, 1, r15]` at `F`.
6. It returns `stop = r15+3`.

* `frontierP_coverWriter : Nonempty CoverWriter` (XL). Runtime good catalog
  (`deterministicBinaryLocatorMatrices M k univ`), decode tables, and the greedy cover
  (`oracleLightPhysicalRegionalCoverLoaded_meets`), in `cheapTime` time
  (`oracleLightPhysicalRegionalPlannerClock_le`).
* `frontierP_paramWriter : Nonempty ParamWriter` (M). Computes `M = clog₄(s·p)`,
  `k = ⌈10.107·M⌉-M`, `⌊M/2⌋` and `2^(M+k)-1` with small loops.
* `frontierP_stage_of_parts` (L). Assembles the two writers into a `PlanStage`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate

noncomputable section

/-! ## P1: the design and its goodness -/

/-- The one-region design with a shared cover list. -/
def designPlan (M k : ℕ) (shifts : List (Fin M → ZMod 2)) : PhysicalFullFoldRunPlan M k ℕ where
  shiftsL := shifts
  shiftsR := shifts
  regions := {0}
  sites := fun _ => Finset.univ
  capL := fun _ => M/2
  capR := fun _ => M/2

/-- The cover condition of the design, for a list of shifts. -/
def DesignCovers (M k : ℕ) (shifts : List (Fin M → ZMod 2)) : Prop :=
  ∀ Q ∈ selectorPhysicalGoodCatalog M k, ∀ q, ∃ t ∈ shifts,
    walshRegionalTranslationGood (deterministicBinaryLocatorMatrices M k Finset.univ).1
      Q ({0} : Finset ℕ) (fun _ => Finset.univ) (fun _ => M/2) (walshVectorEquiv M q) t = true

theorem frontierP_designRegional (M k : ℕ) (shifts : List (Fin M → ZMod 2)) :
    PlanRegional (designPlan M k shifts) planPairC := by
  have hHalf (Q : WalshBandBlock M k) :
      (Q.val ∩ (Finset.univ : Finset (Fin (M+k)))).card/2 ≤ M/2 := by
    simp [Q.property]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [designPlan,planPairC]
  · intro r hr s hs hne
    simp only [designPlan,Finset.mem_singleton] at hr hs
    omega
  · intro i
    exact ⟨0,by simp [designPlan],by simp [designPlan]⟩
  · intro Q _ r _
    exact hHalf Q
  · intro Q _ r _
    exact hHalf Q
  · intro r _
    simp only [designPlan,Finset.card_univ,Fintype.card_fin]
    omega
  · simp only [designPlan,Finset.sum_singleton]
    apply Nat.le_floor
    have hM : M/2+M/2 ≤ M := by omega
    have hM' : ((M/2+M/2 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have h0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    push_cast at hM' ⊢
    nlinarith
  · simp [designPlan]
  · simp [designPlan]

/-- (P1) Any short design cover gives a good plan. -/
theorem frontierP_designGood (x : OracleInst) (hp : 0 < x.p)
    (shifts : List (Fin (mid x hp) → ZMod 2))
    (hLen : shifts.length ≤ 2^mid x hp) (hLog : shifts.length ≤ 18*(Nat.log 2 x.n+1))
    (hCov : DesignCovers (mid x hp) (outer x hp) shifts) :
    PlanGood x hp (designPlan (mid x hp) (outer x hp) shifts) planPairC := by
  refine ⟨hLen,hLen,?_,hCov,hCov,frontierP_designRegional _ _ _⟩
  change shifts.length*shifts.length ≤ ((2^1+1)*6)^2*(Nat.log 2 x.n+1)^2
  calc
    _ ≤ (18*(Nat.log 2 x.n+1))*(18*(Nat.log 2 x.n+1)) := Nat.mul_le_mul hLog hLog
    _ = _ := by ring


/-- Bit mask of the full site set. -/
theorem frontierP_siteMask_univ (N : ℕ) :
    siteMask (Finset.univ : Finset (Fin N)) = 2^N-1 := by
  unfold siteMask
  rw [Fin.sum_univ_eq_sum_range (fun i => 2^i) N, Nat.geomSum_eq (le_refl 2)]
  simp

/-! ## P2: interfaces of the two writers -/

/-- Register values for the cover writer: the slab frame with `r12 := ptr`. -/
def coverArgVals (x : OracleInst) (hp : 0 < x.p) (fr ptr : ℕ) : List ℤ :=
  foldedScratchOracleTask.args x ++ [(fr : ℤ)] ++
    [(descBase x hp fr : ℤ),loBase x fr,hiBase x hp fr,powersBase x hp fr,ptr]

/-- The runtime greedy cover writer. It stores the ranks of a design cover at `[ptr,ptr+len)`,
returns `len`, and keeps every cell below `ptr`. -/
structure CoverWriter where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  need : List ℕ → Need
  need_poly : PolyNeedN need
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (_hn : 0 < x.n)
      (source mem : ℕ → ℤ) (live : Set ℤ) (fr ptr : ℕ),
    InputFacts x hp lim source mem live fr → freeBase x hp fr ≤ ptr →
    (need (foldedScratchOracleTask.pars x)).Ok lim ptr d →
    ∃ body, P[base+entry]? = some body ∧
      ∃ (out : State) (t : ℕ) (live' : Set ℤ) (shifts : List ℕ),
        t ≤ cheapTime C (foldedScratchOracleTask.pars x) ∧
        OracleNativeInitializedExec lim P d body ⟨frame (coverArgVals x hp fr ptr),mem⟩ out t live live' ∧
        out.loc 0 = (shifts.length : ℤ) ∧
        shifts.length ≤ 2^mid x hp ∧ shifts.length ≤ 18*(Nat.log 2 x.n+1) ∧
        (∀ i : Fin shifts.length, out.mem (ptr+i.val) = (shifts.get i : ℤ) ∧
          shifts.get i < 2^mid x hp) ∧
        oracleLightDenseSpan live' ptr shifts.length ∧
        DesignCovers (mid x hp) (outer x hp)
          (shifts.map (oracleLightPhysicalRegionalDecodeShift (mid x hp))) ∧
        ∀ z < ptr, out.mem z = mem z

/-- The runtime parameters of the design: on frame `[s,p,ptr]`, it stores
`[⌊M/2⌋, 2^(M+k)-1]` at `ptr` and keeps every cell below `ptr`. -/
structure ParamWriter where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  need : List ℕ → Need
  need_poly : PolyNeedN need
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (_hn : 0 < x.n)
      (source mem : ℕ → ℤ) (live : Set ℤ) (fr ptr : ℕ),
    InputFacts x hp lim source mem live fr → freeBase x hp fr ≤ ptr →
    (need (foldedScratchOracleTask.pars x)).Ok lim ptr d →
    ∃ body, P[base+entry]? = some body ∧
      ∃ (out : State) (t : ℕ) (live' : Set ℤ),
        t ≤ cheapTime C (foldedScratchOracleTask.pars x) ∧
        OracleNativeInitializedExec lim P d body ⟨frame [(x.s : ℤ),x.p,ptr],mem⟩ out t live live' ∧
        Seg out.mem ptr [((mid x hp/2 : ℕ) : ℤ),((2^(mid x hp+outer x hp)-1 : ℕ) : ℤ)] ∧
        oracleLightDenseSpan live' ptr 2 ∧
        ∀ z < ptr, out.mem z = mem z

/-! ## P3: the assembly program -/

/-- Region triple, header and return, run after the writers. It needs `r12 = F`,
`r13 = len`, `r15 = R`, and the parameter pair stored at `R+3`. -/
def frontierPTail : Stmt :=
  .store (v 15) (M (v 15 +' k 4)) ;;
  .store (v 15 +' k 1) (M (v 15 +' k 3)) ;;
  .store (v 15 +' k 2) (M (v 15 +' k 3)) ;;
  .store (v 12) (v 13) ;;
  .store (v 12 +' k 1) (v 13) ;;
  .store (v 12 +' k 2) (v 12 +' k 6) ;;
  .store (v 12 +' k 3) (v 12 +' k 6 +' v 13) ;;
  .store (v 12 +' k 4) (k 1) ;;
  .store (v 12 +' k 5) (v 15) ;;
  .set 0 (v 15 +' k 3)

/-- Cover-writer arguments: the slab registers with `r12 := r12+6`. -/
def frontierPCoverArgs : List Expr :=
  [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12 +' k 6]

def frontierPBody (pCover pCopy pParam : ℕ) : Stmt :=
  .call pCover frontierPCoverArgs 13 ;;
  .call pCopy [v 12 +' k 6,v 12 +' k 6 +' v 13,v 13] 14 ;;
  .set 15 (v 12 +' k 6 +' v 13 +' v 13) ;;
  .call pParam [v 5,v 6,v 15 +' k 3] 14 ;;
  frontierPTail

theorem frontierP_tail_exec {lim : Limits} {P : Program} {d : ℕ} {loc mem : ℕ → ℤ} {r : Set ℤ}
    {F len R : ℕ} (hF : loc 12 = F) (hL : loc 13 = len) (hR : loc 15 = R)
    (hRF : F+6+len ≤ R) (hRoom : R+5 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (h3 : ((R+3 : ℕ) : ℤ) ∈ r) (h4 : ((R+4 : ℕ) : ℤ) ∈ r) :
    ∃ (out : State) (t : ℕ) (r' : Set ℤ), t ≤ 100 ∧
      OracleNativeInitializedExec lim P d frontierPTail ⟨loc,mem⟩ out t r r' ∧
      out.loc 0 = ((R+3 : ℕ) : ℤ) ∧
      Seg out.mem R [mem (R+4),mem (R+3),mem (R+3)] ∧
      Seg out.mem F [(len : ℤ),len,(F : ℤ)+6,(F : ℤ)+6+len,1,R] ∧
      (∀ z, (z < F ∨ (F+6 ≤ z ∧ z < R) ∨ R+3 ≤ z) → out.mem z = mem z) ∧
      oracleLightDenseSpan r' F 6 ∧ oracleLightDenseSpan r' R 3 ∧ r ⊆ r' := by
  have hR' : (R : ℤ)+5 ≤ lim.space := by exact_mod_cast hRoom
  have hRF' : (F : ℤ)+6+len ≤ R := by exact_mod_cast hRF
  refine ⟨_,_,_,?_,
    .seq (.store ?_ ?_ ?_ ?_ ?_) (.seq (.store ?_ ?_ ?_ ?_ ?_) (.seq (.store ?_ ?_ ?_ ?_ ?_)
      (.seq (.store ?_ ?_ ?_ ?_ ?_) (.seq (.store ?_ ?_ ?_ ?_ ?_) (.seq (.store ?_ ?_ ?_ ?_ ?_)
        (.seq (.store ?_ ?_ ?_ ?_ ?_) (.seq (.store ?_ ?_ ?_ ?_ ?_) (.seq (.store ?_ ?_ ?_ ?_ ?_)
          (.set ?_ ?_))))))))),
    ?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try simp only [Expr.Safe,Expr.val,Expr.cost,Op.eval,Limits.Addr,
    OracleNativeExpressionReads,hF,hL,hR,true_and,and_true]
  all_goals try simp only [toNat_natCast_add_natCast,Int.toNat_natCast]
  all_goals first | omega | (rw [abs_le]; constructor <;> omega) | (simp; done) | skip
  all_goals first
    | (push_cast at h3 h4 ⊢; simp [h3,h4]; done)
    | (simp only [abs_le]; refine ⟨⟨?_,?_,?_⟩,?_,?_⟩ <;> omega)
    | (intro i hi; simp only [List.length_cons,List.length_nil] at hi
       interval_cases i <;>
         simp (disch := omega) only [Nat.add_zero,Function.update_self,Function.update_of_ne,
           List.getElem_cons_zero,List.getElem_cons_succ] <;> rfl)
    | (intro z hz; simp (disch := omega) only [Function.update_of_ne])
    | (intro i hi hlt; simp only [Set.mem_insert_iff]; omega)
    | (intro z hz; simp only [Set.mem_insert_iff]; tauto)

theorem frontierP_inputFacts_mono {x : OracleInst} {hp : 0 < x.p} {lim : Limits}
    {source mem mem' : ℕ → ℤ} {live live' : Set ℤ} {fr : ℕ}
    (h : InputFacts x hp lim source mem live fr)
    (hMem : ∀ z < freeBase x hp fr, mem' z = mem z) (hLive : live ⊆ live') :
    InputFacts x hp lim source mem' live' fr := by
  have hlo : loBase x fr ≤ freeBase x hp fr := by simp only [freeBase,descBase,powersBase]; omega
  refine ⟨h.pre,h.guard,h.input_live.trans hLive,?_,h.word,h.space,?_,
    fun i hi hj => hLive (h.powers_live i hi hj),fun i hi hj => hLive (h.desc_live i hi hj),
    fun i hi hj => hLive (h.hi_live i hi hj)⟩
  · intro z hz
    rw [hMem z (by omega)]
    exact h.kept z hz
  · intro i hi
    rw [hMem _ (by simp only [freeBase,descBase] at hi ⊢; simp at hi; omega)]
    exact h.powers i hi

theorem frontierP_installed_append {P A B : Program} {base : ℕ}
    (h : Installed P base (A ++ B)) : Installed P base A ∧ Installed P (base+A.length) B := by
  constructor
  · intro i hi
    rw [h i (by simp; omega),List.getElem?_append_left hi]
  · intro i hi
    rw [Nat.add_assoc,h (A.length+i) (by simp; omega),List.getElem?_append_right (by omega)]
    simp

/-- Library: the body, the cover writer, the parameter writer, `copy`. -/
def frontierPLib (cw : CoverWriter) (pw : ParamWriter) (base : ℕ) : Program :=
  [frontierPBody (base+1+cw.entry)
      (base+1+(cw.lib (base+1)).length+(pw.lib (base+1+(cw.lib (base+1)).length)).length)
      (base+1+(cw.lib (base+1)).length+pw.entry)] ++
    cw.lib (base+1) ++ pw.lib (base+1+(cw.lib (base+1)).length) ++ [copyBody]

def frontierPNeedOf (cw : CoverWriter) (pw : ParamWriter) (pars : List ℕ) : Need where
  word := max (cw.need pars).word (pw.need pars).word
  cells := 11+36*(Nat.log 2 (parN pars)+1)+(cw.need pars).cells+(pw.need pars).cells
  depth := max (cw.need pars).depth (pw.need pars).depth+1

theorem frontierPNeedOf_poly (cw : CoverWriter) (pw : ParamWriter) :
    PolyNeedN (frontierPNeedOf cw pw) := by
  obtain ⟨s1,k1,h1⟩ := cw.need_poly
  obtain ⟨s2,k2,h2⟩ := pw.need_poly
  let S := max (max s1 s2) 6
  let K := max (max k1 k2) 1
  refine ⟨S+7,K,fun pars => ?_⟩
  let b := polyBound S K pars
  have hb : 1 ≤ b := one_le_polyBound S K pars
  have m1 : polyBound s1 k1 pars ≤ b := polyBound_mono (by omega) (by omega) pars
  have m2 : polyBound s2 k2 pars ≤ b := polyBound_mono (by omega) (by omega) pars
  have hn : parN pars+1 ≤ polyBound 0 1 pars := by
    simpa [polyBound,parN] using oracleParam_le_prod pars 0
  have hK : 1 ≤ K := le_max_right _ _
  have hn' : parN pars+1 ≤ b := hn.trans (polyBound_mono (s' := S) (k' := K) (Nat.zero_le _) hK pars)
  have hlog' : Nat.log 2 (parN pars) ≤ parN pars := by
    rcases Nat.eq_zero_or_pos (parN pars) with h | h
    · simp [h]
    · exact (Nat.log_lt_self 2 h.ne').le
  have hdouble : polyBound (S+7) K pars = 128*b := by
    rw [Nat.add_comm S 7, ← polyBound_mul S 7 K pars]; norm_num; rfl
  obtain ⟨a1,a2,a3⟩ := h1 pars
  obtain ⟨b1,b2,b3⟩ := h2 pars
  rw [hdouble]
  refine ⟨?_,?_,?_⟩
  · show max _ _ ≤ _
    refine max_le ?_ ?_ <;> omega
  · show 11+36*(Nat.log 2 (parN pars)+1)+_+_ ≤ _
    omega
  · show max _ _+1 ≤ _
    have := max_le (a3.trans m1) (b3.trans m2)
    omega

theorem frontierP_get_map {α β : Type*} (f : α → β) (l : List α) (i : Fin (l.map f).length)
    (hi : i.val < l.length) : (l.map f).get i = f (l.get ⟨i.val,hi⟩) := by
  simp

theorem frontierP_slab_loc (x : OracleInst) (hp : 0 < x.p) (fr : ℕ) :
    frame (slabArgVals x hp fr) 12 = (freeBase x hp fr : ℤ) ∧
    frame (slabArgVals x hp fr) 5 = (x.s : ℤ) ∧ frame (slabArgVals x hp fr) 6 = (x.p : ℤ) := by
  simp [slabArgVals,frame,foldedScratchOracleTask]

theorem frontierP_coverArgs_val (x : OracleInst) (hp : 0 < x.p) (fr : ℕ) (mem : ℕ → ℤ) :
    frontierPCoverArgs.map (·.val ⟨frame (slabArgVals x hp fr),mem⟩) =
      coverArgVals x hp fr (freeBase x hp fr+6) := by
  simp [frontierPCoverArgs,coverArgVals,slabArgVals,frame,foldedScratchOracleTask,Expr.val,Op.eval]

set_option maxHeartbeats 1000000 in
theorem frontierP_spec (cw : CoverWriter) (pw : ParamWriter) (base : ℕ) (P : Program)
    (hInst : Installed P base (frontierPLib cw pw base))
    (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
    (source mem : ℕ → ℤ) (live : Set ℤ) (fr : ℕ)
    (hIn : InputFacts x hp lim source mem live fr)
    (hNeed : (frontierPNeedOf cw pw (foldedScratchOracleTask.pars x)).Ok lim (freeBase x hp fr) d) :
    ∃ body, P[base+0]? = some body ∧
      ∃ (out : State) (t : ℕ) (live' : Set ℤ) (plan : Plan x hp) (stop : ℕ),
        t ≤ cheapTime (cw.C+pw.C+700) (foldedScratchOracleTask.pars x) ∧
        OracleNativeInitializedExec lim P d body ⟨frame (slabArgVals x hp fr),mem⟩ out t live live' ∧
        out.loc 0 = (stop : ℤ) ∧ freeBase x hp fr ≤ stop ∧
        stop ≤ freeBase x hp fr+(frontierPNeedOf cw pw (foldedScratchOracleTask.pars x)).cells ∧
        PlanStored plan out.mem live' (freeBase x hp fr) stop ∧ PlanGood x hp plan planPairC ∧
        ∀ z < freeBase x hp fr, out.mem z = mem z := by
  -- installed code
  obtain ⟨hI1,hY⟩ := frontierP_installed_append hInst
  obtain ⟨hI2,hPw⟩ := frontierP_installed_append hI1
  obtain ⟨hB,hCw⟩ := frontierP_installed_append hI2
  have hBody := hB 0 (by simp)
  simp only [List.getElem?_cons_zero,List.length_cons,List.length_nil,List.length_append] at hBody hCw hPw hY
  have hCopyCode := hY 0 (by simp)
  simp only [List.getElem?_cons_zero] at hCopyCode
  refine ⟨_,hBody,?_⟩
  -- abbreviations and need facts
  obtain ⟨hL12,hL5,hL6⟩ := frontierP_slab_loc x hp fr
  set F := freeBase x hp fr with hF
  set pars := foldedScratchOracleTask.pars x with hpars
  set Lg := Nat.log 2 x.n+1 with hLg
  have hParN : parN pars = x.n := rfl
  have hCells : F+(11+36*Lg+(cw.need pars).cells+(pw.need pars).cells) ≤ lim.space := by
    have := hNeed.cells; simp only [frontierPNeedOf,hParN] at this; exact this
  have hSp : (lim.space : ℤ) ≤ lim.word := hNeed.space
  have hDep : d+(max (cw.need pars).depth (pw.need pars).depth+1) ≤ lim.depth := by
    have := hNeed.depth; simp only [frontierPNeedOf] at this; exact this
  have hDc := le_max_left (cw.need pars).depth (pw.need pars).depth
  have hDp := le_max_right (cw.need pars).depth (pw.need pars).depth
  have hWc := le_max_left (cw.need pars).word (pw.need pars).word
  have hWp := le_max_right (cw.need pars).word (pw.need pars).word
  have hDepth : d < lim.depth := by omega
  -- 1. cover writer
  have hCwOk : (cw.need pars).Ok lim (F+6) (d+1) :=
    hNeed.mono (by simp only [frontierPNeedOf]; exact hWc)
      (by simp only [frontierPNeedOf,hParN]; omega) (by simp only [frontierPNeedOf]; omega)
  obtain ⟨bC,hCodeC,o1,t1,l1,shifts,ht1,hEx1,hRet1,hLen1,hLog1,hVals1,hSpan1,hCov1,hFrame1⟩ :=
    cw.spec _ P hCw lim (d+1) x hp hn source mem live fr (F+6) hIn (by omega) hCwOk
  set len := shifts.length with hlen
  have hLenLg : len ≤ 18*Lg := hLog1
  rw [show base+(0+1)+cw.entry = base+1+cw.entry by omega] at hCodeC
  rw [show base+(0+1+(cw.lib (base+1)).length+(pw.lib (base+1+(cw.lib (base+1)).length)).length)+0 =
    base+1+(cw.lib (base+1)).length+(pw.lib (base+1+(cw.lib (base+1)).length)).length by omega]
    at hCopyCode
  have hRoomZ : (F : ℤ)+11+36*Lg ≤ lim.space := by
    have : F+(11+36*Lg+(cw.need pars).cells+(pw.need pars).cells) ≤ lim.space := hCells
    have : F+11+36*Lg ≤ lim.space := by omega
    exact_mod_cast this
  have hLenZ : (len : ℤ) ≤ 18*Lg := by exact_mod_cast hLenLg
  have hF0 : (0 : ℤ) ≤ F := Nat.cast_nonneg _
  have hL0 : (0 : ℤ) ≤ len := Nat.cast_nonneg _
  -- call 1: cover writer
  let σ0 : State := ⟨frame (slabArgVals x hp fr),mem⟩
  have hC1 := OracleNativeInitializedExec.call (lim := lim) (P := P) (d := d) (σ := σ0) (x := 13)
    (r := live) (args := frontierPCoverArgs)
    (by
      intro e he
      simp only [frontierPCoverArgs,List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp only [Expr.Safe,Expr.val,Op.eval,σ0,hL12,true_and,abs_le] <;> push_cast <;> omega)
    (by
      intro e he
      simp only [frontierPCoverArgs,List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [OracleNativeExpressionReads])
    hCodeC hDepth (by rw [frontierP_coverArgs_val]; exact hEx1)
  let σ1 : State := ⟨Function.update σ0.loc 13 (o1.loc 0),o1.mem⟩
  -- call 2: copy
  obtain ⟨cb,hcb,o2,t2,hEx2,ht2,hPost2⟩ := copy_meets (lim := lim) (P := P) (d := d+1) hCopyCode
    (μ := o1.mem) (src := F+6) (dst := F+6+len) (n := len) hSp (by omega) (by omega) (Or.inl le_rfl)
  rw [hCopyCode,Option.some.injEq] at hcb
  subst hcb
  obtain ⟨l2,hEx2',hRange2⟩ := oracleLightCopy_initialized (r := l1) hEx2
    (by simpa [frame,oracleLightDenseSpan,OracleWalshInitializedRange] using hSpan1)
  have hArgs2 : ([v 12 +' k 6,v 12 +' k 6 +' v 13,v 13] : List Expr).map (·.val σ1) =
      [((F+6 : ℕ) : ℤ),((F+6+len : ℕ) : ℤ),(len : ℤ)] := by
    simp only [List.map_cons,List.map_nil,Expr.val,Op.eval,Function.update_apply,σ1,σ0,
      show (12:ℕ) ≠ 13 by decide,if_false,if_true,hL12,hRet1]
    push_cast; rfl
  have hC2 := OracleNativeInitializedExec.call (lim := lim) (P := P) (d := d) (σ := σ1) (x := 14)
    (r := l1) (args := [v 12 +' k 6,v 12 +' k 6 +' v 13,v 13])
    (by
      intro e he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl <;>
        simp only [Expr.Safe,Expr.val,Op.eval,σ1,σ0,hL12,hRet1,Function.update_apply,true_and,
          abs_le] <;> simp <;> push_cast <;> omega)
    (by
      intro e he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl <;> simp [OracleNativeExpressionReads])
    hCopyCode hDepth (by rw [hArgs2]; exact hEx2')
  let σ2 : State := ⟨Function.update σ1.loc 14 (o2.loc 0),o2.mem⟩
  have hσ2 : σ2.loc 12 = F ∧ σ2.loc 13 = len ∧ σ2.loc 5 = x.s ∧ σ2.loc 6 = x.p := by
    refine ⟨?_,?_,?_,?_⟩ <;> simp (disch := decide) only [σ2,σ1,σ0,Function.update_of_ne,
      Function.update_self,hL12,hRet1,hL5,hL6]
  -- set r15 := R
  set R := F+6+len+len with hR
  have hC3 : OracleNativeInitializedExec lim P d (.set 15 (v 12 +' k 6 +' v 13 +' v 13)) σ2
      { σ2 with loc := Function.update σ2.loc 15 (((v 12 +' k 6 +' v 13 +' v 13) : Expr).val σ2) }
      ((v 12 +' k 6 +' v 13 +' v 13 : Expr).cost+1) l2 l2 := by
    refine .set ?_ (by simp [OracleNativeExpressionReads])
    simp only [Expr.Safe,Expr.val,Op.eval,hσ2.1,hσ2.2.1,true_and,abs_le]
    push_cast
    refine ⟨⟨⟨by omega,by omega,by omega⟩,by omega,by omega⟩,by omega,by omega⟩
  let σ3 : State :=
    { σ2 with loc := Function.update σ2.loc 15 (((v 12 +' k 6 +' v 13 +' v 13) : Expr).val σ2) }
  have hσ3 : σ3.loc 12 = F ∧ σ3.loc 13 = len ∧ σ3.loc 15 = R ∧ σ3.loc 5 = x.s ∧ σ3.loc 6 = x.p := by
    simp only [σ3,Function.update_apply,Expr.val,Op.eval]
    simp [hσ2.1,hσ2.2.1,hσ2.2.2.1,hσ2.2.2.2,hR]
  -- call 4: parameter writer
  have hKeep12 : live ⊆ l2 := hEx1.keeps.trans hEx2'.keeps
  have hMem2 : ∀ z < F+6+len, o2.mem z = o1.mem z := fun z hz => hPost2.2 z (Or.inl hz)
  have hIn2 : InputFacts x hp lim source o2.mem l2 fr :=
    frontierP_inputFacts_mono hIn (fun z hz => by rw [hMem2 z (by omega),hFrame1 z (by omega)])
      hKeep12
  have hPwOk : (pw.need pars).Ok lim (R+3) (d+1) :=
    hNeed.mono (by simp only [frontierPNeedOf]; exact hWp)
      (by simp only [frontierPNeedOf,hParN]; omega) (by simp only [frontierPNeedOf]; omega)
  have hPw' : Installed P (base+1+(cw.lib (base+1)).length) (pw.lib (base+1+(cw.lib (base+1)).length)) := by
    intro i hi
    have h := hPw i hi
    rwa [show base+(0+1+(cw.lib (base+1)).length)+i = base+1+(cw.lib (base+1)).length+i by omega] at h
  obtain ⟨bP,hCodeP,o4,t4,l4,ht4,hEx4,hSeg4,hSpan4,hFrame4⟩ :=
    pw.spec _ P hPw' lim (d+1) x hp hn source o2.mem l2 fr (R+3) hIn2 (by omega) hPwOk
  have hArgs4 : ([v 5,v 6,v 15 +' k 3] : List Expr).map (·.val σ3) = [(x.s : ℤ),x.p,((R+3 : ℕ) : ℤ)] := by
    simp only [List.map_cons,List.map_nil,Expr.val,Op.eval,hσ3.1,hσ3.2.2.1,hσ3.2.2.2.1,hσ3.2.2.2.2]
    push_cast; rfl
  have hC4 := OracleNativeInitializedExec.call (lim := lim) (P := P) (d := d) (σ := σ3) (x := 14)
    (r := l2) (args := [v 5,v 6,v 15 +' k 3])
    (by
      intro e he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl <;>
        simp only [Expr.Safe,Expr.val,Op.eval,hσ3.2.2.1,true_and,abs_le] <;> push_cast <;> omega)
    (by
      intro e he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl <;> simp [OracleNativeExpressionReads])
    hCodeP hDepth (by rw [hArgs4]; exact hEx4)
  let σ4 : State := ⟨Function.update σ3.loc 14 (o4.loc 0),o4.mem⟩
  have hσ4 : σ4.loc 12 = F ∧ σ4.loc 13 = len ∧ σ4.loc 15 = R := by
    simp only [σ4,Function.update_apply]
    simp [hσ3.1,hσ3.2.1,hσ3.2.2.1]
  -- tail
  have h3 : ((R+3 : ℕ) : ℤ) ∈ l4 := by simpa using hSpan4 0 le_rfl (by norm_num)
  have h4 : ((R+4 : ℕ) : ℤ) ∈ l4 := by
    have := hSpan4 1 (by norm_num) (by norm_num)
    push_cast at this ⊢
    simpa [add_assoc] using this
  obtain ⟨o5,t5,l5,ht5,hEx5,hRet5,hSegR,hSegF,hFrame5,hSpanF,hSpanR,hSub5⟩ :=
    frontierP_tail_exec (P := P) (d := d) (loc := σ4.loc) (mem := o4.mem) (r := l4)
      hσ4.1 hσ4.2.1 hσ4.2.2 (by omega) (by omega) hSp h3 h4
  have hKeep1 : l1 ⊆ l2 := hEx2'.keeps
  have hKeep2 : l2 ⊆ l4 := hEx4.keeps
  have hLenMap : (shifts.map (oracleLightPhysicalRegionalDecodeShift (mid x hp))).length = len := by
    simp [hlen]
  -- the list cells survive the later writes
  have hListL : ∀ i < len, o5.mem (F+6+i) = o1.mem (F+6+i) := by
    intro i hi
    rw [hFrame5 _ (Or.inr (Or.inl ⟨by omega,by omega⟩)),hFrame4 _ (by omega),hMem2 _ (by omega)]
  have hListR : ∀ i < len, o5.mem (F+6+len+i) = o1.mem (F+6+i) := by
    intro i hi
    rw [hFrame5 _ (Or.inr (Or.inl ⟨by omega,by omega⟩)),hFrame4 _ (by omega),hPost2.1 i hi]
  have hRank : ∀ i : Fin len, shiftRank (mid x hp)
      (oracleLightPhysicalRegionalDecodeShift (mid x hp) (shifts.get i)) = shifts.get i :=
    fun i => oracleLightPhysicalRegionalDecodeShift_rank (hVals1 i).2
  refine ⟨o5,_,l5,designPlan (mid x hp) (outer x hp)
      (shifts.map (oracleLightPhysicalRegionalDecodeShift (mid x hp))),R+3,?_,
    .seq hC1 (.seq hC2 (.seq hC3 (.seq hC4 hEx5))),hRet5,by omega,?_,?_,
    frontierP_designGood x hp _ (by rw [hLenMap]; exact hLen1) (by rw [hLenMap]; exact hLog1) hCov1,?_⟩
  · -- time
    have hX : Nat.log 2 x.n+1 ≤ x.n^2*(Nat.log 2 x.n+1)^2 := by
      have h1 : 1 ≤ x.n^2 := Nat.one_le_pow _ _ hn
      have h2 : Nat.log 2 x.n+1 ≤ (Nat.log 2 x.n+1)^2 := by rw [sq]; exact Nat.le_mul_self _
      exact le_trans h2 (Nat.le_mul_of_pos_left _ h1)
    have hct : cheapTime (cw.C+pw.C+700) (foldedScratchOracleTask.pars x) =
        cheapTime cw.C (foldedScratchOracleTask.pars x)+cheapTime pw.C (foldedScratchOracleTask.pars x)+
          700*(x.n^2*(Nat.log 2 x.n+1)^2+1) := by
      have hp' : parN (foldedScratchOracleTask.pars x) = x.n := rfl
      simp only [cheapTime,hp']
      ring
    rw [hct]
    simp only [copyTime] at ht2
    simp only [frontierPCoverArgs,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]
    omega
  · simp only [frontierPNeedOf,hParN]
    omega
  · refine ⟨F+6,F+6+len,1,R,?_,?_,?_,?_,?_,le_rfl,?_,?_,?_,?_⟩
    · intro i hi
      have h := hSegF i (by simpa using hi)
      rw [h]
      simp only [designPlan,List.length_map] at hi ⊢
      simp only [List.length_cons,List.length_nil] at hi
      interval_cases i <;> simp [hlen]
    · intro i
      have hi : i.val < len := by simpa [designPlan,hLenMap] using i.isLt
      rw [hListL _ hi,(hVals1 ⟨i,hi⟩).1]
      have hg : (designPlan (mid x hp) (outer x hp)
          (shifts.map (oracleLightPhysicalRegionalDecodeShift (mid x hp)))).shiftsL.get i =
          oracleLightPhysicalRegionalDecodeShift (mid x hp) (shifts.get ⟨i,hi⟩) := by
        exact frontierP_get_map _ _ i hi
      rw [hg,hRank]
    · intro i
      have hi : i.val < len := by simpa [designPlan,hLenMap] using i.isLt
      rw [hListR _ hi,(hVals1 ⟨i,hi⟩).1]
      have hg : (designPlan (mid x hp) (outer x hp)
          (shifts.map (oracleLightPhysicalRegionalDecodeShift (mid x hp)))).shiftsR.get i =
          oracleLightPhysicalRegionalDecodeShift (mid x hp) (shifts.get ⟨i,hi⟩) := by
        exact frontierP_get_map _ _ i hi
      rw [hg,hRank]
    · simp [designPlan]
    · intro r hr
      have hr0 : r = 0 := by omega
      subst hr0
      have e0 : o4.mem (R+3) = ((mid x hp/2 : ℕ) : ℤ) := hSeg4 0 (by simp)
      have e1 : o4.mem (R+4) = ((2^(mid x hp+outer x hp)-1 : ℕ) : ℤ) := hSeg4 1 (by simp)
      have hm : siteMask ((designPlan (mid x hp) (outer x hp)
          (shifts.map (oracleLightPhysicalRegionalDecodeShift (mid x hp)))).sites 0) =
          2^(mid x hp+outer x hp)-1 := frontierP_siteMask_univ _
      intro i hi
      simp only [List.length_cons,List.length_nil] at hi
      have h := hSegR i (by simp; omega)
      rw [show R+3*0+i = R+i by omega,h,hm]
      interval_cases i
      · exact e1
      · exact e0
      · exact e0
    · simp [designPlan,hLenMap]
    · simp [designPlan,hLenMap,hR]
    · simp [hR]
    · intro i hi hlt
      have hlt' : i < 9+2*(len : ℤ) := by
        have : ((R+3-F : ℕ) : ℤ) = 9+2*len := by
          rw [show R+3-F = 9+2*len by omega]; push_cast; ring
        omega
      by_cases h6 : i < 6
      · exact hSpanF i hi h6
      by_cases h7 : i < 6+len
      · apply hSub5; apply hKeep2; apply hKeep1
        have := hSpan1 (i-6) (by omega) (by omega)
        push_cast at this ⊢
        simpa using this
      by_cases h8 : i < 6+2*len
      · apply hSub5; apply hKeep2
        have := hRange2 (i-6-len) (by omega) (by simp [frame]; omega)
        simp [frame] at this
        push_cast at this ⊢
        convert this using 1
      · have := hSpanR (i-6-2*len) (by omega) (by omega)
        convert this using 1; rw [hR]; push_cast; ring
  · intro z hz
    rw [hFrame5 _ (Or.inl hz),hFrame4 _ (by omega),hMem2 _ (by omega),hFrame1 _ (by omega)]

/-- (P-assembly) The plan stage from the two writers. -/
def frontierPStage (cw : CoverWriter) (pw : ParamWriter) : PlanStage where
  lib := frontierPLib cw pw
  entry := 0
  C := cw.C+pw.C+700
  pairC := planPairC
  need := frontierPNeedOf cw pw
  need_poly := frontierPNeedOf_poly cw pw
  spec base P hInst lim d x _ hp hn source mem live fr hIn hNeed :=
    frontierP_spec cw pw base P hInst lim d x hp hn source mem live fr hIn hNeed


set_option linter.unusedVariables false in
/-- (P-param, M) The runtime design parameters. -/
def frontierP_paramWriter.stmt (_ : Nonempty ParamWriter) :
    Prop := True



end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Sub-skeleton for `frontierP_coverWriter`

`frontierP_coverWriter : Nonempty CoverWriter` is split into four runtime phases and one
assembly. All phases use the cover-writer frame `coverArgVals x hp fr ptr`. They communicate
through memory above `ptr`, using the fixed layout below. With `M = mid`, `k = outer`,
`W = M+k`, `A = 2^M`, `B = |selectorPhysicalGoodCatalog M k|` and `cap = W.choose M`:

| region            | base                 | size          | written by |
|-------------------|----------------------|---------------|------------|
| output ranks      | `ptr`                | `room` = 18·L | greedy     |
| left matrix Γ.1   | `matBase`            | `M·W`         | locators   |
| right matrix Γ.2  | `matBase+M·W`        | `k·W`         | locators   |
| catalog count `B` | `catBase`            | 1             | catalog    |
| catalog masks     | `catBase+1`          | `cap`         | catalog    |
| acceptance tables | `tabBase`            | `A·cap`       | tables     |
| phase scratch     | `scrBase`            | phase `need`  | any        |

Here `Γ = deterministicBinaryLocatorMatrices M k univ`. Matrices are row-major
(`SelectorLocatorMatrixWords` form, as read by `selectorGoodCatalogConcrete_meets`). Catalog masks use `selectorPhysicalGoodMask`, the packed format
read by `oracleLightPhysicalRegionalPackedInversesConcrete_meets`. Table `j` stores at
`tabBase+A·j+rank w` the bit `walshRegionalTranslationGood Γ.1 Q {0} univ (M/2) (vec w) 0`,
where `Q` is the block whose mask is in cell `catBase+1+j`.

Each phase may write only to `[ptr, ptr+room)` and to cells at or above its own base. Every
phase returns an `OracleNativeInitializedExec` and a time `≤ cheapTime C`.

## Parts
* `frontierPC_locators` (native two-pass Γ): **XL** from scratch, **L–XL** by reuse.
  `deterministicBinaryLocatorMatrices` is two runs of `singleBinaryLocatorColumns`. Each run is
  `chooseLocatorColumns` with candidates `(v,0) : (Fin d → _) × (Fin 0 → _)`, score
  `binaryLocatorFamilyNumerator d 0 family` and masks `(m i, false)`. The left run has `d = M`,
  `family = univ` and `subset = Q`. The right run has `d = k`, family = the survivors and
  `subset = Qᶜ`. The proved native sweep (`selectorLocatorConfiguredColumnSweep_canonical_meets`,
  `selectorLocatorColumnSweep_native_meets`) computes the *joint* greedy
  `chooseBinaryLocatorMatrices m k univ (selectorLocatorNativeCandidates m k)`. It uses
  `width = m+k`, both mask sides and family `univ` (the subset visitor). To reuse it, three
  things must be decoupled through the whole score chain (SparseContribution, RestrictionFlags,
  AssignedContribution, FamilyTerm, BuiltCandidateScore, RankSweep):
  (a) the width from the dimensions,
  (b) the right side, disabled (`k' = 0`, all-false mask),
  (c) a family filter for the right pass (skip non-survivors, or give them score 0).
  Then a refinement lemma `singleBinaryLocatorColumns = chooseLocatorColumns …` is needed for
  the instantiated candidates. That lemma is easy, since it is the definition.
* `frontierPC_catalog` (**M**): `selectorGoodCatalogConcrete_meets` already enumerates
  `univ.filter (binaryLocatorGood Γ)` for any loaded pair `Γ`. It stores tags `mask+1`; strip
  the `+1`. Initialization is via `OracleLightGoodCatalog*Initialization`. The clock is
  `selectorGoodCatalogConcreteTime`.
* `frontierPC_tables` (**L**): `oracleLightPhysicalRegionalPackedInversesConcrete_meets`, then
  `oracleLightPhysicalRegionalCatalogTables*` / `…BuildTable_meets`, with one region
  (`sites = univ`, `cap = M/2`). Initialization and clock are new.
* `frontierPC_greedy` (**L**): `oracleLightPhysicalRegionalCatalogRequests_meets` or
  `…WriteAndCover_meets`, then `oracleLightPhysicalRegionalCoverLoaded_meets`. Volume comes from
  `oracleLightPhysicalRegionalPacked_half` (loss 2, so rounds `≤ 3(2M+k+1) ≤ 18L`). The clock
  follows `oracleLightPhysicalRegionalPlannerClock_le`. The phase also computes
  `len = min A rounds`. Initialization is new.
* `frontierPC_assemble` (**M**): four calls with the frame forwarded, then initialization and
  frame chaining, `InputFacts` monotonicity, need/time sums, and `DesignCovers` from
  `frontierPC_designCovers` (proved here).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate

noncomputable section

/-! ## Layout -/

section Layout
variable (x : OracleInst) (hp : 0 < x.p) (ptr : ℕ)

/-- The locator matrices every phase refers to. -/
abbrev pcΓ : BinaryLocatorMatrixPair (mid x hp) (outer x hp) :=
  deterministicBinaryLocatorMatrices (mid x hp) (outer x hp) Finset.univ

abbrev pcW : ℕ := mid x hp+outer x hp
abbrev pcA : ℕ := 2^mid x hp
/-- Capacity of the catalog: all `M`-subsets of `Fin W`. -/
abbrev pcCap : ℕ := (pcW x hp).choose (mid x hp)
/-- The exact catalog size. -/
abbrev pcB : ℕ := (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card
/-- Room reserved for the output ranks. -/
abbrev pcRoom : ℕ := 18*(Nat.log 2 x.n+1)

abbrev pcMatBase : ℕ := ptr+pcRoom x
abbrev pcCatBase : ℕ := pcMatBase x ptr+pcW x hp*pcW x hp
abbrev pcTabBase : ℕ := pcCatBase x hp ptr+1+pcCap x hp
abbrev pcScrBase : ℕ := pcTabBase x hp ptr+pcA x hp*pcCap x hp

end Layout

/-! ## Phase predicates -/

/-- After the locator phase, both matrices of `Γ` are stored and live. -/
def PCLocatorsReady (x : OracleInst) (hp : 0 < x.p) (ptr : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) :
    Prop :=
  (∀ (i : Fin (mid x hp)) (q : Fin (pcW x hp)),
    mem (pcMatBase x ptr+i.val*pcW x hp+q.val) = (((pcΓ x hp).1 i q).val : ℤ)) ∧
  (∀ (i : Fin (outer x hp)) (q : Fin (pcW x hp)),
    mem (pcMatBase x ptr+mid x hp*pcW x hp+i.val*pcW x hp+q.val) = (((pcΓ x hp).2 i q).val : ℤ)) ∧
  oracleLightDenseSpan live (pcMatBase x ptr) (pcW x hp*pcW x hp)

/-- After the catalog phase, the count and the packed masks of the good catalog are stored
and live. The masks enumerate the catalog. -/
def PCCatalogReady (x : OracleInst) (hp : 0 < x.p) (ptr : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) :
    Prop :=
  mem (pcCatBase x hp ptr) = (pcB x hp : ℤ) ∧
  (∃ blockAt : ℕ → WalshBandBlock (mid x hp) (outer x hp),
    (∀ j < pcB x hp, blockAt j ∈ selectorPhysicalGoodCatalog (mid x hp) (outer x hp) ∧
      mem (pcCatBase x hp ptr+1+j) = (selectorPhysicalGoodMask (blockAt j) : ℤ)) ∧
    ∀ Q ∈ selectorPhysicalGoodCatalog (mid x hp) (outer x hp), ∃ j < pcB x hp, blockAt j = Q) ∧
  oracleLightDenseSpan live (pcCatBase x hp ptr) (1+pcB x hp)

/-- Acceptance bit of block `Q` at the unshifted packed address `w`. -/
def pcAccept (x : OracleInst) (hp : 0 < x.p) (Q : WalshBandBlock (mid x hp) (outer x hp))
    (w : Fin (mid x hp) → Bool) (shift : Fin (mid x hp) → ZMod 2) : Bool :=
  walshRegionalTranslationGood (pcΓ x hp).1 Q ({0} : Finset ℕ) (fun _ => Finset.univ)
    (fun _ => mid x hp/2) (walshVectorEquiv (mid x hp) w) shift

/-- After the table phase, table `j` holds the unshifted acceptance bits of the block whose
mask is in catalog cell `j`. The tables are live. -/
def PCTablesReady (x : OracleInst) (hp : 0 < x.p) (ptr : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) :
    Prop :=
  (∀ j < pcB x hp, ∀ Q : WalshBandBlock (mid x hp) (outer x hp),
    mem (pcCatBase x hp ptr+1+j) = (selectorPhysicalGoodMask Q : ℤ) →
    ∀ w : Fin (mid x hp) → Bool,
      mem (pcTabBase x hp ptr+pcA x hp*j+(walshWordIndex (mid x hp) w).val) =
        walshLocatorBitWord (pcAccept x hp Q w 0)) ∧
  oracleLightDenseSpan live (pcTabBase x hp ptr) (pcA x hp*pcB x hp)

/-- The greedy phase's output: ranks at `ptr`, their count in `ret`, and a cover of every
block listed in the catalog cells. -/
def PCGreedyDone (x : OracleInst) (hp : 0 < x.p) (ptr : ℕ) (mem : ℕ → ℤ) (live : Set ℤ)
    (ret : ℤ) : Prop :=
  ∃ shifts : List ℕ, ret = (shifts.length : ℤ) ∧
    shifts.length ≤ 2^mid x hp ∧ shifts.length ≤ 18*(Nat.log 2 x.n+1) ∧
    (∀ i : Fin shifts.length, mem (ptr+i.val) = (shifts.get i : ℤ) ∧
      shifts.get i < 2^mid x hp) ∧
    oracleLightDenseSpan live ptr shifts.length ∧
    ∀ j < pcB x hp, ∀ Q : WalshBandBlock (mid x hp) (outer x hp),
      mem (pcCatBase x hp ptr+1+j) = (selectorPhysicalGoodMask Q : ℤ) →
      ∀ q, ∃ t ∈ shifts,
        pcAccept x hp Q q (oracleLightPhysicalRegionalDecodeShift (mid x hp) t) = true

/-! ## Phase interface -/

/-- A runtime phase of the cover writer. It runs on the cover-writer frame with the given
precondition. It establishes `post` on the final memory, live set and return value, and keeps
every cell below `ptr` and every cell in `[ptr+room, own)`. -/
structure CoverPhase
    (pre : ∀ (x : OracleInst) (_ : 0 < x.p), ℕ → (ℕ → ℤ) → Set ℤ → Prop)
    (post : ∀ (x : OracleInst) (_ : 0 < x.p), ℕ → (ℕ → ℤ) → Set ℤ → ℤ → Prop)
    (own : ∀ (x : OracleInst) (_ : 0 < x.p), ℕ → ℕ) where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  need : List ℕ → Need
  need_poly : PolyNeedN need
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (_hn : 0 < x.n)
      (source mem : ℕ → ℤ) (live : Set ℤ) (fr ptr : ℕ),
    InputFacts x hp lim source mem live fr → freeBase x hp fr ≤ ptr →
    (need (foldedScratchOracleTask.pars x)).Ok lim ptr d →
    pre x hp ptr mem live →
    ∃ body, P[base+entry]? = some body ∧
      ∃ (out : State) (t : ℕ) (live' : Set ℤ),
        t ≤ cheapTime C (foldedScratchOracleTask.pars x) ∧
        OracleNativeInitializedExec lim P d body ⟨frame (coverArgVals x hp fr ptr),mem⟩ out t
          live live' ∧
        post x hp ptr out.mem live' (out.loc 0) ∧
        ∀ z, (z < ptr ∨ (ptr+pcRoom x ≤ z ∧ z < own x hp ptr)) → out.mem z = mem z

/-- Phase 1: the two locator matrices. -/
abbrev LocatorPhase :=
  CoverPhase (fun _ _ _ _ _ => True) (fun x hp ptr mem live _ => PCLocatorsReady x hp ptr mem live)
    (fun x _hp ptr => pcMatBase x ptr)

/-- Phase 2: the good catalog. -/
abbrev CatalogPhase :=
  CoverPhase (fun x hp ptr mem live => PCLocatorsReady x hp ptr mem live)
    (fun x hp ptr mem live _ => PCCatalogReady x hp ptr mem live)
    (fun x hp' ptr => pcCatBase x hp' ptr)

/-- Phase 3: one acceptance table per catalog block. -/
abbrev TablesPhase :=
  CoverPhase (fun x hp ptr mem live => PCLocatorsReady x hp ptr mem live ∧
      PCCatalogReady x hp ptr mem live)
    (fun x hp ptr mem live _ => PCTablesReady x hp ptr mem live)
    (fun x hp ptr => pcTabBase x hp ptr)

/-- Phase 4: the greedy cover, written at `ptr`. -/
abbrev GreedyPhase :=
  CoverPhase (fun x hp ptr mem live => PCCatalogReady x hp ptr mem live ∧
      PCTablesReady x hp ptr mem live)
    (fun x hp ptr mem live ret => PCGreedyDone x hp ptr mem live ret)
    (fun x hp ptr => pcScrBase x hp ptr)

/-! ## Proved glue -/

/-- The greedy postcondition and the catalog enumeration give `DesignCovers`. -/
theorem frontierPC_designCovers (x : OracleInst) (hp : 0 < x.p) (ptr : ℕ) (mem : ℕ → ℤ)
    (live : Set ℤ) (shifts : List ℕ)
    (hCat : PCCatalogReady x hp ptr mem live)
    (hCov : ∀ j < pcB x hp, ∀ Q : WalshBandBlock (mid x hp) (outer x hp),
      mem (pcCatBase x hp ptr+1+j) = (selectorPhysicalGoodMask Q : ℤ) →
      ∀ q, ∃ t ∈ shifts,
        pcAccept x hp Q q (oracleLightPhysicalRegionalDecodeShift (mid x hp) t) = true) :
    DesignCovers (mid x hp) (outer x hp)
      (shifts.map (oracleLightPhysicalRegionalDecodeShift (mid x hp))) := by
  obtain ⟨_,⟨blockAt,hAt,hOnto⟩,_⟩ := hCat
  intro Q hQ q
  obtain ⟨j,hj,rfl⟩ := hOnto Q hQ
  obtain ⟨t,ht,hAcc⟩ := hCov j hj (blockAt j) (hAt j hj).2 q
  exact ⟨_,List.mem_map_of_mem ht,hAcc⟩

/-! ## Parts -/

set_option linter.unusedVariables false in
/-- (P-cover-1, XL / L–XL by reuse) The native two-pass locator matrices. -/
def frontierPC_locators.stmt (_ : Nonempty LocatorPhase) :
    Prop := True

set_option linter.unusedVariables false in
/-- (P-cover-2, M) The good catalog from the loaded matrices. -/
def frontierPC_catalog.stmt (_ : Nonempty CatalogPhase) :
    Prop := True

set_option linter.unusedVariables false in
/-- (P-cover-3, L) Inverses and acceptance tables, one region. -/
def frontierPC_tables.stmt (_ : Nonempty TablesPhase) :
    Prop := True

set_option linter.unusedVariables false in
/-- (P-cover-4, L) Request records and the loaded greedy cover. -/
def frontierPC_greedy.stmt (_ : Nonempty GreedyPhase) :
    Prop := True

set_option linter.unusedVariables false in
/-- (P-cover-5, M) Sequential assembly of the four phases. -/
def frontierPC_assemble.stmt (_ : Nonempty LocatorPhase → Nonempty CatalogPhase →
    Nonempty TablesPhase → Nonempty GreedyPhase → Nonempty CoverWriter) :
    Prop := True


end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Sub-skeleton for `frontierPC_locators`

Spec side: `pcΓ = deterministicBinaryLocatorMatrices M k univ` is two runs of
`singleBinaryLocatorMatrix`. This file restates both runs as one generic *pass* over an indexed
table of subsets (`locPassMatrix`). It proves the refinement (`pcΓ_fst_eq_pass`,
`pcΓ_snd_eq_pass`) for any injective enumeration of the `M`-subsets of `Fin W`.

Runtime side: the phase is four sub-phases. Each is a `CoverPhase` with `own = pcMatBase`, and
they are chained by cumulative postconditions.

| sub-phase          | pre                 | post                                  |
|--------------------|---------------------|---------------------------------------|
| `LocTablePhase`    | `True`              | `∃ e, LocTable e`                     |
| `LocLeftPhase`     | `∃ e, LocTable e`   | `∃ e, LocTable e ∧ LocLeft`           |
| `LocActPhase`      | table ∧ left        | `∃ e, LocTable e ∧ LocLeft ∧ LocAct e`|
| `LocRightPhase`    | table ∧ left ∧ act  | `PCLocatorsReady`                     |

Layout above `pcMatBase` (scratch for this phase only, later reused by the catalog phase):
`locTab = pcMatBase+W·W` holds `cap` rows of `W` membership flags. `locAct = locTab+W·cap`
holds `cap` survivor flags. `locScr = locAct+cap` is free scratch.

The assembly `frontierPC_locators_of_parts` is proved here.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate

noncomputable section

/-! ## Spec side: reindexing the greedy -/

section Reindex

variable {I J U V S : Type*} [LinearOrder S]

/-- The greedy column chooser commutes with reindexing the locators, when the scores agree
along the reindexing. -/
theorem chooseLocatorColumns_reindex (e : J → I) (candidates : List (U × V)) (fallback : U × V)
    (scoreI : List (I → Bool × Bool) → (I → List U × List V) → S)
    (scoreJ : List (J → Bool × Bool) → (J → List U × List V) → S)
    (hscore : ∀ mask assigned, scoreI mask assigned = scoreJ (mask.map (· ∘ e)) (assigned ∘ e))
    (mask : List (I → Bool × Bool)) (assigned : I → List U × List V) :
    (chooseLocatorColumns candidates fallback scoreI mask assigned).1 =
      (chooseLocatorColumns candidates fallback scoreJ (mask.map (· ∘ e)) (assigned ∘ e)).1 := by
  induction mask generalizing assigned with
  | nil => rfl
  | cons sel mask ih =>
    have hext (v : U × V) : extendLocatorFamily sel v assigned ∘ e =
        extendLocatorFamily (sel ∘ e) v (assigned ∘ e) := rfl
    have hbest : bestColumn candidates fallback
        (fun v => scoreI mask (extendLocatorFamily sel v assigned)) =
        bestColumn candidates fallback
        (fun v => scoreJ (mask.map (· ∘ e)) (extendLocatorFamily (sel ∘ e) v (assigned ∘ e))) := by
      congr 1
      funext v
      rw [hscore, hext]
    simp only [chooseLocatorColumns, List.map_cons]
    rw [← hbest, ih, hext]

theorem binaryLocatorFamilyNumerator_map {m k : ℕ} (e : J ↪ I) (family : Finset J)
    (mask : List (I → Bool × Bool))
    (assigned : I → List (Fin m → ZMod 2) × List (Fin k → ZMod 2)) :
    binaryLocatorFamilyNumerator m k (family.map e) mask assigned =
      binaryLocatorFamilyNumerator m k family (mask.map (· ∘ e)) (assigned ∘ e) := by
  unfold binaryLocatorFamilyNumerator
  rw [Finset.sum_map]
  simp [List.map_map, Function.comp_def]

end Reindex

/-- Membership flags of a subset family, one list entry per ambient position. -/
def locMask {I : Type*} {n : ℕ} (subset : I → Finset (Fin n)) : List (I → Bool) :=
  (List.finRange n).map fun j i => decide (j ∈ subset i)

open private singleBinaryMask from Submission.M8 in
theorem singleBinaryLocatorMatrix_map {I J : Type*} {n : ℕ} (d : ℕ) (e : J ↪ I)
    (family : Finset J) (subset : I → Finset (Fin n)) :
    singleBinaryLocatorMatrix d (family.map e) subset =
      singleBinaryLocatorMatrix d family (subset ∘ e) := by
  have hcols : (singleBinaryLocatorColumns d (family.map e) (singleBinaryMask subset)).1 =
      (singleBinaryLocatorColumns d family (singleBinaryMask (subset ∘ e))).1 := by
    unfold singleBinaryLocatorColumns
    rw [chooseLocatorColumns_reindex e _ _ _ (binaryLocatorFamilyNumerator d 0 family)
      (fun mask assigned => binaryLocatorFamilyNumerator_map e family mask assigned)]
    simp [singleBinaryMask, List.map_map, Function.comp_def]
  funext i j
  unfold singleBinaryLocatorMatrix
  simp only [List.get_eq_getElem, Fin.val_cast, hcols]

/-! ## Spec side: the generic pass -/

/-- The greedy matrix of one pass over an indexed table of subsets, restricted to the active
rows. -/
def locPassMatrix (d W F : ℕ) (S : Fin F → Finset (Fin W)) (act : Fin F → Bool) :
    Matrix (Fin d) (Fin W) (ZMod 2) :=
  singleBinaryLocatorMatrix d (Finset.univ.filter fun i => act i = true) S

section Refine
variable (m k : ℕ)

/-- The locators of `GoodLocators` (a private abbrev there). -/
abbrev LocSubset : Type := {s : Finset (Fin (m+k)) // s.card = m}

/-- An injective enumeration of `m`-subsets with exactly `(m+k).choose m` entries is onto. -/
def locEnumEquiv (e : Fin ((m+k).choose m) → Finset (Fin (m+k)))
    (hcard : ∀ i, (e i).card = m) (hinj : Function.Injective e) :
    Fin ((m+k).choose m) ≃ LocSubset m k := by
  refine Equiv.ofBijective (fun i => ⟨e i, hcard i⟩) ?_
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun a b h => hinj (congrArg Subtype.val h), ?_⟩
  rw [Fintype.card_fin, Fintype.card_subtype, Finset.univ_filter_card_eq,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- The left matrix is a pass with every row active. -/
theorem pcΓ_fst_eq_pass (e : Fin ((m+k).choose m) → Finset (Fin (m+k)))
    (hcard : ∀ i, (e i).card = m) (hinj : Function.Injective e) :
    (deterministicBinaryLocatorMatrices m k Finset.univ).1 =
      locPassMatrix m (m+k) _ e (fun _ => true) := by
  let E := locEnumEquiv m k e hcard hinj
  have hU : (Finset.univ : Finset (LocSubset m k)) =
      (Finset.univ.filter fun _ : Fin ((m+k).choose m) => true = true).map E.toEmbedding := by
    simp
  change singleBinaryLocatorMatrix m (Finset.univ : Finset (LocSubset m k)) Subtype.val = _
  rw [hU, singleBinaryLocatorMatrix_map]
  rfl

/-- Survivor flag of an enumerated subset under the left matrix. -/
def locSurvivor (A : Matrix (Fin m) (Fin (m+k)) (ZMod 2)) (s : Finset (Fin (m+k))) : Bool :=
  binaryIndependent ((retainedIndices s).map A.col)

/-- The right matrix is a pass over the complements, active on the survivors. -/
theorem pcΓ_snd_eq_pass (e : Fin ((m+k).choose m) → Finset (Fin (m+k)))
    (hcard : ∀ i, (e i).card = m) (hinj : Function.Injective e) :
    (deterministicBinaryLocatorMatrices m k Finset.univ).2 =
      locPassMatrix k (m+k) _ (fun i => (e i)ᶜ)
        (fun i => locSurvivor m k (deterministicBinaryLocatorMatrices m k Finset.univ).1 (e i)) := by
  let E := locEnumEquiv m k e hcard hinj
  set left := (deterministicBinaryLocatorMatrices m k Finset.univ).1 with hleft
  have hU : ((Finset.univ : Finset (LocSubset m k)).filter fun s =>
      binaryIndependent ((retainedIndices s.val).map left.col) = true) =
      (Finset.univ.filter fun i : Fin ((m+k).choose m) => locSurvivor m k left (e i) = true).map
        E.toEmbedding := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro h
      refine ⟨E.symm s, ?_, by simp⟩
      have : (E (E.symm s)).val = e (E.symm s) := rfl
      rw [Equiv.apply_symm_apply] at this
      simpa [locSurvivor, ← this] using h
    · rintro ⟨i, hi, rfl⟩
      exact hi
  change singleBinaryLocatorMatrix k ((Finset.univ : Finset (LocSubset m k)).filter fun s =>
      binaryIndependent ((retainedIndices s.val).map left.col) = true) (fun s => s.valᶜ) = _
  rw [hU, singleBinaryLocatorMatrix_map]
  rfl

end Refine

/-! ## Runtime side: layout and sub-phase predicates -/

section Layout
variable (x : OracleInst) (hp : 0 < x.p) (ptr : ℕ)

/-- Subset table: `cap` rows of `W` membership flags. -/
abbrev locTab : ℕ := pcMatBase x ptr+pcW x hp*pcW x hp
/-- Survivor flags: `cap` cells. -/
abbrev locAct : ℕ := locTab x hp ptr+pcW x hp*pcCap x hp
/-- Free scratch for the sub-phases. -/
abbrev locScr : ℕ := locAct x hp ptr+pcCap x hp

end Layout

/-- The subset table at `locTab` lists an injective enumeration `e` of the `M`-subsets. -/
def LocTable (x : OracleInst) (hp : 0 < x.p) (ptr : ℕ) (mem : ℕ → ℤ) (live : Set ℤ)
    (e : Fin (pcCap x hp) → Finset (Fin (pcW x hp))) : Prop :=
  (∀ i, (e i).card = mid x hp) ∧ Function.Injective e ∧
  (∀ (i : Fin (pcCap x hp)) (q : Fin (pcW x hp)),
    mem (locTab x hp ptr+i.val*pcW x hp+q.val) = if q ∈ e i then 1 else 0) ∧
  oracleLightDenseSpan live (locTab x hp ptr) (pcW x hp*pcCap x hp)

/-- The left matrix `Γ.1` is stored at `pcMatBase` and live. -/
def LocLeft (x : OracleInst) (hp : 0 < x.p) (ptr : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) : Prop :=
  (∀ (i : Fin (mid x hp)) (q : Fin (pcW x hp)),
    mem (pcMatBase x ptr+i.val*pcW x hp+q.val) = (((pcΓ x hp).1 i q).val : ℤ)) ∧
  oracleLightDenseSpan live (pcMatBase x ptr) (mid x hp*pcW x hp)

/-- The survivor flag of every table row is stored at `locAct` and live. -/
def LocAct (x : OracleInst) (hp : 0 < x.p) (ptr : ℕ) (mem : ℕ → ℤ) (live : Set ℤ)
    (e : Fin (pcCap x hp) → Finset (Fin (pcW x hp))) : Prop :=
  (∀ i : Fin (pcCap x hp), mem (locAct x hp ptr+i.val) =
    if locSurvivor (mid x hp) (outer x hp) (pcΓ x hp).1 (e i) then 1 else 0) ∧
  oracleLightDenseSpan live (locAct x hp ptr) (pcCap x hp)

abbrev LocOwn : ∀ (x : OracleInst) (_ : 0 < x.p), ℕ → ℕ := fun x _ ptr => pcMatBase x ptr

/-- Sub-phase 1: enumerate the `M`-subsets of `Fin W` into flag rows. -/
abbrev LocTablePhase :=
  CoverPhase (fun _ _ _ _ _ => True)
    (fun x hp ptr mem live _ => ∃ e, LocTable x hp ptr mem live e) LocOwn

/-- Sub-phase 2: the left pass (`d = M`, all rows active). -/
abbrev LocLeftPhase :=
  CoverPhase (fun x hp ptr mem live => ∃ e, LocTable x hp ptr mem live e)
    (fun x hp ptr mem live _ => ∃ e, LocTable x hp ptr mem live e ∧ LocLeft x hp ptr mem live)
    LocOwn

/-- Sub-phase 3: the survivor flags under the left matrix. -/
abbrev LocActPhase :=
  CoverPhase (fun x hp ptr mem live => ∃ e, LocTable x hp ptr mem live e ∧
      LocLeft x hp ptr mem live)
    (fun x hp ptr mem live _ => ∃ e, LocTable x hp ptr mem live e ∧
      LocLeft x hp ptr mem live ∧ LocAct x hp ptr mem live e) LocOwn

/-- Sub-phase 4: the right pass (`d = k`, complements, survivors active). -/
abbrev LocRightPhase :=
  CoverPhase (fun x hp ptr mem live => ∃ e, LocTable x hp ptr mem live e ∧
      LocLeft x hp ptr mem live ∧ LocAct x hp ptr mem live e)
    (fun x hp ptr mem live _ => PCLocatorsReady x hp ptr mem live) LocOwn

/-! ## Assembly of the four sub-phases -/

/-- Forward the 13 cover-writer registers. -/
def locArgs : List Expr := (List.range 13).map fun i => v i

def locBody (p1 p2 p3 p4 : ℕ) : Stmt :=
  .call p1 locArgs 13 ;;
  .call p2 locArgs 13 ;;
  .call p3 locArgs 13 ;;
  .call p4 locArgs 0

theorem locArgs_cost : (locArgs.map Expr.cost).sum = 13 := by
  simp [locArgs,List.range_succ,Expr.cost]

theorem locArgs_val {x : OracleInst} {hp : 0 < x.p} {fr ptr : ℕ} {loc : ℕ → ℤ} (mem : ℕ → ℤ)
    (hloc : ∀ i < 13, loc i = frame (coverArgVals x hp fr ptr) i) :
    locArgs.map (·.val ⟨loc,mem⟩) = coverArgVals x hp fr ptr := by
  have hlen : (coverArgVals x hp fr ptr).length = 13 := by
    simp [coverArgVals,foldedScratchOracleTask]
  apply List.ext_getElem
  · simp [locArgs,hlen]
  · intro i h1 h2
    simp only [locArgs,List.map_map,List.getElem_map,List.getElem_range,Function.comp_apply,
      Expr.val]
    rw [hloc i (by simpa [locArgs] using h1)]
    simp [frame,List.getElem?_eq_getElem h2]

theorem loc_phase_call {pre : ∀ (x : OracleInst) (_ : 0 < x.p), ℕ → (ℕ → ℤ) → Set ℤ → Prop}
    {post : ∀ (x : OracleInst) (_ : 0 < x.p), ℕ → (ℕ → ℤ) → Set ℤ → ℤ → Prop}
    (Φ : CoverPhase pre post LocOwn) {base : ℕ} {P : Program}
    (hInst : Installed P base (Φ.lib base))
    {lim : Limits} {d : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    {source mem : ℕ → ℤ} {live : Set ℤ} {fr ptr : ℕ}
    (hIn : InputFacts x hp lim source mem live fr) (hPtr : freeBase x hp fr ≤ ptr)
    (hNeed : (Φ.need (foldedScratchOracleTask.pars x)).Ok lim ptr (d+1))
    (hPre : pre x hp ptr mem live) (hDepth : d < lim.depth)
    {loc : ℕ → ℤ} (hloc : ∀ i < 13, loc i = frame (coverArgVals x hp fr ptr) i) (r : ℕ) :
    ∃ (out : State) (t : ℕ) (live' : Set ℤ),
      t ≤ cheapTime Φ.C (foldedScratchOracleTask.pars x) ∧
      OracleNativeInitializedExec lim P d (.call (base+Φ.entry) locArgs r) ⟨loc,mem⟩
        ⟨Function.update loc r (out.loc 0),out.mem⟩ (13+2+t) live live' ∧
      post x hp ptr out.mem live' (out.loc 0) ∧
      (∀ z, z < ptr → out.mem z = mem z) := by
  obtain ⟨body,hCode,out,t,live',ht,hEx,hPost,hKeep⟩ :=
    Φ.spec base P hInst lim (d+1) x hp hn source mem live fr ptr hIn hPtr hNeed hPre
  refine ⟨out,t,live',ht,?_,hPost,fun z hz => hKeep z (Or.inl hz)⟩
  have hC := OracleNativeInitializedExec.call (lim := lim) (P := P) (d := d) (σ := ⟨loc,mem⟩)
    (x := r) (r := live) (args := locArgs)
    (by intro e he; simp only [locArgs,List.mem_map,List.mem_range] at he
        obtain ⟨i,_,rfl⟩ := he; simp [Expr.Safe])
    (by intro e he; simp only [locArgs,List.mem_map,List.mem_range] at he
        obtain ⟨i,_,rfl⟩ := he; simp [OracleNativeExpressionReads])
    hCode hDepth (by rw [locArgs_val mem hloc]; exact hEx)
  rw [locArgs_cost] at hC
  exact hC

section Assembly
variable (T : LocTablePhase) (L : LocLeftPhase) (A : LocActPhase) (R : LocRightPhase)

def locNeed (pars : List ℕ) : Need where
  word := max (max (T.need pars).word (L.need pars).word)
    (max (A.need pars).word (R.need pars).word)
  cells := max (max (T.need pars).cells (L.need pars).cells)
    (max (A.need pars).cells (R.need pars).cells)
  depth := max (max (T.need pars).depth (L.need pars).depth)
    (max (A.need pars).depth (R.need pars).depth)+1

theorem locNeed_poly : PolyNeedN (locNeed T L A R) := by
  obtain ⟨s1,k1,h1⟩ := T.need_poly
  obtain ⟨s2,k2,h2⟩ := L.need_poly
  obtain ⟨s3,k3,h3⟩ := A.need_poly
  obtain ⟨s4,k4,h4⟩ := R.need_poly
  let S := max (max s1 s2) (max s3 s4)
  let K := max (max k1 k2) (max k3 k4)
  refine ⟨1+S,K,fun pars => ?_⟩
  let b := polyBound S K pars
  have m1 : polyBound s1 k1 pars ≤ b := polyBound_mono (by omega) (by omega) pars
  have m2 : polyBound s2 k2 pars ≤ b := polyBound_mono (by omega) (by omega) pars
  have m3 : polyBound s3 k3 pars ≤ b := polyBound_mono (by omega) (by omega) pars
  have m4 : polyBound s4 k4 pars ≤ b := polyBound_mono (by omega) (by omega) pars
  have hb : 1 ≤ b := one_le_polyBound S K pars
  have hdouble : polyBound (1+S) K pars = 2*b := by
    rw [← polyBound_mul S 1 K pars]; norm_num; rfl
  obtain ⟨a1,a2,a3⟩ := h1 pars
  obtain ⟨b1,b2,b3⟩ := h2 pars
  obtain ⟨c1,c2,c3⟩ := h3 pars
  obtain ⟨d1,d2,d3⟩ := h4 pars
  rw [hdouble]
  refine ⟨?_,?_,?_⟩
  · show max _ _ ≤ _
    refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;> omega
  · show max _ _ ≤ _
    refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;> omega
  · show max _ _+1 ≤ _
    have := max_le (max_le (a3.trans m1) (b3.trans m2)) (max_le (c3.trans m3) (d3.trans m4))
    omega

def locLib (base : ℕ) : Program :=
  let b1 := base+1
  let b2 := b1+(T.lib b1).length
  let b3 := b2+(L.lib b2).length
  let b4 := b3+(A.lib b3).length
  [locBody (b1+T.entry) (b2+L.entry) (b3+A.entry) (b4+R.entry)] ++
    (T.lib b1 ++ (L.lib b2 ++ (A.lib b3 ++ R.lib b4)))

set_option maxHeartbeats 1000000 in
theorem loc_spec (base : ℕ) (P : Program) (hInst : Installed P base (locLib T L A R base))
    (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
    (source mem : ℕ → ℤ) (live : Set ℤ) (fr ptr : ℕ)
    (hIn : InputFacts x hp lim source mem live fr) (hPtr : freeBase x hp fr ≤ ptr)
    (hNeed : (locNeed T L A R (foldedScratchOracleTask.pars x)).Ok lim ptr d) (_ : True) :
    ∃ body, P[base+0]? = some body ∧
      ∃ (out : State) (t : ℕ) (live' : Set ℤ),
        t ≤ cheapTime (T.C+L.C+A.C+R.C+60) (foldedScratchOracleTask.pars x) ∧
        OracleNativeInitializedExec lim P d body ⟨frame (coverArgVals x hp fr ptr),mem⟩ out t
          live live' ∧
        PCLocatorsReady x hp ptr out.mem live' ∧
        ∀ z, (z < ptr ∨ (ptr+pcRoom x ≤ z ∧ z < pcMatBase x ptr)) → out.mem z = mem z := by
  obtain ⟨hB,hR1⟩ := frontierP_installed_append hInst
  obtain ⟨hT,hR2⟩ := frontierP_installed_append hR1
  obtain ⟨hL,hR3⟩ := frontierP_installed_append hR2
  obtain ⟨hA,hR⟩ := frontierP_installed_append hR3
  have hBody := hB 0 (by simp)
  simp only [List.getElem?_cons_zero,List.length_cons,List.length_nil] at hBody hT hL hA hR
  refine ⟨_,hBody,?_⟩
  set pars := foldedScratchOracleTask.pars x with hpars
  have hDep := hNeed.depth
  have hDepth : d < lim.depth := by simp only [locNeed] at hDep; omega
  have okT : (T.need pars).Ok lim ptr (d+1) := hNeed.mono
    (by simp only [locNeed]; omega) (by simp only [locNeed]; omega) (by simp only [locNeed]; omega)
  have okL : (L.need pars).Ok lim ptr (d+1) := hNeed.mono
    (by simp only [locNeed]; omega) (by simp only [locNeed]; omega) (by simp only [locNeed]; omega)
  have okA : (A.need pars).Ok lim ptr (d+1) := hNeed.mono
    (by simp only [locNeed]; omega) (by simp only [locNeed]; omega) (by simp only [locNeed]; omega)
  have okR : (R.need pars).Ok lim ptr (d+1) := hNeed.mono
    (by simp only [locNeed]; omega) (by simp only [locNeed]; omega) (by simp only [locNeed]; omega)
  have hloc0 : ∀ i < 13, frame (coverArgVals x hp fr ptr) i =
      frame (coverArgVals x hp fr ptr) i := fun _ _ => rfl
  have hUpd {loc : ℕ → ℤ} (h : ∀ i < 13, loc i = frame (coverArgVals x hp fr ptr) i) (r : ℤ) :
      ∀ i < 13, Function.update loc 13 r i = frame (coverArgVals x hp fr ptr) i := by
    intro i hi
    rw [Function.update_of_ne (by omega)]
    exact h i hi
  obtain ⟨o1,t1,l1,ht1,hE1,hP1,hK1⟩ :=
    loc_phase_call T hT hn hIn hPtr okT trivial hDepth hloc0 13
  have hIn1 := frontierP_inputFacts_mono hIn (fun z hz => hK1 z (by omega)) hE1.keeps
  obtain ⟨o2,t2,l2,ht2,hE2,hP2,hK2⟩ :=
    loc_phase_call L hL hn hIn1 hPtr okL hP1 hDepth (hUpd hloc0 _) 13
  have hIn2 := frontierP_inputFacts_mono hIn1 (fun z hz => hK2 z (by omega)) hE2.keeps
  obtain ⟨o3,t3,l3,ht3,hE3,hP3,hK3⟩ :=
    loc_phase_call A hA hn hIn2 hPtr okA hP2 hDepth (hUpd (hUpd hloc0 _) _) 13
  have hIn3 := frontierP_inputFacts_mono hIn2 (fun z hz => hK3 z (by omega)) hE3.keeps
  obtain ⟨o4,t4,l4,ht4,hE4,hP4,hK4⟩ :=
    loc_phase_call R hR hn hIn3 hPtr okR hP3 hDepth (hUpd (hUpd (hUpd hloc0 _) _) _) 0
  refine ⟨_,_,l4,?_,.seq hE1 (.seq hE2 (.seq hE3 hE4)),hP4,?_⟩
  · simp only [cheapTime] at ht1 ht2 ht3 ht4 ⊢
    have hY : 1 ≤ (parN pars)^2*(Nat.log 2 (parN pars)+1)^2+1 := by omega
    nlinarith
  · intro z hz
    have hz' : z < ptr := by
      rcases hz with hz | ⟨h1,h2⟩
      · exact hz
      · simp only [pcMatBase] at h2; omega
    rw [hK4 z hz',hK3 z hz',hK2 z hz',hK1 z hz']

/-- The locator phase built from the four sub-phases. -/
def locPhase : LocatorPhase where
  lib := locLib T L A R
  entry := 0
  C := T.C+L.C+A.C+R.C+60
  need := locNeed T L A R
  need_poly := locNeed_poly T L A R
  spec base P hInst lim d x _ hp hn source mem live fr ptr hIn hPtr hNeed hPre := by
    obtain ⟨body,hb,out,t,live',ht,hE,hP,hK⟩ :=
      loc_spec T L A R base P hInst lim d x hp hn source mem live fr ptr hIn hPtr hNeed hPre
    exact ⟨body,hb,out,t,live',ht,hE,hP,hK⟩

end Assembly

theorem frontierPC_locators_of_parts : Nonempty LocTablePhase → Nonempty LocLeftPhase →
    Nonempty LocActPhase → Nonempty LocRightPhase → Nonempty LocatorPhase := by
  rintro ⟨T⟩ ⟨L⟩ ⟨A⟩ ⟨R⟩
  exact ⟨locPhase T L A R⟩

/-! ## Parts -/

set_option linter.unusedVariables false in
/-- (L-1, M) Enumerate the `M`-subsets of `Fin W` as flag rows at `locTab`. -/
def frontierPC_locTable.stmt (_ : Nonempty LocTablePhase) :
    Prop := True

set_option linter.unusedVariables false in
/-- (L-2) The left pass. -/
def frontierPC_locLeft.stmt (_ : Nonempty LocLeftPhase) :
    Prop := True

set_option linter.unusedVariables false in
/-- (L-3, M) Survivor flags: one `M`-column independence test per row. -/
def frontierPC_locAct.stmt (_ : Nonempty LocActPhase) :
    Prop := True

set_option linter.unusedVariables false in
/-- (L-4) The right pass. -/
def frontierPC_locRight.stmt (_ : Nonempty LocRightPhase) :
    Prop := True


end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate

noncomputable section

/-- Loop 1: `M := clog₄(s p)` with `4^M`, `⌊M/2⌋` and the parity. Loop 2: the least `T` with
`1000 T ≥ 10107 M`, with `2^T`. -/
def paramLoop1 : Stmt :=
  .while (v 5 <' v 3) (
    .set 5 (v 5 *' k 4) ;;
    .set 4 (v 4 +' k 1) ;;
    .set 6 (v 6 +' v 7) ;;
    .set 7 (k 1 -' v 7))

def paramLoop2 : Stmt :=
  .while (k 1000 *' v 8 <' v 10) (
    .set 8 (v 8 +' k 1) ;;
    .set 9 (v 9 *' k 2))

def paramPre : Stmt :=
  .set 3 (v 0 *' v 1) ;;
  .set 4 (k 0) ;;
  .set 5 (k 1) ;;
  .set 6 (k 0) ;;
  .set 7 (k 0) ;;
  paramLoop1 ;;
  .set 8 (k 0) ;;
  .set 9 (k 1) ;;
  .set 10 (k 10107 *' v 4) ;;
  paramLoop2

def paramBody : Stmt :=
  paramPre ;;
  .store (v 2) (v 6) ;;
  .store (v 2 +' k 1) (v 9 -' k 1)

set_option maxHeartbeats 2000000 in
theorem paramLoop1_ends {lim : Limits} {P : Program} {d s p ptr M B : ℕ} {μ : ℕ → ℤ}
    (hM : M = Nat.clog 4 (s*p)) (hB : (B : ℤ) ≤ lim.word)
    (hB4 : 4^M ≤ B) (hB1 : 4 ≤ B) :
    Ends lim P d paramLoop1
      ⟨frame [(s : ℤ),p,ptr,((s*p : ℕ) : ℤ),0,1,0,0],μ⟩ (20*M+4)
      (fun σ => σ = ⟨frame [(s : ℤ),p,ptr,((s*p : ℕ) : ℤ),M,((4^M : ℕ) : ℤ),
        ((M/2 : ℕ) : ℤ),((M%2 : ℕ) : ℤ)],μ⟩) := by
  have hAt (j : ℕ) (hj : j ≤ M) : 4^j ≤ B :=
    (Nat.pow_le_pow_right (by norm_num) hj).trans hB4
  have hB' : (B : ℤ) ≤ lim.word := hB
  let Inv (j : ℕ) (σ : State) :=
    σ = ⟨frame [(s : ℤ),p,ptr,((s*p : ℕ) : ℤ),j,((4^j : ℕ) : ℤ),((j/2 : ℕ) : ℤ),
      ((j%2 : ℕ) : ℤ)],μ⟩
  have h := Ends.while (lim := lim) (P := P) (d := d)
    (c := v 5 <' v 3) (s := .set 5 (v 5 *' k 4) ;;
    .set 4 (v 4 +' k 1) ;;
    .set 6 (v 6 +' v 7) ;;
    .set 7 (k 1 -' v 7))
    (σ := ⟨frame [(s : ℤ),p,ptr,((s*p : ℕ) : ℤ),0,1,0,0],μ⟩)
    (Q := fun σ => σ = ⟨frame [(s : ℤ),p,ptr,((s*p : ℕ) : ℤ),M,((4^M : ℕ) : ℤ),
        ((M/2 : ℕ) : ℤ),((M%2 : ℕ) : ℤ)],μ⟩) Inv M (fun _ => 16) ?_ ?_ ?_
  · refine h.mono ?_ (fun _ h => h)
    simp [Cond.cost,Expr.cost]
    omega
  · simp [Inv]
  · intro j σ hj hσ
    change σ = _ at hσ
    subst σ
    have hGo : 4^j < s*p := (Nat.lt_clog_iff_pow_lt (by norm_num)).mp (hM ▸ hj)
    have hb := hAt j hj.le
    have hb' := hAt (j+1) hj
    have hsp : s*p ≤ 4^M := hM ▸ Nat.le_pow_clog (by norm_num) _
    have hBZ : (4 : ℤ)^j * 4 ≤ lim.word := by
      have h2 : ((4^(j+1) : ℕ) : ℤ) ≤ B := by exact_mod_cast hb'
      push_cast at h2
      rw [pow_succ] at h2
      omega
    have hGoZ : (4 : ℤ)^j < (s : ℤ)*(p : ℤ) := by exact_mod_cast hGo
    have hpar : ((j%2 : ℕ) : ℤ) = 0 ∨ ((j%2 : ℕ) : ℤ) = 1 := by omega
    have hp0 : (0 : ℤ) ≤ (4 : ℤ)^j := by positivity
    have hj1 : (j : ℤ)+1 ≤ lim.word := by
      have h1 : j+1 ≤ 4^(j+1) := (Nat.lt_pow_self (by norm_num : 1 < 4)).le
      have : ((j+1 : ℕ) : ℤ) ≤ B := by exact_mod_cast h1.trans hb'
      push_cast at this
      omega
    refine ⟨by light_side,by light_side,?_⟩
    light_set (((4^(j+1) : ℕ) : ℤ)) using pow_succ,Nat.cast_mul
    light_set ((j+1 : ℕ) : ℤ)
    light_set (((j/2 + j%2 : ℕ)) : ℤ)
    light_set (((1 - j%2 : ℤ)))
    simp only [Inv,setLocal]
    have e1 : j/2 + j%2 = (j+1)/2 := by omega
    have e2 : (1 : ℤ) - ((j : ℤ) % 2) = (((j+1)%2 : ℕ) : ℤ) := by omega
    rw [e1, e2]
  · intro σ hσ
    change σ = _ at hσ
    subst σ
    have hsp : s*p ≤ 4^M := hM ▸ Nat.le_pow_clog (by norm_num) _
    have hspZ : ((s*p : ℕ) : ℤ) ≤ ((4^M : ℕ) : ℤ) := by exact_mod_cast hsp
    have hBZ : ((4^M : ℕ) : ℤ) ≤ lim.word := by
      have : ((4^M : ℕ) : ℤ) ≤ B := by exact_mod_cast hB4
      omega
    push_cast at hspZ hBZ
    have hp0 : (0 : ℤ) ≤ (4 : ℤ)^M := by positivity
    refine ⟨by light_side,by light_side,rfl⟩

set_option maxHeartbeats 2000000 in
theorem paramLoop2_ends {lim : Limits} {P : Program} {d s p ptr M T N B : ℕ} {μ : ℕ → ℤ}
    (hB : (B : ℤ) ≤ lim.word) (hT : ∀ j, j < T ↔ 1000*j < N)
    (hBT : 2^T ≤ B) (hBT2 : 1000*T ≤ B) (hB1 : 1000 ≤ B) (hN : N ≤ B) :
    Ends lim P d paramLoop2
      ⟨frame [(s : ℤ),p,ptr,((s*p : ℕ) : ℤ),M,((4^M : ℕ) : ℤ),((M/2 : ℕ) : ℤ),((M%2 : ℕ) : ℤ),
        0,1,N],μ⟩ (14*T+6)
      (fun σ => σ = ⟨frame [(s : ℤ),p,ptr,((s*p : ℕ) : ℤ),M,((4^M : ℕ) : ℤ),
        ((M/2 : ℕ) : ℤ),((M%2 : ℕ) : ℤ),T,((2^T : ℕ) : ℤ),N],μ⟩) := by
  have hAt (j : ℕ) (hj : j ≤ T) : 2^j ≤ B :=
    (Nat.pow_le_pow_right (by norm_num) hj).trans hBT
  let Inv (j : ℕ) (σ : State) :=
    σ = ⟨frame [(s : ℤ),p,ptr,((s*p : ℕ) : ℤ),M,((4^M : ℕ) : ℤ),((M/2 : ℕ) : ℤ),((M%2 : ℕ) : ℤ),
      j,((2^j : ℕ) : ℤ),N],μ⟩
  have h := Ends.while (lim := lim) (P := P) (d := d)
    (c := k 1000 *' v 8 <' v 10) (s := .set 8 (v 8 +' k 1) ;; .set 9 (v 9 *' k 2))
    (σ := ⟨frame [(s : ℤ),p,ptr,((s*p : ℕ) : ℤ),M,((4^M : ℕ) : ℤ),((M/2 : ℕ) : ℤ),
      ((M%2 : ℕ) : ℤ),0,1,N],μ⟩)
    (Q := fun σ => σ = ⟨frame [(s : ℤ),p,ptr,((s*p : ℕ) : ℤ),M,((4^M : ℕ) : ℤ),
        ((M/2 : ℕ) : ℤ),((M%2 : ℕ) : ℤ),T,((2^T : ℕ) : ℤ),N],μ⟩) Inv T (fun _ => 8) ?_ ?_ ?_
  · refine h.mono ?_ (fun _ h => h)
    simp [Cond.cost,Expr.cost]
    omega
  · simp [Inv]
  · intro j σ hj hσ
    change σ = _ at hσ
    subst σ
    have hGo : 1000*j < N := (hT j).mp hj
    have hb' := hAt (j+1) hj
    have hBZ : (2 : ℤ)^j * 2 ≤ lim.word := by
      have h2 : ((2^(j+1) : ℕ) : ℤ) ≤ B := by exact_mod_cast hb'
      push_cast at h2
      rw [pow_succ] at h2
      omega
    have hGoZ : 1000*(j : ℤ) < N := by exact_mod_cast hGo
    have hp0 : (0 : ℤ) ≤ (2 : ℤ)^j := by positivity
    have hj1 : (j : ℤ)+1 ≤ lim.word := by
      have : j+1 ≤ T := hj
      have h3 : ((j+1 : ℕ) : ℤ) ≤ B := by exact_mod_cast (by omega : j+1 ≤ B)
      push_cast at h3
      omega
    have hN' : (N : ℤ) ≤ lim.word := by omega
    refine ⟨by light_side,by light_side,?_⟩
    light_set ((j+1 : ℕ) : ℤ)
    light_set (((2^(j+1) : ℕ) : ℤ)) using pow_succ,Nat.cast_mul
    simp only [Inv,setLocal]
  · intro σ hσ
    change σ = _ at hσ
    subst σ
    have hNT : ¬ (1000*T < N) := fun h' => (Nat.lt_irrefl T) ((hT T).mpr h')
    have hNT' : (N : ℤ) ≤ 1000*(T : ℤ) := by exact_mod_cast not_lt.mp hNT
    have hBZ : ((2^T : ℕ) : ℤ) ≤ lim.word := by
      have : ((2^T : ℕ) : ℤ) ≤ B := by exact_mod_cast hBT
      omega
    have hT2 : (1000*T : ℤ) ≤ lim.word := by
      have : ((1000*T : ℕ) : ℤ) ≤ B := by exact_mod_cast hBT2
      push_cast at this
      omega
    have hN' : (N : ℤ) ≤ lim.word := by omega
    refine ⟨by light_side,by light_side,rfl⟩

set_option maxHeartbeats 2000000 in
theorem paramPre_ends {lim : Limits} {P : Program} {d s p ptr M T B : ℕ} {μ : ℕ → ℤ}
    (hM : M = Nat.clog 4 (s*p)) (hB : (B : ℤ) ≤ lim.word) (hT : ∀ j, j < T ↔ 1000*j < 10107*M)
    (hB4 : 4^M ≤ B) (hBT : 2^T ≤ B) (hBT2 : 1000*T ≤ B) (hBN : 10107*M ≤ B)
    (hB1 : 10107 ≤ B) :
    Ends lim P d paramPre ⟨frame [(s : ℤ),p,ptr],μ⟩ (20*M+14*T+30)
      (fun σ => σ = ⟨frame [(s : ℤ),p,ptr,((s*p : ℕ) : ℤ),M,((4^M : ℕ) : ℤ),
        ((M/2 : ℕ) : ℤ),((M%2 : ℕ) : ℤ),T,((2^T : ℕ) : ℤ),((10107*M : ℕ) : ℤ)],μ⟩) := by
  have hsp : s*p ≤ 4^M := hM ▸ Nat.le_pow_clog (by norm_num) _
  have hspZ : ((s*p : ℕ) : ℤ) ≤ B := by exact_mod_cast hsp.trans hB4
  have hBZ4 : ((4^M : ℕ) : ℤ) ≤ B := by exact_mod_cast hB4
  have hNZ : ((10107*M : ℕ) : ℤ) ≤ B := by exact_mod_cast hBN
  have hB1Z : (10107 : ℤ) ≤ B := by exact_mod_cast hB1
  have hB4' : (4 : ℕ) ≤ B := by omega
  have hB1' : (1000 : ℕ) ≤ B := by omega
  have hL1 := paramLoop1_ends (lim := lim) (P := P) (d := d) (s := s) (p := p) (ptr := ptr)
    (μ := μ) hM hB hB4 hB4'
  have hL2 := paramLoop2_ends (lim := lim) (P := P) (d := d) (s := s) (p := p) (ptr := ptr)
    (M := M) (μ := μ) hB hT hBT hBT2 hB1' hBN
  unfold paramPre
  push_cast at hspZ hBZ4 hNZ
  have hs0 : (0 : ℤ) ≤ (s : ℤ)*(p : ℤ) := by positivity
  have hp0 : (0 : ℤ) ≤ (4 : ℤ)^M := by positivity
  have hM0 : (0 : ℤ) ≤ 10107*(M : ℤ) := by positivity
  light_set ((s*p : ℕ) : ℤ) using Nat.cast_mul
  light_set (0 : ℤ)
  light_set (1 : ℤ)
  light_set (0 : ℤ)
  light_set (0 : ℤ)
  refine Ends.pieceThen hL1 ?_ (by light_time)
  intro σ h
  subst h
  light_set (0 : ℤ)
  light_set (1 : ℤ)
  light_set ((10107*M : ℕ) : ℤ)
  refine Ends.pieceLast (R := fun σ => σ = _) hL2 ?_ (by light_time)
  intro σ h
  subst h
  rfl

theorem param_ceil_facts (M T : ℕ) (hT : T = ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊) :
    (∀ j, j < T ↔ 1000*j < 10107*M) ∧ T ≤ 11*M ∧ M ≤ T := by
  subst hT
  refine ⟨fun j => ?_,?_,?_⟩
  · rw [Nat.lt_ceil]
    constructor
    · intro h
      have : (1000*j : ℝ) < 10107*M := by linarith
      exact_mod_cast this
    · intro h
      have : (1000*j : ℝ) < 10107*M := by exact_mod_cast h
      linarith
  · apply Nat.ceil_le.mpr
    push_cast
    linarith [show (0 : ℝ) ≤ M by positivity]
  · have h1 : (M : ℝ) ≤ (10107/1000 : ℝ)*(M : ℝ) := by
      linarith [show (0 : ℝ) ≤ M by positivity]
    exact_mod_cast h1.trans (Nat.le_ceil _)

theorem param_size_facts (n s p L M T : ℕ) (hn : 0 < n) (hL : L = Nat.log 2 n)
    (hMid : 3*M ≤ L+1) (hMl : M = Nat.clog 4 (s*p)) (hT11 : T ≤ 11*M) :
    4^M ≤ 2*n ∧ 2^T ≤ (2*n)^4 ∧ M ≤ 2*n ∧ s*p ≤ 2*n := by
  have hA : 2^(L+1) ≤ 2*n := by
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ (hL ▸ Nat.pow_log_le_self 2 hn.ne')
  have h4 : 4^M ≤ 2*n := by
    calc 4^M = 2^(2*M) := by rw [pow_mul]; norm_num
      _ ≤ 2^(L+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ _ := hA
  have hM2 : M ≤ 4^M := (Nat.lt_pow_self (by norm_num : 1 < 4)).le
  refine ⟨h4,?_,hM2.trans h4,?_⟩
  · calc 2^T ≤ 2^(4*(L+1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = (2^(L+1))^4 := by rw [mul_comm, pow_mul]
      _ ≤ _ := Nat.pow_le_pow_left hA 4
  · exact (hMl ▸ Nat.le_pow_clog (by norm_num) (s*p)).trans h4

theorem param_big (n : ℕ) (hn : 0 < n) : 20000*(2*n)^4 ≤ (2*n)^132 := by
  have ha : 2 ≤ 2*n := by omega
  have h15 : 20000 ≤ (2*n)^15 :=
    calc 20000 ≤ 2^15 := by norm_num
      _ ≤ (2*n)^15 := Nat.pow_le_pow_left ha 15
  calc 20000*(2*n)^4 ≤ (2*n)^15*(2*n)^4 := Nat.mul_le_mul_right _ h15
    _ = (2*n)^19 := by rw [← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by norm_num)

def paramLib (_ : ℕ) : Program := [paramBody]

theorem param_noHeapReads : oracleNativeNoHeapReads (fun _ => false) paramPre = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem paramWriter_spec (base : ℕ) (P : Program) (hInst : Installed P base (paramLib base))
    (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (_hn : 0 < x.n)
    (source mem : ℕ → ℤ) (live : Set ℤ) (fr ptr : ℕ)
    (hIn : InputFacts x hp lim source mem live fr) (_hFree : freeBase x hp fr ≤ ptr)
    (hNeed : ((fun _ : List ℕ => (⟨0,2,0⟩ : Need)) (foldedScratchOracleTask.pars x)).Ok lim ptr d) :
    ∃ body, P[base+0]? = some body ∧
      ∃ (out : State) (t : ℕ) (live' : Set ℤ),
        t ≤ cheapTime 300 (foldedScratchOracleTask.pars x) ∧
        OracleNativeInitializedExec lim P d body ⟨frame [(x.s : ℤ),x.p,ptr],mem⟩ out t live live' ∧
        Seg out.mem ptr [((mid x hp/2 : ℕ) : ℤ),((2^(mid x hp+outer x hp)-1 : ℕ) : ℤ)] ∧
        oracleLightDenseSpan live' ptr 2 ∧
        ∀ z < ptr, out.mem z = mem z := by
  refine ⟨paramBody,by have h0 := hInst 0 (by simp [paramLib]); simpa [paramLib] using h0,?_⟩
  obtain ⟨hNW,hNC,hNS,hND⟩ := hNeed
  dsimp only at hNW hNC hND
  have hMid : 3*mid x hp ≤ Nat.log 2 x.n+1 :=
    oracleLightPhysicalTrialFits_middle le_rfl hIn.guard.2
  have hMl : mid x hp = Nat.clog 4 (x.s*x.p) := rfl
  generalize hMdef : mid x hp = M at hMid hMl ⊢
  obtain ⟨hT1,hT2,hT3⟩ := param_ceil_facts M _ rfl
  generalize hTdef : ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊ = T at hT1 hT2 hT3
  have hOut : outer x hp = T-M := by
    change ⌈(10107/1000 : ℝ)*((mid x hp : ℕ) : ℝ)⌉₊-mid x hp = _
    rw [hMdef,hTdef]
  rw [hOut, Nat.add_sub_cancel' hT3]
  obtain ⟨hs1,hs2,hs3,hs4⟩ := param_size_facts x.n x.s x.p _ M T _hn rfl hMid hMl hT2
  have hWord := hIn.word
  have hBig := param_big x.n _hn
  set B := 20000*(2*x.n)^4 with hBdef
  have hBw : (B : ℤ) ≤ lim.word := by
    refine le_trans ?_ hWord
    have : B ≤ (2*x.n)^132 := hBig
    exact_mod_cast this
  have ha4 : 1 ≤ (2*x.n)^4 := Nat.one_le_pow _ _ (by omega)
  have ha1 : 2*x.n ≤ (2*x.n)^4 := by
    calc 2*x.n = (2*x.n)^1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hE := paramPre_ends (lim := lim) (P := P) (d := d) (s := x.s) (p := x.p) (ptr := ptr)
    (M := M) (T := T) (B := B) (μ := mem) hMl hBw hT1 (by omega) (by omega) (by omega)
    (by omega) (by omega)
  obtain ⟨σ',c,hExec,hc,hQ⟩ := hE
  subst hQ
  obtain ⟨r1,hr1⟩ := oracleNativeInitializedExec_of_noHeapReads (allowed := fun _ => false)
    hExec (by intro p b h; simp at h) param_noHeapReads live
  have hTpos : 1 ≤ 2^T := Nat.one_le_two_pow
  have hTw : ((2^T : ℕ) : ℤ) ≤ lim.word := by
    have : 2^T ≤ B := by omega
    have h2 : ((2^T : ℕ) : ℤ) ≤ B := by exact_mod_cast this
    omega
  have hNC' : ptr + 2 ≤ lim.space := hNC
  have hNSz : (lim.space : ℤ) ≤ lim.word := hNS
  have hTw' : (2 : ℤ)^T ≤ lim.word := by exact_mod_cast hTw
  have hpn : parN (foldedScratchOracleTask.pars x) = x.n := rfl
  have hWd : 1 ≤ lim.word := by
    have : (1 : ℤ) ≤ (2 : ℤ)^T := one_le_pow₀ (by norm_num)
    exact_mod_cast this.trans hTw'
  refine ⟨_,_,_,?_,.seq hr1 (.seq (.store ?_ ?_ ?_ ?_ ?_) (.store ?_ ?_ ?_ ?_ ?_)),?_,?_,?_⟩
  all_goals (try simp only [Expr.Safe,Expr.val,Expr.cost,Op.eval,Limits.Addr,OracleNativeExpressionReads])
  all_goals (try simp [frame,abs_le])
  · -- time
    unfold cheapTime
    rw [hpn]
    have hL : M ≤ Nat.log 2 x.n + 1 := by omega
    have h1 : Nat.log 2 x.n + 1 ≤ x.n^2*(Nat.log 2 x.n+1)^2 := by
      have hL1 : 1 ≤ Nat.log 2 x.n + 1 := by omega
      have : Nat.log 2 x.n + 1 ≤ (Nat.log 2 x.n+1)^2 := by nlinarith
      have h2 : 1 ≤ x.n^2 := Nat.one_le_pow _ _ _hn
      nlinarith
    nlinarith
  · omega
  · refine ⟨hWd,by omega,by omega⟩
  · have hp2 : (0 : ℤ) < 2^T := by positivity
    refine ⟨hWd,by linarith,by linarith⟩
  · omega
  · intro i hi
    have : i = 0 ∨ i = 1 := by simp at hi; omega
    rcases this with rfl | rfl
    · simp [Function.update_of_ne]
    · simp
  · intro i h0 h2
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · simp
    · simp
  · intro z hz
    rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega)]

def paramWriter : ParamWriter where
  lib := paramLib
  entry := 0
  C := 300
  need := fun _ => ⟨0,2,0⟩
  need_poly := ⟨1,0,fun ps => by simp [polyBound]⟩
  spec := paramWriter_spec

theorem frontierP_paramWriter_done : stub_pi% @APSPResearch.Frontier.frontierP_paramWriter.stmt :=
  ⟨paramWriter⟩

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Shared layout prelude for the cover phases

* `pcClog4Body`: `[s,p] ↦ clog₄(s·p)`.
* `pcCeilBody`: `[M] ↦ ⌈10.107·M⌉`, the least `T` with `1000T ≥ 10107M`.
* `pcPow2Body`: `[e] ↦ 2^e`.
* `pcLogBody`: `[n] ↦ log₂ n+1` for `n ≥ 1`.
* `pcChooseBody`: `[T,M] ↦ T.choose M`, by the multiplicative recurrence with exact division
  by repeated subtraction.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate

noncomputable section

/-! ## `clog₄` -/

def pcClog4Body : Stmt :=
  .set 2 (v 0 *' v 1) ;;
  .set 3 (k 0) ;;
  .set 4 (k 1) ;;
  .while (v 4 <' v 2) (.set 4 (v 4 *' k 4) ;; .set 3 (v 3 +' k 1)) ;;
  .set 0 (v 3)

set_option maxHeartbeats 2000000 in
theorem pcClog4_ends {lim : Limits} {P : Program} {d s p B : ℕ} {μ : ℕ → ℤ}
    (hB : (B : ℤ) ≤ lim.word) (hB4 : 4^Nat.clog 4 (s*p) ≤ B) (hB1 : 4 ≤ B) :
    Ends lim P d pcClog4Body ⟨frame [(s : ℤ),p],μ⟩ (12*Nat.clog 4 (s*p)+20)
      (fun σ => σ.loc 0 = (Nat.clog 4 (s*p) : ℤ) ∧ σ.mem = μ) := by
  set M := Nat.clog 4 (s*p) with hM
  have hsp : s*p ≤ 4^M := Nat.le_pow_clog (by norm_num) _
  have hAt (j : ℕ) (hj : j ≤ M) : 4^j ≤ B :=
    (Nat.pow_le_pow_right (by norm_num) hj).trans hB4
  have hspZ : ((s*p : ℕ) : ℤ) ≤ B := by exact_mod_cast hsp.trans hB4
  push_cast at hspZ
  have hs0 : (0 : ℤ) ≤ (s : ℤ)*(p : ℤ) := by positivity
  let Inv (j : ℕ) (σ : State) :=
    σ = ⟨frame [(s : ℤ),p,((s*p : ℕ) : ℤ),j,((4^j : ℕ) : ℤ)],μ⟩
  have hLoop := Ends.while (lim := lim) (P := P) (d := d)
    (c := v 4 <' v 2) (s := .set 4 (v 4 *' k 4) ;; .set 3 (v 3 +' k 1))
    (σ := ⟨frame [(s : ℤ),p,((s*p : ℕ) : ℤ),0,1],μ⟩)
    (Q := Inv M) Inv M (fun _ => 8) (by simp [Inv]) ?_ ?_
  rotate_left
  · intro j σ hj hσ
    change σ = _ at hσ
    subst σ
    have hGo : 4^j < s*p := (Nat.lt_clog_iff_pow_lt (by norm_num)).mp (hM ▸ hj)
    have hb' := hAt (j+1) hj
    have hBZ : (4 : ℤ)^j * 4 ≤ lim.word := by
      have h2 : ((4^(j+1) : ℕ) : ℤ) ≤ B := by exact_mod_cast hb'
      push_cast at h2
      rw [pow_succ] at h2
      omega
    have hGoZ : (4 : ℤ)^j < (s : ℤ)*(p : ℤ) := by exact_mod_cast hGo
    have hp0 : (0 : ℤ) ≤ (4 : ℤ)^j := by positivity
    have hj1 : (j : ℤ)+1 ≤ lim.word := by
      have h1 : j+1 ≤ 4^(j+1) := (Nat.lt_pow_self (by norm_num : 1 < 4)).le
      have : ((j+1 : ℕ) : ℤ) ≤ B := by exact_mod_cast h1.trans hb'
      push_cast at this
      omega
    refine ⟨by light_side,by light_side,?_⟩
    light_set (((4^(j+1) : ℕ) : ℤ)) using pow_succ,Nat.cast_mul
    light_set ((j+1 : ℕ) : ℤ)
    simp only [Inv,setLocal]
  · intro σ hσ
    change σ = _ at hσ
    subst σ
    have hspZ' : ((s*p : ℕ) : ℤ) ≤ ((4^M : ℕ) : ℤ) := by exact_mod_cast hsp
    have hBZ : ((4^M : ℕ) : ℤ) ≤ lim.word := by
      have : ((4^M : ℕ) : ℤ) ≤ B := by exact_mod_cast hB4
      omega
    push_cast at hspZ' hBZ
    have hp0 : (0 : ℤ) ≤ (4 : ℤ)^M := by positivity
    refine ⟨by light_side,by light_side,rfl⟩
  unfold pcClog4Body
  light_set (((s*p : ℕ) : ℤ)) using Nat.cast_mul
  light_set (0 : ℤ)
  light_set (1 : ℤ)
  refine Ends.pieceThen hLoop ?_ (by simp [Cond.cost,Expr.cost]; omega)
  intro σ h
  change σ = _ at h
  subst h
  light_set (M : ℤ)
  simp [frame]

/-! ## `⌈10.107·M⌉` -/

def pcCeilBody : Stmt :=
  .set 1 (k 0) ;;
  .set 2 (k 10107 *' v 0) ;;
  .while (k 1000 *' v 1 <' v 2) (.set 1 (v 1 +' k 1)) ;;
  .set 0 (v 1)

set_option maxHeartbeats 2000000 in
theorem pcCeil_ends {lim : Limits} {P : Program} {d M T B : ℕ} {μ : ℕ → ℤ}
    (hB : (B : ℤ) ≤ lim.word) (hT : ∀ j, j < T ↔ 1000*j < 10107*M)
    (hBT : 1000*T+1000 ≤ B) (hBN : 10107*M ≤ B) (hB1 : 10107 ≤ B) :
    Ends lim P d pcCeilBody ⟨frame [(M : ℤ)],μ⟩ (10*T+20)
      (fun σ => σ.loc 0 = (T : ℤ) ∧ σ.mem = μ) := by
  let Inv (j : ℕ) (σ : State) :=
    σ = ⟨frame [(M : ℤ),j,((10107*M : ℕ) : ℤ)],μ⟩
  have hNZ : ((10107*M : ℕ) : ℤ) ≤ B := by exact_mod_cast hBN
  push_cast at hNZ
  have hM0 : (0 : ℤ) ≤ 10107*(M : ℤ) := by positivity
  have hLoop := Ends.while (lim := lim) (P := P) (d := d)
    (c := k 1000 *' v 1 <' v 2) (s := .set 1 (v 1 +' k 1))
    (σ := ⟨frame [(M : ℤ),0,((10107*M : ℕ) : ℤ)],μ⟩)
    (Q := Inv T) Inv T (fun _ => 4) (by simp [Inv]) ?_ ?_
  rotate_left
  · intro j σ hj hσ
    change σ = _ at hσ
    subst σ
    have hGo : 1000*j < 10107*M := (hT j).mp hj
    have hGoZ : 1000*(j : ℤ) < 10107*(M : ℤ) := by exact_mod_cast hGo
    have hj1 : (1000 : ℤ)*((j : ℤ)+1) ≤ lim.word := by
      have : ((1000*(j+1) : ℕ) : ℤ) ≤ B := by exact_mod_cast (by omega : 1000*(j+1) ≤ B)
      push_cast at this
      omega
    refine ⟨by light_side,by light_side,?_⟩
    light_set ((j+1 : ℕ) : ℤ)
    simp only [Inv,setLocal]
  · intro σ hσ
    change σ = _ at hσ
    subst σ
    have hNT : ¬ (1000*T < 10107*M) := fun h' => (Nat.lt_irrefl T) ((hT T).mpr h')
    have hNT' : 10107*(M : ℤ) ≤ 1000*(T : ℤ) := by exact_mod_cast not_lt.mp hNT
    have hT1 : (1000 : ℤ)*(T : ℤ) ≤ lim.word := by
      have : ((1000*T : ℕ) : ℤ) ≤ B := by exact_mod_cast (by omega : 1000*T ≤ B)
      push_cast at this
      omega
    refine ⟨by light_side,by light_side,rfl⟩
  unfold pcCeilBody
  light_set (0 : ℤ)
  light_set (((10107*M : ℕ) : ℤ)) using Nat.cast_mul
  refine Ends.pieceThen hLoop ?_ (by simp [Cond.cost,Expr.cost]; omega)
  intro σ h
  change σ = _ at h
  subst h
  light_set (T : ℤ)
  simp [frame]

/-! ## `2^e` -/

def pcPow2Body : Stmt :=
  .set 1 (k 1) ;;
  .set 2 (k 0) ;;
  .while (v 2 <' v 0) (.set 1 (v 1 *' k 2) ;; .set 2 (v 2 +' k 1)) ;;
  .set 0 (v 1)

set_option maxHeartbeats 2000000 in
theorem pcPow2_ends {lim : Limits} {P : Program} {d e B : ℕ} {μ : ℕ → ℤ}
    (hB : (B : ℤ) ≤ lim.word) (hBe : 2^e ≤ B) (hB2 : 2 ≤ B) :
    Ends lim P d pcPow2Body ⟨frame [(e : ℤ)],μ⟩ (12*e+20)
      (fun σ => σ.loc 0 = ((2^e : ℕ) : ℤ) ∧ σ.mem = μ) := by
  have hAt (j : ℕ) (hj : j ≤ e) : 2^j ≤ B :=
    (Nat.pow_le_pow_right (by norm_num) hj).trans hBe
  let Inv (j : ℕ) (σ : State) :=
    σ = ⟨frame [(e : ℤ),((2^j : ℕ) : ℤ),j],μ⟩
  have heB : (e : ℤ) ≤ lim.word := by
    have : ((e : ℕ) : ℤ) ≤ B := by
      exact_mod_cast (Nat.lt_two_pow_self (n := e)).le.trans hBe
    omega
  have hLoop := Ends.while (lim := lim) (P := P) (d := d)
    (c := v 2 <' v 0) (s := .set 1 (v 1 *' k 2) ;; .set 2 (v 2 +' k 1))
    (σ := ⟨frame [(e : ℤ),1,0],μ⟩)
    (Q := Inv e) Inv e (fun _ => 8) (by simp [Inv]) ?_ ?_
  rotate_left
  · intro j σ hj hσ
    change σ = _ at hσ
    subst σ
    have hb' := hAt (j+1) hj
    have hBZ : (2 : ℤ)^j * 2 ≤ lim.word := by
      have h2 : ((2^(j+1) : ℕ) : ℤ) ≤ B := by exact_mod_cast hb'
      push_cast at h2
      rw [pow_succ] at h2
      omega
    have hp0 : (0 : ℤ) ≤ (2 : ℤ)^j := by positivity
    have hjZ : (j : ℤ) < e := by exact_mod_cast hj
    refine ⟨by light_side,by light_side,?_⟩
    light_set (((2^(j+1) : ℕ) : ℤ)) using pow_succ,Nat.cast_mul
    light_set ((j+1 : ℕ) : ℤ)
    simp only [Inv,setLocal]
  · intro σ hσ
    change σ = _ at hσ
    subst σ
    refine ⟨by light_side,by light_side,rfl⟩
  unfold pcPow2Body
  light_set (1 : ℤ)
  light_set (0 : ℤ)
  refine Ends.pieceThen hLoop ?_ (by simp [Cond.cost,Expr.cost]; omega)
  intro σ h
  change σ = _ at h
  subst h
  have hBZ : ((2^e : ℕ) : ℤ) ≤ lim.word := by
    have : ((2^e : ℕ) : ℤ) ≤ B := by exact_mod_cast hBe
    omega
  have hp0 : (0 : ℤ) ≤ ((2^e : ℕ) : ℤ) := by positivity
  light_set (((2^e : ℕ) : ℤ))
  simp [frame]

/-! ## `log₂ n + 1` -/

def pcLogBody : Stmt :=
  .set 1 (k 1) ;;
  .set 2 (k 0) ;;
  .while (v 1 <' v 0 +' k 1) (.set 1 (v 1 *' k 2) ;; .set 2 (v 2 +' k 1)) ;;
  .set 0 (v 2)

set_option maxHeartbeats 2000000 in
theorem pcLog_ends {lim : Limits} {P : Program} {d n B : ℕ} {μ : ℕ → ℤ}
    (hn : 0 < n) (hB : (B : ℤ) ≤ lim.word) (hBn : 2*n+2 ≤ B) :
    Ends lim P d pcLogBody ⟨frame [(n : ℤ)],μ⟩ (14*(Nat.log 2 n+1)+20)
      (fun σ => σ.loc 0 = ((Nat.log 2 n+1 : ℕ) : ℤ) ∧ σ.mem = μ) := by
  set L := Nat.log 2 n+1 with hL
  have hLow : 2^(L-1) ≤ n := by
    have := Nat.pow_log_le_self 2 hn.ne'
    simpa [hL] using this
  have hHigh : n < 2^L := Nat.lt_pow_succ_log_self (by norm_num) n
  have hAt (j : ℕ) (hj : j ≤ L) : 2^j ≤ 2*n := by
    calc 2^j ≤ 2^L := Nat.pow_le_pow_right (by norm_num) hj
      _ = 2*2^(L-1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      _ ≤ 2*n := Nat.mul_le_mul_left _ hLow
  let Inv (j : ℕ) (σ : State) :=
    σ = ⟨frame [(n : ℤ),((2^j : ℕ) : ℤ),j],μ⟩
  have hnB : (n : ℤ)+1 ≤ lim.word := by
    have : ((2*n+2 : ℕ) : ℤ) ≤ B := by exact_mod_cast hBn
    push_cast at this
    omega
  have hLoop := Ends.while (lim := lim) (P := P) (d := d)
    (c := v 1 <' v 0 +' k 1) (s := .set 1 (v 1 *' k 2) ;; .set 2 (v 2 +' k 1))
    (σ := ⟨frame [(n : ℤ),1,0],μ⟩)
    (Q := Inv L) Inv L (fun _ => 8) (by simp [Inv]) ?_ ?_
  rotate_left
  · intro j σ hj hσ
    change σ = _ at hσ
    subst σ
    have hGo : 2^j ≤ n := by
      calc 2^j ≤ 2^(L-1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ n := hLow
    have hGoZ : (2 : ℤ)^j ≤ n := by exact_mod_cast hGo
    have hb' := hAt (j+1) hj
    have hBZ : (2 : ℤ)^j * 2 ≤ lim.word := by
      have h2 : ((2^(j+1) : ℕ) : ℤ) ≤ 2*n := by exact_mod_cast hb'
      push_cast at h2
      rw [pow_succ] at h2
      omega
    have hp0 : (0 : ℤ) ≤ (2 : ℤ)^j := by positivity
    have hjZ : (j : ℤ) + 1 ≤ lim.word := by
      have h1 : j+1 ≤ 2^(j+1) := (Nat.lt_two_pow_self).le
      have : ((j+1 : ℕ) : ℤ) ≤ 2*n := by exact_mod_cast h1.trans hb'
      push_cast at this
      omega
    refine ⟨by light_side,by light_side,?_⟩
    light_set (((2^(j+1) : ℕ) : ℤ)) using pow_succ,Nat.cast_mul
    light_set ((j+1 : ℕ) : ℤ)
    simp only [Inv,setLocal]
  · intro σ hσ
    change σ = _ at hσ
    subst σ
    have hHighZ : (n : ℤ) < (2 : ℤ)^L := by exact_mod_cast hHigh
    have hBZ : (2 : ℤ)^L ≤ lim.word := by
      have h2 : ((2^L : ℕ) : ℤ) ≤ 2*n := by exact_mod_cast hAt L le_rfl
      push_cast at h2
      omega
    refine ⟨by light_side,by light_side,rfl⟩
  unfold pcLogBody
  light_set (1 : ℤ)
  light_set (0 : ℤ)
  refine Ends.pieceThen hLoop ?_ (by simp [Cond.cost,Expr.cost]; omega)
  intro σ h
  change σ = _ at h
  subst h
  have hLZ : (L : ℤ) ≤ lim.word := by
    have h1 : L ≤ 2^L := (Nat.lt_two_pow_self).le
    have : ((L : ℕ) : ℤ) ≤ 2*n := by exact_mod_cast h1.trans (hAt L le_rfl)
    push_cast at this
    omega
  light_set ((L : ℕ) : ℤ)
  simp [frame]

/-! ## `T.choose M` -/

def pcDivLoop : Stmt :=
  .while (v 6 +' v 7 <' v 4 +' k 1) (.set 6 (v 6 +' v 7) ;; .set 5 (v 5 +' k 1))

def pcChooseStep : Stmt :=
  .set 4 (v 2 *' (v 0 -' v 3)) ;;
  .set 7 (v 3 +' k 1) ;;
  .set 5 (k 0) ;;
  .set 6 (k 0) ;;
  pcDivLoop ;;
  .set 2 (v 5) ;;
  .set 3 (v 3 +' k 1)

def pcChooseBody : Stmt :=
  .set 2 (k 1) ;;
  .set 3 (k 0) ;;
  .set 4 (k 0) ;;
  .set 5 (k 0) ;;
  .set 6 (k 0) ;;
  .set 7 (k 0) ;;
  .while (v 3 <' v 1) pcChooseStep ;;
  .set 0 (v 2)

set_option maxHeartbeats 2000000 in
/-- Exact division `X = Q·d` by repeated subtraction. -/
theorem pcDivLoop_ends {lim : Limits} {P : Program} {d0 : ℕ} {μ : ℕ → ℤ}
    {T M c i X Q dv B : ℕ}
    (hX : X = Q*dv) (hd : 0 < dv) (hB : (B : ℤ) ≤ lim.word) (hXB : X+dv+1 ≤ B) :
    Ends lim P d0 pcDivLoop
      ⟨frame [(T : ℤ),M,c,i,X,0,0,dv],μ⟩ (Q*20+10)
      (fun σ => σ = ⟨frame [(T : ℤ),M,c,i,X,Q,((Q*dv : ℕ) : ℤ),dv],μ⟩) := by
  let Inv (j : ℕ) (σ : State) :=
    σ = ⟨frame [(T : ℤ),M,c,i,X,j,((j*dv : ℕ) : ℤ),dv],μ⟩
  have hXZ : ((X+dv+1 : ℕ) : ℤ) ≤ B := by exact_mod_cast hXB
  push_cast at hXZ
  have h := Ends.while (lim := lim) (P := P) (d := d0)
    (c := v 6 +' v 7 <' v 4 +' k 1) (s := .set 6 (v 6 +' v 7) ;; .set 5 (v 5 +' k 1))
    (σ := ⟨frame [(T : ℤ),M,c,i,X,0,0,dv],μ⟩)
    (Q := Inv Q) Inv Q (fun _ => 8) (by simp [Inv]) ?_ ?_
  · refine h.mono ?_ (fun _ h => h)
    simp [Cond.cost,Expr.cost]
    omega
  · intro j σ hj hσ
    change σ = _ at hσ
    subst σ
    have hle : (j+1)*dv ≤ X := by rw [hX]; exact Nat.mul_le_mul_right _ hj
    have hleZ : ((j*dv : ℕ) : ℤ)+dv ≤ X := by
      have : (((j+1)*dv : ℕ) : ℤ) ≤ X := by exact_mod_cast hle
      push_cast at this ⊢
      linarith
    have hj0 : (0 : ℤ) ≤ ((j*dv : ℕ) : ℤ) := by positivity
    have hjQ : (j : ℤ)+1 ≤ lim.word := by
      have h1 : j+1 ≤ X := by
        calc j+1 ≤ (j+1)*dv := Nat.le_mul_of_pos_right _ hd
          _ ≤ X := hle
      have : ((j+1 : ℕ) : ℤ) ≤ X := by exact_mod_cast h1
      push_cast at this
      omega
    refine ⟨by light_side,by light_side,?_⟩
    light_set (((j+1)*dv : ℕ) : ℤ) using Nat.cast_mul,Nat.cast_add,add_mul
    light_set ((j+1 : ℕ) : ℤ)
    simp only [Inv,setLocal]
  · intro σ hσ
    change σ = _ at hσ
    subst σ
    have hnot : ((Q*dv : ℕ) : ℤ)+dv ≥ (X : ℤ)+1 := by
      rw [hX]; push_cast; linarith [show (1 : ℤ) ≤ dv by exact_mod_cast hd]
    have hq0 : (0 : ℤ) ≤ ((Q*dv : ℕ) : ℤ) := by positivity
    have hqX : ((Q*dv : ℕ) : ℤ) = X := by rw [hX]
    refine ⟨by light_side,by light_side,rfl⟩

set_option maxHeartbeats 4000000 in
theorem pcChoose_ends {lim : Limits} {P : Program} {d : ℕ} {T M B : ℕ} {μ : ℕ → ℤ}
    (hMT : M ≤ T) (hB : (B : ℤ) ≤ lim.word) (hTB : 2^T*(T+2)+T+2 ≤ B) :
    Ends lim P d pcChooseBody ⟨frame [(T : ℤ),M],μ⟩ (M*(20*2^T+80)+60)
      (fun σ => σ.loc 0 = ((T.choose M : ℕ) : ℤ) ∧ σ.mem = μ) := by
  let Inv (j : ℕ) (σ : State) :=
    ∃ a b e f : ℤ, σ = ⟨frame [(T : ℤ),M,((T.choose j : ℕ) : ℤ),j,a,b,e,f],μ⟩
  have hTB' : T+2 ≤ B := by
    have : 1 ≤ 2^T*(T+2) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  have hTZ : ((T+2 : ℕ) : ℤ) ≤ B := by exact_mod_cast hTB'
  push_cast at hTZ
  have hLoop := Ends.while (lim := lim) (P := P) (d := d)
    (c := v 3 <' v 1) (s := pcChooseStep)
    (σ := ⟨frame [(T : ℤ),M,1,0,0,0,0,0],μ⟩)
    (Q := Inv M) Inv M (fun _ => 20*2^T+60) ⟨0,0,0,0,by simp⟩ ?_ ?_
  rotate_left
  · intro j σ hj hσ
    obtain ⟨a,b,e,f,rfl⟩ := hσ
    set Q := T.choose (j+1) with hQ
    have hX : T.choose j*(T-j) = Q*(j+1) := (Nat.choose_succ_right_eq T j).symm
    have hQle : Q ≤ 2^T := Nat.choose_le_two_pow T (j+1)
    have hcle : T.choose j ≤ 2^T := Nat.choose_le_two_pow T j
    have hXle : T.choose j*(T-j) ≤ 2^T*T :=
      Nat.mul_le_mul hcle (Nat.sub_le _ _)
    have hRing : 2^T*(T+2) = 2^T*T+2*2^T := by ring
    have hXB : T.choose j*(T-j)+(j+1)+1 ≤ B := by omega
    have hXZ : ((T.choose j*(T-j)+(j+1)+1 : ℕ) : ℤ) ≤ B := by exact_mod_cast hXB
    have hc0 : (0 : ℤ) ≤ ((T.choose j : ℕ) : ℤ) := by positivity
    have hcZ : ((T.choose j : ℕ) : ℤ) ≤ ((2^T : ℕ) : ℤ) := by exact_mod_cast hcle
    have hQZ : ((Q : ℕ) : ℤ) ≤ ((2^T : ℕ) : ℤ) := by exact_mod_cast hQle
    have hBT : ((2^T : ℕ) : ℤ) ≤ B := by
      have : 2^T ≤ B := by nlinarith
      exact_mod_cast this
    have hTj : ((T-j : ℕ) : ℤ) = (T : ℤ)-j := by push_cast [show j ≤ T by omega]; ring
    have hjT : (j : ℤ) < M := by exact_mod_cast hj
    have hMTZ : (M : ℤ) ≤ T := by exact_mod_cast hMT
    have hjZ : (j : ℤ)+1 ≤ lim.word := by omega
    have hM0 : (0 : ℤ) ≤ (M : ℤ) := by positivity
    refine ⟨by light_side,by light_side,?_⟩
    have hDiv := pcDivLoop_ends (lim := lim) (P := P) (d0 := d) (μ := μ) (T := T) (M := M)
      (c := T.choose j) (i := j) (X := T.choose j*(T-j)) (Q := Q) (dv := j+1) (B := B)
      hX (by omega) hB (by omega)
    unfold pcChooseStep
    push_cast at hXZ
    have hXi0 : (0 : ℤ) ≤ ((T.choose j : ℕ) : ℤ)*((T : ℤ)-j) := by
      rw [← hTj]; positivity
    have hXiB : ((T.choose j : ℕ) : ℤ)*((T : ℤ)-j) ≤ B := by
      rw [← hTj]; push_cast at hXZ ⊢; linarith
    light_set (((T.choose j*(T-j) : ℕ) : ℤ)) using Nat.cast_mul,hTj
    light_set ((j+1 : ℕ) : ℤ)
    light_set (0 : ℤ)
    light_set (0 : ℤ)
    have hQle' : T.choose (j+1) ≤ 2^T := hQle
    refine Ends.pieceThen hDiv ?_ (by simp only [Expr.cost]; omega)
    intro σ h
    subst h
    have hQ0 : (0 : ℤ) ≤ ((Q : ℕ) : ℤ) := by positivity
    light_set ((Q : ℕ) : ℤ)
    light_set ((j+1 : ℕ) : ℤ)
    exact ⟨_,_,_,_,rfl⟩
  · intro σ hσ
    obtain ⟨a,b,e,f,rfl⟩ := hσ
    have hM0 : (0 : ℤ) ≤ (M : ℤ) := by positivity
    have hMTZ : (M : ℤ) ≤ T := by exact_mod_cast hMT
    refine ⟨by light_side,by light_side,⟨a,b,e,f,rfl⟩⟩
  unfold pcChooseBody
  light_set (1 : ℤ)
  light_set (0 : ℤ)
  light_set (0 : ℤ)
  light_set (0 : ℤ)
  light_set (0 : ℤ)
  light_set (0 : ℤ)
  refine Ends.pieceThen hLoop ?_ (by
    simp only [Cond.cost,Expr.cost,Finset.sum_const,Finset.card_range,smul_eq_mul]
    have h := Nat.mul_le_mul_left M (show 1+1+1+1+(20*2^T+60) ≤ 20*2^T+80 by omega)
    omega)
  intro σ h
  obtain ⟨a,b,e,f,rfl⟩ := h
  have hcle : T.choose M ≤ 2^T := Nat.choose_le_two_pow T M
  have hcZ : ((T.choose M : ℕ) : ℤ) ≤ B := by
    have : T.choose M ≤ B := by nlinarith
    exact_mod_cast this
  have hc0 : (0 : ℤ) ≤ ((T.choose M : ℕ) : ℤ) := by positivity
  light_set ((T.choose M : ℕ) : ℤ)
  simp [frame]

/-! ## Arithmetic facts of the layout -/

theorem pcCeil_facts (M T : ℕ) (hT : T = ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊) :
    (∀ j, j < T ↔ 1000*j < 10107*M) ∧ T ≤ 11*M ∧ M ≤ T := by
  subst hT
  refine ⟨fun j => ?_,?_,?_⟩
  · rw [Nat.lt_ceil]
    constructor
    · intro h
      have : (1000*j : ℝ) < 10107*M := by linarith
      exact_mod_cast this
    · intro h
      have : (1000*j : ℝ) < 10107*M := by exact_mod_cast h
      linarith
  · apply Nat.ceil_le.mpr
    push_cast
    linarith [show (0 : ℝ) ≤ M by positivity]
  · have h1 : (M : ℝ) ≤ (10107/1000 : ℝ)*(M : ℝ) := by
      linarith [show (0 : ℝ) ≤ M by positivity]
    exact_mod_cast h1.trans (Nat.le_ceil _)

/-- The layout width is `⌈10.107·M⌉`. -/
theorem pcW_eq (x : OracleInst) (hp : 0 < x.p) :
    pcW x hp = ⌈(10107/1000 : ℝ)*((mid x hp : ℕ) : ℝ)⌉₊ := by
  obtain ⟨_,_,h3⟩ := pcCeil_facts (mid x hp) _ rfl
  change mid x hp+(⌈(10107/1000 : ℝ)*((mid x hp : ℕ) : ℝ)⌉₊-mid x hp) = _
  omega

theorem pcMid_eq (x : OracleInst) (hp : 0 < x.p) : mid x hp = Nat.clog 4 (x.s*x.p) := rfl

/-- Size facts under the slab guard. -/
theorem pcLayout_size (x : OracleInst) (hp : 0 < x.p) (hn : 0 < x.n) (hs : 1 ≤ x.s)
    (hFit : oracleLightPhysicalTrialFits 4 x.n x.s x.p) :
    3*mid x hp ≤ Nat.log 2 x.n+1 ∧ pcW x hp ≤ 11*mid x hp ∧ mid x hp ≤ pcW x hp ∧
      4^mid x hp ≤ 2*x.n ∧ 2^pcW x hp ≤ (2*x.n)^4 ∧ x.s*x.p ≤ 2*x.n ∧
      (2^mid x hp)^13 ≤ 65536*x.n^2 ∧ 2^pcW x hp ≤ 65536*x.n^2 := by
  have hMid : 3*mid x hp ≤ Nat.log 2 x.n+1 := oracleLightPhysicalTrialFits_middle le_rfl hFit
  obtain ⟨_,hT2,hT3⟩ := pcCeil_facts (mid x hp) _ (pcW_eq x hp)
  set M := mid x hp
  set L := Nat.log 2 x.n
  have hA : 2^(L+1) ≤ 2*x.n := by
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hn.ne')
  have h4 : 4^M ≤ 2*x.n := by
    calc 4^M = 2^(2*M) := by rw [pow_mul]; norm_num
      _ ≤ 2^(L+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ _ := hA
  have hsp0 : 0 < x.s*x.p := Nat.mul_pos (by omega) hp
  have h13 := oracleLightPhysicalRegionalAlphabet_pow_le hsp0 hFit.2
  refine ⟨hMid,hT2,hT3,h4,?_,(Nat.le_pow_clog (by norm_num) (x.s*x.p)).trans h4,h13,?_⟩
  · calc 2^pcW x hp ≤ 2^(4*(L+1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = (2^(L+1))^4 := by rw [mul_comm, pow_mul]
      _ ≤ _ := Nat.pow_le_pow_left hA 4
  · calc 2^pcW x hp ≤ 2^(13*M) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = (2^M)^13 := by rw [mul_comm, pow_mul]
      _ ≤ _ := h13

/-! ## Execution helpers -/

theorem pc_regcall {lim : Limits} {P : Program} {d p : ℕ} {body : Stmt} {args : List Expr}
    {x : ℕ} {loc mem : ℕ → ℤ} {live : Set ℤ} {vals : List ℤ} {T : ℕ} {res : ℤ}
    (hp : P[p]? = some body) (hNo : oracleNativeNoHeapReads (fun _ => false) body = true)
    (hDepth : d < lim.depth) (hArgs : ∀ e ∈ args, e.Safe lim ⟨loc,mem⟩ ∧
      oracleNativeRegisterExpr e = true)
    (hVals : args.map (·.val ⟨loc,mem⟩) = vals)
    (hE : Ends lim P (d+1) body ⟨frame vals,mem⟩ T (fun σ => σ.loc 0 = res ∧ σ.mem = mem)) :
    ∃ (t : ℕ) (live' : Set ℤ), t ≤ (args.map Expr.cost).sum+2+T ∧
      OracleNativeInitializedExec lim P d (.call p args x) ⟨loc,mem⟩
        ⟨Function.update loc x res,mem⟩ t live live' := by
  obtain ⟨⟨loc',mem'⟩,c,hex,hc,h0,hm⟩ := hE
  simp only at h0 hm
  subst hm
  obtain ⟨r',hr⟩ := oracleNativeInitializedExec_of_noHeapReads hex
    (by intro p b h; simp at h) hNo live
  have hC := OracleNativeInitializedExec.call (lim := lim) (P := P) (d := d)
    (σ := ⟨loc,mem'⟩) (x := x) (r := live) (args := args)
    (fun e he => (hArgs e he).1)
    (fun e he => oracleNativeRegisterExpr_reads (hArgs e he).2 _ _) hp hDepth
    (by rw [hVals]; exact hr)
  refine ⟨(args.map Expr.cost).sum+2+c,r',by omega,?_⟩
  simpa [h0] using hC

theorem pc_regset {lim : Limits} {P : Program} {d x : ℕ} {e : Expr} {loc mem : ℕ → ℤ}
    {live : Set ℤ} {val : ℤ} (hS : e.Safe lim ⟨loc,mem⟩) (hR : oracleNativeRegisterExpr e = true)
    (hV : e.val ⟨loc,mem⟩ = val) :
    OracleNativeInitializedExec lim P d (.set x e) ⟨loc,mem⟩ ⟨Function.update loc x val,mem⟩
      (e.cost+1) live live := by
  have h := OracleNativeInitializedExec.set (lim := lim) (P := P) (d := d) (x := x)
    (σ := ⟨loc,mem⟩) (r := live) hS (oracleNativeRegisterExpr_reads hR _ _)
  rw [hV] at h
  exact h

/-! ## The prelude -/

/-- The layout procedures, installed consecutively. -/
def pcLayoutLib : Program := [pcClog4Body,pcCeilBody,pcPow2Body,pcLogBody,pcChooseBody]

/-- Register-only prelude for a phase body on the cover-writer frame, with the layout library
installed at `b`. It sets registers `13..22` to
`[M, W, k, A, L, cap, matBase, catBase, tabBase, scrBase]`. -/
def pcLayoutPre (b : ℕ) : Stmt :=
  .call b [v 5,v 6] 13 ;;
  .call (b+1) [v 13] 14 ;;
  .set 15 (v 14 -' v 13) ;;
  .call (b+2) [v 13] 16 ;;
  .call (b+3) [v 0] 17 ;;
  .call (b+4) [v 14,v 13] 18 ;;
  .set 19 (v 12 +' (k 18 *' v 17)) ;;
  .set 20 (v 19 +' (v 14 *' v 14)) ;;
  .set 21 ((v 20 +' k 1) +' v 18) ;;
  .set 22 (v 21 +' (v 16 *' v 18))

/-- The register file after the prelude. -/
def PCLayoutRegs (x : OracleInst) (hp : 0 < x.p) (ptr : ℕ) (loc0 loc : ℕ → ℤ) : Prop :=
  (∀ i < 13, loc i = loc0 i) ∧
  loc 13 = (mid x hp : ℤ) ∧ loc 14 = (pcW x hp : ℤ) ∧ loc 15 = (outer x hp : ℤ) ∧
  loc 16 = (pcA x hp : ℤ) ∧ loc 17 = ((Nat.log 2 x.n+1 : ℕ) : ℤ) ∧
  loc 18 = (pcCap x hp : ℤ) ∧ loc 19 = (pcMatBase x ptr : ℤ) ∧
  loc 20 = (pcCatBase x hp ptr : ℤ) ∧ loc 21 = (pcTabBase x hp ptr : ℤ) ∧
  loc 22 = (pcScrBase x hp ptr : ℤ)

/-- The prelude's time constant. -/
abbrev pcLayoutC : ℕ := 2^22

theorem pcLayout_noHeap :
    oracleNativeNoHeapReads (fun _ => false) pcClog4Body = true ∧
    oracleNativeNoHeapReads (fun _ => false) pcCeilBody = true ∧
    oracleNativeNoHeapReads (fun _ => false) pcPow2Body = true ∧
    oracleNativeNoHeapReads (fun _ => false) pcLogBody = true ∧
    oracleNativeNoHeapReads (fun _ => false) pcChooseBody = true := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

set_option maxHeartbeats 4000000 in
theorem pcLayoutPre_exec {lim : Limits} {P : Program} {d b : ℕ} {x : OracleInst}
    {hp : 0 < x.p} (hn : 0 < x.n) {source mem : ℕ → ℤ} {live : Set ℤ} {fr ptr : ℕ}
    {loc : ℕ → ℤ}
    (hInst : Installed P b pcLayoutLib) (hIn : InputFacts x hp lim source mem live fr)
    (hloc : ∀ i < 13, loc i = frame (coverArgVals x hp fr ptr) i)
    (hRoom : pcScrBase x hp ptr ≤ lim.space) (hDepth : d < lim.depth) :
    ∃ (loc' : ℕ → ℤ) (t : ℕ) (live' : Set ℤ),
      t ≤ cheapTime pcLayoutC (foldedScratchOracleTask.pars x) ∧
      OracleNativeInitializedExec lim P d (pcLayoutPre b) ⟨loc,mem⟩ ⟨loc',mem⟩ t live live' ∧
      PCLayoutRegs x hp ptr loc loc' := by
  -- code
  have hC0 : P[b]? = some pcClog4Body := by simpa [pcLayoutLib] using hInst 0 (by simp [pcLayoutLib])
  have hC1 : P[b+1]? = some pcCeilBody := by simpa [pcLayoutLib] using hInst 1 (by simp [pcLayoutLib])
  have hC2 : P[b+2]? = some pcPow2Body := by simpa [pcLayoutLib] using hInst 2 (by simp [pcLayoutLib])
  have hC3 : P[b+3]? = some pcLogBody := by simpa [pcLayoutLib] using hInst 3 (by simp [pcLayoutLib])
  have hC4 : P[b+4]? = some pcChooseBody := by simpa [pcLayoutLib] using hInst 4 (by simp [pcLayoutLib])
  obtain ⟨nh0,nh1,nh2,nh3,nh4⟩ := pcLayout_noHeap
  -- input registers
  have hL0 : loc 0 = (x.n : ℤ) := by rw [hloc 0 (by omega)]; simp [coverArgVals,frame,foldedScratchOracleTask]
  have hL5 : loc 5 = (x.s : ℤ) := by rw [hloc 5 (by omega)]; simp [coverArgVals,frame,foldedScratchOracleTask]
  have hL6 : loc 6 = (x.p : ℤ) := by rw [hloc 6 (by omega)]; simp [coverArgVals,frame,foldedScratchOracleTask]
  have hL12 : loc 12 = (ptr : ℤ) := by rw [hloc 12 (by omega)]; simp [coverArgVals,frame,foldedScratchOracleTask]
  -- sizes
  have hs : 1 ≤ x.s := hIn.pre.2.1
  obtain ⟨hMid,hT11,hMT,h4M,h2T,_,_,h2T'⟩ := pcLayout_size x hp hn hs hIn.guard.2
  obtain ⟨hTiff,_,_⟩ := pcCeil_facts (mid x hp) _ (pcW_eq x hp)
  set M := mid x hp with hMdef
  set T := pcW x hp with hTdef
  set Lg := Nat.log 2 x.n+1 with hLg
  have hOut : outer x hp = T-M := by simp only [hTdef,pcW]; omega
  have hTiff' : ∀ j, j < T ↔ 1000*j < 10107*M := hTiff
  set N := (2*x.n)^4 with hN
  have hN1 : 2*x.n ≤ N := by
    calc 2*x.n = (2*x.n)^1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by norm_num)
  set B := 20000*N*N with hBdef
  have hBw : (B : ℤ) ≤ lim.word := by
    have h15 : 20000 ≤ (2*x.n)^15 :=
      calc 20000 ≤ 2^15 := by norm_num
        _ ≤ (2*x.n)^15 := Nat.pow_le_pow_left (by omega) 15
    have : B ≤ (2*x.n)^132 := by
      calc B ≤ (2*x.n)^15*N*N := by rw [hBdef]; gcongr
        _ = (2*x.n)^23 := by rw [hN, ← pow_add, ← pow_add]
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h2 : ((B : ℕ) : ℤ) ≤ (((2*x.n)^132 : ℕ) : ℤ) := by exact_mod_cast this
    push_cast at h2
    exact h2.trans hIn.word
  have hNN : N ≤ N*N := Nat.le_mul_of_pos_right _ (by omega)
  have hBN : 20000*N ≤ B := by rw [hBdef, mul_assoc]; exact Nat.mul_le_mul_left _ hNN
  have hM2n : M ≤ 2*x.n := (Nat.lt_pow_self (by norm_num : 1 < 4)).le.trans h4M
  have hpowM : 2^M ≤ 4^M := Nat.pow_le_pow_left (by norm_num) M
  have hLgn : Lg ≤ 2*x.n := by
    have := Nat.log_lt_self 2 hn.ne'
    omega
  have hSpace := hIn.space
  have hScrZ : (pcScrBase x hp ptr : ℤ) ≤ lim.word := by
    have : (pcScrBase x hp ptr : ℤ) ≤ lim.space := by exact_mod_cast hRoom
    omega
  -- step 1: M
  obtain ⟨t1,r1,ht1,e1⟩ := pc_regcall (loc := loc) (mem := mem) (x := 13) (live := live)
    (res := (M : ℤ)) (vals := [(x.s : ℤ),(x.p : ℤ)]) (args := [v 5,v 6]) hC0 nh0 hDepth
    (by intro e he; simp at he; rcases he with rfl|rfl <;> simp [Expr.Safe,oracleNativeRegisterExpr])
    (by simp [Expr.val,hL5,hL6])
    (pcClog4_ends (B := B) hBw (by change 4^M ≤ B; omega) (by omega))
  set l1 := Function.update loc 13 (M : ℤ) with hl1
  clear_value l1
  -- step 2: T
  obtain ⟨t2,r2,ht2,e2⟩ := pc_regcall (loc := l1) (mem := mem) (x := 14) (live := r1)
    (res := (T : ℤ)) (vals := [((M : ℕ) : ℤ)]) (args := [v 13]) hC1 nh1 hDepth
    (by intro e he; simp at he; subst he; simp [Expr.Safe,oracleNativeRegisterExpr])
    (by simp [Expr.val,hl1])
    (pcCeil_ends (B := B) hBw hTiff' (by omega) (by omega) (by omega))
  set l2 := Function.update l1 14 (T : ℤ) with hl2
  clear_value l2
  -- step 3: k
  have e3 := pc_regset (lim := lim) (P := P) (d := d) (x := 15) (live := r2) (loc := l2)
    (mem := mem) (e := v 14 -' v 13) (val := ((T-M : ℕ) : ℤ))
    (by simp [Expr.Safe,Expr.val,Op.eval,hl1,hl2,abs_le]; constructor <;> omega) (by decide)
    (by simp [Expr.val,Op.eval,hl1,hl2]; push_cast [hMT]; ring)
  set l3 := Function.update l2 15 ((T-M : ℕ) : ℤ) with hl3
  clear_value l3
  -- step 4: A
  obtain ⟨t4,r4,ht4,e4⟩ := pc_regcall (loc := l3) (mem := mem) (x := 16) (live := r2)
    (res := ((2^M : ℕ) : ℤ)) (vals := [((M : ℕ) : ℤ)]) (args := [v 13]) hC2 nh2 hDepth
    (by intro e he; simp at he; subst he; simp [Expr.Safe,oracleNativeRegisterExpr])
    (by simp [Expr.val,hl1,hl2,hl3])
    (pcPow2_ends (B := B) hBw (by omega) (by omega))
  set l4 := Function.update l3 16 ((2^M : ℕ) : ℤ) with hl4
  clear_value l4
  -- step 5: L
  obtain ⟨t5,r5,ht5,e5⟩ := pc_regcall (loc := l4) (mem := mem) (x := 17) (live := r4)
    (res := ((Lg : ℕ) : ℤ)) (vals := [((x.n : ℕ) : ℤ)]) (args := [v 0]) hC3 nh3 hDepth
    (by intro e he; simp at he; subst he; simp [Expr.Safe,oracleNativeRegisterExpr])
    (by simp [Expr.val,hl1,hl2,hl3,hl4,hL0])
    (pcLog_ends (B := B) hn hBw (by omega))
  set l5 := Function.update l4 17 ((Lg : ℕ) : ℤ) with hl5
  clear_value l5
  -- step 6: cap
  have hTB : 2^T*(T+2)+T+2 ≤ B := by
    have hA1 : 2^T*(T+2) ≤ N*(T+2) := Nat.mul_le_mul_right _ h2T
    have hA2 : T+2 ≤ 10000*N := by omega
    have hA3 : N*(T+2) ≤ N*(10000*N) := Nat.mul_le_mul_left _ hA2
    have hA4 : N*(10000*N) = 10000*(N*N) := by ring
    have hA5 : B = 20000*(N*N) := by rw [hBdef]; ring
    omega
  obtain ⟨t6,r6,ht6,e6⟩ := pc_regcall (loc := l5) (mem := mem) (x := 18) (live := r5)
    (res := ((T.choose M : ℕ) : ℤ)) (vals := [((T : ℕ) : ℤ),((M : ℕ) : ℤ)])
    (args := [v 14,v 13]) hC4 nh4 hDepth
    (by intro e he; simp at he; rcases he with rfl|rfl <;> simp [Expr.Safe,oracleNativeRegisterExpr])
    (by simp [Expr.val,hl1,hl2,hl3,hl4,hl5])
    (pcChoose_ends (B := B) hMT hBw hTB)
  set l6 := Function.update l5 18 ((T.choose M : ℕ) : ℤ) with hl6
  clear_value l6
  -- bases
  have hcap : pcCap x hp = T.choose M := rfl
  have hA : pcA x hp = 2^M := rfl
  have hmb : pcMatBase x ptr = ptr+18*Lg := rfl
  have hcb : pcCatBase x hp ptr = pcMatBase x ptr+T*T := rfl
  have htb : pcTabBase x hp ptr = pcCatBase x hp ptr+1+T.choose M := rfl
  have hsb : pcScrBase x hp ptr = pcTabBase x hp ptr+2^M*T.choose M := rfl
  have hsbZ : ((pcScrBase x hp ptr : ℕ) : ℤ) =
      (ptr : ℤ)+18*(Lg : ℤ)+(T : ℤ)*(T : ℤ)+1+((T.choose M : ℕ) : ℤ)+
        (2 : ℤ)^M*((T.choose M : ℕ) : ℤ) := by
    rw [hsb,htb,hcb,hmb]; push_cast; ring
  have F1 : (0 : ℤ) ≤ (T : ℤ)*(T : ℤ) := by positivity
  have F2 : (0 : ℤ) ≤ (2 : ℤ)^M*((T.choose M : ℕ) : ℤ) := by positivity
  have F3 : (0 : ℤ) ≤ ((T.choose M : ℕ) : ℤ) := by positivity
  have h18 : (18 : ℤ) ≤ lim.word := by
    have : 18 ≤ B := by omega
    have : (18 : ℤ) ≤ B := by exact_mod_cast this
    omega
  have e7 := pc_regset (lim := lim) (P := P) (d := d) (x := 19) (live := r6) (loc := l6)
    (mem := mem) (e := v 12 +' (k 18 *' v 17)) (val := (pcMatBase x ptr : ℤ))
    (by simp [Expr.Safe,Expr.val,Op.eval,hl1,hl2,hl3,hl4,hl5,hl6,abs_le,hL12]
        constructorm* _ ∧ _ <;> omega)
    (by decide) (by simp [Expr.val,Op.eval,hl1,hl2,hl3,hl4,hl5,hl6,hL12,hmb])
  set l7 := Function.update l6 19 (pcMatBase x ptr : ℤ) with hl7
  clear_value l7
  have e8 := pc_regset (lim := lim) (P := P) (d := d) (x := 20) (live := r6) (loc := l7)
    (mem := mem) (e := v 19 +' (v 14 *' v 14)) (val := (pcCatBase x hp ptr : ℤ))
    (by simp [Expr.Safe,Expr.val,Op.eval,hl1,hl2,hl3,hl4,hl5,hl6,hl7,abs_le,hmb]
        constructorm* _ ∧ _ <;> omega)
    (by decide) (by simp [Expr.val,Op.eval,hl1,hl2,hl3,hl4,hl5,hl6,hl7,hcb,hmb])
  set l8 := Function.update l7 20 (pcCatBase x hp ptr : ℤ) with hl8
  clear_value l8
  have e9 := pc_regset (lim := lim) (P := P) (d := d) (x := 21) (live := r6) (loc := l8)
    (mem := mem) (e := (v 20 +' k 1) +' v 18) (val := (pcTabBase x hp ptr : ℤ))
    (by simp [Expr.Safe,Expr.val,Op.eval,hl1,hl2,hl3,hl4,hl5,hl6,hl7,hl8,abs_le,hcb,hmb]
        constructorm* _ ∧ _ <;> omega)
    (by decide) (by simp [Expr.val,Op.eval,hl1,hl2,hl3,hl4,hl5,hl6,hl7,hl8,htb,hcb,hmb])
  set l9 := Function.update l8 21 (pcTabBase x hp ptr : ℤ) with hl9
  clear_value l9
  have e10 := pc_regset (lim := lim) (P := P) (d := d) (x := 22) (live := r6) (loc := l9)
    (mem := mem) (e := v 21 +' (v 16 *' v 18)) (val := (pcScrBase x hp ptr : ℤ))
    (by simp [Expr.Safe,Expr.val,Op.eval,hl1,hl2,hl3,hl4,hl5,hl6,hl7,hl8,hl9,abs_le,htb,hcb,hmb]
        constructorm* _ ∧ _ <;> omega)
    (by decide)
    (by simp [Expr.val,Op.eval,hl1,hl2,hl3,hl4,hl5,hl6,hl7,hl8,hl9,hsb,htb,hcb,hmb])
  refine ⟨_,_,r6,?_,.seq e1 (.seq e2 (.seq e3 (.seq e4 (.seq e5 (.seq e6 (.seq e7 (.seq e8
    (.seq e9 e10)))))))),?_⟩
  · -- time
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]
      at ht1 ht2 ht4 ht5 ht6 ⊢
    have hpn : parN (foldedScratchOracleTask.pars x) = x.n := rfl
    simp only [cheapTime,hpn]
    rw [← hLg]
    have hW : pcLayoutC*(x.n^2*Lg^2+1) = 4194304*(x.n^2*Lg^2)+4194304 := by
      simp only [pcLayoutC]; ring
    rw [hW]
    have hcl : Nat.clog 4 (x.s*x.p) = M := rfl
    rw [hcl] at ht1
    have hML : M ≤ Lg := by omega
    have hn2 : 1 ≤ x.n^2 := Nat.one_le_pow _ _ hn
    have hLL : Lg ≤ Lg^2 := Nat.le_self_pow (by norm_num) Lg
    have hX : M*(20*2^T+80) ≤ Lg*(20*(65536*x.n^2)+80) := Nat.mul_le_mul hML (by omega)
    have hLg1 : 1 ≤ Lg := by omega
    have hY1 : x.n^2*Lg ≤ x.n^2*Lg^2 := Nat.mul_le_mul_left _ hLL
    have hY2 : Lg ≤ x.n^2*Lg := Nat.le_mul_of_pos_left _ hn2
    have hY : Lg*(20*(65536*x.n^2)+80) ≤ 1310800*(x.n^2*Lg^2) := by linarith only [hY1,hY2]
    have hZ : Lg ≤ x.n^2*Lg^2 := hY2.trans hY1
    omega
  · refine ⟨fun i hi => ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · simp only [hl9,hl8,hl7,hl6,hl5,hl4,hl3,hl2,hl1,Function.update_apply]
      simp only [show i ≠ 22 by omega,show i ≠ 21 by omega,show i ≠ 20 by omega,
        show i ≠ 19 by omega,show i ≠ 18 by omega,show i ≠ 17 by omega,show i ≠ 16 by omega,
        show i ≠ 15 by omega,show i ≠ 14 by omega,show i ≠ 13 by omega,ite_false]
    all_goals simp only [hl9,hl8,hl7,hl6,hl5,hl4,hl3,hl2,hl1,Function.update_apply]
    all_goals norm_num [hOut,hcap,hA]
    all_goals first | rfl | (push_cast [hMT]; ring)

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Small procedures of the catalog phase

* `pcStripBody`: `[n,src,dst]`, stores `mem[src+i]-1` at `dst+i` for `i < n`.
* `pcCtxBody`: writes the tester context of the concrete catalog scan.
-/

namespace APSPResearch
namespace Frontier

open Light

/-! ## Strip -/

def pcStripBody : Stmt :=
  .for 3 (v 0) (.store (v 2 +' v 3) (M (v 1 +' v 3) -' k 1)) ;;
  .set 0 (k 0)

theorem pcStrip_meets {lim : Limits} {P : Program} {d entry n src dst : ℕ} {μ : ℕ → ℤ}
    (tag : ℕ → ℤ) (hEntry : P[entry]? = some pcStripBody)
    (hTag : ∀ i < n, μ (src+i) = tag i ∧ 0 < tag i ∧ tag i ≤ lim.word)
    (hSrcFit : src+n ≤ lim.space) (hDstFit : dst+n ≤ lim.space)
    (hApart : Apart dst n src n)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word) :
    Meets lim P entry d [n,src,dst] μ (45*n+20)
      (fun _ out => (∀ i < n, out (dst+i) = tag i-1) ∧ SameOutside μ out dst n) := by
  apply Meets.of_body hEntry
  let value (i : ℕ) : ℤ := tag i-1
  let inv (j : ℕ) (mem : ℕ → ℤ) := mem = wrote μ dst value j
  have hn : (n : ℤ) ≤ lim.word := by omega
  unfold pcStripBody
  refine Ends.next (45*n+10)
    (Ends.forScratch [] inv n 32 wrote_zero.symm ?_ ?_ ?_
      (by simp) (by simp) hn ?_) ?_
  · intro j loc mem hj hm
    unfold inv at hm
    subst mem
    obtain ⟨hValue,hPos,hBound⟩ := hTag j hj
    have hValue' : wrote μ dst value j (src+j) = tag j :=
      (wrote_rest (by unfold Apart at hApart; unfold Outside; omega)).trans hValue
    have hValueInt : wrote μ dst value j ((src : ℤ)+(j : ℤ)).toNat = tag j := by
      rw [← Nat.cast_add,Int.toNat_natCast,hValue']
    refine Ends.storeTo (dst+j) (value j) ?_ ?_ (by light_time)
    · exact wrote_succ (μ := μ) (dst := dst) (f := value) (j := j)
    · light_side [hValue',hValueInt,value,Nat.cast_add]
  · intro loc mem h
    unfold inv at h
    subst mem
    exact Ends.setTo 0 ⟨fun _ hi => wrote_done (μ := μ) (f := value) hi,
      fun _ hi => wrote_rest (μ := μ) (f := value) hi⟩ (by light_side) (by light_time)
  · intros
    light_side
  · simp only [Expr.cost]
    omega
  · light_time

theorem pcStrip_initialized {lim : Limits} {P : Program} {d t n src dst : ℕ}
    {μ : ℕ → ℤ} {out : State} {ready : Set ℤ}
    (h : Exec lim P d pcStripBody ⟨frame [n,src,dst],μ⟩ out t)
    (hSrc : oracleLightDenseSpan ready src n) :
    ∃ final, OracleNativeInitializedExec lim P d pcStripBody ⟨frame [n,src,dst],μ⟩ out t
      ready final ∧ oracleLightDenseSpan final dst n := by
  unfold pcStripBody at h ⊢
  cases h with | seq hFor hRet =>
  cases hRet with | set hr =>
  obtain ⟨final,hTrack,hWrite⟩ := oracleTrackedStoreFor_initialized (by decide)
    (fun i => ({(dst : ℤ)+i} : Set ℤ)) hFor (ready := ready) (by
      intro τ live hLoc hLive h0 hlt
      have h1 : τ.loc 1 = src := by rw [hLoc 1 (by decide)]; simp [frame]
      have h2 : τ.loc 2 = dst := by rw [hLoc 2 (by decide)]; simp [frame]
      have hlt' : τ.loc 3 < n := by simpa [frame] using hlt
      refine ⟨⟨trivial,trivial⟩,⟨⟨⟨trivial,trivial⟩,?_⟩,trivial⟩,?_⟩
      · simp only [Expr.val,Op.eval,h1]
        exact hLive (hSrc _ h0 hlt')
      · rw [Set.singleton_subset_iff]
        simp only [Expr.val,Op.eval,h2]
        exact Set.mem_insert _ _)
  refine ⟨final,.seq hTrack (.set hr trivial),?_⟩
  intro i hi hj
  exact hWrite i hi (by simpa [frame] using hj) (Set.mem_singleton _)

/-! ## The tester context -/

/-- ABI `[mat,M,W,k,S,ctx,dst,cursor,fr]`. Writes
`[mat, mat+M·W, k, fr, fr+W, S, fr+2W, fr+2W+W²+W]` at `ctx` and `cursor, dst` at `ctx+16`. -/
def pcCtxBody : Stmt :=
  .store (v 5) (v 0) ;;
  .store (v 5 +' k 1) (v 0 +' v 1 *' v 2) ;;
  .store (v 5 +' k 2) (v 3) ;;
  .store (v 5 +' k 3) (v 8) ;;
  .store (v 5 +' k 4) (v 8 +' v 2) ;;
  .store (v 5 +' k 5) (v 4) ;;
  .store (v 5 +' k 6) (v 8 +' v 2 +' v 2) ;;
  .store (v 5 +' k 7) (v 8 +' v 2 +' v 2 +' v 2 *' v 2 +' v 2) ;;
  .store (v 5 +' k 16) (v 7) ;;
  .store (v 5 +' k 17) (v 6) ;;
  .set 0 (k 0)

set_option maxHeartbeats 1000000 in
theorem pcCtx_meets {lim : Limits} {P : Program} {d entry mat m W k S ctx dst cursor fr : ℕ}
    {μ : ℕ → ℤ} (hEntry : P[entry]? = some pcCtxBody)
    (hCtx : ctx+18 ≤ lim.space) (hMat : mat+m*W ≤ lim.space) (_hS : S ≤ lim.space)
    (hFr : fr+W+W+W*W+W ≤ lim.space) (_hDst : dst ≤ lim.space) (_hCur : cursor ≤ lim.space)
    (_hK : k ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) :
    Meets lim P entry d [mat,m,W,k,S,ctx,dst,cursor,fr] μ 200
      (fun _ out => Seg out ctx [mat,mat+m*W,k,fr,fr+W,S,fr+W+W,fr+W+W+W*W+W] ∧
        out (ctx+16) = cursor ∧ out (ctx+17) = dst ∧
        ∀ z, z < ctx ∨ ctx+18 ≤ z → out z = μ z) := by
  have hmW : m*W ≤ lim.space := by omega
  have hWW : W*W ≤ lim.space := by omega
  have hc (i : ℕ) : ((ctx : ℤ)+i).toNat = ctx+i := by omega
  apply Meets.of_body hEntry
  unfold pcCtxBody
  light_store ctx (mat : ℤ)
  light_store (ctx+1) ((mat+m*W : ℕ) : ℤ) using Nat.cast_mul
  light_store (ctx+2) (k : ℤ)
  light_store (ctx+3) (fr : ℤ)
  light_store (ctx+4) ((fr+W : ℕ) : ℤ)
  light_store (ctx+5) (S : ℤ)
  light_store (ctx+6) ((fr+W+W : ℕ) : ℤ)
  light_store (ctx+7) ((fr+W+W+W*W+W : ℕ) : ℤ) using Nat.cast_mul
  light_store (ctx+16) (cursor : ℤ)
  light_store (ctx+17) (dst : ℤ)
  refine Ends.setTo 0 ⟨?_,?_,?_,?_⟩ (by light_side) (by light_time)
  · intro i hi
    simp only [List.length_cons,List.length_nil] at hi
    interval_cases i <;>
      simp (disch := omega) only [Nat.add_zero,Function.update_self,Function.update_of_ne,
        List.getElem_cons_zero,List.getElem_cons_succ]
    all_goals (push_cast; ring)
  · simp (disch := omega) only [Function.update_self,Function.update_of_ne]
  · simp (disch := omega) only [Function.update_self]
  · intro z hz
    simp (disch := omega) only [Function.update_of_ne]

theorem pcCtx_initialized {lim : Limits} {P : Program} {d t : ℕ} {σ σ' : State}
    (h : Exec lim P d pcCtxBody σ σ' t) (r : Set ℤ) :
    ∃ r', OracleNativeInitializedExec lim P d pcCtxBody σ σ' t r r' :=
  oracleNativeInitializedExec_of_noHeapReads (allowed := fun _ => false) h
    (by intro p body hp; simp at hp) (by decide) r

theorem pcPowers_initialized {lim : Limits} {P : Program} {d t : ℕ} {σ σ' : State}
    (h : Exec lim P d walshFrequencyPowersBody σ σ' t) (r : Set ℤ) :
    ∃ r', OracleNativeInitializedExec lim P d walshFrequencyPowersBody σ σ' t r r' :=
  oracleNativeInitializedExec_of_noHeapReads (allowed := fun _ => false) h
    (by intro p body hp; simp at hp) (by decide) r

/-! ## The phase's main procedure -/

/-- ABI `[mat,M,W,k,cap,cat,S,ctx,sites,dst,cursor,fr,len]`, with `W = M+k`, `cap = W.choose M`,
`ctx = S+W`, `sites = ctx+18`, `dst = sites+M`, `cursor = dst+cap`, `fr = cursor+1` and
`len = pcScanLen M k`. Fills `[S,S+len)`, writes the powers table at `S` and the tester context
at `ctx`, runs the concrete scan, stores the count at `cat` and the stripped masks after it. -/
def pcCatalogMainBody (pFill pPow pCtx pScan pStrip : ℕ) : Stmt :=
  .call pFill [v 6,v 12,k 0] 13 ;;
  .call pPow [v 6,v 2] 13 ;;
  .call pCtx [v 0,v 1,v 2,v 3,v 6,v 7,v 9,v 10,v 11] 13 ;;
  .call pScan [v 1,v 2,v 8,v 7,v 10] 13 ;;
  .store (v 5) (v 13) ;;
  .call pStrip [v 13,v 9,v 5 +' k 1] 14 ;;
  .set 0 (k 0)

/-- The argument list of the main procedure. -/
def pcCatalogMainArgs (mat m k cat S : ℕ) : List ℤ :=
  let n := m+k
  let cap := n.choose m
  [mat,m,n,k,cap,cat,S,S+n,S+n+18,S+n+18+m,S+n+18+m+cap,S+n+18+m+cap+1,
    n+18+m+cap+1+selectorGoodCandidateScratch n]

/-- Length of the filled scan region. -/
abbrev pcScanLen (m k : ℕ) : ℕ :=
  (m+k)+18+m+(m+k).choose m+1+selectorGoodCandidateScratch (m+k)

def pcCatalogMainTime (m k : ℕ) : ℕ :=
  selectorGoodCatalogConcreteTime m k+13*pcScanLen m k+45*(m+k).choose m+30*(m+k)+1000

theorem pcCatalogPrefix_mem {m k : ℕ} (M : APSP.PriceCertificate.BinaryLocatorMatrixPair m k)
    {z : ℤ} (hz : z ∈ selectorGoodCatalogPrefix (selectorGoodLocatorTag M) ((m+k).choose m)) :
    0 < z ∧ z ≤ ((2^(m+k) : ℕ) : ℤ) := by
  unfold selectorGoodCatalogPrefix at hz
  obtain ⟨hz,hpos⟩ := List.mem_filter.mp hz
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
  refine ⟨by simpa using hpos,?_⟩
  unfold selectorGoodLocatorTag
  split
  · rename_i hj'
    let s := selectorGoodLocatorRank m k ⟨j,hj'⟩
    have hBound : selectorPhysicalGoodMask s+1 ≤ 2^(m+k) :=
      (walshWordIndex (m+k) (fun i => decide (i ∈ s.val))).isLt
    dsimp only
    split
    · exact_mod_cast hBound
    · positivity
  · positivity

set_option maxHeartbeats 4000000 in
theorem pcCatalogMain_meets {lim : Limits} {P : Program}
    {d entry pFill pPow pCtx pScan pStrip mat m k cat S : ℕ} {μ : ℕ → ℤ}
    (Mx : APSP.PriceCertificate.BinaryLocatorMatrixPair m k)
    (hEntry : P[entry]? = some (pcCatalogMainBody pFill pPow pCtx pScan pStrip))
    (hFill : P[pFill]? = some fillBody) (hPowCode : P[pPow]? = some walshFrequencyPowersBody)
    (hCtxCode : P[pCtx]? = some pcCtxBody) (L : SelectorGoodCatalogScanLinks P pScan)
    (hStripCode : P[pStrip]? = some pcStripBody)
    (hDepth : d+12 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 17 ≤ lim.word)
    (hWord : ((2^(m+k) : ℕ) : ℤ) ≤ lim.word)
    (hMatCat : mat+(m+k)*(m+k) ≤ cat) (hCatS : cat+1+(m+k).choose m ≤ S)
    (hRoom : S+pcScanLen m k ≤ lim.space)
    (hA : ∀ i q, μ (mat+i.val*(m+k)+q.val) = ((Mx.1 i q).val : ℤ))
    (hB : ∀ i q, μ (mat+m*(m+k)+i.val*(m+k)+q.val) = ((Mx.2 i q).val : ℤ)) :
    let tags := selectorGoodCatalogPrefix (selectorGoodLocatorTag Mx) ((m+k).choose m)
    Meets lim P entry d (pcCatalogMainArgs mat m k cat S) μ
      (pcCatalogMainTime m k)
      (fun _ out => out cat = (tags.length : ℤ) ∧
        (∀ i (hi : i < tags.length), out (cat+1+i) = tags[i]-1) ∧
        ∀ z < cat, out z = μ z) := by
  intro tags
  set n := m+k with hn
  set cap := n.choose m with hcap
  set span := selectorGoodCandidateScratch n with hspan
  have hSpanEq : span = n*n+4*n := rfl
  have hmn : m*n ≤ n*n := Nat.mul_le_mul_right n (by omega)
  have hkn : k*n ≤ n*n := Nat.mul_le_mul_right n (by omega)
  have hmkn : m*n+k*n = n*n := by rw [← Nat.add_mul]
  have hN2 : n ≤ 2^n := (Nat.lt_two_pow_self).le
  have hCap2 : cap ≤ 2^n := by
    rw [hcap]; exact Nat.choose_le_two_pow n m
  have hTagsLen : tags.length ≤ cap := by
    rw [selectorGoodCatalogPrefix_length]
    exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
  let ctx := S+n
  let sites := ctx+18
  let dst := sites+m
  let cursor := dst+cap
  let fr := cursor+1
  let fin := fr+(n*n+4*n)
  have hFin : fin = S+pcScanLen m k := by
    simp only [fin,fr,cursor,dst,sites,ctx,pcScanLen]; rw [← hn,← hcap,← hspan,hSpanEq]; omega
  apply Meets.of_body hEntry
  unfold pcCatalogMainBody pcCatalogMainTime pcCatalogMainArgs
  have e1 : (m+k).choose m = cap := rfl
  have e2 : selectorGoodCandidateScratch (m+k) = n*n+4*n := rfl
  have e3 : pcScanLen m k = n+18+m+cap+1+(n*n+4*n) := rfl
  have hLenW : ((pcScanLen m k : ℕ) : ℤ) ≤ lim.word := by omega
  light_call (fill_meets (d := d+1) (μ := μ) (dst := S) (n := pcScanLen m k) (x := 0) hFill hSpace
    (by omega)) using fillTime with _ μ1 ⟨hZero,hFillFrame⟩
  have hPowFit : ((2^n : ℕ) : ℤ) ≤ lim.word := hWord
  light_call (walshFrequencyPowers_meets (d := d+1) (μ := μ1) (dst := S) (bits := n) hPowCode
    (by omega) hSpace hPowFit) with _ μ2 ⟨_,hPow2,hPowFrame⟩
  light_call (pcCtx_meets (d := d+1) (μ := μ2) (mat := mat) (m := m) (W := n) (k := k) (S := S)
    (ctx := ctx) (dst := dst) (cursor := cursor) (fr := fr) hCtxCode (by omega)
    (by nlinarith) (by omega) (by simp only [fr,cursor,dst,sites,ctx] at hFin ⊢; omega) (by omega)
    (by omega) (by omega) hSpace) with _ μ3 ⟨hSeg3,h16,h17,hCtxFrame⟩
  -- the memory before the scan
  have hKeep3 (z : ℕ) (hz : z < S) : μ3 z = μ z := by
    rw [hCtxFrame z (Or.inl (by omega)),hPowFrame z (Or.inl hz),hFillFrame z (Or.inl hz)]
  have hSrcIndex (rows : ℕ) (src : ℕ) (i : Fin rows) (q : Fin n) (hSrc : src+rows*n ≤ S) :
      src+i.val*n+q.val < S := by
    have hI := Nat.mul_le_mul_right n i.isLt
    rw [Nat.succ_mul] at hI
    have hQ := q.isLt
    omega
  have hA3 (i : Fin m) (q : Fin n) : μ3 (mat+i.val*n+q.val) = ((Mx.1 i q).val : ℤ) :=
    (hKeep3 _ (hSrcIndex m mat i q (by omega))).trans (hA i q)
  have hB3 (i : Fin k) (q : Fin n) : μ3 (mat+m*n+i.val*n+q.val) = ((Mx.2 i q).val : ℤ) :=
    (hKeep3 _ (hSrcIndex k (mat+m*n) i q (by omega))).trans (hB i q)
  have hPow3 (i : ℕ) (hi : i < n) : μ3 (S+i) = ((2^i : ℕ) : ℤ) :=
    (hCtxFrame _ (Or.inl (by omega))).trans (hPow2 i hi)
  have hScan := selectorGoodCatalogConcrete_meets (d := d+1) (μ := μ3) (srcLeft := mat)
    (srcRight := mat+m*n) (sites := sites) (powers := S) (ctx := ctx) Mx L (by omega) hSpace hSmall
    hWord (by change mat+m*n ≤ sites; omega) (by change mat+m*n+k*n ≤ sites; omega)
    (by omega) (by omega)
    (by change sites+m+cap+1+(n*n+4*n) ≤ lim.space; omega) hA3 hB3 hPow3 hSeg3 h16 h17
  light_call hScan using selectorGoodCatalogConcreteTime with _ μ4 ⟨rfl,hStream,hScanFrame⟩
  have hCard : (Finset.univ.filter (fun s : WalshBandBlock m k =>
      APSP.PriceCertificate.binaryLocatorGood Mx s)).card = tags.length :=
    (selectorGoodLocatorCatalog_card Mx).symm
  light_store cat ((tags.length : ℕ) : ℤ) using hCard
  have hTag (i : ℕ) (hi : i < tags.length) :
      Function.update μ4 cat ((tags.length : ℕ) : ℤ) (dst+i) = tags.getD i 0 ∧
        0 < tags.getD i 0 ∧ tags.getD i 0 ≤ lim.word := by
    rw [Function.update_of_ne (by omega),List.getD_eq_getElem _ _ hi]
    have hMem := pcCatalogPrefix_mem Mx (List.getElem_mem hi)
    exact ⟨hStream.2 i hi,hMem.1,hMem.2.trans hWord⟩
  light_call (pcStrip_meets (d := d+1) (n := tags.length) (src := dst) (dst := cat+1)
    (fun i => tags.getD i 0) hStripCode hTag (by omega) (by omega) (Or.inl (by omega)) hSpace
    (by omega)) using hCard with _ μ6 ⟨hStripVals,hStripFrame⟩
  refine Ends.setTo 0 ⟨?_,?_,?_⟩ (by light_side) (by light_time)
  · dsimp only
    rw [hStripFrame cat (Or.inl (by omega)),Function.update_self]
  · intro i hi
    dsimp only
    rw [hStripVals i hi,List.getD_eq_getElem _ _ hi]
  · intro z hz
    dsimp only
    rw [hStripFrame z (Or.inl (by omega)),Function.update_of_ne (by omega),
      hScanFrame z (by omega),hKeep3 z (by omega)]

/-! ## Initialization of the main procedure -/

theorem pcCall_post {lim : Limits} {P : Program} {d t p x T : ℕ} {args : List Expr}
    {vals : List ℤ} {σ out : State} {Q : ℤ → (ℕ → ℤ) → Prop}
    (hv : args.map (·.val σ) = vals) (hMeets : Meets lim P p (d+1) vals σ.mem T Q)
    (h : Exec lim P d (.call p args x) σ out t) : Q (out.loc x) out.mem :=
  oracleLightNativeCall_post (by rw [hv]; exact hMeets) h

theorem pcCall_init {lim : Limits} {P : Program} {d t p x : ℕ} {args : List Expr} {body : Stmt}
    {vals : List ℤ} {σ out : State} {live : Set ℤ} {R : Set ℤ → Prop}
    (hv : args.map (·.val σ) = vals) (hCode : P[p]? = some body)
    (hReads : ∀ e ∈ args, OracleNativeExpressionReads σ live e)
    (h : Exec lim P d (.call p args x) σ out t)
    (hBody : ∀ out' t', Exec lim P (d+1) body ⟨frame vals,σ.mem⟩ out' t' →
      ∃ r', OracleNativeInitializedExec lim P (d+1) body ⟨frame vals,σ.mem⟩ out' t' live r' ∧ R r') :
    ∃ r', OracleNativeInitializedExec lim P d (.call p args x) σ out t live r' ∧ R r' := by
  cases h with | call hSafe hC hD hRun =>
  rw [hCode,Option.some.injEq] at hC
  cases hC
  rw [hv] at hRun
  obtain ⟨r',hT,hR⟩ := hBody _ _ hRun
  exact ⟨r',.call hSafe hReads hCode hD (by rw [hv]; exact hT),hR⟩

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
`frontier_slabStage_done` discharges `frontier_slabStage`: the slab body
`slabBody` (plan, low, high, descriptor, return the descriptor) meets the corrected
stage predicate `StageWithInput` for the linked program `core ps lo hi ds`.
The two output slabs are assembled by `oracleLightPhysicalCollapsedSlabs_of_passes`
with `sourceGates := true`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate

noncomputable section

/-! ## Small transport lemmas -/

theorem denseSpan_mono {r r' : Set ℤ} {b l : ℤ} (h : oracleLightDenseSpan r b l) (hr : r ⊆ r') :
    oracleLightDenseSpan r' b l :=
  fun i h₀ h₁ => hr (h i h₀ h₁)

/-- A stored plan depends only on the cells of `[ptr,stop)`. -/
theorem PlanStored.transport {M k : ℕ} {plan : PhysicalFullFoldRunPlan M k ℕ} {mem mem' : ℕ → ℤ}
    {live live' : Set ℤ} {ptr stop : ℕ} (h : PlanStored plan mem live ptr stop)
    (hm : ∀ z, ptr ≤ z → z < stop → mem' z = mem z) (hl : live ⊆ live') :
    PlanStored plan mem' live' ptr stop := by
  obtain ⟨lp,rp,rc,rpt,hHead,hL,hR,hReg,hTrip,h₁,h₂,h₃,h₄,hSpan⟩ := h
  refine ⟨lp,rp,rc,rpt,?_,?_,?_,hReg,?_,h₁,h₂,h₃,h₄,denseSpan_mono hSpan hl⟩
  · intro i hi
    have hi' : i < 6 := by simpa using hi
    rw [hm _ (by omega) (by omega)]
    exact hHead i hi
  · intro i
    rw [hm _ (by omega) (by have := i.isLt; omega)]
    exact hL i
  · intro i
    rw [hm _ (by omega) (by have := i.isLt; omega)]
    exact hR i
  · intro r hr i hi
    have hi' : i < 3 := by simpa using hi
    have hr' : 3*r+3 ≤ 3*rc := by omega
    rw [hm _ (by omega) (by omega)]
    exact hTrip r hr i hi

/-- Input facts depend on the cells below the low slab and the power table. -/
theorem InputFacts.transport {x : OracleInst} {hp : 0 < x.p} {lim : Limits} {source mem mem' : ℕ → ℤ}
    {live live' : Set ℤ} {fr : ℕ} (h : InputFacts x hp lim source mem live fr)
    (hm : ∀ z, (z < loBase x fr ∨ (powersBase x hp fr ≤ z ∧ z < descBase x hp fr)) → mem' z = mem z)
    (hl : live ⊆ live') : InputFacts x hp lim source mem' live' fr where
  pre := h.pre
  guard := h.guard
  input_live := h.input_live.trans hl
  kept := fun z hz => (hm z (Or.inl hz)).trans (h.kept z hz)
  word := h.word
  space := h.space
  powers := by
    intro i hi
    have hi' : i < Nat.size x.s := by simpa using hi
    rw [hm _ (Or.inr ⟨by omega,by simp only [descBase]; omega⟩)]
    exact h.powers i hi
  powers_live := denseSpan_mono h.powers_live hl
  desc_live := denseSpan_mono h.desc_live hl
  hi_live := denseSpan_mono h.hi_live hl

theorem seg_transport {mem mem' : ℕ → ℤ} {a : ℕ} {l : List ℤ} (h : Seg mem a l)
    (hm : ∀ z, a ≤ z → z < a+l.length → mem' z = mem z) : Seg mem' a l := by
  intro i hi
  rw [hm _ (by omega) (by omega)]
  exact h i hi

theorem slabCell_lt (x : OracleInst) (hp : 0 < x.p) (q : Fin x.len) (r : Fin (runs x hp)) :
    q.val*runs x hp+r.val < slabWidth x hp := by
  calc
    _ < (q.val+1)*runs x hp := by rw [Nat.add_mul,Nat.one_mul]; exact Nat.add_lt_add_left r.isLt _
    _ ≤ slabWidth x hp := Nat.mul_le_mul_right _ q.isLt

/-- Installation from a code-prefix decomposition. -/
theorem installed_of_split {P Q : Program} (hPQ : ∀ (i : ℕ) (b : Stmt), Q[i]? = some b → P[i]? = some b)
    {A lib B : Program} (hQ : Q = A ++ lib ++ B) {base : ℕ} (hb : base = A.length) :
    Installed P base lib := by
  intro i hi
  subst hQ hb
  have hEq : (A ++ lib ++ B)[A.length+i]? = lib[i]? := by
    rw [List.append_assoc,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
      List.getElem?_append_left hi]
  rw [List.getElem?_eq_getElem hi] at hEq ⊢
  exact hPQ _ _ hEq

/-! ## Arguments of the stage calls -/

theorem slabArgs_map (σ : State) (L : List ℤ) (hL : L.length = 13)
    (hσ : ∀ i < 13, σ.loc i = frame L i) : slabArgs.map (·.val σ) = L := by
  apply List.ext_getElem
  · simp [slabArgs,hL]
  · intro i h₁ h₂
    have hi : i < 13 := by simpa [slabArgs] using h₁
    simp only [slabArgs,List.getElem_map,List.getElem_range]
    change σ.loc i = _
    rw [hσ i hi]
    simp [frame,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h₂]

theorem slabArgs13_map (σ : State) (L : List ℤ) (hL : L.length = 14)
    (hσ : ∀ i < 14, σ.loc i = frame L i) : (slabArgs ++ [v 13]).map (·.val σ) = L := by
  apply List.ext_getElem
  · simp [slabArgs,hL]
  · intro i h₁ h₂
    have hi : i < 14 := by simpa [slabArgs] using h₁
    have hv : (slabArgs ++ [v 13]) = (List.range 14).map v := rfl
    simp only [hv,List.getElem_map,List.getElem_range]
    change σ.loc i = _
    rw [hσ i hi]
    simp [frame,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h₂]

/-! ## The linked slab stage -/

theorem frame_append_lt (L : List ℤ) (a : ℤ) (i : ℕ) (hi : i < L.length) :
    frame (L ++ [a]) i = frame L i := by
  simp [frame,List.getD_eq_getElem?_getD,List.getElem?_append_left hi]

theorem frame_append_eq (L : List ℤ) (a : ℤ) : frame (L ++ [a]) L.length = a := by
  simp [frame,List.getD_eq_getElem?_getD]

theorem slabArgs13_eq : slabArgs ++ [v 13] = (List.range 14).map v := rfl

theorem slabArgs_safe (lim : Limits) (σ : State) : ∀ e ∈ slabArgs, e.Safe lim σ := by
  intro e he
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
  trivial

theorem slabArgs_reads (σ : State) (r : Set ℤ) : ∀ e ∈ slabArgs, OracleNativeExpressionReads σ r e := by
  intro e he
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
  trivial

theorem slabArgs13_safe (lim : Limits) (σ : State) : ∀ e ∈ slabArgs ++ [v 13], e.Safe lim σ := by
  rw [slabArgs13_eq]
  intro e he
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
  trivial

theorem slabArgs13_reads (σ : State) (r : Set ℤ) :
    ∀ e ∈ slabArgs ++ [v 13], OracleNativeExpressionReads σ r e := by
  rw [slabArgs13_eq]
  intro e he
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
  trivial

theorem slabArgVals_length (x : OracleInst) (hp : 0 < x.p) (fr : ℕ) : (slabArgVals x hp fr).length = 13 := rfl


/-- The slab stage in the skeleton's own vocabulary. -/
theorem slabStage_core (ps : PlanStage) (lo : LowStage ps) (hi : HighStage ps) (ds : DescStage)
    (P : Program) (hP : ∀ (i : ℕ) (b : Stmt), (core ps lo hi ds)[i]? = some b → P[i]? = some b)
    (lim : Limits) (d : ℕ) (x : OracleInst) (source : ℕ → ℤ) (fr : ℕ)
    (hPre : foldedScratchOracleTask.Pre x source fr)
    (hGuard : ((x.p ≤ x.n ∧ ¬ Even x.p) ∧ 1 < x.p) ∧ oracleLightPhysicalTrialFits 4 x.n x.s x.p)
    (hp : 0 < x.p) (hn : 0 < x.n) [NeZero x.p]
    (hNeed : (slabNeed ps lo hi ds (foldedScratchOracleTask.pars x)).Ok lim (freeBase x hp fr) (d+2))
    (hWord : (2*x.n : ℤ)^132 ≤ lim.word) (extra : ℕ)
    (mem : ℕ → ℤ) (live : Set ℤ) (hInputLive : Set.Ico 0 (fr : ℤ) ⊆ live)
    (hDescLive : oracleLightDenseSpan live (descBase x hp fr) 8)
    (hHigh0 : Seg mem (hiBase x hp fr) (List.replicate (slabWidth x hp) 0))
    (hHighLive : oracleLightDenseSpan live (hiBase x hp fr) (slabWidth x hp))
    (hPow : Seg mem (powersBase x hp fr) (powList 2 (Nat.size x.s)))
    (hPowLive : oracleLightDenseSpan live (powersBase x hp fr) (Nat.size x.s))
    (hKept : Kept source mem (loBase x fr)) :
    OracleLightPhysicalCollapsedProducesFrom x hp hn lim P (d+2) fr
      (slabTime ps lo hi ds (foldedScratchOracleTask.pars x)+extra+75)
      (slabBody (8+ps.entry) (8+(ps.lib 8).length+lo.entry)
        (8+(ps.lib 8).length+(lo.lib (8+(ps.lib 8).length)).length+hi.entry)
        (8+(ps.lib 8).length+(lo.lib (8+(ps.lib 8).length)).length+
          (hi.lib (8+(ps.lib 8).length+(lo.lib (8+(ps.lib 8).length)).length)).length+ds.entry))
      source live ℕ (slabArgVals x hp fr) mem := by
  -- layout
  set b₂ := 8+(ps.lib 8).length with hb₂
  set b₃ := b₂+(lo.lib b₂).length with hb₃
  set b₄ := b₃+(hi.lib b₃).length with hb₄
  set pars := foldedScratchOracleTask.pars x with hpars
  set L := slabArgVals x hp fr with hL
  set w := slabWidth x hp with hw
  set sb := slabBody (8+ps.entry) (b₂+lo.entry) (b₃+hi.entry) (b₄+ds.entry) with hsb
  have hCoreEq : core ps lo hi ds = fixedCore ++ [sb] ++ ps.lib 8 ++ lo.lib b₂ ++ hi.lib b₃ ++ ds.lib b₄ := by
    simp only [core,stageLib,List.append_assoc]; rfl
  have hInst₁ : Installed P 8 (ps.lib 8) :=
    installed_of_split hP (A := fixedCore ++ [sb]) (B := lo.lib b₂ ++ hi.lib b₃ ++ ds.lib b₄)
      (by rw [hCoreEq]; simp only [List.append_assoc]) rfl
  have hInst₂ : Installed P b₂ (lo.lib b₂) :=
    installed_of_split hP (A := fixedCore ++ [sb] ++ ps.lib 8) (B := hi.lib b₃ ++ ds.lib b₄)
      (by rw [hCoreEq]; simp only [List.append_assoc]) (by simp [hb₂,fixedCore]; omega)
  have hInst₃ : Installed P b₃ (hi.lib b₃) :=
    installed_of_split hP (A := fixedCore ++ [sb] ++ ps.lib 8 ++ lo.lib b₂) (B := ds.lib b₄)
      (by rw [hCoreEq]) (by simp [hb₃,hb₂,fixedCore]; omega)
  have hInst₄ : Installed P b₄ (ds.lib b₄) :=
    installed_of_split hP (A := fixedCore ++ [sb] ++ ps.lib 8 ++ lo.lib b₂ ++ hi.lib b₃) (B := [])
      (by rw [hCoreEq,List.append_nil]) (by simp [hb₄,hb₃,hb₂,fixedCore]; omega)
  -- arithmetic facts
  have hMid : 3*mid x hp ≤ Nat.log 2 x.n+1 := oracleLightPhysicalTrialFits_middle le_rfl hGuard.2
  have hsn : x.s ≤ x.n := hPre.2.2.1
  have hs : 0 < x.s := hPre.2.1
  have hSpace : (lim.space : ℤ) ≤ lim.word := hNeed.space
  have hDepth : d+2 < lim.depth := by
    have h := hNeed.depth
    simp only [slabNeed] at h
    omega
  have hCellsAll := hNeed.cells
  simp only [slabNeed] at hCellsAll
  have hParN : parN pars = x.n := rfl
  rw [hParN] at hCellsAll
  have hFreeEq : freeBase x hp fr = descBase x hp fr+8 := rfl
  have hDescEq : descBase x hp fr = powersBase x hp fr+Nat.size x.s := rfl
  have hPowEq : powersBase x hp fr = loBase x fr+2*w := rfl
  have hHiEq : hiBase x hp fr = loBase x fr+w := rfl
  have hLoEq : loBase x fr = fr+x.n^3 := rfl
  have hCells28 : fr+28*(x.n+1)^4 ≤ lim.space := by omega
  have hWordMax := hNeed.word
  simp only [slabNeed] at hWordMax
  have hD := hNeed.depth
  simp only [slabNeed] at hD
  -- input facts
  have hFacts : InputFacts x hp lim source mem live fr :=
    { pre := hPre, guard := hGuard, input_live := hInputLive, kept := hKept, word := hWord,
      space := hSpace, powers := hPow, powers_live := hPowLive, desc_live := hDescLive,
      hi_live := hHighLive }
  -- plan stage
  have hOk₁ : (ps.need pars).Ok lim (freeBase x hp fr) (d+3) :=
    hNeed.mono (by simp only [slabNeed]; omega) (by simp only [slabNeed]; omega)
      (by simp only [slabNeed]; omega)
  obtain ⟨body₁,hCode₁,out₁,t₁,live₁,plan,stop,ht₁,hRun₁,hStop,hFree,hStopLe,hStored,hGood,hFrame₁⟩ :=
    ps.spec 8 P hInst₁ lim (d+3) x hp hn source mem live fr hFacts hOk₁
  let σ₀ : State := ⟨frame L,mem⟩
  have e₁ := OracleNativeInitializedExec.call (lim := lim) (P := P) (d := d+2) (σ := σ₀) (x := 13)
    (args := slabArgs) (slabArgs_safe lim σ₀) (slabArgs_reads σ₀ live) hCode₁ hDepth
    (by rw [slabArgs_map σ₀ L (slabArgVals_length x hp fr) (fun _ _ => rfl)]; exact hRun₁)
  -- after the plan stage
  have hStopLe' : stop ≤ freeBase x hp fr+(ps.need pars).cells := hStopLe
  have hFacts₁ : InputFacts x hp lim source out₁.mem live₁ fr :=
    hFacts.transport (fun z hz => hFrame₁ z (by omega)) hRun₁.keeps
  have hHigh₁ : Seg out₁.mem (hiBase x hp fr) (List.replicate w 0) :=
    seg_transport hHigh0 (fun z _ hz => hFrame₁ z (by simp only [List.length_replicate] at hz; omega))
  have hOk₂ : (lo.need pars).Ok lim stop (d+3) :=
    hNeed.mono (by simp only [slabNeed]; omega) (by simp only [slabNeed]; omega)
      (by simp only [slabNeed]; omega)
  obtain ⟨body₂,hCode₂,out₂,t₂,live₂,ht₂,hRun₂,hFrame₂,hLoLive,hLowVals⟩ :=
    lo.spec b₂ P hInst₂ lim (d+3) x hp hn source out₁.mem live₁ fr plan stop
      ⟨hFacts₁,hStored,hGood,hFree⟩ hHigh₁ hOk₂
  let σ₁ : State := ⟨Function.update σ₀.loc 13 (out₁.loc 0),out₁.mem⟩
  have hσ₁ : ∀ i < 14, σ₁.loc i = frame (L ++ [(stop : ℤ)]) i := by
    intro i hi
    by_cases h13 : i = 13
    · subst h13
      simp only [σ₁,Function.update_self,hStop]
      exact (frame_append_eq L _).symm
    · rw [show σ₁.loc i = σ₀.loc i from Function.update_of_ne h13 _ _,
        frame_append_lt L _ i (by rw [slabArgVals_length]; omega)]
  have e₂ := OracleNativeInitializedExec.call (lim := lim) (P := P) (d := d+2) (σ := σ₁) (x := 14)
    (args := slabArgs ++ [v 13]) (slabArgs13_safe lim σ₁) (slabArgs13_reads σ₁ live₁) hCode₂ hDepth
    (by rw [slabArgs13_map σ₁ _ (by simp [L,slabArgVals_length]) hσ₁]; exact hRun₂)
  -- after the low stage
  have hFacts₂ : InputFacts x hp lim source out₂.mem live₂ fr :=
    hFacts₁.transport (fun z hz => hFrame₂ z (by omega) (by omega)) hRun₂.keeps
  have hStored₂ : PlanStored plan out₂.mem live₂ (freeBase x hp fr) stop :=
    hStored.transport (fun z h₁ h₂ => hFrame₂ z h₂ (by omega)) hRun₂.keeps
  have hHigh₂ : Seg out₂.mem (hiBase x hp fr) (List.replicate w 0) :=
    seg_transport hHigh₁ (fun z h₁ hz => hFrame₂ z (by simp only [List.length_replicate] at hz; omega)
      (by omega))
  have hOk₃ : (hi.need pars).Ok lim stop (d+3) :=
    hNeed.mono (by simp only [slabNeed]; omega) (by simp only [slabNeed]; omega)
      (by simp only [slabNeed]; omega)
  obtain ⟨body₃,hCode₃,out₃,t₃,live₃,ht₃,hRun₃,hFrame₃,hHighVals⟩ :=
    hi.spec b₃ P hInst₃ lim (d+3) x hp hn source out₂.mem live₂ fr plan stop
      ⟨hFacts₂,hStored₂,hGood,hFree⟩ hHigh₂ hOk₃
  let σ₂ : State := ⟨Function.update σ₁.loc 14 (out₂.loc 0),out₂.mem⟩
  have hσ₂ : ∀ i < 14, σ₂.loc i = frame (L ++ [(stop : ℤ)]) i := fun i hi =>
    (Function.update_of_ne (by omega) _ _).trans (hσ₁ i hi)
  have e₃ := OracleNativeInitializedExec.call (lim := lim) (P := P) (d := d+2) (σ := σ₂) (x := 14)
    (args := slabArgs ++ [v 13]) (slabArgs13_safe lim σ₂) (slabArgs13_reads σ₂ live₂) hCode₃ hDepth
    (by rw [slabArgs13_map σ₂ _ (by simp [L,slabArgVals_length]) hσ₂]; exact hRun₃)
  -- after the high stage
  have hFacts₃ : InputFacts x hp lim source out₃.mem live₃ fr :=
    hFacts₂.transport (fun z hz => hFrame₃ z (by omega) (by omega)) hRun₃.keeps
  have hOk₄ : (ds.need pars).Ok lim stop (d+3) :=
    hNeed.mono (by simp only [slabNeed]; omega) (by simp only [slabNeed]; omega)
      (by simp only [slabNeed]; omega)
  obtain ⟨body₄,hCode₄,out₄,t₄,live₄,ht₄,hRun₄,hDescSeg,hFrame₄⟩ :=
    ds.spec b₄ P hInst₄ lim (d+3) x hp hn source out₃.mem live₃ fr stop hFacts₃ hFree hOk₄
  let σ₃ : State := ⟨Function.update σ₂.loc 14 (out₃.loc 0),out₃.mem⟩
  have hσ₃ : ∀ i < 14, σ₃.loc i = frame (L ++ [(stop : ℤ)]) i := fun i hi =>
    (Function.update_of_ne (by omega) _ _).trans (hσ₂ i hi)
  have e₄ := OracleNativeInitializedExec.call (lim := lim) (P := P) (d := d+2) (σ := σ₃) (x := 14)
    (args := slabArgs ++ [v 13]) (slabArgs13_safe lim σ₃) (slabArgs13_reads σ₃ live₃) hCode₄ hDepth
    (by rw [slabArgs13_map σ₃ _ (by simp [L,slabArgVals_length]) hσ₃]; exact hRun₄)
  let σ₄ : State := ⟨Function.update σ₃.loc 14 (out₄.loc 0),out₄.mem⟩
  have hσ₄ : σ₄.loc 8 = (descBase x hp fr : ℤ) := by
    rw [show σ₄.loc 8 = σ₃.loc 8 from Function.update_of_ne (show (8:ℕ) ≠ 14 by decide) (out₄.loc 0) σ₃.loc,hσ₃ 8 (by omega),
      frame_append_lt L (stop : ℤ) 8 (by rw [slabArgVals_length]; omega)]
    rfl
  have e₅ : OracleNativeInitializedExec lim P (d+2) (.set 0 (v 8)) σ₄
      { σ₄ with loc := Function.update σ₄.loc 0 ((v 8).val σ₄) } ((v 8).cost+1) live₄ live₄ :=
    .set trivial trivial
  -- the two slabs
  have hFacts₄ : InputFacts x hp lim source out₄.mem live₄ fr :=
    hFacts₃.transport (fun z hz => hFrame₄ z (by omega) (Or.inl (by omega))) hRun₄.keeps
  have hLiveAll : live ⊆ live₄ :=
    hRun₁.keeps.trans (hRun₂.keeps.trans (hRun₃.keeps.trans hRun₄.keeps))
  have hLowKept : Kept source out₂.mem fr := fun z hz =>
    (hFrame₂ z (by omega) (Or.inl (by omega))).trans ((hFrame₁ z (by omega)).trans (hKept z (by omega)))
  have hHighKept : Kept out₂.mem out₄.mem (hiBase x hp fr) := fun z hz =>
    (hFrame₄ z (by omega) (Or.inl (by omega))).trans (hFrame₃ z (by omega) (Or.inl hz))
  have hHighVals₄ : ∀ (q : Fin x.len) (r : Fin (runs x hp)),
      out₄.mem (hiBase x hp fr+q.val*runs x hp+r.val) = highValue x hp hn source plan q r := by
    intro q r
    have hq := slabCell_lt x hp q r
    exact (hFrame₄ _ (by omega) (Or.inl (by omega))).trans (hHighVals q r)
  have hPB : powersBase x hp fr = hiBase x hp fr+w := by omega
  have hPow₄ : Seg out₄.mem (hiBase x hp fr+w) (powList 2 (Nat.size x.s)) := hPB ▸ hFacts₄.powers
  have hPowLive₄ : oracleLightDenseSpan live₄ ((hiBase x hp fr+w : ℕ) : ℤ) (Nat.size x.s) :=
    hPB ▸ hFacts₄.powers_live
  obtain ⟨slabs,hslo,hshi,hspw⟩ := oracleLightPhysicalCollapsedSlabs_of_passes x hp hn
    (lim := lim) (source := source) (lowMem := out₂.mem) (mem := out₄.mem) (fr := fr)
    (lowReady := live₂) (ready := live₄) (Region := ℕ) plan hMid ⟨hGood.1,hGood.2.1⟩
    hGood.2.2.2.1 hGood.2.2.2.2.1 hsn hCells28 hs hSpace hWord true hLowKept hHighKept
    (hRun₃.keeps.trans hRun₄.keeps) hLoLive hFacts₄.hi_live hPowLive₄ hPow₄ hLowVals hHighVals₄
  -- the run
  have hc₁ : (slabArgs.map Expr.cost).sum = 13 := by decide +kernel
  have hc₂ : ((slabArgs ++ [v 13]).map Expr.cost).sum = 14 := by decide +kernel
  have ht₁' : t₁ ≤ cheapTime ps.C pars := ht₁
  have ht₂' : t₂ ≤ lo.time pars := ht₂
  have ht₃' : t₃ ≤ hi.time pars := ht₃
  have ht₄' : t₄ ≤ cheapTime ds.C pars := ht₄
  refine ⟨{ σ₄ with loc := Function.update σ₄.loc 0 ((v 8).val σ₄) },_,descBase x hp fr,live₄,slabs,?_,.seq e₁ (.seq e₂ (.seq e₃ (.seq e₄ e₅))),?_,?_,?_,
    denseSpan_mono hDescLive hLiveAll⟩
  · rw [hc₁,hc₂]
    change _ ≤ lo.time pars+(cheapTime ps.C pars+hi.time pars+cheapTime ds.C pars+cheapTime 200 pars)+extra+75
    have : (v 8).cost = 1 := rfl
    omega
  · simp only [Function.update_self]
    exact hσ₄
  · omega
  · rw [hslo,hshi,hspw]
    convert hDescSeg using 2
    exact hPB.symm

theorem workspaceCore_get {core : Program} {e : OracleLightPhysicalWorkspaceEntries} {i : ℕ}
    {body : Stmt} (h : core[i]? = some body) (R : Program) :
    (oracleLightPhysicalWorkspaceProgram core e ++ R)[i]? = some body :=
  getElem?_append_of_eq_some (getElem?_append_of_eq_some (getElem?_append_of_eq_some h _) _) R

theorem frontier_slabStage_done : stub_pi% @frontier_slabStage.stmt := by
  intro ps lo hi ds R lim d x source fr hPre hGuard hp hn _ M dim free hNeed hWord mem live
    hInputLive _hDesc hDescLive hHigh0 hHighLive hPow hPowLive hKept
  have h := slabStage_core ps lo hi ds (oracleLightPhysicalWorkspaceProgram (core ps lo hi ds) entries ++ R)
    (fun _ _ h => workspaceCore_get h R)
    lim d x source fr hPre hGuard hp hn hNeed hWord (selectorPositivePowerTime dim) mem live hInputLive
    hDescLive hHigh0 hHighLive hPow hPowLive hKept
  convert h using 1
  simp only [slabArgVals,List.append_assoc,List.cons_append,List.nil_append]
  push_cast
  rfl

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-! # L2: a trivial host work record -/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate

/-! ## An inhabitant of `SelectorTileScheduledJob` (empty batch, 1×1×1 formula) -/

def l2TrivialFormula : ScaledIntegerSelectorFormula 1 1 1 1 where
  formula := ⟨fun _ _ => 1, fun _ _ => 1, fun _ _ => 1⟩
  scale := 1
  scale_pos := by norm_num
  coeff := by decide

def l2Arena : SelectorTileArena := ⟨100,1,1,1,1,0⟩

theorem l2Arena_fits : l2Arena.Fits 200 := by
  refine ⟨by norm_num,by decide,by decide,by decide,by decide,by decide,?_⟩
  decide

def l2Divisor : SelectorTileBatchReadDivisor 200 where
  table := 10
  divisor := 1
  bits := 0
  word := by norm_num
  divisorPos := by norm_num
  tableLower := le_rfl
  tableUpper := by norm_num
  bitsFit := by norm_num
  tableFit := by simp [wordDivisionTable]

theorem l2Divisor_protected (z : ℤ) (hz : 10 ≤ z) : l2Divisor.Protected z :=
  ⟨hz,by simp [l2Divisor]; omega⟩

def l2Batch : SelectorTileBatch l2Divisor where
  state := 65
  requests := 100
  results := 100
  count := 0
  source := fun _ => 0
  value := fun _ => 0
  stateLower := by norm_num
  stateFrame := fun z hz _ => l2Divisor_protected z (by omega)
  requestLower := by norm_num
  resultLower := by norm_num
  addressUpper := by norm_num
  requestFrame := fun j hj => absurd hj (by omega)
  resultFrame := fun j hj => absurd hj (by omega)
  sourceFrame := fun j hj => absurd hj (by omega)
  sourceOutsideState := fun j hj => absurd hj (by omega)
  sourceOutsideResults := fun j hj => absurd hj (by omega)
  sourceWord := fun j hj => absurd hj (by omega)
  valueBits := fun j hj => absurd hj (by omega)
  scaledWord := fun j hj => absurd hj (by omega)

theorem l2Batch_cell (z : ℤ) (h1 : 55 ≤ z) (h2 : z < 100) (h3 : z < 65 ∨ 77 ≤ z) :
    l2Batch.RuntimeCallerCell 100 z :=
  ⟨h1,h2,l2Divisor_protected z (by omega),h3,by simp [l2Batch]; omega,by simp [l2Batch]; omega⟩

def l2Scatter : SelectorTileRuntimeScatter l2Batch 100 81 (fun _ => 0) where
  desc := 81
  base := 0
  mailbox := l2Batch_cell 64 (by norm_num) (by norm_num) (by norm_num)
  descriptor := fun k hk => l2Batch_cell _ (by omega) (by omega) (by omega)
  idsProtected := fun k hk => absurd hk (by simp [l2Batch])
  targetProtected := fun k hk => absurd hk (by simp [l2Batch])
  apartIds := fun k hk => absurd hk (by simp [l2Batch])

def l2Job : SelectorTileScheduledJob 200 where
  p := l2Arena
  h := l2Arena_fits
  F := l2TrivialFormula
  d := l2Divisor
  b := l2Batch
  inputL := fun _ => selectorTraceReadMatrices (n := 0) (i := 1) (k := 1) (j := 1) 0 0 (Sum.inl (fun i => i.elim0))
  inputR := fun _ => selectorTraceReadMatrices (n := 0) (i := 1) (k := 1) (j := 1) 0 0 (Sum.inr (fun i => i.elim0))
  A := 0
  B := 0
  rows := fun _ i => i.elim0
  cols := fun _ i => i.elim0
  ids := 81
  offsets := 81
  tile := 0
  request := fun _ => 0
  offset := fun _ => 0
  state := rfl
  reqEnd := by simp [l2Batch, l2Arena]
  arenaLower := by simp [l2Arena]
  idsLower := le_rfl
  idsEnd := by simp [l2Batch]
  idsApart := by simp [l2Batch]
  offsetsAddr := fun j hj => absurd hj (by simp [l2Batch])
  gatherSource := fun j hj => absurd hj (by simp [l2Batch])
  scale := by simp [l2Divisor, l2Arena]
  source := fun j hj => absurd hj (by simp [l2Batch])
  value := fun j hj => absurd hj (by simp [l2Batch])
  packL := fun x => by congr 2; funext i; exact i.elim0
  packR := fun x => by congr 2; funext i; exact i.elim0
  scatter := l2Scatter
  scatterLower := le_rfl
  controls := fun z h1 h2 => l2Batch_cell z (by omega) (by change z < ((100 : ℕ) : ℤ); omega) (by omega)
  targetsApart := fun j hj => absurd hj (by simp [l2Batch])

theorem l2_tileJob_nonempty : ∃ w, Nonempty (SelectorTileScheduledJob w) := ⟨200,⟨l2Job⟩⟩

noncomputable section

/-- The base record, given any tile job to fill the (empty) quotient schedule. -/
theorem frontierL2_baseWork_of_job (hJob : ∃ w, Nonempty (SelectorTileScheduledJob w)) :
    WalshHostWorkBound PEmpty.{1} (fun _ => 0) (fun p => p ≠ 1) := by
  obtain ⟨w,⟨J⟩⟩ := hJob
  intro threshold inflation degree hT hI
  have hHost := walshHostTrialModulus_bounds threshold inflation degree hT hI (ε := 1/2)
    (by norm_num) (by norm_num)
  refine ⟨1,0,0,le_rfl,?_⟩
  filter_upwards [hHost,eventually_ge_atTop 1] with n hHost hn
  intro U hU hD s guard floor factors hLen hPool hRun
  obtain ⟨hlo,_,_⟩ := hHost U hU hD factors hLen hPool
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp1 : 0 < factors.prod := by
    have h1 : (1 : ℝ) ≤ (n : ℝ)^(fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds*
        (factors.length : ℝ)) :=
      Real.one_le_rpow hnR (by unfold fullFoldWitnessBlockExponent; positivity)
    have : (1 : ℝ) ≤ factors.prod := h1.trans hlo
    exact_mod_cast (show (0 : ℝ) < factors.prod by linarith)
  obtain ⟨_,_,hs1,_⟩ := fullFoldWitnessBlock_bounds hn
  let x : OracleInst :=
    { n := n, U := U, ab := 0, bc := 0, ac := 0, AB := [], BC := [], AC := [],
      s := fullFoldWitnessBlock n, p := factors.prod, cnt := 0 }
  let routing : WitnessSparseHighRoute := ⟨0,0,0,0,0,0,0,0,0,0,0⟩
  let low : WitnessLowRequests x hp1 PEmpty.{1} 1 :=
    { calls := ∅, index := fun _ => 0, threshold := fun _ => 1, len := fun _ _ => 0,
      route := fun j => j.elim, routeInjective := (by intro a; exact a.elim),
      thresholdPos := (by intro j; exact j.elim), thresholdHalf := (by intro j; exact j.elim),
      thresholdRate := (by intro j; exact j.elim),
      thresholdFits := (by intro j; exact j.elim), order := (by intro j; exact j.elim) }
  let quotients : WitnessHighQuotientSchedule routing :=
    ⟨w,0,0,0,fun _ => J,fun r => r.1.elim0,fun a _ _ => a.1.elim0,fun j hj => absurd hj (by omega)⟩
  refine ⟨⟨x,rfl,rfl,hs1,rfl,rfl,hp1,low,⟨0,0,0,∅,0,(by simp)⟩,routing,quotients,0,
    (Nat.zero_le _),∅,(by simp),?_,?_,fun _ => 0,?_⟩,Nat.zero_le _⟩
  · refine ⟨savedHighSparseReadBudget_nonneg,Nat.zero_le _,le_rfl,le_rfl,Nat.zero_le _,?_⟩
    simp [routing]
  · refine ⟨Nat.zero_le _,?_⟩
    simp [quotients]
  · intro term _ _ _
    simp

theorem frontierL2_baseWork_done : stub_pi% @frontierL2_baseWork.stmt :=
  frontierL2_baseWork_of_job l2_tileJob_nonempty

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-! # L2: the low envelope is paid by the sparse-read slot

The read slot (term 5) has the exponent `3-b+(b+phase)·reads`, and
`ψ < 0.40305403727569 ≤ reads` (`savedFullFoldLowEntropy_upper`). The envelope is
`n^{3-b}·#channels·polylog ≤ n^{3-b+(b+phase+ε)ψ+δ}`. -/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate

noncomputable section

theorem four_pow_clog_le (m : ℕ) (hm : 1 ≤ m) : 4^(Nat.clog 4 m) ≤ 4*m := by
  rcases Nat.lt_or_ge 1 m with h | h
  · have h1 := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 4) h
    have h2 : 1 ≤ Nat.clog 4 m := Nat.clog_pos (by norm_num) h
    have : 4^(Nat.clog 4 m) = 4*4^(Nat.clog 4 m).pred := by
      rw [← pow_succ']; congr 1; exact (Nat.succ_pred_eq_of_pos h2).symm
    omega
  · have : m = 1 := by omega
    subst this
    simp

theorem lowEntropy_le_readBudget :
    binomialEntropy 1 (8024845640000000/10^17) ≤ savedHighSparseReadBudget := by
  have h := savedFullFoldLowEntropy_upper
  have h2 : (40305403727569/10^14 : ℝ) ≤ savedHighSparseReadBudget := by
    norm_num [savedHighSparseReadBudget, PriceTreeReplay.replayBudgets, savedBudgetDecrease]
  have h3 : ((8024845640000000/10^17 : ℚ) : ℝ) = (8024845640000000/10^17 : ℝ) := by norm_num
  rw [h3] at h
  linarith

theorem lowEntropy_nonneg : 0 ≤ binomialEntropy 1 (8024845640000000/10^17) := by
  unfold binomialEntropy
  simp only [div_one, one_mul]
  apply div_nonneg _ (Real.log_nonneg (by norm_num))
  have he := Real.binEntropy_nonneg (p := (8024845640000000/10^17 : ℝ)) (by norm_num) (by norm_num)
  simpa only [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog,
    neg_mul, sub_eq_add_neg] using he

theorem lowEntropy_le_one : binomialEntropy 1 (8024845640000000/10^17) ≤ 1 := by
  unfold binomialEntropy
  simp only [div_one, one_mul]
  apply (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).2
  simpa only [one_mul, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog,
    neg_mul, sub_eq_add_neg] using (Real.binEntropy_le_log_two (p := (8024845640000000/10^17 : ℝ)))

/-- Channel count by the binary entropy rate. -/
theorem lowChannelCount_le (M : ℕ) :
    (lowChannelCount M : ℝ) ≤ (selectorLowFullFoldCutoff M : ℝ)*
      ((2 : ℝ)^(2*M))^(binomialEntropy 1 (8024845640000000/10^17)) := by
  have hcard := lowRunChannels_card M (selectorLowFullFoldCutoff M)
  unfold lowChannelCount
  rw [← hcard]
  apply selectorLowChannels_le_entropyRate M _ _ (by unfold selectorLowFullFoldCutoff; omega)
  · unfold selectorLowFullFoldCutoff
    have : 2*M*8024845640000000/10^17 ≤ M := Nat.div_le_of_le_mul (by omega)
    omega
  · norm_num
  · have hw : selectorLowFullFoldCutoff M-1 = 2*M*8024845640000000/10^17 := by
      unfold selectorLowFullFoldCutoff; omega
    rw [hw]
    rcases Nat.eq_zero_or_pos M with h | h
    · subst h; norm_num
    · have h1 : ((2*M*8024845640000000/10^17 : ℕ) : ℝ) ≤ ((2*M*8024845640000000 : ℕ) : ℝ)/((10^17 : ℕ) : ℝ) :=
        Nat.cast_div_le
      have h2 : (0 : ℝ) < ((2*M : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2*M)
      rw [div_le_iff₀ h2]
      refine h1.trans (le_of_eq ?_)
      push_cast
      ring

/-- `Nat.log 2 n+1` against a small power. -/
theorem natLog_succ_le_rpow {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ((Nat.log 2 n : ℕ) : ℝ)+1 ≤ (2/ε+1)*(n : ℝ)^ε := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm : ((Nat.log 2 n : ℕ) : ℝ) ≤ 2*Real.log n := by
    have h1 : ((Nat.log 2 n : ℕ) : ℝ)*Real.log 2 ≤ Real.log n := by
      rw [← Real.log_pow]
      apply Real.log_le_log (by positivity)
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have h2 : (1 : ℝ)/2 ≤ Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    have h3 : (0 : ℝ) ≤ Nat.log 2 n := by positivity
    nlinarith
  have hl := Real.log_le_rpow_div hn0.le hε
  have hone : (1 : ℝ) ≤ (n : ℝ)^ε := Real.one_le_rpow hnR hε.le
  have : 2*Real.log n ≤ (2/ε)*(n : ℝ)^ε := by
    calc 2*Real.log n ≤ 2*((n : ℝ)^ε/ε) := by linarith
      _ = _ := by ring
  nlinarith

set_option maxHeartbeats 1000000 in
theorem frontierL2_envelopeCharge_done : stub_pi% @frontierL2_envelopeCharge.stmt := by
  intro C threshold inflation degree hT hI
  let ψ := binomialEntropy 1 (8024845640000000/10^17 : ℝ)
  let b := fullFoldWitnessBlockExponent
  let ε : ℝ := 1/10^14
  let ε₁ : ℝ := (1/10^13)/((C : ℝ)+1)
  let A : ℝ := 2*(2/ε₁+1)
  let K : ℝ := (C : ℝ)*3*A^(C+1)*(8 : ℝ)^ψ
  have hψ0 : 0 ≤ ψ := lowEntropy_nonneg
  have hψ1 : ψ ≤ 1 := lowEntropy_le_one
  have hε₁ : 0 < ε₁ := by positivity
  have hA : 0 ≤ A := by positivity
  have hK : 0 ≤ K := by positivity
  have hHost := walshHostTrialModulus_bounds threshold inflation degree hT hI (ε := ε)
    (by norm_num [ε]) (by norm_num [ε])
  refine ⟨K,hK,?_⟩
  filter_upwards [hHost,eventually_ge_atTop 1] with n hHost hn
  intro U hU hD s floor factors hLen hPool hRun phase
  obtain ⟨hlo,hhi,hpn⟩ := hHost U hU hD factors hLen hPool
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hphase : 0 ≤ phase := by
    change 0 ≤ fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds*(factors.length : ℝ)
    unfold fullFoldWitnessBlockExponent; positivity
  have hb : 0 ≤ b := by unfold b fullFoldWitnessBlockExponent; positivity
  obtain ⟨_,hsHi,hs1,hsn⟩ := fullFoldWitnessBlock_bounds hn
  have hp1 : 1 ≤ factors.prod := by
    have h1 : (1 : ℝ) ≤ (n : ℝ)^phase := Real.one_le_rpow hnR hphase
    exact_mod_cast h1.trans hlo
  let ℓ := Nat.log 2 n
  let M := Nat.clog 4 (s*factors.prod)
  have hsp : 1 ≤ s*factors.prod := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hM4 : 4^M ≤ 4*(s*factors.prod) := four_pow_clog_le _ hsp
  have hMl : M ≤ ℓ+1 := by
    have h1 : n < 2^(ℓ+1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have h2 : n*n < 4^(ℓ+1) := by
      calc n*n < 2^(ℓ+1)*2^(ℓ+1) := Nat.mul_lt_mul'' h1 h1
        _ = 4^(ℓ+1) := by rw [← mul_pow]; norm_num
    have h3 : 4^M < 4^(ℓ+2) := by
      calc 4^M ≤ 4*(s*factors.prod) := hM4
        _ ≤ 4*(n*n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hsn hpn)
        _ < 4*4^(ℓ+1) := by omega
        _ = 4^(ℓ+2) := by ring
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 4)).mp h3
    omega
  -- the three factors
  have hR : ((((n+s-1)/s*(n*n)+1 : ℕ)) : ℝ) ≤ 3*(n : ℝ)^(3-b) := by
    have h := selectorWitnessBlockMajorRequests_le hn
    have he : (n+s-1)/s*(n*n) = walshNativeBlockCount n (fullFoldWitnessBlock n)*n*n := by
      unfold walshNativeBlockCount; ring
    have h1 : (1 : ℝ) ≤ (n : ℝ)^(3-b) := Real.one_le_rpow hnR (by unfold b fullFoldWitnessBlockExponent; norm_num)
    rw [Nat.cast_add,he,Nat.cast_one]
    linarith
  have hL : (((ℓ+M+1 : ℕ)) : ℝ) ≤ A*(n : ℝ)^ε₁ := by
    have h := natLog_succ_le_rpow hn hε₁
    have h2 : (((ℓ+M+1 : ℕ)) : ℝ) ≤ 2*(((ℓ : ℕ) : ℝ)+1) := by
      have : ℓ+M+1 ≤ 2*(ℓ+1) := by omega
      exact_mod_cast this
    calc _ ≤ 2*(((ℓ : ℕ) : ℝ)+1) := h2
      _ ≤ 2*((2/ε₁+1)*(n : ℝ)^ε₁) := by gcongr
      _ = _ := by ring
  have hVol : ((2 : ℝ)^(2*M))^ψ ≤ (8 : ℝ)^ψ*(n : ℝ)^((b+phase+ε)*ψ) := by
    have h1 : (2 : ℝ)^(2*M) ≤ 8*(n : ℝ)^(b+phase+ε) := by
      have e1 : (2 : ℝ)^(2*M) = ((4^M : ℕ) : ℝ) := by push_cast; rw [pow_mul]; norm_num
      have h4 : ((4^M : ℕ) : ℝ) ≤ 4*((s : ℝ)*(factors.prod : ℝ)) := by exact_mod_cast hM4
      rw [e1]
      calc _ ≤ 4*((s : ℝ)*(factors.prod : ℝ)) := h4
        _ ≤ 4*((2*(n : ℝ)^b)*(n : ℝ)^(phase+ε)) := by gcongr
        _ = 8*(n : ℝ)^(b+phase+ε) := by
          rw [Real.rpow_add hn0 phase,Real.rpow_add hn0 (b+phase),Real.rpow_add hn0 b]; ring
    calc ((2 : ℝ)^(2*M))^ψ ≤ (8*(n : ℝ)^(b+phase+ε))^ψ := Real.rpow_le_rpow (by positivity) h1 hψ0
      _ = _ := by rw [Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_mul hn0.le]
  have hChan : (lowChannelCount M : ℝ) ≤ (((ℓ+M+1 : ℕ)) : ℝ)*((8 : ℝ)^ψ*(n : ℝ)^((b+phase+ε)*ψ)) := by
    have h := lowChannelCount_le M
    have hw : (selectorLowFullFoldCutoff M : ℝ) ≤ (((ℓ+M+1 : ℕ)) : ℝ) := by
      have : selectorLowFullFoldCutoff M ≤ M+1 := by
        unfold selectorLowFullFoldCutoff
        have : 2*M*8024845640000000/10^17 ≤ M := Nat.div_le_of_le_mul (by omega)
        omega
      exact_mod_cast (show selectorLowFullFoldCutoff M ≤ ℓ+M+1 by omega)
    calc _ ≤ _ := h
      _ ≤ _ := by gcongr
  -- assemble
  let X := 3-b+(b+phase+ε)*ψ+ε₁*((C : ℝ)+1)
  have hEnv : (lowEnvelope C [n,U,s,factors.prod] : ℝ) ≤ K*(n : ℝ)^X := by
    have e : lowEnvelope C [n,U,s,factors.prod] =
        C*(((n+s-1)/s*(n*n)+1)*((ℓ+M+1)^C*lowChannelCount M)) := rfl
    rw [e,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow]
    have hLpow : ((((ℓ+M+1 : ℕ)) : ℝ))^C ≤ (A*(n : ℝ)^ε₁)^C := pow_le_pow_left₀ (by positivity) hL C
    calc (C : ℝ)*((((n+s-1)/s*(n*n)+1 : ℕ) : ℝ)*((((ℓ+M+1 : ℕ)) : ℝ)^C*(lowChannelCount M : ℝ))) ≤
        (C : ℝ)*((3*(n : ℝ)^(3-b))*((A*(n : ℝ)^ε₁)^C*((A*(n : ℝ)^ε₁)*((8 : ℝ)^ψ*(n : ℝ)^((b+phase+ε)*ψ))))) := by
          gcongr
          exact hChan.trans (by gcongr)
      _ = K*(n : ℝ)^X := by
          have e2 : (n : ℝ)^X = (n : ℝ)^(3-b)*(((n : ℝ)^ε₁)^(C+1)*(n : ℝ)^((b+phase+ε)*ψ)) := by
            rw [← Real.rpow_mul_natCast hn0.le,← Real.rpow_add hn0,← Real.rpow_add hn0]
            congr 1
            simp only [X]; push_cast; ring
          rw [e2]
          simp only [K]
          ring_nf
  have hExp : X ≤ savedHighSparsePerTrialReadExponent phase+1/(2*10^12) := by
    have h := savedHighSparseIncidenceExponent_le_read phase ψ (1/10^13) hphase
      lowEntropy_le_readBudget le_rfl
    have hε₁C : ε₁*((C : ℝ)+1) = 1/10^13 := by
      simp only [ε₁]; field_simp
    have hεψ : ε*ψ ≤ ε := by nlinarith [show (0 : ℝ) ≤ ε by norm_num [ε]]
    simp only [savedHighSparseIncidenceExponent] at h
    simp only [X,hε₁C]
    have : (b+phase+ε)*ψ = (fullFoldWitnessBlockExponent+phase)*ψ+ε*ψ := by simp only [b]; ring
    rw [this]
    norm_num [ε] at hεψ ⊢
    simp only [b] at *
    linarith
  have hStart : 0 ≤ K*(n : ℝ)^(savedHighProductPerTrialStartupExponent phase+1/(2*10^12)) := by
    positivity
  calc (lowEnvelope C [n,U,s,factors.prod] : ℝ) ≤ K*(n : ℝ)^X := hEnv
    _ ≤ K*(n : ℝ)^(savedHighSparsePerTrialReadExponent phase+1/(2*10^12)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hnR hExp) hK
    _ ≤ _ := by linarith

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-! # L2: the fixed low readout fits the low envelope -/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2

noncomputable section

theorem lowRunSite_card (M : ℕ) : Fintype.card (LowRunSite M) = 2*M := by
  simp [two_mul]

theorem selectorLowFullFoldCutoff_le (M : ℕ) : selectorLowFullFoldCutoff M ≤ M+1 := by
  unfold selectorLowFullFoldCutoff
  have : 2*M*8024845640000000/10^17 ≤ M := Nat.div_le_of_le_mul (by omega)
  omega

theorem lowChannelCount_pos (M : ℕ) : 1 ≤ lowChannelCount M := by
  unfold lowChannelCount selectorLowFullFoldCutoff
  rw [Finset.sum_range_succ']
  simp

theorem outer_le (M : ℕ) : ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊ ≤ 11*M+1 := by
  apply Nat.ceil_le.mpr
  push_cast
  have : (0 : ℝ) ≤ M := by positivity
  linarith

/-- The polynomial core: the readout clock in its atoms. -/
theorem lowReadoutTime_poly (M E sL sR u v L : ℕ) (hE : E ≤ 27*u*L)
    (hcp : selectorLowChannelCardPrefix (Fintype.card (LowRunSite M)) (sL*sR)
      (selectorLowFullFoldCutoff M) ≤ v*L^2)
    (hw : selectorLowFullFoldCutoff M ≤ L) (hS : Fintype.card (LowRunSite M) ≤ 2*L)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hL : 1 ≤ L) :
    lowReadoutTime M E sL sR+200 ≤ 1000000*(u*(v*L^6)) := by
  have hT : sL*sR ≤ selectorLowChannelCardPrefix (Fintype.card (LowRunSite M)) (sL*sR)
      (selectorLowFullFoldCutoff M) := by
    unfold selectorLowChannelCardPrefix
    have : 1 ≤ ∑ k ∈ Finset.range (selectorLowFullFoldCutoff M),
        (Fintype.card (LowRunSite M)).choose k := by
      unfold selectorLowFullFoldCutoff
      rw [Finset.sum_range_succ']
      simp
    exact Nat.le_mul_of_pos_left _ this
  have hrec : selectorLowEndpointRecordTime = 70 := by decide
  have hover : oracleLightLowWorkspaceReadoutOverhead = 150 := by decide
  unfold lowReadoutTime
  simp only [hrec,hover,selectorLowRaggedRestoreZeroTime,fillTime,selectorLowRaggedRestoreTime,
    selectorLowChannelCardinalityTime,selectorLowResidualWeightsTime,selectorLowMatchedScalarBatchTime,
    selectorLowMatchedScalarCopyTime,selectorLowAntiDiagonalDotTime]
  generalize selectorLowChannelCardPrefix (Fintype.card (LowRunSite M)) (sL*sR)
    (selectorLowFullFoldCutoff M) = cp at hcp hT ⊢
  generalize selectorLowFullFoldCutoff M = w at hw ⊢
  generalize Fintype.card (LowRunSite M) = S at hS ⊢
  calc _ ≤ 37+((13*(2*L*((27*u*L)*(v*L^2)))+6+((40*L+250)*((27*u*L)*(v*L^2))+85)+20)+
          ((L*(30*(2*L+1)^2+13*(v*L^2)+130)+25)+(L*(30*(2*L+1)^2+65)+25)+
            ((27*u*L)*(70+100)+20+((27*u*L)*((v*L^2)*(L*(48*L+25+75)+25+80)+25+160)+20)+90)+31)+
          22+150)+200 := by gcongr
    _ ≤ _ := by
      obtain ⟨u,rfl⟩ : ∃ u', u = u'+1 := ⟨u-1,by omega⟩
      obtain ⟨v,rfl⟩ : ∃ v', v = v'+1 := ⟨v-1,by omega⟩
      obtain ⟨L,rfl⟩ : ∃ L', L = L'+1 := ⟨L-1,by omega⟩
      ring_nf
      linarith [Nat.zero_le (L^0), Nat.zero_le (L^0*v), Nat.zero_le (L^0*u), Nat.zero_le (L^0*u*v), Nat.zero_le (L^1), Nat.zero_le (L^1*v), Nat.zero_le (L^1*u), Nat.zero_le (L^1*u*v), Nat.zero_le (L^2), Nat.zero_le (L^2*v), Nat.zero_le (L^2*u), Nat.zero_le (L^2*u*v), Nat.zero_le (L^3), Nat.zero_le (L^3*v), Nat.zero_le (L^3*u), Nat.zero_le (L^3*u*v), Nat.zero_le (L^4), Nat.zero_le (L^4*v), Nat.zero_le (L^4*u), Nat.zero_le (L^4*u*v), Nat.zero_le (L^5), Nat.zero_le (L^5*v), Nat.zero_le (L^5*u), Nat.zero_le (L^5*u*v), Nat.zero_le (L^6), Nat.zero_le (L^6*v), Nat.zero_le (L^6*u), Nat.zero_le (L^6*u*v)]

theorem frontierL2_readout_le_done : stub_pi% @frontierL2_readout_le.stmt := by
  intro pairC
  refine ⟨1000000*(pairC+1)+6,?_⟩
  intro x _ hp plan hGood
  let M := mid x hp
  let L := Nat.log 2 x.n+M+1
  let u := x.len+1
  let chan := lowChannelCount M
  let v := chan*(pairC+1)
  have hL : 1 ≤ L := by omega
  have hchan : 1 ≤ chan := lowChannelCount_pos M
  have hv : 1 ≤ v := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hT : plan.shiftsL.length*plan.shiftsR.length ≤ pairC*L^2 :=
    hGood.2.2.1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
  have hcp : selectorLowChannelCardPrefix (Fintype.card (LowRunSite M))
      (plan.shiftsL.length*plan.shiftsR.length) (selectorLowFullFoldCutoff M) ≤ v*L^2 := by
    unfold selectorLowChannelCardPrefix
    rw [lowRunSite_card]
    change chan*_ ≤ _
    calc chan*(plan.shiftsL.length*plan.shiftsR.length) ≤ chan*(pairC*L^2) :=
          Nat.mul_le_mul_left _ hT
      _ ≤ v*L^2 := by
          simp only [v]
          nlinarith [Nat.zero_le (chan*L^2)]
  have hw : selectorLowFullFoldCutoff M ≤ L := (selectorLowFullFoldCutoff_le M).trans (by omega)
  have hS : Fintype.card (LowRunSite M) ≤ 2*L := by rw [lowRunSite_card]; omega
  have hE : slabWidth x hp ≤ 27*u*L := by
    have ho := outer_le M
    have hruns : runs x hp ≤ 27*L := by
      change 2*(M+(⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M))+1 ≤ 27*L
      omega
    change x.len*runs x hp ≤ 27*u*L
    calc x.len*runs x hp ≤ u*(27*L) := Nat.mul_le_mul (by omega) hruns
      _ = 27*u*L := by ring
  have hpoly := lowReadoutTime_poly M (slabWidth x hp) plan.shiftsL.length plan.shiftsR.length
    u v L hE hcp hw hS (by omega) hv hL
  refine hpoly.trans ?_
  change 1000000*(u*(v*L^6)) ≤ (1000000*(pairC+1)+6)*(u*(L^(1000000*(pairC+1)+6)*chan))
  have hpow : L^6 ≤ L^(1000000*(pairC+1)+6) := Nat.pow_le_pow_right hL (by omega)
  calc 1000000*(u*(v*L^6)) = (1000000*(pairC+1))*(u*(L^6*chan)) := by simp only [v]; ring
    _ ≤ (1000000*(pairC+1)+6)*(u*(L^(1000000*(pairC+1)+6)*chan)) := by gcongr; omega

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-! # L2 assembled: only the bank program `frontierL2_bankProgram` remains open -/

namespace APSPResearch
namespace Frontier

theorem frontier_lowBank_of_bankProgram (hBank : stub_pi% @frontierL2_bankProgram.stmt) :
    stub_pi% @APSPResearch.Frontier.frontier_lowBank.stmt :=
  frontier_lowBank_of_parts frontierL2_baseWork_done frontierL2_envelopeCharge_done
    frontierL2_readout_le_done hBank


end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2-bank sub-skeleton (route C, as in H2): the ragged coefficient bank

Target: `frontierL2_bankProgram_done : type_of% @frontierL2_bankProgram`.

The bank procedure `l2bBody` makes three calls and then returns:

1. **prep** (`L2BPrep`, XL, native Light). It reads the stored plan and the source and writes,
   in scratch `≥ stop`:
   * the seven-word low header at `hdr`, the `lengths` array and a zeroed ragged region
     `[ragged,ragged+packed)`;
   * a two-word record `rec = [hdr,ragged]` above the ragged region;
   * at `rec+2`, the H2 virtual raw heap (`H2TileReady`). Its prepared tile jobs have
     staging contributions `target c`, and `target c` is the ragged cell `c`. The low tile
     identity is `selectorLowGroupedCroppedTile_coeff`: a padded tile product is a channel
     coefficient of the regionally cropped operand.
   It returns `rec`.
2. **run** (H2's C1 + C2): the Light raw interpreter runs the fixed 1083-instruction
   `selectorTileScheduledDispatch` (`h2Raw`) on that heap.
3. **back** (H2's C3): `h2ReadbackBody` adds the staging array into the zeroed ragged region.
4. It returns `hdr`.

Named parts:
* `frontierL2B_prep : Nonempty (L2BPrep ps)`: the native preparation, with its `charge`. XL.
  The owner should split it into:
  - B1: header, lengths and zeroed ragged region; the `LowBankReady` transfer clause
    (`l2b_ready_transfer` below states it as a lemma);
  - B2: the cropped channel roots, i.e. the `B` matrices: the source-gated operands
    `walshRegionalSourceGatedOperands` contracted on the inner sites (`lowRunChannelRoot`);
  - B3: the degree selectors, i.e. the `A` matrices `selectorLowGroupedDegreeSelector`, and
    the `SelectorCurveShape` (11/10,1,11) tile jobs;
  - B4: the charge, from `tiledSelectorScalarWork_log_le` and the regional caps
    (`lowRunRegionCroppedChannel_subwindow`, `lowRunSubwindowRegionalRare_card_le`).
* `frontierL2B_spec`: the glue (`l2bBody` meets `LowBankProgram.spec`), using H2's
  `frontierH2_C1_untilInitialized`, `frontierH2_C2_dispatchTrace`, `frontierH2_C2_jumps`,
  `frontierH2_C3_readback` and `frontierH2_C4_literals`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## The preparation contract -/

/-- (L2B) State after the preparation, which returned `rec`:
* `rec = [hdr,ragged]`, with the low header at `hdr ≥ stop` and the zeroed ragged region
  `[ragged,ragged+packed)` with `stop ≤ ragged` and `ragged+packed ≤ rec`;
* transfer: every memory that agrees below `rec` outside the ragged region and holds
  `target` in the ragged region is `LowBankReady` (for every larger initialized set);
* the H2 virtual raw heap at `rec+2`, whose staging contributions are `target`. -/
def L2BReady (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)
    (plan : Plan x hp) (lim : Limits) (mem : ℕ → ℤ) (live : Set ℤ)
    (stop rec wMax steps widthMax : ℕ) : Prop :=
  ∃ (hdr ragged lengths packed : ℕ) (target : ℕ → ℤ),
    stop ≤ hdr ∧ stop ≤ ragged ∧ ragged+packed ≤ rec ∧ packed ≤ widthMax ∧
    Seg mem rec [(hdr : ℤ),(ragged : ℤ)] ∧ oracleLightDenseSpan live rec 2 ∧
    (∀ c < packed, mem (ragged+c) = 0) ∧ oracleLightDenseSpan live ragged packed ∧
    (∀ (mem' : ℕ → ℤ) (live' : Set ℤ), live ⊆ live' →
      (∀ z < rec, (z < ragged ∨ ragged+packed ≤ z) → mem' z = mem z) →
      (∀ c < packed, mem' (ragged+c) = target c) →
      LowBankReady x hp hn source plan lim mem' live' hdr ragged lengths) ∧
    H2TileReady lim mem live (rec+2) (rec+2) wMax steps packed target

/-- (B) The native preparation. `charge` (B4) pays prep, the interpreter run (with its
`O(w)` per-step overhead) and the readback. -/
structure L2BPrep (ps : PlanStage) where
  lib : ℕ → Program
  entry : ℕ
  time : List ℕ → ℕ
  wMax : List ℕ → ℕ
  steps : List ℕ → ℕ
  widthMax : List ℕ → ℕ
  need : List ℕ → Need
  need_poly : PolyNeedN need
  charge : HighProductCharge (fun pars =>
    time pars+h2RunTime (wMax pars) (steps pars)+h2BackTime (widthMax pars)+200)
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source mem : ℕ → ℤ) (live : Set ℤ) (fr : ℕ) (plan : Plan x hp) (stop : ℕ),
    StageInput ps x hp lim source mem live fr plan stop →
    (need (foldedScratchOracleTask.pars x)).Ok lim stop d →
    ∃ body, P[base+entry]? = some body ∧
      ∃ (out : State) (t : ℕ) (live' : Set ℤ) (rec : ℕ),
        t ≤ time (foldedScratchOracleTask.pars x) ∧
        OracleNativeInitializedExec lim P d body
          ⟨frame (slabArgVals x hp fr ++ [(stop : ℤ)]),mem⟩ out t live live' ∧
        out.loc 0 = (rec : ℤ) ∧ (∀ z < stop, out.mem z = mem z) ∧
        L2BReady x hp hn source plan lim out.mem live' stop rec
          (wMax (foldedScratchOracleTask.pars x)) (steps (foldedScratchOracleTask.pars x))
          (widthMax (foldedScratchOracleTask.pars x))

set_option linter.unusedVariables false in
/-- (B, with B4 as its `charge`) The native preparation exists. -/
def frontierL2B_prep.stmt (ps : PlanStage) (_ : Nonempty (L2BPrep ps)) :
    Prop := True

/-! ## The bank procedure -/

def l2bBody (pPrep pRun pBack : ℕ) : Stmt :=
  .call pPrep (slabArgs ++ [v 13]) 14 ;;
  .call pRun [k 0,M (v 14 +' k 2),M (v 14 +' k 3),M (v 14 +' k 4),M (v 14 +' k 5),k 1083] 15 ;;
  .call pBack [M (v 14 +' k 1),M (v 14 +' k 6),M (v 14 +' k 7)] 15 ;;
  .set 0 (M (v 14))

/-- Library layout at `base`: bank body, interpreter loop, raw dispatch, the ten word
procedures (`h2Procs base`), the readback loop, then prep at `base+14`. -/
def l2bLib {ps : PlanStage} (prep : L2BPrep ps) (base : ℕ) : Program :=
  [l2bBody (base+14+prep.entry) (base+1) (base+13),
   oracleLightWordUntilBody (base+2),
   oracleLightWordDispatchBody (h2Procs base) h2Raw,
   oracleLightWordOneBody,
   oracleLightWordArithmeticBody (base+10) .add,
   oracleLightWordArithmeticBody (base+10) .sub,
   oracleLightWordArithmeticBody (base+10) .mul,
   oracleLightWordLoadBody,
   oracleLightWordStoreBody,
   oracleLightWordBranchBody,
   oracleLightWordWrapBody (base+11),
   Light.emodBody,
   oracleLightWordZeroBody,
   h2ReadbackBody] ++ prep.lib (base+14)

def l2bTime {ps : PlanStage} (prep : L2BPrep ps) (pars : List ℕ) : ℕ :=
  prep.time pars+h2RunTime (prep.wMax pars) (prep.steps pars)+h2BackTime (prep.widthMax pars)+100

def l2bNeed {ps : PlanStage} (prep : L2BPrep ps) (pars : List ℕ) : Need :=
  { word := (prep.need pars).word, cells := (prep.need pars).cells,
    depth := (prep.need pars).depth+6 }

theorem l2bLib_get {ps : PlanStage} {prep : L2BPrep ps} {P : Program} {base : ℕ}
    (h : Installed P base (l2bLib prep base)) (i : ℕ) (hi : i < 14) :
    P[base+i]? = (l2bLib prep base)[i]? :=
  h i (by simp [l2bLib]; omega)

theorem l2bLib_prep {ps : PlanStage} {prep : L2BPrep ps} {P : Program} {base : ℕ}
    (h : Installed P base (l2bLib prep base)) : Installed P (base+14) (prep.lib (base+14)) := by
  intro i hi
  have := h (14+i) (by simp [l2bLib]; omega)
  rw [← Nat.add_assoc] at this
  rw [this,l2bLib,List.getElem?_append_right (by simp)]
  simp

theorem l2b_linked {ps : PlanStage} {prep : L2BPrep ps} {P : Program} {base : ℕ}
    (h : Installed P base (l2bLib prep base)) : (h2Procs base).Linked P := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [h2Procs,l2bLib] using l2bLib_get h 3 (by omega)
  · intro op
    cases op
    · simpa [h2Procs,l2bLib] using l2bLib_get h 4 (by omega)
    · simpa [h2Procs,l2bLib] using l2bLib_get h 5 (by omega)
    · simpa [h2Procs,l2bLib] using l2bLib_get h 6 (by omega)
  · simpa [h2Procs,l2bLib] using l2bLib_get h 7 (by omega)
  · simpa [h2Procs,l2bLib] using l2bLib_get h 8 (by omega)
  · simpa [h2Procs,l2bLib] using l2bLib_get h 9 (by omega)
  · simpa [h2Procs,l2bLib] using l2bLib_get h 10 (by omega)
  · simpa [h2Procs,l2bLib] using l2bLib_get h 11 (by omega)
  · simpa [h2Procs,l2bLib] using l2bLib_get h 12 (by omega)

theorem l2bNeed_poly {ps : PlanStage} (prep : L2BPrep ps) : PolyNeedN (l2bNeed prep) := by
  obtain ⟨s,k,h⟩ := prep.need_poly
  refine ⟨s+3,k,fun pars => ?_⟩
  obtain ⟨hw,hc,hd⟩ := h pars
  have hm := polyBound_mono (s := s) (s' := s+3) (k := k) (k' := k) (by omega) le_rfl pars
  have h1 : 1 ≤ polyBound s k pars := by
    unfold polyBound
    exact Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (List.prod_pos (by simp)))
  have h8 : polyBound (s+3) k pars = 8*polyBound s k pars := by
    unfold polyBound; rw [pow_add]; ring
  refine ⟨hw.trans hm,hc.trans hm,?_⟩
  change (prep.need pars).depth+6 ≤ _
  omega

theorem l2b_charge {ps : PlanStage} (prep : L2BPrep ps) : HighProductCharge (l2bTime prep) :=
  prep.charge.mono (fun pars => by unfold l2bTime; omega)

/-! ## Glue -/





end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2-bank prep: sub-skeleton of `frontierL2B_prep`

## Levels (all glue proved)

1. `L2BPrep` (the target) ← `L2BCore` + `frontierL2P_charge`. The core fixes the clocks as in H2:
   `time = steps = h2Clock K N g`, `wMax = h2WMax W`, `widthMax = l2WidthMax ps.pairC`.
2. `L2BCore` ← `L2BBuilder`. The builder's postcondition `L2BBuilt` is Light-level. Glue:
   `L2BBuilt.ready`, which uses `frontierL2P_transfer` (B1) for the `LowBankReady` transfer
   clause, `frontierL2P_packed` (B1) for `packed ≤ widthMax`, and `L2BTiles.tileReady` (proved,
   the analogue of `H2Built.tileReady`) for the raw heap.

## Parts

* `frontierL2P_charge` (B4-ledger, S/M): the charge for every choice of `K W N g`. It follows from
  H2's `frontierH2_C6_charge_done` (one ordinal) and `frontierL2_envelopeCharge_done`.
* `frontierL2P_packed` (B1, S): the ragged size is at most `l2WidthMax pairC pars` for `PlanGood`.
* `frontierL2P_transfer` (B1, S/M): the layout facts `L2BLayout` plus ragged values
  `l2RaggedValue` give `LowBankReady`.
* `frontierL2P_crop` (B2, S): with disjoint covering regions and `Σ caps ≤ c` per axis, the regional
  crop is absorbed by `highWalshCrop`. With the v3 conjunct of `PlanRegional`, `c = M/2`.
* `frontierL2P_cyclicSplit` (B2, M): each channel polynomial of a regionally cropped
  `lowRunRawFactors` is the sum, over the `k` cyclic starts, of the restricted reads of the
  cyclic components of its channel root. Use `frontierL2P_crop`, `lowRunChannelRoot_contract`
  and `selectorLowCyclicCroppedChannel_read`. The physical factors
  (`physicalFullFoldRunFactors … (sourceGates := true)` = `selectorLowSourceGatedRegionalFoldFactors`)
  are an instance. Together with `selectorLowGroupedPaddedTile_coeff` (with
  `inside := (· ∈ selectorLowMixedCyclicSites …)`, `raw j := selectorLowCyclicComponent …`), each
  ragged value `l2RaggedValue c` is the sum of `k` tile values. This is the B3 coefficient identity.
* `frontierL2P_levelStartup` (B4-math, M): the generalized startup lemma, see below.
* `frontierL2P_build` (code, XL): the native builder, i.e. B1 + B2 + B3 code and the clock fit.

## B4 decision: one fixed window width, plus a per-level trade-off

All channel levels use the same window width `W = ⌊(36M+24)/25⌋ ≈ 1.44M`, so B3 has a single
`hWidth : W ≤ k` and one cyclic site family. At level `a = |channel|`, the chosen axis has used at
least `a/2` letters (`selectorLowCyclicChannelAxis_used`), so `remaining ≤ M/2-a/2` and the window
cap is `remaining·W/k`. Only at the top level does the inner dimension stay below `(4^M)^{1/5}`
(`selectorLowWindowBall_witness_le`, density 0.0461 ≤ 0.047). At lower levels the startup excess
`(4^M)^{1/2}·inner^{11/10}/2^W` is up to `2^{0.046M}`, but the level has fewer channels:
`C(2M,a)` against `lowChannelCount M ≈ 2^{0.806M}`. `frontierL2P_levelStartup` states this
trade-off for every level. Numerically (log₂ per M) the left side is at most 2.2331 at the top and
the right side is 2.2461, so a margin of 0.013M absorbs the polynomial factors.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## Fixed clocks and the charge (B4-ledger) -/

/-- Bound on the ragged size `2·Σ_j active j ≤ 2·endpoints·copies·width`, where
`copies = #channels·translations` and `translations ≤ pairC·(log₂ n+1)²`. -/
def l2WidthMax (pairC : ℕ) (pars : List ℕ) : ℕ :=
  2*(h2WidthMax pars*(lowChannelCount (h2Mid pars)*(pairC*(Nat.log 2 (parN pars)+1)^2)))*
    selectorLowFullFoldCutoff (h2Mid pars)

set_option linter.unusedVariables false in
/-- (P-charge, S/M) The bank charge for every choice of the core constants. -/
def frontierL2P_charge.stmt (pairC K W N : ℕ) (g : List ℕ → ℕ) (_ :
    HighProductCharge (fun pars => h2Clock K N g pars+h2RunTime (h2WMax W pars) (h2Clock K N g pars)+
      h2BackTime (l2WidthMax pairC pars)+200)) :
    Prop := True

/-! ## Level 1: the core (fixed clocks) -/

/-- `L2BPrep` with the clocks fixed as in H2 and without the `charge` field. -/
structure L2BCore (ps : PlanStage) where
  lib : ℕ → Program
  entry : ℕ
  K : ℕ
  W : ℕ
  N : ℕ
  g : List ℕ → ℕ
  need : List ℕ → Need
  need_poly : PolyNeedN need
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source mem : ℕ → ℤ) (live : Set ℤ) (fr : ℕ) (plan : Plan x hp) (stop : ℕ),
    StageInput ps x hp lim source mem live fr plan stop →
    (need (foldedScratchOracleTask.pars x)).Ok lim stop d →
    ∃ body, P[base+entry]? = some body ∧
      ∃ (out : State) (t : ℕ) (live' : Set ℤ) (rec : ℕ),
        t ≤ h2Clock K N g (foldedScratchOracleTask.pars x) ∧
        OracleNativeInitializedExec lim P d body
          ⟨frame (slabArgVals x hp fr ++ [(stop : ℤ)]),mem⟩ out t live live' ∧
        out.loc 0 = (rec : ℤ) ∧ (∀ z < stop, out.mem z = mem z) ∧
        L2BReady x hp hn source plan lim out.mem live' stop rec
          (h2WMax W (foldedScratchOracleTask.pars x)) (h2Clock K N g (foldedScratchOracleTask.pars x))
          (l2WidthMax ps.pairC (foldedScratchOracleTask.pars x))


/-! ## B1: the ragged bank layout and its values -/

section Bank

variable (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)
  (plan : Plan x hp)

/-- Number of copies `(channel,i,j)` (as in `LowBankReady`). -/
def l2Copies : ℕ :=
  selectorLowChannelCardPrefix (Fintype.card (LowRunSite (mid x hp)))
    (plan.shiftsL.length*plan.shiftsR.length) (selectorLowFullFoldCutoff (mid x hp))

/-- Number of ragged jobs `endpoints·copies`. -/
def l2Jobs : ℕ := slabWidth x hp*l2Copies x hp plan

/-- The graded copy rank of `LowBankReady`. -/
def l2Rank := selectorLowGradedCopyRank (mid x hp) (selectorLowFullFoldCutoff (mid x hp))
  plan.shiftsL.length plan.shiftsR.length

/-- Ragged length of job `j`: `width - |channel|` of its copy. -/
def l2Active (j : ℕ) : ℕ :=
  selectorLowFullFoldCutoff (mid x hp)-
    (if hi : j%l2Copies x hp plan < l2Copies x hp plan then
      ((l2Rank x hp plan).symm ⟨j%l2Copies x hp plan,hi⟩).1.val.card else 0)

/-- Size of the ragged region. -/
def l2Packed : ℕ := selectorLowRaggedPrefix (l2Active x hp plan) (l2Jobs x hp plan)

/-- The value `LowBankReady` asks at ragged slot `selectorLowRaggedTarget active j side i`: the
degree-`i` coefficient of the channel polynomial of endpoint `j/copies`, copy `j%copies`. -/
def l2Read (j : ℕ) (side : Bool) (i : ℕ) : ℤ :=
  if hj : j%l2Copies x hp plan < l2Copies x hp plan then
    if he : j/l2Copies x hp plan < slabWidth x hp then
      (lowRunChannelPolynomial side
        (if side then
          (oracleLightPhysicalLowEndpointFactors x hp hn source plan true ⟨j/l2Copies x hp plan,he⟩
            ((l2Rank x hp plan).symm ⟨j%l2Copies x hp plan,hj⟩).2.1
            ((l2Rank x hp plan).symm ⟨j%l2Copies x hp plan,hj⟩).2.2).right
        else
          (oracleLightPhysicalLowEndpointFactors x hp hn source plan true ⟨j/l2Copies x hp plan,he⟩
            ((l2Rank x hp plan).symm ⟨j%l2Copies x hp plan,hj⟩).2.1
            ((l2Rank x hp plan).symm ⟨j%l2Copies x hp plan,hj⟩).2.2).left)
        ((l2Rank x hp plan).symm ⟨j%l2Copies x hp plan,hj⟩).1.val).coeff i
    else 0
  else 0

/-- The ragged cell values: slot `c` holds `l2Read j side i` if `c` is the target of
`(j,side,i)` (unique by `selectorLowRaggedTarget_inj`), and `0` otherwise. These are the staging
targets of the tile jobs. -/
def l2RaggedValue (c : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (l2Jobs x hp plan), ∑ side : Bool, ∑ i ∈ Finset.range (l2Active x hp plan j),
    if selectorLowRaggedTarget (l2Active x hp plan) j side i = c then
      l2Read x hp hn source plan j side i else 0

/-- (B1) The layout facts that `prep` establishes: `LowBankReady` without its ragged values, plus
the header and lengths below `rec` and apart from the ragged region. -/
def L2BLayout (lim : Limits) (mem : ℕ → ℤ) (live : Set ℤ) (hdr ragged lengths rec : ℕ) : Prop :=
  let M := mid x hp
  let endpoints := slabWidth x hp
  let sites := Fintype.card (LowRunSite M)
  let width := selectorLowFullFoldCutoff M
  let translations := plan.shiftsL.length*plan.shiftsR.length
  let copies := l2Copies x hp plan
  let jobs := l2Jobs x hp plan
  let bankLen := endpoints*(copies*(2*width))
  let dense := hdr+7
  let pas := dense+bankLen+12*endpoints+copies+width
  let packed := l2Packed x hp plan
  ragged+packed ≤ lim.space ∧ lengths+jobs ≤ lim.space ∧ pas+sites+2 ≤ lim.space ∧
  Apart ragged packed dense bankLen ∧ Apart lengths jobs dense bankLen ∧
  Seg mem hdr (oracleLightLowWorkspaceHeader endpoints copies width sites translations ragged lengths) ∧
  oracleLightDenseSpan live hdr 7 ∧
  oracleLightDenseSpan live ragged packed ∧ oracleLightDenseSpan live lengths jobs ∧
  (∀ j < jobs, mem (lengths+j) = (l2Active x hp plan j : ℤ)) ∧
  hdr+7 ≤ rec ∧ lengths+jobs ≤ rec ∧ Apart ragged packed hdr 7 ∧ Apart ragged packed lengths jobs

end Bank

set_option linter.unusedVariables false in
/-- (P-packed, B1, S) The ragged size fits `l2WidthMax`: `active j ≤ width`,
`copies = lowChannelCount M·translations` and the pair bound of `PlanGood`. -/
def frontierL2P_packed.stmt (pairC : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (plan : Plan x hp)
    (hGood : PlanGood x hp plan pairC) (_ :
    l2Packed x hp plan ≤ l2WidthMax pairC (foldedScratchOracleTask.pars x)) :
    Prop := True

set_option linter.unusedVariables false in
/-- (P-transfer, B1, S/M) A memory with the layout facts that holds `l2RaggedValue` in the ragged
region and agrees below `rec` elsewhere is `LowBankReady`. Proof: the header and lengths are
outside the ragged region; `selectorLowRaggedTarget_lt_end` + `selectorLowRaggedPrefix_mono` put
each target below `packed`; `selectorLowRaggedTarget_inj` collapses `l2RaggedValue` to `l2Read`. -/
def frontierL2P_transfer.stmt {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {lim : Limits} {mem : ℕ → ℤ} {live : Set ℤ}
    {hdr ragged lengths rec : ℕ}
    (h : L2BLayout x hp plan lim mem live hdr ragged lengths rec) (_ :
    ∀ (mem' : ℕ → ℤ) (live' : Set ℤ), live ⊆ live' →
      (∀ z < rec, (z < ragged ∨ ragged+l2Packed x hp plan ≤ z) → mem' z = mem z) →
      (∀ c < l2Packed x hp plan, mem' (ragged+c) = l2RaggedValue x hp hn source plan c) →
      LowBankReady x hp hn source plan lim mem' live' hdr ragged lengths) :
    Prop := True

/-! ## Level 2: the Light-level postcondition -/

/-- Light-level form of `H2TileReady` with arbitrary width and targets: `H2Built` with the route
certificate replaced by the contribution sums. -/
def L2BTiles (lim : Limits) (mem : ℕ → ℤ) (live : Set ℤ) (lowCut hdr wMax steps width : ℕ)
    (target : ℕ → ℤ) : Prop :=
  ∃ (w V bias lower bound total : ℕ) (jobs : ℕ → SelectorTileScheduledJob w) (base stage : ℕ)
    (init : Set ℤ),
    1 < w ∧ 12 ≤ w ∧ w ≤ wMax ∧ Light.Emod.Pre lim (2^w) V bound ∧ (2^w : ℕ)^2 ≤ V ∧
    lowCut ≤ hdr ∧ hdr+6 ≤ lower ∧ lower+2^(w-1) ≤ bias ∧ bias+2^(w-1) ≤ bound ∧
    Seg mem hdr [(bias : ℤ),bound,((2^(w-1) : ℕ) : ℤ),((2^w : ℕ) : ℤ),
      ((bias+stage : ℕ) : ℤ),(width : ℤ)] ∧
    oracleLightDenseSpan live hdr 6 ∧ 81 ≤ stage ∧ (stage : ℤ)+width < (2 : ℤ)^(w-1) ∧
    (∀ z ∈ init, ((oracleWordAddress bias z : ℕ) : ℤ) ∈ live ∧
      -(2 : ℤ)^(w-1) ≤ mem (oracleWordAddress bias z) ∧ mem (oracleWordAddress bias z) < (2 : ℤ)^(w-1)) ∧
    h2Footprint jobs total base (h2Tracked stage width) ⊆ init ∧
    SelectorTileScheduledLayout jobs base total (h2Tracked stage width) ∧
    mem (bias+100) = base ∧ mem (bias+101) = total ∧
    (∀ j < total, H2VirtualPrepared (jobs j) bias mem (base+11*j)) ∧
    (∀ c < width, mem (bias+(stage+c)) = 0) ∧
    (∀ c < width, ∑ j ∈ Finset.range total, (jobs j).contribution ((stage : ℤ)+c) = target c) ∧
    (∀ c < width, -(2 : ℤ)^(w-1) ≤ target c ∧ target c < (2 : ℤ)^(w-1)) ∧
    7+(∑ j ∈ Finset.range total, selectorBatchDispatchCharge (jobs j).b.count (jobs j).fuel) ≤ steps

/-- The Light-level heap is the raw contract. -/
theorem L2BTiles.tileReady {lim : Limits} {mem : ℕ → ℤ} {live : Set ℤ}
    {lowCut hdr wMax steps width : ℕ} {target : ℕ → ℤ}
    (h : L2BTiles lim mem live lowCut hdr wMax steps width target) :
    H2TileReady lim mem live lowCut hdr wMax steps width target := by
  obtain ⟨w,V,bias,lower,bound,total,jobs,base,stage,init,hw,hw12,hwMax,hPre,hV,hLow,hHdr,hLower,
    hBound,hSeg,hSpan,hStage,hStageTop,hInit,hFoot,hLayout,hBase,hCount,hPrep,hZero,hSum,hTarget,
    hSteps⟩ := h
  have hAddr (a : ℕ) : oracleWordAddress bias (a : ℤ) = bias+a := by
    simp only [oracleWordAddress]; omega
  refine ⟨w,V,bias,lower,bound,total,jobs,base,stage,init,hw,hw12,hwMax,hPre,hV,hLow,hHdr,hLower,
    hBound,?_,hSpan,by exact_mod_cast hStage,hStageTop,hInit,hFoot,hLayout,?_,?_,?_,?_,hSum,hTarget,
    hSteps⟩
  · have h4 : ((oracleWordAddress bias (stage : ℤ) : ℕ) : ℤ) = ((bias+stage : ℕ) : ℤ) := by
      rw [hAddr]
    rw [h4]; exact hSeg
  · have := h2RawMem_nat (w := w) (bias := bias) (mem := mem) 100
    simp only [h2BaseCell]
    rw [show ((100 : ℕ) : ℤ) = 100 from rfl] at this
    rw [this,hBase]
  · have := h2RawMem_nat (w := w) (bias := bias) (mem := mem) 101
    simp only [h2CountCell]
    rw [show ((101 : ℕ) : ℤ) = 101 from rfl] at this
    rw [this,hCount]
  · intro j hj
    have := (hPrep j hj).prepared
    push_cast at this
    exact this
  · intro c hc
    have : oracleWordAddress bias ((stage : ℤ)+(c : ℤ)) = bias+(stage+c) := by
      rw [show (stage : ℤ)+(c : ℤ) = ((stage+c : ℕ) : ℤ) by push_cast; rfl,hAddr]
    rw [this,hZero c hc]

/-- (B) What the native builder leaves: the record `[hdr,ragged]` at `rec`, the zeroed ragged
region, the layout facts (B1), and at `rec+2` the Light-level tile heap whose staging targets are
the ragged values `l2RaggedValue` (B2/B3). -/
def L2BBuilt (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)
    (plan : Plan x hp) (lim : Limits) (mem : ℕ → ℤ) (live : Set ℤ) (stop rec wMax steps : ℕ) : Prop :=
  ∃ (hdr ragged lengths : ℕ),
    stop ≤ hdr ∧ stop ≤ ragged ∧ ragged+l2Packed x hp plan ≤ rec ∧
    Seg mem rec [(hdr : ℤ),(ragged : ℤ)] ∧ oracleLightDenseSpan live rec 2 ∧
    (∀ c < l2Packed x hp plan, mem (ragged+c) = 0) ∧
    L2BLayout x hp plan lim mem live hdr ragged lengths rec ∧
    L2BTiles lim mem live (rec+2) (rec+2) wMax steps (l2Packed x hp plan)
      (l2RaggedValue x hp hn source plan)


/-- (B) The builder: `L2BCore` with the Light-level postcondition `L2BBuilt`. -/
structure L2BBuilder (ps : PlanStage) where
  lib : ℕ → Program
  entry : ℕ
  K : ℕ
  W : ℕ
  N : ℕ
  g : List ℕ → ℕ
  need : List ℕ → Need
  need_poly : PolyNeedN need
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source mem : ℕ → ℤ) (live : Set ℤ) (fr : ℕ) (plan : Plan x hp) (stop : ℕ),
    StageInput ps x hp lim source mem live fr plan stop →
    (need (foldedScratchOracleTask.pars x)).Ok lim stop d →
    ∃ body, P[base+entry]? = some body ∧
      ∃ (out : State) (t : ℕ) (live' : Set ℤ) (rec : ℕ),
        t ≤ h2Clock K N g (foldedScratchOracleTask.pars x) ∧
        OracleNativeInitializedExec lim P d body
          ⟨frame (slabArgVals x hp fr ++ [(stop : ℤ)]),mem⟩ out t live live' ∧
        out.loc 0 = (rec : ℤ) ∧ (∀ z < stop, out.mem z = mem z) ∧
        L2BBuilt x hp hn source plan lim out.mem live' stop rec
          (h2WMax W (foldedScratchOracleTask.pars x)) (h2Clock K N g (foldedScratchOracleTask.pars x))


/-! ## B2: the crop and the cyclic split (math) -/

set_option linter.unusedVariables false in
/-- (P-crop, B2, S) With pairwise disjoint covering regions and per-axis cap sums `≤ cN`, `≤ cO`,
the regional crop is absorbed by the global half crop. For a `PlanGood` plan the left operand uses
`(capL,capR)`, the right `(capR,capL)`, and the v3 conjunct gives `cN = cO = M/2` on both. -/
def frontierL2P_crop.stmt {R : Type} [Zero R] {L : ℕ} {Region : Type*} [DecidableEq Region]
    (regions : Finset Region) (sites : Region → Finset (Fin L)) (capN capO : Region → ℕ) (cN cO : ℕ)
    (hDisj : ∀ r ∈ regions, ∀ s ∈ regions, r ≠ s → Disjoint (sites r) (sites s))
    (hCover : ∀ i : Fin L, ∃ r ∈ regions, i ∈ sites r)
    (hN : ∑ r ∈ regions, capN r ≤ cN) (hO : ∑ r ∈ regions, capO r ≤ cO)
    (operand : WalshOperandWords L → R) (_ :
    highWalshCrop cN cO (walshRegionalCrop regions sites capN capO operand) =
      walshRegionalCrop regions sites capN capO operand) :
    Prop := True

set_option linter.unusedVariables false in
/-- (P-cyclicSplit, B2, M) The cyclic decomposition of a regionally cropped channel polynomial.
`W` is the window width (B4 decision: `W = ⌊(36M+24)/25⌋` at every level), `opposite` the
channel's axis and `remaining = M/2 - used` its leftover budget. Proof: `frontierL2P_crop`
(with `cN = cO = M/2`) turns `raw` into a `highWalshCrop (M/2) (M/2)` read;
`lowRunChannelRoot_contract` writes the polynomial as the outer contraction of the channel root;
`selectorLowCyclicCroppedChannel_read` splits it into the `k` components. -/
def frontierL2P_cyclicSplit.stmt {M k W : ℕ} [NeZero k] (hW : W ≤ k) {Region : Type*}
    [DecidableEq Region] (regions : Finset Region) (sites : Region → Finset (Fin (M+k)))
    (capL capR : Region → ℕ)
    (hDisj : ∀ r ∈ regions, ∀ s ∈ regions, r ≠ s → Disjoint (sites r) (sites s))
    (hCover : ∀ i : Fin (M+k), ∃ r ∈ regions, i ∈ sites r)
    (hL : ∑ r ∈ regions, capL r ≤ M/2) (hR : ∑ r ∈ regions, capR r ≤ M/2)
    (left right : WalshOperandWords (M+k) → ℤ) (QL QR : WalshBandBlock M k)
    (normalL normalR signsL signsR : Fin k → Bool) (side : Bool) (channel : Finset (LowRunSite M)) (_ :
    let cropL := walshRegionalCrop regions sites capL capR left
    let cropR := walshRegionalCrop regions sites capR capL right
    let f := lowRunRawFactors (fun a b => cropL (a,b)) (fun a b => cropR (a,b))
      QL QR normalL normalR signsL signsR
    let eL := (binaryLocatorIndex M k QL).symm
    let eR := (binaryLocatorIndex M k QR).symm
    let labelsL : Fin k → Bool × Bool := fun j => (normalL j,signsL j)
    let labelsR : Fin k → Bool × Bool := fun j => (normalR j,signsR j)
    let raw : AlignedRawHalf M k → ℤ := if side then fun a => cropR (a.1 ∘ eR,a.2 ∘ eL)
      else fun a => cropL (a.1 ∘ eL,a.2 ∘ eR)
    let labels : Fin k ⊕ Fin k → Bool × Bool :=
      if side then Sum.elim labelsR labelsL else Sum.elim labelsL labelsR
    let data := lowRunChannelRoot side raw channel
    let opposite := selectorLowCyclicChannelAxis side channel
    let remaining := M/2-selectorLowChannelAxisUsed side opposite channel
    lowRunChannelPolynomial side (if side then f.right else f.left) channel =
      ∑ start : Fin k, lowWindowRestrictedMixedRead
        (fun i => i ∈ selectorLowMixedCyclicSites hW opposite start) (remaining*W/k) labels
        (selectorLowCyclicComponent (budget := remaining) hW opposite start data)) :
    Prop := True

/-! ## B4: the generalized startup lemma (math) -/

set_option linter.unusedVariables false in
/-- (P-levelStartup, B4, M) Fixed window width `W = ⌊(36M+24)/25⌋` at every channel level `a`:
the level's channel count times the startup inventory `(4^M)^{1/2}·inner^{11/10}` of its
window ball (cap `rem·W/k`, with `a+2·rem ≤ M` since the chosen axis used `≥ a/2`) is at most
`#channels·2^W`. At the top level this is `selectorLowWindowStartup_savedBits` (with
`selectorLowWindowBall_witness_le`); below it, the ball exceeds `(4^M)^{1/5}` by at most
`2^{0.046M}`, but `C(2M,a)` is smaller by a larger factor. -/
def frontierL2P_levelStartup.stmt (_ : ∃ M₀ : ℕ, ∀ M, M₀ ≤ M → ∀ a < selectorLowFullFoldCutoff M,
    ∀ rem : ℕ, a+2*rem ≤ M →
      ((2*M).choose a : ℝ)*(((4 : ℝ)^M)^(1/2 : ℝ)*
        (binaryBallVolume ((36*M+24)/25) (rem*((36*M+24)/25)/(⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M)) : ℝ)^
          (11/10 : ℝ)) ≤
      (lowChannelCount M : ℝ)*(2 : ℝ)^((36*M+24)/25)) :
    Prop := True

/-! ## B: the native builder (code) -/

set_option linter.unusedVariables false in
/-- (P-build, XL) The native builder. Recommended internal split, mirroring H2's C5B/C5P:
* body `plan ; write ; finish ; fill ; return rec`. Reuse `h2ImageWriteBody`
  (`frontierH2C5P_write`), `h2FinishBody` (`frontierH2C5B_finish`) on the tile header at `rec+2`,
  and `fillBody` on `[ragged,ragged+packed)`;
* `plan`: B1 code (`oracleLightLowWorkspaceHeader_ends`, the lengths array `l2Active`, the
  layout of `L2BLayout`); B2 code (cyclic component roots, cf. `SelectorLowCyclicComponentRootBank`,
  `SelectorLowCyclicComponentGroupEntry`); B3 code (degree selectors `selectorLowGroupedDegreeSelector`,
  stored panels `selectorLowGroupedDegreeStored`, tile jobs in relocated form
  `H2VirtualPrepared`); the coefficient identity is `frontierL2P_cyclicSplit` +
  `selectorLowGroupedPaddedTile_coeff`; word bounds from
  `physicalFullFoldRunFactors_channel_abs_le`;
* clock: on `h2Regular` parameters the work is `≤ K·(h2Env+1)` via `frontierH2C5B_prodClock`
  (rows = coefficient requests, incidence rate `ψ < reads`), `frontierL2P_levelStartup` and
  `selectorLowCyclicComponentScheduleCharge_le`. -/
def frontierL2P_build.stmt (ps : PlanStage) (_ : Nonempty (L2BBuilder ps)) :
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

namespace APSPResearch
namespace Frontier

theorem frontier_cheapCharge_done : stub_pi% @APSPResearch.Frontier.frontier_cheapCharge.stmt := by
  intro C threshold inflation degree hT hI
  refine ⟨37*(C : ℝ), by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  intro U hU hD s floor factors hLen hPool hRun phase
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hPhase : 0 ≤ phase := by unfold phase fullFoldWitnessBlockExponent; positivity
  have hE := savedHighSparseRowsExponent_le_read phase hPhase
  have hE' : (2.9 : ℝ) ≤ savedHighSparsePerTrialReadExponent phase + 1/(2*10^12) := by
    norm_num [fullFoldWitnessBlockExponent] at hE ⊢
    linarith
  have hStart : 0 ≤ 37*(C : ℝ)*(n : ℝ)^(savedHighProductPerTrialStartupExponent phase+1/(2*10^12)) := by positivity
  have hmono : (n : ℝ)^(2.9 : ℝ) ≤ (n : ℝ)^(savedHighSparsePerTrialReadExponent phase + 1/(2*10^12)) :=
    Real.rpow_le_rpow_of_exponent_le hnR hE'
  have hn0 : (0 : ℝ) < n := by linarith
  -- log bound
  have hm : ((Nat.log 2 n : ℕ) : ℝ) ≤ 2 * Real.log n := by
    have h1 : ((Nat.log 2 n : ℕ) : ℝ) * Real.log 2 ≤ Real.log n := by
      rw [← Real.log_pow]
      apply Real.log_le_log (by positivity)
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have h2 : (1 : ℝ)/2 ≤ Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    have h3 : (0:ℝ) ≤ Nat.log 2 n := by positivity
    nlinarith
  have hl := Real.log_le_rpow_div hn0.le (show (0:ℝ) < 0.45 by norm_num)
  have hone : (1 : ℝ) ≤ (n : ℝ)^(0.45 : ℝ) := Real.one_le_rpow hnR (by norm_num)
  have hm2 : ((Nat.log 2 n : ℕ) : ℝ) + 1 ≤ 6 * (n : ℝ)^(0.45 : ℝ) := by
    have : 2 * Real.log n ≤ 2 * ((n:ℝ)^(0.45:ℝ) / 0.45) := by linarith
    have : 2 * ((n:ℝ)^(0.45:ℝ) / 0.45) = (2/0.45) * (n:ℝ)^(0.45:ℝ) := by ring
    nlinarith
  have hsq : (((Nat.log 2 n : ℕ) : ℝ) + 1)^2 ≤ 36 * (n : ℝ)^(0.9 : ℝ) := by
    have h0 : (0:ℝ) ≤ (Nat.log 2 n : ℕ) + 1 := by positivity
    calc (((Nat.log 2 n : ℕ) : ℝ) + 1)^2 ≤ (6 * (n : ℝ)^(0.45 : ℝ))^2 := pow_le_pow_left₀ h0 hm2 2
      _ = 36 * ((n : ℝ)^(0.45 : ℝ) * (n : ℝ)^(0.45 : ℝ)) := by ring
      _ = 36 * (n : ℝ)^(0.9 : ℝ) := by
        rw [← Real.rpow_add hn0]; norm_num
  have hn2 : ((n:ℝ))^2 * (n : ℝ)^(0.9 : ℝ) = (n:ℝ)^(2.9:ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hn0]
    norm_num
  have h1 : (1:ℝ) ≤ (n:ℝ)^(2.9:ℝ) := Real.one_le_rpow hnR (by norm_num)
  have hcast : (cheapTime C [n,U,s,factors.prod] : ℝ) =
      C*((n:ℝ)^2*(((Nat.log 2 n : ℕ) : ℝ)+1)^2+1) := by
    simp [cheapTime, parN]
  rw [hcast]
  have hC : (0:ℝ) ≤ C := by positivity
  have : (n:ℝ)^2*(((Nat.log 2 n : ℕ) : ℝ)+1)^2+1 ≤ 37*(n:ℝ)^(2.9:ℝ) := by
    have : (n:ℝ)^2*(((Nat.log 2 n : ℕ) : ℝ)+1)^2 ≤ (n:ℝ)^2*(36*(n:ℝ)^(0.9:ℝ)) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    nlinarith
  calc (C:ℝ)*((n:ℝ)^2*(((Nat.log 2 n : ℕ) : ℝ)+1)^2+1) ≤ C*(37*(n:ℝ)^(2.9:ℝ)) :=
        mul_le_mul_of_nonneg_left this hC
    _ ≤ 37*C*(n:ℝ)^(savedHighSparsePerTrialReadExponent phase + 1/(2*10^12)) := by
        have := mul_le_mul_of_nonneg_left hmono (by positivity : (0:ℝ) ≤ 37*C)
        nlinarith
    _ ≤ _ := by linarith

end Frontier
end APSPResearch


end
