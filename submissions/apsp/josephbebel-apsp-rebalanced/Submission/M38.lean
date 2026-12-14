import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Data.Nat.Pairing
import Submission.M29
import Submission.M30
import Submission.M32
import Submission.M35
import Submission.M4
import Submission.M6
import Submission.M8

set_option autoImplicit true
set_option maxHeartbeats 800000

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp

/-- Partially decoded address offset at one level, with the final matrix row
stride kept fixed across all digit extensions. -/
def selectorTensorStageOffset {a b n : ℕ} (stride : ℕ) (word : Fin n → Fin (a*b)) : ℕ :=
  (finFunctionFinEquiv (fun s => (finProdFinEquiv.symm (word s)).1)).val * stride +
    (finFunctionFinEquiv (fun s => (finProdFinEquiv.symm (word s)).2)).val

theorem selectorTensorStageOffset_lt {a b n stride : ℕ} (hstride : b^n ≤ stride)
    (word : Fin n → Fin (a*b)) : selectorTensorStageOffset stride word < a^n*stride := by
  unfold selectorTensorStageOffset
  let row : Fin (a^n) := finFunctionFinEquiv (fun s => (finProdFinEquiv.symm (word s)).1)
  let col : Fin (b^n) := finFunctionFinEquiv (fun s => (finProdFinEquiv.symm (word s)).2)
  change row.val*stride+col.val < a^n*stride
  have h := Nat.mul_le_mul_right stride (Nat.succ_le_of_lt row.isLt)
  rw [Nat.succ_mul] at h
  have hc := col.isLt
  omega

theorem selectorTensorRank_snoc {q n : ℕ} (word : Fin n → Fin q) (digit : Fin q) :
    (finFunctionFinEquiv (Fin.snoc word digit)).val =
      (finFunctionFinEquiv word).val+digit.val*q^n := by
  simp [Fin.sum_univ_castSucc]

theorem selectorTensorStageOffset_snoc {a b n : ℕ} (stride : ℕ) (word : Fin n → Fin (a*b))
    (r : Fin a) (c : Fin b) :
    selectorTensorStageOffset stride (Fin.snoc (α := fun _ => Fin (a*b)) word ((@finProdFinEquiv a b) (r,c))) =
      selectorTensorStageOffset stride word + r.val*(a^n*stride)+c.val*b^n := by
  have hl : (fun s => ((@finProdFinEquiv a b).symm (Fin.snoc (α := fun _ => Fin (a*b)) word ((@finProdFinEquiv a b) (r,c)) s)).1) =
      Fin.snoc (α := fun _ => Fin a) (fun s => ((@finProdFinEquiv a b).symm (word s)).1) r := by
    funext x
    refine Fin.lastCases ?_ (fun y => ?_) x <;> simp
  have hr : (fun s => ((@finProdFinEquiv a b).symm (Fin.snoc (α := fun _ => Fin (a*b)) word ((@finProdFinEquiv a b) (r,c)) s)).2) =
      Fin.snoc (α := fun _ => Fin b) (fun s => ((@finProdFinEquiv a b).symm (word s)).2) c := by
    funext x
    refine Fin.lastCases ?_ (fun y => ?_) x <;> simp
  unfold selectorTensorStageOffset
  rw [hl,hr,selectorTensorRank_snoc,selectorTensorRank_snoc]
  ring

/-- Replicate one prefix of the map into a digit block, adding the block's
contribution to every positive address. -/
def selectorTensorMapCopyBody : Stmt :=
  pass 4 (v 0) (v 2) (M (v 1 +' v 4) +' v 3) ;;
  .set 0 (k 0)

theorem selectorTensorMapCopy_meets {lim : Limits} {P : Program}
    {d entry len src dst delta : ℕ} {μ : ℕ → ℤ} (f : ℕ → ℕ)
    (hentry : P[entry]? = some selectorTensorMapCopyBody)
    (hread : ∀ j < len, μ (src+j) = (f j : ℤ))
    (hfit : ∀ j < len, (f j : ℤ)+delta ≤ lim.word)
    (hDelta : (delta : ℤ) ≤ lim.word)
    (hSrc : src+len ≤ lim.space) (hDst : dst+len ≤ lim.space)
    (hApart : Apart src len dst len) (hw : (lim.space : ℤ) ≤ lim.word) :
    Meets lim P entry d [len,src,dst,delta] μ (19*len+10) fun _ out =>
      (∀ j < len, out (dst+j) = (f j : ℤ)+delta) ∧ SameOutside μ out dst len := by
  apply Meets.of_body hentry
  unfold selectorTensorMapCopyBody
  let vals (j : ℕ) : ℤ := (f j : ℤ)+delta
  refine Ends.next (19*len+6)
    (Ends.pass (c := 4) (x := 0) (y := 2) (n := len) (dst := dst) (e := M (v 1 +' v 4) +' v 3)
      vals ?_ ?_ hw hDst rfl rfl (hT := by light_time)) (by omega)
  · intro j hj
    have hread' : wrote μ dst vals j (src+j) = (f j : ℤ) :=
      (wrote_rest (by unfold Apart at hApart; unfold Outside; omega)).trans (hread j hj)
    have h := hfit j hj
    light_side [vals,hread']
  · refine Ends.setVal 0 ?_ (by light_side) (by light_time)
    exact ⟨fun _ hj => wrote_done (μ := μ) (dst := dst) (f := vals) hj,
      sameOutside_wrote (μ := μ) (dst := dst) (f := vals) (j := len) le_rfl⟩


/-- Extend the prefix by the column digits of one row digit. Arguments are
column radix, prefix width, map base, row weight, column weight, row digit. -/
def selectorTensorMapRowBody (pCopy : ℕ) : Stmt :=
  .set 6 (v 5 *' v 0) ;;
  .set 7 (v 5 *' v 3) ;;
  .for 8 (v 0) (
    .ite (k 0 <' v 6 +' v 8)
      (.call pCopy [v 1,v 2,v 2 +' (v 6 +' v 8) *' v 1,v 7 +' v 8 *' v 4] 9)
      .skip) ;;
  .set 0 (k 0)

set_option maxHeartbeats 700000 in
theorem selectorTensorMapRow_meets {lim : Limits} {P : Program}
    {d entry pCopy b len table rowWeight colWeight row : ℕ} {μ : ℕ → ℤ}
    (f : ℕ → ℕ)
    (hentry : P[entry]? = some (selectorTensorMapRowBody pCopy))
    (hcopy : P[pCopy]? = some selectorTensorMapCopyBody)
    (hb : 0 < b) (hlen : 0 < len)
    (hread : ∀ j < len, μ (table+j) = (f j : ℤ))
    (hfit : ∀ col < b, ∀ j < len, (f j : ℤ)+row*rowWeight+col*colWeight ≤ lim.word)
    (hRowWeight : (rowWeight : ℤ) ≤ lim.word) (_hColWeight : (colWeight : ℤ) ≤ lim.word)
    (hSpace : table+(row+1)*b*len ≤ lim.space) (hw : (lim.space : ℤ) ≤ lim.word)
    (hdepth : d < lim.depth) :
    Meets lim P entry d [b,len,table,rowWeight,colWeight,row] μ (b*(19*len+75)+30) fun _ out =>
      (∀ col < b, ∀ j < len, out (table+((row*b+col)*len+j)) =
        (f j : ℤ)+row*rowWeight+col*colWeight) ∧
      (∀ j < len, out (table+j) = (f j : ℤ)) ∧
      SameOutside μ out (table+row*b*len) (b*len) := by
  apply Meets.of_body hentry
  unfold selectorTensorMapRowBody
  let start := table+row*b*len
  have hSpace' : start+b*len ≤ lim.space := by
    have h := hSpace
    rw [Nat.add_mul,Nat.one_mul,Nat.add_mul] at h
    simpa [start,Nat.add_assoc] using h
  have hwidth : (row+1)*b ≤ (row+1)*b*len := Nat.le_mul_of_pos_right _ hlen
  have hrowCount : row ≤ (row+1)*b := by
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ hb)
  have hbCount : b ≤ (row+1)*b := Nat.le_mul_of_pos_left _ (by omega)
  have hfit₀ := hfit 0 hb 0 hlen
  simp only [Nat.cast_zero,zero_mul,add_zero] at hfit₀
  have hRowNonneg : (0 : ℤ) ≤ row*rowWeight := by positivity
  have hKeyNonneg : (0 : ℤ) ≤ row*b := by positivity
  have hKeyWord : (row : ℤ)*b ≤ lim.word := by
    have hn : row*b ≤ (row+1)*b := Nat.mul_le_mul_right _ (Nat.le_succ _)
    have ht : ((row*b : ℕ) : ℤ) ≤ lim.word := by omega
    exact_mod_cast ht
  let inv (col : ℕ) (mem : ℕ → ℤ) :=
    (∀ c < col, ∀ j < len, mem (table+((row*b+c)*len+j)) =
      (f j : ℤ)+row*rowWeight+c*colWeight) ∧
    (∀ j < len, mem (table+j) = (f j : ℤ)) ∧
    SameOutside μ mem start (col*len)
  refine Ends.setToThen ((row*b : ℕ) : ℤ) ?_ ?_ ?_
  · refine Ends.setToThen ((row*rowWeight : ℕ) : ℤ) ?_ ?_ ?_
    · refine Ends.next (b*(19*len+75)+10)
        (Ends.forScratch [9] inv b (19*len+62)
          ⟨by simp,hread,fun _ _ => rfl⟩ ?_ ?_ ?_ (by simp) (by simp) (by omega) ?_) ?_
      · intro c loc mem hc hm
        obtain ⟨hvals,hprefix,hframe⟩ := hm
        have hkey : row*b+c < (row+1)*b := by rw [Nat.add_mul,Nat.one_mul]; omega
        have hblockEnd : table+(row*b+c)*len+len ≤ lim.space := by
          have hM := Nat.mul_le_mul_right len (show row*b+c+1 ≤ (row+1)*b by omega)
          rw [Nat.add_mul,Nat.one_mul] at hM
          omega
        have hblock : table+(row*b+c)*len = start+c*len := by
          simp [start,Nat.add_mul,Nat.add_assoc]
        have hlenAddress : table+len ≤ lim.space := by
          have hM := Nat.le_mul_of_pos_left len (show 0 < (row+1)*b by positivity)
          omega
        let delta := row*rowWeight+c*colWeight
        have hfitC := hfit c hc 0 hlen
        have hDeltaWord : (delta : ℤ) ≤ lim.word := by
          dsimp [delta]
          omega
        refine Ends.iteLast ?_ ?_ (by light_side [Nat.cast_mul]) (by light_time)
        · intro ht
          have hpos : 0 < row*b+c := by
            have hh : (0 : ℤ) < row*b+c := by
              simpa [Cond.Holds,Expr.val,Op.eval,frame,setLocal,Nat.cast_mul] using ht
            exact_mod_cast hh
          have hApart : Apart table len (table+(row*b+c)*len) len :=
            Or.inl (by have hM := Nat.le_mul_of_pos_left len hpos; omega)
          refine Ends.callTo (selectorTensorMapCopy_meets f hcopy hprefix
            (fun j hj => by have h := hfit c hc j hj; push_cast [delta]; omega)
            hDeltaWord hlenAddress hblockEnd hApart hw) ?_ ?_ hdepth ?_
          · rintro _ out ⟨hnew,hsame⟩
            refine ⟨?_,?_,?_⟩
            · intro col hcol j hj
              by_cases he : col = c
              · subst col
                simpa [delta,Nat.add_assoc,Int.add_assoc] using hnew j hj
              · change out (table+((row*b+col)*len+j)) = _
                have hlt : col+1 ≤ c := by omega
                have hl := Nat.mul_le_mul_right len hlt
                rw [Nat.add_mul,Nat.one_mul] at hl
                rw [show table+((row*b+col)*len+j) = start+col*len+j by simp [start,Nat.add_mul,Nat.add_assoc]]
                rw [hsame _ (Or.inl (by omega))]
                simpa [start,Nat.add_mul,Nat.add_assoc] using hvals col (by omega) j hj
            · intro j hj
              exact (hsame _ (Or.inl (by unfold Apart at hApart; omega))).trans (hprefix j hj)
            · intro x hx
              unfold Outside at hx
              rw [Nat.add_mul,Nat.one_mul] at hx
              exact (hsame x (by unfold Outside; omega)).trans (hframe x (by unfold Outside; omega))
          · have hkWord : (row : ℤ)*b+c ≤ lim.word := by
              have ht : ((row*b+c : ℕ) : ℤ) ≤ lim.word := by omega
              exact_mod_cast ht
            have hkAddr : ((row : ℤ)*b+c)*len = ((row*b+c)*len : ℕ) := by push_cast; rfl
            have hC : (0 : ℤ) ≤ c*colWeight := by positivity
            have hA : (0 : ℤ) ≤ ((row : ℤ)*b+c)*len := by positivity
            have hW : (table : ℤ)+((row : ℤ)*b+c)*len ≤ lim.word := by rw [hkAddr]; omega
            light_side [delta,Nat.cast_add,Nat.cast_mul]
          · light_time
        · intro ht
          have hzero : row*b+c = 0 := by
            simp [Cond.Holds,Expr.val,Op.eval,frame,setLocal,Nat.cast_mul] at ht
            omega
          have hr : row = 0 := by
            by_contra! hn
            have hpos : 0 < row*b := Nat.mul_pos (by omega) hb
            omega
          have hc' : c = 0 := by omega
          refine Ends.skip ?_
          refine ⟨?_,hprefix,?_⟩
          · intro col hcol j hj
            have he : col = 0 := by omega
            simpa [hr,he] using hprefix j hj
          · intro x hx
            apply hframe x
            unfold Outside at hx ⊢
            rw [Nat.add_mul,Nat.one_mul] at hx
            omega
      · intro loc mem hm
        exact Ends.setTo 0 hm (by light_side) (by light_time)
      · intros
        light_side
      · simp only [Expr.cost]
        have h := Nat.mul_le_mul_left b (show 1+(19*len+62)+7 ≤ 19*len+75 by omega)
        omega
      · light_time
    · light_side [Nat.cast_mul]
    · light_time
  · light_side [Nat.cast_mul]
  · light_time


def selectorTensorMapStageBody (pRow : ℕ) : Stmt :=
  .for 6 (v 0) (.call pRow [v 1,v 2,v 3,v 4,v 5,v 6] 7) ;;
  .set 0 (k 0)

def selectorTensorMapStageTime (a b len : ℕ) : ℕ := a*(b*(19*len+75)+60)+20

theorem selectorTensorMapStage_meets {lim : Limits} {P : Program}
    {d entry pRow pCopy a b len table rowWeight colWeight : ℕ} {μ : ℕ → ℤ}
    (f : ℕ → ℕ)
    (hentry : P[entry]? = some (selectorTensorMapStageBody pRow))
    (hrow : P[pRow]? = some (selectorTensorMapRowBody pCopy))
    (hcopy : P[pCopy]? = some selectorTensorMapCopyBody)
    (ha : 0 < a) (hb : 0 < b) (hlen : 0 < len)
    (hread : ∀ j < len, μ (table+j) = (f j : ℤ))
    (hfit : ∀ r < a, ∀ c < b, ∀ j < len, (f j : ℤ)+r*rowWeight+c*colWeight ≤ lim.word)
    (hRowWeight : (rowWeight : ℤ) ≤ lim.word) (hColWeight : (colWeight : ℤ) ≤ lim.word)
    (hSpace : table+a*b*len ≤ lim.space) (hw : (lim.space : ℤ) ≤ lim.word)
    (hdepth : d+1 < lim.depth) :
    Meets lim P entry d [a,b,len,table,rowWeight,colWeight] μ (selectorTensorMapStageTime a b len) fun _ out =>
      (∀ r < a, ∀ c < b, ∀ j < len, out (table+((r*b+c)*len+j)) =
        (f j : ℤ)+r*rowWeight+c*colWeight) ∧
      SameOutside μ out table (a*b*len) := by
  apply Meets.of_body hentry
  unfold selectorTensorMapStageBody selectorTensorMapStageTime
  have hab : 0 < a*b := Nat.mul_pos ha hb
  have hLenWord : (len : ℤ) ≤ lim.word := by have := Nat.le_mul_of_pos_left len hab; omega
  have hAWord : (a : ℤ) ≤ lim.word := by
    have h₀ := Nat.le_mul_of_pos_right a hb
    have h₁ := Nat.le_mul_of_pos_right (a*b) hlen
    omega
  have hBWord : (b : ℤ) ≤ lim.word := by
    have h₀ := Nat.le_mul_of_pos_left b ha
    have h₁ := Nat.le_mul_of_pos_right (a*b) hlen
    omega
  let inv (r : ℕ) (mem : ℕ → ℤ) :=
    (∀ i < r, ∀ c < b, ∀ j < len, mem (table+((i*b+c)*len+j)) =
      (f j : ℤ)+i*rowWeight+c*colWeight) ∧
    (∀ j < len, mem (table+j) = (f j : ℤ)) ∧ SameOutside μ mem table (r*b*len)
  refine Ends.next (a*(b*(19*len+75)+60)+10)
    (Ends.forScratch [7] inv a (b*(19*len+75)+45)
      ⟨by simp,hread,fun _ _ => rfl⟩ ?_ ?_ ?_ (by simp) (by simp) (by omega) ?_) ?_
  · intro r loc mem hr hm
    obtain ⟨hVals,hRead,hFrame⟩ := hm
    have hGrow : (r+1)*b*len ≤ a*b*len := Nat.mul_le_mul_right len (Nat.mul_le_mul_right b (Nat.succ_le_of_lt hr))
    refine Ends.callTo (selectorTensorMapRow_meets f hrow hcopy hb hlen hRead (hfit r hr)
      hRowWeight hColWeight (by omega) hw (by omega)) ?_ ?_ (by omega) ?_
    · rintro _ out ⟨hNew,hKeepPrefix,hKeep⟩
      refine ⟨?_,hKeepPrefix,?_⟩
      · intro i hi c hc j hj
        by_cases he : i = r
        · subst i
          exact hNew c hc j hj
        · have hkey : i*b+c+1 ≤ r*b := by
            have hb' := Nat.mul_le_mul_right b (show i+1 ≤ r by omega)
            rw [Nat.add_mul,Nat.one_mul] at hb'
            omega
          have hblock := Nat.mul_le_mul_right len hkey
          rw [Nat.add_mul,Nat.one_mul] at hblock
          change out (table+((i*b+c)*len+j)) = _
          rw [hKeep _ (Or.inl (by omega))]
          exact hVals i (by omega) c hc j hj
      · intro x hx
        change out x = μ x
        unfold Outside at hx
        rw [Nat.add_mul,Nat.one_mul,Nat.add_mul] at hx
        exact (hKeep x (by unfold Outside; omega)).trans (hFrame x (by unfold Outside; omega))
    · light_side
    · light_time
  · intro loc mem hm
    exact Ends.setTo 0 ⟨hm.1,hm.2.2⟩ (by light_side) (by light_time)
  · intros
    light_side
  · simp only [Expr.cost]
    have h := Nat.mul_le_mul_left a (show 1+(b*(19*len+75)+45)+7 ≤ b*(19*len+75)+60 by omega)
    omega
  · light_time


/-- A prefix address table at one tensor depth. -/
def SelectorTensorMapPrefix (a b depth stride src table : ℕ) (mem : ℕ → ℤ) : Prop :=
  ∀ word : Fin depth → Fin (a*b),
    mem (table+(finFunctionFinEquiv word).val) =
      ((src+selectorTensorStageOffset stride word+1 : ℕ) : ℤ)

theorem selectorTensorMapExtend_meets {lim : Limits} {P : Program}
    {d entry pRow pCopy a b depth stride src table : ℕ} {μ : ℕ → ℤ}
    (hentry : P[entry]? = some (selectorTensorMapStageBody pRow))
    (hrow : P[pRow]? = some (selectorTensorMapRowBody pCopy))
    (hcopy : P[pCopy]? = some selectorTensorMapCopyBody)
    (ha : 0 < a) (hb : 0 < b) (hStride : b^(depth+1) ≤ stride)
    (hread : SelectorTensorMapPrefix a b depth stride src table μ)
    (hSpace : table+(a*b)^(depth+1) ≤ lim.space)
    (hSource : src+a^(depth+1)*stride ≤ lim.space)
    (hw : (lim.space : ℤ) ≤ lim.word) (hdepth : d+1 < lim.depth) :
    Meets lim P entry d [a,b,(a*b)^depth,table,a^depth*stride,b^depth] μ
      (selectorTensorMapStageTime a b ((a*b)^depth)) fun _ out =>
      SelectorTensorMapPrefix a b (depth+1) stride src table out ∧
      SameOutside μ out table ((a*b)^(depth+1)) := by
  let f (j : ℕ) : ℕ := if hj : j < (a*b)^depth then
    src+selectorTensorStageOffset stride (finFunctionFinEquiv.symm ⟨j,hj⟩)+1 else 0
  have hab := Nat.mul_pos ha hb
  have hLen : 0 < (a*b)^depth := pow_pos hab _
  have hRowWord : ((a^depth*stride : ℕ) : ℤ) ≤ lim.word := by
    have hPow := Nat.pow_le_pow_right ha (Nat.le_succ depth)
    have h : a^depth*stride ≤ a^(depth+1)*stride := Nat.mul_le_mul_right stride hPow
    omega
  have hColWord : ((b^depth : ℕ) : ℤ) ≤ lim.word := by
    have hPow : b^depth ≤ b^(depth+1) := Nat.pow_le_pow_right hb (Nat.le_succ depth)
    have ha' : 0 < a^(depth+1) := pow_pos ha _
    have := Nat.le_mul_of_pos_left stride ha'
    omega
  have hF (j : ℕ) (hj : j < (a*b)^depth) :
      f j = src+selectorTensorStageOffset stride
        (finFunctionFinEquiv.symm ⟨j,hj⟩ : Fin depth → Fin (a*b))+1 := by simp [f,hj]
  have hRead (j : ℕ) (hj : j < (a*b)^depth) : μ (table+j) = (f j : ℤ) := by
    rw [hF j hj]
    exact_mod_cast (by
      have h := hread (finFunctionFinEquiv.symm ⟨j,hj⟩)
      rw [Equiv.apply_symm_apply] at h
      exact h)
  have hFit (r : ℕ) (hr : r < a) (c : ℕ) (hc : c < b) (j : ℕ) (hj : j < (a*b)^depth) :
      (f j : ℤ)+r*(a^depth*stride)+c*b^depth ≤ lim.word := by
    rw [hF j hj]
    let word := finFunctionFinEquiv.symm ⟨j,hj⟩
    have ht := selectorTensorStageOffset_lt hStride
      (Fin.snoc (α := fun _ => Fin (a*b)) word (finProdFinEquiv (⟨r,hr⟩,⟨c,hc⟩)))
    rw [selectorTensorStageOffset_snoc] at ht
    change selectorTensorStageOffset stride word+r*(a^depth*stride)+c*b^depth < a^(depth+1)*stride at ht
    have hv : ((src + (selectorTensorStageOffset stride word+r*(a^depth*stride)+c*b^depth) + 1 : ℕ) : ℤ)
        ≤ lim.word := by omega
    push_cast at hv ⊢
    dsimp only [word] at hv
    linarith
  have hspace' : table+a*b*(a*b)^depth ≤ lim.space := by
    simpa only [pow_succ'] using hSpace
  refine (selectorTensorMapStage_meets f hentry hrow hcopy ha hb hLen hRead hFit
    hRowWord hColWord hspace' hw hdepth).mono le_rfl ?_
  rintro _ out ⟨hvalues,hframe⟩
  refine ⟨?_,by simpa only [pow_succ'] using hframe⟩
  intro word
  let prefixWord := Fin.init word
  let pair := finProdFinEquiv.symm (word (Fin.last depth))
  have hword : Fin.snoc (α := fun _ => Fin (a*b)) prefixWord (finProdFinEquiv pair) = word := by
    simp only [pair,Equiv.apply_symm_apply,prefixWord,Fin.snoc_init_self]
  have hrank := selectorTensorRank_snoc prefixWord (finProdFinEquiv pair)
  rw [hword] at hrank
  have hp : (finProdFinEquiv pair).val = pair.1.val*b+pair.2.val := by
    simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
  rw [hp,Nat.add_comm ((finFunctionFinEquiv prefixWord).val)] at hrank
  have hOffset := selectorTensorStageOffset_snoc stride prefixWord pair.1 pair.2
  rw [hword] at hOffset
  have hval := hvalues pair.1.val pair.1.isLt pair.2.val pair.2.isLt
    (finFunctionFinEquiv prefixWord).val (finFunctionFinEquiv prefixWord).isLt
  rw [hF _ (finFunctionFinEquiv prefixWord).isLt] at hval
  have hpref : (⟨(finFunctionFinEquiv prefixWord).val,(finFunctionFinEquiv prefixWord).isLt⟩ :
      Fin ((a*b)^depth)) = finFunctionFinEquiv prefixWord := rfl
  rw [hpref,Equiv.symm_apply_apply] at hval
  rw [hrank,hval,hOffset]
  push_cast
  ring


private def selectorTensorMapStep (pStage : ℕ) : Stmt :=
  .call pStage [v 1,v 2,v 6,v 5,v 7,v 8] 10 ;;
  .set 6 (v 6 *' (v 1 *' v 2)) ;;
  .set 7 (v 7 *' v 1) ;;
  .set 8 (v 8 *' v 2)

/-- Generate every positive source address at runtime. Arguments are depth,
row radix, column radix, final row stride, source base and map base. -/
def selectorTensorMapGenerateBody (pStage : ℕ) : Stmt :=
  .store (v 5) (v 4 +' k 1) ;;
  .set 6 (k 1) ;;
  .set 7 (v 3) ;;
  .set 8 (k 1) ;;
  .for 9 (v 0) (selectorTensorMapStep pStage) ;;
  .set 0 (k 0)

def selectorTensorMapGenerateTime (a b n : ℕ) : ℕ :=
  n*(selectorTensorMapStageTime a b ((a*b)^n)+85)+50

set_option maxHeartbeats 1200000 in
theorem selectorTensorMapGenerate_meets {lim : Limits} {P : Program}
    {d entry pStage pRow pCopy a b n src table : ℕ} {μ : ℕ → ℤ}
    (hentry : P[entry]? = some (selectorTensorMapGenerateBody pStage))
    (hstage : P[pStage]? = some (selectorTensorMapStageBody pRow))
    (hrow : P[pRow]? = some (selectorTensorMapRowBody pCopy))
    (hcopy : P[pCopy]? = some selectorTensorMapCopyBody)
    (ha : 0 < a) (hb : 0 < b) (hN : (n : ℤ) ≤ lim.word)
    (hA : (a : ℤ) ≤ lim.word) (_hB : (b : ℤ) ≤ lim.word)
    (hMul : ((a*b : ℕ) : ℤ) ≤ lim.word)
    (hTable : table+(a*b)^n ≤ lim.space)
    (hSrc : src+(a*b)^n ≤ lim.space)
    (hw : (lim.space : ℤ) ≤ lim.word) (hdepth : d+2 < lim.depth) :
    Meets lim P entry d [n,a,b,b^n,src,table] μ (selectorTensorMapGenerateTime a b n) fun _ out =>
      (∀ j < (a*b)^n, out (table+j) = (selectorTensorOperandSource a b n src j : ℤ)) ∧
      SameOutside μ out table ((a*b)^n) := by
  apply Meets.of_body hentry
  unfold selectorTensorMapGenerateBody
  let stride := b^n
  let count := (a*b)^n
  let args : List ℤ := [n,a,b,stride,src,table]
  let tMax := selectorTensorMapStageTime a b count
  let S (idx level : ℕ) (ret : ℤ) (mem : ℕ → ℤ) : State :=
    ⟨frame (args ++ ([((a*b)^level : ℕ), (a^level*stride : ℕ), (b^level : ℕ), idx,ret] : List ℤ)),mem⟩
  let Inv (j : ℕ) (σ : State) : Prop :=
    ∃ ret mem, σ = S j j ret mem ∧ SelectorTensorMapPrefix a b j stride src table mem ∧
      SameOutside μ mem table ((a*b)^j)
  have hCount : 0 < count := pow_pos (Nat.mul_pos ha hb) _
  have hStride : 0 < stride := pow_pos hb _
  have hSizes (j : ℕ) (hj : j ≤ n) :
      (a*b)^j ≤ count ∧ a^j*stride ≤ count ∧ b^j ≤ stride := by
    refine ⟨Nat.pow_le_pow_right (Nat.mul_pos ha hb) hj,?_,Nat.pow_le_pow_right hb hj⟩
    have h := Nat.mul_le_mul_right stride (Nat.pow_le_pow_right ha hj)
    simpa only [count,stride,mul_pow] using h
  have hStrideSize : stride ≤ count := by simpa only [pow_zero,one_mul] using (hSizes 0 (by omega)).2.1
  let mem0 := Function.update μ table ((src+1 : ℕ) : ℤ)
  have hPrefix0 : SelectorTensorMapPrefix a b 0 stride src table mem0 := by
    intro word
    simp [selectorTensorStageOffset,mem0]
  have hTime (j : ℕ) (hj : j ≤ n) : selectorTensorMapStageTime a b ((a*b)^j) ≤ tMax := by
    have hs := (hSizes j hj).1
    exact Nat.add_le_add_right (Nat.mul_le_mul_left a (Nat.add_le_add_right
      (Nat.mul_le_mul_left b (Nat.add_le_add_right (Nat.mul_le_mul_left 19 hs) 75)) 60)) 20
  have hFrame0 : SameOutside μ mem0 table ((a*b)^0) := by
    intro x hx
    unfold Outside at hx
    exact Function.update_of_ne (by simp at hx; omega) ..
  have hOne : 1 ≤ lim.word := by omega
  refine Ends.storeToThen table ((src+1 : ℕ) : ℤ) ?_ ?_ ?_
  · refine Ends.setToThen 1 ?_ ?_ ?_
    · refine Ends.setToThen (stride : ℤ) ?_ ?_ ?_
      · refine Ends.setToThen 1 ?_ ?_ ?_
        · refine Ends.next (n*(tMax+85)+6) (Ends.for Inv n (tMax+65) ?_ ?_ ?_ ?_ hN ?_) ?_
          · refine ⟨0,mem0,?_,hPrefix0,hFrame0⟩
            simp only [S,args,pow_zero,one_mul,update_frame_setLocal,Nat.cast_one,Nat.cast_zero]
            congr 1
            exact (frame_append_zeros [n,a,b,stride,src,table,1,stride,1,0] 1).symm
          · intro j σ hj _ hInv
            obtain ⟨ret,mem,rfl,hPrefix,hKeep⟩ := hInv
            have hs := hSizes j (by omega)
            have hs' := hSizes (j+1) (by omega)
            have ht := hTime j (by omega)
            have hSizeWord : (count : ℤ) ≤ lim.word := by omega
            have hCWord : (b : ℤ)^j*b ≤ lim.word := by
              rw [← pow_succ]
              have hh : ((b^(j+1) : ℕ) : ℤ) ≤ lim.word := by omega
              exact_mod_cast hh
            have hCN : (0 : ℤ) ≤ (b : ℤ)^j*b := by positivity
            have hRW : (a : ℤ)*((a : ℤ)^j*stride) ≤ lim.word := by
              rw [← mul_assoc,mul_comm (a : ℤ),← pow_succ]
              have hh : ((a^(j+1)*stride : ℕ) : ℤ) ≤ lim.word := by omega
              exact_mod_cast hh
            have hRN : (0 : ℤ) ≤ (a : ℤ)*((a : ℤ)^j*stride) := by positivity
            have hLW : ((a : ℤ)*b)^j*((a : ℤ)*b) ≤ lim.word := by
              rw [← pow_succ]
              have hh : (((a*b)^(j+1) : ℕ) : ℤ) ≤ lim.word := by omega
              exact_mod_cast hh
            have hLN : (0 : ℤ) ≤ ((a : ℤ)*b)^j*((a : ℤ)*b) := by positivity
            have hstageResult := selectorTensorMapExtend_meets (src := src) (μ := mem) hstage hrow hcopy
              ha hb hs'.2.2 hPrefix (by omega) (by omega) hw (by omega)
            unfold selectorTensorMapStep
            refine Ends.callToThen hstageResult ?_ ?_ (by omega) ?_
            · rintro r out ⟨hNext,hFrame⟩
              refine Ends.setToThen (((a*b)^(j+1) : ℕ) : ℤ) ?_ ?_ ?_
              · refine Ends.setToThen ((a^(j+1)*stride : ℕ) : ℤ) ?_ ?_ ?_
                · refine Ends.setTo ((b^(j+1) : ℕ) : ℤ) ?_ ?_ ?_
                  · refine ⟨?_,r,out,?_,hNext,?_⟩
                    · simp [args,setLocal]
                    · simp only [S,args,update_frame_setLocal,Nat.cast_succ]
                      rfl
                    · intro x hx
                      have hPow : (a*b)^j ≤ (a*b)^(j+1) :=
                        Nat.pow_le_pow_right (Nat.mul_pos ha hb) (Nat.le_succ j)
                      exact (hFrame x hx).trans (hKeep x (by unfold Outside at hx ⊢; omega))
                  · light_side [S,args,pow_succ,Nat.cast_mul]
                  · light_time
                · light_side [S,args,pow_succ,Nat.cast_mul,mul_assoc,mul_comm,mul_left_comm]
                · light_time
              · light_side [S,args,pow_succ,Nat.cast_mul,mul_assoc]
              · light_time
            · light_side [S,args]
            · light_time
          · intro σ _ hInv
            obtain ⟨ret,mem,rfl,hPrefix,hKeep⟩ := hInv
            refine Ends.setVal 0 ?_ (by light_side) (by light_time [selectorTensorMapGenerateTime,tMax,count])
            refine ⟨?_,hKeep⟩
            intro j hj
            let word := finFunctionFinEquiv.symm (⟨j,hj⟩ : Fin ((a*b)^n))
            have h := hPrefix word
            rw [show finFunctionFinEquiv word = ⟨j,hj⟩ by exact Equiv.apply_symm_apply _ _] at h
            simpa only [S,selectorTensorOperandSource,dif_pos hj,selectorTensorStageOffset,
              selectorTensorRowMajor,stride] using h
          · intro j σ hj _ hInv
            obtain ⟨ret,mem,rfl,_,_⟩ := hInv
            light_side [S,args]
          · simp only [Expr.cost]
            have h := Nat.mul_le_mul_left n (show 1+(tMax+65)+7 ≤ tMax+85 by omega)
            omega
          · light_time [selectorTensorMapGenerateTime,tMax,count]
        · light_side
        · light_time [selectorTensorMapGenerateTime,tMax,count]
      · light_side [stride]
      · light_time [selectorTensorMapGenerateTime,tMax,count]
    · light_side
    · light_time [selectorTensorMapGenerateTime,tMax,count]
  · light_side
  · light_time [selectorTensorMapGenerateTime,tMax,count]


/-- Generate the source map, then copy the operand to the tile arena. The
last two arguments are the padded entry count and the arena operand base. -/
def selectorGenerateAndPackTensorOperandBody (pGenerate pPack : ℕ) : Stmt :=
  .call pGenerate [v 0,v 1,v 2,v 3,v 4,v 5] 8 ;;
  .call pPack [v 6,v 5,v 7] 0

theorem selectorGenerateAndPackTensorOperand_meets {lim : Limits} {P : Program}
    {d entry pGenerate pStage pRow pCopy pPack a b n src table dst : ℕ} {μ : ℕ → ℤ}
    (hentry : P[entry]? = some (selectorGenerateAndPackTensorOperandBody pGenerate pPack))
    (hgenerate : P[pGenerate]? = some (selectorTensorMapGenerateBody pStage))
    (hstage : P[pStage]? = some (selectorTensorMapStageBody pRow))
    (hrow : P[pRow]? = some (selectorTensorMapRowBody pCopy))
    (hcopy : P[pCopy]? = some selectorTensorMapCopyBody)
    (hpack : P[pPack]? = some selectorPackTileOperandBody)
    (ha : 0 < a) (hb : 0 < b) (hN : (n : ℤ) ≤ lim.word)
    (hA : (a : ℤ) ≤ lim.word) (hB : (b : ℤ) ≤ lim.word) (hMul : ((a*b : ℕ) : ℤ) ≤ lim.word)
    (hTable : table+(a*b)^n ≤ lim.space) (hSrc : src+(a*b)^n ≤ lim.space)
    (hDst : dst+(a*b)^n ≤ lim.space)
    (hSrcMap : Apart src ((a*b)^n) table ((a*b)^n))
    (hDstMap : Apart dst ((a*b)^n) table ((a*b)^n))
    (hDstSrc : Apart dst ((a*b)^n) src ((a*b)^n))
    (hWord : ∀ j < (a*b)^n, |μ (src+j)| ≤ lim.word)
    (hw : (lim.space : ℤ) ≤ lim.word) (hdepth : d+3 < lim.depth) :
    Meets lim P entry d [n,a,b,b^n,src,table,(a*b)^n,dst] μ
      (selectorTensorMapGenerateTime a b n+45*((a*b)^n)+90) fun _ out =>
      (∀ word : Fin n → Fin (a*b), out (dst+(finFunctionFinEquiv word).val) =
        μ (src+selectorTensorRowMajor word)) ∧
      (∀ z, Outside table ((a*b)^n) z → Outside dst ((a*b)^n) z → out z = μ z) := by
  apply Meets.of_body hentry
  unfold selectorGenerateAndPackTensorOperandBody
  let count := (a*b)^n
  have hStride : b^n ≤ count := by
    rw [show count = a^n*b^n by simp [count,mul_pow]]
    exact Nat.le_mul_of_pos_left _ (pow_pos ha _)
  have hcount : 0 < count := pow_pos (Nat.mul_pos ha hb) _
  refine Ends.callToThen (selectorTensorMapGenerate_meets hgenerate hstage hrow hcopy ha hb hN hA hB
    hMul hTable hSrc hw (by omega)) ?_ ?_ (by omega) ?_
  · rintro _ mem ⟨hMap,hFrame⟩
    have hKeepSrc (j : ℕ) (hj : j < count) : mem (src+j) = μ (src+j) := by
      apply hFrame
      unfold Outside
      unfold Apart at hSrcMap
      omega
    refine Ends.callTo (selectorPackTensorOperand_meets hpack hMap
      (fun j hj => by rw [hKeepSrc j hj]; exact hWord j hj)
      hTable hSrc hDst hDstMap hDstSrc hw (by omega)) ?_ ?_ (by omega) ?_
    · rintro _ out ⟨hValues,hKeep⟩
      exact ⟨fun word => (hValues word).trans (hKeepSrc _ (selectorTensorRowMajor_lt word)),
        fun z hz ht => (hKeep z ht).trans (hFrame z hz)⟩
    · light_side
    · light_time
  · light_side
  · light_time

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open scoped BigOperators Matrix
open APSP.PriceCertificate

/-- The possible good-set blocks in a physical band. -/
abbrev WalshBandBlock (M k : ℕ) :=
  {Q : Finset (Fin (M+k)) // Q.card = M}

/-- The opposite index of each good-set block has already undergone the
unnormalized Walsh transform. The normal index is still the physical one. -/
abbrev WalshBandTransform (R : Type*) (M k : ℕ) :=
  WalshBandBlock M k → (Fin k → Bool) → (Fin k → Bool) →
    ((Fin M → Bool) × (Fin M → Bool)) → R

/-- Apply one of the global binary address maps to the indicator of a
particular raw letter. -/
def walshRawAddress {M k d l : ℕ}
    (map : Matrix (Fin d) (Fin (M+k)) (ZMod 2))
    (word : Fin (M+k) → Fin l) (letter : Fin l) : Fin d → Bool :=
  (walshVectorEquiv d).symm (map *ᵥ fun i => walshBitEquiv (decide (word i = letter)))

/-- Find the normal word's own good-set block, then extract its normal
bits, the opposite word's frequency address, and the two middle addresses.
The right operand reverses the two middle coordinates. -/
def walshGlobalRead {R : Type*} [Zero R] {M k : ℕ}
    (reverseMiddle : Bool) (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (band : WalshBandTransform R M k)
    (normal : Fin (M+k) → Fin 4) (opposite : Fin (M+k) → Fin 3) : R :=
  if hc : (alignedNormalPrivate normal).card = M then
    let Q : WalshBandBlock M k := ⟨alignedNormalPrivate normal, hc⟩
    if Q ∈ good then
      let e := binaryLocatorIndex M k Q
      let bits := fun j : Fin k => decide (normal (e (.inr j)) = 1)
      let freq := walshRawAddress Ξ opposite 1
      let middle := (walshRawAddress Γ normal 3, walshRawAddress Γ opposite 2)
      band Q bits freq (if reverseMiddle then middle.swap else middle)
    else 0
  else 0

/-- The signed run is measured on the same globally indexed raw words
used to fill the band tables. -/
def walshGlobalRun {M k : ℕ} (reverseMiddle : Bool)
    (normal : Fin (M+k) → Fin 4) (opposite : Fin (M+k) → Fin 3) : ℤ :=
  let n := ((alignedNormalRare normal).card : ℤ)
  let o := ((alignedOppositeRare opposite).card : ℤ)
  if reverseMiddle then n - o else o - n

/-- Raw left and right array entries for one run. -/
def walshGlobalOperand {R : Type*} [CommRing R] {M k : ℕ}
    (reverseMiddle : Bool) (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (band : WalshBandTransform R M k) (run : ℤ)
    (normal : Fin (M+k) → Fin 4) (opposite : Fin (M+k) → Fin 3) : R :=
  if walshGlobalRun reverseMiddle normal opposite = run then
    (2 : R)^(alignedNormalRare normal).card *
      walshGlobalRead reverseMiddle good Γ Ξ band normal opposite
  else 0

/-- The global encoder only reads bands whose block is in the good catalog. -/
theorem walshGlobalOperand_congr_on {R : Type*} [CommRing R] {M k : ℕ}
    (reverseMiddle : Bool) (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform R M k) (run : ℤ)
    (normal : Fin (M+k) → Fin 4) (opposite : Fin (M+k) → Fin 3)
    (h : ∀ Q ∈ good, left Q = right Q) :
    walshGlobalOperand reverseMiddle good Γ Ξ left run normal opposite =
      walshGlobalOperand reverseMiddle good Γ Ξ right run normal opposite := by
  unfold walshGlobalOperand walshGlobalRead
  split
  · congr 1
    split
    · dsimp only
      split
      · rename_i hg
        rw [h _ hg]
      · rfl
    · rfl
  · rfl

private theorem walshGlobal_normalPrivate_reindex {M k : ℕ}
    (e : Fin M ⊕ Fin k ≃ Fin (M+k)) (u : Fin M ⊕ Fin k → Fin 4) :
    alignedNormalPrivate (u ∘ e.symm) = (alignedNormalPrivate u).map e.toEmbedding := by
  ext x
  constructor
  · intro hx
    refine Finset.mem_map.mpr ⟨e.symm x, ?_, e.apply_symm_apply x⟩
    simpa [alignedNormalPrivate, Function.comp_def] using hx
  · intro hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
    simpa [alignedNormalPrivate, Function.comp_def] using hi

private theorem walshGlobal_normalPrivate_halfWords {M k : ℕ}
    (Q : WalshBandBlock M k) (normalBits : Fin k → Bool)
    (bits : (Fin M → Bool) × (Fin k → Bool)) :
    let e := binaryLocatorIndex M k Q
    alignedNormalPrivate ((alignedHalfWords normalBits bits).1 ∘ e.symm) = Q.val := by
  let e := binaryLocatorIndex M k Q
  change alignedNormalPrivate ((alignedHalfWords normalBits bits).1 ∘ e.symm) = Q.val
  rw [show alignedNormalPrivate ((alignedHalfWords normalBits bits).1 ∘ e.symm) =
    (alignedNormalPrivate (alignedHalfWords normalBits bits).1).map e.toEmbedding
    from walshGlobal_normalPrivate_reindex e _]
  ext x
  obtain ⟨j,rfl⟩ := e.surjective x
  have hinj (i : Fin M ⊕ Fin k) : e.toEmbedding i = e j ↔ i = j := e.injective.eq_iff
  rw [Finset.mem_map]
  simp only [hinj, exists_eq_right]
  cases j with
  | inl t =>
    have ht := binaryLocatorIndex_left M k Q t
    change e (.inl t) ∈ Q.val at ht
    simp only [ht, iff_true]
    simp only [alignedNormalPrivate, Finset.mem_filter, Finset.mem_univ, true_and]
    cases hb : bits.1 t <;> simp [alignedHalfWords, hb]
  | inr t =>
    have ht := binaryLocatorIndex_right M k Q t
    change e (.inr t) ∉ Q.val at ht
    simp only [ht, iff_false]
    simp only [alignedNormalPrivate, Finset.mem_filter, Finset.mem_univ, true_and]
    cases hb : normalBits t <;> simp [alignedHalfWords, hb]

/-- For a supported normal half-word, the global encoder uses exactly
the specified good-set block and the normal bits of the requested address. -/
theorem walshGlobalRead_halfWords {R : Type*} [Zero R] {M k : ℕ}
    (reverseMiddle : Bool) (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (band : WalshBandTransform R M k) (Q : WalshBandBlock M k) (hq : Q ∈ good)
    (normalBits : Fin k → Bool) (bits : (Fin M → Bool) × (Fin k → Bool))
    (opposite : Fin (M+k) → Fin 3) :
    let e := binaryLocatorIndex M k Q
    let normal := (alignedHalfWords normalBits bits).1 ∘ e.symm
    let middle := (walshRawAddress Γ normal 3, walshRawAddress Γ opposite 2)
    walshGlobalRead reverseMiddle good Γ Ξ band normal opposite =
      band Q normalBits (walshRawAddress Ξ opposite 1)
        (if reverseMiddle then middle.swap else middle) := by
  dsimp only
  let e := binaryLocatorIndex M k Q
  let normal := (alignedHalfWords normalBits bits).1 ∘ e.symm
  have hset : alignedNormalPrivate normal = Q.val :=
    walshGlobal_normalPrivate_halfWords Q normalBits bits
  have hc : (alignedNormalPrivate normal).card = M := hset ▸ Q.property
  have hQ : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) = Q := Subtype.ext hset
  have hbits : (fun j : Fin k => decide (normal (binaryLocatorIndex M k Q (.inr j)) = 1)) = normalBits := by
    funext t
    change decide ((alignedHalfWords normalBits bits).1 (e.symm (e (.inr t))) = 1) = normalBits t
    rw [Equiv.symm_apply_apply]
    simp only [alignedHalfWords, Sum.elim_inr]
    have hb (b : Bool) : decide ((if b then (1 : Fin 4) else 0) = 1) = b := by
      cases b <;> decide
    exact hb (normalBits t)
  change walshGlobalRead reverseMiddle good Γ Ξ band normal opposite =
    band Q normalBits (walshRawAddress Ξ opposite 1)
      (if reverseMiddle then (walshRawAddress Γ normal 3, walshRawAddress Γ opposite 2).swap
        else (walshRawAddress Γ normal 3, walshRawAddress Γ opposite 2))
  unfold walshGlobalRead
  simp only [dif_pos hc, hQ, if_pos hq, hbits]

def walshInnerRestriction {M k : ℕ} (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Q : WalshBandBlock M k) : Matrix (Fin M) (Fin M) (ZMod 2) :=
  (binaryColumnSplit (binaryLocatorIndex M k Q) Γ).1

def walshOuterRestriction {M k : ℕ} (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (Q : WalshBandBlock M k) : Matrix (Fin k) (Fin k) (ZMod 2) :=
  (binaryColumnSplit ((Equiv.sumComm _ _).trans (binaryLocatorIndex M k Q)) Ξ).1

theorem walshRestrictions_unit {M k : ℕ}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (Q : WalshBandBlock M k) (h : binaryLocatorGood (Γ,Ξ) Q = true) :
    IsUnit (walshInnerRestriction Γ Q) ∧ IsUnit (walshOuterRestriction Ξ Q) := by
  have hh := (binaryLocatorGood_iff_index (Γ,Ξ) Q _ (binaryLocatorIndex_left M k Q)
    (binaryLocatorIndex_right M k Q)).mp h
  simpa [goodRestriction, walshInnerRestriction, walshOuterRestriction] using hh

private theorem walshRawAddress_split {N d e l : ℕ}
    (index : Fin d ⊕ Fin e ≃ Fin N)
    (map : Matrix (Fin d) (Fin N) (ZMod 2))
    (word : Fin N → Fin l) (letter : Fin l) (bits : Fin d → Bool)
    (h : ∀ t, decide (word (index t) = letter) = Sum.elim bits (fun _ => false) t) :
    (walshVectorEquiv d).symm (map *ᵥ fun i => walshBitEquiv (decide (word i = letter))) =
      (walshVectorEquiv d).symm ((binaryColumnSplit index map).1 *ᵥ walshVectorEquiv d bits) := by
  apply congrArg (walshVectorEquiv d).symm
  have he : (fun i => walshBitEquiv (decide (word i = letter))) =
      Sum.elim (walshVectorEquiv d bits) (0 : Fin e → ZMod 2) ∘ index.symm := by
    funext i
    obtain ⟨t,rfl⟩ := index.surjective i
    rw [h]
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    cases t <;> rfl
  rw [he, binaryColumnSplit_mulVec, Matrix.mulVec_zero, add_zero]

@[simp] theorem walshRawAddress_normal_halfWords {M k : ℕ}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Q : WalshBandBlock M k)
    (normalBits : Fin k → Bool) (bits : (Fin M → Bool) × (Fin k → Bool)) :
    walshRawAddress Γ ((alignedHalfWords normalBits bits).1 ∘ (binaryLocatorIndex M k Q).symm) 3 =
      (walshVectorEquiv M).symm (walshInnerRestriction Γ Q *ᵥ walshVectorEquiv M bits.1) := by
  unfold walshRawAddress walshInnerRestriction
  apply walshRawAddress_split
  intro t
  simp only [Function.comp_apply, Equiv.symm_apply_apply, alignedHalfWords]
  cases t with
  | inl i =>
    have h (b : Bool) : decide ((if b then (3 : Fin 4) else 2) = 3) = b := by
      cases b <;> decide
    exact h (bits.1 i)
  | inr j =>
    have h (b : Bool) : decide ((if b then (1 : Fin 4) else 0) = 3) = false := by
      cases b <;> decide
    exact h (normalBits j)

@[simp] theorem walshRawAddress_opposite_rare_halfWords {M k : ℕ}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Q : WalshBandBlock M k)
    (normalBits : Fin k → Bool) (bits : (Fin M → Bool) × (Fin k → Bool)) :
    walshRawAddress Γ ((alignedHalfWords normalBits bits).2 ∘ (binaryLocatorIndex M k Q).symm) 2 =
      (walshVectorEquiv M).symm (walshInnerRestriction Γ Q *ᵥ walshVectorEquiv M bits.1) := by
  unfold walshRawAddress walshInnerRestriction
  apply walshRawAddress_split
  intro t
  simp only [Function.comp_apply, Equiv.symm_apply_apply, alignedHalfWords]
  cases t with
  | inl i =>
    have h (b : Bool) : decide ((if b then (2 : Fin 3) else 0) = 2) = b := by
      cases b <;> decide
    exact h (bits.1 i)
  | inr j =>
    have h (b : Bool) : decide ((if b then (1 : Fin 3) else 0) = 2) = false := by
      cases b <;> decide
    exact h (bits.2 j)

@[simp] theorem walshRawAddress_opposite_frequency_halfWords {M k : ℕ}
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2)) (Q : WalshBandBlock M k)
    (normalBits : Fin k → Bool) (bits : (Fin M → Bool) × (Fin k → Bool)) :
    walshRawAddress Ξ ((alignedHalfWords normalBits bits).2 ∘ (binaryLocatorIndex M k Q).symm) 1 =
      (walshVectorEquiv k).symm (walshOuterRestriction Ξ Q *ᵥ walshVectorEquiv k bits.2) := by
  unfold walshRawAddress walshOuterRestriction
  apply walshRawAddress_split
  intro t
  simp only [Function.comp_apply, Equiv.trans_apply, Equiv.symm_apply_apply, alignedHalfWords]
  cases t with
  | inl j =>
    have h (b : Bool) : decide ((if b then (1 : Fin 3) else 0) = 1) = b := by
      cases b <;> decide
    exact h (bits.2 j)
  | inr i =>
    have h (b : Bool) : decide ((if b then (2 : Fin 3) else 0) = 1) = false := by
      cases b <;> decide
    exact h (bits.1 i)

/-- Specify the transformed band table by the unnormalized Walsh transform
of each physical opposite-index vector. -/
def walshTransformBand {R : Type*} [CommRing R] {M k : ℕ}
    (source : WalshBandTransform R M k) : WalshBandTransform R M k :=
  fun Q normal freq h => ∑ a, binaryWalsh a freq * source Q normal a h

/-- The left operand takes its normal word from the first kernel half
and its opposite word from the second half. The right operand does the reverse. -/
def walshGlobalPairRead {R : Type*} [CommRing R] {M k : ℕ}
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform R M k)
    (QL QR : WalshBandBlock M k) (l r : AlignedRawHalf M k) : R :=
  let eL := binaryLocatorIndex M k QL
  let eR := binaryLocatorIndex M k QR
  walshGlobalRead false good Γ Ξ left (l.1 ∘ eL.symm) (r.2 ∘ eR.symm) *
    walshGlobalRead true good Γ Ξ right (r.1 ∘ eR.symm) (l.2 ∘ eL.symm)

theorem walshGlobalPairRead_halfWords {R : Type*} [CommRing R] {M k : ℕ}
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform R M k)
    (QL QR : WalshBandBlock M k) (hL : QL ∈ good) (hR : QR ∈ good)
    (normalL normalR : Fin k → Bool)
    (a b : (Fin M → Bool) × (Fin k → Bool)) :
    let h :=
      ((walshVectorEquiv M).symm (walshInnerRestriction Γ QL *ᵥ walshVectorEquiv M a.1),
       (walshVectorEquiv M).symm (walshInnerRestriction Γ QR *ᵥ walshVectorEquiv M b.1))
    let fL := (walshVectorEquiv k).symm (walshOuterRestriction Ξ QR *ᵥ walshVectorEquiv k b.2)
    let fR := (walshVectorEquiv k).symm (walshOuterRestriction Ξ QL *ᵥ walshVectorEquiv k a.2)
    walshGlobalPairRead good Γ Ξ left right QL QR
      (alignedHalfWords normalL a) (alignedHalfWords normalR b) =
      left QL normalL fL h * right QR normalR fR h := by
  dsimp only [walshGlobalPairRead]
  rw [walshGlobalRead_halfWords false good Γ Ξ left QL hL,
    walshGlobalRead_halfWords true good Γ Ξ right QR hR]
  simp only [walshRawAddress_normal_halfWords, walshRawAddress_opposite_rare_halfWords,
    walshRawAddress_opposite_frequency_halfWords, Bool.false_eq_true, ite_false, ite_true, Prod.swap]


/-- With the phase mask fixed, the catalog and singleton reads have the same address. -/
theorem walshGlobalRead_eq_singleton_of_private {R : Type*} [Zero R] {M k : ℕ}
    (right : Bool) (good : Finset (WalshBandBlock M k)) (phase : WalshBandBlock M k)
    (hPhase : phase ∈ good) (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2)) (band : WalshBandTransform R M k)
    (normal : Fin (M+k) → Fin 4) (opposite : Fin (M+k) → Fin 3)
    (hPrivate : alignedNormalPrivate normal = phase.val) :
    walshGlobalRead right good Γ Ξ band normal opposite =
      walshGlobalRead right {phase} Γ Ξ band normal opposite := by
  have hc : (alignedNormalPrivate normal).card = M := hPrivate ▸ phase.property
  have hBlock : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) = phase :=
    Subtype.ext hPrivate
  simp only [walshGlobalRead,dif_pos hc,hBlock,if_pos hPhase,Finset.mem_singleton,
    if_true]


/-- Reading the global band arrays at a selected locator yields the scaled
entry of the corresponding pair of physical bands. -/
theorem walshGlobalContraction_correct {R : Type*} [CommRing R] {M k : ℕ}
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform R M k)
    (QL QR : WalshBandBlock M k) (hL : QL ∈ good) (hR : QR ∈ good)
    (hgL : binaryLocatorGood (Γ,Ξ) QL = true) (hgR : binaryLocatorGood (Γ,Ξ) QR = true)
    (normalL normalR aL aR : Fin k → Bool) :
    let signsL := (walshVectorEquiv k).symm ((walshOuterRestriction Ξ QL)ᵀ *ᵥ walshVectorEquiv k aR)
    let signsR := (walshVectorEquiv k).symm ((walshOuterRestriction Ξ QR)ᵀ *ᵥ walshVectorEquiv k aL)
    (∑ l, ∑ r, alignedRawPairTerm normalL normalR signsL signsR
      (walshGlobalPairRead good Γ Ξ (walshTransformBand left) (walshTransformBand right) QL QR)
      l r) =
      4^(M+k) * ∑ h : (Fin M → Bool) × (Fin M → Bool),
        left QL normalL aL h * right QR normalR aR h := by
  obtain ⟨hΓL,hΞL⟩ := walshRestrictions_unit Γ Ξ QL hgL
  obtain ⟨hΓR,hΞR⟩ := walshRestrictions_unit Γ Ξ QR hgR
  let ΓL := walshInnerRestriction Γ QL
  let ΓR := walshInnerRestriction Γ QR
  let ΞL := walshOuterRestriction Ξ QL
  let ΞR := walshOuterRestriction Ξ QR
  let localLeft := fun h b => left QL normalL b h
  let localRight := fun h b => right QR normalR b h
  have hlocal := alignedRawMatrixContraction normalL normalR aL aR ΓL ΓR ΞL ΞR
      hΓL hΓR hΞL hΞR localLeft localRight
  dsimp only at hlocal ⊢
  rw [← hlocal]
  simp only [alignedRawPair_sum_weights]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [walshGlobalPairRead_halfWords good Γ Ξ _ _ QL QR hL hR]
  simp only [alignedRareBits_halfWords, alignedFrequencyBits_halfWords]
  rfl

/-- The two run-masked operand arrays contribute together in exactly one
run when their signed guards agree. -/
theorem walshGlobalOperand_pair_sum {R : Type*} [CommRing R] {M k : ℕ}
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform R M k)
    (uL uR : Fin (M+k) → Fin 4) (vL vR : Fin (M+k) → Fin 3)
    (runs : Finset ℤ) (hmem : walshGlobalRun false uL vL ∈ runs) :
    (∑ s ∈ runs, walshGlobalOperand false good Γ Ξ left s uL vL *
      walshGlobalOperand true good Γ Ξ right s uR vR) =
    if walshGlobalRun false uL vL = walshGlobalRun true uR vR then
      ((2 : R)^(alignedNormalRare uL).card * walshGlobalRead false good Γ Ξ left uL vL) *
        ((2 : R)^(alignedNormalRare uR).card * walshGlobalRead true good Γ Ξ right uR vR)
    else 0 := by
  rw [Finset.sum_eq_single_of_mem (walshGlobalRun false uL vL) hmem]
  · simp [walshGlobalOperand, eq_comm]
  · intro s _ hs
    simp [walshGlobalOperand, Ne.symm hs]

theorem walshGlobalRun_mem {M k : ℕ} (reverseMiddle : Bool)
    (normal : Fin (M+k) → Fin 4) (opposite : Fin (M+k) → Fin 3) :
    walshGlobalRun reverseMiddle normal opposite ∈ Finset.Icc (-((M+k : ℕ) : ℤ)) (M+k : ℕ) := by
  have hn : (alignedNormalRare normal).card ≤ M+k :=
    (Finset.card_filter_le _ _).trans_eq (by simp)
  have ho : (alignedOppositeRare opposite).card ≤ M+k :=
    (Finset.card_filter_le _ _).trans_eq (by simp)
  simp only [walshGlobalRun, Finset.mem_Icc, Nat.cast_add]
  split <;> omega

private theorem walsh_card_filter_comp {U V : Type*} [Fintype U] [Fintype V]
    (e : U ≃ V) (p : U → Prop) [DecidablePred p] :
    ((Finset.univ : Finset V).filter (p ∘ e.symm)).card =
      ((Finset.univ : Finset U).filter p).card := by
  have hm : (Finset.univ : Finset V).filter (p ∘ e.symm) =
      ((Finset.univ : Finset U).filter p).map e.toEmbedding := by
    ext v
    constructor
    · intro hv
      refine Finset.mem_map.mpr ⟨e.symm v, ?_, e.apply_symm_apply v⟩
      simpa using hv
    · rintro hv
      obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hv
      simpa using hu
  rw [hm, Finset.card_map]

theorem walshRare_normal_card {M k : ℕ}
    (e : Fin M ⊕ Fin k ≃ Fin (M+k)) (u : Fin M ⊕ Fin k → Fin 4) :
    (alignedNormalRare (u ∘ e.symm)).card = (alignedNormalRare u).card :=
  walsh_card_filter_comp e (fun i => u i = 3)

theorem walshRare_opposite_card {M k : ℕ}
    (e : Fin M ⊕ Fin k ≃ Fin (M+k)) (v : Fin M ⊕ Fin k → Fin 3) :
    (alignedOppositeRare (v ∘ e.symm)).card = (alignedOppositeRare v).card :=
  walsh_card_filter_comp e (fun i => v i = 2)

private theorem walshPrivate_card {M k : ℕ}
    (e : Fin M ⊕ Fin k ≃ Fin (M+k)) (u : Fin M ⊕ Fin k → Fin 4) :
    (alignedNormalPrivate (u ∘ e.symm)).card = (alignedNormalPrivate u).card := by
  rw [walshGlobal_normalPrivate_reindex, Finset.card_map]

/-- The coefficient of a pair of local raw half-words, excluding the normal
rare weights already included in the operand arrays. -/
def walshHalfKernel {M k : ℕ} (normalBits signs : Fin k → Bool)
    (word : AlignedRawHalf M k) : ℤ :=
  (∏ i : Fin M, alignedInnerCoefficient (word.1 (.inl i)) (word.2 (.inl i))) *
    (∏ j : Fin k, alignedOuterCoefficient (normalBits j, signs j)
      (word.1 (.inr j)) (word.2 (.inr j)))

private theorem walshHalfKernel_weight {M k : ℕ} (normalBits signs : Fin k → Bool)
    (word : AlignedRawHalf M k) :
    alignedHalfWordWeight normalBits signs word =
      (2 : ℤ)^((Finset.univ.filter fun i : Fin M => word.1 (.inl i) = 3).card) *
        walshHalfKernel normalBits signs word := by
  rw [alignedHalfWordWeight, walshHalfKernel, mul_assoc]

private theorem walshRare_normal_card_supported {M k : ℕ}
    (normalBits : Fin k → Bool) (word : AlignedRawHalf M k)
    (h : alignedHalfWordSupported normalBits word) :
    (alignedNormalRare word.1).card =
      (Finset.univ.filter fun i : Fin M => word.1 (.inl i) = 3).card := by
  have he : alignedNormalRare word.1 =
      (Finset.univ.filter fun i : Fin M => word.1 (.inl i) = 3).map
        (Function.Embedding.inl : Fin M ↪ Fin M ⊕ Fin k) := by
    ext j
    cases j with
    | inl i => simp [alignedNormalRare]
    | inr i =>
      have hn : word.1 (.inr i) ≠ 3 := by
        rw [h.2.1]
        cases normalBits i <;> decide
      simp [alignedNormalRare, hn]
  rw [he, Finset.card_map]


/-- Decode once and check the rare count on each prescribed physical region. -/
def walshRegionalTranslationGood {M k : ℕ} {Region : Type*}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Q : WalshBandBlock M k)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (cap : Region → ℕ)
    (address shift : Fin M → ZMod 2) : Bool :=
  let e := binaryLocatorIndex M k Q
  ((decodeBinaryAddress e Γ 0 (address + shift)).map fun x =>
    decide (∀ r ∈ regions, ((sites r).filter (fun i =>
      Sum.elim x (0 : Fin k → ZMod 2) (e.symm i) ≠ 0)).card ≤ cap r)).getD false

/-- Evaluate the regional test with the complementary contribution
fixed to zero. Count address additions, elimination work, and region scans,
allowing one unit for each inspected coordinate or cap check. -/
def walshRegionalTranslationGoodWithWork {M k : ℕ} {Region : Type*}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Q : WalshBandBlock M k)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (cap : Region → ℕ)
    (address shift : Fin M → ZMod 2) : Bool × ℕ :=
  let e := binaryLocatorIndex M k Q
  let decoded := binarySolveWithWork M (binaryColumnSplit e Γ).1.col (address + shift)
  let accepted := (decoded.1.map fun x => decide (∀ r ∈ regions,
    ((sites r).filter (fun i =>
      Sum.elim x (0 : Fin k → ZMod 2) (e.symm i) ≠ 0)).card ≤ cap r)).getD false
  (accepted, M + decoded.2 + ∑ r ∈ regions, ((sites r).card + 1))

theorem walshRegionalTranslationGoodWithWork_spec {M k : ℕ} {Region : Type*}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Q : WalshBandBlock M k)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (cap : Region → ℕ)
    (address shift : Fin M → ZMod 2) :
    let tested := walshRegionalTranslationGoodWithWork Γ Q regions sites cap address shift
    tested.1 = walshRegionalTranslationGood Γ Q regions sites cap address shift ∧
      tested.2 ≤ M + (M+1)^3 + regions.card*(M+k+1) := by
  dsimp only [walshRegionalTranslationGoodWithWork, walshRegionalTranslationGood, decodeBinaryAddress]
  obtain ⟨hout, hwork⟩ := binarySolveWithWork_spec M
    (binaryColumnSplit (binaryLocatorIndex M k Q) Γ).1.col (address + shift)
  constructor
  · rw [hout, Matrix.mulVec_zero, sub_zero]
  · apply Nat.add_le_add
    · apply Nat.add_le_add_left
      simpa only [pow_succ, pow_zero, one_mul, Nat.mul_comm] using hwork
    · calc
        _ ≤ ∑ _r ∈ regions, (M+k+1) :=
          Finset.sum_le_sum fun r _ => Nat.add_le_add_right
            (by simpa using (Finset.card_le_univ (sites r))) 1
        _ = _ := by simp

/-- Route one request through the regional shift list with the same
acceptance rule and an explicit bound on the work of the scan. -/
theorem walshRegionalRouteWithWork_spec {M k : ℕ} {Region : Type*}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Q : WalshBandBlock M k)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (cap : Region → ℕ)
    (address : Fin M → ZMod 2) (shifts : List (Fin M → ZMod 2)) :
    let test := walshRegionalTranslationGoodWithWork Γ Q regions sites cap address
    let routed := routeTranslationWithWork test shifts
    routed.1 = routeTranslation shifts
      (fun q => walshRegionalTranslationGood Γ Q regions sites cap q) address ∧
      routed.2 ≤ shifts.length * (M + (M+1)^3 + regions.card*(M+k+1)) := by
  dsimp only
  have hs := routeTranslationWithWork_spec
    (walshRegionalTranslationGoodWithWork Γ Q regions sites cap address) shifts
    (M + (M+1)^3 + regions.card*(M+k+1))
    (fun t _ => (walshRegionalTranslationGoodWithWork_spec Γ Q regions sites cap address t).2)
  refine ⟨hs.1.trans ?_, hs.2⟩
  unfold routeTranslation
  congr 1
  funext t
  exact (walshRegionalTranslationGoodWithWork_spec Γ Q regions sites cap address t).1

/-- Number of binary retained vectors meeting a block's regional caps. -/
def walshRegionalVolume {M k : ℕ} {Region : Type*} (Q : WalshBandBlock M k)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (cap : Region → ℕ) : ℕ :=
  (Finset.univ.filter fun x : Fin M → ZMod 2 => ∀ r ∈ regions,
    ((sites r).filter fun i => Sum.elim x (0 : Fin k → ZMod 2)
      ((binaryLocatorIndex M k Q).symm i) ≠ 0).card ≤ cap r).card



theorem walshRegionalTranslationGood_card {M k : ℕ} {Region : Type*}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Q : WalshBandBlock M k)
    (hgood : goodRestriction (binaryLocatorIndex M k Q) Γ = true)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (cap : Region → ℕ)
    (address : Fin M → ZMod 2) :
    (Finset.univ.filter fun shift =>
      walshRegionalTranslationGood Γ Q regions sites cap address shift = true).card =
        walshRegionalVolume Q regions sites cap := by
  unfold walshRegionalTranslationGood walshRegionalVolume
  dsimp only
  rw [binaryDecodedTranslation_card _ _ hgood]
  congr 1
  ext x
  simp







/-- An accepted regional translation bounds the rare positions of every
supported normal word at its shifted address. -/
theorem walshRegionalTranslatedNormal_cap {M k : ℕ} {Region : Type*}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Q : WalshBandBlock M k)
    (hgood : goodRestriction (binaryLocatorIndex M k Q) Γ = true)
    (normalBits : Fin k → Bool) (word : AlignedRawHalf M k)
    (hs : alignedHalfWordSupported normalBits word)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (cap : Region → ℕ)
    (address shift : Fin M → ZMod 2)
    (haddress : address + shift = walshVectorEquiv M
      (walshRawAddress Γ (word.1 ∘ (binaryLocatorIndex M k Q).symm) 3))
    (haccept : walshRegionalTranslationGood Γ Q regions sites cap address shift = true) :
    ∀ r ∈ regions,
      (alignedNormalRare (word.1 ∘ (binaryLocatorIndex M k Q).symm) ∩ sites r).card ≤ cap r := by
  obtain ⟨bits, hbits⟩ := (alignedHalfWordEquiv normalBits).surjective ⟨word, hs⟩
  have hw : alignedHalfWords normalBits bits = word := congrArg Subtype.val hbits
  subst word
  let e := binaryLocatorIndex M k Q
  have he : address + shift = Γ *ᵥ (Sum.elim (walshVectorEquiv M bits.1)
      (0 : Fin k → ZMod 2) ∘ e.symm) := by
    rw [haddress, walshRawAddress_normal_halfWords, Equiv.apply_symm_apply,
      binaryColumnSplit_mulVec, Matrix.mulVec_zero, add_zero]
    rfl
  unfold walshRegionalTranslationGood at haccept
  dsimp only at haccept
  rw [he, decodeBinaryAddress_correct e Γ hgood] at haccept
  simp only [Option.map_some, Option.getD_some, decide_eq_true_eq] at haccept
  intro r hr
  have hsites :
      alignedNormalRare ((alignedHalfWords normalBits bits).1 ∘ e.symm) ∩ sites r =
        (sites r).filter (fun i =>
          Sum.elim (walshVectorEquiv M bits.1) (0 : Fin k → ZMod 2) (e.symm i) ≠ 0) := by
    ext i
    obtain ⟨j, rfl⟩ := e.surjective i
    simp only [Finset.mem_inter, alignedNormalRare, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.comp_apply, Equiv.symm_apply_apply]
    rw [and_comm]
    cases j with
    | inl j =>
      cases hb : bits.1 j <;> simp [alignedHalfWords, walshVectorEquiv, walshBitEquiv, hb]
    | inr j =>
      cases hb : normalBits j <;> simp [alignedHalfWords, hb]
  rw [hsites]
  exact haccept r hr

/-- In every allowed nonzero term, the two kernel halves pair their
normal and opposite rare sites exactly. -/
theorem walshRawPair_rare_match {R : Type*} [CommRing R] {M k : ℕ}
    (normalL normalR signsL signsR : Fin k → Bool)
    (payload : AlignedRawHalf M k → AlignedRawHalf M k → R) (l r : AlignedRawHalf M k)
    (hnz : alignedRawPairTerm normalL normalR signsL signsR payload l r ≠ 0) :
    alignedOppositeRare l.2 = alignedNormalRare l.1 ∧
    alignedOppositeRare r.2 = alignedNormalRare r.1 := by
  obtain ⟨hl, hr⟩ := alignedRawPairTerm_supported _ _ _ _ _ _ _ hnz
  have matchHalf (bits : Fin k → Bool) (w : AlignedRawHalf M k)
      (hw : alignedHalfWordSupported bits w) :
      alignedOppositeRare w.2 = alignedNormalRare w.1 := by
    ext i
    simp only [alignedOppositeRare, alignedNormalRare, Finset.mem_filter,
      Finset.mem_univ, true_and]
    cases i with
    | inl i =>
      rcases (alignedInnerCoefficient_ne_zero _ _).mp (hw.1 i) with h | h
      · rw [h.1]
        have hn : w.2 (.inl i) ≠ 2 := fun he => by rw [he] at h; omega
        simp [hn]
      · simp [h.1, h.2]
    | inr j =>
      have hn : w.1 (.inr j) ≠ 3 := by
        rw [hw.2.1]
        cases bits j <;> decide
      rcases hw.2.2 j with h | h <;> simp [h, hn]
  exact ⟨matchHalf normalL l hl, matchHalf normalR r hr⟩


/-- Contract a pair using the global arrays in each compatible signed run.
The band contributes zero if a word's own private set is not good. -/
def walshGlobalPairRunTerm {R : Type*} [CommRing R] {M k : ℕ}
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform R M k) (QL QR : WalshBandBlock M k)
    (normalL normalR signsL signsR : Fin k → Bool)
    (l r : AlignedRawHalf M k) (run : ℤ) : R :=
  let eL := (binaryLocatorIndex M k QL).symm
  let eR := (binaryLocatorIndex M k QR).symm
  (↑(walshHalfKernel normalL signsL l * walshHalfKernel normalR signsR r) : R) *
    (walshGlobalOperand false good Γ Ξ left run (l.1 ∘ eL) (r.2 ∘ eR) *
      walshGlobalOperand true good Γ Ξ right run (r.1 ∘ eR) (l.2 ∘ eL))

/-- A nonzero half-kernel forces the phase mask whenever the physical read
has the required private cardinality. -/
theorem walshGlobalOperand_eq_singleton_of_kernel {R : Type*} [CommRing R] {M k : ℕ}
    (rev : Bool) (good : Finset (WalshBandBlock M k)) (Q : WalshBandBlock M k)
    (hQ : Q ∈ good) (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2)) (band : WalshBandTransform R M k)
    (run : ℤ) (normalBits signs : Fin k → Bool) (w : AlignedRawHalf M k)
    (opposite : Fin (M+k) → Fin 3) (hKernel : walshHalfKernel normalBits signs w ≠ 0) :
    let normal := w.1 ∘ (binaryLocatorIndex M k Q).symm
    walshGlobalOperand rev good Γ Ξ band run normal opposite =
      walshGlobalOperand rev {Q} Γ Ξ band run normal opposite := by
  intro normal
  by_cases hc : (alignedNormalPrivate normal).card = M
  · have hSub : Q.val ⊆ alignedNormalPrivate normal := by
      intro x hx
      obtain ⟨j,rfl⟩ := (binaryLocatorIndex M k Q).surjective x
      cases j with
      | inr j => exact (binaryLocatorIndex_right M k Q j hx).elim
      | inl i =>
        have hnz := Finset.prod_ne_zero_iff.mp
          (left_ne_zero_of_mul hKernel) i (Finset.mem_univ i)
        have hn := (alignedInnerCoefficient_ne_zero _ _).mp hnz
        simpa [normal,alignedNormalPrivate,Function.comp_def] using hn.imp And.left And.left
    have hPriv := (Finset.eq_of_subset_of_card_le hSub (hc.trans Q.property.symm).le).symm
    unfold walshGlobalOperand
    rw [walshGlobalRead_eq_singleton_of_private rev good Q hQ Γ Ξ band normal opposite hPriv]
  · simp only [walshGlobalOperand,walshGlobalRead,dif_neg hc]

/-- The two phase-local operands give the same contribution in each signed run. -/
theorem walshGlobalPairRunTerm_eq_singleton {R : Type*} [CommRing R] {M k : ℕ}
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform R M k) (QL QR : WalshBandBlock M k)
    (hL : QL ∈ good) (hR : QR ∈ good)
    (normalL normalR signsL signsR : Fin k → Bool)
    (l r : AlignedRawHalf M k) (run : ℤ) :
    let eL := (binaryLocatorIndex M k QL).symm
    let eR := (binaryLocatorIndex M k QR).symm
    walshGlobalPairRunTerm good Γ Ξ left right QL QR normalL normalR signsL signsR l r run =
      (↑(walshHalfKernel normalL signsL l * walshHalfKernel normalR signsR r) : R) *
        (walshGlobalOperand false {QL} Γ Ξ left run (l.1 ∘ eL) (r.2 ∘ eR) *
          walshGlobalOperand true {QR} Γ Ξ right run (r.1 ∘ eR) (l.2 ∘ eL)) := by
  dsimp only [walshGlobalPairRunTerm]
  by_cases h : walshHalfKernel normalL signsL l * walshHalfKernel normalR signsR r = 0
  · simp [h]
  · rw [walshGlobalOperand_eq_singleton_of_kernel false good QL hL Γ Ξ left run normalL signsL
      l _ (left_ne_zero_of_mul h),
      walshGlobalOperand_eq_singleton_of_kernel true good QR hR Γ Ξ right run normalR signsR
      r _ (right_ne_zero_of_mul h)]

theorem walshGlobalPairRunTerm_sum {R : Type*} [CommRing R] {M k : ℕ}
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform R M k) (QL QR : WalshBandBlock M k)
    (normalL normalR signsL signsR : Fin k → Bool)
    (l r : AlignedRawHalf M k) :
    (∑ run ∈ Finset.Icc (-((M+k : ℕ) : ℤ)) (M+k : ℕ),
      walshGlobalPairRunTerm good Γ Ξ left right QL QR normalL normalR signsL signsR l r run) =
    alignedRawPairTerm normalL normalR signsL signsR
      (walshGlobalPairRead good Γ Ξ left right QL QR) l r := by
  let eL := binaryLocatorIndex M k QL
  let eR := binaryLocatorIndex M k QR
  let uL := l.1 ∘ eL.symm
  let vL := r.2 ∘ eR.symm
  let uR := r.1 ∘ eR.symm
  let vR := l.2 ∘ eL.symm
  let readL := walshGlobalRead false good Γ Ξ left uL vL
  let readR := walshGlobalRead true good Γ Ξ right uR vR
  let kernel := walshHalfKernel normalL signsL l * walshHalfKernel normalR signsR r
  let runs := Finset.Icc (-((M+k : ℕ) : ℤ)) (M+k : ℕ)
  have hrun : walshGlobalRun false uL vL = walshGlobalRun true uR vR ↔
      ((alignedOppositeRare r.2).card : ℤ) - (alignedNormalRare l.1).card =
        ((alignedNormalRare r.1).card : ℤ) - (alignedOppositeRare l.2).card := by
    simp only [uL,vL,uR,vR,walshGlobalRun, Bool.false_eq_true, ite_false, ite_true,
      walshRare_normal_card,walshRare_opposite_card]
  change (∑ run ∈ runs, (kernel : R) *
        (walshGlobalOperand false good Γ Ξ left run uL vL *
          walshGlobalOperand true good Γ Ξ right run uR vR)) = _
  rw [← Finset.mul_sum, walshGlobalOperand_pair_sum good Γ Ξ left right uL uR vL vR runs
    (walshGlobalRun_mem false uL vL)]
  by_cases hL : (alignedNormalPrivate l.1).card = M
  · by_cases hR : (alignedNormalPrivate r.1).card = M
    · by_cases hs : walshGlobalRun false uL vL = walshGlobalRun true uR vR
      · have hallow : alignedRawPairAllowed l r := ⟨hL,hR,hrun.mp hs⟩
        rw [if_pos hs, alignedRawPairTerm, if_pos hallow]
        by_cases hk : kernel = 0
        · have hw : alignedHalfWordWeight normalL signsL l *
              alignedHalfWordWeight normalR signsR r = 0 := by
            rw [walshHalfKernel_weight, walshHalfKernel_weight]
            have he : (2 : ℤ)^((Finset.univ.filter fun i : Fin M => l.1 (.inl i) = 3).card) *
                walshHalfKernel normalL signsL l *
                (2 ^ ((Finset.univ.filter fun i : Fin M => r.1 (.inl i) = 3).card) *
                 walshHalfKernel normalR signsR r) =
                (2^((Finset.univ.filter fun i : Fin M => l.1 (.inl i) = 3).card) *
                 2^((Finset.univ.filter fun i : Fin M => r.1 (.inl i) = 3).card)) * kernel := by
              dsimp [kernel]; ring
            rw [he, hk, mul_zero]
          simp [hk,hw]
        · have hw (normal signs : Fin k → Bool) (w : AlignedRawHalf M k)
              (h : walshHalfKernel normal signs w ≠ 0) :
              alignedHalfWordWeight normal signs w ≠ 0 := by
            rw [walshHalfKernel_weight]
            exact mul_ne_zero (pow_ne_zero _ (by decide)) h
          have hterm : alignedRawPairTerm normalL normalR signsL signsR
              (fun _ _ => (1 : ℤ)) l r ≠ 0 := by
            simp only [alignedRawPairTerm, if_pos hallow, Int.cast_id, mul_one]
            exact mul_ne_zero (hw _ _ _ (left_ne_zero_of_mul hk)) (hw _ _ _ (right_ne_zero_of_mul hk))
          obtain ⟨hl,hr⟩ := alignedRawPairTerm_supported normalL normalR signsL signsR _ l r hterm
          simp only [uL,uR,walshRare_normal_card, walshHalfKernel_weight, Int.cast_mul, Int.cast_pow,
            Int.cast_ofNat, ← walshRare_normal_card_supported normalL l hl,
            ← walshRare_normal_card_supported normalR r hr]
          change (kernel : R) * ((2^(alignedNormalRare l.1).card * readL) *
            (2^(alignedNormalRare r.1).card * readR)) = _
          unfold walshGlobalPairRead
          dsimp only [kernel,readL,readR,uL,vL,uR,vR,eL,eR]
          simp only [Int.cast_mul]
          ring
      · have hn : ¬ alignedRawPairAllowed l r := fun ha => hs (hrun.mpr ha.2.2)
        simp [hs,alignedRawPairTerm,hn]
    · have hn : ¬ alignedRawPairAllowed l r := fun ha => hR ha.2.1
      have hz : readR = 0 := by
        simp only [readR,walshGlobalRead, uR, walshPrivate_card, dif_neg hR]
      by_cases hs : walshGlobalRun false uL vL = walshGlobalRun true uR vR
      · rw [if_pos hs, alignedRawPairTerm, if_neg hn]
        change (kernel : R) * (((2 : R)^(alignedNormalRare uL).card * readL) *
          (2^(alignedNormalRare uR).card * readR)) = _
        simp [hz]
      · simp [hs,alignedRawPairTerm,hn]
  · have hn : ¬ alignedRawPairAllowed l r := fun ha => hL ha.1
    have hz : readL = 0 := by
      simp only [readL,walshGlobalRead,uL,walshPrivate_card,dif_neg hL]
    by_cases hs : walshGlobalRun false uL vL = walshGlobalRun true uR vR
    · rw [if_pos hs, alignedRawPairTerm, if_neg hn]
      change (kernel : R) * (((2 : R)^(alignedNormalRare uL).card * readL) *
        (2^(alignedNormalRare uR).card * readR)) = _
      simp [hz]
    · simp [hs,alignedRawPairTerm,hn]







/-- Shift a physical middle coordinate by adding a binary vector. Reading
through the inverse shift converts an encoded address back to its source. -/
def walshMiddleShift {M : ℕ} (shift : Fin M → ZMod 2) : (Fin M → Bool) ≃ (Fin M → Bool) :=
  (walshVectorEquiv M).trans ((Equiv.addRight shift).trans (walshVectorEquiv M).symm)

theorem walshMiddleShift_address {M : ℕ} (shift : Fin M → ZMod 2) (x : Fin M → Bool) :
    walshVectorEquiv M x + shift =
      walshVectorEquiv M (walshMiddleShift shift x) := by
  simp [walshMiddleShift]


/-- The first accepted regional shift guarantees every crop cap for a
supported word read at the inverse-shifted source address. -/
theorem walshInverseShift_regionalRouted_cap {M k : ℕ} {Region : Type*}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Q : WalshBandBlock M k)
    (hgood : goodRestriction (binaryLocatorIndex M k Q) Γ = true)
    (normalBits : Fin k → Bool) (word : AlignedRawHalf M k)
    (hs : alignedHalfWordSupported normalBits word)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (cap : Region → ℕ)
    (shifts : List (Fin M → ZMod 2)) (i : Fin shifts.length)
    (hroute : let shifted := walshRawAddress Γ (word.1 ∘ (binaryLocatorIndex M k Q).symm) 3
      let source := (walshMiddleShift (shifts.get i)).symm shifted
      routeTranslation shifts
        (fun q shift => walshRegionalTranslationGood Γ Q regions sites cap
          (walshVectorEquiv M q) shift) source = some i.val) :
    ∀ r ∈ regions,
      (alignedNormalRare (word.1 ∘ (binaryLocatorIndex M k Q).symm) ∩ sites r).card ≤ cap r := by
  dsimp only at hroute
  have htest := (List.findIdx?_eq_some_iff_getElem.mp hroute).2.1
  apply walshRegionalTranslatedNormal_cap Γ Q hgood normalBits word hs regions sites cap _ _ _ htest
  rw [walshMiddleShift_address]
  change walshVectorEquiv M ((walshMiddleShift (shifts.get i)) ((walshMiddleShift (shifts.get i)).symm _)) = _
  rw [Equiv.apply_symm_apply]

/-- Populate a translated table by reading the unshifted payload at the
inverse translation of its middle coordinate. -/
def walshTranslatedBand {R : Type*} {M k : ℕ} (band : WalshBandTransform R M k)
    (s t : Fin M → ZMod 2) : WalshBandTransform R M k :=
  fun Q normal freq h => band Q normal freq
    ((walshMiddleShift s).symm h.1, (walshMiddleShift t).symm h.2)

@[simp] theorem walshTranslatedBand_read {R : Type*} {M k : ℕ} (band : WalshBandTransform R M k)
    (s t : Fin M → ZMod 2) (Q : WalshBandBlock M k) (normal freq : Fin k → Bool)
    (x y : Fin M → Bool) :
    walshTranslatedBand band s t Q normal freq (walshMiddleShift s x, walshMiddleShift t y) =
      band Q normal freq (x, y) := by
  simp [walshTranslatedBand]

open Classical in
/-- Enumerating the translated middle entries and keeping their assigned
pair recovers the original middle product once per entry. -/
theorem walshTranslatedBand_routed_sum {R : Type*} [CommRing R] {M k : ℕ}
    (left right : WalshBandTransform R M k) (QL QR : WalshBandBlock M k)
    (normalL normalR freqL freqR : Fin k → Bool)
    (shiftsL shiftsR : List (Fin M → ZMod 2))
    (acceptL acceptR : (Fin M → Bool) → (Fin M → ZMod 2) → Bool)
    (hL : ∀ h, ∃ s ∈ shiftsL, acceptL h s = true)
    (hR : ∀ h, ∃ t ∈ shiftsR, acceptR h t = true) :
    (∑ i : Fin shiftsL.length, ∑ j : Fin shiftsR.length,
      ∑ shifted : (Fin M → Bool) × (Fin M → Bool),
        let s := shiftsL.get i
        let t := shiftsR.get j
        let h := ((walshMiddleShift s).symm shifted.1, (walshMiddleShift t).symm shifted.2)
        if routeTranslation shiftsL acceptL h.1 = some i.val ∧
            routeTranslation shiftsR acceptR h.2 = some j.val then
          walshTranslatedBand left s t QL normalL freqL shifted *
            walshTranslatedBand right s t QR normalR freqR shifted
        else 0) =
    ∑ h, left QL normalL freqL h * right QR normalR freqR h := by
  rw [← sum_routedTranslationPair shiftsL shiftsR (fun h => acceptL h.1) (fun h => acceptR h.2) Finset.univ
    (fun h => left QL normalL freqL h * right QR normalR freqR h)
    (fun h _ => hL h.1) (fun h _ => hR h.2)]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  let e := Equiv.prodCongr (walshMiddleShift (shiftsL.get i)) (walshMiddleShift (shiftsR.get j))
  apply Fintype.sum_equiv e.symm
  intro shifted
  rfl

/-- The route mask gates the translated middle entry independently of
its frequency coordinate. -/
def walshMaskBand {R : Type*} [Zero R] {M k : ℕ} (band : WalshBandTransform R M k)
    (keep : ((Fin M → Bool) × (Fin M → Bool)) → Bool) : WalshBandTransform R M k :=
  fun Q normal freq h => if keep h then band Q normal freq h else 0

/-- Gate a band using its own source block and middle address. -/
def walshMaskBandByBlock {R : Type*} [Zero R] {M k : ℕ}
    (band : WalshBandTransform R M k)
    (keep : WalshBandBlock M k → ((Fin M → Bool) × (Fin M → Bool)) → Bool) :
    WalshBandTransform R M k :=
  fun Q normal freq h => if keep Q h then band Q normal freq h else 0

/-- The two routing tests may travel with the two source operands.
The full contraction only reads supported word pairs, where the source
blocks equal the requested blocks and the two reads share the middle address. -/
theorem walshGlobalPairTerm_splitBlockGates {R : Type*} [CommRing R] {M k : ℕ}
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform R M k) (QL QR : WalshBandBlock M k)
    (hL : QL ∈ good) (hR : QR ∈ good)
    (normalL normalR signsL signsR : Fin k → Bool) (l r : AlignedRawHalf M k)
    (keepL keepR : WalshBandBlock M k → (Fin M → Bool) → Bool) :
    alignedRawPairTerm normalL normalR signsL signsR
      (walshGlobalPairRead good Γ Ξ
        (walshMaskBandByBlock left (fun Q h => keepL Q h.1))
        (walshMaskBandByBlock right (fun Q h => keepR Q h.2)) QL QR) l r =
    alignedRawPairTerm normalL normalR signsL signsR
      (walshGlobalPairRead good Γ Ξ
        (walshMaskBand left (fun h => keepL QL h.1 && keepR QR h.2)) right QL QR) l r := by
  classical
  by_cases hs : alignedHalfWordSupported normalL l ∧ alignedHalfWordSupported normalR r
  · obtain ⟨a, ha⟩ := (alignedHalfWordEquiv normalL).surjective ⟨l, hs.1⟩
    obtain ⟨b, hb⟩ := (alignedHalfWordEquiv normalR).surjective ⟨r, hs.2⟩
    have hal : alignedHalfWords normalL a = l := congrArg Subtype.val ha
    have hbr : alignedHalfWords normalR b = r := congrArg Subtype.val hb
    rw [← hal, ← hbr]
    unfold alignedRawPairTerm
    simp only [walshGlobalPairRead_halfWords good Γ Ξ _ _ QL QR hL hR, walshMaskBandByBlock,
      walshMaskBand]
    split <;> simp_all only [Bool.and_eq_true]
    split_ifs <;> simp_all
  · have hZero (payload : AlignedRawHalf M k → AlignedRawHalf M k → R) :
        alignedRawPairTerm normalL normalR signsL signsR payload l r = 0 :=
      not_not.mp (fun h => hs (alignedRawPairTerm_supported _ _ _ _ _ _ _ h))
    rw [hZero, hZero]

/-- Keep a shifted middle address precisely for the pair selected at
its original middle address. -/
def walshKeepTranslation {M k : ℕ}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (QL QR : WalshBandBlock M k)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (capL capR : ℕ) (shifted : (Fin M → Bool) × (Fin M → Bool)) : Bool :=
      decide (routeTranslation shiftsL
        (fun q shift => binaryTranslationGood (binaryLocatorIndex M k QL) Γ 0
          (walshVectorEquiv M q) capL shift) ((walshMiddleShift (shiftsL.get i)).symm shifted.1) = some i.val ∧
        routeTranslation shiftsR
        (fun q shift => binaryTranslationGood (binaryLocatorIndex M k QR) Γ 0
          (walshVectorEquiv M q) capR shift) ((walshMiddleShift (shiftsR.get j)).symm shifted.2) = some j.val)

/-- Translate and transform a band, then apply the first-accept gate
indexed by the block read on this operand's own axis. -/
def walshRegionalSourceGatedBand {R : Type*} [CommRing R] {M k : ℕ} {Region : Type*}
    (right : Bool) (band : WalshBandTransform R M k)
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (cap : Region → ℕ) :
    WalshBandTransform R M k :=
  walshMaskBandByBlock
    (walshTranslatedBand (walshTransformBand band) (shiftsL.get i) (shiftsR.get j))
    (fun Q h =>
      if right then
        decide (routeTranslation shiftsR
          (fun q shift => walshRegionalTranslationGood Γ Q regions sites cap (walshVectorEquiv M q) shift)
          ((walshMiddleShift (shiftsR.get j)).symm h.2) = some j.val)
      else
        decide (routeTranslation shiftsL
          (fun q shift => walshRegionalTranslationGood Γ Q regions sites cap (walshVectorEquiv M q) shift)
          ((walshMiddleShift (shiftsL.get i)).symm h.1) = some i.val))


def walshKeepRegionalTranslation {M k : ℕ} {Region : Type*}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (QL QR : WalshBandBlock M k)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (capL capR : Region → ℕ) (shifted : (Fin M → Bool) × (Fin M → Bool)) : Bool :=
      decide (routeTranslation shiftsL
        (fun q shift => walshRegionalTranslationGood Γ QL regions sites
          capL (walshVectorEquiv M q) shift) ((walshMiddleShift (shiftsL.get i)).symm shifted.1) = some i.val ∧
        routeTranslation shiftsR
        (fun q shift => walshRegionalTranslationGood Γ QR regions sites
          capR (walshVectorEquiv M q) shift) ((walshMiddleShift (shiftsR.get j)).symm shifted.2) = some j.val)

/-- With the routing test in the left band table, any surviving raw term
automatically satisfies both normal caps. -/
theorem walshMaskedRegionalTranslatedPair_caps {R : Type*} [CommRing R] {M k : ℕ} {Region : Type*}
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform R M k) (QL QR : WalshBandBlock M k)
    (hL : QL ∈ good) (hR : QR ∈ good)
    (hgL : goodRestriction (binaryLocatorIndex M k QL) Γ = true)
    (hgR : goodRestriction (binaryLocatorIndex M k QR) Γ = true)
    (normalL normalR signsL signsR : Fin k → Bool) (l r : AlignedRawHalf M k)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (capL capR : Region → ℕ) :
    let s := shiftsL.get i
    let t := shiftsR.get j
    let keep := walshKeepRegionalTranslation Γ QL QR shiftsL shiftsR i j regions sites capL capR
    alignedRawPairTerm normalL normalR signsL signsR
        (walshGlobalPairRead good Γ Ξ (walshMaskBand (walshTranslatedBand left s t) keep)
          (walshTranslatedBand right s t) QL QR) l r ≠ 0 →
      (∀ u ∈ regions, (alignedNormalRare (l.1 ∘ (binaryLocatorIndex M k QL).symm) ∩ sites u).card ≤ capL u) ∧
      (∀ u ∈ regions, (alignedNormalRare (r.1 ∘ (binaryLocatorIndex M k QR).symm) ∩ sites u).card ≤ capR u) := by
  dsimp only
  intro hnz
  obtain ⟨hl, hr⟩ := alignedRawPairTerm_supported _ _ _ _ _ _ _ hnz
  obtain ⟨a, ha⟩ := (alignedHalfWordEquiv normalL).surjective ⟨l, hl⟩
  obtain ⟨b, hb⟩ := (alignedHalfWordEquiv normalR).surjective ⟨r, hr⟩
  have hal : alignedHalfWords normalL a = l := congrArg Subtype.val ha
  have hbr : alignedHalfWords normalR b = r := congrArg Subtype.val hb
  rw [← hal, ← hbr] at hnz
  simp only [alignedRawPairTerm] at hnz
  split at hnz
  · rw [walshGlobalPairRead_halfWords good Γ Ξ _ _ QL QR hL hR] at hnz
    simp only [walshMaskBand, walshKeepRegionalTranslation, decide_eq_true_eq] at hnz
    split_ifs at hnz with hroute
    · have hc := hroute
      rw [← hal, ← hbr]
      constructor
      · apply walshInverseShift_regionalRouted_cap Γ QL hgL normalL _ _ regions sites capL shiftsL i
        · simpa only [walshRawAddress_normal_halfWords] using hc.1
        · exact (alignedHalfWordEquiv normalL a).property
      · apply walshInverseShift_regionalRouted_cap Γ QR hgR normalR _ _ regions sites capR shiftsR j
        · simpa only [walshRawAddress_normal_halfWords] using hc.2
        · exact (alignedHalfWordEquiv normalR b).property
    · simp at hnz
  · exact (hnz rfl).elim


/-- One translation request for every good block and every physical half-address. -/
def walshTranslationRequests {M k : ℕ} (good : Finset (WalshBandBlock M k)) :
    Finset (WalshBandBlock M k × (Fin M → Bool)) :=
  good ×ˢ Finset.univ


/-- The same deterministically constructed list serves both operands and
all normal and frequency keys. -/
def walshTranslationList {M k : ℕ} (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (cap requestBits : ℕ) :
    List (Fin M → ZMod 2) :=
  binaryTranslationCover M cap requestBits (walshTranslationRequests good)
    (fun q shift => binaryTranslationGood (binaryLocatorIndex M k q.1) Γ 0
      (walshVectorEquiv M q.2) cap shift)




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open scoped Matrix

/-- Rank a binary word by its explicit base-two digit representation. -/
def walshWordIndex (n : ℕ) : (Fin n → Bool) ≃ Fin (2^n) :=
  (Equiv.arrowCongr (Equiv.refl (Fin n)) finTwoEquiv.symm).trans finFunctionFinEquiv

/-- Embed ranked genuine addresses into a larger Walsh address space. -/
def embedWalshAddress {A H : Type*} {used capacity : ℕ}
    (rank : A ≃ Fin used) (layout : H ≃ Fin capacity) (fit : used ≤ capacity) : A ↪ H where
  toFun a := layout.symm (Fin.castLE fit (rank a))
  inj' := fun _ _ h => rank.injective (Fin.ext
    (congrArg (fun i : Fin capacity => i.val) (layout.symm.injective h)))

/-- Decode the same ranked addresses, returning no input at padding. -/
def decodeWalshAddress {A H : Type*} {used capacity : ℕ}
    (rank : A ≃ Fin used) (layout : H ≃ Fin capacity) (h : H) : Option A :=
  let i := layout h
  if hi : i.val < used then some (rank.symm ⟨i.val,hi⟩) else none

theorem decodeWalshAddress_correct {A H : Type*} {used capacity : ℕ}
    (rank : A ≃ Fin used) (layout : H ≃ Fin capacity) (fit : used ≤ capacity)
    (a : A) (h : H) :
    decodeWalshAddress rank layout h = some a ↔ embedWalshAddress rank layout fit a = h := by
  unfold decodeWalshAddress
  change (if hi : (layout h).val < used then some (rank.symm ⟨(layout h).val,hi⟩) else none) =
      some a ↔ _
  by_cases hi : (layout h).val < used
  · rw [dif_pos hi, Option.some.injEq]
    constructor
    · intro he
      apply layout.injective
      change layout (layout.symm _) = layout h
      rw [Equiv.apply_symm_apply]
      exact Fin.ext (congrArg (fun i : Fin used => i.val) (rank.symm_apply_eq.mp he).symm)
    · intro he
      apply rank.injective
      rw [Equiv.apply_symm_apply]
      apply Fin.ext
      have hh := congrArg layout he
      change layout (layout.symm _) = layout h at hh
      rw [Equiv.apply_symm_apply] at hh
      exact (congrArg Fin.val hh).symm
  · rw [dif_neg hi]
    constructor
    · intro he
      cases he
    · intro he
      have hh := congrArg layout he
      change layout (layout.symm _) = layout h at hh
      rw [Equiv.apply_symm_apply] at hh
      exact (hi ((congrArg Fin.val hh) ▸ (rank a).isLt)).elim

/-- The rare bits on the two sides jointly encode the padded middle index. -/
def walshMiddleLayout (M : ℕ) :
    ((Fin M → Bool) × (Fin M → Bool)) ≃ Fin (2^M * 2^M) :=
  (Equiv.prodCongr (walshWordIndex M) (walshWordIndex M)).trans finProdFinEquiv

/-- Rank a middle coordinate and residue as one contiguous address. -/
def walshMiddleRank {K : Type*} {inner d : ℕ} [NeZero d]
    (rank : K ≃ Fin inner) : (K × ZMod d) ≃ Fin (inner*d) :=
  (Equiv.prodCongr rank (ZMod.finEquiv d).toEquiv.symm).trans finProdFinEquiv

private def walshWordSplit (n : ℕ) : (Fin (n+1) → Bool) ≃ Bool × (Fin n → Bool) where
  toFun f := (f 0, fun i => f i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv f := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  right_inv p := by simp

/-- Materialize both recursive halves once, then combine each pair of entries
by one addition or subtraction. -/
def walshButterfly {R : Type} [CommRing R] :
    (n : ℕ) → ((Fin n → Bool) → R) → Vector R (2^n)
  | 0, input => Vector.ofFn fun p => input ((walshWordIndex 0).symm p)
  | n+1, input =>
    let first := walshButterfly n (fun x => input (Fin.cons false x))
    let second := walshButterfly n (fun x => input (Fin.cons true x))
    Vector.ofFn fun p =>
      let word := (walshWordIndex (n+1)).symm p
      let tail := walshWordIndex n (fun i => word i.succ)
      if word 0 then first.get tail - second.get tail
      else first.get tail + second.get tail

private theorem binaryWalsh_cons {R : Type} [CommRing R] {n : ℕ}
    (b : Bool) (x : Fin n → Bool) (p : Fin (n+1) → Bool) :
    (binaryWalsh (Fin.cons b x) p : R) =
      (if b && p 0 then -1 else 1) * binaryWalsh x (fun i => p i.succ) := by
  simp [binaryWalsh, Fin.prod_univ_succ]

theorem walshButterfly_get {R : Type} [CommRing R] (n : ℕ)
    (input : (Fin n → Bool) → R) (p : Fin n → Bool) :
    (walshButterfly n input).get (walshWordIndex n p) = ∑ x, binaryWalsh x p * input x := by
  induction n with
  | zero =>
    simp only [walshButterfly, alignedVector_get_ofFn, Equiv.symm_apply_apply]
    rw [Fintype.sum_unique]
    simp [binaryWalsh]
    exact congrArg input (Subsingleton.elim _ _)
  | succ n ih =>
    simp only [walshButterfly, alignedVector_get_ofFn, Equiv.symm_apply_apply, ih]
    let f (x : Fin (n+1) → Bool) := (binaryWalsh x p : R) * input x
    have hsum : (∑ x : Bool × (Fin n → Bool), f ((walshWordSplit n).symm x)) = ∑ x, f x :=
      Equiv.sum_comp (walshWordSplit n).symm f
    change _ = ∑ x, f x
    rw [← hsum, Fintype.sum_prod_type, Fintype.sum_bool]
    cases hp : p 0 <;>
      simp [f, walshWordSplit, binaryWalsh_cons, hp, Finset.sum_neg_distrib, sub_eq_add_neg, add_comm]

/-- Count the additions and subtractions in the butterfly, excluding input
loads and indexing. -/
def walshButterflyArithmetic : ℕ → ℕ
  | 0 => 0
  | n+1 => 2 * walshButterflyArithmetic n + 2^(n+1)




/-- Middle addresses have two binary words. The transform for each address
is stored separately, so all requests can reuse it. -/
def walshMiddleIndex (M : ℕ) :
    ((Fin M → Bool) × (Fin M → Bool)) ≃ Fin (2^M * 2^M) :=
  (Equiv.prodCongr (walshWordIndex M) (walshWordIndex M)).trans finProdFinEquiv

def walshOperandTable {R : Type} [CommRing R] (M k : ℕ)
    (operand : ((Fin M → Bool) × (Fin M → Bool)) → (Fin k → Bool) → R) :
    Vector (Vector R (2^k)) (2^M * 2^M) :=
  Vector.ofFn fun i => walshButterfly k (operand ((walshMiddleIndex M).symm i))

theorem walshOperandTable_get {R : Type} [CommRing R] (M k : ℕ)
    (operand : ((Fin M → Bool) × (Fin M → Bool)) → (Fin k → Bool) → R)
    (h : (Fin M → Bool) × (Fin M → Bool)) (p : Fin k → Bool) :
    ((walshOperandTable M k operand).get (walshMiddleIndex M h)).get (walshWordIndex k p) =
      ∑ x, binaryWalsh x p * operand h x := by
  simp only [walshOperandTable, alignedVector_get_ofFn, Equiv.symm_apply_apply, walshButterfly_get]

/-- Store a Walsh table for each normal address of each allocated block.
The number of allocated blocks is supplied by the band layout. -/
def walshBandTables {R : Type} [CommRing R] (blocks M k : ℕ)
    (input : Fin blocks → (Fin k → Bool) →
      ((Fin M → Bool) × (Fin M → Bool)) → (Fin k → Bool) → R) :
    Vector (Vector (Vector (Vector R (2^k)) (2^M * 2^M)) (2^k)) blocks :=
  Vector.ofFn fun block =>
    Vector.ofFn fun normal =>
      walshOperandTable M k (input block ((walshWordIndex k).symm normal))


/-- Store the first accepted shift once for each address of a block. -/
def walshRegionalRouteTable {M k : ℕ} {Region : Type*}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Q : WalshBandBlock M k)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (cap : Region → ℕ)
    (shifts : List (Fin M → ZMod 2)) : Vector (Option ℕ) (2^M) :=
  Vector.ofFn fun i =>
    (APSP.PriceCertificate.routeTranslationWithWork (walshRegionalTranslationGoodWithWork Γ Q regions sites cap
      (walshVectorEquiv M ((walshWordIndex M).symm i))) shifts).1

theorem walshRegionalRouteTable_get {M k : ℕ} {Region : Type*}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Q : WalshBandBlock M k)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (cap : Region → ℕ)
    (shifts : List (Fin M → ZMod 2)) (h : Fin M → Bool) :
    (walshRegionalRouteTable Γ Q regions sites cap shifts).get (walshWordIndex M h) =
      APSP.PriceCertificate.routeTranslation shifts
        (fun q shift => walshRegionalTranslationGood Γ Q regions sites cap
          (walshVectorEquiv M q) shift) h := by
  simp only [walshRegionalRouteTable, alignedVector_get_ofFn, Equiv.symm_apply_apply]
  exact (walshRegionalRouteWithWork_spec Γ Q regions sites cap (walshVectorEquiv M h) shifts).1

/-- The mask for one translated band reads two cached source routes. -/
def walshCachedTranslationMask {M : ℕ}
    (routesL routesR : Vector (Option ℕ) (2^M))
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (h : (Fin M → Bool) × (Fin M → Bool)) : Bool :=
  decide (routesL.get (walshWordIndex M ((walshMiddleShift (shiftsL.get i)).symm h.1)) = some i.val ∧
    routesR.get (walshWordIndex M ((walshMiddleShift (shiftsR.get j)).symm h.2)) = some j.val)

theorem walshCachedTranslationMask_correct {M k : ℕ} {Region : Type*}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (QL QR : WalshBandBlock M k)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (capL capR : Region → ℕ) :
    walshCachedTranslationMask (walshRegionalRouteTable Γ QL regions sites capL shiftsL)
      (walshRegionalRouteTable Γ QR regions sites capR shiftsR) shiftsL shiftsR i j =
        walshKeepRegionalTranslation Γ QL QR shiftsL shiftsR i j regions sites capL capR := by
  funext h
  simp only [walshCachedTranslationMask, walshRegionalRouteTable_get, walshKeepRegionalTranslation]

/-- Materialize the translated and masked Walsh operand at one block.
Route lookups use the cached source addresses for every normal row. -/
def walshCachedRegionalOperandTable {R : Type} [CommRing R] {M k : ℕ}
    (band : WalshBandTransform R M k) (Q : WalshBandBlock M k)
    (routesL routesR : Vector (Option ℕ) (2^M))
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length) :
    Vector (Vector (Vector R (2^k)) (2^M * 2^M)) (2^k) :=
  let masked := walshMaskBand (walshTranslatedBand band (shiftsL.get i) (shiftsR.get j))
    (walshCachedTranslationMask routesL routesR shiftsL shiftsR i j)
  Vector.ofFn fun normal =>
    walshOperandTable M k (fun h freq => masked Q ((walshWordIndex k).symm normal) freq h)

theorem walshCachedRegionalOperandTable_get {R : Type} [CommRing R] {M k : ℕ}
    {Region : Type*} (band : WalshBandTransform R M k)
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Q QL QR : WalshBandBlock M k)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (capL capR : Region → ℕ)
    (normal freq : Fin k → Bool) (h : (Fin M → Bool) × (Fin M → Bool)) :
    let routesL := walshRegionalRouteTable Γ QL regions sites capL shiftsL
    let routesR := walshRegionalRouteTable Γ QR regions sites capR shiftsR
    (((walshCachedRegionalOperandTable band Q routesL routesR shiftsL shiftsR i j).get
      (walshWordIndex k normal)).get (walshMiddleIndex M h)).get (walshWordIndex k freq) =
      walshTransformBand
        (walshMaskBand (walshTranslatedBand band (shiftsL.get i) (shiftsR.get j))
          (walshKeepRegionalTranslation Γ QL QR shiftsL shiftsR i j regions sites capL capR))
        Q normal freq h := by
  simp only [walshCachedRegionalOperandTable, alignedVector_get_ofFn, Equiv.symm_apply_apply,
    walshOperandTable_get, walshCachedTranslationMask_correct, walshTransformBand]


/-- Read materialized block tables using the indices expected by the
global operand encoder. The table family can be shared across lookups. -/
def walshIndexedOperandBand {R : Type} {M k : ℕ}
    (tables : WalshBandBlock M k →
      Vector (Vector (Vector R (2^k)) (2^M * 2^M)) (2^k)) : WalshBandTransform R M k :=
  fun Q normal freq h => (((tables Q).get (walshWordIndex k normal)).get
    (walshMiddleIndex M h)).get (walshWordIndex k freq)


/-- Allocate the cached operand tables in block slots and read them
through the catalog lookup supplied by the band layout. -/
def walshCachedRegionalCatalogBand {R : Type} [CommRing R] {M k blocks : ℕ}
    (band : WalshBandTransform R M k) (block : Fin blocks → WalshBandBlock M k)
    (slot : WalshBandBlock M k → Option (Fin blocks))
    (routesL routesR : Vector (Option ℕ) (2^M))
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length) :
    WalshBandTransform R M k :=
  let stored := Vector.ofFn fun u =>
    walshCachedRegionalOperandTable band (block u) routesL routesR shiftsL shiftsR i j
  fun Q normal freq h =>
    match slot Q with
    | none => 0
    | some u => ((((stored.get u).get (walshWordIndex k normal)).get
      (walshMiddleIndex M h)).get (walshWordIndex k freq))

theorem walshCachedRegionalCatalogOperand_correct {R : Type} [CommRing R] {M k blocks : ℕ}
    {Region : Type*} (reverseMiddle : Bool) (good : Finset (WalshBandBlock M k))
    (band : WalshBandTransform R M k) (block : Fin blocks → WalshBandBlock M k)
    (slot : WalshBandBlock M k → Option (Fin blocks))
    (hslot : ∀ Q ∈ good, ∃ u, slot Q = some u ∧ block u = Q)
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (QL QR : WalshBandBlock M k)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (capL capR : Region → ℕ)
    (run : ℤ) (normal : Fin (M+k) → Fin 4) (opposite : Fin (M+k) → Fin 3) :
    let routesL := walshRegionalRouteTable Γ QL regions sites capL shiftsL
    let routesR := walshRegionalRouteTable Γ QR regions sites capR shiftsR
    walshGlobalOperand reverseMiddle good Γ Ξ
      (walshCachedRegionalCatalogBand band block slot routesL routesR shiftsL shiftsR i j)
      run normal opposite =
    walshGlobalOperand reverseMiddle good Γ Ξ
      (walshTransformBand
        (walshMaskBand (walshTranslatedBand band (shiftsL.get i) (shiftsR.get j))
          (walshKeepRegionalTranslation Γ QL QR shiftsL shiftsR i j regions sites capL capR)))
      run normal opposite := by
  dsimp only
  apply walshGlobalOperand_congr_on
  intro Q hQ
  obtain ⟨u, hu, hblock⟩ := hslot Q hQ
  funext n f h
  simp only [walshCachedRegionalCatalogBand, hu, alignedVector_get_ofFn, hblock]
  exact walshCachedRegionalOperandTable_get band Γ Q QL QR shiftsL shiftsR i j
    regions sites capL capR n f h


/-- The integer-ring Walsh design can reuse materialized operand transforms
at both of its frequency locators. -/
def walshButterflyMatrixContraction {R : Type} [CommRing R] {M k : ℕ}
    (normalL normalR aL aR : Fin k → Bool)
    (ΓL ΓR : Matrix (Fin M) (Fin M) (ZMod 2)) (ΞL ΞR : Matrix (Fin k) (Fin k) (ZMod 2))
    (left right : ((Fin M → Bool) × (Fin M → Bool)) → (Fin k → Bool) → R) : R :=
  let leftTable := walshOperandTable M k left
  let rightTable := walshOperandTable M k right
  let locate {n : ℕ} (G : Matrix (Fin n) (Fin n) (ZMod 2)) (p : Fin n → Bool) :=
    (walshVectorEquiv n).symm (G *ᵥ walshVectorEquiv n p)
  let middle (h : (Fin M → Bool) × (Fin M → Bool)) := (locate ΓL h.1, locate ΓR h.2)
  let freqL := locate ΞR
  let freqR := locate ΞL
  let signsL := (walshVectorEquiv k).symm (ΞLᵀ *ᵥ walshVectorEquiv k aR)
  let signsR := (walshVectorEquiv k).symm (ΞRᵀ *ᵥ walshVectorEquiv k aL)
  ∑ l, ∑ r, alignedRawPairTerm normalL normalR signsL signsR (fun l r =>
    let h := walshMiddleIndex M (middle (alignedRareBits l, alignedRareBits r))
    (leftTable.get h).get (walshWordIndex k (freqL (alignedFrequencyBits r))) *
      (rightTable.get h).get (walshWordIndex k (freqR (alignedFrequencyBits l)))) l r





/-- Rank middle vertices by their offset from the start of the block.
The last block is truncated at `n`, and a block past `n` is empty. -/
def blockMajorMiddleRank (n blockSize block : ℕ) :
    ((Finset.range n).filter
      (fun k => block*blockSize ≤ k ∧ k < (block+1)*blockSize) : Finset ℕ) ≃
      Fin (min blockSize (n-block*blockSize)) := by
  let first := block*blockSize
  let count := min blockSize (n-first)
  have hend : (block+1)*blockSize = first+blockSize := by
    simp [first, Nat.add_mul]
  have interval (k : ℕ) :
      k ∈ (Finset.range n).filter (fun k => block*blockSize ≤ k ∧ k < (block+1)*blockSize) ↔
        first ≤ k ∧ k-first < count := by
    simp only [Finset.mem_filter, Finset.mem_range, hend, count, lt_min_iff]
    change k < n ∧ first ≤ k ∧ k < first+blockSize ↔
      first ≤ k ∧ k-first < blockSize ∧ k-first < n-first
    omega
  refine ⟨fun k => ⟨k.val-first, ((interval k.val).1 k.property).2⟩,
    fun a => ⟨first+a.val, (interval _).2 ⟨by omega, by
      have ha : a.val < count := a.isLt
      omega⟩⟩, ?_, ?_⟩
  · intro k
    apply Subtype.ext
    have hk := ((interval k.val).1 k.property).1
    change first + (k.val-first) = k.val
    omega
  · intro a
    apply Fin.ext
    change first + a.val - first = a.val
    omega

/-- A single padded shape serves all blocks and all positive trial
moduli bounded by the schedule's largest modulus. -/
def fullFoldAddressShape (n blockSize maxModulus : ℕ) : ℕ × ℕ × ℕ :=
  let side := rationalPowerBlockSize maxModulus 1 2
  (side, Nat.clog 4 (blockSize*maxModulus), Nat.clog 2 (n*side))

theorem fullFoldAddressShape_fits (n blockSize maxModulus inner d : ℕ)
    (hmax : 0 < maxModulus) (hin : inner ≤ blockSize) (hd : d ≤ maxModulus) :
    let (side, M, k) := fullFoldAddressShape n blockSize maxModulus
    0 < side ∧ d ≤ side*side ∧ inner*d ≤ 2^M*2^M ∧ n*side ≤ 2^k := by
  dsimp only [fullFoldAddressShape]
  let side := rationalPowerBlockSize maxModulus 1 2
  let M := Nat.clog 4 (blockSize*maxModulus)
  let k := Nat.clog 2 (n*side)
  have hside : 0 < side := Nat.succ_pos _
  have hsquare : maxModulus ≤ side*side := by
    have hh := Nat.lt_pow_nthRoot_add_one (by decide : (2 : ℕ) ≠ 0) (maxModulus-1)
    change maxModulus-1 < (Nat.nthRoot 2 (maxModulus-1)+1)^2 at hh
    have hb : maxModulus ≤ (Nat.nthRoot 2 (maxModulus-1)+1)^2 := by omega
    simpa [side, rationalPowerBlockSize, pow_two] using hb
  have hmiddle : blockSize*maxModulus ≤ 2^M*2^M := by
    have hh := Nat.le_pow_clog (by decide : 1 < (4 : ℕ)) (blockSize*maxModulus)
    change _ ≤ 4^M at hh
    rwa [show 4^M = 2^M*2^M from (mul_pow (2 : ℕ) 2 M)] at hh
  exact ⟨hside, hd.trans hsquare, (Nat.mul_le_mul hin hd).trans hmiddle,
    Nat.le_pow_clog (by decide) (n*side)⟩




/-- Prepare only the good-set blocks belonging to this physical band.
The layout supplies the enumeration used to store and retrieve those blocks. -/
def walshPrepareGoodBand {R : Type} [CommRing R] {M k : ℕ}
    (good : Finset (WalshBandBlock M k)) (e : Fin good.card ≃ good)
    (source : WalshBandTransform R M k) : WalshBandTransform R M k :=
  let table := walshBandTables good.card M k (fun b normal h a => source (e b).val normal a h)
  fun Q normal freq h =>
    if hQ : Q ∈ good then
      (((table.get (e.symm ⟨Q,hQ⟩)).get (walshWordIndex k normal)).get
        (walshMiddleIndex M h)).get (walshWordIndex k freq)
    else 0




/-- The physical left-band entries obtained from the original cyclic input. -/
noncomputable def cyclicWalshLeftBand {I K : Type} {M k : ℕ}
    (block : Finset K) (A : I → K → ℤ) (d q width : ℕ)
    (middle : ((Fin M → Bool) × (Fin M → Bool)) → Option (block × ZMod d))
    (row : WalshBandBlock M k → (Fin k → Bool) → (Fin k → Bool) → Option (I × Fin width)) :
    WalshBandTransform (AddMonoidAlgebra ℤ (ZMod q)) M k :=
  fun Q normal a h => cyclicWalshLeftOperand block A d q width middle (row Q normal) h a

/-- The physical right-band entries obtained from the original cyclic input. -/
noncomputable def cyclicWalshRightBand {J K : Type} {M k : ℕ}
    (block : Finset K) (B : K → J → ℤ) (d q width height : ℕ)
    (middle : ((Fin M → Bool) × (Fin M → Bool)) → Option (block × ZMod d))
    (col : WalshBandBlock M k → (Fin k → Bool) → (Fin k → Bool) → Option (J × Fin height)) :
    WalshBandTransform (AddMonoidAlgebra ℤ (ZMod q)) M k :=
  fun Q normal a h => cyclicWalshRightOperand block B d q width height middle (col Q normal) h a


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- The low-bit-first signed Walsh prefix. Each stage appends a signed copy
of the preceding prefix. -/
def walshSignPrefix (factor : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, _ => 1
  | k+1, i => if i < 2^k then walshSignPrefix factor k i
      else factor k * walshSignPrefix factor k (i-2^k)


/-- Append one signed copy in an adjacent range. -/
def walshSignExtendBody : Stmt :=
  .for 3 (v 1)
    (.store (v 0 +' v 1 +' v 3) (v 2 *' M (v 0 +' v 3))) ;;
  .set 0 (k 0)


/-- Read one factor per stage. The appended half reuses all signs already
materialized in memory. -/
def walshSignTableBody (pExtend : ℕ) : Stmt :=
  .store (v 0) (k 1) ;;
  .set 3 (k 0) ;;
  .set 4 (k 1) ;;
  .while (v 3 <' v 2)
    (.call pExtend [v 0,v 4,M (v 1 +' v 3)] 5 ;;
      .set 4 (v 4 +' v 4) ;;
      .set 3 (v 3 +' k 1)) ;;
  .set 0 (v 4)

def walshSignTableTime (k : ℕ) : ℕ := 30*2^k+80*k+40





end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Replace two adjacent halves by their pointwise sums and differences.
Both inputs for a pair are loaded before either word is overwritten. -/
def walshButterflyBlockBody : Stmt :=
  .for 2 (v 1)
    (.set 3 (M (v 0 +' v 2)) ;;
      .set 4 (M (v 0 +' v 1 +' v 2)) ;;
      .store (v 0 +' v 2) (v 3 +' v 4) ;;
      .store (v 0 +' v 1 +' v 2) (v 3 -' v 4)) ;;
  .set 0 (k 0)

def walshButterflyBlockTime (width : ℕ) : ℕ := 48*width+20

theorem walshButterflyBlock_meets
    {lim : Limits} {P : Program} {d entry base width : ℕ} {μ : ℕ → ℤ}
    (left right : ℕ → ℤ) (B : ℕ)
    (he : P[entry]? = some walshButterflyBlockBody)
    (hregion : base+width+width ≤ lim.space) (hspace : (lim.space : ℤ) ≤ lim.word)
    (hword : (2 : ℤ)*B ≤ lim.word)
    (hleft : ∀ j < width, μ (base+j) = left j ∧ |left j| ≤ (B : ℤ))
    (hright : ∀ j < width, μ (base+width+j) = right j ∧ |right j| ≤ (B : ℤ)) :
    Meets lim P entry d [base,width] μ (walshButterflyBlockTime width) (fun _ mem =>
      (∀ j < width, mem (base+j) = left j+right j ∧ mem (base+width+j) = left j-right j) ∧
      SameOutside μ mem base (2*width)) := by
  apply Meets.of_body he
  let both (j : ℕ) (mem : ℕ → ℤ) :=
    (∀ i < j, mem (base+i) = left i+right i ∧ mem (base+width+i) = left i-right i) ∧
     SameOutside2 μ mem base j (base+width) j
  have hWidth : (width : ℤ) ≤ lim.word := by omega
  unfold walshButterflyBlockBody walshButterflyBlockTime
  refine Ends.next (48*width+10) (Ends.forScratch [3,4] both width 38
    ⟨by simp,fun _ _ => rfl⟩ ?_ ?_ (by intros; light_side) (by simp) (by simp) hWidth ?_) ?_
  · intro j loc mem hj hInv
    obtain ⟨hDone,hFrame⟩ := hInv
    obtain ⟨hLv,hLw⟩ := hleft j hj
    obtain ⟨hRv,hRw⟩ := hright j hj
    have hLw' := abs_le.mp hLw
    have hRw' := abs_le.mp hRw
    have hReadL : mem (base+j) = left j := by
      rw [hFrame _ ⟨by unfold Outside; omega,by unfold Outside; omega⟩,hLv]
    have hReadR : mem (base+width+j) = right j := by
      rw [hFrame _ ⟨by unfold Outside; omega,by unfold Outside; omega⟩,hRv]
    have hReadLz : mem ((base : ℤ)+(j : ℤ)).toNat = left j := by
      rw [show ((base : ℤ)+(j : ℤ)).toNat = base+j by omega,hReadL]
    have hReadRz : mem ((base : ℤ)+(width : ℤ)+(j : ℤ)).toNat = right j := by
      rw [show ((base : ℤ)+(width : ℤ)+(j : ℤ)).toNat = base+width+j by omega,hReadR]
    light_set (left j) using hReadL,hReadLz,Nat.cast_add
    light_set (right j) using hReadR,hReadRz,Nat.cast_add
    light_store (base+j) (left j+right j) using Nat.cast_add
    light_store (base+width+j) (left j-right j) using Nat.cast_add
    refine ⟨?_,?_⟩
    · intro i hi
      dsimp only
      by_cases hij : i=j
      · subst i
        refine ⟨?_,Function.update_self _ _ _⟩
        rw [Function.update_of_ne (by omega),Function.update_self]
      · obtain ⟨hl,hr⟩ := hDone i (by omega)
        refine ⟨?_,?_⟩
        · rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega),hl]
        · rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega),hr]
    · intro i hi
      dsimp only
      obtain ⟨hlo,hhi⟩ := hi
      unfold Outside at hlo hhi
      rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
      exact hFrame i ⟨by unfold Outside; omega,by unfold Outside; omega⟩
  · intro loc mem h
    obtain ⟨hDone,hFrame⟩ := h
    refine Ends.setTo 0 ⟨hDone,?_⟩ (by light_side) (by light_time)
    intro i hi
    exact hFrame i ⟨by unfold Outside at *; omega,by unfold Outside at *; omega⟩
  · simp only [Expr.cost]
    omega
  · light_time

/-- Execute one butterfly stage over consecutive blocks of size twice the
half width. All blocks use the same arithmetic program. -/
def walshButterflyStageBody (pBlock : ℕ) : Stmt :=
  .set 3 (v 1 +' v 1) ;;
  .for 4 (v 2) (.call pBlock [v 0 +' v 4 *' v 3,v 1] 5) ;;
  .set 0 (k 0)

def walshButterflyStageTime (width blocks : ℕ) : ℕ :=
  blocks*(48*width+50)+25

theorem walshButterflyStage_meets
    {lim : Limits} {P : Program} {d entry pBlock base width blocks : ℕ} {μ : ℕ → ℤ}
    (left right : ℕ → ℕ → ℤ) (B : ℕ)
    (he : P[entry]? = some (walshButterflyStageBody pBlock))
    (hb : P[pBlock]? = some walshButterflyBlockBody)
    (hdepth : d < lim.depth)
    (hregion : base+blocks*(2*width) ≤ lim.space) (hspace : (lim.space : ℤ) ≤ lim.word)
    (hwords : ((2*width : ℕ) : ℤ) ≤ lim.word ∧ (blocks : ℤ) ≤ lim.word)
    (hword : (2 : ℤ)*B ≤ lim.word)
    (hleft : ∀ b < blocks, ∀ j < width, μ (base+b*(2*width)+j) = left b j ∧ |left b j| ≤ (B : ℤ))
    (hright : ∀ b < blocks, ∀ j < width, μ (base+b*(2*width)+width+j) = right b j ∧ |right b j| ≤ (B : ℤ)) :
    Meets lim P entry d [base,width,blocks] μ (walshButterflyStageTime width blocks) (fun _ mem =>
      (∀ b < blocks, ∀ j < width, mem (base+b*(2*width)+j) = left b j+right b j ∧
        mem (base+b*(2*width)+width+j) = left b j-right b j) ∧
      SameOutside μ mem base (blocks*(2*width))) := by
  apply Meets.of_body he
  let stride := 2*width
  let Inv (n : ℕ) (mem : ℕ → ℤ) :=
    (∀ b < n, ∀ j < width, mem (base+b*stride+j) = left b j+right b j ∧
      mem (base+b*stride+width+j) = left b j-right b j) ∧
    SameOutside μ mem base (n*stride)
  change base+blocks*stride ≤ lim.space at hregion
  have hstride : (stride : ℤ) = (width : ℤ)+width := by simp [stride,two_mul]
  unfold walshButterflyStageBody walshButterflyStageTime
  light_set (stride : ℤ) using hstride
  refine Ends.next (blocks*(48*width+50)+10) (Ends.forScratch [5] Inv blocks (48*width+40)
    ⟨by simp,fun _ _ => rfl⟩ ?_ ?_ (by intros; light_side) (by simp) (by simp) hwords.2 ?_) ?_
  · intro b loc mem hb' hInv
    obtain ⟨hDone,hFrame⟩ := hInv
    let start := base+b*stride
    have hbound : (b+1)*stride ≤ blocks*stride := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul,Nat.one_mul] at hbound
    have hreg : start+width+width ≤ lim.space := by
      have hs : stride = width+width := two_mul _
      dsimp [start]
      omega
    have hl (j : ℕ) (hj : j < width) :
        mem (start+j) = left b j ∧ |left b j| ≤ (B : ℤ) := by
      rw [hFrame _ (by unfold Outside; dsimp [start]; omega)]
      exact hleft b hb' j hj
    have hr (j : ℕ) (hj : j < width) :
        mem (start+width+j) = right b j ∧ |right b j| ≤ (B : ℤ) := by
      rw [hFrame _ (by unfold Outside; dsimp [start]; omega)]
      exact hright b hb' j hj
    have he' := walshButterflyBlock_meets (d := d+1) (left b) (right b) B hb hreg hspace hword hl hr
    have hcast : ((start : ℕ) : ℤ) = (base : ℤ)+(b : ℤ)*(stride : ℤ) := by simp [start]
    refine Ends.callTo he' ?_ (by light_side [hcast]) hdepth (by light_time [walshButterflyBlockTime])
    intro ret mem' hPost
    obtain ⟨hArr,hKeep⟩ := hPost
    refine ⟨?_,?_⟩
    · intro b' hb'' j hj
      dsimp only
      by_cases hSame : b'=b
      · subst b'
        exact hArr j hj
      · have hprior : (b'+1)*stride ≤ b*stride := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul,Nat.one_mul] at hprior
        have hs : stride = width+width := two_mul _
        have hLkeep := hKeep (base+b'*stride+j) (by unfold Outside; dsimp [start]; omega)
        have hRkeep := hKeep (base+b'*stride+width+j) (by unfold Outside; dsimp [start]; omega)
        rw [hLkeep,hRkeep]
        exact hDone b' (by omega) j hj
    · intro i hi
      dsimp only
      unfold Outside at hi
      rw [Nat.add_mul,Nat.one_mul] at hi
      have hs : stride = width+width := two_mul _
      rw [hKeep _ (by unfold Outside; dsimp [start]; omega)]
      exact hFrame _ (by unfold Outside; omega)
  · intro loc mem h
    exact Ends.setTo 0 h (by light_side) (by light_time)
  · simp only [Expr.cost]
    have hh := Nat.mul_le_mul_left blocks (show 1+(48*width+40)+7 ≤ 48*width+50 by omega)
    omega
  · light_time

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- The half width doubles after each stage. The block count is the
corresponding descending power of two in a reusable powers table. -/
def walshButterflyLoopBody (pStage : ℕ) : Stmt :=
  .set 3 (k 1) ;;
  .for 4 (v 1)
    (.set 6 (M (v 2 +' (v 1 -' k 1 -' v 4))) ;;
      .call pStage [v 0,v 3,v 6] 5 ;;
      .set 3 (v 3 +' v 3)) ;;
  .set 0 (v 3)

def walshButterflyLoopTime (bits : ℕ) : ℕ :=
  bits*(64*2^bits+110)+25


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Initialize a reusable powers table and run the fixed butterfly
controller on the disjoint arena. -/
def walshButterflyInitBody (pPow pLoop : ℕ) : Stmt :=
  .call pPow [v 2,v 1,k 2] 3 ;;
  .call pLoop [v 0,v 1,v 2] 0

def walshButterflyInitTime (bits : ℕ) : ℕ :=
  powTableTime bits+walshButterflyLoopTime bits+20


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light



/-- Every position in a block belongs to exactly one of the two half-width
address forms used by the stage primitive. -/
theorem walshStageIndex {width blocks i : ℕ} (hw : 0 < width)
    (hi : i < blocks*(2*width)) :
    ∃ b < blocks, ∃ j < width, i = b*(2*width)+j ∨ i = b*(2*width)+width+j := by
  let stride := 2*width
  have hs : 0 < stride := by positivity
  have hb : i/stride < blocks := (Nat.div_lt_iff_lt_mul hs).mpr hi
  have hr := Nat.mod_lt i hs
  have he : i = i/stride*stride + i%stride := by
    rw [Nat.mul_comm, Nat.add_comm, Nat.mod_add_div]
  refine ⟨i/stride, hb, ?_⟩
  by_cases hl : i%stride < width
  · exact ⟨i%stride, hl, Or.inl he⟩
  · refine ⟨i%stride-width, ?_, Or.inr ?_⟩
    · have hstride : stride = 2*width := rfl
      rw [← hstride] at hi
      clear hi
      have hs' : stride = width+width := two_mul _
      omega
    · change i = i/stride*stride+width+(i%stride-width)
      omega







@[simp]
theorem walshStageLastBlocks {bits stage : ℕ} (hs : stage+1 = bits) :
    (2 : ℕ)^(bits-(stage+1)) = 1 := by
  rw [hs, Nat.sub_self, pow_zero]

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- Appending the last bit adds exactly the contiguous half-table offset. -/
theorem walshWordIndex_snoc {n : ℕ} (word : Fin n → Bool) (b : Bool) :
    (walshWordIndex (n+1) (Fin.snoc word b)).val =
      (walshWordIndex n word).val+(if b then 2^n else 0) := by
  simp only [walshWordIndex, Equiv.trans_apply, Equiv.arrowCongr_apply, Equiv.refl_symm,
    Equiv.refl_apply, finFunctionFinEquiv_apply, Function.comp_apply, Fin.sum_univ_castSucc,
    Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
  cases b <;> simp [finTwoEquiv]

private def walshWordSnocEquiv (n : ℕ) : ((Fin n → Bool) × Bool) ≃ (Fin (n+1) → Bool) where
  toFun p := Fin.snoc p.1 p.2
  invFun f := (fun i => f i.castSucc, f (Fin.last n))
  left_inv p := by simp
  right_inv f := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

/-- The same Walsh transform can be computed from two contiguous halves.
This is the recurrence for the increasing-stride in-place butterfly. -/
theorem walshContiguousButterfly_get {R : Type} [CommRing R] (n : ℕ)
    (input : (Fin (n+1) → Bool) → R) (word : Fin n → Bool) (high : Bool) :
    (walshButterfly (n+1) input).get (walshWordIndex (n+1) (Fin.snoc word high)) =
      let lo := (walshButterfly n (fun x => input (Fin.snoc x false))).get (walshWordIndex n word)
      let hi := (walshButterfly n (fun x => input (Fin.snoc x true))).get (walshWordIndex n word)
      if high then lo-hi else lo+hi := by
  simp only [walshButterfly_get]
  let f := fun x : Fin (n+1) → Bool => (binaryWalsh x (Fin.snoc word high) : R)*input x
  change (∑ x, f x) = _
  rw [← Equiv.sum_comp (walshWordSnocEquiv n) f, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, f, walshWordSnocEquiv, Equiv.coe_fn_mk,
    binaryWalsh, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  cases high <;> simp [Finset.sum_add_distrib, sub_eq_add_neg, add_comm]

/-- The contiguous recurrence in natural-address form for one transformed block. -/
def walshAddressValue {R : Type} [CommRing R] (n : ℕ) (input : ℕ → R)
    (frequency : Fin (2^n)) : R :=
  (walshButterfly n (fun x => input (walshWordIndex n x).val)).get frequency

theorem walshAddressValue_step {R : Type} [CommRing R] (n : ℕ) (input : ℕ → R)
    (frequency : Fin (2^n)) (high : Bool) :
    walshAddressValue (n+1) input
      ⟨frequency.val+(if high then 2^n else 0), by
        rw [pow_succ]; cases high <;> simp <;> omega⟩ =
      if high then walshAddressValue n input frequency -
        walshAddressValue n (fun k => input (k+2^n)) frequency
      else walshAddressValue n input frequency +
        walshAddressValue n (fun k => input (k+2^n)) frequency := by
  let word := (walshWordIndex n).symm frequency
  have hfrequency : walshWordIndex n word = frequency := Equiv.apply_symm_apply _ _
  have hindex : walshWordIndex (n+1) (Fin.snoc word high) =
      ⟨frequency.val+(if high then 2^n else 0), by
        rw [pow_succ]; cases high <;> simp <;> omega⟩ := by
    apply Fin.ext
    rw [walshWordIndex_snoc, hfrequency]
  unfold walshAddressValue
  rw [← hindex, walshContiguousButterfly_get]
  simp [walshWordIndex_snoc, hfrequency]

/-- The value at a block-local frequency after transforming each block of width `2^n`. -/
def walshBlockValue {R : Type} [CommRing R] (n : ℕ) (input : ℕ → R)
    (block : ℕ) (frequency : Fin (2^n)) : R :=
  walshAddressValue n (fun k => input (block * 2^n + k)) frequency

@[simp] theorem walshBlockValue_zero {R : Type} [CommRing R] (input : ℕ → R)
    (block : ℕ) (frequency : Fin (2^0)) : walshBlockValue 0 input block frequency = input block := by
  have hfreq : walshWordIndex 0 (fun i => Fin.elim0 i) = frequency := by
    apply Fin.ext
    have h₁ := (walshWordIndex 0 (fun i => Fin.elim0 i)).isLt
    have h₂ := frequency.isLt
    simp only [pow_zero] at h₁ h₂
    omega
  unfold walshBlockValue walshAddressValue
  rw [← hfreq, walshButterfly_get, Fintype.sum_unique]
  simp [binaryWalsh]

theorem walshBlockValue_step {R : Type} [CommRing R] (n : ℕ) (input : ℕ → R)
    (block : ℕ) (frequency : Fin (2^n)) (high : Bool) :
    walshBlockValue (n+1) input block
      ⟨frequency.val+(if high then 2^n else 0), by
        rw [pow_succ]; cases high <;> simp <;> omega⟩ =
      if high then walshBlockValue n input (2*block) frequency -
        walshBlockValue n input (2*block+1) frequency
      else walshBlockValue n input (2*block) frequency +
        walshBlockValue n input (2*block+1) frequency := by
  have hleft (k : ℕ) : block * 2^(n+1) + k = (2*block) * 2^n + k := by
    rw [pow_succ]; ac_rfl
  have hright (k : ℕ) : block * 2^(n+1) + (k + 2^n) = (2*block+1) * 2^n + k := by
    rw [Nat.add_mul, Nat.one_mul, ← hleft]
    ac_rfl
  unfold walshBlockValue
  rw [walshAddressValue_step]
  simp only [hright, hleft]

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- After a stage, each aligned block contains its Walsh transform in
block-local frequency order. All addresses are relative to the table base. -/
def WalshTableSemantics (base bits stage : ℕ) (input mem : ℕ → ℤ) : Prop :=
  ∀ (block : ℕ) (frequency : Fin (2^stage)),
    block*2^stage + frequency.val < 2^bits →
    mem (base + (block*2^stage + frequency.val)) = walshBlockValue stage input block frequency





end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open scoped BigOperators Matrix
open APSP.PriceCertificate

def highNormalWeight {R : Type} [CommRing R]
    (label : Option (Bool × Bool)) (a : Fin 4) : R :=
  alignedNormalForm label (fun x => if x = a then 1 else 0)

def highOppositeWeight {R : Type} [CommRing R]
    (label : Option (Bool × Bool)) (b : Fin 3) : R :=
  alignedOppositeForm label (fun x => if x = b then 1 else 0)

def highWalshKernel {R : Type} [CommRing R]
    (label : Option (Bool × Bool)) (a : Fin 4) (b : Fin 3) : R :=
  match label with
  | none => (alignedInnerCoefficient a b : R)
  | some p => (alignedOuterCoefficient p a b : R)



abbrev WalshSuffixLeaf (L : ℕ) := (Fin L ⊕ Fin L) → Option (Bool × Bool)

abbrev WalshOperandWords (L : ℕ) := (Fin L → Fin 4) × (Fin L → Fin 3)

/-- The left constant-coefficient dictionary applies the normal forms on the
first half of the suffix base and the opposite forms on the second half. -/
noncomputable def highWalshLeftDictionary {R : Type} [CommRing R] {L : ℕ}
    (operand : WalshOperandWords L → R) (leaf : WalshSuffixLeaf L) : R :=
  ∑ raw, operand raw * ((∏ i, highNormalWeight (leaf (.inl i)) (raw.1 i)) *
    (∏ i, highOppositeWeight (leaf (.inr i)) (raw.2 i)))

/-- The right operand supplies the opposite forms on the first half and
the normal forms on the second half. -/
noncomputable def highWalshRightDictionary {R : Type} [CommRing R] {L : ℕ}
    (operand : WalshOperandWords L → R) (leaf : WalshSuffixLeaf L) : R :=
  ∑ raw, operand raw * ((∏ i, highOppositeWeight (leaf (.inl i)) (raw.2 i)) *
    (∏ i, highNormalWeight (leaf (.inr i)) (raw.1 i)))

set_option backward.isDefEq.respectTransparency false in
open Classical in
/-- A global leaf filter can be applied either to dictionary products
or to the tensor of letter weights inside the raw-word contraction. -/
theorem highWalshDictionary_filtered_sum {R : Type} [CommRing R] {L : ℕ}
    (left right : WalshOperandWords L → R) (keep : WalshSuffixLeaf L → Prop) [DecidablePred keep] :
    (∑ leaf, if keep leaf then
      highWalshLeftDictionary left leaf * highWalshRightDictionary right leaf else 0) =
    ∑ u : WalshOperandWords L, ∑ v : WalshOperandWords L, left u * right v *
      ∑ leaf, if keep leaf then
        ((∏ i, highNormalWeight (leaf (.inl i)) (u.1 i)) *
          ∏ i, highNormalWeight (leaf (.inr i)) (v.1 i)) *
        ((∏ i, highOppositeWeight (leaf (.inl i)) (v.2 i)) *
          ∏ i, highOppositeWeight (leaf (.inr i)) (u.2 i)) else 0 := by
  let W (leaf : WalshSuffixLeaf L) (u v : WalshOperandWords L) :=
    (left u * ((∏ i, highNormalWeight (leaf (.inl i)) (u.1 i)) *
      (∏ i, highOppositeWeight (leaf (.inr i)) (u.2 i)))) *
    (right v * ((∏ i, highOppositeWeight (leaf (.inl i)) (v.2 i)) *
      (∏ i, highNormalWeight (leaf (.inr i)) (v.1 i))))
  have hs (leaf : WalshSuffixLeaf L) :
      (if keep leaf then
        highWalshLeftDictionary left leaf * highWalshRightDictionary right leaf else 0) =
      ∑ u, ∑ v, if keep leaf then W leaf u v else 0 := by
    by_cases h : keep leaf
    · simp only [h, ite_true, highWalshLeftDictionary, highWalshRightDictionary, W]
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum]
    · simp [h]
  simp_rw [hs, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro leaf _
  by_cases h : keep leaf
  · simp only [h, ite_true, W]
    ac_rfl
  · simp [h]


def highWalshQueryHalf {M k : ℕ} (Q : WalshBandBlock M k)
    (normal signs : Fin k → Bool) : Fin (M+k) → Option (Bool × Bool) :=
  (Sum.elim (fun _ : Fin M => none) (fun j : Fin k => some (normal j,signs j))) ∘
    (binaryLocatorIndex M k Q).symm


private def highWalshRawHalfEquiv {M k : ℕ} (Q : WalshBandBlock M k) :
    AlignedRawHalf M k ≃ WalshOperandWords (M+k) :=
  Equiv.prodCongr
    (Equiv.arrowCongr (binaryLocatorIndex M k Q) (Equiv.refl (Fin 4)))
    (Equiv.arrowCongr (binaryLocatorIndex M k Q) (Equiv.refl (Fin 3)))

private def highWalshRawPairEquiv {M k : ℕ} (QL QR : WalshBandBlock M k) :
    (AlignedRawHalf M k × AlignedRawHalf M k) ≃
      (WalshOperandWords (M+k) × WalshOperandWords (M+k)) :=
  (Equiv.prodCongr (highWalshRawHalfEquiv QL) (highWalshRawHalfEquiv QR)).trans
    ⟨fun p => ((p.1.1,p.2.2),(p.2.1,p.1.2)), fun p => ((p.1.1,p.2.2),(p.2.1,p.1.2)),
      fun _ => rfl, fun _ => rfl⟩



/-- Crop one operand using its own two globally indexed raw words. -/
def highWalshCrop {R : Type} [Zero R] {L : ℕ} (normalCap oppositeCap : ℕ)
    (operand : WalshOperandWords L → R) (word : WalshOperandWords L) : R :=
  if (alignedNormalRare word.1).card ≤ normalCap ∧ (alignedOppositeRare word.2).card ≤ oppositeCap
    then operand word else 0


/-- Reindexing the sites of a query preserves exactly its descendant set. -/
theorem highWalsh_descends_reindex {I : Type} {L : ℕ}
    (position : (Fin L ⊕ Fin L) ≃ I) (query word : I → Option (Bool × Bool)) :
    AlignedDescends (query ∘ position) (word ∘ position) ↔ AlignedDescends query word := by
  constructor
  · intro h i label hi
    have h' := h (position.symm i) label
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at h'
    exact h' hi
  · intro h i label hi
    exact h (position i) label hi


/-- When the query has a private block and a fixed ordinary block, its
descendants are determined by the labels on the private block. -/
def highWalshFixedOuterEquiv {A B I : Type*} (position : A ⊕ B ≃ I)
    (labels : B → Bool × Bool) :
    (A → Option (Bool × Bool)) ≃
      {word // AlignedDescends (Sum.elim (fun _ => none) (some ∘ labels) ∘ position.symm) word} where
  toFun inner := ⟨Sum.elim inner (some ∘ labels) ∘ position.symm, by
    intro i label hi
    obtain ⟨j,rfl⟩ := position.surjective i
    cases j <;> simp at hi ⊢
    exact hi⟩
  invFun word i := word.val (position (.inl i))
  left_inv inner := by
    funext i
    simp
  right_inv word := by
    apply Subtype.ext
    funext i
    obtain ⟨j,rfl⟩ := position.surjective i
    cases j with
    | inl j => simp
    | inr j =>
      have hq : (Sum.elim (fun _ : A => none) (some ∘ labels) ∘ position.symm)
          (position (.inr j)) = some (labels j) := by simp
      simpa using (word.property _ _ hq).symm

/-- The inner-site count agrees with the global count at the same cutoff. -/
theorem highWalshFixedOuterEquiv_count {A B I : Type*} [Fintype A] [Fintype I]
    [DecidableEq I] (position : A ⊕ B ≃ I) (labels : B → Bool × Bool)
    (inner : A → Option (Bool × Bool)) :
    (Finset.univ.filter (fun i =>
      (Sum.elim (fun _ => none) (some ∘ labels) ∘ position.symm) i = none ∧
      (highWalshFixedOuterEquiv position labels inner).val i ≠ none)).card =
    (Finset.univ.filter (fun a => inner a ≠ none)).card := by
  let e := Function.Embedding.inl.trans position.toEmbedding
  have hmap : (Finset.univ.filter (fun a => inner a ≠ none)).map e =
      Finset.univ.filter (fun i =>
        (Sum.elim (fun _ => none) (some ∘ labels) ∘ position.symm) i = none ∧
        (highWalshFixedOuterEquiv position labels inner).val i ≠ none) := by
    ext i
    rw [Finset.mem_filter]
    obtain ⟨j,rfl⟩ := position.surjective i
    cases j with
    | inl a =>
      simp [e, highWalshFixedOuterEquiv, Finset.mem_map, Finset.mem_filter]
    | inr b =>
      simp [e, highWalshFixedOuterEquiv, Finset.mem_map, Finset.mem_filter]
  rw [← hmap, Finset.card_map]

/-- Transport a product of letter weights to the two local blocks. -/
theorem highWalshFixedOuter_product {A B I R : Type*} [Fintype A] [Fintype B] [Fintype I]
    [CommMonoid R] (position : A ⊕ B ≃ I) (inner : A → Option (Bool × Bool))
    (labels : B → Bool × Bool) (weight : I → Option (Bool × Bool) → R) :
    (∏ i, weight i ((Sum.elim inner (some ∘ labels) ∘ position.symm) i)) =
      (∏ a, weight (position (.inl a)) (inner a)) *
      ∏ b, weight (position (.inr b)) (some (labels b)) := by
  rw [← Equiv.prod_comp position]
  simp only [Fintype.prod_sum_type, Function.comp_apply, Equiv.symm_apply_apply,
    Sum.elim_inl, Sum.elim_inr]

open Classical in
/-- Sum the cutoff-filtered global leaf weights in local inner coordinates. -/
theorem highWalshFixedOuter_sum {A B I R : Type*} [Fintype A] [Fintype I] [DecidableEq A]
    [DecidableEq I] [AddCommMonoid R] (position : A ⊕ B ≃ I) (labels : B → Bool × Bool)
    (cutoff : ℕ) (weight : (I → Option (Bool × Bool)) → R) :
    let query := Sum.elim (fun _ : A => none) (some ∘ labels) ∘ position.symm
    (∑ word : I → Option (Bool × Bool),
      if AlignedDescends query word ∧
        cutoff ≤ (Finset.univ.filter (fun i => query i = none ∧ word i ≠ none)).card then
        weight word else 0) =
      ∑ inner : A → Option (Bool × Bool),
        if cutoff ≤ (Finset.univ.filter (fun i => inner i ≠ none)).card then
          weight (Sum.elim inner (some ∘ labels) ∘ position.symm) else 0 := by
  dsimp only
  symm
  let e := highWalshFixedOuterEquiv position labels
  apply Fintype.sum_of_injective (Subtype.val ∘ e) (Subtype.val_injective.comp e.injective)
  · intro word hout
    have hn : ¬AlignedDescends (Sum.elim (fun _ : A => none) (some ∘ labels) ∘ position.symm) word := by
      intro h
      obtain ⟨inner, hi⟩ := e.surjective ⟨word, h⟩
      exact hout ⟨inner, congrArg Subtype.val hi⟩
    simp [hn]
  · intro inner
    have h := (e inner).property
    simp only [Function.comp_apply, h, true_and, e]
    erw [highWalshFixedOuterEquiv_count position labels inner]
    by_cases hc : cutoff ≤ (Finset.univ.filter (fun a => inner a ≠ none)).card <;>
      simp [hc, highWalshFixedOuterEquiv]

/-- Place the two inner halves first and the two fixed outer halves last,
then map them to the two global band locators. -/
def highWalshSiteEquiv {M k : ℕ} (QL QR : WalshBandBlock M k) :
    ((Fin M ⊕ Fin M) ⊕ (Fin k ⊕ Fin k)) ≃ (Fin (M+k) ⊕ Fin (M+k)) :=
  (Equiv.sumSumSumComm (Fin M) (Fin M) (Fin k) (Fin k)).trans
    (Equiv.sumCongr (binaryLocatorIndex M k QL) (binaryLocatorIndex M k QR))

theorem highWalshQuery_eq_fixedOuter {M k : ℕ} (QL QR : WalshBandBlock M k)
    (normalL normalR signsL signsR : Fin k → Bool) :
    Sum.elim (highWalshQueryHalf QL normalL signsL) (highWalshQueryHalf QR normalR signsR) =
      (Sum.elim (fun _ => none) (some ∘
        Sum.elim (fun j => (normalL j, signsL j)) (fun j => (normalR j, signsR j)))) ∘
        (highWalshSiteEquiv QL QR).symm := by
  funext i
  obtain ⟨j,rfl⟩ := (highWalshSiteEquiv QL QR).surjective i
  rcases j with (j | j) | (j | j) <;>
    simp [highWalshQueryHalf, highWalshSiteEquiv, Equiv.sumSumSumComm]

open Classical in
/-- Expand a cutoff-filtered dictionary over its actual raw operand words.
The outer factors are fixed by the locator and the cutoff is entirely on
the two inner halves. -/
theorem highWalshDictionary_local_sum {R : Type} [CommRing R] {M k : ℕ}
    (left right : WalshOperandWords (M+k) → R) (QL QR : WalshBandBlock M k)
    (normalL normalR signsL signsR : Fin k → Bool) (cutoff : ℕ) :
    let query := Sum.elim (highWalshQueryHalf QL normalL signsL)
      (highWalshQueryHalf QR normalR signsR)
    let position := highWalshSiteEquiv QL QR
    let labels := Sum.elim (fun j => (normalL j, signsL j)) (fun j => (normalR j, signsR j))
    let weight := fun (u v : WalshOperandWords (M+k)) i label =>
      match i with
      | .inl j => highNormalWeight label (u.1 j) * highOppositeWeight label (v.2 j)
      | .inr j => highNormalWeight label (v.1 j) * highOppositeWeight label (u.2 j)
    (∑ word, if AlignedDescends query word ∧
        cutoff ≤ (Finset.univ.filter (fun i => query i = none ∧ word i ≠ none)).card then
      highWalshLeftDictionary left word * highWalshRightDictionary right word else 0) =
    ∑ u, ∑ v, left u * right v *
      ((∏ j, weight u v (position (.inr j)) (some (labels j))) *
        ∑ inner : (Fin M ⊕ Fin M) → Option (Bool × Bool),
          if cutoff ≤ (Finset.univ.filter (fun i => inner i ≠ none)).card then
            ∏ i, weight u v (position (.inl i)) (inner i) else 0) := by
  dsimp only
  let query := Sum.elim (highWalshQueryHalf QL normalL signsL)
      (highWalshQueryHalf QR normalR signsR)
  erw [highWalshDictionary_filtered_sum left right
    (fun word => AlignedDescends query word ∧
      cutoff ≤ (Finset.univ.filter (fun i => query i = none ∧ word i ≠ none)).card)]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  congr 1
  have hp (word : WalshSuffixLeaf (M+k)) :
      ((∏ i, (highNormalWeight (word (.inl i)) (u.1 i) : R)) *
        ∏ i, highNormalWeight (word (.inr i)) (v.1 i)) *
      ((∏ i, highOppositeWeight (word (.inl i)) (v.2 i)) *
        ∏ i, highOppositeWeight (word (.inr i)) (u.2 i)) =
      ∏ i : Fin (M+k) ⊕ Fin (M+k), match i with
        | .inl j => highNormalWeight (word i) (u.1 j) * highOppositeWeight (word i) (v.2 j)
        | .inr j => highNormalWeight (word i) (v.1 j) * highOppositeWeight (word i) (u.2 j) := by
    rw [Fintype.prod_sum_type]
    simp only [Finset.prod_mul_distrib]
    ac_rfl
  simp_rw [hp]
  dsimp only [query]
  simp only [highWalshQuery_eq_fixedOuter]
  erw [highWalshFixedOuter_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro inner _
  split_ifs
  · let weight (i : Fin (M+k) ⊕ Fin (M+k)) (label : Option (Bool × Bool)) : R :=
      match i with
      | .inl j => highNormalWeight label (u.1 j) * highOppositeWeight label (v.2 j)
      | .inr j => highNormalWeight label (v.1 j) * highOppositeWeight label (u.2 j)
    exact (highWalshFixedOuter_product (highWalshSiteEquiv QL QR) inner
      (Sum.elim (fun j => (normalL j, signsL j)) (fun j => (normalR j, signsR j))) weight).trans
      (mul_comm _ _)
  · rw [mul_zero]

/-- The local ordinary count can be computed directly from the global
query and descendant words. Only positions private in the query count. -/
theorem highWalsh_descendantOrdinary_card {I : Type*} [Fintype I] [DecidableEq I]
    (query : I → Option (Bool × Bool)) (word : {word // AlignedDescends query word}) :
    (ordinaryLeafSites (alignedDescendantEquiv query word)).card =
      (Finset.univ.filter (fun i => query i = none ∧ word.val i ≠ none)).card := by
  have hmap :
      (ordinaryLeafSites (alignedDescendantEquiv query word)).map
        (Function.Embedding.subtype (· ∈ alignedBasePrivateSites query)) =
      Finset.univ.filter (fun i => query i = none ∧ word.val i ≠ none) := by
    ext i
    constructor
    · intro hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
      have hq := j.property
      have hw := (Finset.mem_filter.mp hj).2
      simp only [alignedDescendantEquiv] at hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨(Finset.mem_filter.mp hq).2, Option.isSome_iff_ne_none.mp hw⟩⟩
    · intro hi
      obtain ⟨_,hq,hw⟩ := Finset.mem_filter.mp hi
      have hq' : i ∈ alignedBasePrivateSites query :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩
      refine Finset.mem_map.mpr ⟨⟨i,hq'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      exact Option.isSome_iff_ne_none.mpr hw
  rw [← hmap, Finset.card_map]

open Classical in
/-- A cutoff on the local descendant sites can be evaluated as a sum in
the global dictionary coordinates. This is the same cutoff used by the
shared redistribution theorem. -/
theorem highWalshDictionary_cutoff_reindex {I R : Type} [Fintype I] [DecidableEq I]
    [CommRing R] {L : ℕ} (position : (Fin L ⊕ Fin L) ≃ I)
    (query : I → Option (Bool × Bool)) (t : ℕ)
    (left right : WalshOperandWords L → R) (observe : R → ℤ) :
    (∑ u ∈ Finset.univ.filter
      (fun u : alignedBasePrivateSites query → Option (Bool × Bool) =>
        t ≤ (ordinaryLeafSites u).card),
      observe (highWalshLeftDictionary left (((alignedDescendantEquiv query).symm u).val ∘ position) *
        highWalshRightDictionary right (((alignedDescendantEquiv query).symm u).val ∘ position))) =
    ∑ word : I → Option (Bool × Bool),
      if AlignedDescends query word then
        if t ≤ (Finset.univ.filter (fun i => query i = none ∧ word i ≠ none)).card then
          observe (highWalshLeftDictionary left (word ∘ position) *
            highWalshRightDictionary right (word ∘ position)) else 0
      else 0 := by
  rw [Finset.sum_filter]
  calc
    _ = ∑ word : {word // AlignedDescends query word},
      if t ≤ (ordinaryLeafSites ((alignedDescendantEquiv query) word)).card then
        observe (highWalshLeftDictionary left (word.val ∘ position) *
          highWalshRightDictionary right (word.val ∘ position)) else 0 := by
      apply Fintype.sum_equiv (alignedDescendantEquiv query).symm
      intro u
      simp only [Equiv.apply_symm_apply]
    _ = _ := by
      apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
      · intro word hn
        have h : ¬AlignedDescends query word := fun hp => hn ⟨⟨word, hp⟩, rfl⟩
        simp [h]
      · intro word
        simp only [word.property, ite_true, highWalsh_descendantOrdinary_card]


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- Each batch row is stored once, with a direct lookup of its position
inside the coefficient bucket. -/
structure SelectorCoefficientBuckets (rows coeffs : ℕ) where
  buckets : Vector (Array (Fin rows)) coeffs
  offsets : Vector ℕ rows

def SelectorCoefficientBuckets.empty (rows coeffs : ℕ) : SelectorCoefficientBuckets rows coeffs :=
  ⟨Vector.replicate coeffs #[], Vector.replicate rows 0⟩

private def modifyCoefficientBucket {α : Type} {n : ℕ} (xs : Vector α n)
    (i : Fin n) (f : α → α) : Vector α n :=
  ⟨xs.toArray.modify i.val f, by simp⟩

private theorem modifyCoefficientBucket_eq_set {α : Type} {n : ℕ} (xs : Vector α n)
    (i : Fin n) (f : α → α) :
    modifyCoefficientBucket xs i f = xs.set i.val (f xs[i.val]) := by
  apply Vector.ext
  intro j hj
  simp only [modifyCoefficientBucket, Vector.getElem_mk, Array.getElem_modify, Vector.getElem_toArray,
    Vector.getElem_set]
  split
  · rename_i he
    subst j
    rfl
  · rfl

def SelectorCoefficientBuckets.push {rows coeffs : ℕ} (tag : Fin rows → Fin coeffs)
    (s : SelectorCoefficientBuckets rows coeffs) (u : Fin rows) :
    SelectorCoefficientBuckets rows coeffs :=
  let c := tag u
  let offset := s.buckets[c.val].size
  ⟨modifyCoefficientBucket s.buckets c (fun b => b.push u), s.offsets.set u.val offset⟩

def SelectorCoefficientBuckets.lookup {rows coeffs : ℕ} (tag : Fin rows → Fin coeffs)
    (s : SelectorCoefficientBuckets rows coeffs) (u : Fin rows) : Option (Fin rows) :=
  (s.buckets[(tag u).val])[s.offsets[u.val]]?

theorem SelectorCoefficientBuckets.lookup_push_self {rows coeffs : ℕ} (tag : Fin rows → Fin coeffs)
    (s : SelectorCoefficientBuckets rows coeffs) (u : Fin rows) :
    (s.push tag u).lookup tag u = some u := by
  simp only [push, modifyCoefficientBucket_eq_set, lookup, Vector.getElem_set_self, Array.getElem?_push_size]

set_option backward.isDefEq.respectTransparency false in
theorem SelectorCoefficientBuckets.lookup_push_other {rows coeffs : ℕ}
    (tag : Fin rows → Fin coeffs) (s : SelectorCoefficientBuckets rows coeffs)
    (u v : Fin rows) (hne : u ≠ v) (h : s.lookup tag v = some v) :
    (s.push tag u).lookup tag v = some v := by
  have huv : u.val ≠ v.val := fun h => hne (Fin.ext h)
  simp only [push, modifyCoefficientBucket_eq_set, lookup, Vector.getElem_set, if_neg huv]
  by_cases hc : (tag u).val = (tag v).val
  · have ha : tag u = tag v := Fin.ext hc
    have hb : s.buckets[(tag u).val] = s.buckets[(tag v).val] :=
      congrArg s.buckets.get ha
    rw [if_pos hc]
    refine (congrArg (fun b : Array (Fin rows) => (b.push u)[s.offsets[v.val]]?) hb).trans ?_
    rw [Array.getElem?_push]
    have hlt := (Array.getElem?_eq_some_iff.1 h).1
    rw [if_neg hlt.ne]
    exact h
  · rw [if_neg hc]
    exact h

def SelectorCoefficientBuckets.build {rows coeffs : ℕ} (tag : Fin rows → Fin coeffs) :
    SelectorCoefficientBuckets rows coeffs :=
  (List.finRange rows).foldl (push tag) (empty rows coeffs)

private theorem SelectorCoefficientBuckets.lookup_fold {rows coeffs : ℕ}
    (tag : Fin rows → Fin coeffs) (l : List (Fin rows))
    (s : SelectorCoefficientBuckets rows coeffs) (u : Fin rows)
    (hu : u ∈ l ∨ s.lookup tag u = some u) :
    (l.foldl (push tag) s).lookup tag u = some u := by
  induction l generalizing s with
  | nil => simpa using hu
  | cons v l ih =>
    apply ih (s.push tag v)
    by_cases h : v = u
    · subst v
      exact Or.inr (lookup_push_self tag s u)
    · rcases hu with hu | hu
      · exact Or.inl ((List.mem_cons.mp hu).resolve_left (Ne.symm h))
      · exact Or.inr (lookup_push_other tag s v u h hu)

theorem SelectorCoefficientBuckets.lookup_build {rows coeffs : ℕ}
    (tag : Fin rows → Fin coeffs) (u : Fin rows) : (build tag).lookup tag u = some u :=
  lookup_fold tag _ _ _ (Or.inl (List.mem_finRange u))




/-- Multiply each coefficient's compact selector by only that coefficient
of the shared job columns. Materialize the product rows for direct lookup. -/
def SelectorCoefficientBuckets.products {rows coeffs bases jobs : ℕ}
    (s : SelectorCoefficientBuckets rows coeffs)
    (run : ∀ m : ℕ, Matrix (Fin m) (Fin bases) ℤ → Matrix (Fin bases) (Fin jobs) ℤ →
      Matrix (Fin m) (Fin jobs) ℤ)
    (selector : Matrix (Fin rows) (Fin bases) ℤ)
    (column : Fin coeffs → Matrix (Fin bases) (Fin jobs) ℤ) :
    Vector (Array (Vector ℤ jobs)) coeffs :=
  Vector.ofFn fun c =>
    let bucket := s.buckets[c.val]
    let product := run bucket.size (fun u k => selector bucket[u.val] k) (column c)
    (Vector.ofFn fun u => Vector.ofFn (product u)).toArray

def coefficientSelectorBatch {rows coeffs bases jobs : ℕ} (tag : Fin rows → Fin coeffs)
    (run : ∀ m : ℕ, Matrix (Fin m) (Fin bases) ℤ → Matrix (Fin bases) (Fin jobs) ℤ →
      Matrix (Fin m) (Fin jobs) ℤ)
    (selector : Matrix (Fin rows) (Fin bases) ℤ)
    (column : Fin coeffs → Matrix (Fin bases) (Fin jobs) ℤ) :
    Matrix (Fin rows) (Fin jobs) ℤ :=
  let s := SelectorCoefficientBuckets.build tag
  let values := s.products run selector column
  fun u j =>
    match values[(tag u).val][s.offsets[u.val]]? with
    | some row => row.get j
    | none => 0


/-- Use the executable integer selector tile kernel inside each coefficient
bucket. Outputs depend only on the coefficient requested by their row. -/
def tiledCoefficientSelectorBatch {i k j r rows coeffs bases jobs : ℕ}
    (F : ScaledIntegerSelectorFormula i k j r) (n height width : ℕ)
    (hh : 0 < height) (hw : 0 < width) (hrows : height ≤ i^n) (hcols : width ≤ j^n)
    (tag : Fin rows → Fin coeffs) (selector : Matrix (Fin rows) (Fin bases) ℤ)
    (column : Fin coeffs → Matrix (Fin bases) (Fin jobs) ℤ) :
    Matrix (Fin rows) (Fin jobs) ℤ :=
  coefficientSelectorBatch tag
    (fun _ A B => F.tiledProduct n height width hh hw hrows hcols A B) selector column



/-- Materialize each owner group's coefficient batches and sum the entries
only over the groups to which the row is routed. -/
def ownerCoefficientBatches {groups rows coeffs jobs : ℕ}
    (bases routedRows : Fin groups → ℕ) (route : Fin rows → Finset (Fin groups))
    (routed : ∀ g, Fin (routedRows g) ≃ {u // g ∈ route u})
    (tag : Fin rows → Fin coeffs)
    (run : ∀ g m, Matrix (Fin m) (Fin (bases g)) ℤ →
      Matrix (Fin (bases g)) (Fin jobs) ℤ → Matrix (Fin m) (Fin jobs) ℤ)
    (select : Fin rows → ∀ g, Fin (bases g) → Bool)
    (columns : ∀ g, Fin coeffs → Matrix (Fin (bases g)) (Fin jobs) ℤ) :
    Matrix (Fin rows) (Fin jobs) ℤ :=
  let products : Vector (Array (Vector ℤ jobs)) groups := Vector.ofFn fun g =>
    let batch := coefficientSelectorBatch (fun u => tag (routed g u).val) (run g)
      (fun u b => if select (routed g u).val g b then 1 else 0) (columns g)
    (Vector.ofFn fun u => Vector.ofFn (batch u)).toArray
  fun u j => ∑ g ∈ (route u).attach,
    match products[g.val.val][((routed g.val).symm ⟨u,g.property⟩).val]? with
    | some row => row.get j
    | none => 0



/-- The anchor keys of a query embed in the global capped table. Each
step is an inverse of an existing coordinate equivalence. -/
def alignedAnchorCappedBase {I G : Type*} [Fintype I] [DecidableEq I]
    (sites : G → Finset I) (cap : G → ℕ)
    (query : I → Option (Bool × Bool)) (anchor : ℕ)
    (hc : ∀ key : AlignedHighBoxKey (alignedBasePrivateSites query) anchor,
      AlignedBaseWithinCaps sites cap
        ((alignedDescendantEquiv query).symm ((alignedTargetOrderEquiv anchor).symm key).val).val) :
    AlignedHighBoxKey (alignedBasePrivateSites query) anchor ↪
      {base // AlignedBaseWithinCaps sites cap base} where
  toFun key := ⟨((alignedDescendantEquiv query).symm ((alignedTargetOrderEquiv anchor).symm key).val).val,
    hc key⟩
  inj' := by
    intro a b h
    apply (alignedTargetOrderEquiv anchor).symm.injective
    apply Subtype.ext
    apply (alignedDescendantEquiv query).symm.injective
    exact Subtype.ext (congrArg (fun x : {base // AlignedBaseWithinCaps sites cap base} => x.val) h)

/-- The compatible bases are exactly the descendants at the target order. -/
theorem alignedAnchorCappedBase_mem_range {I G : Type*} [Fintype I] [DecidableEq I]
    (sites : G → Finset I) (cap : G → ℕ)
    (query : I → Option (Bool × Bool)) (anchor : ℕ)
    (hc : ∀ key : AlignedHighBoxKey (alignedBasePrivateSites query) anchor,
      AlignedBaseWithinCaps sites cap
        ((alignedDescendantEquiv query).symm ((alignedTargetOrderEquiv anchor).symm key).val).val)
    (base : {base // AlignedBaseWithinCaps sites cap base}) :
    base ∈ Set.range (alignedAnchorCappedBase sites cap query anchor hc) ↔
      AlignedDescends query base.val ∧
        (ordinaryLeafSites base.val).card - (ordinaryLeafSites query).card = anchor := by
  constructor
  · rintro ⟨key,rfl⟩
    let localWord := (alignedTargetOrderEquiv anchor).symm key
    let word := (alignedDescendantEquiv query).symm localWord.val
    refine ⟨word.property, ?_⟩
    change (ordinaryLeafSites word.val).card - (ordinaryLeafSites query).card = anchor
    rw [← alignedDescendantEquiv_order query word]
    exact (congrArg (fun w => (ordinaryLeafSites w).card)
      ((alignedDescendantEquiv query).apply_symm_apply localWord.val)).trans localWord.property
  · rintro ⟨hd,ho⟩
    let word : {word // AlignedDescends query word} := ⟨base.val, hd⟩
    let localWord := alignedDescendantEquiv query word
    have hl : (ordinaryLeafSites localWord).card = anchor :=
      (alignedDescendantEquiv_order query word).trans ho
    refine ⟨alignedTargetOrderEquiv anchor ⟨localWord,hl⟩, Subtype.ext ?_⟩
    change ((alignedDescendantEquiv query).symm
      ((alignedTargetOrderEquiv anchor).symm (alignedTargetOrderEquiv anchor ⟨localWord,hl⟩)).val).val = _
    rw [Equiv.symm_apply_apply]
    exact congrArg Subtype.val ((alignedDescendantEquiv query).symm_apply_apply word)



/-- Test a compressed key using one copied representative, supplied by
the group dictionary. Empty keys never select. -/
def compressedOwnerSelector {B G : Type*} {K : G → Type*}
    (representative : ∀ g, K g → Option B) (test : G → B → Bool) (g : G) (k : K g) : Bool :=
  (representative g k).elim false (test g)



/-- Store one representative per compressed key. Traversal is in copy
list order, so a repeated key simply overwrites its earlier representative. -/
def compressedRepresentativeTable {B : Type*} {width : ℕ}
    (key : B → Fin width) (copies : List B) : Vector (Option B) width :=
  copies.foldl (fun table b => table.set (key b).val (some b)) (Vector.replicate width none)






/-- Build one dictionary per group and share it across all selector rows. -/
def indexedCompressedOwnerSelector {B : Type*} {groups rows : ℕ}
    (width : Fin groups → ℕ) (copies : Fin groups → List B)
    (key : ∀ g, B → Fin (width g)) (test : Fin rows → Fin groups → B → Bool) :
    Fin rows → ∀ g, Fin (width g) → Bool :=
  let dictionaries := Vector.ofFn fun g =>
    let entries := compressedRepresentativeTable (key g) (copies g)
    fun k : ℕ => entries[k]?.getD none
  fun u g k => (dictionaries[g.val] k.val).elim false (test u g)


/-- Accumulate one coefficient column with a single indexed addition per
copy. Equal compressed keys intentionally receive the sum of their values. -/
def compressedCoefficientColumn {B : Type*} {width : ℕ}
    (key : B → Fin width) (value : B → ℤ) (copies : List B) : Vector ℤ width :=
  copies.foldl (fun table b => modifyCoefficientBucket table (key b) (· + value b))
    (Vector.replicate width 0)



/-- Form the owner matrices by accumulating each selected coefficient
and job column once and then indexing the resulting vector. -/
def compressedCoefficientMatrices {B : Type*} {groups coeffs jobs : ℕ}
    (width : Fin groups → ℕ) (copies : Fin groups → List B)
    (key : ∀ g, B → Fin (width g)) (value : B → Fin coeffs → Fin jobs → ℤ) :
    ∀ g, Fin coeffs → Matrix (Fin (width g)) (Fin jobs) ℤ :=
  let groupsWithColumns := Vector.ofFn fun g =>
    let columns := Vector.ofFn fun c : Fin coeffs => Vector.ofFn fun j : Fin jobs =>
      compressedCoefficientColumn (key g) (fun b => value b c j) (copies g)
    fun (c : Fin coeffs) (k : ℕ) (j : Fin jobs) => columns[c.val][j.val][k]?.getD 0
  fun g c k j => groupsWithColumns[g.val] c k.val j


/-- Rank the enumerated copies, sort their ranks, and decode only the
occupied entries. No traversal of the full capped table is required. -/
def alignedOwnerCopyList {I G : Type*} [Fintype I] [LinearOrder I]
    (sites : G → Finset I) (cap : G → ℕ)
    (admit : Finset I → Prop) [DecidablePred admit]
    (owner : I → Option (Bool × Bool)) (l d j : ℕ)
    (ha : ∀ w, admit (alignedBasePrivateSites w) → AlignedBaseWithinCaps sites cap w)
    {width : ℕ} (rank : {base // AlignedBaseWithinCaps sites cap base} ≃ Fin width) :
    List {base // AlignedBaseWithinCaps sites cap base} :=
  let copies := alignedOwnerCopies admit owner l d j
  let rankCopy : copies ↪ Fin width :=
    { toFun := fun w => rank ⟨w.val, ha w.val ((alignedOwnerCopies_spec admit owner w.val l d j).mp
        w.property).1⟩
      inj' := fun _ _ h => Subtype.ext (congrArg (fun w : {base // AlignedBaseWithinCaps sites cap base} => w.val) (rank.injective h)) }
  ((copies.attach.map rankCopy).sort).map rank.symm




/-- Select the least sampled mask and then the least sampled owner label
that realizes the prescribed edit counts. Mask and label indices carry
the deterministic order of the sampled catalogs. -/
def alignedProfiledSampleOwner {I M L : Type*} [Fintype I] [DecidableEq I]
    [LinearOrder M] [LinearOrder L]
    (maskOf : M → Finset I) (wordOf : M → L → I → Option (Bool × Bool))
    (sampleMasks : Finset M) (sampleLabels : M → Finset L)
    (query base : I → Option (Bool × Bool)) (l d j₀ j₁ : ℕ) : Option (M × L) :=
  letI : DecidablePred (fun m => AlignedOwnerMaskEligible (alignedBasePrivateSites query)
      (alignedBasePrivateSites base) (maskOf m) l d) := fun m => by
    unfold AlignedOwnerMaskEligible
    infer_instance
  alignedCanonicalOwner
    (sampleMasks.filter (fun m => AlignedOwnerMaskEligible
      (alignedBasePrivateSites query) (alignedBasePrivateSites base) (maskOf m) l d))
    (fun m => (sampleLabels m).filter (fun label =>
      alignedBasePrivateSites (wordOf m label) = maskOf m ∧
      (alignedOwnerRelabelSites query (wordOf m label) base true).card = j₀ ∧
      (alignedOwnerRelabelSites query (wordOf m label) base false).card = j₁))



/-- The route can be computed before seeing an incident base. Its mask
filter uses only the query and the prescribed base-private count. -/
def alignedProfiledSampleRoute {I M L : Type*} [Fintype I] [DecidableEq I]
    [LinearOrder M] [LinearOrder L]
    (maskOf : M → Finset I) (wordOf : M → L → I → Option (Bool × Bool))
    (sampleMasks : Finset M) (sampleLabels : M → Finset L)
    (query : I → Option (Bool × Bool)) (basePrivateCount l d j₁ : ℕ) : Finset (Σ _ : M, L) :=
  let privateSites := alignedBasePrivateSites query
  let masks := sampleMasks.filter fun m => maskOf m ⊆ privateSites ∧
    (maskOf m).card = privateSites.card - (privateSites.card - basePrivateCount + l - d)
  masks.sigma fun m => (sampleLabels m).filter fun v =>
    alignedBasePrivateSites (wordOf m v) = maskOf m ∧
      (alignedOwnerRelabelSites query (wordOf m v) query false).card = j₁






/-- Rank the ordinary labels of a fixed private mask in site order. -/
def alignedFixedOwnerRank {I : Type*} [Fintype I] [LinearOrder I] (mask : Finset I) :
    {word // alignedBasePrivateSites word = mask} ≃ Fin (4 ^ (maskᶜ : Finset I).card) :=
  (alignedOwnerFixedMaskEquiv mask).trans <|
    (Equiv.arrowCongr ((maskᶜ : Finset I).orderIsoOfFin rfl).toEquiv.symm
      (Equiv.refl (Bool × Bool))).trans (alignedLabelRank (maskᶜ : Finset I).card)

/-- The decoder accepts exactly the ranks of the fixed-mask catalog.
The fallback is never read by a sampled selector. -/
def alignedIndexedOwnerWord {I : Type*} [Fintype I] [LinearOrder I]
    (mask : Finset I) (label : ℕ) : I → Option (Bool × Bool) :=
  if hl : label < 4 ^ (maskᶜ : Finset I).card then
    ((alignedFixedOwnerRank mask).symm ⟨label,hl⟩).val
  else fun _ => none

/-- Convert sampled labels to numeric indices without visiting unsampled ranks. -/
def alignedSampledLabelIndices {I : Type*} [Fintype I] [LinearOrder I]
    (mask : Finset I) (sample : Finset (I → Option (Bool × Bool))) : Finset ℕ :=
  let valid := sample.filter (fun word => alignedBasePrivateSites word = mask)
  valid.attach.map {
    toFun := fun (word : ↥valid) => (alignedFixedOwnerRank mask ⟨word.val, (Finset.mem_filter.mp word.property).2⟩).val
    inj' := fun x y h => Subtype.ext
      (congrArg (fun w : {word // alignedBasePrivateSites word = mask} => w.val)
        ((alignedFixedOwnerRank mask).injective (Fin.ext h))) }








/-- The local inputs and feasibility conditions needed by the two-stage
owner sampler on one block. -/
structure AlignedLocalOwnerProfile (I : Type*) [Fintype I] [LinearOrder I] where
  incidences : Finset ((I → Option (Bool × Bool)) × (I → Option (Bool × Bool)))
  bases : Finset (I → Option (Bool × Bool))
  queries : Finset (I → Option (Bool × Bool))
  schedule : List (Finset I)
  scheduleNodup : schedule.Nodup
  scheduleComplete : schedule.toFinset = Finset.univ
  basePrivate : ℕ
  queryPrivate : ℕ
  difference : ℕ
  remove : ℕ
  add : ℕ
  privateChanges : ℕ
  ordinaryChanges : ℕ
  incidenceProfile : ∀ p ∈ incidences, AlignedDescends p.1 p.2 ∧
    (alignedBasePrivateSites p.2).card = basePrivate ∧
    (alignedBasePrivateSites p.1).card = queryPrivate ∧
    (alignedBasePrivateSites p.1).card - (alignedBasePrivateSites p.2).card = difference
  removeFeasible : remove ≤ basePrivate
  addFeasible : add ≤ difference
  privateChangesFeasible : privateChanges ≤ difference - add
  ordinaryChangesFeasible : ordinaryChanges ≤ Fintype.card I - queryPrivate

namespace AlignedLocalOwnerProfile

variable {I : Type*} [Fintype I] [LinearOrder I]

def sampleMasks (p : AlignedLocalOwnerProfile I) : Finset (Fin (2 ^ Fintype.card I)) :=
  (alignedProfileMaskSample p.incidences p.bases p.queries p.schedule
    p.basePrivate p.difference p.remove p.add (5 * Fintype.card I + 2)).map
      (alignedMaskCode (I := I)).toEmbedding

def sampleLabels (p : AlignedLocalOwnerProfile I) (m : Fin (2 ^ Fintype.card I)) : Finset ℕ :=
  let mask := (alignedMaskCode (I := I)).symm m
  alignedSampledLabelIndices mask (alignedProfileLabelSample p.incidences p.bases p.queries mask
    p.queryPrivate p.difference p.remove p.add p.privateChanges p.ordinaryChanges
    (5 * Fintype.card I + 2))

def route (p : AlignedLocalOwnerProfile I) (query : I → Option (Bool × Bool)) :
    Finset (Σ _ : Fin (2 ^ Fintype.card I), ℕ) :=
  alignedProfiledSampleRoute (alignedMaskCode (I := I)).symm
    (fun m => alignedIndexedOwnerWord ((alignedMaskCode (I := I)).symm m))
    p.sampleMasks p.sampleLabels query p.basePrivate p.remove p.add p.ordinaryChanges

def owner (p : AlignedLocalOwnerProfile I) (query base : I → Option (Bool × Bool)) :
    Option (Fin (2 ^ Fintype.card I) × ℕ) :=
  alignedProfiledSampleOwner (alignedMaskCode (I := I)).symm
    (fun m => alignedIndexedOwnerWord ((alignedMaskCode (I := I)).symm m))
    p.sampleMasks p.sampleLabels query base p.remove p.add p.privateChanges p.ordinaryChanges



end AlignedLocalOwnerProfile


/-- An injective numeric encoding of an occupied mask-label pair. The
canonical choice continues to use mask order followed by label order. -/
def alignedSampledGroupCode (maskCount : ℕ) : (Σ _ : Fin maskCount, ℕ) ↪ ℕ where
  toFun p := Nat.pair p.1.val p.2
  inj' := by
    rintro ⟨m,l⟩ ⟨n,k⟩ h
    have he : (m.val,l) = (n.val,k) := Nat.pairEquiv.injective h
    have hm : m = n := Fin.ext (congrArg Prod.fst he)
    subst n
    have hl : l = k := congrArg Prod.snd he
    subst k
    rfl

/-- Flatten only sampled pairs, then order their codes to obtain the
dense group coordinates used by the coefficient batches. -/
def alignedSampledGroupRanks {maskCount : ℕ}
    (masks : Finset (Fin maskCount)) (labels : Fin maskCount → Finset ℕ) :
    (masks.sigma labels : Finset (Σ _ : Fin maskCount, ℕ)) ≃ Fin ((masks.sigma labels).card) :=
  let codes := (masks.sigma labels).map (alignedSampledGroupCode maskCount)
  let source := masks.sigma labels
  let encode : source ≃ codes := {
    toFun := fun p => ⟨alignedSampledGroupCode maskCount p.val, Finset.mem_map.mpr ⟨p.val,p.property,rfl⟩⟩
    invFun := fun c =>
      let p := Nat.pairEquiv.symm c.val
      have h : ∃ g ∈ source, alignedSampledGroupCode maskCount g = c.val := Finset.mem_map.mp c.property
      have hbound : p.1 < maskCount := by
        obtain ⟨⟨m,l⟩,_,hc⟩ := h
        have hp : p = (m.val,l) := by
          change Nat.pair m.val l = c.val at hc
          exact (congrArg Nat.pairEquiv.symm hc).symm.trans
            (Nat.pairEquiv.symm_apply_apply (m.val,l))
        rw [hp]
        exact m.isLt
      ⟨⟨⟨p.1,hbound⟩,p.2⟩, by
        obtain ⟨⟨m,l⟩,hm,hc⟩ := h
        have hp : p = (m.val,l) := by
          change Nat.pair m.val l = c.val at hc
          exact (congrArg Nat.pairEquiv.symm hc).symm.trans
            (Nat.pairEquiv.symm_apply_apply (m.val,l))
        simpa only [hp] using hm⟩
    left_inv := by
      intro p
      rcases p with ⟨⟨m,l⟩,hp⟩
      apply Subtype.ext
      change (⟨⟨(Nat.pairEquiv.symm (Nat.pair m.val l)).1,_⟩,
        (Nat.pairEquiv.symm (Nat.pair m.val l)).2⟩ : Σ _ : Fin maskCount, ℕ) = ⟨m,l⟩
      have he : Nat.pairEquiv.symm (Nat.pair m.val l) = (m.val,l) :=
        Nat.pairEquiv.symm_apply_apply (m.val,l)
      exact Sigma.ext (Fin.ext (congrArg Prod.fst he)) (heq_of_eq (congrArg Prod.snd he))
    right_inv := by
      intro c
      apply Subtype.ext
      exact Nat.pairEquiv.apply_symm_apply c.val }
  encode.trans (codes.orderIsoOfFin (Finset.card_map _)).symm.toEquiv

/-- Convert a query's bounded mask-label route into dense group indices.
The map preserves the number of routed groups. -/
def alignedSampledGroupRoute {maskCount : ℕ}
    (masks : Finset (Fin maskCount)) (labels : Fin maskCount → Finset ℕ)
    (routeMasks : Finset (Fin maskCount)) (routeLabels : Fin maskCount → Finset ℕ) :
    Finset (Fin ((masks.sigma labels).card)) :=
  let route := (masks ∩ routeMasks).sigma (fun m => labels m ∩ routeLabels m)
  let includeRoute : route ↪ (masks.sigma labels : Finset (Σ _ : Fin maskCount, ℕ)) :=
    { toFun := fun group => ⟨group.val, by
        obtain ⟨hm, hl⟩ := Finset.mem_sigma.mp group.property
        exact Finset.mem_sigma.mpr ⟨(Finset.mem_inter.mp hm).1, (Finset.mem_inter.mp hl).1⟩⟩
      inj' := fun _ _ h => Subtype.ext (congrArg (fun x : ↥(masks.sigma labels) => x.val) h) }
  route.attach.map (includeRoute.trans (alignedSampledGroupRanks masks labels).toEmbedding)



/-- Binary lookup in a cached sorted code vector. The interval is
represented by its starting position and length. -/
def sortedCodeLookup {n : ℕ} (codes : Vector ℕ n) (target lo span : ℕ)
    (h : lo + span ≤ n) : Option ℕ :=
  if hz : span = 0 then none
  else
    let half := span / 2
    let mid := lo + half
    have hm : mid < n := by dsimp [mid, half]; omega
    let value := codes[mid]
    if value < target then
      sortedCodeLookup codes target (mid+1) (span-half-1) (by dsimp [mid, half]; omega)
    else if target < value then
      sortedCodeLookup codes target lo half (by dsimp [half]; omega)
    else some mid
termination_by span
decreasing_by all_goals omega

theorem sortedCodeLookup_correct {n : ℕ} (codes : Vector ℕ n)
    (hs : StrictMono codes.get) (i : Fin n) (lo span : ℕ)
    (h : lo + span ≤ n) (hlo : lo ≤ i.val) (hhi : i.val < lo + span) :
    sortedCodeLookup codes (codes.get i) lo span h = some i.val := by
  rw [sortedCodeLookup]
  simp only [dif_neg (show span ≠ 0 by omega)]
  have hmid : lo + span / 2 < n := by omega
  let mid : Fin n := ⟨lo + span / 2, hmid⟩
  change (if codes.get mid < codes.get i then _ else
    if codes.get i < codes.get mid then _ else _) = _
  split
  · rename_i ht
    have hi : mid < i := hs.lt_iff_lt.mp ht
    have hmid' : lo + span / 2 < i.val := hi
    exact sortedCodeLookup_correct codes hs i _ _ _ (by omega) (by omega)
  · rename_i ht
    split
    · rename_i ht'
      have hi : i < mid := hs.lt_iff_lt.mp ht'
      have hmid' : i.val < lo + span / 2 := hi
      exact sortedCodeLookup_correct codes hs i _ _ _ hlo (by omega)
    · rename_i ht'
      have he : codes.get mid = codes.get i := le_antisymm (Nat.le_of_not_gt ht') (Nat.le_of_not_gt ht)
      exact congrArg (fun k : Fin n => some k.val) (hs.injective he)
termination_by span
decreasing_by all_goals omega

namespace AlignedLocalOwnerProfile

variable {I : Type*} [Fintype I] [LinearOrder I]

/-- Materialize labels only for sampled masks. Binary search locates the
mask's retained label table by its existing numeric code. -/
def prepareLabels (p : AlignedLocalOwnerProfile I) :
    Fin (2 ^ Fintype.card I) → Finset ℕ :=
  let masks := p.sampleMasks
  let order := masks.orderIsoOfFin rfl
  let codes := Vector.ofFn fun i => (order i).val.val
  let labels := Vector.ofFn fun i => p.sampleLabels (order i).val
  fun m => match sortedCodeLookup codes m.val 0 masks.card (by omega) with
    | none => ∅
    | some k => if hk : k < masks.card then labels.get ⟨k,hk⟩ else ∅


/-- Return a reusable query-route function with the local label tables
already materialized. -/
def prepareRoute (p : AlignedLocalOwnerProfile I) :
    (I → Option (Bool × Bool)) → Finset (Σ _ : Fin (2 ^ Fintype.card I), ℕ) :=
  let labels := p.prepareLabels
  let masks := p.sampleMasks
  fun query => alignedProfiledSampleRoute (alignedMaskCode (I := I)).symm
    (fun m => alignedIndexedOwnerWord ((alignedMaskCode (I := I)).symm m))
    masks labels query p.basePrivate p.remove p.add p.ordinaryChanges


/-- Reuse the same materialized label tables for canonical owner tests. -/
def prepareOwner (p : AlignedLocalOwnerProfile I) :
    (I → Option (Bool × Bool)) → (I → Option (Bool × Bool)) →
      Option (Fin (2 ^ Fintype.card I) × ℕ) :=
  let labels := p.prepareLabels
  let masks := p.sampleMasks
  fun query base => alignedProfiledSampleOwner (alignedMaskCode (I := I)).symm
    (fun m => alignedIndexedOwnerWord ((alignedMaskCode (I := I)).symm m))
    masks labels query base p.remove p.add p.privateChanges p.ordinaryChanges


end AlignedLocalOwnerProfile

/-- Prepare one local route function per block and share the array
across queries. The block tag reconnects the dependent output type. -/
def prepareProfiledBlockRoutes {blocks : ℕ} {I : Fin blocks → Type*}
    [∀ b, Fintype (I b)] [∀ b, LinearOrder (I b)]
    (profiles : ∀ b, AlignedLocalOwnerProfile (I b)) :
    (∀ b, I b → Option (Bool × Bool)) →
      Finset (∀ b, Σ _ : Fin (2 ^ Fintype.card (I b)), ℕ) :=
  let routes := Vector.ofFn fun b => (⟨b, (profiles b).prepareRoute⟩ :
    Σ b : Fin blocks, (I b → Option (Bool × Bool)) →
      Finset (Σ _ : Fin (2 ^ Fintype.card (I b)), ℕ))
  fun query => Fintype.piFinset fun b =>
    let entry := routes.get b
    if tag : entry.1 = b then (tag ▸ entry.2) (query b) else ∅



/-- Materialize the sorted sampled-group codes once for indexed lookups. -/
def alignedSampledGroupCodeVector {maskCount : ℕ}
    (masks : Finset (Fin maskCount)) (labels : Fin maskCount → Finset ℕ) :
    Vector ℕ ((masks.sigma labels).card) :=
  ⟨((masks.sigma labels).map (alignedSampledGroupCode maskCount)).sort.toArray,
    by simp [Finset.length_sort]⟩

private theorem alignedSampledGroupCodeVector_get {maskCount : ℕ}
    (masks : Finset (Fin maskCount)) (labels : Fin maskCount → Finset ℕ)
    (i : Fin ((masks.sigma labels).card)) :
    (alignedSampledGroupCodeVector masks labels).get i =
      alignedSampledGroupCode maskCount ((alignedSampledGroupRanks masks labels).symm i).val := by
  let codes := (masks.sigma labels).map (alignedSampledGroupCode maskCount)
  change codes.sort[i.val]'(by simpa only [codes, Finset.length_sort, Finset.card_map] using i.isLt) =
    Nat.pairEquiv (Nat.pairEquiv.symm ((codes.orderIsoOfFin (Finset.card_map _)) i).val)
  rw [Equiv.apply_symm_apply]
  rfl

/-- Searching the cached array recovers the assigned dense group rank
without calling the linear lookup in the order-isomorphism specification. -/
theorem alignedSampledGroupLookup_correct {maskCount : ℕ}
    (masks : Finset (Fin maskCount)) (labels : Fin maskCount → Finset ℕ)
    (group : (masks.sigma labels : Finset (Σ _ : Fin maskCount, ℕ))) :
    sortedCodeLookup (alignedSampledGroupCodeVector masks labels)
      (alignedSampledGroupCode maskCount group.val) 0 ((masks.sigma labels).card)
      (by omega) = some (alignedSampledGroupRanks masks labels group).val := by
  let i := alignedSampledGroupRanks masks labels group
  have hcode := alignedSampledGroupCodeVector_get masks labels i
  dsimp only [i] at hcode
  rw [Equiv.symm_apply_apply] at hcode
  rw [← hcode]
  apply sortedCodeLookup_correct
  · intro a b hab
    let codes := (masks.sigma labels).map (alignedSampledGroupCode maskCount)
    change codes.sort[a.val]'(by simpa only [codes, Finset.length_sort, Finset.card_map] using a.isLt) <
      codes.sort[b.val]'(by simpa only [codes, Finset.length_sort, Finset.card_map] using b.isLt)
    change codes.orderEmbOfFin (Finset.card_map _) a < codes.orderEmbOfFin (Finset.card_map _) b
    exact (codes.orderEmbOfFin (Finset.card_map _)).strictMono hab
  · omega
  · simpa using i.isLt

/-- Look up the dense rank of a sampled group in a shared cached array. -/
def alignedSampledGroupCachedRank {maskCount : ℕ}
    (masks : Finset (Fin maskCount)) (labels : Fin maskCount → Finset ℕ)
    (codes : Vector ℕ ((masks.sigma labels).card))
    (hcodes : codes = alignedSampledGroupCodeVector masks labels)
    (group : (masks.sigma labels : Finset (Σ _ : Fin maskCount, ℕ))) :
    Fin ((masks.sigma labels).card) :=
  ⟨(sortedCodeLookup codes (alignedSampledGroupCode maskCount group.val)
      0 ((masks.sigma labels).card) (by omega)).getD 0, by
    subst codes
    rw [alignedSampledGroupLookup_correct masks labels group]
    exact (alignedSampledGroupRanks masks labels group).isLt⟩

theorem alignedSampledGroupCachedRank_eq {maskCount : ℕ}
    (masks : Finset (Fin maskCount)) (labels : Fin maskCount → Finset ℕ)
    (codes : Vector ℕ ((masks.sigma labels).card))
    (hcodes : codes = alignedSampledGroupCodeVector masks labels)
    (group : (masks.sigma labels : Finset (Σ _ : Fin maskCount, ℕ))) :
    alignedSampledGroupCachedRank masks labels codes hcodes group =
      alignedSampledGroupRanks masks labels group := by
  subst codes
  apply Fin.ext
  exact congrArg (fun x : Option ℕ => x.getD 0)
    (alignedSampledGroupLookup_correct masks labels group)

/-- Assemble a route from just its sampled pairs, using a previously
materialized group code vector shared across rows. -/
def alignedSampledGroupCachedRoute {maskCount : ℕ}
    (masks : Finset (Fin maskCount)) (labels : Fin maskCount → Finset ℕ)
    (codes : Vector ℕ ((masks.sigma labels).card))
    (hcodes : codes = alignedSampledGroupCodeVector masks labels)
    (routeMasks : Finset (Fin maskCount)) (routeLabels : Fin maskCount → Finset ℕ) :
    Finset (Fin ((masks.sigma labels).card)) :=
  let route := (masks ∩ routeMasks).sigma (fun m => labels m ∩ routeLabels m)
  let includeRoute : route ↪ (masks.sigma labels : Finset (Σ _ : Fin maskCount, ℕ)) :=
    { toFun := fun group => ⟨group.val, by
        obtain ⟨hm, hl⟩ := Finset.mem_sigma.mp group.property
        exact Finset.mem_sigma.mpr ⟨(Finset.mem_inter.mp hm).1, (Finset.mem_inter.mp hl).1⟩⟩
      inj' := fun _ _ h => Subtype.ext (congrArg (fun x : ↥(masks.sigma labels) => x.val) h) }
  let rank : ↥(masks.sigma labels) ↪ Fin ((masks.sigma labels).card) :=
    { toFun := alignedSampledGroupCachedRank masks labels codes hcodes
      inj' := by
        intro a b h
        apply (alignedSampledGroupRanks masks labels).injective
        simpa only [alignedSampledGroupCachedRank_eq] using h }
  route.attach.map (includeRoute.trans rank)


/-- Enumerate only row-group incidences in the supplied routes. -/
def ownerRouteIncidences {groups rows : ℕ} (route : Fin rows → Finset (Fin groups)) :
    List (Fin rows × Fin groups) :=
  (List.finRange rows).flatMap (fun u => (route u).sort.map (fun g => (u,g)))

theorem ownerRouteIncidences_mem {groups rows : ℕ} (route : Fin rows → Finset (Fin groups))
    (u : Fin rows) (g : Fin groups) : (u,g) ∈ ownerRouteIncidences route ↔ g ∈ route u := by
  simp [ownerRouteIncidences]

theorem ownerRouteIncidences_nodup {groups rows : ℕ} (route : Fin rows → Finset (Fin groups)) :
    (ownerRouteIncidences route).Nodup := by
  rw [ownerRouteIncidences, List.nodup_flatMap]
  refine ⟨fun u _ => List.Nodup.map (fun a b h => congrArg Prod.snd h) (Finset.sort_nodup _ _), ?_⟩
  apply (List.nodup_finRange _).pairwise_of_forall_ne
  intro u _ v _ huv
  change List.Disjoint _ _
  rw [List.disjoint_left]
  intro p hp hq
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp hp
  obtain ⟨k,_,he⟩ := List.mem_map.mp hq
  exact huv (congrArg Prod.fst he).symm


/-- Bucket the sparse incidence list by owner group. Offsets are written
at the same time as entries are appended. -/
def ownerRouteBuckets {groups rows : ℕ} (route : Fin rows → Finset (Fin groups)) :
    SelectorCoefficientBuckets (ownerRouteIncidences route).length groups :=
  let incidences := (ownerRouteIncidences route).toArray
  SelectorCoefficientBuckets.build (fun i => (incidences[i.val]'(by simp only [incidences, List.size_toArray]; exact i.isLt)).2)


private theorem SelectorCoefficientBuckets.entries_fold {rows groups : ℕ}
    (tag : Fin rows → Fin groups) (entries : List (Fin rows))
    (start : SelectorCoefficientBuckets rows groups) (g : Fin groups) :
    ((entries.foldl (push tag) start).buckets[g.val]).toList =
      start.buckets[g.val].toList ++ entries.filter (fun row => decide (tag row = g)) := by
  induction entries generalizing start with
  | nil => simp
  | cons row rest ih =>
    rw [List.foldl_cons, ih]
    by_cases hg : tag row = g
    · have hv : (tag row).val = g.val := congrArg Fin.val hg
      simp [push, modifyCoefficientBucket_eq_set, Vector.getElem_set, hv, hg, List.append_assoc]
    · have hv : (tag row).val ≠ g.val := fun he => hg (Fin.ext he)
      simp [push, modifyCoefficientBucket_eq_set, Vector.getElem_set, hv, hg]

theorem SelectorCoefficientBuckets.entries {rows groups : ℕ}
    (tag : Fin rows → Fin groups) (g : Fin groups) :
    ((build tag).buckets[g.val]).toList =
      (List.finRange rows).filter (fun row => decide (tag row = g)) := by
  rw [build, entries_fold]
  simp [empty]


private def ownerIncidenceCode {groups rows : ℕ} (p : Fin rows × Fin groups) : ℕ :=
  p.1.val * groups + p.2.val

private theorem ownerRouteIncidences_sorted {groups rows : ℕ}
    (route : Fin rows → Finset (Fin groups)) :
    (ownerRouteIncidences route).Pairwise (fun a b => ownerIncidenceCode a < ownerIncidenceCode b) := by
  rw [ownerRouteIncidences, List.pairwise_flatMap]
  constructor
  · intro u _
    rw [List.pairwise_map]
    exact ((route u).sortedLT_sort).pairwise.imp fun h =>
      Nat.add_lt_add_left h (u.val * groups)
  · apply (List.pairwise_lt_finRange rows).imp
    intro u v huv p hp q hq
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp hp
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hq
    change u.val * groups + g.val < v.val * groups + k.val
    calc
      _ < (u.val+1) * groups := by rw [Nat.add_mul, one_mul]; exact Nat.add_lt_add_left g.isLt _
      _ ≤ v.val * groups := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt huv)
      _ ≤ _ := Nat.le_add_right _ _

/-- Cache the codes in the same order as the flat incidence offsets. -/
def ownerRouteCodeVector {groups rows : ℕ} (route : Fin rows → Finset (Fin groups)) :
    Vector ℕ (ownerRouteIncidences route).length :=
  ⟨((ownerRouteIncidences route).map ownerIncidenceCode).toArray, by simp⟩

/-- A routed pair's incidence ID is found by binary search in the cached
row-major code vector. -/
theorem ownerRouteLookup_correct {groups rows : ℕ} (route : Fin rows → Finset (Fin groups))
    (i : Fin (ownerRouteIncidences route).length) :
    sortedCodeLookup (ownerRouteCodeVector route)
      (ownerIncidenceCode ((ownerRouteIncidences route).get i)) 0
      (ownerRouteIncidences route).length (by omega) = some i.val := by
  have hget (j : Fin (ownerRouteIncidences route).length) :
      (ownerRouteCodeVector route).get j = ownerIncidenceCode ((ownerRouteIncidences route).get j) := by
    change ((ownerRouteIncidences route).map ownerIncidenceCode).toArray[j.val]'(by simpa using j.isLt) = _
    simp
  rw [← hget]
  apply sortedCodeLookup_correct
  · intro a b hab
    rw [hget,hget]
    exact List.pairwise_iff_get.mp (ownerRouteIncidences_sorted route) a b hab
  · omega
  · simpa using i.isLt

/-- Decode a group-local row directly from the bucket, using the stored
global incidence ID. -/
def ownerRouteBucketRow {groups rows : ℕ} (route : Fin rows → Finset (Fin groups))
    (incidences : Vector (Fin rows × Fin groups) (ownerRouteIncidences route).length)
    (buckets : SelectorCoefficientBuckets (ownerRouteIncidences route).length groups)
    (g : Fin groups) (i : Fin buckets.buckets[g.val].size) : Fin rows :=
  incidences[buckets.buckets[g.val][i.val].val].1


/-- The bucket positions and their global entry IDs are inverse via the
offset array written during construction. -/
def SelectorCoefficientBuckets.indexedEquiv {rows groups : ℕ}
    (tag : Fin rows → Fin groups) (s : SelectorCoefficientBuckets rows groups)
    (hs : s = build tag) (g : Fin groups) :
    Fin (s.buckets[g.val].size) ≃ {i // tag i = g} := by
  let bucket := s.buckets[g.val]
  have hmem (i : Fin bucket.size) : tag bucket[i.val] = g := by
    have hs' : bucket[i.val] ∈ bucket.toList := by
      exact List.get_mem bucket.toList ⟨i.val, by rw [Array.length_toList]; exact i.isLt⟩
    have hlist : bucket.toList = (List.finRange rows).filter (fun row => decide (tag row = g)) := by
      dsimp only [bucket]
      rw [hs, entries]
    rw [hlist] at hs'
    exact of_decide_eq_true (List.mem_filter.mp hs').2
  have hread (i : {i // tag i = g}) : bucket[s.offsets[i.val.val]]? = some i.val := by
    have h := lookup_build tag i.val
    simpa only [lookup, i.property, hs, bucket] using h
  have hnd : bucket.toList.Nodup := by
    dsimp only [bucket]
    rw [hs, entries]
    exact (List.nodup_finRange _).filter _
  refine {
    toFun := fun i => ⟨bucket[i.val], hmem i⟩
    invFun := fun i => ⟨s.offsets[i.val.val], (Array.getElem?_eq_some_iff.mp (hread i)).1⟩
    left_inv := ?_
    right_inv := ?_ }
  · intro i
    apply Fin.ext
    let j : Fin bucket.toList.length :=
      ⟨s.offsets[bucket[i.val].val], by
        rw [Array.length_toList]
        exact (Array.getElem?_eq_some_iff.mp (hread ⟨bucket[i.val], hmem i⟩)).1⟩
    let k : Fin bucket.toList.length := ⟨i.val, by rw [Array.length_toList]; exact i.isLt⟩
    have he := hnd.injective_get (a₁ := j) (a₂ := k)
      ((Array.getElem?_eq_some_iff.mp (hread ⟨bucket[i.val], hmem i⟩)).2)
    exact congrArg Fin.val he
  · intro i
    exact Subtype.ext (Array.getElem?_eq_some_iff.mp (hread i)).2

/-- The cached incidence payload stores the original row and group at
each binary-search position. -/
def ownerRouteIncidenceVector {groups rows : ℕ} (route : Fin rows → Finset (Fin groups)) :
    Vector (Fin rows × Fin groups) (ownerRouteIncidences route).length :=
  ⟨(ownerRouteIncidences route).toArray, by simp⟩

/-- Translate a group-tagged incidence ID to a row and back using the
cached incidence payload and binary-search codes. -/
def ownerRouteIncidenceEquiv {groups rows : ℕ} (route : Fin rows → Finset (Fin groups))
    (entries : Vector (Fin rows × Fin groups) (ownerRouteIncidences route).length)
    (codes : Vector ℕ (ownerRouteIncidences route).length)
    (he : entries = ownerRouteIncidenceVector route) (hc : codes = ownerRouteCodeVector route)
    (g : Fin groups) :
    {i : Fin (ownerRouteIncidences route).length // (entries.get i).2 = g} ≃
      {u : Fin rows // g ∈ route u} := by
  have hget (i : Fin (ownerRouteIncidences route).length) :
      entries.get i = (ownerRouteIncidences route).get i := by
    rw [he]
    rfl
  let find := fun u : Fin rows =>
    sortedCodeLookup codes (ownerIncidenceCode (u,g)) 0 (ownerRouteIncidences route).length (by omega)
  have hfind (u : {u // g ∈ route u}) :
      ∃ i : Fin (ownerRouteIncidences route).length,
        find u.val = some i.val ∧ entries.get i = (u.val,g) := by
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp ((ownerRouteIncidences_mem route u.val g).mpr u.property)
    refine ⟨i,?_,(hget i).trans hi⟩
    dsimp only [find]
    rw [hc, ← hi]
    exact ownerRouteLookup_correct route i
  let index (u : {u // g ∈ route u}) : Fin (ownerRouteIncidences route).length :=
    ⟨(find u.val).getD 0, by obtain ⟨i,hi,_⟩ := hfind u; rw [hi]; exact i.isLt⟩
  have hindex (u : {u // g ∈ route u}) : entries.get (index u) = (u.val,g) := by
    obtain ⟨i,hi,hp⟩ := hfind u
    have h : index u = i := Fin.ext (by change (find u.val).getD 0 = i.val; rw [hi]; rfl)
    rw [h,hp]
  refine {
    toFun := fun i => ⟨(entries.get i.val).1, by
      have hm := List.get_mem (ownerRouteIncidences route) i.val
      rw [← hget i.val] at hm
      let p := entries.get i.val
      have hpm : (p.1,p.2) ∈ ownerRouteIncidences route := hm
      have hp := (ownerRouteIncidences_mem route p.1 p.2).mp hpm
      have hg : p.2 = g := i.property
      exact Eq.mp (congrArg (fun x => x ∈ route p.1) hg) hp⟩
    invFun := fun u => ⟨index u, congrArg Prod.snd (hindex u)⟩
    left_inv := ?_
    right_inv := ?_ }
  · intro i
    apply Subtype.ext
    apply (ownerRouteIncidences_nodup route).injective_get
    rw [← hget, ← hget, hindex]
    exact Prod.ext rfl i.property.symm
  · intro u
    exact Subtype.ext (congrArg Prod.fst (hindex u))

/-- Materialize the sparse route and its inverse indices before evaluating
the group-local selector products. -/
def ownerCoefficientBatchesIndexed {groups rows coeffs jobs : ℕ}
    (bases : Fin groups → ℕ) (route : Fin rows → Finset (Fin groups))
    (tag : Fin rows → Fin coeffs)
    (run : ∀ g m, Matrix (Fin m) (Fin (bases g)) ℤ →
      Matrix (Fin (bases g)) (Fin jobs) ℤ → Matrix (Fin m) (Fin jobs) ℤ)
    (select : Fin rows → ∀ g, Fin (bases g) → Bool)
    (columns : ∀ g, Fin coeffs → Matrix (Fin (bases g)) (Fin jobs) ℤ) :
    Matrix (Fin rows) (Fin jobs) ℤ :=
  let entries := ownerRouteIncidenceVector route
  let codes := ownerRouteCodeVector route
  let groupOf := fun i => (entries.get i).2
  let buckets := SelectorCoefficientBuckets.build groupOf
  ownerCoefficientBatches bases (fun g => buckets.buckets[g.val].size) route
    (fun g => (SelectorCoefficientBuckets.indexedEquiv groupOf buckets rfl g).trans
      (ownerRouteIncidenceEquiv route entries codes rfl rfl g))
    tag run select columns





/-- Count the midpoint reads made by the binary-search control flow. -/
def sortedCodeLookupProbes {n : ℕ} (codes : Vector ℕ n) (target lo span : ℕ)
    (h : lo + span ≤ n) : ℕ :=
  if hz : span = 0 then 0
  else
    let half := span / 2
    let mid := lo + half
    have hm : mid < n := by dsimp [mid, half]; omega
    let value := codes[mid]
    if value < target then
      sortedCodeLookupProbes codes target (mid+1) (span-half-1) (by dsimp [mid, half]; omega) + 1
    else if target < value then
      sortedCodeLookupProbes codes target lo half (by dsimp [half]; omega) + 1
    else 1
termination_by span
decreasing_by all_goals omega



/-- Scalar multiplication work for the same group-local and
coefficient-local row lists that the sparse evaluator constructs. -/
noncomputable def ownerIndexedScalarWork {groups rows coeffs : ℕ}
    (i k j r jobs : ℕ) (bases : Fin groups → ℕ)
    (route : Fin rows → Finset (Fin groups)) (tag : Fin rows → Fin coeffs)
    (a b : ℝ) : ℕ :=
  let entries := ownerRouteIncidenceVector route
  let buckets := ownerRouteBuckets route
  ∑ g : Fin groups,
    let localTag := fun u => tag (ownerRouteBucketRow route entries buckets g u)
    let localBuckets := (SelectorCoefficientBuckets.build localTag).buckets
    ∑ c : Fin coeffs, tiledSelectorScalarWork i k j r (Nat.log k (bases g)).succ
      localBuckets[c.val].size jobs ⌊(bases g : ℝ)^a⌋₊ ⌊(bases g : ℝ)^b⌋₊


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open scoped BigOperators

/-- Ordinary forms in a window use one of two nonrare letters and can
also use the rare letter, with a sign determined by the pair. -/
def ordinaryPairForm {R : Type*} [Ring R] (pair active : Bool)
    (read : Option Bool → R) : R :=
  read (some pair) + if active then (if pair then -1 else 1) * read none else 0

/-- Normal ordinary forms have the pair-bit pattern on their three
relevant raw letters. -/
theorem alignedNormalForm_ordinaryPairForm {R : Type*} [Ring R]
    (i j : Bool) (read : Fin 4 → R) :
    alignedNormalForm (some (i,j)) read =
      ordinaryPairForm i (!j) (fun
        | some false => read 0
        | some true => read 1
        | none => read 3) := by
  cases i <;> cases j <;> simp [alignedNormalForm, ordinaryPairForm, sub_eq_add_neg]

/-- The opposite-axis integer forward map and the permuted requested
key give the same pair-bit pattern as the normal forms. -/
theorem alignedOppositeForm_ordinaryPairForm {R : Type*} [Ring R]
    (i j : Bool) (read : Fin 3 → R) :
    alignedOppositeForm (some (i,j)) read =
      ordinaryPairForm j i (fun
        | some false => read 0 + read 1
        | some true => read 0 - read 1
        | none => -read 2) := by
  cases i <;> cases j <;> simp [alignedOppositeForm, ordinaryPairForm, sub_eq_add_neg]

/-- Coefficient of one raw letter in the pair form. -/
def lowWindowRawWeight {R : Type*} [Ring R] (pair active : Bool) :
    Option Bool → R
  | some b => if b = pair then 1 else 0
  | none => if active then (if pair then -1 else 1) else 0

theorem ordinaryPairForm_sum {R : Type*} [Ring R] (pair active : Bool)
    (read : Option Bool → R) :
    ordinaryPairForm pair active read =
      ∑ w, lowWindowRawWeight pair active w * read w := by
  cases pair <;> cases active <;>
    simp [ordinaryPairForm, lowWindowRawWeight, Fintype.sum_option, add_comm]

/-- The normal forward basis reads raw letters zero, one, and three. -/
def lowWindowNormalBasis {R : Type*} [Ring R] (label : Option Bool) (a : Fin 4) : R :=
  if a = (match label with | some false => 0 | some true => 1 | none => 3) then 1 else 0

/-- The opposite forward basis takes the sum and difference of the two
common letters and negates the rare letter. -/
def lowWindowOppositeBasis {R : Type*} [Ring R] (label : Option Bool) (a : Fin 3) : R :=
  match label with
  | some false => (if a = 0 then 1 else 0) + (if a = 1 then 1 else 0)
  | some true => (if a = 0 then 1 else 0) - (if a = 1 then 1 else 0)
  | none => if a = 2 then -1 else 0

@[simp] theorem lowWindowNormalBasis_none {R : Type*} [Ring R] (a : Fin 4) (h : a ≠ 3) :
    lowWindowNormalBasis (R := R) none a = 0 := by
  simp [lowWindowNormalBasis, h]

@[simp] theorem lowWindowOppositeBasis_none {R : Type*} [Ring R] (a : Fin 3) (h : a ≠ 2) :
    lowWindowOppositeBasis (R := R) none a = 0 := by
  simp [lowWindowOppositeBasis, h]

theorem ordinaryPairForm_normalBasis {R : Type*} [Ring R] (i j : Bool) (a : Fin 4) :
    ordinaryPairForm i (!j) (fun label => lowWindowNormalBasis (R := R) label a) =
      alignedNormalForm (some (i,j)) (fun b => if b = a then 1 else 0) := by
  rw [alignedNormalForm_ordinaryPairForm]
  cases i <;> cases j <;> simp [ordinaryPairForm, lowWindowNormalBasis, eq_comm]

theorem ordinaryPairForm_oppositeBasis {R : Type*} [Ring R] (i j : Bool) (a : Fin 3) :
    ordinaryPairForm j i (fun label => lowWindowOppositeBasis (R := R) label a) =
      alignedOppositeForm (some (i,j)) (fun b => if b = a then 1 else 0) := by
  rw [alignedOppositeForm_ordinaryPairForm]
  cases i <;> cases j <;> by_cases h : a = 2 <;> simp [ordinaryPairForm, lowWindowOppositeBasis, eq_comm, h]

/-- A window word is determined by its rare positions and its group's
chosen nonrare letter at every other position. -/
def lowWindowWord {I : Type*} [DecidableEq I] (pair : I → Bool)
    (rare : Finset I) : I → Option Bool :=
  fun i => if i ∈ rare then none else some (pair i)

def lowWindowRareSites {I : Type*} [Fintype I] (word : I → Option Bool) : Finset I :=
  Finset.univ.filter (fun i => word i = none)

@[simp] theorem lowWindowRareSites_word {I : Type*} [Fintype I] [DecidableEq I]
    (pair : I → Bool) (rare : Finset I) :
    lowWindowRareSites (lowWindowWord pair rare) = rare := by
  ext i
  by_cases hi : i ∈ rare <;> simp [lowWindowRareSites, lowWindowWord, hi]

/-- Only rare sets within the cap occupy stored coordinates. -/
abbrev LowWindowCoordinate (I : Type*) (cap : ℕ) :=
  {J : Finset I // J.card ≤ cap}

def lowWindowStoredVector {I R : Type*} [DecidableEq I] [CommRing R]
    (cap : ℕ) (pair : I → Bool) (root : (I → Option Bool) → R) :
    LowWindowCoordinate I cap → R :=
  fun J => (∏ i ∈ J.val, if pair i then (-1 : R) else 1) * root (lowWindowWord pair J.val)

def lowWindowSelectorRow {I R : Type*} [DecidableEq I] [Zero R] [One R]
    (cap : ℕ) (active : Finset I) : LowWindowCoordinate I cap → R :=
  fun J => if J.val ⊆ active then 1 else 0

private theorem lowWindowWeight_word {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]
    (pair : I → Bool) (active J : Finset I) :
    (∏ i, (lowWindowRawWeight (pair i) (decide (i ∈ active)) (lowWindowWord pair J i) : R)) =
      if J ⊆ active then (∏ i ∈ J, if pair i then (-1 : R) else 1) else 0 := by
  by_cases h : J ⊆ active
  · rw [if_pos h]
    have he (i : I) : (lowWindowRawWeight (pair i) (decide (i ∈ active))
        (lowWindowWord pair J i) : R) =
          if i ∈ J then (if pair i then (-1 : R) else 1) else 1 := by
      by_cases hi : i ∈ J
      · simp [lowWindowRawWeight, lowWindowWord, hi, h hi]
      · simp [lowWindowRawWeight, lowWindowWord, hi]
    simp only [he, Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.prod_const_one, mul_one]
  · obtain ⟨i, hi, hia⟩ := Finset.not_subset.mp h
    rw [if_neg h]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [lowWindowRawWeight, lowWindowWord, hi, hia]

/-- A request recovers its capped window contraction by the common
subset-indicator row on the stored vector. -/
theorem lowWindowSelectorRow_correct {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]
    (cap : ℕ) (pair : I → Bool) (active : Finset I) (root : (I → Option Bool) → R)
    (hcap : ∀ word, cap < (lowWindowRareSites word).card → root word = 0) :
    (∑ J, lowWindowSelectorRow (R := R) cap active J * lowWindowStoredVector cap pair root J) =
      ∑ word, (∏ i, lowWindowRawWeight (pair i) (decide (i ∈ active)) (word i)) * root word := by
  classical
  let f (J : LowWindowCoordinate I cap) := lowWindowWord pair J.val
  have hf : Function.Injective f := by
    intro J K h
    apply Subtype.ext
    simpa only [f, lowWindowRareSites_word] using congrArg lowWindowRareSites h
  apply Fintype.sum_of_injective f hf
  · intro w hw
    by_cases hc : (lowWindowRareSites w).card ≤ cap
    · by_contra hz
      apply hw
      refine ⟨⟨lowWindowRareSites w,hc⟩, ?_⟩
      funext i
      cases hi : w i with
      | none => simp [f, lowWindowWord, lowWindowRareSites, hi]
      | some b =>
        have hb : b = pair i := by
          by_contra hb
          have hprod : (∏ j, (lowWindowRawWeight (pair j) (decide (j ∈ active)) (w j) : R)) = 0 := by
            apply Finset.prod_eq_zero (Finset.mem_univ i)
            simp [lowWindowRawWeight, hi, hb]
          exact hz (by simp [hprod])
        simp [f, lowWindowWord, lowWindowRareSites, hi, hb]
    · simp [hcap w (lt_of_not_ge hc)]
  · intro J
    rw [show f J = lowWindowWord pair J.val from rfl, lowWindowWeight_word]
    by_cases h : J.val ⊆ active <;>
      simp [lowWindowSelectorRow, lowWindowStoredVector, h]



/-- All outside forms can be applied independently before the stored
window vector is filled. -/
def lowWindowOutsideValues {I O R : Type*} [Fintype O] [DecidableEq O] [CommRing R]
    (pair : O → Bool) (active : Finset O)
    (root : (I → Option Bool) → (O → Option Bool) → R) (word : I → Option Bool) : R :=
  ∑ outside, (∏ i, lowWindowRawWeight (pair i) (decide (i ∈ active)) (outside i)) *
    root word outside


/-- Apply the ordinary-letter forward maps to a coupled raw input array.
The forward maps may differ across sites, including between normal and
opposite axes. -/
def lowWindowForward {I R : Type*} {A : I → Type*} [Fintype I] [∀ i, Fintype (A i)] [DecidableEq I]
    [CommRing R] (basis : (i : I) → Option Bool → A i → R) (raw : ((i : I) → A i) → R)
    (word : I → Option Bool) : R :=
  ∑ letters, (∏ i, basis i (word i) (letters i)) * raw letters

open Classical in
/-- Forward maps preserve the cap if their rare output can only read
rare input letters at the same site. -/
theorem lowWindowForward_support {I R : Type*} {A : I → Type*}
    [Fintype I] [∀ i, Fintype (A i)] [DecidableEq I] [CommRing R]
    (cap : ℕ) (basis : (i : I) → Option Bool → A i → R)
    (raw : ((i : I) → A i) → R) (rare : (i : I) → A i → Prop)
    [∀ i, DecidablePred (rare i)]
    (hbasis : ∀ i a, ¬rare i a → basis i none a = 0)
    (hraw : ∀ letters, cap < (Finset.univ.filter (fun i => rare i (letters i))).card →
      raw letters = 0) (word : I → Option Bool)
    (hw : cap < (lowWindowRareSites word).card) :
    lowWindowForward basis raw word = 0 := by
  apply Finset.sum_eq_zero
  intro letters _
  by_cases h : ∀ i, word i = none → rare i (letters i)
  · have hs : lowWindowRareSites word ⊆ Finset.univ.filter (fun i => rare i (letters i)) := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h i (Finset.mem_filter.mp hi).2⟩
    rw [hraw letters (hw.trans_le (Finset.card_le_card hs)), mul_zero]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    have hi' := Classical.not_imp.mp hi
    have hz : (∏ j, basis j (word j) (letters j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi'.1, hbasis i _ hi'.2])
    rw [hz, zero_mul]

open Classical in
/-- A selector read of the forward array recovers the original ordinary
forms applied to the coupled input, whenever the forward array has the
required rare support. -/
theorem lowWindowForwardSelector_correct {I R : Type*} {A : I → Type*}
    [Fintype I] [∀ i, Fintype (A i)] [DecidableEq I] [CommRing R]
    (cap : ℕ) (pair : I → Bool) (active : Finset I)
    (basis : (i : I) → Option Bool → A i → R) (raw : ((i : I) → A i) → R)
    (hcap : ∀ word, cap < (lowWindowRareSites word).card →
      lowWindowForward basis raw word = 0) :
    (∑ J, lowWindowSelectorRow (R := R) cap active J *
      lowWindowStoredVector cap pair (lowWindowForward basis raw) J) =
    ∑ letters, (∏ i, ordinaryPairForm (pair i) (decide (i ∈ active))
      (fun label => basis i label (letters i))) * raw letters := by
  rw [lowWindowSelectorRow_correct _ _ _ _ hcap]
  simp only [lowWindowForward, ordinaryPairForm_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro letters _
  rw [Fintype.prod_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro word _
  rw [Finset.prod_mul_distrib, mul_assoc]

/-- A mixed window uses normal letters at left sites and opposite letters
at right sites. -/
abbrev LowWindowLetter {N O : Type*} (i : N ⊕ O) :=
  Fin (Sum.elim (fun _ => 4) (fun _ => 3) i)

def lowWindowMixedBasis {N O R : Type*} [Ring R] (i : N ⊕ O) :
    Option Bool → LowWindowLetter i → R :=
  match i with
  | .inl _ => lowWindowNormalBasis
  | .inr _ => lowWindowOppositeBasis

def lowWindowMixedRare {N O : Type*} (i : N ⊕ O) : LowWindowLetter i → Prop :=
  match i with
  | .inl _ => (fun a : Fin 4 => a = 3)
  | .inr _ => (fun a : Fin 3 => a = 2)

instance {N O : Type*} (i : N ⊕ O) : DecidablePred (lowWindowMixedRare i) := by
  intro a
  cases i
  · exact (inferInstance : DecidableEq (Fin 4)) a 3
  · exact (inferInstance : DecidableEq (Fin 3)) a 2

def lowWindowMixedWeight {N O R : Type*} [Ring R]
    (labels : N ⊕ O → Bool × Bool) (i : N ⊕ O) : LowWindowLetter i → R :=
  match i with
  | .inl n => fun (a : Fin 4) => alignedNormalForm (some (labels (.inl n))) (fun b => if b = a then 1 else 0)
  | .inr o => fun (a : Fin 3) => alignedOppositeForm (some (labels (.inr o))) (fun b => if b = a then 1 else 0)

/-- Read a capped mixed window using its pair and activation bits. -/
def lowWindowMixedRead {N O R : Type*}
    [Fintype N] [Fintype O] [DecidableEq N] [DecidableEq O] [CommRing R]
    (cap : ℕ) (labels : N ⊕ O → Bool × Bool)
    (raw : ((i : N ⊕ O) → LowWindowLetter i) → R) : R :=
    let pair := fun i => match i with | .inl _ => (labels i).1 | .inr _ => (labels i).2
    let active := Finset.univ.filter fun i =>
      (match i with | .inl _ => !(labels i).2 | .inr _ => (labels i).1) = true
    (∑ J, lowWindowSelectorRow (R := R) cap active J *
      lowWindowStoredVector cap pair (lowWindowForward lowWindowMixedBasis raw) J)


/-- Split a word into its window and outside letters. -/
def lowWindowSplit {I : Type*} {A : I → Type*} (inside : I → Prop) [DecidablePred inside] :
    ((i : I) → A i) ≃
      (((i : {i // inside i}) → A i.val) × ((i : {i // ¬inside i}) → A i.val)) where
  toFun word := (fun i => word i.val, fun i => word i.val)
  invFun p i := if h : inside i then p.1 ⟨i,h⟩ else p.2 ⟨i,h⟩
  left_inv word := by
    funext i
    dsimp only
    split <;> rfl
  right_inv p := by
    apply Prod.ext <;> funext i
    · exact dif_pos i.property
    · exact dif_neg i.property

/-- Contract all outside factors while keeping the letters inside the
window available for forward encoding. -/
def lowWindowRestrictedRaw {I R : Type*} {A : I → Type*} [DecidableEq I] [CommRing R]
    (inside : I → Prop) [DecidablePred inside]
    [Fintype {i // ¬inside i}] [∀ i, Fintype (A i)]
    (outsideWeight : (i : {i // ¬inside i}) → A i.val → R)
    (raw : ((i : I) → A i) → R) (word : (i : {i // inside i}) → A i.val) : R :=
  ∑ outside, (∏ i, outsideWeight i (outside i)) * raw ((lowWindowSplit inside).symm (word,outside))

open Classical in
/-- A single subwindow selector recovers the full contraction whenever
the raw array satisfies the local cap on that subwindow. -/
theorem lowWindowRestrictedSelector_correct {I R : Type*} {A : I → Type*}
    [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)] [CommRing R]
    (inside : I → Prop) [DecidablePred inside]
    (cap : ℕ) (pair : {i // inside i} → Bool) (active : Finset {i // inside i})
    (basis : (i : {i // inside i}) → Option Bool → A i.val → R)
    (rare : (i : {i // inside i}) → A i.val → Prop) [∀ i, DecidablePred (rare i)]
    (outsideWeight : (i : {i // ¬inside i}) → A i.val → R)
    (raw : ((i : I) → A i) → R)
    (hbasis : ∀ i x, ¬rare i x → basis i none x = 0)
    (hraw : ∀ word, cap < (Finset.univ.filter (fun i => rare i (word i))).card →
      ∀ outside, raw ((lowWindowSplit inside).symm (word,outside)) = 0) :
    (∑ J, lowWindowSelectorRow (R := R) cap active J *
      lowWindowStoredVector cap pair
        (lowWindowForward basis (lowWindowRestrictedRaw inside outsideWeight raw)) J) =
    ∑ word : (i : I) → A i,
      ((∏ i : {i // inside i}, ordinaryPairForm (pair i) (decide (i ∈ active))
        (fun label => basis i label (word i.val))) *
       ∏ i : {i // ¬inside i}, outsideWeight i (word i.val)) * raw word := by
  have hz (word : (i : {i // inside i}) → A i.val)
      (h : cap < (Finset.univ.filter (fun i => rare i (word i))).card) :
      lowWindowRestrictedRaw inside outsideWeight raw word = 0 := by
    simp only [lowWindowRestrictedRaw, hraw word h, mul_zero, Finset.sum_const_zero]
  rw [lowWindowForwardSelector_correct cap pair active basis _ (lowWindowForward_support _ _ _
    rare hbasis hz)]
  unfold lowWindowRestrictedRaw
  simp_rw [Finset.mul_sum, ← Fintype.sum_prod_type']
  symm
  apply Fintype.sum_equiv (lowWindowSplit inside)
  intro word
  rw [(lowWindowSplit inside).symm_apply_apply word, mul_assoc]
  rfl

/-- The group key fixes these bits on the window. -/
def lowWindowMixedPair {N O : Type*} (labels : N ⊕ O → Bool × Bool) (i : N ⊕ O) : Bool :=
  match i with
  | .inl _ => (labels i).1
  | .inr _ => (labels i).2

/-- The remaining label bits determine the subset-indicator row. -/
def lowWindowMixedActive {N O : Type*} (labels : N ⊕ O → Bool × Bool) (i : N ⊕ O) : Bool :=
  match i with
  | .inl _ => !(labels i).2
  | .inr _ => (labels i).1

/-- Read the window after contracting the ordinary forms on its complement. -/
def lowWindowRestrictedMixedRead {N O R : Type*}
    [Fintype N] [Fintype O] [DecidableEq N] [DecidableEq O] [CommRing R]
    (inside : N ⊕ O → Prop) [DecidablePred inside]
    (cap : ℕ) (labels : N ⊕ O → Bool × Bool)
    (raw : ((i : N ⊕ O) → LowWindowLetter i) → R) : R :=
    let pair (i : {i // inside i}) := match i.val with
      | .inl _ => (labels i.val).1
      | .inr _ => (labels i.val).2
    let active := Finset.univ.filter fun i : {i // inside i} =>
      (match i.val with | .inl _ => !(labels i.val).2 | .inr _ => (labels i.val).1) = true
    let restricted := lowWindowRestrictedRaw inside (fun i => lowWindowMixedWeight labels i.val) raw
    (∑ J, lowWindowSelectorRow (R := R) cap active J *
      lowWindowStoredVector cap pair (lowWindowForward (fun i => lowWindowMixedBasis i.val) restricted) J)

/-- The outside weights use the same normal and opposite forms as the
window, but are contracted before the subset-indicator read. -/
theorem lowWindowRestrictedMixed_correct {N O R : Type*}
    [Fintype N] [Fintype O] [DecidableEq N] [DecidableEq O] [CommRing R]
    (inside : N ⊕ O → Prop) [DecidablePred inside]
    (cap : ℕ) (labels : N ⊕ O → Bool × Bool)
    (raw : ((i : N ⊕ O) → LowWindowLetter i) → R)
    (hraw : ∀ word : (i : {i // inside i}) → LowWindowLetter i.val,
      cap < (Finset.univ.filter (fun i => lowWindowMixedRare i.val (word i))).card →
      ∀ outside, raw ((lowWindowSplit inside).symm (word,outside)) = 0) :
    lowWindowRestrictedMixedRead inside cap labels raw =
    ∑ word, (∏ i, lowWindowMixedWeight labels i (word i)) * raw word := by
  unfold lowWindowRestrictedMixedRead
  dsimp only
  refine (lowWindowRestrictedSelector_correct inside cap _ _
    (fun i => lowWindowMixedBasis i.val) (fun i => lowWindowMixedRare i.val)
    (fun i => lowWindowMixedWeight labels i.val) raw ?_ hraw).trans ?_
  · rintro ⟨i,hi⟩ x hx
    cases i with
    | inl n => exact lowWindowNormalBasis_none x hx
    | inr o => exact lowWindowOppositeBasis_none x hx
  · apply Finset.sum_congr rfl
    intro word _
    rw [← Fintype.prod_subtype_mul_prod_subtype inside]
    congr 2
    apply Finset.prod_congr rfl
    rintro ⟨i,hi⟩ _
    cases i with
    | inl n =>
      simpa [lowWindowMixedBasis, lowWindowMixedWeight] using
        (ordinaryPairForm_normalBasis (R := R) (labels (.inl n)).1 (labels (.inl n)).2 (word (.inl n)))
    | inr o =>
      simpa [lowWindowMixedBasis, lowWindowMixedWeight] using
        (ordinaryPairForm_oppositeBasis (R := R) (labels (.inr o)).1 (labels (.inr o)).2 (word (.inr o)))

/-- Requests in one mixed-window group share the stored matrix. Their
active sets select rows while the pair bits and outside labels stay fixed. -/
theorem lowWindowRestrictedMixedMatrix_read {N O Q J R : Type*}
    [Fintype N] [Fintype O] [DecidableEq N] [DecidableEq O] [CommRing R]
    (inside : N ⊕ O → Prop) [DecidablePred inside] (cap : ℕ)
    (anchor : N ⊕ O → Bool × Bool) (labels : Q → N ⊕ O → Bool × Bool)
    (raw : J → ((i : N ⊕ O) → LowWindowLetter i) → R)
    (pairFixed : ∀ q i, inside i → lowWindowMixedPair (labels q) i = lowWindowMixedPair anchor i)
    (outsideFixed : ∀ q i, ¬inside i → labels q i = anchor i)
    (q : Q) (j : J) :
    let selector : Matrix Q (LowWindowCoordinate {i // inside i} cap) R :=
      fun q => lowWindowSelectorRow cap
        (Finset.univ.filter fun i : {i // inside i} => lowWindowMixedActive (labels q) i.val = true)
    let stored : Matrix (LowWindowCoordinate {i // inside i} cap) J R :=
      fun s j => lowWindowStoredVector cap (fun i => lowWindowMixedPair anchor i.val)
        (lowWindowForward (fun i => lowWindowMixedBasis i.val)
          (lowWindowRestrictedRaw inside (fun i => lowWindowMixedWeight anchor i.val) (raw j))) s
    (selector * stored) q j = lowWindowRestrictedMixedRead inside cap (labels q) (raw j) := by
  have hp : (fun i : {i // inside i} => lowWindowMixedPair (labels q) i.val) =
      fun i => lowWindowMixedPair anchor i.val := funext fun i => pairFixed q i.val i.property
  have hw : (fun (i : {i // ¬inside i}) (x : LowWindowLetter i.val) =>
      lowWindowMixedWeight (R := R) (labels q) i.val x) =
      fun i x => lowWindowMixedWeight (R := R) anchor i.val x := by
    funext i x
    obtain ⟨i, hi⟩ := i
    cases i <;> simp [lowWindowMixedWeight, outsideFixed q _ hi]
  dsimp only
  unfold lowWindowRestrictedMixedRead
  dsimp only
  change (∑ s : LowWindowCoordinate {i // inside i} cap, _) =
    ∑ s : LowWindowCoordinate {i // inside i} cap,
      lowWindowSelectorRow cap (Finset.univ.filter fun i : {i // inside i} =>
        lowWindowMixedActive (labels q) i.val = true) s *
      lowWindowStoredVector cap (fun i => lowWindowMixedPair (labels q) i.val)
        (lowWindowForward (fun i => lowWindowMixedBasis i.val)
          (lowWindowRestrictedRaw inside (fun i => lowWindowMixedWeight (labels q) i.val) (raw j))) s
  rw [hp, hw]

/-- A group records one pair bit inside the window and both label
bits outside it. -/
abbrev LowWindowMixedGroup {I : Type*} (inside : I → Prop) :=
  ({i // inside i} → Bool) × ({i // ¬inside i} → Bool × Bool)

def lowWindowMixedGroupKey {N O : Type*} (inside : N ⊕ O → Prop)
    (labels : N ⊕ O → Bool × Bool) : LowWindowMixedGroup inside :=
  (fun i => lowWindowMixedPair labels i.val, fun i => labels i.val)

def lowWindowMixedGroupAnchor {N O : Type*} (inside : N ⊕ O → Prop)
    [DecidablePred inside] (group : LowWindowMixedGroup inside) : N ⊕ O → Bool × Bool :=
  (lowWindowSplit inside).symm
    ((fun i => match i.val with
      | .inl _ => (group.1 i, false)
      | .inr _ => (false, group.1 i)), group.2)

theorem lowWindowMixedGroupAnchor_key {N O : Type*} (inside : N ⊕ O → Prop)
    [DecidablePred inside] (group : LowWindowMixedGroup inside) :
    lowWindowMixedGroupKey inside (lowWindowMixedGroupAnchor inside group) = group := by
  unfold lowWindowMixedGroupKey lowWindowMixedGroupAnchor
  apply Prod.ext
  · funext i
    obtain ⟨i, hi⟩ := i
    cases i <;> simp [lowWindowSplit, hi, lowWindowMixedPair]
  · funext i
    exact dif_neg i.property

theorem lowWindowMixedGroup_card {I : Type*} [DecidableEq I] (inside : I → Prop)
    [Fintype {i // inside i}] [Fintype {i // ¬inside i}] :
    Fintype.card (LowWindowMixedGroup inside) =
      2^(Fintype.card {i // inside i}) * 4^(Fintype.card {i // ¬inside i}) := by
  simp [LowWindowMixedGroup, Fintype.card_fun, Fintype.card_prod]

/-- On a concrete request group, the selector recovers the requested
window read with a shared stored matrix and no choice of a representative. -/
theorem lowWindowRestrictedMixedMatrix_group {N O Q J R : Type*}
    [Fintype N] [Fintype O] [DecidableEq N] [DecidableEq O] [CommRing R]
    (inside : N ⊕ O → Prop) [DecidablePred inside] (cap : ℕ)
    (group : LowWindowMixedGroup inside) (labels : Q → N ⊕ O → Bool × Bool)
    (raw : J → ((i : N ⊕ O) → LowWindowLetter i) → R)
    (q : {q // lowWindowMixedGroupKey inside (labels q) = group}) (j : J) :
    let anchor := lowWindowMixedGroupAnchor inside group
    let selector : Matrix {q // lowWindowMixedGroupKey inside (labels q) = group}
        (LowWindowCoordinate {i // inside i} cap) R :=
      fun q => lowWindowSelectorRow cap
        (Finset.univ.filter fun i : {i // inside i} => lowWindowMixedActive (labels q.val) i.val = true)
    let stored : Matrix (LowWindowCoordinate {i // inside i} cap) J R :=
      fun s j => lowWindowStoredVector cap (fun i => group.1 i)
        (lowWindowForward (fun i => lowWindowMixedBasis i.val)
          (lowWindowRestrictedRaw inside (fun i => lowWindowMixedWeight anchor i.val) (raw j))) s
    (selector * stored) q j = lowWindowRestrictedMixedRead inside cap (labels q.val) (raw j) := by
  let anchor := lowWindowMixedGroupAnchor inside group
  have ha := lowWindowMixedGroupAnchor_key inside group
  have same (p : {p // lowWindowMixedGroupKey inside (labels p) = group}) :
      lowWindowMixedGroupKey inside (labels p.val) = lowWindowMixedGroupKey inside anchor :=
    p.property.trans ha.symm
  have hp : (fun i : {i // inside i} => lowWindowMixedPair anchor i.val) = group.1 :=
    congrArg Prod.fst ha
  have h := lowWindowRestrictedMixedMatrix_read inside cap anchor
    (fun (p : {p : Q // lowWindowMixedGroupKey inside (labels p) = group}) => labels p.val) raw
    (fun p i hi => congrFun (congrArg Prod.fst (same p)) ⟨i,hi⟩)
    (fun p i hi => congrFun (congrArg Prod.snd (same p)) ⟨i,hi⟩) q j
  simpa only [hp] using h

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open scoped BigOperators Matrix
open Polynomial
open APSP.PriceCertificate (binaryLocatorIndex binaryLocatorGood goodRestriction
  binaryLocatorIndex_left binaryLocatorIndex_right)

/-- The two inner halves of a selected locator. -/
abbrev LowRunSite (M : ℕ) := Fin M ⊕ Fin M

/-- Each word is in operand order: its own normal half, then its own
opposite half. -/
structure LowRunFactors (R : Type*) (M k : ℕ) where
  left : AlignedRawHalf M k → R
  right : AlignedRawHalf M k → R

private def lowRunSwap {M : ℕ} : LowRunSite M → Bool :=
  Sum.elim (fun _ => false) (fun _ => true)

private def lowRunNormal {R : Type*} [Zero R] [One R] {M k : ℕ}
    (i : LowRunSite M) (word : AlignedRawHalf M k) (letter : Fin 4) : R :=
  if letter = word.1 (.inl (Sum.elim id id i)) then 1 else 0

private def lowRunOpposite {R : Type*} [Zero R] [One R] {M k : ℕ}
    (i : LowRunSite M) (word : AlignedRawHalf M k) (letter : Fin 3) : R :=
  if letter = word.2 (.inl (Sum.elim id id i)) then 1 else 0

private def lowRunPairNormal {R : Type*} [Zero R] [One R] {M k : ℕ}
    (i : LowRunSite M) (a b : AlignedRawHalf M k) : Fin 4 → R :=
  if lowRunSwap i then lowRunNormal i b else lowRunNormal i a

private def lowRunPairOpposite {R : Type*} [Zero R] [One R] {M k : ℕ}
    (i : LowRunSite M) (a b : AlignedRawHalf M k) : Fin 3 → R :=
  if lowRunSwap i then lowRunOpposite i a else lowRunOpposite i b

private def lowRunOuterNormal {R : Type*} [Ring R] {M k : ℕ}
    (labels : Fin k → Bool × Bool) (word : AlignedRawHalf M k) (j : Fin k) : R :=
  alignedNormalForm (some (labels j)) (fun i => if i = word.1 (.inr j) then 1 else 0)

private def lowRunOuterOpposite {R : Type*} [Ring R] {M k : ℕ}
    (labels : Fin k → Bool × Bool) (word : AlignedRawHalf M k) (j : Fin k) : R :=
  alignedOppositeForm (some (labels j)) (fun i => if i = word.2 (.inr j) then 1 else 0)

/-- Attach the ordinary outer factors to their own raw operand. -/
def lowRunRawFactors {R : Type*} [CommRing R] {M k : ℕ}
    (left right : (Fin (M+k) → Fin 4) → (Fin (M+k) → Fin 3) → R)
    (QL QR : WalshBandBlock M k)
    (normalL normalR signsL signsR : Fin k → Bool) : LowRunFactors R M k :=
  let eL := (APSP.PriceCertificate.binaryLocatorIndex M k QL).symm
  let eR := (APSP.PriceCertificate.binaryLocatorIndex M k QR).symm
  let labelsL := fun j => (normalL j, signsL j)
  let labelsR := fun j => (normalR j, signsR j)
  ⟨fun a =>
    left (a.1 ∘ eL) (a.2 ∘ eR) *
      ((∏ j, lowRunOuterNormal labelsL a j) * ∏ j, lowRunOuterOpposite labelsR a j),
   fun b =>
    right (b.1 ∘ eR) (b.2 ∘ eL) *
      ((∏ j, lowRunOuterNormal labelsR b j) * ∏ j, lowRunOuterOpposite labelsL b j)⟩

/-- Read the actual signed-run arrays, and attach to each operand just the
ordinary outer factors belonging to that operand. -/
def walshLowRunFactors {R : Type*} [CommRing R] {M k : ℕ}
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform R M k) (QL QR : WalshBandBlock M k)
    (normalL normalR signsL signsR : Fin k → Bool) (run : ℤ) : LowRunFactors R M k :=
  lowRunRawFactors (walshGlobalOperand false good Γ Ξ left run)
    (walshGlobalOperand true good Γ Ξ right run) QL QR normalL normalR signsL signsR

/-- Inner kernel selected by one site, written as an integer-coefficient
basis evaluation over any commutative ring. -/
noncomputable def lowRunResidualPolynomial {R : Type*} [CommRing R] {M k : ℕ}
    (factors : LowRunFactors R M k) : R[X] :=
  ∑ a, ∑ b, C (factors.left a * factors.right b) *
    ∏ i : LowRunSite M,
      (X * C (alignedInnerKernel (lowRunPairNormal i a b) (lowRunPairOpposite i a b)) +
        C (alignedNormalForm none (lowRunPairNormal i a b) *
          alignedOppositeForm none (lowRunPairOpposite i a b)))

/-- The channel polynomial obtained by contracting the inner sites on
one operand only. -/
noncomputable def lowRunChannelPolynomial {R : Type*} [CommRing R] {M k : ℕ}
    (right : Bool) (operand : AlignedRawHalf M k → R)
    (channel : Finset (LowRunSite M)) : R[X] :=
  ∑ a, C (operand a) *
    ∏ i : LowRunSite M,
      if lowRunSwap i = right then
        alignedChannelNormal (decide (i ∈ channel)) (lowRunNormal i a)
      else
        alignedChannelOpposite (decide (i ∈ channel)) (lowRunOpposite i a)

private theorem lowRunSwap_false {P : Type*} (b : Bool) (a c : P) :
    (if b = false then a else c) = if b then c else a := by
  cases b <;> rfl

/-- For every degree below the cutoff, the actual signed-run coefficient
is a sum of products of separate left and right channel contractions. -/
theorem lowRunResidualPolynomial_coeff {R : Type*} [CommRing R] {M k : ℕ}
    (factors : LowRunFactors R M k) (degree cutoff : ℕ) (hd : degree < cutoff) :
    (lowRunResidualPolynomial factors).coeff degree =
      (∑ channel ∈ (Finset.univ : Finset (LowRunSite M)).powerset.filter
          (fun (s : Finset (LowRunSite M)) => s.card < cutoff),
        X^channel.card *
          (lowRunChannelPolynomial false factors.left channel *
           lowRunChannelPolynomial true factors.right channel)).coeff degree := by
  simpa [lowRunResidualPolynomial, lowRunPairNormal, lowRunPairOpposite, lowRunChannelPolynomial,
    lowRunSwap_false] using
    (alignedChannel_bilinearCoeff Finset.univ lowRunSwap factors.left factors.right
      lowRunNormal lowRunNormal lowRunOpposite lowRunOpposite degree cutoff hd)

/-- Write the readout in scalar coefficients without changing the
underlying coefficient ring or the cyclic modulus. -/
theorem lowRunResidualPolynomial_coeff_sum {R : Type*} [CommRing R] {M k : ℕ}
    (factors : LowRunFactors R M k) (degree cutoff : ℕ) (hd : degree < cutoff) :
    (lowRunResidualPolynomial factors).coeff degree =
      ∑ channel ∈ (Finset.univ : Finset (LowRunSite M)).powerset.filter
          (fun (s : Finset (LowRunSite M)) => s.card ≤ degree),
        ∑ i ∈ Finset.range (degree-channel.card+1),
          (lowRunChannelPolynomial false factors.left channel).coeff i *
            (lowRunChannelPolynomial true factors.right channel).coeff (degree-channel.card-i) := by
  rw [lowRunResidualPolynomial_coeff factors degree cutoff hd]
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow_mul']
  rw [Finset.sum_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro channel _
  by_cases h : channel.card ≤ degree
  · have hcut : channel.card < cutoff := lt_of_le_of_lt h hd
    rw [if_pos hcut, if_pos h, if_pos h, Polynomial.coeff_mul]
    exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (lowRunChannelPolynomial false factors.left channel).coeff i *
        (lowRunChannelPolynomial true factors.right channel).coeff j)
      (degree-channel.card)
  · simp [h]



/-- The alternating coefficient for one formal degree in the low part. -/
def lowRunResidualWeight (sites degree cutoff : ℕ) : ℤ :=
  (-1 : ℤ)^(cutoff-degree-1) * (sites-degree-1).choose (cutoff-degree-1)

/-- The alternating normalization applies over the cyclic coefficient
ring as well as over the integers. -/
theorem alignedResidualPolynomial_eval_ring {I R : Type*} [DecidableEq I] [CommRing R]
    (sites : Finset I) (cutoff : ℕ) (hcut : cutoff ≤ sites.card) (inner privateKernel : I → R) :
    (∑ u ∈ sites.powerset.filter (fun u => u.card < cutoff),
      (∏ i ∈ u, (inner i - privateKernel i)) * ∏ i ∈ sites \ u, privateKernel i) =
    ∑ d ∈ Finset.range cutoff, (lowRunResidualWeight sites.card d cutoff : R) *
      (∏ i ∈ sites, (X * C (inner i) + C (privateKernel i))).coeff d := by
  let small := sites.powerset.filter (fun u => u.card < cutoff)
  let tensor (s : Finset I) := (∏ i ∈ s, inner i) * ∏ i ∈ sites \ s, privateKernel i
  have hsum :
      (∑ u ∈ small, (∏ i ∈ u, (inner i - privateKernel i)) * ∏ i ∈ sites \ u, privateKernel i) =
        ∑ u ∈ small, ∑ s ∈ small,
          if s ⊆ u then (-1 : R)^(u.card-s.card) * tensor s else 0 := by
    apply Finset.sum_congr rfl
    intro u hu
    obtain ⟨hus,huc⟩ := Finset.mem_filter.mp hu
    have hus := Finset.mem_powerset.mp hus
    have hf : small.filter (· ⊆ u) = u.powerset := by
      ext s
      simp only [small, Finset.mem_powerset, Finset.mem_filter]
      exact ⟨fun h => h.2, fun hs => ⟨⟨hs.trans hus,(Finset.card_le_card hs).trans_lt huc⟩,hs⟩⟩
    rw [← Finset.sum_filter,hf]
    simp only [sub_eq_add_neg,Finset.prod_add,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro s hs
    have hsu := Finset.mem_powerset.mp hs
    have hd : Disjoint (sites \ u) (u \ s) :=
      Finset.disjoint_of_subset_right Finset.sdiff_subset disjoint_sdiff_self_left
    have hp : (∏ i ∈ u \ s, privateKernel i) * (∏ i ∈ sites \ u, privateKernel i) =
        ∏ i ∈ sites \ s, privateKernel i := by
      rw [mul_comm, ← Finset.prod_union hd, Finset.sdiff_union_sdiff_cancel hus hsu]
    rw [Finset.prod_neg,Finset.card_sdiff_of_subset hsu]
    unfold tensor
    rw [← hp]
    ring
  have hcoeff (s : Finset I) (hs : s ∈ small) :
      (∑ u ∈ small.filter (fun u => s ⊆ u), (-1 : R)^(u.card-s.card)) =
        (lowRunResidualWeight sites.card s.card cutoff : R) := by
    obtain ⟨hss,hsc⟩ := Finset.mem_filter.mp hs
    have hf : small.filter (fun u => s ⊆ u) =
        sites.powerset.filter (fun u => s ⊆ u ∧ u.card < cutoff) := by
      ext u
      simp only [small,Finset.mem_filter]
      tauto
    rw [hf]
    have hz := congrArg (Int.castRingHom R)
      (alignedResidual_coefficient sites s cutoff (Finset.mem_powerset.mp hss) hsc hcut)
    simpa only [map_sum,map_mul,map_pow,map_neg,map_one,Int.coe_castRingHom,
      lowRunResidualWeight, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] using hz
  have hfirst :
      (∑ u ∈ small, (∏ i ∈ u, (inner i - privateKernel i)) * ∏ i ∈ sites \ u, privateKernel i) =
        ∑ s ∈ small, (lowRunResidualWeight sites.card s.card cutoff : R) * tensor s := by
    rw [hsum,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s hs
    rw [← Finset.sum_filter, ← Finset.sum_mul, hcoeff s hs]
  change (∑ u ∈ small, _) = _
  rw [hfirst]
  have hmap : ∀ s ∈ small, s.card ∈ Finset.range cutoff := fun _ hs =>
    Finset.mem_range.mpr (Finset.mem_filter.mp hs).2
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  apply Finset.sum_congr rfl
  intro d hd
  have hf : small.filter (fun s => s.card = d) = sites.powersetCard d := by
    ext s
    simp only [small,Finset.mem_filter,Finset.mem_powerset,Finset.mem_powersetCard]
    exact ⟨fun ⟨⟨hs,_⟩,he⟩ => ⟨hs,he⟩,
      fun ⟨hs,he⟩ => ⟨⟨hs,he ▸ Finset.mem_range.mp hd⟩,he⟩⟩
  rw [hf,alignedResidualPolynomial_coeff,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [(Finset.mem_powersetCard.mp hs).2]

open Classical in
/-- Partition the five-term leaves by the coordinates carrying a nonempty label.
The truncated tensor keeps precisely the leaves below the cutoff. -/
theorem alignedLowLeaf_sum {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]
    (x : I → Fin 4 → R) (y : I → Fin 3 → R) (cutoff : ℕ) :
    (∑ leaf : I → Option (Bool × Bool),
      if (Finset.univ.filter (fun i => leaf i ≠ none)).card < cutoff then
        ∏ i, alignedNormalForm (leaf i) (x i) * alignedOppositeForm (leaf i) (y i)
      else 0) =
    ∑ u ∈ (Finset.univ : Finset I).powerset.filter (fun u => u.card < cutoff),
      (∏ i ∈ u, (alignedInnerKernel (x i) (y i) -
        alignedNormalForm none (x i) * alignedOppositeForm none (y i))) *
      ∏ i ∈ Finset.univ \ u, alignedNormalForm none (x i) * alignedOppositeForm none (y i) := by
  let w (i : I) (label : Option (Bool × Bool)) :=
    alignedNormalForm label (x i) * alignedOppositeForm label (y i)
  let mask (leaf : I → Option (Bool × Bool)) := Finset.univ.filter fun i => leaf i ≠ none
  have hlocal (u : Finset I) (i : I) :
      (∑ label, if (label ≠ none ↔ i ∈ u) then w i label else 0) =
        if i ∈ u then alignedInnerKernel (x i) (y i) - w i none else w i none := by
    by_cases h : i ∈ u
    · simp only [h, iff_true, ite_true, ne_eq]
      rw [Fintype.sum_option]
      simp only [ite_false, not_true_eq_false, zero_add, Option.some_ne_none, not_false_eq_true, ite_true]
      have hfive := alignedFiveTerm (x i) (y i)
      change (∑ label, w i label) = _ at hfive
      rw [Fintype.sum_option] at hfive
      rw [← hfive, add_sub_cancel_left]
    · simp only [h, iff_false, not_not, ite_false]
      rw [Fintype.sum_option]
      simp
  have hmask (u : Finset I) :
      (∑ leaf : I → Option (Bool × Bool),
        if mask leaf = u then ∏ i, w i (leaf i) else 0) =
      ∏ i, if i ∈ u then alignedInnerKernel (x i) (y i) - w i none else w i none := by
    simp_rw [← hlocal]
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro leaf _
    have hiff : mask leaf = u ↔ ∀ i, (leaf i ≠ none ↔ i ∈ u) := by
      simp only [Finset.ext_iff, mask, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : mask leaf = u
    · simp only [h, ite_true, hiff.mp h]
    · rw [if_neg h]
      obtain ⟨i, hi⟩ := not_forall.mp (fun h' => h (hiff.mpr h'))
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  change (∑ leaf, if (mask leaf).card < cutoff then ∏ i, w i (leaf i) else 0) = _
  rw [← Finset.sum_filter]
  have hmap (leaf : I → Option (Bool × Bool))
      (h : leaf ∈ Finset.univ.filter (fun leaf => (mask leaf).card < cutoff)) :
      mask leaf ∈ (Finset.univ : Finset I).powerset.filter (fun u => u.card < cutoff) :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), (Finset.mem_filter.mp h).2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  apply Finset.sum_congr rfl
  intro u hu
  have hcut := (Finset.mem_filter.mp hu).2
  have hf : (Finset.univ.filter (fun leaf => (mask leaf).card < cutoff)).filter
      (fun leaf => mask leaf = u) = Finset.univ.filter (fun leaf => mask leaf = u) := by
    ext leaf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨And.right, fun h => ⟨h ▸ hcut, h⟩⟩
  rw [hf, Finset.sum_filter, hmask, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ u)]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sdiff_eq_filter, w]
  congr 1
  · apply Finset.prod_congr rfl
    intro i hi
    exact if_pos hi
  · apply Finset.prod_congr rfl
    intro i hi
    exact if_neg (Finset.mem_filter.mp hi).2

/-- The low contribution retaining fewer than the cutoff ordinary sites. -/
def lowRunNumerator {R : Type*} [CommRing R] {M k : ℕ}
    (factors : LowRunFactors R M k) (cutoff : ℕ) : R :=
  ∑ a, ∑ b, (factors.left a * factors.right b) *
    ∑ u ∈ (Finset.univ : Finset (LowRunSite M)).powerset.filter (fun u => u.card < cutoff),
      (∏ i ∈ u,
        (alignedInnerKernel (lowRunPairNormal i a b) (lowRunPairOpposite i a b) -
          alignedNormalForm none (lowRunPairNormal i a b) *
            alignedOppositeForm none (lowRunPairOpposite i a b))) *
      ∏ i ∈ Finset.univ \ u, alignedNormalForm none (lowRunPairNormal i a b) *
        alignedOppositeForm none (lowRunPairOpposite i a b)

open Classical in
/-- The low numerator is exactly the sum over the retained leaves of each
pair of signed-run words. -/
theorem lowRunNumerator_eq_leaf_sum {R : Type*} [CommRing R] {M k : ℕ}
    (factors : LowRunFactors R M k) (cutoff : ℕ) :
    lowRunNumerator factors cutoff =
      ∑ a, ∑ b, (factors.left a * factors.right b) *
        ∑ leaf : LowRunSite M → Option (Bool × Bool),
          if (Finset.univ.filter (fun i => leaf i ≠ none)).card < cutoff then
            ∏ i, alignedNormalForm (leaf i) (lowRunPairNormal i a b) *
              alignedOppositeForm (leaf i) (lowRunPairOpposite i a b)
          else 0 := by
  unfold lowRunNumerator
  simp_rw [alignedLowLeaf_sum]

/-- Read the low numerator using the anchored alternating weights. -/
theorem lowRunNumerator_eq {R : Type*} [CommRing R] {M k : ℕ}
    (factors : LowRunFactors R M k) (cutoff : ℕ)
    (hc : cutoff ≤ Fintype.card (LowRunSite M)) :
    lowRunNumerator factors cutoff =
      ∑ d ∈ Finset.range cutoff, (lowRunResidualWeight (Fintype.card (LowRunSite M)) d cutoff : R) *
        (lowRunResidualPolynomial factors).coeff d := by
  have hc' : cutoff ≤ (Finset.univ : Finset (LowRunSite M)).card := hc
  unfold lowRunNumerator lowRunResidualPolynomial
  simp_rw [alignedResidualPolynomial_eval_ring _ _ hc', Finset.mul_sum]
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range cutoff)]
  simp only [Finset.card_univ, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  ring

/-- Read an integer coefficient at the specified cyclic residue. -/
def lowRunCyclicObserve {q : ℕ} (residue : ZMod q) :
    AddMonoidAlgebra ℤ (ZMod q) →+ ℤ where
  toFun x := x.coeff residue
  map_zero' := rfl
  map_add' x y := by simp

/-- The observation supplied to the integer selector for one formal
degree and one cyclic residue. -/
noncomputable def lowRunChannelObserve {q : ℕ} (degree : ℕ) (residue : ZMod q) :
    (AddMonoidAlgebra ℤ (ZMod q))[X] →+ ℤ where
  toFun x := (x.coeff degree).coeff residue
  map_zero' := by simp
  map_add' x y := by simp


/-- The channels surviving the low cutoff, before selecting degrees. -/
def lowRunChannels (M cutoff : ℕ) : Finset (Finset (LowRunSite M)) :=
  (Finset.univ : Finset (LowRunSite M)).powerset.filter (fun s => s.card < cutoff)

theorem lowRunChannels_card (M cutoff : ℕ) :
    (lowRunChannels M cutoff).card =
      ∑ s ∈ Finset.range cutoff, (2*M).choose s := by
  have hm : Set.MapsTo Finset.card (lowRunChannels M cutoff : Set (Finset (LowRunSite M)))
      (Finset.range cutoff : Set ℕ) := fun u hu =>
    Finset.mem_range.mpr (Finset.mem_filter.mp hu).2
  rw [Finset.card_eq_sum_card_fiberwise hm]
  apply Finset.sum_congr rfl
  intro s hs
  have hf : (lowRunChannels M cutoff).filter (fun u => u.card = s) =
      (Finset.univ : Finset (LowRunSite M)).powersetCard s := by
    ext u
    simp only [lowRunChannels, Finset.powersetCard_eq_filter, Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ Finset.mem_range.mp hs⟩, h.2⟩⟩
  rw [hf, Finset.card_powersetCard, Finset.card_univ]
  simp [two_mul]

/-- A positive cutoff has an explicit finite entropy bound on its
channel count. A zero cutoff has an empty channel set. -/
theorem lowRunChannels_entropy_upper (M cutoff : ℕ) (ht : 0 < cutoff)
    (hhalf : cutoff - 1 ≤ M) :
    ((lowRunChannels M cutoff).card : ℝ) ≤
      (cutoff : ℝ) * Real.exp (APSP.PriceCertificate.selectionEntropy (2*M) (cutoff-1)) := by
  have he : (lowRunChannels M cutoff).card =
      APSP.PriceCertificate.binaryBallVolume (2*M) (cutoff-1) := by
    rw [lowRunChannels_card, APSP.PriceCertificate.binaryBallVolume_eq_sum_choose]
    rw [show cutoff-1+1 = cutoff by omega]
  rw [he]
  have h := APSP.PriceCertificate.binaryBallVolume_entropy_upper (2*M) (cutoff-1) (by omega)
  have hc : ((cutoff-1 : ℕ) : ℝ)+1 = (cutoff : ℝ) := by
    exact_mod_cast (show cutoff-1+1 = cutoff by omega)
  rw [hc] at h
  exact h





/-- The complementary contraction keeps leaves at or above the cutoff.
The count excludes the fixed outer coordinates of the locator. -/
noncomputable def highRunNumerator {R : Type*} [CommRing R] {M k : ℕ}
    (factors : LowRunFactors R M k) (cutoff : ℕ) : R :=
  ∑ a, ∑ b, (factors.left a * factors.right b) *
    ∑ leaf : LowRunSite M → Option (Bool × Bool),
      if cutoff ≤ (Finset.univ.filter (fun i => leaf i ≠ none)).card then
        ∏ i, alignedNormalForm (leaf i) (lowRunPairNormal i a b) *
          alignedOppositeForm (leaf i) (lowRunPairOpposite i a b)
      else 0

/-- The cutoff partitions the signed-run contraction exactly, including
at zero and at cutoffs larger than the number of inner sites. -/
theorem lowHighRunNumerator_sum {R : Type*} [CommRing R] {M k : ℕ}
    (factors : LowRunFactors R M k) (cutoff : ℕ) :
    lowRunNumerator factors cutoff + highRunNumerator factors cutoff =
      ∑ a, ∑ b, (factors.left a * factors.right b) *
        ∏ i, alignedInnerKernel (lowRunPairNormal i a b) (lowRunPairOpposite i a b) := by
  rw [lowRunNumerator_eq_leaf_sum, highRunNumerator, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  rw [← mul_add, ← Finset.sum_add_distrib, ← alignedFiveTerm_tensor]
  congr 1
  apply Finset.sum_congr rfl
  intro leaf _
  by_cases h : (Finset.univ.filter (fun i => leaf i ≠ none)).card < cutoff
  · simp [h, Nat.not_le_of_lt h]
  · simp [h, Nat.le_of_not_gt h]


private theorem lowRunInner_delta {R : Type*} [CommRing R] (a : Fin 4) (b : Fin 3) :
    alignedInnerKernel (fun i => if i = a then (1 : R) else 0)
      (fun i => if i = b then 1 else 0) = (alignedInnerCoefficient a b : R) := by
  fin_cases a <;> fin_cases b <;> norm_num [alignedInnerKernel, alignedInnerCoefficient]

private theorem lowRunOuter_delta {R : Type*} [CommRing R] (label : Bool × Bool)
    (a : Fin 4) (b : Fin 3) :
    alignedNormalForm (some label) (fun i => if i = a then (1 : R) else 0) *
      alignedOppositeForm (some label) (fun i => if i = b then 1 else 0) =
        (alignedOuterCoefficient label a b : R) := by
  obtain ⟨p,q⟩ := label
  cases p <;> cases q <;> fin_cases a <;> fin_cases b <;>
    norm_num [alignedNormalForm, alignedOppositeForm, alignedOuterCoefficient]

/-- Splitting an arbitrary raw run into its low numerator and high leaves
preserves its full contraction. Raw operands can already include crops and
translation routing. -/
theorem lowHighRawRun_sum {R : Type*} [CommRing R] {M k : ℕ}
    (left right : (Fin (M+k) → Fin 4) → (Fin (M+k) → Fin 3) → R)
    (QL QR : WalshBandBlock M k) (normalL normalR signsL signsR : Fin k → Bool)
    (cutoff : ℕ) :
    let f := lowRunRawFactors left right QL QR normalL normalR signsL signsR
    let eL := (APSP.PriceCertificate.binaryLocatorIndex M k QL).symm
    let eR := (APSP.PriceCertificate.binaryLocatorIndex M k QR).symm
    lowRunNumerator f cutoff + highRunNumerator f cutoff =
      ∑ l : AlignedRawHalf M k, ∑ r : AlignedRawHalf M k,
        (↑(walshHalfKernel normalL signsL l * walshHalfKernel normalR signsR r) : R) *
          (left (l.1 ∘ eL) (r.2 ∘ eR) * right (r.1 ∘ eR) (l.2 ∘ eL)) := by
  dsimp only
  rw [lowHighRunNumerator_sum]
  let swapOpp (p : AlignedRawHalf M k × AlignedRawHalf M k) :=
    ((p.1.1,p.2.2),(p.2.1,p.1.2))
  let e : (AlignedRawHalf M k × AlignedRawHalf M k) ≃
      (AlignedRawHalf M k × AlignedRawHalf M k) :=
    ⟨swapOpp, swapOpp, fun _ => rfl, fun _ => rfl⟩
  simp_rw [← Fintype.sum_prod_type']
  apply Fintype.sum_equiv e
  rintro ⟨a,b⟩
  dsimp only [e, Equiv.coe_fn_mk, swapOpp]
  simp only [lowRunRawFactors, Fintype.prod_sum_type,
    lowRunPairNormal, lowRunPairOpposite, lowRunSwap, Sum.elim_inl, Sum.elim_inr,
    Bool.false_eq_true, ite_false, ite_true]
  simp only [walshHalfKernel, Int.cast_mul, Int.cast_prod, lowRunOuterNormal, lowRunOuterOpposite]
  have hInnerL (i : Fin M) :
      alignedInnerKernel (lowRunNormal (.inl i) a) (lowRunOpposite (.inl i) b) =
        (alignedInnerCoefficient (a.1 (.inl i)) (b.2 (.inl i)) : R) :=
    lowRunInner_delta _ _
  have hInnerR (i : Fin M) :
      alignedInnerKernel (lowRunNormal (.inr i) b) (lowRunOpposite (.inr i) a) =
        (alignedInnerCoefficient (b.1 (.inl i)) (a.2 (.inl i)) : R) :=
    lowRunInner_delta _ _
  simp_rw [hInnerL, hInnerR]
  have hout (n s : Fin k → Bool) (u : Fin M ⊕ Fin k → Fin 4) (v : Fin M ⊕ Fin k → Fin 3) :
      (∏ j, (alignedOuterCoefficient (n j,s j) (u (.inr j)) (v (.inr j)) : R)) =
      (∏ j, alignedNormalForm (some (n j,s j)) (fun i => if i = u (.inr j) then 1 else 0)) *
      ∏ j, alignedOppositeForm (some (n j,s j)) (fun i => if i = v (.inr j) then 1 else 0) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun j _ => (lowRunOuter_delta _ _ _).symm)
  rw [hout, hout]
  ac_rfl

set_option maxHeartbeats 500000 in
open Classical in
/-- The high numerator of the signed-run split equals the cutoff dictionary
sum on the same raw operands. -/
theorem highRunNumerator_eq_dictionary {R : Type} [CommRing R] {M k : ℕ}
    (left right : WalshOperandWords (M+k) → R) (QL QR : WalshBandBlock M k)
    (normalL normalR signsL signsR : Fin k → Bool) (cutoff : ℕ) :
    let query := Sum.elim (highWalshQueryHalf QL normalL signsL)
      (highWalshQueryHalf QR normalR signsR)
    highRunNumerator
      (lowRunRawFactors (fun a b => left (a,b)) (fun a b => right (a,b))
        QL QR normalL normalR signsL signsR) cutoff =
    ∑ word, if AlignedDescends query word ∧
        cutoff ≤ (Finset.univ.filter (fun i => query i = none ∧ word i ≠ none)).card then
      highWalshLeftDictionary left word * highWalshRightDictionary right word else 0 := by
  dsimp only
  rw [highWalshDictionary_local_sum left right QL QR normalL normalR signsL signsR cutoff]
  unfold highRunNumerator
  let eL := APSP.PriceCertificate.binaryLocatorIndex M k QL
  let eR := APSP.PriceCertificate.binaryLocatorIndex M k QR
  let pack (n o : Fin M ⊕ Fin k ≃ Fin (M+k)) :
      AlignedRawHalf M k ≃ WalshOperandWords (M+k) :=
    Equiv.prodCongr (n.arrowCongr (Equiv.refl (Fin 4))) (o.arrowCongr (Equiv.refl (Fin 3)))
  simp_rw [← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (Equiv.prodCongr (pack eL eR) (pack eR eL))
  rintro ⟨a,b⟩
  have hpack (w : AlignedRawHalf M k) (n o : Fin M ⊕ Fin k ≃ Fin (M+k)) :
      pack n o w = (w.1 ∘ n.symm, w.2 ∘ o.symm) := rfl
  have hLL (i : Fin M) : highWalshSiteEquiv QL QR (.inl (.inl i)) = .inl (eL (.inl i)) := rfl
  have hLR (i : Fin M) : highWalshSiteEquiv QL QR (.inl (.inr i)) = .inr (eR (.inl i)) := rfl
  have hRL (i : Fin k) : highWalshSiteEquiv QL QR (.inr (.inl i)) = .inl (eL (.inr i)) := rfl
  have hRR (i : Fin k) : highWalshSiteEquiv QL QR (.inr (.inr i)) = .inr (eR (.inr i)) := rfl
  simp only [Equiv.prodCongr_apply, Prod.map_apply, hpack, lowRunRawFactors, Fintype.prod_sum_type]
  simp only [hLL,hLR,hRL,hRR, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr,
    lowRunOuterNormal, lowRunOuterOpposite, highNormalWeight, highOppositeWeight]
  simp only [lowRunPairNormal, lowRunPairOpposite, lowRunSwap, Sum.elim_inl, Sum.elim_inr,
    Bool.false_eq_true, ite_false, ite_true]
  simp only [Finset.prod_mul_distrib, eL, eR]
  ac_rfl

open Classical in
/-- An additive observation of a high numerator can be taken separately
at each leaf, even when the table orders the sites differently. -/
theorem highRunNumerator_observe_reindex {I R : Type} [Fintype I] [DecidableEq I]
    [CommRing R] {M k : ℕ} (position : (Fin (M+k) ⊕ Fin (M+k)) ≃ I)
    (left right : WalshOperandWords (M+k) → R) (QL QR : WalshBandBlock M k)
    (normalL normalR signsL signsR : Fin k → Bool) (cutoff : ℕ) (observe : R →+ ℤ) :
    let q := Sum.elim (highWalshQueryHalf QL normalL signsL) (highWalshQueryHalf QR normalR signsR)
    let query := q ∘ position.symm
    observe (highRunNumerator
      (lowRunRawFactors (fun a b => left (a,b)) (fun a b => right (a,b))
        QL QR normalL normalR signsL signsR) cutoff) =
    ∑ word : I → Option (Bool × Bool),
      if AlignedDescends query word then
        if cutoff ≤ (Finset.univ.filter (fun i => query i = none ∧ word i ≠ none)).card then
          observe (highWalshLeftDictionary left (word ∘ position) *
            highWalshRightDictionary right (word ∘ position)) else 0
      else 0 := by
  dsimp only
  rw [highRunNumerator_eq_dictionary, map_sum]
  apply Fintype.sum_equiv (position.arrowCongr (Equiv.refl (Option (Bool × Bool))))
  intro word
  let q := Sum.elim (highWalshQueryHalf QL normalL signsL)
    (highWalshQueryHalf QR normalR signsR)
  have hdesc : AlignedDescends q word ↔
      AlignedDescends (q ∘ position.symm) (word ∘ position.symm) := by
    simpa only [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] using
      (highWalsh_descends_reindex position (q ∘ position.symm) (word ∘ position.symm))
  have hcard :
      (Finset.univ.filter (fun i => q i = none ∧ word i ≠ none)).card =
      (Finset.univ.filter (fun i => q (position.symm i) = none ∧ word (position.symm i) ≠ none)).card := by
    have hm :
        (Finset.univ.filter (fun i => q i = none ∧ word i ≠ none)).map position.toEmbedding =
        Finset.univ.filter (fun i => q (position.symm i) = none ∧ word (position.symm i) ≠ none) := by
      ext i
      obtain ⟨i,rfl⟩ := position.surjective i
      simp
    rw [← hm, Finset.card_map]
  have hcomp : (word ∘ position.symm) ∘ position = word := by
    funext i
    simp
  change observe (if AlignedDescends q word ∧
    cutoff ≤ (Finset.univ.filter (fun i => q i = none ∧ word i ≠ none)).card then
      highWalshLeftDictionary left word * highWalshRightDictionary right word else 0) =
    if AlignedDescends (q ∘ position.symm) (word ∘ position.symm) then
      if cutoff ≤ (Finset.univ.filter
        (fun i => q (position.symm i) = none ∧ word (position.symm i) ≠ none)).card then
        observe (highWalshLeftDictionary left ((word ∘ position.symm) ∘ position) *
          highWalshRightDictionary right ((word ∘ position.symm) ∘ position)) else 0
    else 0
  rw [hcomp]
  by_cases hd : AlignedDescends q word
  · have hg := hdesc.mp hd
    by_cases ht : cutoff ≤ (Finset.univ.filter (fun i => q i = none ∧ word i ≠ none)).card
    · have htg : cutoff ≤ (Finset.univ.filter
          (fun i => q (position.symm i) = none ∧ word (position.symm i) ≠ none)).card := hcard ▸ ht
      simp [hd, hg, ht, htg]
    · have htg : ¬cutoff ≤ (Finset.univ.filter
          (fun i => q (position.symm i) = none ∧ word (position.symm i) ≠ none)).card := hcard ▸ ht
      simp [hd, hg, ht, htg]
  · simp [hd, mt hdesc.mpr hd]





abbrev LowRunOuterLetters (k : ℕ) := (i : Fin k ⊕ Fin k) → LowWindowLetter i

/-- Combine the inner raw words with the ordinary normal and opposite
letters of a single operand. -/
def lowRunJoinOuter {M k : ℕ} (inner : (Fin M → Fin 4) × (Fin M → Fin 3))
    (outer : LowRunOuterLetters k) : AlignedRawHalf M k :=
  (Sum.elim inner.1 (fun j => outer (.inl j)), Sum.elim inner.2 (fun j => outer (.inr j)))

private def lowRunOuterEquiv (M k : ℕ) :
    AlignedRawHalf M k ≃ (LowRunOuterLetters k × ((Fin M → Fin 4) × (Fin M → Fin 3))) where
  toFun w := (fun i => match i with | .inl j => w.1 (.inr j) | .inr j => w.2 (.inr j),
    (fun i => w.1 (.inl i), fun i => w.2 (.inl i)))
  invFun p := lowRunJoinOuter p.2 p.1
  left_inv := by
    intro w
    apply Prod.ext <;> funext i <;> cases i <;> rfl
  right_inv := by
    intro p
    apply Prod.ext
    · funext i
      cases i <;> rfl
    · rfl

/-- Contract only the inner channel factors, leaving the outer letters as
the coordinates of the raw selector input. -/
noncomputable def lowRunChannelRoot {R : Type*} [CommRing R] {M k : ℕ}
    (right : Bool) (raw : AlignedRawHalf M k → R) (channel : Finset (LowRunSite M))
    (outer : LowRunOuterLetters k) : R[X] :=
  ∑ inner : (Fin M → Fin 4) × (Fin M → Fin 3),
    let w := lowRunJoinOuter inner outer
    C (raw w) *
      ∏ i : LowRunSite M,
        if lowRunSwap i = right then
          alignedChannelNormal (decide (i ∈ channel)) (lowRunNormal i w)
        else
          alignedChannelOpposite (decide (i ∈ channel)) (lowRunOpposite i w)

/-- Applying the ordinary outer weights to the raw channel root gives the
same polynomial as attaching those weights before the inner contraction. -/
theorem lowRunChannelRoot_contract {R : Type*} [CommRing R] {M k : ℕ}
    (right : Bool) (raw : AlignedRawHalf M k → R) (channel : Finset (LowRunSite M))
    (labels : Fin k ⊕ Fin k → Bool × Bool) :
    (∑ outer, (∏ i, lowWindowMixedWeight (R := R[X]) labels i (outer i)) *
      lowRunChannelRoot right raw channel outer) =
    lowRunChannelPolynomial right
      (fun w => raw w *
        ((∏ j, lowRunOuterNormal (labels ∘ Sum.inl) w j) *
          ∏ j, lowRunOuterOpposite (labels ∘ Sum.inr) w j)) channel := by
  unfold lowRunChannelRoot lowRunChannelPolynomial
  simp_rw [Finset.mul_sum, ← Fintype.sum_prod_type']
  symm
  apply Fintype.sum_equiv (lowRunOuterEquiv M k)
  intro w
  let p := lowRunOuterEquiv M k w
  have hw : lowRunJoinOuter p.2 p.1 = w := (lowRunOuterEquiv M k).symm_apply_apply w
  change _ = (∏ i, lowWindowMixedWeight (R := R[X]) labels i (p.1 i)) *
    (C (raw (lowRunJoinOuter p.2 p.1)) * _)
  rw [hw]
  simp only [Fintype.prod_sum_type, lowWindowMixedWeight, lowRunOuterNormal, lowRunOuterOpposite,
    map_mul, map_prod, Function.comp_apply]
  have hn (j : Fin k) : p.1 (.inl j) = w.1 (.inr j) := rfl
  have ho (j : Fin k) : p.1 (.inr j) = w.2 (.inr j) := rfl
  simp_rw [hn,ho]
  have hN (j : Fin k) : C (alignedNormalForm (some (labels (.inl j)))
      (fun i => if i = w.1 (.inr j) then (1 : R) else 0)) =
      alignedNormalForm (some (labels (.inl j))) (fun i => if i = w.1 (.inr j) then 1 else 0) := by
    obtain ⟨a,b⟩ := labels (.inl j)
    cases a <;> cases b <;> simp [alignedNormalForm, apply_ite C]
  have hO (j : Fin k) : C (alignedOppositeForm (some (labels (.inr j)))
      (fun i => if i = w.2 (.inr j) then (1 : R) else 0)) =
      alignedOppositeForm (some (labels (.inr j))) (fun i => if i = w.2 (.inr j) then 1 else 0) := by
    obtain ⟨a,b⟩ := labels (.inr j)
    cases a <;> cases b <;> simp [alignedOppositeForm, apply_ite C]
  simp_rw [hN,hO]
  ac_rfl


open Classical in
/-- A scheduled subwindow can read the signed-run channel using only
its local raw rare cap. The outside letters are eliminated first. -/
theorem lowRunChannelRoot_subwindow {R : Type*} [CommRing R] {M k : ℕ}
    (right : Bool) (raw : AlignedRawHalf M k → R) (channel : Finset (LowRunSite M))
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside]
    (labels : Fin k ⊕ Fin k → Bool × Bool) (cap : ℕ)
    (hraw : ∀ word : (i : {i // inside i}) → LowWindowLetter i.val,
      cap < (Finset.univ.filter (fun i => lowWindowMixedRare i.val (word i))).card →
      ∀ outside inner, raw (lowRunJoinOuter inner ((lowWindowSplit inside).symm (word,outside))) = 0) :
    lowWindowRestrictedMixedRead inside cap labels (lowRunChannelRoot right raw channel) =
    lowRunChannelPolynomial right
      (fun w => raw w *
        ((∏ j, lowRunOuterNormal (labels ∘ Sum.inl) w j) *
          ∏ j, lowRunOuterOpposite (labels ∘ Sum.inr) w j)) channel := by
  have hz (word : (i : {i // inside i}) → LowWindowLetter i.val)
      (h : cap < (Finset.univ.filter (fun i => lowWindowMixedRare i.val (word i))).card) (outside) :
      lowRunChannelRoot right raw channel ((lowWindowSplit inside).symm (word,outside)) = 0 := by
    unfold lowRunChannelRoot
    apply Finset.sum_eq_zero
    intro inner _
    dsimp only
    rw [hraw word h outside inner, map_zero, zero_mul]
  exact (lowWindowRestrictedMixed_correct inside cap labels
    (lowRunChannelRoot right raw channel) hz).trans (lowRunChannelRoot_contract right raw channel labels)

/-- Every rare letter in a selected outer window comes from one of the
operand's two raw rare sets inside the containing regions. -/
theorem lowRunSubwindowRegionalRare_card_le {M k : ℕ}
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside]
    (normalRegion oppositeRegion : Finset (Fin M ⊕ Fin k))
    (hn : ∀ j : Fin k, inside (.inl j) → Sum.inr j ∈ normalRegion)
    (ho : ∀ j : Fin k, inside (.inr j) → Sum.inr j ∈ oppositeRegion)
    (word : (i : {i // inside i}) → LowWindowLetter i.val)
    (outside : (i : {i // ¬inside i}) → LowWindowLetter i.val)
    (inner : (Fin M → Fin 4) × (Fin M → Fin 3)) :
    let rawWord := lowRunJoinOuter inner ((lowWindowSplit inside).symm (word, outside))
    (Finset.univ.filter (fun i => lowWindowMixedRare i.val (word i))).card ≤
      (alignedNormalRare rawWord.1 ∩ normalRegion).card +
        (alignedOppositeRare rawWord.2 ∩ oppositeRegion).card := by
  dsimp only
  rw [← Finset.card_disjSum]
  let embed : Fin k ⊕ Fin k ↪ (Fin M ⊕ Fin k) ⊕ (Fin M ⊕ Fin k) :=
    Function.Embedding.sumMap
      (Function.Embedding.inr : Fin k ↪ Fin M ⊕ Fin k) Function.Embedding.inr
  refine Finset.card_le_card_of_injOn (fun i => embed i.val) ?_ ?_
  · rintro ⟨i, hi⟩ hm
    have hr := (Finset.mem_filter.mp hm).2
    cases i with
    | inl j =>
      refine Finset.inl_mem_disjSum.mpr (Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hn j hi⟩)
      have he := congrFun (congrArg Prod.fst
        ((lowWindowSplit inside).apply_symm_apply (word, outside))) ⟨Sum.inl j, hi⟩
      change ((lowWindowSplit inside).symm (word, outside)) (Sum.inl j) = _ at he
      change ((lowWindowSplit inside).symm (word, outside)) (Sum.inl j) = _
      exact he.trans hr
    | inr j =>
      refine Finset.inr_mem_disjSum.mpr (Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ho j hi⟩)
      have he := congrFun (congrArg Prod.fst
        ((lowWindowSplit inside).apply_symm_apply (word, outside))) ⟨Sum.inr j, hi⟩
      change ((lowWindowSplit inside).symm (word, outside)) (Sum.inr j) = _ at he
      change ((lowWindowSplit inside).symm (word, outside)) (Sum.inr j) = _
      exact he.trans hr
  · intro i _ j _ h
    exact Subtype.ext (embed.injective h)


open Classical in
/-- When the window lies in cropped regions, only the caps of those
regions are needed to read the channel. -/
theorem lowRunRegionCroppedChannel_subwindow {R : Type*} [CommRing R] {M k : ℕ}
    (right : Bool) (raw : AlignedRawHalf M k → R) (channel : Finset (LowRunSite M))
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside]
    (normalRegion oppositeRegion : Finset (Fin M ⊕ Fin k))
    (hn : ∀ j : Fin k, inside (.inl j) → Sum.inr j ∈ normalRegion)
    (ho : ∀ j : Fin k, inside (.inr j) → Sum.inr j ∈ oppositeRegion)
    (labels : Fin k ⊕ Fin k → Bool × Bool) (normalCap oppositeCap : ℕ)
    (hsupport : ∀ w, raw w ≠ 0 →
      (alignedNormalRare w.1 ∩ normalRegion).card ≤ normalCap ∧
      (alignedOppositeRare w.2 ∩ oppositeRegion).card ≤ oppositeCap) :
    lowWindowRestrictedMixedRead inside (normalCap + oppositeCap) labels
      (lowRunChannelRoot right raw channel) =
    lowRunChannelPolynomial right
      (fun w => raw w *
        ((∏ j, lowRunOuterNormal (labels ∘ Sum.inl) w j) *
          ∏ j, lowRunOuterOpposite (labels ∘ Sum.inr) w j)) channel := by
  apply lowRunChannelRoot_subwindow
  intro word h outside inner
  by_contra hz
  obtain ⟨hNormal, hOpposite⟩ := hsupport _ hz
  have hc := lowRunSubwindowRegionalRare_card_le inside normalRegion oppositeRegion
    hn ho word outside inner
  dsimp only at hc
  omega

/-- Apply all prescribed regional caps to a globally indexed operand. -/
def walshRegionalCrop {R : Type*} [Zero R] {L : ℕ} {Region : Type*}
    (regions : Finset Region) (sites : Region → Finset (Fin L))
    (normalCap oppositeCap : Region → ℕ)
    (operand : WalshOperandWords L → R) (word : WalshOperandWords L) : R :=
  if ∀ r ∈ regions, (alignedNormalRare word.1 ∩ sites r).card ≤ normalCap r ∧
      (alignedOppositeRare word.2 ∩ sites r).card ≤ oppositeCap r
    then operand word else 0

private theorem walshRegionalRare_card {I J A : Type*}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [DecidableEq A]
    (position : I ≃ J) (region : Finset J) (word : I → A) (rare : A) :
    ((Finset.univ.filter fun j => (word ∘ position.symm) j = rare) ∩ region).card =
      ((Finset.univ.filter fun i => word i = rare) ∩ region.map position.symm.toEmbedding).card := by
  have h : ((Finset.univ.filter fun j => (word ∘ position.symm) j = rare) ∩ region).map
      position.symm.toEmbedding =
      (Finset.univ.filter fun i => word i = rare) ∩ region.map position.symm.toEmbedding := by
    rw [Finset.map_inter]
    congr 1
    ext i
    simp
  rw [← h, Finset.card_map]

open Classical in
/-- Cropping the actual global operands region by region preserves each
routed contraction whose surviving normal words meet the scheduled caps. -/
theorem walshRegionalCrop_routedSum {R : Type*} [CommRing R] {M k : ℕ} {Region : Type*}
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform R M k) (QL QR : WalshBandBlock M k)
    (normalL normalR signsL signsR : Fin k → Bool)
    (l r : AlignedRawHalf M k) (regions : Finset Region)
    (sites : Region → Finset (Fin (M+k))) (capL capR : Region → ℕ)
    (keep : Prop) [Decidable keep] :
    let eL := (binaryLocatorIndex M k QL).symm
    let eR := (binaryLocatorIndex M k QR).symm
    let term := alignedRawPairTerm normalL normalR signsL signsR
      (walshGlobalPairRead good Γ Ξ left right QL QR) l r
    (keep → term ≠ 0 → ∀ j ∈ regions,
      (alignedNormalRare (l.1 ∘ eL) ∩ sites j).card ≤ capL j ∧
      (alignedNormalRare (r.1 ∘ eR) ∩ sites j).card ≤ capR j) →
    (∑ run ∈ Finset.Icc (-((M+k : ℕ) : ℤ)) (M+k : ℕ),
      if keep then
        (↑(walshHalfKernel normalL signsL l * walshHalfKernel normalR signsR r) : R) *
          (walshRegionalCrop regions sites capL capR
              (fun w => walshGlobalOperand false good Γ Ξ left run w.1 w.2)
              (l.1 ∘ eL, r.2 ∘ eR) *
            walshRegionalCrop regions sites capR capL
              (fun w => walshGlobalOperand true good Γ Ξ right run w.1 w.2)
              (r.1 ∘ eR, l.2 ∘ eL))
      else 0) = if keep then term else 0 := by
  dsimp only
  intro hs
  by_cases hk : keep
  · simp only [hk, ite_true]
    unfold walshRegionalCrop
    dsimp only
    split_ifs with hL hR hR
    · exact walshGlobalPairRunTerm_sum good Γ Ξ left right QL QR normalL normalR signsL signsR l r
    all_goals
      simp only [mul_zero, zero_mul, Finset.sum_const_zero]
      by_contra h
      have ht := hs hk (Ne.symm h)
      obtain ⟨hmL, hmR⟩ := walshRawPair_rare_match normalL normalR signsL signsR
        (walshGlobalPairRead good Γ Ξ left right QL QR) l r (Ne.symm h)
      have hc (Q : WalshBandBlock M k) (w : AlignedRawHalf M k)
          (hw : alignedOppositeRare w.2 = alignedNormalRare w.1) (j : Region) :
          (alignedOppositeRare (w.2 ∘ (binaryLocatorIndex M k Q).symm) ∩ sites j).card =
            (alignedNormalRare (w.1 ∘ (binaryLocatorIndex M k Q).symm) ∩ sites j).card := by
        change ((Finset.univ.filter _) ∩ _).card = ((Finset.univ.filter _) ∩ _).card
        rw [walshRegionalRare_card, walshRegionalRare_card]
        change (alignedOppositeRare w.2 ∩ _).card = (alignedNormalRare w.1 ∩ _).card
        rw [hw]
      first
      | exact hL (fun j hj => ⟨(ht j hj).1, (hc QR r hmR j).trans_le (ht j hj).2⟩)
      | exact hR (fun j hj => ⟨(ht j hj).2, (hc QL l hmL j).trans_le (ht j hj).1⟩)
  · simp [hk]

open Classical in
/-- The regional-cropped routed signed runs recover the scaled physical
component product for any two covering shift lists. -/
theorem walshRegionalRoutedRunBatch_correct {R : Type*} [CommRing R] {M k : ℕ} {Region : Type*}
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform R M k) (QL QR : WalshBandBlock M k)
    (hL : QL ∈ good) (hR : QR ∈ good)
    (hgL : binaryLocatorGood (Γ,Ξ) QL = true) (hgR : binaryLocatorGood (Γ,Ξ) QR = true)
    (hrL : goodRestriction (binaryLocatorIndex M k QL) Γ = true)
    (hrR : goodRestriction (binaryLocatorIndex M k QR) Γ = true)
    (normalL normalR aL aR : Fin k → Bool)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (capL capR : Region → ℕ)
    (coverL : ∀ q, ∃ s ∈ shiftsL, walshRegionalTranslationGood Γ QL regions sites capL
      (walshVectorEquiv M q) s = true)
    (coverR : ∀ q, ∃ t ∈ shiftsR, walshRegionalTranslationGood Γ QR regions sites capR
      (walshVectorEquiv M q) t = true) :
    let signsL := (walshVectorEquiv k).symm ((walshOuterRestriction Ξ QL)ᵀ *ᵥ walshVectorEquiv k aR)
    let signsR := (walshVectorEquiv k).symm ((walshOuterRestriction Ξ QR)ᵀ *ᵥ walshVectorEquiv k aL)
    (∑ i : Fin shiftsL.length, ∑ j : Fin shiftsR.length,
      let left' := walshMaskBand (walshTranslatedBand left (shiftsL.get i) (shiftsR.get j))
        (walshKeepRegionalTranslation Γ QL QR shiftsL shiftsR i j regions sites capL capR)
      let right' := walshTranslatedBand right (shiftsL.get i) (shiftsR.get j)
      let eL := (binaryLocatorIndex M k QL).symm
      let eR := (binaryLocatorIndex M k QR).symm
      ∑ l : AlignedRawHalf M k, ∑ r : AlignedRawHalf M k,
        ∑ run ∈ Finset.Icc (-((M+k : ℕ) : ℤ)) (M+k : ℕ),
          (↑(walshHalfKernel normalL signsL l * walshHalfKernel normalR signsR r) : R) *
            (walshRegionalCrop regions sites capL capR
                (fun w => walshGlobalOperand false good Γ Ξ (walshTransformBand left') run w.1 w.2)
                (l.1 ∘ eL, r.2 ∘ eR) *
              walshRegionalCrop regions sites capR capL
                (fun w => walshGlobalOperand true good Γ Ξ (walshTransformBand right') run w.1 w.2)
                (r.1 ∘ eR, l.2 ∘ eL))) =
      4^(M+k) * ∑ h, left QL normalL aL h * right QR normalR aR h := by
  dsimp only
  have htransform (band : WalshBandTransform R M k) (s t : Fin M → ZMod 2)
      (keep : ((Fin M → Bool) × (Fin M → Bool)) → Bool) :
      walshTransformBand (walshMaskBand (walshTranslatedBand band s t) keep) =
        walshMaskBand (walshTranslatedBand (walshTransformBand band) s t) keep := by
    funext Q n f h
    by_cases hh : keep h = true <;> simp [walshTransformBand, walshMaskBand, walshTranslatedBand, hh]
  have hshift (s t : Fin M → ZMod 2) :
      walshTransformBand (walshTranslatedBand right s t) =
        walshTranslatedBand (walshTransformBand right) s t := rfl
  have hterm (i : Fin shiftsL.length) (j : Fin shiftsR.length) (l r : AlignedRawHalf M k) :=
    walshRegionalCrop_routedSum good Γ Ξ
      (walshTransformBand (walshMaskBand (walshTranslatedBand left (shiftsL.get i) (shiftsR.get j))
        (walshKeepRegionalTranslation Γ QL QR shiftsL shiftsR i j regions sites capL capR)))
      (walshTransformBand (walshTranslatedBand right (shiftsL.get i) (shiftsR.get j)))
      QL QR normalL normalR
      ((walshVectorEquiv k).symm ((walshOuterRestriction Ξ QL)ᵀ *ᵥ walshVectorEquiv k aR))
      ((walshVectorEquiv k).symm ((walshOuterRestriction Ξ QR)ᵀ *ᵥ walshVectorEquiv k aL))
      l r regions sites capL capR True (fun _ hnz u hu => by
        rw [htransform, hshift] at hnz
        obtain ⟨hl, hr⟩ := walshMaskedRegionalTranslatedPair_caps good Γ Ξ
          (walshTransformBand left) (walshTransformBand right) QL QR hL hR hrL hrR
          normalL normalR _ _ l r shiftsL shiftsR i j regions sites capL capR hnz
        exact ⟨hl u hu, hr u hu⟩)
  simp only [ite_true] at hterm
  simp_rw [hterm, walshGlobalContraction_correct good Γ Ξ _ _ QL QR hL hR hgL hgR]
  simp only [← Finset.mul_sum]
  congr 1
  simpa [walshMaskBand, walshKeepRegionalTranslation, ite_mul] using
    walshTranslatedBand_routed_sum left right QL QR normalL normalR aL aR shiftsL shiftsR
      (fun h shift => walshRegionalTranslationGood Γ QL regions sites capL (walshVectorEquiv M h) shift)
      (fun h shift => walshRegionalTranslationGood Γ QR regions sites capR (walshVectorEquiv M h) shift)
      coverL coverR

/-- Full-catalog operands for a shift pair. Both the route and the
regional crop depend only on the source word and its physical band. -/
def walshRegionalSourceGatedOperands {R : Type*} [CommRing R] {M k : ℕ} {Region : Type*}
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform R M k)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (regions : Finset Region)
    (sites : Region → Finset (Fin (M+k))) (capL capR : Region → ℕ)
    (i : Fin shiftsL.length) (j : Fin shiftsR.length) (run : ℤ) :
    (WalshOperandWords (M+k) → R) × (WalshOperandWords (M+k) → R) :=
  let left' := walshRegionalSourceGatedBand false left Γ shiftsL shiftsR i j regions sites capL
  let right' := walshRegionalSourceGatedBand true right Γ shiftsL shiftsR i j regions sites capR
  ⟨walshRegionalCrop regions sites capL capR
    (fun w => walshGlobalOperand false good Γ Ξ left' run w.1 w.2),
    walshRegionalCrop regions sites capR capL
      (fun w => walshGlobalOperand true good Γ Ξ right' run w.1 w.2)⟩

open Classical in
/-- Use one source-local translation gate per operand while retaining the full catalog. -/
theorem walshRegionalSourceGatedRunBatch_correct {R : Type*} [CommRing R] {M k : ℕ} {Region : Type*}
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform R M k) (QL QR : WalshBandBlock M k)
    (hL : QL ∈ good) (hR : QR ∈ good)
    (hgL : binaryLocatorGood (Γ,Ξ) QL = true) (hgR : binaryLocatorGood (Γ,Ξ) QR = true)
    (hrL : goodRestriction (binaryLocatorIndex M k QL) Γ = true)
    (hrR : goodRestriction (binaryLocatorIndex M k QR) Γ = true)
    (normalL normalR aL aR : Fin k → Bool)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (capL capR : Region → ℕ)
    (coverL : ∀ q, ∃ s ∈ shiftsL, walshRegionalTranslationGood Γ QL regions sites capL
      (walshVectorEquiv M q) s = true)
    (coverR : ∀ q, ∃ t ∈ shiftsR, walshRegionalTranslationGood Γ QR regions sites capR
      (walshVectorEquiv M q) t = true) :
    let signsL := (walshVectorEquiv k).symm ((walshOuterRestriction Ξ QL)ᵀ *ᵥ walshVectorEquiv k aR)
    let signsR := (walshVectorEquiv k).symm ((walshOuterRestriction Ξ QR)ᵀ *ᵥ walshVectorEquiv k aL)
    (∑ i : Fin shiftsL.length, ∑ j : Fin shiftsR.length,
      let eL := (binaryLocatorIndex M k QL).symm
      let eR := (binaryLocatorIndex M k QR).symm
      ∑ l : AlignedRawHalf M k, ∑ r : AlignedRawHalf M k,
        ∑ run ∈ Finset.Icc (-((M+k : ℕ) : ℤ)) (M+k : ℕ),
          let raw := walshRegionalSourceGatedOperands good Γ Ξ left right
            shiftsL shiftsR regions sites capL capR i j run
          (↑(walshHalfKernel normalL signsL l * walshHalfKernel normalR signsR r) : R) *
            (raw.1 (l.1 ∘ eL, r.2 ∘ eR) * raw.2 (r.1 ∘ eR, l.2 ∘ eL))) =
      4^(M+k) * ∑ h, left QL normalL aL h * right QR normalR aR h := by
  simp only [walshRegionalSourceGatedOperands,walshRegionalSourceGatedBand,ite_true,ite_false,
    Bool.false_eq_true]
  let keepL (i : Fin shiftsL.length) (Q : WalshBandBlock M k) (h : Fin M → Bool) :=
    decide (APSP.PriceCertificate.routeTranslation shiftsL
      (fun q shift => walshRegionalTranslationGood Γ Q regions sites capL (walshVectorEquiv M q) shift)
      ((walshMiddleShift (shiftsL.get i)).symm h) = some i.val)
  let keepR (j : Fin shiftsR.length) (Q : WalshBandBlock M k) (h : Fin M → Bool) :=
    decide (APSP.PriceCertificate.routeTranslation shiftsR
      (fun q shift => walshRegionalTranslationGood Γ Q regions sites capR (walshVectorEquiv M q) shift)
      ((walshMiddleShift (shiftsR.get j)).symm h) = some j.val)
  let left' i j := walshTranslatedBand (walshTransformBand left) (shiftsL.get i) (shiftsR.get j)
  let right' i j := walshTranslatedBand (walshTransformBand right) (shiftsL.get i) (shiftsR.get j)
  let signsL := (walshVectorEquiv k).symm ((walshOuterRestriction Ξ QL)ᵀ *ᵥ walshVectorEquiv k aR)
  let signsR := (walshVectorEquiv k).symm ((walshOuterRestriction Ξ QR)ᵀ *ᵥ walshVectorEquiv k aL)
  have hgate (i : Fin shiftsL.length) (j : Fin shiftsR.length) :
      (fun h => keepL i QL h.1 && keepR j QR h.2) =
        walshKeepRegionalTranslation Γ QL QR shiftsL shiftsR i j regions sites capL capR := by
    funext h
    apply Bool.eq_iff_iff.mpr
    simp [keepL,keepR,walshKeepRegionalTranslation]
  have hsplit (i : Fin shiftsL.length) (j : Fin shiftsR.length) (l r : AlignedRawHalf M k) :=
    walshGlobalPairTerm_splitBlockGates good Γ Ξ (left' i j) (right' i j) QL QR hL hR
      normalL normalR signsL signsR l r (keepL i) (keepR j)
  simp_rw [hgate] at hsplit
  have hterm (i : Fin shiftsL.length) (j : Fin shiftsR.length) (l r : AlignedRawHalf M k) :=
    walshRegionalCrop_routedSum good Γ Ξ
      (walshMaskBandByBlock (left' i j) (fun Q h => keepL i Q h.1))
      (walshMaskBandByBlock (right' i j) (fun Q h => keepR j Q h.2))
      QL QR normalL normalR signsL signsR l r regions sites capL capR True (fun _ hnz u hu => by
        rw [hsplit i j l r] at hnz
        obtain ⟨hl, hr⟩ := walshMaskedRegionalTranslatedPair_caps good Γ Ξ
          (walshTransformBand left) (walshTransformBand right) QL QR hL hR hrL hrR
          normalL normalR signsL signsR l r shiftsL shiftsR i j regions sites capL capR hnz
        exact ⟨hl u hu, hr u hu⟩)
  simp only [ite_true] at hterm
  dsimp only [left', right', keepL, keepR, signsL, signsR] at hterm hsplit
  simp_rw [hterm, hsplit]
  have htransform (band : WalshBandTransform R M k) (s t : Fin M → ZMod 2)
      (keep : ((Fin M → Bool) × (Fin M → Bool)) → Bool) :
      walshTransformBand (walshMaskBand (walshTranslatedBand band s t) keep) =
        walshMaskBand (walshTranslatedBand (walshTransformBand band) s t) keep := by
    funext Q n f h
    by_cases hh : keep h = true <;> simp [walshTransformBand, walshMaskBand, walshTranslatedBand, hh]
  have hshift (s t : Fin M → ZMod 2) :
      walshTransformBand (walshTranslatedBand right s t) =
        walshTranslatedBand (walshTransformBand right) s t := rfl
  simp_rw [← htransform, ← hshift, walshGlobalContraction_correct good Γ Ξ _ _ QL QR hL hR hgL hgR]
  simp only [← Finset.mul_sum]
  congr 1
  simpa [walshMaskBand, walshKeepRegionalTranslation, ite_mul] using
    walshTranslatedBand_routed_sum left right QL QR normalL normalR aL aR shiftsL shiftsR
      (fun h shift => walshRegionalTranslationGood Γ QL regions sites capL (walshVectorEquiv M h) shift)
      (fun h shift => walshRegionalTranslationGood Γ QR regions sites capR (walshVectorEquiv M h) shift)
      coverL coverR

open Classical in
/-- Both cutoff summands can use the same full-catalog source-gated operands. -/
theorem walshRegionalSourceGatedLowHigh_correct {R : Type*} [CommRing R] {M k : ℕ} {Region : Type*}
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform R M k) (QL QR : WalshBandBlock M k)
    (hL : QL ∈ good) (hR : QR ∈ good)
    (hgL : binaryLocatorGood (Γ,Ξ) QL = true) (hgR : binaryLocatorGood (Γ,Ξ) QR = true)
    (hrL : goodRestriction (binaryLocatorIndex M k QL) Γ = true)
    (hrR : goodRestriction (binaryLocatorIndex M k QR) Γ = true)
    (normalL normalR aL aR : Fin k → Bool)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (capL capR : Region → ℕ)
    (cutoff : Fin shiftsL.length → Fin shiftsR.length → ℤ → ℕ)
    (coverL : ∀ q, ∃ s ∈ shiftsL, walshRegionalTranslationGood Γ QL regions sites capL
      (walshVectorEquiv M q) s = true)
    (coverR : ∀ q, ∃ t ∈ shiftsR, walshRegionalTranslationGood Γ QR regions sites capR
      (walshVectorEquiv M q) t = true) :
    let signsL := (walshVectorEquiv k).symm ((walshOuterRestriction Ξ QL)ᵀ *ᵥ walshVectorEquiv k aR)
    let signsR := (walshVectorEquiv k).symm ((walshOuterRestriction Ξ QR)ᵀ *ᵥ walshVectorEquiv k aL)
    (∑ i : Fin shiftsL.length, ∑ j : Fin shiftsR.length,
      ∑ run ∈ Finset.Icc (-((M+k : ℕ) : ℤ)) (M+k : ℕ),
        let raw := walshRegionalSourceGatedOperands good Γ Ξ left right
          shiftsL shiftsR regions sites capL capR i j run
        let factors := lowRunRawFactors (fun a b => raw.1 (a,b)) (fun a b => raw.2 (a,b))
          QL QR normalL normalR signsL signsR
        lowRunNumerator factors (cutoff i j run) + highRunNumerator factors (cutoff i j run)) =
      4^(M+k) * ∑ h, left QL normalL aL h * right QR normalR aR h := by
  dsimp only
  simp_rw [lowHighRawRun_sum]
  simp_rw [Finset.sum_comm (s := Finset.Icc (-((M+k : ℕ) : ℤ)) (M+k : ℕ))
    (t := (Finset.univ : Finset (AlignedRawHalf M k)))]
  exact walshRegionalSourceGatedRunBatch_correct good Γ Ξ left right QL QR hL hR hgL hgR hrL hrR
    normalL normalR aL aR shiftsL shiftsR regions sites capL capR coverL coverR


/-- Encode a good block as the binary word of its physical membership bits. -/
def walshBlockCode (M k : ℕ) : WalshBandBlock M k ↪ ℕ where
  toFun Q := (walshWordIndex (M+k) (fun j => decide (j ∈ Q.val))).val
  inj' := by
    intro Q P h
    have he := (walshWordIndex (M+k)).injective (Fin.ext h)
    apply Subtype.ext
    ext j
    exact decide_eq_decide.mp (congrFun he j)

/-- Dense block order obtained by sorting the distinct membership codes. -/
def walshCatalogCodes {M k : ℕ} (good : Finset (WalshBandBlock M k)) : Vector ℕ good.card :=
  ⟨(good.map (walshBlockCode M k)).sort.toArray, by simp [Finset.length_sort]⟩

def walshCatalogBlock {M k : ℕ} (good : Finset (WalshBandBlock M k))
    (cached : Vector ℕ good.card) (hcached : cached = walshCatalogCodes good)
    (i : Fin good.card) : WalshBandBlock M k :=
  let code := (good.map (walshBlockCode M k)).orderIsoOfFin (Finset.card_map _) i
  let hread : cached.get i = code.val := by rw [hcached]; rfl
  let hbound : cached.get i < 2^(M+k) := by
    obtain ⟨Q, _, hQ⟩ := Finset.mem_map.mp code.property
    rw [hread, ← hQ]
    exact (walshWordIndex (M+k) (fun j => decide (j ∈ Q.val))).isLt
  let word := (walshWordIndex (M+k)).symm ⟨cached.get i, hbound⟩
  ⟨Finset.univ.filter (fun j => word j = true), by
    obtain ⟨Q, _, hQ⟩ := Finset.mem_map.mp code.property
    have hw : word = fun j => decide (j ∈ Q.val) := by
      apply (walshWordIndex (M+k)).injective
      rw [Equiv.apply_symm_apply]
      exact Fin.ext (hread.trans hQ.symm)
    rw [hw]
    simpa using Q.property⟩

/-- Search the stored block codes and reject an out-of-range index. -/
def walshCatalogSlot {M k n : ℕ} (codes : Vector ℕ n) (Q : WalshBandBlock M k) :
    Option (Fin n) := do
  let i ← sortedCodeLookup codes (walshBlockCode M k Q) 0 n (by omega)
  if h : i < n then some ⟨i,h⟩ else none

theorem walshCatalogSlot_correct {M k : ℕ} (good : Finset (WalshBandBlock M k))
    (Q : WalshBandBlock M k) (hQ : Q ∈ good) :
    ∃ i, walshCatalogSlot (walshCatalogCodes good) Q = some i ∧ walshCatalogBlock good (walshCatalogCodes good) rfl i = Q := by
  let codes := good.map (walshBlockCode M k)
  let order := codes.orderIsoOfFin (Finset.card_map _)
  let c : ↥codes := ⟨walshBlockCode M k Q, Finset.mem_map.mpr ⟨Q,hQ,rfl⟩⟩
  let i := order.symm c
  have hi : order i = c := order.apply_symm_apply c
  have hread (j : Fin good.card) : (walshCatalogCodes good).get j = (order j).val := rfl
  have hs : StrictMono (walshCatalogCodes good).get := by
    intro a b hab
    rw [hread, hread]
    exact order.strictMono hab
  have hsearch : sortedCodeLookup (walshCatalogCodes good) (walshBlockCode M k Q)
      0 good.card (by omega) = some i.val := by
    have htarget : (walshCatalogCodes good).get i = walshBlockCode M k Q := by
      rw [hread, hi]
    rw [← htarget]
    exact sortedCodeLookup_correct _ hs i 0 good.card (by omega) (Nat.zero_le _) (by simp [i.isLt])
  refine ⟨i, ?_, ?_⟩
  · simp [walshCatalogSlot, hsearch, i.isLt]
  · apply Subtype.ext
    change Finset.univ.filter (fun j =>
      (walshWordIndex (M+k)).symm ⟨(order i).val, _⟩ j = true) = Q.val
    have he : (⟨(order i).val, by
      rw [hi]
      exact (walshWordIndex (M+k) (fun j => decide (j ∈ Q.val))).isLt⟩ : Fin (2^(M+k))) =
        walshWordIndex (M+k) (fun j => decide (j ∈ Q.val)) := Fin.ext (congrArg Subtype.val hi)
    simp [he]


open Classical in
/-- A finite catalog of materialized good-block tables suffices for the
masked operand in the regional signed-run contraction. -/
theorem walshRegionalCatalogRunBatch_correct {R : Type} [CommRing R] {M k blocks : ℕ} {Region : Type*}
    (good : Finset (WalshBandBlock M k))
    (block : Fin blocks → WalshBandBlock M k) (slot : WalshBandBlock M k → Option (Fin blocks))
    (hslot : ∀ Q ∈ good, ∃ u, slot Q = some u ∧ block u = Q)
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform R M k) (QL QR : WalshBandBlock M k)
    (hL : QL ∈ good) (hR : QR ∈ good)
    (hgL : binaryLocatorGood (Γ,Ξ) QL = true) (hgR : binaryLocatorGood (Γ,Ξ) QR = true)
    (hrL : goodRestriction (binaryLocatorIndex M k QL) Γ = true)
    (hrR : goodRestriction (binaryLocatorIndex M k QR) Γ = true)
    (normalL normalR aL aR : Fin k → Bool)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (capL capR : Region → ℕ)
    (coverL : ∀ q, ∃ s ∈ shiftsL, walshRegionalTranslationGood Γ QL regions sites capL
      (walshVectorEquiv M q) s = true)
    (coverR : ∀ q, ∃ t ∈ shiftsR, walshRegionalTranslationGood Γ QR regions sites capR
      (walshVectorEquiv M q) t = true) :
    let signsL := (walshVectorEquiv k).symm ((walshOuterRestriction Ξ QL)ᵀ *ᵥ walshVectorEquiv k aR)
    let signsR := (walshVectorEquiv k).symm ((walshOuterRestriction Ξ QR)ᵀ *ᵥ walshVectorEquiv k aL)
    let routesL := walshRegionalRouteTable Γ QL regions sites capL shiftsL
    let routesR := walshRegionalRouteTable Γ QR regions sites capR shiftsR
    (∑ i : Fin shiftsL.length, ∑ j : Fin shiftsR.length,
      let left' := walshCachedRegionalCatalogBand left block slot routesL routesR shiftsL shiftsR i j
      let right' := walshTranslatedBand right (shiftsL.get i) (shiftsR.get j)
      let eL := (binaryLocatorIndex M k QL).symm
      let eR := (binaryLocatorIndex M k QR).symm
      ∑ l : AlignedRawHalf M k, ∑ r : AlignedRawHalf M k,
        ∑ run ∈ Finset.Icc (-((M+k : ℕ) : ℤ)) (M+k : ℕ),
          (↑(walshHalfKernel normalL signsL l * walshHalfKernel normalR signsR r) : R) *
            (walshRegionalCrop regions sites capL capR
                (fun w => walshGlobalOperand false good Γ Ξ left' run w.1 w.2)
                (l.1 ∘ eL, r.2 ∘ eR) *
              walshRegionalCrop regions sites capR capL
                (fun w => walshGlobalOperand true good Γ Ξ (walshTransformBand right') run w.1 w.2)
                (r.1 ∘ eR, l.2 ∘ eL))) =
      4^(M+k) * ∑ h, left QL normalL aL h * right QR normalR aR h := by
  dsimp only
  simp_rw [walshCachedRegionalCatalogOperand_correct false good left block slot hslot Γ Ξ
    QL QR shiftsL shiftsR]
  exact walshRegionalRoutedRunBatch_correct good Γ Ξ left right QL QR hL hR hgL hgR hrL hrR
    normalL normalR aL aR shiftsL shiftsR regions sites capL capR coverL coverR

open Classical in
/-- The regional contraction using the sorted catalog's concrete block
decoder and binary lookup. -/
theorem walshRegionalSortedCatalogRunBatch_correct {R : Type} [CommRing R] {M k : ℕ} {Region : Type*}
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform R M k) (QL QR : WalshBandBlock M k)
    (hL : QL ∈ good) (hR : QR ∈ good)
    (hgL : binaryLocatorGood (Γ,Ξ) QL = true) (hgR : binaryLocatorGood (Γ,Ξ) QR = true)
    (hrL : goodRestriction (binaryLocatorIndex M k QL) Γ = true)
    (hrR : goodRestriction (binaryLocatorIndex M k QR) Γ = true)
    (normalL normalR aL aR : Fin k → Bool)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (capL capR : Region → ℕ)
    (coverL : ∀ q, ∃ s ∈ shiftsL, walshRegionalTranslationGood Γ QL regions sites capL
      (walshVectorEquiv M q) s = true)
    (coverR : ∀ q, ∃ t ∈ shiftsR, walshRegionalTranslationGood Γ QR regions sites capR
      (walshVectorEquiv M q) t = true) :
    let signsL := (walshVectorEquiv k).symm ((walshOuterRestriction Ξ QL)ᵀ *ᵥ walshVectorEquiv k aR)
    let signsR := (walshVectorEquiv k).symm ((walshOuterRestriction Ξ QR)ᵀ *ᵥ walshVectorEquiv k aL)
    let codes := walshCatalogCodes good
    let routesL := walshRegionalRouteTable Γ QL regions sites capL shiftsL
    let routesR := walshRegionalRouteTable Γ QR regions sites capR shiftsR
    (∑ i : Fin shiftsL.length, ∑ j : Fin shiftsR.length,
      let left' := walshCachedRegionalCatalogBand left
        (walshCatalogBlock good codes rfl) (walshCatalogSlot codes) routesL routesR shiftsL shiftsR i j
      let right' := walshTranslatedBand right (shiftsL.get i) (shiftsR.get j)
      let eL := (binaryLocatorIndex M k QL).symm
      let eR := (binaryLocatorIndex M k QR).symm
      ∑ l : AlignedRawHalf M k, ∑ r : AlignedRawHalf M k,
        ∑ run ∈ Finset.Icc (-((M+k : ℕ) : ℤ)) (M+k : ℕ),
          (↑(walshHalfKernel normalL signsL l * walshHalfKernel normalR signsR r) : R) *
            (walshRegionalCrop regions sites capL capR
                (fun w => walshGlobalOperand false good Γ Ξ left' run w.1 w.2)
                (l.1 ∘ eL, r.2 ∘ eR) *
              walshRegionalCrop regions sites capR capL
                (fun w => walshGlobalOperand true good Γ Ξ (walshTransformBand right') run w.1 w.2)
                (r.1 ∘ eR, l.2 ∘ eL))) =
      4^(M+k) * ∑ h, left QL normalL aL h * right QR normalR aR h := by
  exact walshRegionalCatalogRunBatch_correct good
    (walshCatalogBlock good (walshCatalogCodes good) rfl) (walshCatalogSlot (walshCatalogCodes good))
    (walshCatalogSlot_correct good) Γ Ξ left right QL QR hL hR hgL hgR hrL hrR
    normalL normalR aL aR shiftsL shiftsR regions sites capL capR coverL coverR

open Classical in
/-- Split each materialized regional run into the low and high numerators
at any scheduled cutoff, and recover the scaled component product. -/
theorem walshRegionalSortedCatalogLowHigh_correct {R : Type} [CommRing R] {M k : ℕ} {Region : Type*}
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform R M k) (QL QR : WalshBandBlock M k)
    (hL : QL ∈ good) (hR : QR ∈ good)
    (hgL : binaryLocatorGood (Γ,Ξ) QL = true) (hgR : binaryLocatorGood (Γ,Ξ) QR = true)
    (hrL : goodRestriction (binaryLocatorIndex M k QL) Γ = true)
    (hrR : goodRestriction (binaryLocatorIndex M k QR) Γ = true)
    (normalL normalR aL aR : Fin k → Bool)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (capL capR : Region → ℕ)
    (cutoff : Fin shiftsL.length → Fin shiftsR.length → ℤ → ℕ)
    (coverL : ∀ q, ∃ s ∈ shiftsL, walshRegionalTranslationGood Γ QL regions sites capL
      (walshVectorEquiv M q) s = true)
    (coverR : ∀ q, ∃ t ∈ shiftsR, walshRegionalTranslationGood Γ QR regions sites capR
      (walshVectorEquiv M q) t = true) :
    let signsL := (walshVectorEquiv k).symm ((walshOuterRestriction Ξ QL)ᵀ *ᵥ walshVectorEquiv k aR)
    let signsR := (walshVectorEquiv k).symm ((walshOuterRestriction Ξ QR)ᵀ *ᵥ walshVectorEquiv k aL)
    let codes := walshCatalogCodes good
    let routesL := walshRegionalRouteTable Γ QL regions sites capL shiftsL
    let routesR := walshRegionalRouteTable Γ QR regions sites capR shiftsR
    (∑ i : Fin shiftsL.length, ∑ j : Fin shiftsR.length,
      let left' := walshCachedRegionalCatalogBand left
        (walshCatalogBlock good codes rfl) (walshCatalogSlot codes) routesL routesR shiftsL shiftsR i j
      let right' := walshTranslatedBand right (shiftsL.get i) (shiftsR.get j)
      ∑ run ∈ Finset.Icc (-((M+k : ℕ) : ℤ)) (M+k : ℕ),
        let leftRaw := walshRegionalCrop regions sites capL capR
          (fun w => walshGlobalOperand false good Γ Ξ left' run w.1 w.2)
        let rightRaw := walshRegionalCrop regions sites capR capL
          (fun w => walshGlobalOperand true good Γ Ξ (walshTransformBand right') run w.1 w.2)
        let factors := lowRunRawFactors (fun a b => leftRaw (a,b)) (fun a b => rightRaw (a,b))
          QL QR normalL normalR signsL signsR
        lowRunNumerator factors (cutoff i j run) + highRunNumerator factors (cutoff i j run)) =
      4^(M+k) * ∑ h, left QL normalL aL h * right QR normalR aR h := by
  dsimp only
  simp_rw [lowHighRawRun_sum]
  simp_rw [Finset.sum_comm (s := Finset.Icc (-((M+k : ℕ) : ℤ)) (M+k : ℕ))
    (t := (Finset.univ : Finset (AlignedRawHalf M k)))]
  exact walshRegionalSortedCatalogRunBatch_correct good Γ Ξ left right QL QR hL hR hgL hgR hrL hrR
    normalL normalR aL aR shiftsL shiftsR regions sites capL capR coverL coverR

theorem walshRegionalSortedCatalogLowHigh_singleton_correct {R : Type} [CommRing R] {M k : ℕ} {Region : Type*}
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform R M k) (QL QR : WalshBandBlock M k)
    (hL : QL ∈ good) (hR : QR ∈ good)
    (hgL : binaryLocatorGood (Γ,Ξ) QL = true) (hgR : binaryLocatorGood (Γ,Ξ) QR = true)
    (hrL : goodRestriction (binaryLocatorIndex M k QL) Γ = true)
    (hrR : goodRestriction (binaryLocatorIndex M k QR) Γ = true)
    (normalL normalR aL aR : Fin k → Bool)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (capL capR : Region → ℕ)
    (cutoff : Fin shiftsL.length → Fin shiftsR.length → ℤ → ℕ)
    (coverL : ∀ q, ∃ s ∈ shiftsL, walshRegionalTranslationGood Γ QL regions sites capL
      (walshVectorEquiv M q) s = true)
    (coverR : ∀ q, ∃ t ∈ shiftsR, walshRegionalTranslationGood Γ QR regions sites capR
      (walshVectorEquiv M q) t = true) :
    let signsL := (walshVectorEquiv k).symm ((walshOuterRestriction Ξ QL)ᵀ *ᵥ walshVectorEquiv k aR)
    let signsR := (walshVectorEquiv k).symm ((walshOuterRestriction Ξ QR)ᵀ *ᵥ walshVectorEquiv k aL)
    let codes := walshCatalogCodes good
    let routesL := walshRegionalRouteTable Γ QL regions sites capL shiftsL
    let routesR := walshRegionalRouteTable Γ QR regions sites capR shiftsR
    (∑ i : Fin shiftsL.length, ∑ j : Fin shiftsR.length,
      let left' := walshCachedRegionalCatalogBand left
        (walshCatalogBlock good codes rfl) (walshCatalogSlot codes) routesL routesR shiftsL shiftsR i j
      let right' := walshTranslatedBand right (shiftsL.get i) (shiftsR.get j)
      ∑ run ∈ Finset.Icc (-((M+k : ℕ) : ℤ)) (M+k : ℕ),
        let leftRaw := walshRegionalCrop regions sites capL capR
          (fun w => walshGlobalOperand false {QL} Γ Ξ left' run w.1 w.2)
        let rightRaw := walshRegionalCrop regions sites capR capL
          (fun w => walshGlobalOperand true {QR} Γ Ξ (walshTransformBand right') run w.1 w.2)
        let factors := lowRunRawFactors (fun a b => leftRaw (a,b)) (fun a b => rightRaw (a,b))
          QL QR normalL normalR signsL signsR
        lowRunNumerator factors (cutoff i j run) + highRunNumerator factors (cutoff i j run)) =
      4^(M+k) * ∑ h, left QL normalL aL h * right QR normalR aR h := by
  refine Eq.trans ?_ (walshRegionalSortedCatalogLowHigh_correct good Γ Ξ left right QL QR
    hL hR hgL hgR hrL hrR normalL normalR aL aR shiftsL shiftsR regions sites capL capR
    cutoff coverL coverR)
  dsimp only
  simp_rw [lowHighRawRun_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun run _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun r _ => ?_
  simp only [walshRegionalCrop]
  split_ifs <;> first
    | exact (walshGlobalPairRunTerm_eq_singleton good Γ Ξ _ _ QL QR hL hR
        normalL normalR _ _ l r run).symm
    | simp

open Classical in
/-- A window contained in one of the globally cropped regions can use
that region's caps after translating from physical to locator indices. -/
theorem lowRunWalshRegionalCrop_subwindow {R : Type*} [CommRing R] {M k : ℕ}
    {Region : Type*} (right : Bool) (operand : WalshOperandWords (M+k) → R)
    (normalPosition oppositePosition : Fin M ⊕ Fin k ≃ Fin (M+k))
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k)))
    (normalCap oppositeCap : Region → ℕ) (rn ro : Region) (hrn : rn ∈ regions) (hro : ro ∈ regions)
    (channel : Finset (LowRunSite M))
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside]
    (hn : ∀ j : Fin k, inside (.inl j) → normalPosition (.inr j) ∈ sites rn)
    (ho : ∀ j : Fin k, inside (.inr j) → oppositePosition (.inr j) ∈ sites ro)
    (labels : Fin k ⊕ Fin k → Bool × Bool) :
    let raw : AlignedRawHalf M k → R := fun w =>
      walshRegionalCrop regions sites normalCap oppositeCap operand
        (w.1 ∘ normalPosition.symm, w.2 ∘ oppositePosition.symm)
    lowWindowRestrictedMixedRead inside (normalCap rn + oppositeCap ro) labels
      (lowRunChannelRoot right raw channel) =
    lowRunChannelPolynomial right
      (fun w => raw w *
        ((∏ j, lowRunOuterNormal (labels ∘ Sum.inl) w j) *
          ∏ j, lowRunOuterOpposite (labels ∘ Sum.inr) w j)) channel := by
  dsimp only
  let normalSites := (sites rn).map normalPosition.symm.toEmbedding
  let oppositeSites := (sites ro).map oppositePosition.symm.toEmbedding
  apply lowRunRegionCroppedChannel_subwindow right _ channel inside normalSites oppositeSites
  · intro j hj
    exact Finset.mem_map.mpr ⟨_, hn j hj, normalPosition.symm_apply_apply _⟩
  · intro j hj
    exact Finset.mem_map.mpr ⟨_, ho j hj, oppositePosition.symm_apply_apply _⟩
  · intro w h
    unfold walshRegionalCrop at h
    split at h
    · rename_i hc
      exact ⟨(walshRegionalRare_card normalPosition (sites rn) w.1 3).symm.trans_le (hc rn hrn).1,
        (walshRegionalRare_card oppositePosition (sites ro) w.2 2).symm.trans_le (hc ro hro).2⟩
    · exact (h rfl).elim

/-- Ordinary outer positions whose two physical locator coordinates
belong to the respective designated regions. -/
def lowRunRegionalOrdinarySites {M k : ℕ} (QL QR : WalshBandBlock M k)
    (normalSites oppositeSites : Finset (Fin (M+k))) : Finset (Fin k ⊕ Fin k) :=
  ((Finset.univ : Finset (Fin k)).filter
    (fun j => binaryLocatorIndex M k QL (.inr j) ∈ normalSites)).disjSum
    ((Finset.univ : Finset (Fin k)).filter
      (fun j => binaryLocatorIndex M k QR (.inr j) ∈ oppositeSites))



/-- Choose the first window coordinates in the fixed order on ordinary sites. -/
def lowRunRegionalWindow {M k : ℕ} (QL QR : WalshBandBlock M k)
    (normalSites oppositeSites : Finset (Fin (M+k))) (size : ℕ) :
    Finset (Fin k ⊕ Fin k) :=
  let ordinary := lowRunRegionalOrdinarySites QL QR normalSites oppositeSites
  let rank : Fin k ⊕ Fin k ≃ Fin (k+k) := finSumFinEquiv
  (((ordinary.map rank.toEmbedding).sort.take size).toFinset).map rank.symm.toEmbedding












/-- The channel's opposite word is fixed. Only the private normal word
remains to be transformed. -/
def lowRunPrivateOpposite {M : ℕ} (right : Bool) (channel : Finset (LowRunSite M))
    (i : Fin M) : Fin 3 :=
  if (if right then Sum.inl i else Sum.inr i) ∈ channel then 2 else 0

noncomputable def lowRunPrivateNormalWeight (rare : Bool) (a : Fin 4) : ℤ[X] :=
  alignedChannelNormal rare (fun j => if j = a then 1 else 0)

theorem lowRunChannelRoot_privateFactored {M k : ℕ} (right : Bool)
    (raw : AlignedRawHalf M k → ℤ) (channel : Finset (LowRunSite M))
    (outer : LowRunOuterLetters k) :
    lowRunChannelRoot right raw channel outer =
      C ((2 : ℤ)^((Finset.univ : Finset (Fin M)).filter
        (fun i => (if right then Sum.inl i else Sum.inr i) ∉ channel)).card) *
      ∑ normal : Fin M → Fin 4,
        C (raw (lowRunJoinOuter (normal,lowRunPrivateOpposite right channel) outer)) *
          ∏ i : Fin M,
            lowRunPrivateNormalWeight (decide ((if right then Sum.inr i else Sum.inl i) ∈ channel))
              (normal i) := by
  classical
  let opposite := lowRunPrivateOpposite right channel
  let common := (Finset.univ : Finset (Fin M)).filter
    (fun i => (if right then Sum.inl i else Sum.inr i) ∉ channel)
  have hOpp (opp : Fin M → Fin 3) :
      (∏ i : Fin M, alignedChannelOpposite
        (decide ((if right then Sum.inl i else Sum.inr i) ∈ channel))
        (fun j => if j = opp i then (1 : ℤ) else 0)) =
      if opp = opposite then C ((2 : ℤ)^common.card) else 0 := by
    by_cases he : opp = opposite
    · subst opp
      rw [if_pos rfl]
      have hEach (i : Fin M) : alignedChannelOpposite
          (decide ((if right then Sum.inl i else Sum.inr i) ∈ channel))
          (fun j => if j = opposite i then (1 : ℤ) else 0) =
          if i ∈ common then C 2 else 1 := by
        by_cases hi : (if right then Sum.inl i else Sum.inr i) ∈ channel
        · simp [opposite,common,lowRunPrivateOpposite,alignedChannelOpposite,alignedChannelForms,hi]
        · simp [opposite,common,lowRunPrivateOpposite,alignedChannelOpposite,alignedChannelForms,
            alignedOppositeForm,hi]
      simp_rw [hEach]
      rw [Finset.prod_ite]
      simp [common]
    · rw [if_neg he]
      obtain ⟨i,hi⟩ : ∃ i, opp i ≠ opposite i := by
        by_contra hn
        push_neg at hn
        exact he (funext hn)
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      by_cases hc : (if right then Sum.inl i else Sum.inr i) ∈ channel
      · have hi' : opp i ≠ 2 := by simpa [opposite,lowRunPrivateOpposite,hc] using hi
        simp [alignedChannelOpposite,alignedChannelForms,hc,Ne.symm hi']
      · have hi' : opp i ≠ 0 := by simpa [opposite,lowRunPrivateOpposite,hc] using hi
        simp [alignedChannelOpposite,alignedChannelForms,alignedOppositeForm,hc,Ne.symm hi']
  rw [Finset.mul_sum]
  unfold lowRunChannelRoot
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro normal _
  have hSplit (opp : Fin M → Fin 3) :
      (∏ i : LowRunSite M,
        if lowRunSwap i = right then alignedChannelNormal (decide (i ∈ channel))
          (lowRunNormal i (lowRunJoinOuter (normal,opp) outer))
        else alignedChannelOpposite (decide (i ∈ channel))
          (lowRunOpposite i (lowRunJoinOuter (normal,opp) outer))) =
      (∏ i : Fin M, lowRunPrivateNormalWeight
        (decide ((if right then Sum.inr i else Sum.inl i) ∈ channel)) (normal i)) *
      (∏ i : Fin M, alignedChannelOpposite
        (decide ((if right then Sum.inl i else Sum.inr i) ∈ channel))
        (fun j => if j = opp i then (1 : ℤ) else 0)) := by
    have hn (i : LowRunSite M) :
        lowRunNormal i (lowRunJoinOuter (normal,opp) outer) =
          (fun j => if j = normal (Sum.elim id id i) then (1 : ℤ) else 0) := rfl
    have ho (i : LowRunSite M) :
        lowRunOpposite i (lowRunJoinOuter (normal,opp) outer) =
          (fun j => if j = opp (Sum.elim id id i) then (1 : ℤ) else 0) := rfl
    rw [Fintype.prod_sum_type]
    cases right <;> simp [lowRunSwap,hn,ho,lowRunPrivateNormalWeight,mul_comm] <;> rfl
  simp only [hSplit,hOpp]
  rw [Finset.sum_eq_single opposite]
  · simp [common,opposite] <;> ring
  · intro b _ hb
    simp [hb]
  · simp

private theorem lowRunLocalForms_abs_sum_le (a : Fin 4) (b : Fin 3) :
    (∑ label : Option (Bool × Bool),
      |alignedNormalForm label (fun i => if i = a then (1 : ℤ) else 0) *
        alignedOppositeForm label (fun i => if i = b then (1 : ℤ) else 0)|) ≤ 4 := by
  revert a b
  decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
open Classical in
/-- Both sides of a signed-run cutoff obey the same bound. At one
private site, summing the absolute weights of all five labels costs
at most four, even before the cutoff is enforced. -/
theorem lowHighRunNumerator_abs_le {M k : ℕ}
    (factors : LowRunFactors ℤ M k) (cutoff : ℕ) (B : ℤ) (hB : 0 ≤ B)
    (hL : ∀ a, |factors.left a| ≤ B) (hR : ∀ b, |factors.right b| ≤ B) :
    let bound := (12 : ℤ)^(2*(M+k)) * B^2 * 4^(2*M)
    |lowRunNumerator factors cutoff| ≤ bound ∧ |highRunNumerator factors cutoff| ≤ bound := by
  let K (a b : AlignedRawHalf M k) (i : LowRunSite M) (label : Option (Bool × Bool)) :=
    alignedNormalForm label (lowRunPairNormal i a b : Fin 4 → ℤ) *
      alignedOppositeForm label (lowRunPairOpposite i a b : Fin 3 → ℤ)
  have hLocal a b (i : LowRunSite M) : (∑ label, |K a b i label|) ≤ 4 := by
    cases i with
    | inl i =>
        unfold K lowRunPairNormal lowRunPairOpposite
        simp only [lowRunSwap,Sum.elim_inl,Bool.false_eq_true,ite_false]
        exact lowRunLocalForms_abs_sum_le (a.1 (.inl i)) (b.2 (.inl i))
    | inr i =>
        unfold K lowRunPairNormal lowRunPairOpposite
        simp only [lowRunSwap,Sum.elim_inr,ite_true]
        exact lowRunLocalForms_abs_sum_le (b.1 (.inl i)) (a.2 (.inl i))
  have hLeaf (pick : (LowRunSite M → Option (Bool × Bool)) → Prop) [DecidablePred pick]
      (a b : AlignedRawHalf M k) :
      |∑ leaf, if pick leaf then ∏ i, K a b i (leaf i) else 0| ≤ (4 : ℤ)^(2*M) := calc
    _ ≤ ∑ leaf : LowRunSite M → Option (Bool × Bool), ∏ i, |K a b i (leaf i)| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
      intro leaf _
      by_cases h : pick leaf
      · simp [h,Finset.abs_prod]
      · simpa [h,← Finset.abs_prod] using abs_nonneg (∏ i, K a b i (leaf i))
    _ = ∏ i, ∑ label, |K a b i label| := (Fintype.prod_sum (fun (i : LowRunSite M) (label : Option (Bool × Bool)) => |K a b i label|)).symm
    _ ≤ ∏ _ : LowRunSite M, (4 : ℤ) :=
      Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
        (fun i _ => hLocal a b i)
    _ = _ := by simp [two_mul]
  have hHalf : (Fintype.card (AlignedRawHalf M k) : ℤ) = (12 : ℤ)^(M+k) := by
    simp only [AlignedRawHalf,Fintype.card_prod,Fintype.card_fun,Fintype.card_sum,Fintype.card_fin]
    push_cast
    rw [← mul_pow]
    norm_num
  have hSum (pick : (LowRunSite M → Option (Bool × Bool)) → Prop) [DecidablePred pick] :
      |∑ a, ∑ b, (factors.left a*factors.right b) *
        ∑ leaf, if pick leaf then ∏ i, K a b i (leaf i) else 0| ≤
        (12 : ℤ)^(2*(M+k))*B^2*4^(2*M) := calc
    _ ≤ ∑ _a : AlignedRawHalf M k, ∑ _b : AlignedRawHalf M k, B^2*(4 : ℤ)^(2*M) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
      rw [abs_mul,abs_mul,pow_two B]
      exact mul_le_mul (mul_le_mul (hL a) (hR b) (abs_nonneg _) hB) (hLeaf pick a b)
        (abs_nonneg _) (mul_nonneg hB hB)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hHalf]
      rw [two_mul,pow_add]
      ring
  rw [lowRunNumerator_eq_leaf_sum]
  exact ⟨hSum (fun leaf => (Finset.univ.filter (fun i => leaf i ≠ none)).card < cutoff),
    hSum (fun leaf => cutoff ≤ (Finset.univ.filter (fun i => leaf i ≠ none)).card)⟩

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Combine two batches of selected low operands with one signed dot product. -/
def selectorLowDotBody : Stmt :=
  .set 3 (k 0) ;;
  .for 4 (v 2) (.set 3 (v 3 +' M (v 0 +' v 4) *' M (v 1 +' v 4))) ;;
  .set 0 (v 3)

def selectorLowDotTime (count : ℕ) : ℕ := 48*count+25


/-- The scalar jobs for one requested low-run degree. Channels whose shift
already exceeds the degree have no jobs. -/
def selectorLowDotChannels (M degree : ℕ) : Finset (Finset (LowRunSite M)) :=
  (Finset.univ : Finset (LowRunSite M)).powerset.filter (fun channel => channel.card ≤ degree)

abbrev SelectorLowDotJob (M degree : ℕ) :=
  Σ channel : ↥(selectorLowDotChannels M degree), Fin (degree-channel.val.card+1)

theorem selectorLowDotJob_card_le (M degree : ℕ) :
    Fintype.card (SelectorLowDotJob M degree) ≤ (selectorLowDotChannels M degree).card*(degree+1) := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : ↥(selectorLowDotChannels M degree), (degree+1) := by
      apply Finset.sum_le_sum
      intro channel _
      rw [Fintype.card_fin]
      omega
    _ = _ := by simp




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Materialize one low coefficient per degree, using three parallel
descriptor columns for the selected pairs and their lengths. -/
def selectorLowCoefficientBatchBody (pDot : ℕ) : Stmt :=
  .for 5 (v 0) (
    .call pDot [M (v 1 +' v 5),M (v 2 +' v 5),M (v 3 +' v 5)] 6 ;;
    .store (v 4 +' v 5) (v 6)) ;;
  .set 0 (k 0)

def selectorLowCoefficientBatchTime (count : ℕ) (len : ℕ → ℕ) : ℕ :=
  (∑ i ∈ Finset.range count, (selectorLowDotTime (len i)+50))+20

theorem selectorLowCoefficientBatchTime_le (M cutoff : ℕ) (len : ℕ → ℕ)
    (order : ∀ i : Fin cutoff, Fin (len i.val) ≃ SelectorLowDotJob M i.val) :
    selectorLowCoefficientBatchTime cutoff len ≤
      cutoff*(48*((lowRunChannels M cutoff).card*cutoff)+75)+20 := by
  unfold selectorLowCoefficientBatchTime
  apply Nat.add_le_add_right
  calc
    _ ≤ ∑ _i ∈ Finset.range cutoff, (48*((lowRunChannels M cutoff).card*cutoff)+75) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have hcard := Fintype.card_congr (order ⟨i,hi'⟩)
      rw [Fintype.card_fin] at hcard
      have hsubset : selectorLowDotChannels M i ⊆ lowRunChannels M cutoff := by
        intro channel h
        obtain ⟨hm, hle⟩ := Finset.mem_filter.mp h
        exact Finset.mem_filter.mpr ⟨hm, hle.trans_lt hi'⟩
      have hlen : len i ≤ (lowRunChannels M cutoff).card*cutoff := by
        exact (hcard.le.trans (selectorLowDotJob_card_le M i)).trans
          (Nat.mul_le_mul (Finset.card_le_card hsubset) hi')
      unfold selectorLowDotTime
      omega
    _ = _ := by simp



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- Transport a fixed-size index subset through a packed table of distinct sites. -/
def selectorSubsetPackedEquiv {I : Type*} {s : Finset I} {n : ℕ}
    (decode : Fin n ≃ ↥s) (k : ℕ) :
    Set.powersetCard (Fin n) k ≃ ↥(s.powersetCard k) := by
  let e := decode.finsetCongr.trans (Equiv.finsetSubtypeComm (· ∈ s))
  have hc (a : Finset (Fin n)) : (e a).val.card = a.card := by
    simp [e, Equiv.finsetSubtypeComm]
  let ec := e.subtypeEquiv (p := fun a => a.card = k) (q := fun b => b.val.card = k)
    (fun a => by rw [hc a])
  exact ec.trans
    { toFun := fun a => ⟨a.val.val, Finset.mem_powersetCard.mpr ⟨a.val.prop, a.prop⟩⟩
      invFun := fun a =>
        ⟨⟨a.val, (Finset.mem_powersetCard.mp a.prop).1⟩, (Finset.mem_powersetCard.mp a.prop).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

noncomputable def selectorSubsetPackedRoute {I : Type*} {s : Finset I} {n : ℕ}
    (decode : Fin n ≃ ↥s) (k : ℕ) :
    Fin (n.choose k) ≃ ↥(s.powersetCard k) :=
  (((SelectorSubset.enumerate n k).toEquiv.trans (SelectorSubset.embeddingEquiv n k)).trans
    Set.powersetCard.ofFinEmbEquiv).trans (selectorSubsetPackedEquiv decode k)

theorem selectorSubsetPackedRoute_apply {I : Type*} {s : Finset I} {n k : ℕ}
    (decode : Fin n ≃ ↥s) (j : Fin (n.choose k)) :
    (selectorSubsetPackedRoute decode k j).val =
      Finset.univ.map (((SelectorSubset.embeddingEquiv n k (SelectorSubset.enumerate n k j)).toEmbedding.trans
        decode.toEmbedding).trans (Function.Embedding.subtype _)) := by
  let f := (SelectorSubset.embeddingEquiv n k (SelectorSubset.enumerate n k j)).toEmbedding
  change (((Set.powersetCard.ofFinEmb k (Fin n) f).val.map decode.toEmbedding).map
    (Function.Embedding.subtype _)) = Finset.univ.map ((f.trans decode.toEmbedding).trans _)
  rw [Set.powersetCard.val_ofFinEmb, Finset.map_map, Finset.map_map]
  rfl

/-- The array of coordinates seen by the runtime visitor selects exactly the
site set indexed by this round's packed-route ordinal. -/
theorem selectorSubsetPackedRoute_mem_coords {I : Type*} {s : Finset I} {n k : ℕ}
    (decode : Fin n ≃ ↥s) (hkn : k ≤ n) (j : Fin (n.choose k)) (x : I) :
    x ∈ (selectorSubsetPackedRoute decode k j).val ↔
      ∃ i : Fin k, (decode ⟨(selectorSubsetSequence hkn j.val).coords i.val,
        (selectorSubsetSequence hkn j.val).coords_valid.1 i.val i.isLt⟩).val = x := by
  have hj : min j.val (n.choose k - 1) = j.val := by have := j.isLt; omega
  have hs : selectorSubsetSequence hkn j.val = SelectorSubset.enumerate n k j := by
    unfold selectorSubsetSequence
    congr
  rw [selectorSubsetPackedRoute_apply, Finset.mem_map]
  simp only [Finset.mem_univ, true_and]
  apply exists_congr
  intro i
  rw [hs]
  simp [SelectorSubset.coords, i.isLt, SelectorSubset.embeddingEquiv]
  rfl

/-- The two fixed-size visits make precisely the prescribed deletion/insertion family. -/
noncomputable def selectorOwnerEditRoute {I : Type*} [Fintype I] [DecidableEq I]
    {original : Finset I} {n₀ n₁ : ℕ} (remove add : ℕ)
    (deleted : Fin n₀ ≃ ↥original) (inserted : Fin n₁ ≃ ↥(Finset.univ \ original)) :
    (Fin (n₀.choose remove) × Fin (n₁.choose add)) ≃ ↥(alignedOwnerEditMasks original remove add) :=
  ((Equiv.prodCongr (selectorSubsetPackedRoute deleted remove) (selectorSubsetPackedRoute inserted add)).trans
    (alignedOwnerMaskEligibleEquiv Finset.univ original (Finset.subset_univ _) remove add).symm).trans
      (Equiv.subtypeEquivRight fun _ =>
        ⟨fun h => (alignedOwnerEditMasks_spec _ _ _ _).mpr h.2,
          fun h => ⟨Finset.subset_univ _, (alignedOwnerEditMasks_spec _ _ _ _).mp h⟩⟩)


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp

/-- Apply one set of insertions or deletions to a dense mask. -/
def selectorApplyMaskEditsBody : Stmt :=
  .for 7 (v 0) (
    .store (v 3 +' M (v 2 +' M (v 1 +' v 7))) (v 4)) ;;
  .set 0 (k 0)

private def editedMask (μ : ℕ → ℤ) (base : ℕ) (site : ℕ → ℕ)
    (value : ℤ) (done x : ℕ) : ℤ :=
  if ∃ i < done, x = base+site i then value else μ x



/-- Apply the packed deletion list followed by the packed insertion list. -/
def selectorApplyOwnerEditsBody (pEdit : ℕ) : Stmt :=
  .call pEdit [v 0,v 1,v 2,v 6,k 0] 7 ;;
  .call pEdit [v 3,v 4,v 5,v 6,k 1] 0


/-- Materialize a routed mask in scratch, leaving the original and the
coordinate lists reusable for the next visitor call. -/
def selectorMaterializeOwnerMaskBody (pCopy pApply : ℕ) : Stmt :=
  .call pCopy [v 7,v 6,v 8] 9 ;;
  .call pApply [v 0,v 1,v 2,v 3,v 4,v 5,v 6] 0


/-- Return the binary key of the materialized owner mask. -/
def selectorMaterializeOwnerMaskKeyBody (pMask pRank : ℕ) : Stmt :=
  .call pMask [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8] 10 ;;
  .call pRank [v 8,v 9,v 6] 0





/-- The binary catalog uses the same key for a finite mask and its dense runtime digits. -/
def selectorFiniteMaskKey {size : ℕ} (mask : Finset (Fin size)) : ℤ :=
  (selectorKeyRank (fun _ => 2)
    (fun i => if h : i < size then if (⟨i,h⟩ : Fin size) ∈ mask then 1 else 0 else 0)
    size : ℤ)







/-- One binary-lifting decision for a sparse sorted catalog.
The stored cursor is the number of entries known to be below the key. -/
def selectorMaskLookupStepBody : Stmt :=
  .ite (v 0 +' v 1 ≤' v 2)
    (.ite (M (v 3 +' (v 0 +' v 1 -' k 1)) <' v 4) (.set 0 (v 0 +' v 1)) .skip)
    .skip

theorem selectorMaskLookupStep_meets {lim : Limits} {P : Program}
    {d entry lo stride count ptr cut : ℕ} {target : ℤ} {μ : ℕ → ℤ}
    (hentry : P[entry]? = some selectorMaskLookupStepBody)
    (hcut : cut ≤ count) (hlo : lo ≤ cut) (hs : 0 < stride)
    (hfit : (lo+stride : ℕ) ≤ lim.word) (hcountFit : (count+1 : ℕ) ≤ lim.word)
    (hp : ptr+count ≤ lim.space)
    (hkey : ∀ j < count, |μ (ptr+j)| ≤ lim.word ∧ (μ (ptr+j) < target ↔ j < cut))
    (ht : |target| ≤ lim.word) (hw : (lim.space : ℤ) ≤ lim.word) (hone : 1 ≤ lim.word) :
    Meets lim P entry d [lo,stride,count,ptr,target] μ 35 fun ret mem =>
      ret = ((if lo+stride ≤ cut then lo+stride else lo : ℕ) : ℤ) ∧ mem = μ := by
  apply Meets.of_body hentry
  unfold selectorMaskLookupStepBody
  refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
  · intro hIn
    have hc : lo+stride ≤ count := by
      have hc' : (lo : ℤ)+stride ≤ count := by simpa [Cond.Holds,Expr.val,Op.eval,frame] using hIn
      exact_mod_cast hc' 
    have hj : lo+stride-1 < count := by omega
    obtain ⟨hword,hmatch⟩ := hkey (lo+stride-1) hj
    have hcNat : ((ptr : ℤ)+((lo : ℤ)+stride-1)).toNat = ptr+(lo+stride-1) := by omega
    refine Ends.iteLast ?_ ?_ (by light_side [hcNat]) (by light_time)
    · intro hBelow
      have hb : μ (ptr+(lo+stride-1)) < target := by
        simpa [Cond.Holds,Expr.val,Op.eval,frame,hcNat] using hBelow
      have hle := hmatch.mp hb
      have hdec : lo+stride ≤ cut := by omega
      exact Ends.setTo ((lo+stride : ℕ) : ℤ)
        ⟨by simp [setLocal,hdec],rfl⟩ (by light_side) (by light_time)
    · intro hBelow
      have hb : ¬ μ (ptr+(lo+stride-1)) < target := by
        simpa [Cond.Holds,Expr.val,Op.eval,frame,hcNat] using hBelow
      have hdec : ¬ lo+stride ≤ cut := by
        intro hh
        exact hb (hmatch.mpr (by omega))
      exact Ends.skip ⟨by simp [hdec],rfl⟩
  · intro hIn
    have hc : ¬ lo+stride ≤ count := by
      have hc' : (count : ℤ) < (lo : ℤ)+stride := by
        simpa [Cond.Holds,Expr.val,Op.eval,frame] using hIn
      exact Nat.not_le.mpr (by exact_mod_cast hc')
    have hdec : ¬ lo+stride ≤ cut := by omega
    exact Ends.skip ⟨by simp [hdec],rfl⟩

private def selectorLookupCursor (cut levels : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 =>
    let lo := selectorLookupCursor cut levels j
    let stride := 2^(levels-(j+1))
    if lo+stride ≤ cut then lo+stride else lo

private theorem selectorLookupCursor_bounds (cut levels : ℕ) (hc : cut < 2^levels) :
    ∀ j ≤ levels, selectorLookupCursor cut levels j ≤ cut ∧
      cut < selectorLookupCursor cut levels j + 2^(levels-j) := by
  intro j
  induction j with
  | zero => simp [selectorLookupCursor,hc]
  | succ j ih =>
    intro hj
    obtain ⟨hlo,hu⟩ := ih (by omega)
    have he : levels-j = (levels-(j+1))+1 := by omega
    rw [he,pow_succ] at hu
    unfold selectorLookupCursor
    dsimp only
    split <;> omega

/-- Binary-lift through a table of powers from largest to smallest. -/
def selectorMaskLookupBody (pStep : ℕ) : Stmt :=
  .for 6 (v 0) (.call pStep [v 5,M (v 4 +' (v 0 -' v 6 -' k 1)),v 1,v 2,v 3] 5) ;;
  .set 0 (v 5)

theorem selectorMaskLookup_meets {lim : Limits} {P : Program}
    {d entry pStep levels count ptr cut powers : ℕ} {target : ℤ} {μ : ℕ → ℤ}
    (hentry : P[entry]? = some (selectorMaskLookupBody pStep))
    (hstep : P[pStep]? = some selectorMaskLookupStepBody)
    (hcut : cut ≤ count) (hbits : count < 2^levels) (hLevels : (levels : ℤ) ≤ lim.word)
    (hfit : (count+2^levels : ℕ) ≤ lim.word)
    (hp : ptr+count ≤ lim.space) (hpowers : powers+levels ≤ lim.space)
    (hPow : ∀ i < levels, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hkey : ∀ j < count, |μ (ptr+j)| ≤ lim.word ∧ (μ (ptr+j) < target ↔ j < cut))
    (ht : |target| ≤ lim.word) (hw : (lim.space : ℤ) ≤ lim.word) (hone : 1 ≤ lim.word)
    (hdepth : d < lim.depth) :
    Meets lim P entry d [levels,count,ptr,target,powers] μ (70*levels+20) fun ret mem =>
      ret = (cut : ℤ) ∧ mem = μ := by
  apply Meets.of_body hentry
  unfold selectorMaskLookupBody
  let cursor := selectorLookupCursor cut levels
  let state := fun j lo => State.mk (frame [levels,count,ptr,target,powers,lo,j]) μ
  have hb := selectorLookupCursor_bounds cut levels (hcut.trans_lt hbits)
  refine Ends.next (70*levels+10) (Ends.for
    (fun j σ => σ = state j (cursor j)) levels 60 ?_ ?_ ?_ ?_ hLevels (by light_time)) (by light_time)
  · change (⟨Function.update (frame [levels,count,ptr,target,powers]) 6 0, μ⟩ : State) = state 0 0
    congr 1
    funext x
    have hfr := frame_append_zeros [↑levels,↑count,↑ptr,target,↑powers] 2
    rw [Function.update_apply]
    by_cases hx : x = 6
    · subst x
      rfl
    · simpa [state,hx] using congrFun hfr.symm x
  · rintro j σ hj _ rfl
    let i := levels-(j+1)
    let stride : ℕ := 2^i
    have hi : i < levels := by dsimp [i]; omega
    have hs : 0 < stride := by positivity
    have hle := (hb j hj.le).1
    have hpowle : stride ≤ 2^levels := Nat.pow_le_pow_right (by decide) hi.le
    have hcap : ((cursor j+stride : ℕ) : ℤ) ≤ lim.word := by
      change cursor j ≤ cut at hle
      omega
    have hcountFit : ((count+1 : ℕ) : ℤ) ≤ lim.word := by omega
    have hread := hPow i hi
    have hcast : ((powers : ℤ)+((levels : ℤ)-j-1)).toNat = powers+i := by dsimp [i]; omega
    refine Ends.callTo (selectorMaskLookupStep_meets (stride := stride) hstep hcut hle hs hcap
      hcountFit hp hkey ht hw hone) ?_ ?_ hdepth ?_
    · rintro ret mem ⟨rfl,rfl⟩
      simp [state,setLocal,update_frame_setLocal,cursor,selectorLookupCursor,i,stride]
    · have hloc : (state (j : ℤ) (cursor j : ℤ)).loc 6 = (j : ℤ) := rfl
      light_side [state,hcast,hread,stride,cursor,hloc]
    · light_time
  · rintro σ _ rfl
    have he : cursor levels = cut := by
      have h := hb levels le_rfl
      rw [Nat.sub_self,pow_zero] at h
      change cursor levels ≤ cut ∧ cut < cursor levels+1 at h
      exact Nat.le_antisymm h.1 (by omega)
    refine Ends.setTo (cut : ℤ) ⟨by simp [setLocal],rfl⟩ (by light_side [state,he]) (by light_time)
  · rintro j σ hj _ rfl
    light_side [state]


/-- Find the key and return its tagged payload, or zero on a miss. -/
def selectorMaskCatalogFindBody (pLookup : ℕ) : Stmt :=
  .call pLookup [v 0,v 1,v 2,v 3,v 4] 6 ;;
  .ite (v 6 <' v 1)
    (.ite (M (v 2 +' v 6) =' v 3) (.set 0 (M (v 5 +' v 6))) (.set 0 (k 0)))
    (.set 0 (k 0))


/-- Materialize an edited mask and pass its key directly to a sparse
catalog lookup. -/
def selectorRouteMaskCatalogBody (pKey pFind : ℕ) : Stmt :=
  .call pKey [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9] 15 ;;
  .call pFind [v 10,v 11,v 12,v 15,v 13,v 14] 0


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Scale the contiguous low numerators in place. The arguments are the
low-array base, the request count and the positive scaling factor. -/
def walshScaleLowBody : Stmt :=
  .for 3 (v 1) (.store (v 0 +' v 3) (v 2 *' M (v 0 +' v 3))) ;;
  .set 0 (k 0)

def walshScaleLowTime (len : ℕ) : ℕ := 30*len+20



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Fill the local vector directly from contiguous native ranks, then
perform one in-place Walsh transform. There is no support array. -/
def walshDenseBandBody (pIndicator pTransform : ℕ) : Stmt :=
  .for 16 (v 13)
    (.call pIndicator [v 0 +' v 16,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11] 17 ;;
      .store (v 12 +' v 16) (v 17)) ;;
  .call pTransform [v 12,v 14,v 15] 0

def walshDenseBandTime (k indicatorTime : ℕ) : ℕ :=
  2^k*(indicatorTime+60)+walshButterflyInitTime k+30


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open APSP.PriceCertificate.PriceTreeReplay
open Set

private theorem realPrimeGain_hasDerivAt_shape {c v : ℝ}
    (hc : 1 < c) (hv : 0 ≤ v) :
    HasDerivAt (fun t => realPrimeGain t v)
      ((Real.log (c-1+v)-Real.log (c-1))/Real.log 2) c := by
  have h1 : 0 < c-1 := by linarith
  have h2 : 0 < c-1+v := by linarith
  have hSub := (hasDerivAt_id c).sub_const 1
  have hAdd := hSub.add_const v
  have hA := (Real.hasDerivAt_mul_log h2.ne').comp c hAdd
  have hB := (Real.hasDerivAt_mul_log h1.ne').comp c hSub
  have h := ((((hA.sub hB).add_const ((1-v)*Real.log (1-v))).sub_const
    (v*(2*Real.log 2))).div_const (Real.log 2))
  convert h using 1 <;> first | rfl | ring

private theorem realPrimeGain_hasDerivAt_fraction {c v : ℝ}
    (hc : 1 < c) (hv : 0 ≤ v) (hv' : v < 1) :
    HasDerivAt (realPrimeGain c)
      ((Real.log (c-1+v)-Real.log (1-v)-2*Real.log 2)/Real.log 2) v := by
  have h1 : 0 < 1-v := by linarith
  have h2 : 0 < c-1+v := by linarith
  have hAdd := (hasDerivAt_id v).const_add (c-1)
  have hSub := (hasDerivAt_id v).const_sub 1
  have hA := (Real.hasDerivAt_mul_log h2.ne').comp v hAdd
  have hB := (Real.hasDerivAt_mul_log h1.ne').comp v hSub
  have hConst := (hasDerivAt_id v).mul_const (2*Real.log 2)
  have h := ((((hA.sub_const ((c-1)*Real.log (c-1))).add hB).sub hConst).div_const (Real.log 2))
  convert h using 1 <;> first | rfl | ring

/-- The normalized descendant gain increases with the shape parameter.
The entropy parameter need only be nonnegative for this direction. -/
theorem realPrimeGain_monotone_shape {v : ℝ} (hv : 0 ≤ v) :
    MonotoneOn (fun c => realPrimeGain c v) (Ioi 1) := by
  have hf (x : ℝ) (hx : x ∈ Ioi (1 : ℝ)) :=
    realPrimeGain_hasDerivAt_shape (c := x) hx hv
  apply monotoneOn_of_deriv_nonneg (convex_Ioi (1 : ℝ))
  · intro x hx
    exact (hf x hx).continuousAt.continuousWithinAt
  · intro x hx
    exact (hf x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' : 1 < x := interior_subset hx
    rw [(hf x hx').deriv]
    exact div_nonneg (sub_nonneg.mpr (Real.log_le_log (by linarith) (by linarith)))
      (Real.log_nonneg (by norm_num))

/-- At shape at least five, increasing the selected fraction cannot
decrease the normalized descendant gain. -/
theorem realPrimeGain_monotone_fraction {c : ℝ} (hc : 5 ≤ c) :
    MonotoneOn (realPrimeGain c) (Ico 0 1) := by
  have hc' : 1 < c := by linarith
  have hf (x : ℝ) (hx : x ∈ Ico (0 : ℝ) 1) :=
    realPrimeGain_hasDerivAt_fraction hc' hx.1 hx.2
  apply monotoneOn_of_deriv_nonneg (convex_Ico (0 : ℝ) 1)
  · intro x hx
    exact (hf x hx).continuousAt.continuousWithinAt
  · intro x hx
    exact (hf x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' : x ∈ Ico (0 : ℝ) 1 := interior_subset hx
    have hBound : Real.log (4 : ℝ) ≤ Real.log (c-1+x) :=
      Real.log_le_log (by norm_num) (by linarith only [hc,hx'.1])
    have hLog4 : Real.log (4 : ℝ) = 2*Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ)^2 by norm_num, Real.log_pow]
      norm_num
    have hLog1 : Real.log (1-x) ≤ 0 := Real.log_nonpos (by linarith only [hx'.2])
      (by linarith only [hx'.1])
    rw [(hf x hx').deriv]
    exact div_nonneg (by linarith) (Real.log_nonneg (by norm_num))

/-- In particular, rounding up either of the parameters in their
certified domain preserves the gain. -/
theorem realPrimeGain_le_of_shape_and_fraction {c c' v v' : ℝ}
    (hc : 5 ≤ c) (hcc : c ≤ c') (hv : 0 ≤ v) (hvv : v ≤ v') (hv' : v' < 1) :
    realPrimeGain c v ≤ realPrimeGain c' v' := by
  have hc0 : 1 < c := by linarith
  exact (realPrimeGain_monotone_shape hv (show c ∈ Ioi (1 : ℝ) from hc0)
    (show c' ∈ Ioi (1 : ℝ) from hc0.trans_le hcc) hcc).trans
    (realPrimeGain_monotone_fraction (hc.trans hcc) ⟨hv,hvv.trans_lt hv'⟩ ⟨hv.trans hvv,hv'⟩ hvv)


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open scoped BigOperators

























end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp



/-- Read the mask-route arguments from the context of an inner subset visit.
Offsets 0–2 are the nested loop controls. Offsets 3–15 are immutable here. -/
def selectorSubsetMaskVisitBody (pRoute : ℕ) : Stmt :=
  .call pRoute
    [M (v 2 +' k 3), M (v 2 +' k 4), M (v 2 +' k 5),
     v 0, v 1, M (v 2 +' k 6), M (v 2 +' k 7), M (v 2 +' k 8),
     M (v 2 +' k 9), M (v 2 +' k 10), M (v 2 +' k 11), M (v 2 +' k 12),
     M (v 2 +' k 13), M (v 2 +' k 14), M (v 2 +' k 15)] 0



/-- A miss has tag zero. Only a positive tag triggers the route-record sink. -/
def selectorEmitMaskVisitBody (pVisit pSink : ℕ) : Stmt :=
  .call pVisit [v 0,v 1,v 2] 3 ;;
  .ite (k 0 <' v 3) (.call pSink [v 3,v 2] 0) (.set 0 (k 0))

theorem selectorEmitMaskVisit_meets {lim : Limits} {P : Program}
    {d entry pVisit pSink add innerPtr ctx lookupTime sinkTime : ℕ}
    {μ : ℕ → ℤ} (tag : ℤ) (R : (ℕ → ℤ) → Prop) (Q : ℤ → (ℕ → ℤ) → Prop)
    (hentry : P[entry]? = some (selectorEmitMaskVisitBody pVisit pSink))
    (_hAdd : (add : ℤ) ≤ lim.word) (_hPtr : (innerPtr : ℤ) ≤ lim.word)
    (_hCtx : (ctx : ℤ) ≤ lim.word) (_hTag : |tag| ≤ lim.word)
    (_hOne : 1 ≤ lim.word) (hDepth : d < lim.depth)
    (hVisit : Meets lim P pVisit (d+1) [add,innerPtr,ctx] μ lookupTime fun ret mid =>
      ret = tag ∧ R mid)
    (hMiss : ∀ mid, R mid → tag ≤ 0 → Q 0 mid)
    (hSink : ∀ mid, R mid → 0 < tag →
      Meets lim P pSink (d+1) [tag,ctx] mid sinkTime Q) :
    Meets lim P entry d [add,innerPtr,ctx] μ (lookupTime+sinkTime+35) Q := by
  apply Meets.of_body hentry
  unfold selectorEmitMaskVisitBody
  refine Ends.callToThen hVisit ?_ ?_ hDepth ?_
  · rintro ret mid ⟨hret,hm⟩
    subst ret
    refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
    · intro hpos
      have hp : 0 < tag := by simpa [Cond.Holds, Expr.val, frame, setLocal] using hpos
      exact Ends.callTo (hSink mid hm hp) (by simp [setLocal]) (by light_side [setLocal])
        hDepth (by light_time)
    · intro hnonpos
      have hnp : tag ≤ 0 := by
        simpa [Cond.Holds, Expr.val, frame, setLocal] using hnonpos
      exact Ends.setTo 0 (by simpa [setLocal] using hMiss mid hm hnp) (by light_side) (by light_time)
  · light_side
  · light_time

/-- Append a positive hit tag into the output stream. The context stores the
cursor address and the stream base in fields 16 and 17. -/
def selectorAppendMaskTagBody : Stmt :=
  .set 2 (M (v 1 +' k 16)) ;;
  .set 3 (M (v 2)) ;;
  .set 4 (M (v 1 +' k 17)) ;;
  .store (v 4 +' v 3) (v 0) ;;
  .store (v 2) (v 3 +' k 1) ;;
  .set 0 (k 0)

theorem selectorAppendMaskTag_meets {lim : Limits} {P : Program}
    {d entry ctx cursor dst used capacity : ℕ} {μ : ℕ → ℤ} {tag : ℤ}
    (hentry : P[entry]? = some selectorAppendMaskTagBody)
    (hctx : ctx+18 ≤ lim.space) (hcursor : cursor < lim.space)
    (hdst : dst+capacity ≤ lim.space) (hused : used < capacity)
    (hsep : cursor ≠ dst+used)
    (hCursorPtr : μ (ctx+16) = (cursor : ℤ))
    (hDestPtr : μ (ctx+17) = (dst : ℤ))
    (hCursor : μ cursor = (used : ℤ))
    (hword : (lim.space : ℤ) ≤ lim.word) (hoffset : 17 ≤ lim.word)
    (htag : |tag| ≤ lim.word) :
    Meets lim P entry d [tag,ctx] μ 45 fun ret out =>
      ret = 0 ∧ out = Function.update (Function.update μ (dst+used) tag)
        cursor ((used+1 : ℕ) : ℤ) := by
  apply Meets.of_body hentry
  unfold selectorAppendMaskTagBody
  have h16 : ((ctx : ℤ)+16).toNat = ctx+16 := by omega
  have h17 : ((ctx : ℤ)+17).toNat = ctx+17 := by omega
  light_set (cursor : ℤ) using hCursorPtr,h16
  light_set (used : ℤ) using hCursor
  light_set (dst : ℤ) using hDestPtr,h17
  light_store (dst+used) tag using Nat.cast_add
  light_store cursor ((used+1 : ℕ) : ℤ) using Nat.cast_add
  exact Ends.setTo 0 (by simp) (by light_side) (by light_time)

/-- An executable catalog visit leaves the stream alone on a miss and appends
one tag on a hit. Capacity is required only for a hit. -/
theorem selectorEmitMaskTag_meets {lim : Limits} {P : Program}
    {d entry pVisit pSink add innerPtr ctx lookupTime cursor dst used capacity : ℕ}
    {μ : ℕ → ℤ} (tag : ℤ) (R : (ℕ → ℤ) → Prop)
    (hentry : P[entry]? = some (selectorEmitMaskVisitBody pVisit pSink))
    (hsink : P[pSink]? = some selectorAppendMaskTagBody)
    (hctx : ctx+18 ≤ lim.space) (hcursor : cursor < lim.space)
    (hdst : dst+capacity ≤ lim.space) (hused : 0 < tag → used < capacity)
    (hsep : 0 < tag → cursor ≠ dst+used)
    (hadd : (add : ℤ) ≤ lim.word) (hptr : (innerPtr : ℤ) ≤ lim.word)
    (hword : (lim.space : ℤ) ≤ lim.word) (hoffset : 17 ≤ lim.word)
    (htag : |tag| ≤ lim.word) (hdepth : d < lim.depth)
    (hvisit : Meets lim P pVisit (d+1) [add,innerPtr,ctx] μ lookupTime fun ret mid =>
      ret = tag ∧ R mid)
    (hframe : ∀ mid, R mid → mid (ctx+16) = (cursor : ℤ) ∧
      mid (ctx+17) = (dst : ℤ) ∧ mid cursor = (used : ℤ)) :
    Meets lim P entry d [add,innerPtr,ctx] μ (lookupTime+45+35) fun ret out =>
      ret = 0 ∧ ∃ mid, R mid ∧ out =
        if 0 < tag then Function.update (Function.update mid (dst+used) tag)
          cursor ((used+1 : ℕ) : ℤ) else mid := by
  classical
  have hctxWord : (ctx : ℤ) ≤ lim.word := by omega
  refine selectorEmitMaskVisit_meets tag R _ hentry hadd hptr hctxWord htag
    (by omega) hdepth hvisit ?_ ?_
  · intro mid hm hn
    exact ⟨rfl,mid,hm,(if_neg (not_lt.mpr hn)).symm⟩
  · intro mid hm hp
    obtain ⟨hc,hd,hu⟩ := hframe mid hm
    exact (selectorAppendMaskTag_meets hsink hctx hcursor hdst (hused hp) (hsep hp)
      hc hd hu hword hoffset htag).mono (by omega) fun ret out h =>
      ⟨h.1,mid,hm,(if_pos hp).symm ▸ h.2⟩

/-- The live prefix of a tag stream and its runtime cursor. -/
def SelectorTagStream (cursor dst : ℕ) (tags : List ℤ) (mem : ℕ → ℤ) : Prop :=
  mem cursor = (tags.length : ℤ) ∧
    ∀ i (hi : i < tags.length), mem (dst+i) = tags[i]

theorem selectorTagStream_preserved {cursor dst base span : ℕ} {tags : List ℤ}
    {mem out : ℕ → ℤ} (h : SelectorTagStream cursor dst tags mem)
    (hframe : SameOutside mem out base span)
    (hcursor : cursor < base ∨ base+span ≤ cursor)
    (hstream : Apart dst tags.length base span) :
    SelectorTagStream cursor dst tags out := by
  refine ⟨(hframe cursor hcursor).trans h.1, fun i hi => ?_⟩
  exact (hframe (dst+i) (by unfold Apart at hstream; omega)).trans (h.2 i hi)

theorem selectorTagStream_append {cursor dst capacity : ℕ} {tags : List ℤ}
    {mem : ℕ → ℤ} (tag : ℤ) (h : SelectorTagStream cursor dst tags mem)
    (hroom : tags.length < capacity) (hsep : Apart cursor 1 dst capacity) :
    SelectorTagStream cursor dst (tags ++ [tag])
      (Function.update (Function.update mem (dst+tags.length) tag)
        cursor ((tags.length+1 : ℕ) : ℤ)) := by
  refine ⟨by simp, fun i hi => ?_⟩
  have hbound : i < tags.length+1 := by simpa using hi
  have hne : dst+i ≠ cursor := by unfold Apart at hsep; omega
  rw [Function.update_of_ne hne]
  by_cases hold : i < tags.length
  · rw [Function.update_of_ne (by omega), List.getElem_append_left hold]
    exact h.2 i hold
  · have he : i = tags.length := by omega
    subst i
    simp

/-- The prefix at a Cartesian loop boundary. The order is outer index first,
then inner index, with nonpositive tags filtered out. -/
def selectorTagPrefix (cols : ℕ) (tag : ℕ → ℕ → ℤ) (i j : ℕ) : List ℤ :=
  ((List.range i).flatMap fun row =>
    ((List.range cols).map (tag row)).filter (fun value => 0 < value)) ++
    (((List.range j).map (tag i)).filter (fun value => 0 < value))





theorem selectorEmitMaskTag_stream {lim : Limits} {P : Program}
    {d entry pVisit pSink add innerPtr ctx lookupTime cursor dst capacity scratch span : ℕ}
    {μ : ℕ → ℤ} (tags : List ℤ) (tag : ℤ)
    (hentry : P[entry]? = some (selectorEmitMaskVisitBody pVisit pSink))
    (hsink : P[pSink]? = some selectorAppendMaskTagBody)
    (hctx : ctx+18 ≤ lim.space) (hcursor : cursor < lim.space)
    (hdst : dst+capacity ≤ lim.space) (hused : 0 < tag → tags.length < capacity)
    (hsep : Apart cursor 1 dst capacity)
    (hcursorScratch : Apart cursor 1 scratch span)
    (hdstScratch : Apart dst tags.length scratch span)
    (hctxScratch : Apart ctx 18 scratch span)
    (hCursorPtr : μ (ctx+16) = (cursor : ℤ))
    (hDestPtr : μ (ctx+17) = (dst : ℤ))
    (hstream : SelectorTagStream cursor dst tags μ)
    (hadd : (add : ℤ) ≤ lim.word) (hptr : (innerPtr : ℤ) ≤ lim.word)
    (hword : (lim.space : ℤ) ≤ lim.word) (hoffset : 17 ≤ lim.word)
    (htag : |tag| ≤ lim.word) (hdepth : d < lim.depth)
    (hvisit : Meets lim P pVisit (d+1) [add,innerPtr,ctx] μ lookupTime fun ret mid =>
      ret = tag ∧ SameOutside μ mid scratch span) :
    Meets lim P entry d [add,innerPtr,ctx] μ (lookupTime+45+35) fun ret out =>
      ret = 0 ∧ SelectorTagStream cursor dst
        (tags ++ (if 0 < tag then [tag] else [])) out ∧
      ∀ x, (x < scratch ∨ scratch+span ≤ x) →
        (0 < tag → x ≠ cursor ∧ x ≠ dst+tags.length) → out x = μ x := by
  have hc : cursor < scratch ∨ scratch+span ≤ cursor := by
    unfold Apart at hcursorScratch
    omega
  refine (selectorEmitMaskTag_meets tag (fun mid => SameOutside μ mid scratch span)
    hentry hsink hctx hcursor hdst hused
    (fun hp he => by have ht := hused hp; unfold Apart at hsep; omega)
    hadd hptr hword hoffset htag hdepth hvisit ?_).mono (by omega) ?_
  · intro mid hf
    refine ⟨(hf _ (by unfold Apart at hctxScratch; omega)).trans hCursorPtr,
      (hf _ (by unfold Apart at hctxScratch; omega)).trans hDestPtr, (hf _ hc).trans hstream.1⟩
  · rintro _ out ⟨rfl,mid,hf,he⟩
    have hs := selectorTagStream_preserved hstream hf hc hdstScratch
    by_cases hp : 0 < tag
    · rw [if_pos hp] at he ⊢
      subst out
      refine ⟨rfl,selectorTagStream_append tag hs (hused hp) hsep,?_⟩
      intro x hx hne
      rw [Function.update_of_ne (hne hp).1, Function.update_of_ne (hne hp).2]
      exact hf x hx
    · rw [if_neg hp] at he ⊢
      subst out
      exact ⟨rfl,by simpa using hs,fun x hx _ => hf x hx⟩



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp


/-- Invert the runtime positive-address permutation, returning its original
tensor index at each compact row-major position. -/
def selectorTensorInverseMapBody : Stmt :=
  .for 4 (v 0) (
    .set 5 (M (v 2 +' v 4) -' v 1 -' k 1) ;;
    .store (v 3 +' v 5) (v 4)) ;;
  .set 0 (k 0)

def selectorTensorInverseMapTime (n : ℕ) : ℕ := 45*n+20



/-- Assemble paired tensor digits from the independently compacted row and
column ranks. This is the scaled tile's output offset, without its base. -/
def selectorTensorOutputRank {a b n : ℕ} (row : Fin (a^n)) (col : Fin (b^n)) : Fin ((a*b)^n) :=
  finFunctionFinEquiv
    (fun s => finProdFinEquiv (finFunctionFinEquiv.symm row s,finFunctionFinEquiv.symm col s))


/-- Compute an offset exactly for every request in a sorted bucket. Inputs
are the bucket size and ID base, two compact-rank tables indexed by original
request ID, the column dimension, inverse map, and offset table base. -/
def selectorRouteTensorOffsetsBody : Stmt :=
  .for 7 (v 0) (
    .set 8 (M (v 1 +' v 7)) ;;
    .set 9 (M (v 2 +' v 8)) ;;
    .set 10 (M (v 3 +' v 8)) ;;
    .store (v 6 +' v 8) (M (v 5 +' (v 9 *' v 4 +' v 10)))) ;;
  .set 0 (k 0)

def selectorRouteTensorOffsetsTime (requests : ℕ) : ℕ := 65*requests+20



/-- Build the paired-radix maps in scratch memory and route a batch's
compact row/column coordinates to the tile reader's offset table. -/
def selectorRouteTensorJobBody (pMap pInv pOffsets : ℕ) : Stmt :=
  .call pMap [v 0,v 1,v 2,v 3,k 0,v 5] 12 ;;
  .call pInv [v 4,k 0,v 5,v 6] 12 ;;
  .call pOffsets [v 7,v 8,v 9,v 10,v 3,v 6,v 11] 0



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp

/-- Adapt the counted bucket visitor's four arguments to the tensor offset
kernel. The inverse rank map and other geometry are shared across buckets. -/
def selectorBucketTensorRouteBody (pOffsets : ℕ) : Stmt :=
  .call pOffsets [v 3,v 2,M (v 0),M (v 0 +' k 1),M (v 0 +' k 2),
    M (v 0 +' k 3),M (v 0 +' k 4)] 0

def selectorBucketTensorRouteTime (count : ℕ) : ℕ :=
  selectorRouteTensorOffsetsTime count+50

def selectorBucketTensorContext (mem : ℕ → ℤ) (ctx rows cols stride inverse offsets : ℕ) : Prop :=
  mem ctx = (rows : ℤ) ∧ mem (ctx+1) = (cols : ℤ) ∧ mem (ctx+2) = (stride : ℤ) ∧
    mem (ctx+3) = (inverse : ℤ) ∧ mem (ctx+4) = (offsets : ℤ)





end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp


/-- Encode the two native mask/label fields in the ordering used by the
sampled-group catalog. This is the same pairing function as Lean's Nat.pair. -/
def selectorGroupPairCodeBody : Stmt :=
  .ite (v 0 <' v 1) (.set 0 (v 1 *' v 1 +' v 0))
    (.set 0 (v 0 *' v 0 +' v 0 +' v 1))


/-- One compact rank per packed mask/label pair, with no intermediate code
array; the code computed for one request is passed directly to lookup. -/
def selectorPackedGroupRanksBody (pPair pLookup : ℕ) : Stmt :=
  .for 7 (v 0) (
    .call pPair [M (v 4 +' k 2 *' v 7),M (v 4 +' k 2 *' v 7 +' k 1)] 8 ;;
    .call pLookup [v 1,v 2,v 3,v 8,v 5] 8 ;;
    .store (v 6 +' v 7) (v 8)) ;;
  .set 0 (k 0)

def selectorPackedGroupRanksTime (requests levels : ℕ) : ℕ :=
  requests*(70*levels+140)+20


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp

/-- The occupied group universe and its RAM inputs for one rank column. -/
structure SelectorPackedRankRouteColumn (requests : ℕ) where
  maskCount : ℕ
  masks : Finset (Fin maskCount)
  labels : Fin maskCount → Finset ℕ
  group : Fin requests → (masks.sigma labels : Finset (Σ _ : Fin maskCount, ℕ))
  levels : ℕ
  catalog : ℕ
  input : ℕ
  powers : ℕ
  output : ℕ

namespace SelectorPackedRankRouteColumn

def count {requests : ℕ} (C : SelectorPackedRankRouteColumn requests) : ℕ :=
  (C.masks.sigma C.labels).card

def rank {requests : ℕ} (C : SelectorPackedRankRouteColumn requests) (j : Fin requests) : Fin C.count :=
  alignedSampledGroupRanks C.masks C.labels (C.group j)

def tensorRank {requests capacity : ℕ} (C : SelectorPackedRankRouteColumn requests)
    (hPos : 0 < capacity) (hCap : C.count ≤ capacity) (j : ℕ) : Fin capacity :=
  if hj : j < requests then (C.rank ⟨j,hj⟩).castLE hCap else ⟨0,hPos⟩


def Loaded {requests : ℕ} (C : SelectorPackedRankRouteColumn requests)
    (lim : Limits) (mem : ℕ → ℤ) : Prop :=
  (∀ i : Fin C.count, mem (C.catalog+i.val) =
    ((alignedSampledGroupCodeVector C.masks C.labels).get i : ℤ) ∧
    ((alignedSampledGroupCodeVector C.masks C.labels).get i : ℤ) ≤ lim.word) ∧
  (∀ j : Fin requests, mem (C.input+2*j.val) = ((C.group j).val.1.val : ℤ) ∧
    mem (C.input+2*j.val+1) = ((C.group j).val.2 : ℤ) ∧
    ((C.group j).val.1.val : ℤ) ≤ lim.word ∧ ((C.group j).val.2 : ℤ) ≤ lim.word) ∧
  (∀ j < C.levels, mem (C.powers+j) = ((2^j : ℕ) : ℤ))

structure Fits {requests : ℕ} (C : SelectorPackedRankRouteColumn requests) (lim : Limits) : Prop where
  bits : C.count < 2^C.levels
  word : ((C.count+2^C.levels : ℕ) : ℤ) ≤ lim.word
  catalog : C.catalog+C.count ≤ lim.space
  input : C.input+2*requests ≤ lim.space
  powers : C.powers+C.levels ≤ lim.space
  output : C.output+requests ≤ lim.space
  sepCatalog : Apart C.output requests C.catalog C.count
  sepInput : Apart C.output requests C.input (2*requests)
  sepPowers : Apart C.output requests C.powers C.levels



end SelectorPackedRankRouteColumn

/-- Populate both compact rank columns, then stably count-sort and route
the original request IDs. All three calls reuse the caller's fixed geometry. -/
def selectorPackedRankRouteBody (pRank pSortRoute : ℕ) : Stmt :=
  .call pRank [v 0,v 7,v 8,v 9,v 10,v 11,v 12] 19 ;;
  .call pRank [v 0,v 13,v 14,v 15,v 16,v 17,v 18] 19 ;;
  .call pSortRoute [v 0,v 1,v 2,v 3,v 4,v 5,v 6] 0

def selectorPackedRankRouteTime (requests buckets levelsL levelsR : ℕ) : ℕ :=
  selectorPackedGroupRanksTime requests levelsL + selectorPackedGroupRanksTime requests levelsR +
    (13*requests+countSortTime requests buckets+(65*requests+150*buckets+10)+60) + 90




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp

/-- Exact positive-base powers. Every intermediate value is at most the
final power, so the final word bound suffices. -/
def selectorPositivePowerBody : Stmt :=
  .set 2 (k 1) ;;
  .for 3 (v 1) (.set 2 (v 2 *' v 0)) ;;
  .set 0 (v 2)

def selectorPositivePowerTime (exponent : ℕ) : ℕ := 24*exponent+14

theorem selectorPositivePower_meets {lim : Limits} {P : Program}
    {d entry base exponent : ℕ} {μ : ℕ → ℤ}
    (hEntry : P[entry]? = some selectorPositivePowerBody)
    (hPositive : 0 < base) (hBase : (base : ℤ) ≤ lim.word)
    (hExp : (exponent : ℤ) ≤ lim.word)
    (hPower : ((base^exponent : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P entry d [base,exponent] μ (selectorPositivePowerTime exponent)
      (fun ret out => ret = ((base^exponent : ℕ) : ℤ) ∧ out = μ) := by
  apply Meets.of_body hEntry
  let Inv (j : ℕ) (σ : State) := σ = ⟨frame [base,exponent,(base : ℤ)^j,j],μ⟩
  have hOne : (1 : ℤ) ≤ lim.word := by omega
  unfold selectorPositivePowerBody selectorPositivePowerTime
  light_set (1 : ℤ)
  have hLoop : Ends lim P d (.for 3 (v 1) (.set 2 (v 2 *' v 0)))
      ⟨frame [base,exponent,1],μ⟩ (24*exponent+8) (Inv exponent) := by
    refine Ends.for Inv exponent 12 ?_ ?_ ?_ ?_ hExp ?_
    · rw [update_frame_setLocal]
      simp [Inv,setLocal]
    · intro j σ hj _ h
      change σ = _ at h
      subst σ
      have hBound (i : ℕ) (hi : i ≤ exponent) : (base : ℤ)^i ≤ lim.word := by
        have h := Nat.pow_le_pow_right hPositive hi
        exact (by exact_mod_cast h : (base : ℤ)^i ≤ ((base^exponent : ℕ) : ℤ)).trans hPower
      have hb := hBound j hj.le
      have hNext := hBound (j+1) hj
      have hProd : (base : ℤ)^j*(base : ℤ) ≤ lim.word := by simpa only [pow_succ] using hNext
      have hp0 : 0 ≤ (base : ℤ)^j*(base : ℤ) := by positivity
      have hb0 : 0 ≤ (base : ℤ)^j := by positivity
      light_set ((base : ℤ)^(j+1)) using pow_succ
      simp [Inv,update_frame_setLocal,setLocal,Nat.cast_add]
    · intro σ _ h
      exact h
    · intro j σ _ _ h
      change σ = _ at h
      subst σ
      light_side
    · simp [Expr.cost]
      omega
  refine Ends.pieceThen hLoop ?_ (by light_time)
  intro σ h
  change σ = _ at h
  subst σ
  have hFinal : (base : ℤ)^exponent ≤ lim.word := by exact_mod_cast hPower
  have hNonneg : 0 ≤ (base : ℤ)^exponent := by positivity
  light_set ((base : ℤ)^exponent)
  simp

/-- Build the forward rank permutation, invert it, and emit the five-word
shared context expected by the counted tensor router. -/
def selectorSharedTensorInverseBody (pPower pMap pInverse : ℕ) : Stmt :=
  .call pPower [v 2,v 0] 9 ;;
  .call pPower [v 1 *' v 2,v 0] 10 ;;
  .call pMap [v 0,v 1,v 2,v 9,k 0,v 3] 11 ;;
  .call pInverse [v 10,k 0,v 3,v 4] 11 ;;
  .store (v 5) (v 6) ;;
  .store (v 5 +' k 1) (v 7) ;;
  .store (v 5 +' k 2) (v 9) ;;
  .store (v 5 +' k 3) (v 4) ;;
  .store (v 5 +' k 4) (v 8) ;;
  .set 0 (v 10)

def selectorSharedTensorInverseTime (a b depth : ℕ) : ℕ :=
  2*selectorPositivePowerTime depth + selectorTensorMapGenerateTime a b depth +
    selectorTensorInverseMapTime ((a*b)^depth)+120


/-- Produce the map, inverse and context once, then run the packed-request
sort and route entry on the whole request set. -/
def selectorPreparedPackedRankRouteBody (pPrepare pRoute : ℕ) : Stmt :=
  .call pPrepare [v 19,v 20,v 21,v 22,v 23,v 6,v 12,v 18,v 24] 25 ;;
  .call pRoute [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,v 15,v 16,v 17,v 18] 0

def selectorPreparedPackedRankRouteTime (a b depth requests buckets levelsL levelsR : ℕ) : ℕ :=
  selectorSharedTensorInverseTime a b depth +
    selectorPackedRankRouteTime requests buckets levelsL levelsR+60


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp

namespace SelectorPackedRankRouteColumn

/-- Extend the canonical rank by zero outside the request array. -/
def groupRank {requests : ℕ} (C : SelectorPackedRankRouteColumn requests) (j : ℕ) : ℕ :=
  if hj : j < requests then (C.rank ⟨j,hj⟩).val else 0


end SelectorPackedRankRouteColumn

/-- Bucket key for one occurrence with two authenticated owner groups.
The groups naming a shared tile are distinct from coordinates inside it. -/
def selectorDenseGroupKey {requests : ℕ}
    (L R : SelectorPackedRankRouteColumn requests) (j : ℕ) : ℕ :=
  L.groupRank j * R.count + R.groupRank j



/-- Rank both packed owner-group columns, then write the dense key column.
This is the period-one schedule, where the cyclic field is constant. -/
def selectorDenseGroupKeysBody (pRank pPairKeys : ℕ) : Stmt :=
  .call pRank [v 0,v 1,v 2,v 3,v 4,v 5,v 6] 14 ;;
  .call pRank [v 0,v 7,v 8,v 9,v 10,v 11,v 12] 14 ;;
  .call pPairKeys [v 0,v 6,v 12,v 8,v 13] 14 ;;
  .set 0 (v 2 *' v 8)

def selectorDenseGroupKeysTime (requests levelsL levelsR : ℕ) : ℕ :=
  selectorPackedGroupRanksTime requests levelsL + selectorPackedGroupRanksTime requests levelsR +
    (30*requests+20)+70



/-- A packed occurrence already names one occupied group. Use its catalog
rank as the bucket key and call the prepared router with that catalog's count.
The final four inputs describe the occupied catalog and its packed requests. -/
def selectorOccupiedGroupRouteBody (pRank pRoute : ℕ) : Stmt :=
  .call pRank [v 0,v 25,v 4,v 26,v 27,v 28,v 3] 29 ;;
  .call pRoute [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,
    v 13,v 14,v 15,v 16,v 17,v 18,v 19,v 20,v 21,v 22,v 23,v 24] 0



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp

/-- Enumerate the admitted occupied-group IDs for a request. The coefficient
is checked at the incidence, so one request is charged to only its class. -/
noncomputable def selectorHighCoefficientRoutes {G Q : Type*} {q requests groups : ℕ}
    {reqs : Finset Q} {active : Finset (G × Fin q)}
    (req : Fin requests ≃ reqs) (group : Fin groups ≃ active)
    (coeff : Q → Fin q) (routes : Q → G → Prop) : Fin requests → Finset (Fin groups) := by
  classical
  exact fun r => Finset.univ.filter (fun g =>
    routes (req r).val (group g).val.1 ∧ coeff (req r).val = (group g).val.2)




/-- Each occurrence carries its original request ID and occupied group ID.
Use the latter to gather that group's two descriptor words from the catalog;
no scan over possible inactive groups is performed. -/
def selectorHighIncidencePackBody : Stmt :=
  .for 4 (v 0) (
    .set 5 (M (v 1 +' k 2 *' v 4 +' k 1)) ;;
    .store (v 3 +' k 2 *' v 4) (M (v 2 +' k 2 *' v 5)) ;;
    .store (v 3 +' k 2 *' v 4 +' k 1) (M (v 2 +' k 2 *' v 5 +' k 1))) ;;
  .set 0 (k 0)

def selectorHighIncidencePackTime (occurrences : ℕ) : ℕ := 95*occurrences+20


/-- The descriptor column names the same active-group universe as the
incidence vector. The equivalence rules out collisions between groups. -/
def selectorHighIncidenceColumn {requests groups maskCount : ℕ}
    (route : Fin requests → Finset (Fin groups))
    (masks : Finset (Fin maskCount)) (labels : Fin maskCount → Finset ℕ)
    (tag : Fin groups ≃ (masks.sigma labels : Finset (Σ _ : Fin maskCount, ℕ)))
    (levels catalog input powers key : ℕ) : SelectorPackedRankRouteColumn (ownerRouteIncidences route).length where
  maskCount := maskCount
  masks := masks
  labels := labels
  group i := tag (ownerRouteIncidenceVector route |>.get i).2
  levels := levels
  catalog := catalog
  input := input
  powers := powers
  output := key




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Expand a request's compact list of routed group IDs in place in the
incidence schedule, repeating the request ID once per admitted group. -/
def selectorEmitIncidenceRowBody : Stmt :=
  .for 4 (v 3) (
    .set 5 (v 0 +' k 2 *' v 4) ;;
    .store (v 5) (v 1) ;;
    .store (v 5 +' k 1) (M (v 2 +' v 4))) ;;
  .set 0 (v 3)

def selectorEmitIncidenceRowTime (count : ℕ) : ℕ := 60*count+20


/-- Reuse the counted bucket visitor to expand a compact route slice. The
two context words hold the incidence destination and the group-ID base. -/
def selectorEmitIncidenceBucketBody (pRow : ℕ) : Stmt :=
  .call pRow [M (v 0) +' k 2 *' (v 2 -' M (v 0 +' k 1)),v 1,v 2,v 3] 0




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp

/-- Gather the occupied descriptors before calling the complete rank router.
The two appended pointers address the compact incidence rows and group payload. -/
def selectorHighIncidenceRouteBody (pPack pOccupied : ℕ) : Stmt :=
  .call pPack [v 0,v 29,v 30,v 27] 31 ;;
  .call pOccupied [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,
    v 15,v 16,v 17,v 18,v 19,v 20,v 21,v 22,v 23,v 24,v 25,v 26,v 27,v 28] 0



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp

/-- Canonical CSR offsets sum the actual routed group counts in preceding
rows. The prefix is constant after the last request. -/
def selectorIncidenceCSRStart {rows groups : ℕ}
    (route : Fin rows → Finset (Fin groups)) (j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range j, if hi : i < rows then (route ⟨i,hi⟩).card else 0



private def selectorCSRIncidenceRow {rows groups : ℕ}
    (route : Fin rows → Finset (Fin groups)) (r : Fin rows) : List (Fin rows × Fin groups) :=
  (route r).sort.map (fun g => (r,g))

private def selectorCSRIncidencePrefix {rows groups : ℕ}
    (route : Fin rows → Finset (Fin groups)) (j : ℕ) : List (Fin rows × Fin groups) :=
  ((List.finRange rows).take j).flatMap (selectorCSRIncidenceRow route)







/-- Emit the standard compact incidence rows from canonical CSR and pass
them directly to the high-incidence route entry. -/
def selectorHighCSRRouteBody (pEmit pIncRoute : ℕ) : Stmt :=
  .call pEmit [v 31,v 32,v 33,v 34] 35 ;;
  .call pIncRoute [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,
    v 15,v 16,v 17,v 18,v 19,v 20,v 21,v 22,v 23,v 24,v 25,v 26,v 27,v 28,v 29,v 30] 0


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp

/-- Convert the sparse directory of owner-route lists to CSR. Each input
row names a pointer and length; one copy appends its sorted group IDs. -/
def selectorHighOwnerCSRBody (pCopy : ℕ) : Stmt :=
  .store (v 1) (k 0) ;;
  .set 4 (k 0) ;;
  .set 5 (k 0) ;;
  .while (v 4 <' v 0) (
    .set 6 (v 3 +' k 2 *' v 4) ;;
    .set 7 (M (v 6 +' k 1)) ;;
    .call pCopy [M (v 6),v 2 +' v 5,v 7] 6 ;;
    .set 5 (v 5 +' v 7) ;;
    .set 4 (v 4 +' k 1) ;;
    .store (v 1 +' v 4) (v 5) ;;
    .set 6 (k 0) ;;
    .set 7 (k 0)) ;;
  .set 0 (v 5)

def selectorHighOwnerCSRTime (rows occurrences : ℕ) : ℕ :=
  16*occurrences+130*rows+40


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp

/-- Build CSR in scratch, then enter the canonical emitter and router. -/
def selectorHighOwnerCSRRouteBody (pOwnerCSR pCSRRoute : ℕ) : Stmt :=
  .call pOwnerCSR [v 31,v 32,v 33,v 35] 36 ;;
  .call pCSRRoute [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,
    v 15,v 16,v 17,v 18,v 19,v 20,v 21,v 22,v 23,v 24,v 25,v 26,v 27,v 28,v 29,v 30,
    v 31,v 32,v 33,v 34] 0


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp

/-- Read the incidence IDs in their stable sorted order, recover the positive
catalog tags, and write their zero-based group IDs. -/
def selectorSparseTagGatherBody : Stmt :=
  .for 4 (v 0) (.store (v 3 +' v 4) (M (v 2 +' M (v 1 +' v 4)) -' k 1)) ;;
  .set 0 (k 0)

def selectorSparseTagGatherTime (n : ℕ) : ℕ := 45*n+20


/-- Stable radix sort with group as the low digit and request as the high
digit. The two key arrays hold positive catalog tags and original row IDs. -/
def selectorSparseTagSortBody (pFirst pSecond pGather : ℕ) : Stmt :=
  .call pFirst [v 0,v 3,v 4,v 5,v 2 +' k 1,v 6] 12 ;;
  .call pSecond [v 0,v 4,v 7,v 8,k 1,k 0,v 1,v 9] 12 ;;
  .call pGather [v 0,v 7,v 5,v 10] 0

def selectorSparseTagSortTime (n rows groups : ℕ) : ℕ :=
  13*n+countSortTime n (groups+1)+35+countSortTime n rows+selectorSparseTagGatherTime n+100


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open ThreeSumApsp

def selectorOwnerRouteKey {rows groups : ℕ} (p : Fin rows × Fin groups) : ℕ :=
  p.1.val*(groups+1)+(p.2.val+1)






end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp

/-- Sort actual sparse tags into canonical CSR, then invoke the verified tensor router. -/
def selectorHighSparseTagRouteBody (pTagSort pCSRRoute : ℕ) : Stmt :=
  .call pTagSort [v 0,v 31,v 35,v 36,v 37,v 38,v 39,v 40,v 41,v 32,v 33] 42 ;;
  .call pCSRRoute [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,
    v 15,v 16,v 17,v 18,v 19,v 20,v 21,v 22,v 23,v 24,v 25,v 26,v 27,v 28,v 29,v 30,
    v 31,v 32,v 33,v 34] 0


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Polynomial

/-- The three rows of the normal private transform are rare, common
constant, and common linear. The same transformed array serves all normal
channels for a fixed opposite word and outer word. -/
def selectorLowPrivateBasis (label : Option Bool) (a : Fin 4) : ℤ :=
  match label with
  | none => if a = 3 then 1 else 0
  | some false => if a = 2 then 1 else if a = 0 ∨ a = 1 then -1 else 0
  | some true => if a = 2 then 1 else 0

noncomputable def selectorLowPrivateMarker (rare : Bool) (label : Option Bool) : ℤ[X] :=
  match label with
  | none => if rare then 1 else 0
  | some false => if rare then 0 else 1
  | some true => if rare then 0 else X






/-- Scalar operations and output writes for the dense normal transform.
Each suffix supplies three output cells, using at most two arithmetic
operations and three writes. Source reads can be charged in the same
constant allowance. -/
def selectorLowPrivateTransformWork : ℕ → ℕ
  | 0 => 1
  | M+1 => 4*selectorLowPrivateTransformWork M+8*3^M



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Run one radix-four to radix-three stage on equal-length streams.
The output streams are rare, constant, and linear in that order. -/
def selectorLowPrivateStageBody : Stmt :=
  .for 3 (v 2) (
    .set 4 (M (v 0 +' v 3)) ;;
    .set 5 (M (v 0 +' v 2 +' v 3)) ;;
    .set 6 (M (v 0 +' k 2 *' v 2 +' v 3)) ;;
    .set 7 (M (v 0 +' k 3 *' v 2 +' v 3)) ;;
    .store (v 1 +' v 3) (v 7) ;;
    .store (v 1 +' v 2 +' v 3) (v 6 -' v 4 -' v 5) ;;
    .store (v 1 +' k 2 *' v 2 +' v 3) (v 6)) ;;
  .set 0 (k 0)

def selectorLowPrivateStageTime (width : ℕ) : ℕ := 110*width+25


/-- The stage's physical stream order is the order of the three
private transform basis rows. -/
def selectorLowPrivateRow : Option Bool → ℕ
  | none => 0
  | some false => 1
  | some true => 2


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Transform the next private coordinate for every untransformed prefix.
Each input block has four streams of transformed suffixes, and each
output block has three streams in the same suffix order. -/
def selectorLowPrivateLayerBody (pStage : ℕ) : Stmt :=
  .for 4 (v 3)
    (.call pStage [v 0 +' v 4 *' (k 4 *' v 2),v 1 +' v 4 *' (k 3 *' v 2),v 2] 5) ;;
  .set 0 (k 0)

def selectorLowPrivateLayerTime (blocks width : ℕ) : ℕ :=
  blocks*(selectorLowPrivateStageTime width+55)+25


/-- Complete layer schedule from the rightmost private coordinate to the
leftmost. The 25-step outer charge covers a fixed driver per layer. -/
def selectorLowPrivateLayersFuel (M : ℕ) : ℕ :=
  ∑ j ∈ Finset.range M,
    (selectorLowPrivateLayerTime (4^(M-(j+1))) (3^j)+25)


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- The two private arrays exchange roles after each layer. -/
def selectorLowPrivateBuffers (src dst : ℕ) : ℕ → ℕ × ℕ
  | 0 => (src,dst)
  | j+1 => (selectorLowPrivateBuffers src dst j).swap


/-- Starting with a width-one suffix, process the rightmost remaining
coordinate and swap the two buffers. The return value is the output base. -/
def selectorLowPrivateDriverBody (pLayer : ℕ) : Stmt :=
  .set 4 (k 1) ;;
  .while (k 0 <' v 3)
    (.set 3 (v 3 -' k 1) ;;
     .call pLayer [v 0,v 1,v 4,M (v 2 +' v 3)] 6 ;;
     .set 5 (v 0) ;;
     .set 0 (v 1) ;;
     .set 1 (v 5) ;;
     .set 4 (k 3 *' v 4))

def selectorLowPrivateDriverTime (dim : ℕ) : ℕ :=
  (∑ j ∈ Finset.range dim, (selectorLowPrivateLayerTime (4^(dim-(j+1))) (3^j)+45))+20



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- The first letter is the most significant digit. -/
def selectorLowWordRank (b : ℕ) : (n : ℕ) → (Fin n → Fin b) ≃ Fin (b^n)
  | 0 => finFunctionFinEquiv
  | n+1 => (Fin.consEquiv (fun _ : Fin (n+1) => Fin b)).symm.trans
      ((Equiv.prodCongr (Equiv.refl (Fin b)) (selectorLowWordRank b n)).trans
      (finProdFinEquiv.trans (finCongr (pow_succ' b n).symm)))

@[simp] theorem selectorLowWordRank_zero {b : ℕ} (word : Fin 0 → Fin b) :
    (selectorLowWordRank b 0 word).val = 0 := by
  have h := (selectorLowWordRank b 0 word).isLt
  simp only [pow_zero] at h
  omega

@[simp] theorem selectorLowWordRank_cons {b n : ℕ} (a : Fin b) (word : Fin n → Fin b) :
    (selectorLowWordRank b (n+1) (Fin.cons a word)).val =
      a.val*b^n+(selectorLowWordRank b n word).val := by
  change (selectorLowWordRank b n (Fin.tail (Fin.cons (α := fun _ => Fin b) a word))).val+
    b^n*(Fin.cons (α := fun _ => Fin b) a word 0).val = _
  simp only [Fin.tail_cons,Fin.cons_zero]
  ring


/-- RAM stream digits for the three private normal basis rows. -/
def selectorLowPrivateDigit : Option Bool ≃ Fin 3 where
  toFun label := ⟨selectorLowPrivateRow label,by
    cases label with
    | none => decide
    | some b => cases b <;> decide⟩
  invFun i := if i.val = 0 then none else some (i.val = 2)
  left_inv label := by cases label with
    | none => decide
    | some b => cases b <;> decide
  right_inv i := by fin_cases i <;> decide

def selectorLowPrivateMixedRank {r s : ℕ}
    (front : Fin r → Fin 4) (suffix : Fin s → Option Bool) : ℕ :=
  (selectorLowWordRank 4 r front).val * 3^s +
    (selectorLowWordRank 3 s (selectorLowPrivateDigit ∘ suffix)).val

def selectorLowPrivateMixedEquiv (r s : ℕ) :
    ((Fin r → Fin 4) × (Fin s → Option Bool)) ≃ Fin (4^r*3^s) :=
  (Equiv.prodCongr (selectorLowWordRank 4 r)
    ((Equiv.piCongrRight fun _ => selectorLowPrivateDigit).trans (selectorLowWordRank 3 s))).trans
      finProdFinEquiv




/-- All intermediate buffers read the same immutable base-four input. -/
noncomputable def selectorLowPrivateMixedValue {r s : ℕ} (raw : ℕ → ℤ)
    (front : Fin r → Fin 4) (suffix : Fin s → Option Bool) : ℤ :=
  ∑ word : Fin s → Fin 4, (∏ j, selectorLowPrivateBasis (suffix j) (word j)) *
    raw ((selectorLowWordRank 4 r front).val*4^s+(selectorLowWordRank 4 s word).val)




/-- The semantic invariant a ping-pong buffer carries after each layer. -/
def SelectorLowPrivateMixedLoaded (raw mem : ℕ → ℤ) (base r s : ℕ) : Prop :=
  ∀ (front : Fin r → Fin 4) (suffix : Fin s → Option Bool),
    mem (base+selectorLowPrivateMixedRank front suffix) =
      selectorLowPrivateMixedValue raw front suffix







end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Generate the powers of four and pass the initialized table to the
shared transform. -/
def selectorLowPrivateInitBody (pPow pDriver : ℕ) : Stmt :=
  .call pPow [v 2,v 3,k 4] 4 ;;
  .call pDriver [v 0,v 1,v 2,v 3] 0

def selectorLowPrivateInitTime (dim : ℕ) : ℕ :=
  powTableTime dim+selectorLowPrivateDriverTime dim+35





end APSPResearch

end
