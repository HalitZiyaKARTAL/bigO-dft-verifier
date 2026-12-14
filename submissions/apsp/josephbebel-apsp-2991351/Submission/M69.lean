import Submission.M35
import Submission.M37
import Submission.M38
import Submission.M4
import Submission.M40
import Submission.M41
import Submission.M58
import Submission.M59
import Submission.M60
import Submission.M61
import Submission.M62
import Submission.M63
import Submission.M64
import Submission.M65
import Submission.M67
import Submission.M68

set_option autoImplicit true
set_option maxHeartbeats 800000

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Add a pivot row to a distinct destination row over GF(2), in place.
Both rows have one Boolean word per column. -/
def selectorGoodBinaryRowAddBody : Stmt :=
  .for 3 (v 2) (
    .ite (M (v 0 +' v 3) =' M (v 1 +' v 3))
      (.store (v 0 +' v 3) (k 0)) (.store (v 0 +' v 3) (k 1))) ;;
  .set 0 (k 0)

def selectorGoodBinaryRowAddTime (width : ℕ) : ℕ := 45*width+20

def selectorGoodBinaryWord (a : Bool) : ℤ := if a then 1 else 0

theorem selectorGoodBinaryWord_xor (a b : Bool) :
    selectorGoodBinaryWord (xor a b) = if selectorGoodBinaryWord a = selectorGoodBinaryWord b then 0 else 1 := by
  decide +revert

set_option maxHeartbeats 800000 in
theorem selectorGoodBinaryRowAdd_meets
    {lim : Limits} {P : Program} {d entry row pivot width : ℕ} {μ : ℕ → ℤ}
    (a b : ℕ → Bool)
    (he : P[entry]? = some selectorGoodBinaryRowAddBody)
    (hRow : row+width ≤ lim.space) (hPivot : pivot+width ≤ lim.space)
    (hApart : Apart row width pivot width)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hA : ∀ i < width, μ (row+i) = selectorGoodBinaryWord (a i))
    (hB : ∀ i < width, μ (pivot+i) = selectorGoodBinaryWord (b i)) :
    Meets lim P entry d [row,pivot,width] μ (selectorGoodBinaryRowAddTime width)
      (fun ret out => ret = 0 ∧
        (∀ i < width, out (row+i) = selectorGoodBinaryWord (xor (a i) (b i))) ∧
        SameOutside μ out row width) := by
  let f (i : ℕ) := selectorGoodBinaryWord (xor (a i) (b i))
  have hw (x : Bool) : |selectorGoodBinaryWord x| ≤ lim.word := by
    cases x <;> simp [selectorGoodBinaryWord] <;> omega
  have hWidth : (width : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorGoodBinaryRowAddBody selectorGoodBinaryRowAddTime
  refine Ends.next (45*width+10)
    (Ends.forScratch [] (fun i mem => mem = wrote μ row f i) width 35 wrote_zero.symm
      ?_ ?_ ?_ (by simp) (by simp) hWidth ?_) ?_
  · intro i loc mem hi h
    subst mem
    have hReadA : wrote μ row f i (row+i) = selectorGoodBinaryWord (a i) :=
      (wrote_rest (by unfold Outside; omega)).trans (hA i hi)
    have hReadB : wrote μ row f i (pivot+i) = selectorGoodBinaryWord (b i) :=
      (wrote_rest (by unfold Apart at hApart; unfold Outside; omega)).trans (hB i hi)
    have hAddr (base : ℕ) : ((base : ℤ)+(i : ℤ)).toNat = base+i := by omega
    have hAW := abs_le.mp (hw (a i))
    have hBW := abs_le.mp (hw (b i))
    refine Ends.iteLast ?_ ?_ (by light_side [hAddr,hReadA,hReadB]) (by light_time)
    · intro hEq
      have hEq' : selectorGoodBinaryWord (a i) = selectorGoodBinaryWord (b i) := by
        simpa [Cond.Holds,Expr.val,Op.eval,frame,hAddr,hReadA,hReadB] using hEq
      have hValue : f i = 0 := by simp [f,selectorGoodBinaryWord_xor,hEq']
      exact Ends.storeTo (row+i) 0 (by rw [← hValue]; exact wrote_succ (μ := μ) (dst := row) (f := f) (j := i))
        (by light_side) (by light_time)
    · intro hNe
      have hNe' : selectorGoodBinaryWord (a i) ≠ selectorGoodBinaryWord (b i) := by
        simpa [Cond.Holds,Expr.val,Op.eval,frame,hAddr,hReadA,hReadB] using hNe
      have hValue : f i = 1 := by simp [f,selectorGoodBinaryWord_xor,hNe']
      exact Ends.storeTo (row+i) 1 (by rw [← hValue]; exact wrote_succ (μ := μ) (dst := row) (f := f) (j := i))
        (by light_side) (by light_time)
  · intro loc mem h
    subst mem
    refine Ends.setTo 0 ⟨rfl,?_,sameOutside_wrote (μ := μ) (dst := row) (f := f) le_rfl⟩
      (by light_side) (by light_time)
    exact fun i hi => wrote_done (μ := μ) (dst := row) (f := f) hi
  · rintro _ _ _ _ rfl
    light_side
  · light_time
  · light_time


/-- Find the first nonzero entry in a strided binary column, returning the
number of rows when no pivot exists. -/
def selectorGoodBinaryPivotBody : Stmt :=
  .set 4 (v 2) ;;
  .for 5 (v 2)
    (.ite (v 4 =' v 2)
      (.ite (M (v 0 +' v 5 *' v 1) =' k 1) (.set 4 (v 5)) .skip)
      .skip) ;;
  .set 0 (v 4)

def selectorGoodBinaryPivotTime (rows : ℕ) : ℕ := 45*rows+25

def SelectorGoodBinaryFirst (bit : ℕ → Bool) (rows seen pivot : ℕ) : Prop :=
  (pivot = rows ∧ ∀ i < seen, bit i = false) ∨
    (pivot < seen ∧ bit pivot = true ∧ ∀ i < pivot, bit i = false)

set_option maxHeartbeats 1400000 in
theorem selectorGoodBinaryPivot_meets
    {lim : Limits} {P : Program} {d entry base stride rows : ℕ} {μ : ℕ → ℤ}
    (bit : ℕ → Bool)
    (he : P[entry]? = some selectorGoodBinaryPivotBody)
    (hRoom : base+rows*stride ≤ lim.space) (hStride : 0 < stride)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (_hStrideWord : (stride : ℤ) ≤ lim.word)
    (hRead : ∀ i < rows, μ (base+i*stride) = selectorGoodBinaryWord (bit i)) :
    Meets lim P entry d [base,stride,rows] μ (selectorGoodBinaryPivotTime rows)
      (fun ret out => ∃ pivot : ℕ, ret = (pivot : ℤ) ∧ out = μ ∧
        SelectorGoodBinaryFirst bit rows rows pivot) := by
  have hRowsSp : rows ≤ lim.space :=
    (Nat.le_mul_of_pos_right rows hStride).trans (by omega)
  have hRows : (rows : ℤ) ≤ lim.word := by omega
  let state (j pivot : ℕ) := State.mk (frame [base,stride,rows,0,pivot,j]) μ
  let inv (j : ℕ) (σ : State) := ∃ pivot, σ = state j pivot ∧ SelectorGoodBinaryFirst bit rows j pivot
  apply Meets.of_body he
  unfold selectorGoodBinaryPivotBody selectorGoodBinaryPivotTime
  light_set (rows : ℤ)
  refine Ends.next (45*rows+10)
    (Ends.for inv rows 35 ?_ ?_ ?_ ?_ hRows ?_) ?_
  · refine ⟨rows,?_,Or.inl ⟨rfl,by simp⟩⟩
    congr 1
    funext i
    by_cases h4 : i = 4 <;> by_cases h5 : i = 5 <;>
      simp_all [frame,Function.update_of_ne]
    exact congrFun (frame_append_zeros [↑base,↑stride,↑rows,0,↑rows] 1).symm i
  · rintro j _ hj _ ⟨pivot,rfl,hInv⟩
    have hPivotFit : (pivot : ℤ) ≤ lim.word :=
      (Nat.cast_le.mpr (hInv.elim (fun h => h.1.le) (fun h => h.1.le.trans hj.le))).trans hRows
    have hProd : j*stride+stride ≤ rows*stride := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ hj
    have hAddr : ((base : ℤ)+(j : ℤ)*stride).toNat = base+j*stride := by omega
    have hRead' : μ ((base : ℤ)+(j : ℤ)*stride).toNat = selectorGoodBinaryWord (bit j) := by
      rw [hAddr]
      exact hRead j hj
    have hRead0 := hRead j hj
    have hw : |selectorGoodBinaryWord (bit j)| ≤ lim.word := by
      cases bit j <;> simp [selectorGoodBinaryWord] <;> omega
    have hw' := abs_le.mp hw
    refine Ends.iteLast ?_ ?_ (by light_side [state]) (by light_time)
    · intro hEq
      have hEq' : pivot = rows := by simpa [Cond.Holds,Expr.val,frame,state] using hEq
      subst pivot
      have hNo : ∀ i < j, bit i = false := by
        rcases hInv with h | h
        · exact h.2
        · omega
      refine Ends.iteLast ?_ ?_ (by light_side [state,hRead',hAddr]) (by light_time)
      · intro hBit
        have hBit' : bit j = true := by
          cases he : bit j <;> simp [Cond.Holds,Expr.val,Op.eval,frame,state,hRead0,hAddr,selectorGoodBinaryWord,he] at hBit ⊢
        refine Ends.setTo (j : ℤ) ?_ (by light_side [state]) (by light_time)
        exact ⟨by rfl,j,by simp [state,setLocal,update_frame_setLocal,Nat.cast_succ],Or.inr ⟨by omega,hBit',hNo⟩⟩
      · intro hBit
        have hBit' : bit j = false := by
          cases he : bit j <;> simp [Cond.Holds,Expr.val,Op.eval,frame,state,hRead0,hAddr,selectorGoodBinaryWord,he] at hBit ⊢
        refine Ends.skip ⟨by rfl,rows,by simp [state,setLocal,update_frame_setLocal,Nat.cast_succ],Or.inl ⟨rfl,?_⟩⟩
        intro i hi
        by_cases hij : i = j
        · exact hij.symm ▸ hBit'
        · exact hNo i (by omega)
    · intro hNe
      have hNe' : pivot ≠ rows := by simpa [Cond.Holds,Expr.val,frame,state] using hNe
      rcases hInv with h | h
      · exact (hNe' h.1).elim
      · exact Ends.skip ⟨by rfl,pivot,by simp [state,setLocal,update_frame_setLocal,Nat.cast_succ],
          Or.inr ⟨by omega,h.2⟩⟩
  · rintro _ _ ⟨pivot,rfl,h⟩
    have hp : (pivot : ℤ) ≤ lim.word :=
      (Nat.cast_le.mpr (h.elim (fun h => h.1.le) (fun h => h.1.le))).trans hRows
    exact Ends.setTo (pivot : ℤ) ⟨pivot,rfl,rfl,h⟩ (by light_side [state]) (by light_time)
  · rintro _ _ _ _ ⟨pivot,rfl,_⟩
    light_side [state]
  · light_time
  · light_time


/-- Exact row-major representation of a square binary restriction. -/
def SelectorGoodBinaryMatrixLoaded {n : ℕ} (μ : ℕ → ℤ) (base : ℕ)
    (A : Matrix (Fin n) (Fin n) (ZMod 2)) : Prop :=
  ∀ i j : Fin n, μ (base+i.val*n+j.val) = ((A i j).val : ℤ)

private theorem selectorGoodBinaryWord_zmod (x : ZMod 2) :
    selectorGoodBinaryWord (decide (x ≠ 0)) = (x.val : ℤ) := by decide +revert

private theorem selectorGoodBinaryWord_add (x y : ZMod 2) :
    selectorGoodBinaryWord (xor (decide (x ≠ 0)) (decide (y ≠ 0))) =
      ((x+y).val : ℤ) := by decide +revert

set_option maxHeartbeats 1000000 in
/-- The native XOR implements the elementary row update and retains
the determinant of the loaded restriction. -/
theorem selectorGoodBinaryMatrixRowAdd_meets
    {lim : Limits} {P : Program} {d entry base n : ℕ} {μ : ℕ → ℤ}
    (A : Matrix (Fin n) (Fin n) (ZMod 2)) (row pivot : Fin n) (hne : row ≠ pivot)
    (he : P[entry]? = some selectorGoodBinaryRowAddBody)
    (hRoom : base+n*n ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hLoad : SelectorGoodBinaryMatrixLoaded μ base A) :
    Meets lim P entry d [((base+row.val*n : ℕ) : ℤ),((base+pivot.val*n : ℕ) : ℤ),n] μ
      (selectorGoodBinaryRowAddTime n) (fun ret out =>
        ret = 0 ∧ SelectorGoodBinaryMatrixLoaded out base (A.updateRow row (A row+A pivot)) ∧
        (A.updateRow row (A row+A pivot)).det = A.det ∧
        SameOutside μ out (base+row.val*n) n) := by
  let a (j : ℕ) : Bool := if hj : j < n then decide (A row ⟨j,hj⟩ ≠ 0) else false
  let b (j : ℕ) : Bool := if hj : j < n then decide (A pivot ⟨j,hj⟩ ≠ 0) else false
  have hEnd (r : Fin n) : base+r.val*n+n ≤ lim.space := by
    have hr := Nat.mul_le_mul_right n r.isLt
    rw [Nat.succ_mul] at hr
    omega
  have hApart (r s : Fin n) (h : r ≠ s) : Apart (base+r.val*n) n (base+s.val*n) n := by
    unfold Apart
    rcases lt_or_gt_of_ne (show r.val ≠ s.val from fun he => h (Fin.ext he)) with hlt | hgt
    · left
      have hp := Nat.mul_le_mul_right n hlt
      rw [Nat.succ_mul] at hp
      omega
    · right
      have hp := Nat.mul_le_mul_right n hgt
      rw [Nat.succ_mul] at hp
      omega
  have hA (j : ℕ) (hj : j < n) :
      μ (base+row.val*n+j) = selectorGoodBinaryWord (a j) := by
    rw [show a j = decide (A row ⟨j,hj⟩ ≠ 0) by simp [a,hj],selectorGoodBinaryWord_zmod]
    exact hLoad row ⟨j,hj⟩
  have hB (j : ℕ) (hj : j < n) :
      μ (base+pivot.val*n+j) = selectorGoodBinaryWord (b j) := by
    rw [show b j = decide (A pivot ⟨j,hj⟩ ≠ 0) by simp [b,hj],selectorGoodBinaryWord_zmod]
    exact hLoad pivot ⟨j,hj⟩
  refine (selectorGoodBinaryRowAdd_meets a b he (hEnd row) (hEnd pivot) (hApart row pivot hne)
    hSpace hOne hA hB).mono le_rfl ?_
  rintro ret out ⟨hRet,hRow,hFrame⟩
  refine ⟨hRet,?_,Matrix.det_updateRow_add_self A hne,hFrame⟩
  intro i j
  by_cases hi : i = row
  · subst i
    rw [Matrix.updateRow_self]
    have hValue := hRow j.val j.isLt
    change out (base+row.val*n+j.val) = selectorGoodBinaryWord (xor (a j.val) (b j.val)) at hValue
    unfold a b at hValue
    rw [dif_pos j.isLt,dif_pos j.isLt] at hValue
    exact hValue.trans (selectorGoodBinaryWord_add (A row j) (A pivot j))
  · have hout := hFrame (base+i.val*n+j.val) (by
      have h := hApart row i (fun h => hi h.symm)
      unfold Apart at h
      unfold Outside
      have hj := j.isLt
      omega)
    simpa [Matrix.updateRow_ne hi] using hout.trans (hLoad i j)

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Exchange two rows through a temporary row. All three transfers use
the existing disjoint native copy. -/
def selectorGoodBinarySwapBody (pCopy : ℕ) : Stmt :=
  .call pCopy [v 0,v 2,v 3] 4 ;;
  .call pCopy [v 1,v 0,v 3] 4 ;;
  .call pCopy [v 2,v 1,v 3] 4 ;;
  .set 0 (k 0)

def selectorGoodBinarySwapTime (width : ℕ) : ℕ := 3*copyTime width+70

theorem selectorGoodBinarySwap_meets
    {lim : Limits} {P : Program} {d entry pCopy left right scratch width : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some (selectorGoodBinarySwapBody pCopy))
    (hc : P[pCopy]? = some copyBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hL : left+width ≤ lim.space) (hR : right+width ≤ lim.space) (hS : scratch+width ≤ lim.space)
    (hLR : Apart left width right width) (hLS : Apart left width scratch width)
    (hRS : Apart right width scratch width) :
    Meets lim P entry d [left,right,scratch,width] μ (selectorGoodBinarySwapTime width)
      (fun ret out => ret = 0 ∧
        (∀ i < width, out (left+i) = μ (right+i)) ∧
        (∀ i < width, out (right+i) = μ (left+i)) ∧
        ∀ z, Outside left width z → Outside right width z → Outside scratch width z → out z = μ z) := by
  apply Meets.of_body he
  unfold selectorGoodBinarySwapBody selectorGoodBinarySwapTime
  have hLW : (left : ℤ) ≤ lim.word := by omega
  have hRW : (right : ℤ) ≤ lim.word := by omega
  have hSW : (scratch : ℤ) ≤ lim.word := by omega
  have hWW : (width : ℤ) ≤ lim.word := by omega
  refine Ends.callToThen (copy_meets (d := d+1) hc hSpace hL hS hLS) ?_
    (by light_side) hDepth (by light_time)
  intro _ mid hFirst
  refine Ends.callToThen (copy_meets (d := d+1) hc hSpace hR hL hLR.symm) ?_
    (by light_side) hDepth (by light_time)
  intro _ mid' hSecond
  refine Ends.callToThen (copy_meets (d := d+1) hc hSpace hS hR hRS.symm) ?_
    (by light_side) hDepth (by light_time)
  intro _ out hThird
  refine Ends.setTo 0 ⟨rfl,?_,?_,?_⟩ (by light_side) (by light_time)
  · intro i hi
    exact (hThird.2 _ (by unfold Apart Outside at *; omega)).trans
      ((hSecond.1 i hi).trans (hFirst.2 _ (by unfold Apart Outside at *; omega)))
  · intro i hi
    exact (hThird.1 i hi).trans ((hSecond.2 _ (by unfold Apart Outside at *; omega)).trans (hFirst.1 i hi))
  · intro z h1 h2 h3
    exact (hThird.2 z h2).trans ((hSecond.2 z h1).trans (hFirst.2 z h3))

/-- A row transposition leaves a binary determinant invariant because
the transposition sign is one in GF(2). -/
theorem selectorGoodBinarySwap_det {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)) (i j : Fin n) :
    (A.submatrix (Equiv.swap i j) id).det = A.det := by
  by_cases h : i = j
  · subst j
    simp
  · rw [Matrix.det_permute,Equiv.Perm.sign_swap h]
    have hNeg : (-1 : ZMod 2) = 1 := by decide
    simpa only [Int.cast_neg, Int.cast_one, Units.val_neg, Units.val_one, one_mul] using congrArg (· * A.det) hNeg

/-- A failed pivot implies singularity when every earlier pivot column
has been reduced to its standard basis vector. -/
theorem selectorGoodBinaryPivot_missing_det_zero {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (ZMod 2)) (p : Fin n)
    (hEarlier : ∀ c : Fin n, c < p → ∀ i : Fin n, A i c = if i = c then 1 else 0)
    (hMissing : ∀ i : Fin n, p ≤ i → A i p = 0) : A.det = 0 := by
  let w (c : Fin n) : ZMod 2 := if c = p then 1 else if c < p then -A c p else 0
  have hNonzero : w ≠ 0 := by
    intro h
    have he := congrFun h p
    simp [w] at he
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨w,hNonzero,?_⟩
  ext i
  have hTerm (c : Fin n) : A i c*w c =
      (if c = p then A i p else 0) - (if c = i ∧ i < p then A i p else 0) := by
    by_cases hcp : c = p
    · subst c
      by_cases hip : p = i
      · subst i
        simp [w]
      · simp [w,hip]
    · by_cases hc : c < p
      · rw [hEarlier c hc i]
        by_cases hci : c = i
        · subst c
          simp [w,hcp,hc]
        · simp [w,hcp,hc,hci,Ne.symm hci]
      · have hNot : ¬ (c = i ∧ i < p) := fun ⟨hci,hi⟩ => hc (hci.symm ▸ hi)
        simp [w,hcp,hc,hNot]
  change (∑ c, A i c*w c) = 0
  simp only [hTerm,Finset.sum_sub_distrib]
  by_cases hi : i < p
  · simp [hi]
  · simp [hi,hMissing i (le_of_not_gt hi)]


/-- Link the native swap to an exact row permutation of a loaded binary
restriction and expose the determinant invariant. -/
theorem selectorGoodBinaryMatrixSwap_meets
    {lim : Limits} {P : Program} {d entry pCopy base scratch n : ℕ} {μ : ℕ → ℤ}
    (A : Matrix (Fin n) (Fin n) (ZMod 2)) (i j : Fin n) (hne : i ≠ j)
    (he : P[entry]? = some (selectorGoodBinarySwapBody pCopy))
    (hc : P[pCopy]? = some copyBody) (hDepth : d < lim.depth)
    (hRoom : base+n*n ≤ lim.space) (hScratch : scratch+n ≤ lim.space)
    (hApart : Apart base (n*n) scratch n)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hLoad : SelectorGoodBinaryMatrixLoaded μ base A) :
    Meets lim P entry d [((base+i.val*n : ℕ) : ℤ),((base+j.val*n : ℕ) : ℤ),scratch,n] μ
      (selectorGoodBinarySwapTime n) (fun ret out =>
        ret = 0 ∧ SelectorGoodBinaryMatrixLoaded out base (A.submatrix (Equiv.swap i j) id) ∧
        (A.submatrix (Equiv.swap i j) id).det = A.det ∧
        ∀ z, Outside base (n*n) z → Outside scratch n z → out z = μ z) := by
  have hRowEnd (r : Fin n) : r.val*n+n ≤ n*n := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ r.isLt
  have hDisj (r s : Fin n) (h : r ≠ s) : Apart (base+r.val*n) n (base+s.val*n) n := by
    unfold Apart
    rcases lt_or_gt_of_ne (show r.val ≠ s.val from fun he => h (Fin.ext he)) with hlt | hgt
    · left
      have hp := Nat.mul_le_mul_right n hlt
      rw [Nat.succ_mul] at hp
      omega
    · right
      have hp := Nat.mul_le_mul_right n hgt
      rw [Nat.succ_mul] at hp
      omega
  have hRowScratch (r : Fin n) : Apart (base+r.val*n) n scratch n := by
    have hEnd := hRowEnd r
    unfold Apart at hApart ⊢
    omega
  have hLE := hRowEnd i
  have hRE := hRowEnd j
  refine (selectorGoodBinarySwap_meets he hc hDepth hSpace (by omega) (by omega) hScratch
    (hDisj i j hne) (hRowScratch i) (hRowScratch j)).mono le_rfl ?_
  rintro _ out ⟨hRet,hL,hR,hFrame⟩
  refine ⟨hRet,?_,selectorGoodBinarySwap_det A i j,?_⟩
  · intro r c
    by_cases hri : r = i
    · subst r
      simpa [Matrix.submatrix_apply] using (hL c.val c.isLt).trans (hLoad j c)
    · by_cases hrj : r = j
      · subst r
        simpa [Matrix.submatrix_apply] using (hR c.val c.isLt).trans (hLoad i c)
      · have hLeft := hDisj r i hri
        have hRight := hDisj r j hrj
        have hEnd := hRowEnd r
        have hc' := c.isLt
        have hKeep := hFrame (base+r.val*n+c.val) (by unfold Apart Outside at *; omega)
          (by unfold Apart Outside at *; omega) (by unfold Apart Outside at *; omega)
        simpa [Matrix.submatrix_apply, Equiv.swap_apply_of_ne_of_ne hri hrj] using
          hKeep.trans (hLoad r c)
  · intro z hz hs
    exact hFrame z (by unfold Outside at *; omega) (by unfold Outside at *; omega) hs

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Clear the pivot column in every other row, using its current bit
to decide whether to apply the verified native row addition. -/
def selectorGoodBinaryEliminateBody (pAdd : ℕ) : Stmt :=
  .for 3 (v 1)
    (.ite (v 3 =' v 2) .skip
      (.ite (M (v 0 +' v 3 *' v 1 +' v 2) =' k 1)
        (.call pAdd [v 0 +' v 3 *' v 1,v 0 +' v 2 *' v 1,v 1] 4) .skip)) ;;
  .set 0 (k 0)

def selectorGoodBinaryEliminateTime (n : ℕ) : ℕ :=
  n*(selectorGoodBinaryRowAddTime n+65)+25

def selectorGoodBinaryEliminatePrefix {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (ZMod 2)) (p : Fin n) (seen : ℕ) :
    Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.of fun i j => if i.val < seen ∧ i ≠ p ∧ A i p = 1 then A i j+A p j else A i j

private theorem eliminatePrefix_step {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (ZMod 2)) (p i : Fin n) :
    selectorGoodBinaryEliminatePrefix A p (i.val+1) =
      if i ≠ p ∧ A i p = 1 then
        (selectorGoodBinaryEliminatePrefix A p i.val).updateRow i (A i+A p)
      else selectorGoodBinaryEliminatePrefix A p i.val := by
  ext r c
  by_cases hr : r = i
  · subst r
    by_cases hi : i ≠ p ∧ A i p = 1 <;>
      simp [selectorGoodBinaryEliminatePrefix,hi]
  · have hLt : r ≤ i ↔ r < i := ⟨fun h => lt_of_le_of_ne h hr,le_of_lt⟩
    by_cases hi : i ≠ p ∧ A i p = 1 <;>
      simp [selectorGoodBinaryEliminatePrefix,hi,hLt,Matrix.updateRow_ne hr]

private theorem eliminatePrefix_pivot {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2))
    (p : Fin n) (seen : ℕ) : selectorGoodBinaryEliminatePrefix A p seen p = A p := by
  funext j
  simp [selectorGoodBinaryEliminatePrefix]

private theorem eliminatePrefix_nextRow {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2))
    (p i : Fin n) : selectorGoodBinaryEliminatePrefix A p i.val i = A i := by
  funext j
  simp [selectorGoodBinaryEliminatePrefix]

set_option maxHeartbeats 1700000 in
theorem selectorGoodBinaryEliminate_meets
    {lim : Limits} {P : Program} {d entry pAdd base n : ℕ} {μ : ℕ → ℤ}
    (A : Matrix (Fin n) (Fin n) (ZMod 2)) (p : Fin n)
    (he : P[entry]? = some (selectorGoodBinaryEliminateBody pAdd))
    (ha : P[pAdd]? = some selectorGoodBinaryRowAddBody)
    (hDepth : d < lim.depth) (hRoom : base+n*n ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hLoad : SelectorGoodBinaryMatrixLoaded μ base A) :
    Meets lim P entry d [base,n,p.val] μ (selectorGoodBinaryEliminateTime n)
      (fun ret out => ret = 0 ∧ SelectorGoodBinaryMatrixLoaded out base (selectorGoodBinaryEliminatePrefix A p n) ∧
        (selectorGoodBinaryEliminatePrefix A p n).det = A.det ∧ SameOutside μ out base (n*n)) := by
  let B := selectorGoodBinaryEliminatePrefix A p
  let inv (seen : ℕ) (mem : ℕ → ℤ) :=
    SelectorGoodBinaryMatrixLoaded mem base (B seen) ∧ (B seen).det = A.det ∧ SameOutside μ mem base (n*n)
  have hBase : (base : ℤ) ≤ lim.word := by omega
  have hNsp : n ≤ lim.space := (Nat.le_mul_of_pos_right n p.isLt.pos).trans (by omega)
  have hN : (n : ℤ) ≤ lim.word := by omega
  have hP : (p.val : ℤ) ≤ lim.word := by have := p.isLt; omega
  apply Meets.of_body he
  unfold selectorGoodBinaryEliminateBody selectorGoodBinaryEliminateTime
  refine Ends.next (n*(selectorGoodBinaryRowAddTime n+65)+15)
    (Ends.forScratch [4] inv n (selectorGoodBinaryRowAddTime n+55)
      ?_ ?_ ?_ ?_ (by simp) (by simp) hN ?_) ?_
  · have hZero : B 0 = A := by ext i j; simp [B,selectorGoodBinaryEliminatePrefix]
    exact ⟨hZero.symm ▸ hLoad,by rw [hZero],fun _ _ => rfl⟩
  · intro j loc mem hj hInv
    let i : Fin n := ⟨j,hj⟩
    have hI : i.val = j := rfl
    have hRowEnd : j*n+n ≤ n*n := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
    have hPivEnd : p.val*n+n ≤ n*n := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ p.isLt
    have hAddr : ((base : ℤ)+(j : ℤ)*n+p.val).toNat = base+j*n+p.val := by omega
    have hRead : mem (base+j*n+p.val) = ((A i p).val : ℤ) := by
      have h := hInv.1 i p
      change mem (base+j*n+p.val) = _ at h
      have hRow : (B j) i = A i := eliminatePrefix_nextRow A p i
      rwa [hRow] at h
    have hBit (x : ZMod 2) : (x.val : ℤ) = 1 ↔ x = 1 := by decide +revert
    have hWord (x : ZMod 2) : (x.val : ℤ) ≤ lim.word := by have h := x.val_lt; omega
    have hSkip (hNo : ¬ (i ≠ p ∧ A i p = 1)) : inv (j+1) mem := by
      have hEq := eliminatePrefix_step A p i
      rw [if_neg hNo] at hEq
      change B (j+1) = B j at hEq
      unfold inv at hInv ⊢
      rwa [hEq]
    refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
    · intro hSame
      have hEq : i = p := by
        apply Fin.ext
        have hZ : (j : ℤ) = p.val := by
          simpa [Cond.Holds,Expr.val,frame,frame_setLocal,frame_refreshLocals,Function.update_of_ne] using hSame
        exact_mod_cast hZ
      exact Ends.skip (hSkip (fun h => h.1 hEq))
    · intro hNotSame
      have hNe : i ≠ p := by
        intro hEq
        have hEq' : j = p.val := congrArg Fin.val hEq
        apply hNotSame
        simp [Cond.Holds,Expr.val,frame,hEq']
      have hWord' := hWord (A i p)
      refine Ends.iteLast ?_ ?_ (by light_side [hAddr,hRead]) (by light_time)
      · intro hVal
        have hZ : ((A i p).val : ℤ) = 1 := by
          simpa [Cond.Holds,Expr.val,Op.eval,frame,frame_setLocal,frame_refreshLocals,Function.update_of_ne,hAddr,hRead]
            using hVal
        have hStep := eliminatePrefix_step A p i
        rw [if_pos ⟨hNe,(hBit _).mp hZ⟩] at hStep
        change B (j+1) = (B j).updateRow i (A i+A p) at hStep
        have hAdd := selectorGoodBinaryMatrixRowAdd_meets (d := d+1) (B j) i p hNe ha hRoom hSpace hOne hInv.1
        refine Ends.callTo hAdd ?_ (by light_side [hI,Nat.cast_add,Nat.cast_mul]) hDepth (by light_time)
        intro _ out hp
        have hRow : (B j) i = A i := eliminatePrefix_nextRow A p i
        have hPivot : (B j) p = A p := eliminatePrefix_pivot A p j
        rw [← hRow,← hPivot] at hStep
        unfold inv
        rw [hStep]
        refine ⟨hp.2.1,hp.2.2.1.trans hInv.2.1,fun z hz => ?_⟩
        have hOut : Outside (base+j*n) n z := by unfold Outside at *; omega
        exact (hp.2.2.2 z hOut).trans (hInv.2.2 z hz)
      · intro hVal
        have hZ : ((A i p).val : ℤ) ≠ 1 := by
          simpa [Cond.Holds,Expr.val,Op.eval,frame,frame_setLocal,frame_refreshLocals,Function.update_of_ne,hAddr,hRead]
            using hVal
        exact Ends.skip (hSkip (fun h => hZ ((hBit _).mpr h.2)))
  · intro loc mem h
    exact Ends.setTo 0 ⟨rfl,h.1,h.2⟩ (by light_side) (by light_time)
  · intros
    light_side
  · light_time
  · light_time


/-- With a selected unit pivot, the completed forward scan makes the
pivot column the corresponding standard basis vector. -/
theorem selectorGoodBinaryEliminate_column {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (ZMod 2)) (p : Fin n) (hp : A p p = 1) :
    ∀ i : Fin n, selectorGoodBinaryEliminatePrefix A p n i p = if i = p then 1 else 0 := by
  intro i
  by_cases hEq : i = p
  · subst i
    simp [selectorGoodBinaryEliminatePrefix,hp]
  · have hZero (x : ZMod 2) : x ≠ 1 → x = 0 := by decide +revert
    by_cases hOne : A i p = 1
    · simp [selectorGoodBinaryEliminatePrefix,i.isLt,hEq,hOne,hp,show (1+1 : ZMod 2) = 0 by decide]
    · simp [selectorGoodBinaryEliminatePrefix,i.isLt,hEq,hOne,hZero _ hOne]

/-- Clearing the current pivot column preserves previously reduced
columns, since the pivot row is zero in all of them. -/
theorem selectorGoodBinaryEliminate_earlier {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (ZMod 2)) (p c : Fin n) (hc : c ≠ p)
    (hBasis : ∀ i, A i c = if i = c then 1 else 0) :
    ∀ i, selectorGoodBinaryEliminatePrefix A p n i c = if i = c then 1 else 0 := by
  intro i
  have h0 : A p c = 0 := by simp [hBasis,Ne.symm hc]
  simp [selectorGoodBinaryEliminatePrefix,h0,hBasis]

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- An equal pair of row addresses requires no exchange. -/
def selectorGoodBinaryMaybeSwapBody (pSwap : ℕ) : Stmt :=
  .ite (v 0 =' v 1) (.set 0 (k 0)) (.call pSwap [v 0,v 1,v 2,v 3] 0)

private theorem maybeSwap_meets
    {lim : Limits} {P : Program} {d entry pSwap pCopy base scratch n : ℕ} {μ : ℕ → ℤ}
    (A : Matrix (Fin n) (Fin n) (ZMod 2)) (i j : Fin n)
    (he : P[entry]? = some (selectorGoodBinaryMaybeSwapBody pSwap))
    (hSwap : P[pSwap]? = some (selectorGoodBinarySwapBody pCopy))
    (hc : P[pCopy]? = some copyBody) (hDepth : d+1 < lim.depth)
    (hRoom : base+n*n ≤ lim.space) (hScratch : scratch+n ≤ lim.space)
    (hApart : Apart base (n*n) scratch n)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hLoad : SelectorGoodBinaryMatrixLoaded μ base A) :
    Meets lim P entry d [((base+i.val*n : ℕ) : ℤ),((base+j.val*n : ℕ) : ℤ),scratch,n] μ
      (selectorGoodBinarySwapTime n+30) (fun ret out =>
        ret = 0 ∧ SelectorGoodBinaryMatrixLoaded out base (A.submatrix (Equiv.swap i j) id) ∧
        (A.submatrix (Equiv.swap i j) id).det = A.det ∧
        ∀ z, Outside base (n*n) z → Outside scratch n z → out z = μ z) := by
  have hN : 0 < n := i.isLt.pos
  have hEnd (r : Fin n) : r.val*n+n ≤ n*n := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ r.isLt
  have hi := hEnd i
  have hj := hEnd j
  have hWords : (base+i.val*n : ℕ) ≤ lim.space ∧
      (base+j.val*n : ℕ) ≤ lim.space ∧ scratch ≤ lim.space ∧ n ≤ lim.space := by
    have hNN := Nat.le_mul_of_pos_right n hN
    omega
  have hiW : ((base+i.val*n : ℕ) : ℤ) ≤ lim.word := by omega
  have hjW : ((base+j.val*n : ℕ) : ℤ) ≤ lim.word := by omega
  have hsW : (scratch : ℤ) ≤ lim.word := by omega
  have hnW : (n : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorGoodBinaryMaybeSwapBody
  have hDistinct : (base+i.val*n : ℤ) = (base+j.val*n : ℤ) ↔ i = j := by
    constructor
    · intro h
      apply Fin.ext
      have hNat : base+i.val*n = base+j.val*n := by exact_mod_cast h
      exact (Nat.mul_right_cancel_iff hN).mp (Nat.add_left_cancel hNat)
    · rintro rfl
      rfl
  refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
  · intro hEq
    have h := hDistinct.mp (by simpa [Cond.Holds,Expr.val,frame,Nat.cast_add,Nat.cast_mul] using hEq)
    subst j
    exact Ends.setTo 0 ⟨rfl,by simpa using hLoad,selectorGoodBinarySwap_det A i i,fun _ _ _ => rfl⟩
      (by light_side) (by light_time)
  · intro hNe
    have h : i ≠ j := fun hEq => hNe (by
      simpa [Cond.Holds,Expr.val,frame,Nat.cast_add,Nat.cast_mul] using hDistinct.mpr hEq)
    refine Ends.callTo (selectorGoodBinaryMatrixSwap_meets (d := d+1) A i j h hSwap hc
      (by omega) hRoom hScratch hApart hSpace hLoad) (fun _ _ h => h)
      (by light_side) (by omega) (by light_time)

/-- Try one Gauss–Jordan pivot. The pivot scan reads only the tail rows.
On a hit the selected row is swapped into place, then the column is
cleared in all other rows. -/
def selectorGoodBinaryStageBody (pFind pSwap pEliminate : ℕ) : Stmt :=
  .call pFind [v 0 +' v 3 *' v 1 +' v 3,v 1,v 1 -' v 3] 4 ;;
  .ite (v 4 =' (v 1 -' v 3)) (.set 0 (k 0))
    (.call pSwap [v 0 +' v 3 *' v 1,v 0 +' (v 3 +' v 4) *' v 1,v 2,v 1] 5 ;;
      .call pEliminate [v 0,v 1,v 3] 5 ;;
      .set 0 (k 1))

def selectorGoodBinaryStageTime (n : ℕ) : ℕ :=
  selectorGoodBinaryPivotTime n+selectorGoodBinarySwapTime n+selectorGoodBinaryEliminateTime n+200

def SelectorGoodBinaryReduced {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)) (first : ℕ) : Prop :=
  ∀ c : Fin n, c.val < first → ∀ i : Fin n, A i c = if i = c then 1 else 0

private theorem swap_reduced {n : ℕ} {A : Matrix (Fin n) (Fin n) (ZMod 2)} {p q : Fin n}
    (h : SelectorGoodBinaryReduced A p.val) (hpq : p ≤ q) :
    SelectorGoodBinaryReduced (A.submatrix (Equiv.swap p q) id) p.val := by
  intro c hc r
  have hcp : c ≠ p := fun he => by subst c; omega
  have hcq : c ≠ q := fun he => by
    subst c
    exact (not_lt_of_ge hpq) hc
  change A (Equiv.swap p q r) c = _
  rw [h c hc]
  have hFix : Equiv.swap p q c = c := Equiv.swap_apply_of_ne_of_ne hcp hcq
  have hCond : Equiv.swap p q r = c ↔ r = c := by
    exact ⟨fun h => (Equiv.swap p q).injective (h.trans hFix.symm),fun h => h ▸ hFix⟩
  simp [hCond]

set_option maxHeartbeats 1800000 in
theorem selectorGoodBinaryStage_structural_meets
    {lim : Limits} {P : Program} {d entry pFind pChooseSwap pSwap pCopy pEliminate pAdd
      base scratch n : ℕ} {μ : ℕ → ℤ}
    (A : Matrix (Fin n) (Fin n) (ZMod 2)) (p : Fin n)
    (he : P[entry]? = some (selectorGoodBinaryStageBody pFind pChooseSwap pEliminate))
    (hFind : P[pFind]? = some selectorGoodBinaryPivotBody)
    (hChooseSwap : P[pChooseSwap]? = some (selectorGoodBinaryMaybeSwapBody pSwap))
    (hSwap : P[pSwap]? = some (selectorGoodBinarySwapBody pCopy))
    (hCopy : P[pCopy]? = some copyBody)
    (hEliminate : P[pEliminate]? = some (selectorGoodBinaryEliminateBody pAdd))
    (hAdd : P[pAdd]? = some selectorGoodBinaryRowAddBody)
    (hDepth : d+2 < lim.depth) (hRoom : base+n*n+n ≤ lim.space)
    (hScratch : scratch+n ≤ lim.space) (hApart : Apart base (n*n) scratch n)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hLoad : SelectorGoodBinaryMatrixLoaded μ base A) (hReduced : SelectorGoodBinaryReduced A p.val) :
    Meets lim P entry d [base,n,scratch,p.val] μ (selectorGoodBinaryStageTime n) (fun ret out =>
      (ret = 0 ∧ A.det = 0 ∧ out = μ ∧ ∀ i : Fin n, p.val ≤ i.val → A i p = 0) ∨
      (ret = 1 ∧ ∃ B : Matrix (Fin n) (Fin n) (ZMod 2), SelectorGoodBinaryMatrixLoaded out base B ∧ B.det = A.det ∧
        SelectorGoodBinaryReduced B (p.val+1) ∧
        (∀ z, Outside base (n*n) z → Outside scratch n z → out z = μ z) ∧
        ∃ q : Fin n, B = selectorGoodBinaryEliminatePrefix (A.submatrix (Equiv.swap p q) id) p n)) := by
  let bit (i : ℕ) : Bool := if hi : p.val+i < n then decide (A ⟨p.val+i,hi⟩ p = 1) else false
  have hBin (x : ZMod 2) : selectorGoodBinaryWord (decide (x = 1)) = (x.val : ℤ) := by decide +revert
  have hZero (x : ZMod 2) : x ≠ 1 → x = 0 := by decide +revert
  have hN : 0 < n := p.isLt.pos
  have hLow : p.val < n := p.isLt
  have hSub : (n : ℤ)-p.val = ((n-p.val : ℕ) : ℤ) := by omega
  have hStart : p.val*n + (n-p.val)*n = n*n := by rw [← Nat.add_mul,Nat.add_sub_of_le hLow.le]
  have hSize : ∀ r < n, r*n+n ≤ n*n := by
    intro r hr
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hr
  have hw (v : ℕ) (hv : v ≤ lim.space) : (v : ℤ) ≤ lim.word := by omega
  have hb := hw base (by omega)
  have hn := hw n (by omega)
  have hs := hw scratch (by omega)
  have hp := hw p.val (by omega)
  have hRow := hSize p.val p.isLt
  have hProd := hw (p.val*n) (by omega)
  have hRead : ∀ j < n-p.val, μ (base+p.val*n+p.val+j*n) = selectorGoodBinaryWord (bit j) := by
    intro j hj
    have hValid : p.val+j < n := by omega
    rw [show base+p.val*n+p.val+j*n = base+(p.val+j)*n+p.val by ring]
    simpa only [bit,dif_pos hValid,hBin] using hLoad ⟨p.val+j,hValid⟩ p
  have hFindRun := selectorGoodBinaryPivot_meets (d := d+1) bit hFind
    (base := base+p.val*n+p.val) (stride := n) (rows := n-p.val)
    (by omega) hN hSpace hOne hn hRead
  have hTime : selectorGoodBinaryPivotTime (n-p.val) ≤ selectorGoodBinaryPivotTime n := by
    unfold selectorGoodBinaryPivotTime
    omega
  rw [← hSub] at hFindRun
  apply Meets.of_body he
  unfold selectorGoodBinaryStageBody selectorGoodBinaryStageTime
  refine Ends.callToThen hFindRun ?_ (by light_side [Nat.cast_add,Nat.cast_mul]) (by omega) ?_
  · intro _ mid hPost
    obtain ⟨offset,rfl,rfl,hPivot⟩ := hPost
    have ho : offset ≤ n-p.val := hPivot.elim (fun h => h.1.le) (fun h => h.1.le)
    have hoW := hw offset (by omega)
    refine Ends.iteLast ?_ ?_ (by light_side) ?_
    · intro hNo
      have hNone : offset = n-p.val := by
        change (offset : ℤ) = (n : ℤ)-p.val at hNo
        rw [hSub] at hNo
        exact_mod_cast hNo
      have hBits : ∀ j < n-p.val, bit j = false := by
        rcases hPivot with h | h
        · exact h.2
        · omega
      have hColumn : ∀ r : Fin n, p.val ≤ r.val → A r p = 0 := by
        intro r hr
        have hRank : p.val+(r.val-p.val) = r.val := Nat.add_sub_of_le hr
        have hGood := hBits (r.val-p.val) (by omega)
        have hValid : p.val+(r.val-p.val) < n := by omega
        have hFin : (⟨p.val+(r.val-p.val),hValid⟩ : Fin n) = r := Fin.ext hRank
        apply hZero
        simpa [bit,hValid,hFin] using hGood
      have hDet := selectorGoodBinaryPivot_missing_det_zero A p hReduced hColumn
      exact Ends.setTo 0 (Or.inl ⟨rfl,hDet,rfl,hColumn⟩) (by light_side) (by light_time)
    · intro hYes
      have hSome : offset ≠ n-p.val := by
        change (offset : ℤ) ≠ (n : ℤ)-p.val at hYes
        rw [hSub] at hYes
        exact_mod_cast hYes
      obtain ⟨hOff,hGood,_⟩ : offset < n-p.val ∧ bit offset = true ∧ (∀ j < offset, bit j = false) :=
        hPivot.elim (fun h => (hSome h.1).elim) id
      have hValid : p.val+offset < n := by omega
      let q : Fin n := ⟨p.val+offset,hValid⟩
      let B := A.submatrix (Equiv.swap p q) id
      have hQ : A q p = 1 := by simpa [bit,hValid,q] using hGood
      have hBP : B p p = 1 := by simp [B,hQ]
      have hKeep := swap_reduced (q := q) hReduced (by show p.val ≤ p.val+offset; omega)
      have hRowQ := hSize (p.val+offset) hValid
      have hIndexWord := hw (p.val+offset) (by omega)
      have hMulWord := hw ((p.val+offset)*n) (by omega)
      have hMulWordZ : ((p.val : ℤ)+offset)*n ≤ lim.word := by exact_mod_cast hMulWord
      have hMulNonneg : 0 ≤ ((p.val : ℤ)+offset)*n := by positivity
      have hAddressWord : (base : ℤ)+((p.val : ℤ)+offset)*n ≤ lim.word := by
        exact_mod_cast hw (base+(p.val+offset)*n) (by omega)
      have hSwapRun := maybeSwap_meets (d := d+1) A p q hChooseSwap hSwap hCopy (by omega)
        (hRoom := by omega) hScratch hApart hSpace hLoad
      refine Ends.callToThen hSwapRun ?_ (by light_side [q,Nat.cast_add,Nat.cast_mul]) (by omega) ?_
      · rintro _ mid ⟨_,hBLoad,hBDet,hBFrame⟩
        have hElim := selectorGoodBinaryEliminate_meets (d := d+1) B p hEliminate hAdd
          (by omega) (by omega) hSpace hOne hBLoad
        refine Ends.callToThen hElim ?_ (by light_side) (by omega) ?_
        · rintro _ out ⟨_,hCLoad,hCDet,hCFrame⟩
          refine Ends.setTo 1 (Or.inr ⟨rfl,_,hCLoad,hCDet.trans hBDet,?_,?_,⟨q,rfl⟩⟩)
            (by light_side) (by light_time)
          · intro c hc
            by_cases hEq : c = p
            · subst c
              exact selectorGoodBinaryEliminate_column B p hBP
            · exact selectorGoodBinaryEliminate_earlier B p c hEq (hKeep c (by
                have hNe : c.val ≠ p.val := fun h => hEq (Fin.ext h)
                omega))
          · intro z hM hS
            exact (hCFrame z hM).trans (hBFrame z hM hS)
        · light_time
      · light_time
    · light_time
  · light_time

theorem selectorGoodBinaryStage_meets
    {lim : Limits} {P : Program} {d entry pFind pChooseSwap pSwap pCopy pEliminate pAdd
      base scratch n : ℕ} {μ : ℕ → ℤ}
    (A : Matrix (Fin n) (Fin n) (ZMod 2)) (p : Fin n)
    (he : P[entry]? = some (selectorGoodBinaryStageBody pFind pChooseSwap pEliminate))
    (hFind : P[pFind]? = some selectorGoodBinaryPivotBody)
    (hChooseSwap : P[pChooseSwap]? = some (selectorGoodBinaryMaybeSwapBody pSwap))
    (hSwap : P[pSwap]? = some (selectorGoodBinarySwapBody pCopy))
    (hCopy : P[pCopy]? = some copyBody)
    (hEliminate : P[pEliminate]? = some (selectorGoodBinaryEliminateBody pAdd))
    (hAdd : P[pAdd]? = some selectorGoodBinaryRowAddBody)
    (hDepth : d+2 < lim.depth) (hRoom : base+n*n+n ≤ lim.space)
    (hScratch : scratch+n ≤ lim.space) (hApart : Apart base (n*n) scratch n)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hLoad : SelectorGoodBinaryMatrixLoaded μ base A) (hReduced : SelectorGoodBinaryReduced A p.val) :
    Meets lim P entry d [base,n,scratch,p.val] μ (selectorGoodBinaryStageTime n) (fun ret out =>
      (ret = 0 ∧ A.det = 0 ∧ out = μ) ∨
      (ret = 1 ∧ ∃ B : Matrix (Fin n) (Fin n) (ZMod 2), SelectorGoodBinaryMatrixLoaded out base B ∧ B.det = A.det ∧
        SelectorGoodBinaryReduced B (p.val+1) ∧
        ∀ z, Outside base (n*n) z → Outside scratch n z → out z = μ z)) := by
  refine (selectorGoodBinaryStage_structural_meets A p he hFind hChooseSwap hSwap hCopy
    hEliminate hAdd hDepth hRoom hScratch hApart hSpace hOne hLoad hReduced).mono le_rfl ?_
  intro ret out h
  rcases h with ⟨hRet,hDet,hOut,_⟩ | ⟨hRet,B,hLoadB,hDet,hRed,hFrame,_⟩
  · exact Or.inl ⟨hRet,hDet,hOut⟩
  · exact Or.inr ⟨hRet,B,hLoadB,hDet,hRed,hFrame⟩

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Test a loaded binary restriction for invertibility with a single
deterministic Gauss–Jordan sweep. After a failed pivot later rounds
are skipped. -/
def selectorGoodBinaryDeterminantBody (pStage : ℕ) : Stmt :=
  .set 3 (k 1) ;;
  .for 4 (v 1)
    (.ite (v 3 =' k 1) (.call pStage [v 0,v 1,v 2,v 4] 3) .skip) ;;
  .set 0 (v 3)

def selectorGoodBinaryDeterminantTime (n : ℕ) : ℕ :=
  n*(selectorGoodBinaryStageTime n+50)+35

private theorem reduced_eq_one {n : ℕ} {A : Matrix (Fin n) (Fin n) (ZMod 2)}
    (h : SelectorGoodBinaryReduced A n) : A = 1 := by
  ext i j
  rw [Matrix.one_apply]
  exact h j j.isLt i

set_option maxHeartbeats 1700000 in
theorem selectorGoodBinaryDeterminant_meets
    {lim : Limits} {P : Program} {d entry pStage pFind pChooseSwap pSwap pCopy pEliminate pAdd
      base scratch n : ℕ} {μ : ℕ → ℤ}
    (A : Matrix (Fin n) (Fin n) (ZMod 2))
    (he : P[entry]? = some (selectorGoodBinaryDeterminantBody pStage))
    (hStage : P[pStage]? = some (selectorGoodBinaryStageBody pFind pChooseSwap pEliminate))
    (hFind : P[pFind]? = some selectorGoodBinaryPivotBody)
    (hChooseSwap : P[pChooseSwap]? = some (selectorGoodBinaryMaybeSwapBody pSwap))
    (hSwap : P[pSwap]? = some (selectorGoodBinarySwapBody pCopy))
    (hCopy : P[pCopy]? = some copyBody)
    (hEliminate : P[pEliminate]? = some (selectorGoodBinaryEliminateBody pAdd))
    (hAdd : P[pAdd]? = some selectorGoodBinaryRowAddBody)
    (hDepth : d+3 < lim.depth) (hRoom : base+n*n+n ≤ lim.space)
    (hScratch : scratch+n ≤ lim.space) (hApart : Apart base (n*n) scratch n)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hLoad : SelectorGoodBinaryMatrixLoaded μ base A) :
    Meets lim P entry d [base,n,scratch] μ (selectorGoodBinaryDeterminantTime n) (fun ret out =>
      ret = (if A.det = 0 then 0 else 1) ∧
      ∀ z, Outside base (n*n) z → Outside scratch n z → out z = μ z) := by
  let state (j : ℕ) (ok : ℤ) (mem : ℕ → ℤ) := State.mk (frame [base,n,scratch,ok,j]) mem
  let survivor (j : ℕ) (mem : ℕ → ℤ) := ∃ B : Matrix (Fin n) (Fin n) (ZMod 2),
    SelectorGoodBinaryMatrixLoaded mem base B ∧ B.det = A.det ∧ SelectorGoodBinaryReduced B j
  let frameMem (mem : ℕ → ℤ) := ∀ z, Outside base (n*n) z → Outside scratch n z → mem z = μ z
  let inv (j : ℕ) (σ : State) := ∃ ok mem, σ = state j ok mem ∧ frameMem mem ∧
    ((ok = 0 ∧ A.det = 0) ∨ (ok = 1 ∧ survivor j mem))
  have hb : (base : ℤ) ≤ lim.word := by omega
  have hn : (n : ℤ) ≤ lim.word := by omega
  have hs : (scratch : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorGoodBinaryDeterminantBody selectorGoodBinaryDeterminantTime
  light_set (1 : ℤ)
  refine Ends.next (n*(selectorGoodBinaryStageTime n+50)+15)
    (Ends.for inv n (selectorGoodBinaryStageTime n+40) ?_ ?_ ?_ ?_ hn ?_) ?_
  · refine ⟨1,μ,?_,fun _ _ _ => rfl,Or.inr ⟨rfl,A,hLoad,rfl,by simp [SelectorGoodBinaryReduced]⟩⟩
    rw [update_frame_setLocal]
    rfl
  · rintro j σ hj _ ⟨ok,mem,rfl,hFrame,hState⟩
    have hfit : |ok| ≤ lim.word := hState.elim (fun h => h.1.symm ▸ by simp; omega)
      (fun h => h.1.symm ▸ by simp; omega)
    have hLow := abs_le.mp hfit
    refine Ends.iteLast ?_ ?_ (by light_side [state]) (by light_time)
    · intro hOn
      have hOk : ok = 1 := by simpa [state,Cond.Holds,Expr.val,frame] using hOn
      subst ok
      have hSurvive : survivor j mem := hState.elim (fun h => by omega) (·.2)
      obtain ⟨B,hB,hDet,hRed⟩ := hSurvive
      let p : Fin n := ⟨j,hj⟩
      have hCall := selectorGoodBinaryStage_meets (d := d+1) B p hStage hFind hChooseSwap hSwap hCopy
        hEliminate hAdd (by omega) hRoom hScratch hApart hSpace hOne hB hRed
      refine Ends.callTo hCall ?_ (by light_side [state,p]) (by omega) (by light_time)
      intro ret out hPost
      rcases hPost with ⟨rfl,hZero,rfl⟩ | ⟨rfl,C,hC,hCDet,hCRed,hCFrame⟩
      · refine ⟨by rfl,0,out,?_,hFrame,Or.inl ⟨rfl,hDet.symm.trans hZero⟩⟩
        simp [state,setLocal,update_frame_setLocal,Nat.cast_succ]
      · refine ⟨by rfl,1,out,?_,fun z h1 h2 => (hCFrame z h1 h2).trans (hFrame z h1 h2),
          Or.inr ⟨rfl,C,hC,hCDet.trans hDet,hCRed⟩⟩
        simp [state,setLocal,update_frame_setLocal,Nat.cast_succ]
    · intro hOff
      have hNot : ok ≠ 1 := by simpa [state,Cond.Holds,Expr.val,frame] using hOff
      obtain ⟨rfl,hDet⟩ := hState.elim id (fun h => (hNot h.1).elim)
      refine Ends.skip ⟨by rfl,0,mem,?_,hFrame,Or.inl ⟨rfl,hDet⟩⟩
      simp [state,setLocal,update_frame_setLocal,Nat.cast_succ]
  · rintro _ _ ⟨ok,mem,rfl,hFrame,hState⟩
    have hVal : ok = if A.det = 0 then 0 else 1 := by
      rcases hState with ⟨rfl,hZero⟩ | ⟨rfl,B,_,hDet,hRed⟩
      · simp [hZero]
      · rw [reduced_eq_one hRed,Matrix.det_one] at hDet
        simp [← hDet]
    have hfit : |ok| ≤ lim.word := by rw [hVal]; split <;> simp <;> omega
    have hLow := abs_le.mp hfit
    exact Ends.setTo ok ⟨hVal,hFrame⟩ (by light_side [state]) (by light_time)
  · rintro _ _ _ _ ⟨ok,mem,rfl,_,_⟩
    light_side [state]
  · light_time
  · light_time


theorem selectorGoodBinaryDeterminantTime_le (n : ℕ) :
    selectorGoodBinaryDeterminantTime n ≤ 700*(n+1)^3 := by
  unfold selectorGoodBinaryDeterminantTime selectorGoodBinaryStageTime selectorGoodBinaryPivotTime
    selectorGoodBinarySwapTime selectorGoodBinaryEliminateTime selectorGoodBinaryRowAddTime copyTime
  nlinarith [Nat.zero_le (n*n),Nat.zero_le (n*n*n)]

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Gather one row of a binary restriction through the current list of
selected column indices. ABI [source row, destination row, size, sites]. -/
def selectorGoodRestrictionRowBody : Stmt :=
  .for 4 (v 2)
    (.store (v 1 +' v 4) (M (v 0 +' M (v 3 +' v 4)))) ;;
  .set 0 (k 0)

def selectorGoodRestrictionRowTime (size : ℕ) : ℕ := 38*size+20

theorem selectorGoodRestrictionRow_meets
    {lim : Limits} {P : Program} {d entry src dst size sites columns : ℕ}
    {μ : ℕ → ℤ} (site : ℕ → ℕ) (value : ℕ → ℤ)
    (he : P[entry]? = some selectorGoodRestrictionRowBody)
    (hSource : src+columns ≤ lim.space) (hDest : dst+size ≤ lim.space)
    (hSites : sites+size ≤ lim.space)
    (hRowSep : Apart dst size src columns) (hSiteSep : Apart dst size sites size)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSiteRead : ∀ i < size, μ (sites+i) = (site i : ℤ))
    (hSiteFit : ∀ i < size, site i < columns)
    (hValueRead : ∀ j < columns, μ (src+j) = value j)
    (hValueFit : ∀ j < columns, |value j| ≤ lim.word) :
    Meets lim P entry d [src,dst,size,sites] μ (selectorGoodRestrictionRowTime size)
      (fun ret out => ret = 0 ∧
        (∀ i < size, out (dst+i) = value (site i)) ∧ SameOutside μ out dst size) := by
  let f (i : ℕ) := value (site i)
  have hSize : (size : ℤ) ≤ lim.word := by omega
  have hSrc : (src : ℤ) ≤ lim.word := by omega
  have hDst : (dst : ℤ) ≤ lim.word := by omega
  have hSite : (sites : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorGoodRestrictionRowBody selectorGoodRestrictionRowTime
  refine Ends.next (38*size+10)
    (Ends.forScratch [] (fun i mem => mem = wrote μ dst f i) size 28 wrote_zero.symm
      ?_ ?_ ?_ (by simp) (by simp) hSize ?_) ?_
  · intro i loc mem hi h
    subst mem
    have hJ := hSiteFit i hi
    have hRead : wrote μ dst f i (sites+i) = (site i : ℤ) :=
      (wrote_rest (by unfold Apart Outside at *; omega)).trans (hSiteRead i hi)
    have hRead' : wrote μ dst f i (src+site i) = value (site i) :=
      (wrote_rest (by unfold Apart Outside at *; omega)).trans (hValueRead _ hJ)
    have hAddr (base j : ℕ) : ((base : ℤ)+(j : ℤ)).toNat = base+j := by omega
    have hSiteWord : (site i : ℤ) ≤ lim.word := by omega
    have hVal := abs_le.mp (hValueFit _ hJ)
    exact Ends.storeTo (dst+i) (f i) (wrote_succ (μ := μ) (dst := dst) (f := f) (j := i))
      (by light_side [f,hAddr,hRead,hRead']) (by light_time)
  · intro loc mem h
    subst mem
    refine Ends.setTo 0 ⟨rfl,fun _ hi => wrote_done (μ := μ) (dst := dst) (f := f) hi,
      sameOutside_wrote (μ := μ) (dst := dst) (f := f) le_rfl⟩ (by light_side) (by light_time)
  · intros
    light_side
  · light_time
  · light_time

/-- Materialize a square restriction from a row-major binary matrix
and an ordered list of selected columns. The visiter's selected sites
are read in place. -/
def selectorGoodRestrictionBody (pRow : ℕ) : Stmt :=
  .for 5 (v 2)
    (.call pRow [v 0 +' v 5 *' v 1,v 4 +' v 5 *' v 2,v 2,v 3] 6) ;;
  .set 0 (k 0)

def selectorGoodRestrictionTime (size : ℕ) := size*(selectorGoodRestrictionRowTime size+45)+25

set_option maxHeartbeats 1300000 in
theorem selectorGoodRestriction_meets
    {lim : Limits} {P : Program} {d entry pRow source columns size sites dst : ℕ}
    {μ : ℕ → ℤ} (A : Matrix (Fin size) (Fin columns) (ZMod 2)) (select : Fin size → Fin columns)
    (he : P[entry]? = some (selectorGoodRestrictionBody pRow))
    (hRow : P[pRow]? = some selectorGoodRestrictionRowBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (_hColumns : (columns : ℤ) ≤ lim.word)
    (hSource : source+size*columns ≤ lim.space) (hDest : dst+size*size ≤ lim.space)
    (hSites : sites+size ≤ lim.space)
    (hSourceSep : Apart dst (size*size) source (size*columns))
    (hSiteSep : Apart dst (size*size) sites size)
    (hA : ∀ i j, μ (source+i.val*columns+j.val) = ((A i j).val : ℤ))
    (hSiteRead : ∀ i : Fin size, μ (sites+i.val) = ((select i).val : ℤ)) :
    Meets lim P entry d [source,columns,size,sites,dst] μ (selectorGoodRestrictionTime size)
      (fun ret out => ret = 0 ∧ SelectorGoodBinaryMatrixLoaded out dst (A.submatrix id select) ∧
        SameOutside μ out dst (size*size)) := by
  let inv (seen : ℕ) (mem : ℕ → ℤ) :=
    (∀ i j : Fin size, i.val < seen →
      mem (dst+i.val*size+j.val) = ((A i (select j)).val : ℤ)) ∧
    SameOutside μ mem dst (size*size)
  have hSize : (size : ℤ) ≤ lim.word := by omega
  have hSrc : (source : ℤ) ≤ lim.word := by omega
  have hDst : (dst : ℤ) ≤ lim.word := by omega
  have hSite : (sites : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorGoodRestrictionBody selectorGoodRestrictionTime
  refine Ends.next (size*(selectorGoodRestrictionRowTime size+45)+12)
    (Ends.forScratch [6] inv size (selectorGoodRestrictionRowTime size+35)
      ⟨by simp,fun _ _ => rfl⟩ ?_ ?_ ?_ (by simp) (by simp) hSize ?_) ?_
  · intro i loc mem hi hInv
    let row : Fin size := ⟨i,hi⟩
    let pick (j : ℕ) := if hj : j < size then (select ⟨j,hj⟩).val else 0
    let val (j : ℕ) : ℤ := if hj : j < columns then (A row ⟨j,hj⟩).val else 0
    have hSrcEnd : i*columns+columns ≤ size*columns := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ hi
    have hDstEnd : i*size+size ≤ size*size := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ hi
    have hSrcProd : ((i*columns : ℕ) : ℤ) ≤ lim.word := by omega
    have hDstProd : ((i*size : ℕ) : ℤ) ≤ lim.word := by omega
    have hSiteData (j : ℕ) (hj : j < size) : mem (sites+j) = (pick j : ℤ) := by
      rw [hInv.2 _ (by unfold Apart Outside at *; omega)]
      simpa [pick,hj] using hSiteRead ⟨j,hj⟩
    have hSrcData (j : ℕ) (hj : j < columns) : mem (source+i*columns+j) = val j := by
      rw [hInv.2 _ (by unfold Apart Outside at *; omega)]
      simpa [val,hj,row] using hA row ⟨j,hj⟩
    have hPick (j : ℕ) (hj : j < size) : pick j < columns := by
      simp [pick,hj]
    have hVal (j : ℕ) (hj : j < columns) : |val j| ≤ lim.word := by
      have hh := (A row ⟨j,hj⟩).val_lt
      simp only [val,dif_pos hj,abs_of_nonneg (Int.natCast_nonneg _)]
      omega
    have hRun := selectorGoodRestrictionRow_meets (d := d+1) (μ := mem) pick val hRow
      (src := source+i*columns) (dst := dst+i*size) (by omega) (by omega) hSites
      (by unfold Apart at *; omega) (by unfold Apart at *; omega) hSpace hSiteData hPick hSrcData hVal
    refine Ends.callTo hRun ?_ (by light_side [Nat.cast_add,Nat.cast_mul]) hDepth (by light_time)
    rintro _ out ⟨_,hRow,hFrame⟩
    refine ⟨?_,fun z hz => (hFrame z (by unfold Outside at *; omega)).trans (hInv.2 z hz)⟩
    intro r j hr
    by_cases hEq : r = row
    · subst r
      have hp := (select j).isLt
      simpa [pick,val,row,j.isLt,hp] using hRow j.val j.isLt
    · have hR : r.val < i := by
        have hNe : r.val ≠ i := fun he => hEq (Fin.ext he)
        omega
      have hPrev : r.val*size+size ≤ i*size := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ hR
      have hj := j.isLt
      exact (hFrame _ (by unfold Outside; omega)).trans (hInv.1 r j hR)
  · intro _ _ h
    exact Ends.setTo 0 ⟨rfl,fun i j => h.1 i j i.isLt,h.2⟩ (by light_side) (by light_time)
  · intros
    light_side
  · light_time
  · light_time


/-- Materialize and test a single restriction in the same linked call.
ABI [source,columns,size,sites,destination,scratch]. -/
def selectorGoodRestrictionTestBody (pRestrict pDet : ℕ) : Stmt :=
  .call pRestrict [v 0,v 1,v 2,v 3,v 4] 6 ;;
  .call pDet [v 4,v 2,v 5] 0

def selectorGoodRestrictionTestTime (size : ℕ) :=
  selectorGoodRestrictionTime size+selectorGoodBinaryDeterminantTime size+60

set_option maxHeartbeats 1300000 in
theorem selectorGoodRestrictionTest_meets
    {lim : Limits} {P : Program} {d entry pRestrict pRow pDet pStage pFind pChooseSwap pSwap pCopy
      pEliminate pAdd source columns size sites dst scratch : ℕ}
    {μ : ℕ → ℤ} (A : Matrix (Fin size) (Fin columns) (ZMod 2)) (select : Fin size → Fin columns)
    (he : P[entry]? = some (selectorGoodRestrictionTestBody pRestrict pDet))
    (hRestrict : P[pRestrict]? = some (selectorGoodRestrictionBody pRow))
    (hRow : P[pRow]? = some selectorGoodRestrictionRowBody)
    (hDet : P[pDet]? = some (selectorGoodBinaryDeterminantBody pStage))
    (hStage : P[pStage]? = some (selectorGoodBinaryStageBody pFind pChooseSwap pEliminate))
    (hFind : P[pFind]? = some selectorGoodBinaryPivotBody)
    (hChooseSwap : P[pChooseSwap]? = some (selectorGoodBinaryMaybeSwapBody pSwap))
    (hSwap : P[pSwap]? = some (selectorGoodBinarySwapBody pCopy))
    (hCopy : P[pCopy]? = some copyBody)
    (hEliminate : P[pEliminate]? = some (selectorGoodBinaryEliminateBody pAdd))
    (hAdd : P[pAdd]? = some selectorGoodBinaryRowAddBody)
    (hDepth : d+4 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hColumns : (columns : ℤ) ≤ lim.word)
    (hSource : source+size*columns ≤ lim.space) (hDest : dst+size*size+size ≤ lim.space)
    (hSites : sites+size ≤ lim.space) (hScratch : scratch+size ≤ lim.space)
    (hSourceSep : Apart dst (size*size) source (size*columns))
    (hSiteSep : Apart dst (size*size) sites size)
    (hScratchSep : Apart dst (size*size) scratch size)
    (hA : ∀ i j, μ (source+i.val*columns+j.val) = ((A i j).val : ℤ))
    (hSiteRead : ∀ i : Fin size, μ (sites+i.val) = ((select i).val : ℤ)) :
    Meets lim P entry d [source,columns,size,sites,dst,scratch] μ
      (selectorGoodRestrictionTestTime size)
      (fun ret out => ret = (if (A.submatrix id select).det = 0 then 0 else 1) ∧
        SameOutside2 μ out dst (size*size) scratch size) := by
  have hSrcW : (source : ℤ) ≤ lim.word := by omega
  have hSiteW : (sites : ℤ) ≤ lim.word := by omega
  have hDstW : (dst : ℤ) ≤ lim.word := by omega
  have hScratchW : (scratch : ℤ) ≤ lim.word := by omega
  have hSizeW : (size : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorGoodRestrictionTestBody selectorGoodRestrictionTestTime
  refine Ends.callToThen
    (selectorGoodRestriction_meets (d := d+1) A select hRestrict hRow (by omega)
      hSpace hOne hColumns hSource (by omega) hSites hSourceSep hSiteSep hA hSiteRead)
    ?_ (by light_side) (by omega) (by light_time)
  rintro _ mid ⟨_,hLoaded,hFrame⟩
  refine Ends.callTo
    (selectorGoodBinaryDeterminant_meets (d := d+1) (A.submatrix id select) hDet hStage hFind
      hChooseSwap hSwap hCopy hEliminate hAdd (by omega) hDest hScratch hScratchSep hSpace hOne hLoaded)
    ?_ (by light_side) (by omega) (by light_time)
  intro ret out hPost
  exact ⟨hPost.1,fun z h => (hPost.2 z h.1 h.2).trans (hFrame z h.1)⟩

open APSP.PriceCertificate in
/-- The two determinant predicates used by the native tester are
exactly the mathematical good-locator predicate. The common ordering
is determined by any enumeration of the selected and omitted sites. -/
theorem selectorGoodLocator_determinants_iff {m k : ℕ} (M : APSP.PriceCertificate.BinaryLocatorMatrixPair m k)
    (s : WalshBandBlock m k) (e : Fin m ⊕ Fin k ≃ Fin (m+k))
    (hl : ∀ j, e (.inl j) ∈ s.val) (hr : ∀ j, e (.inr j) ∉ s.val) :
    APSP.PriceCertificate.binaryLocatorGood M s = true ↔
      (M.1.submatrix id (fun j => e (.inl j))).det ≠ 0 ∧
      (M.2.submatrix id (fun j => e (.inr j))).det ≠ 0 := by
  rw [binaryLocatorGood_iff_index M s e hl hr, Bool.and_eq_true]
  classical
  simp only [goodRestriction,decide_eq_true_eq,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
  rfl

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open APSP.PriceCertificate
open scoped Matrix



open Light in
/-- Once compiled per catalog block, an acceptance table lets the
planner test all requested shifts using the verifier's packed XOR loop. -/
def oracleLightPhysicalRegionalTableTestBody (pXor : ℕ) : Stmt :=
  .call pXor [v 0,v 1,M (v 2 +' k 1),M (v 2)] 3 ;;
  .set 0 (M (M (v 2 +' k 2) +' v 3))

open Light in
theorem oracleLightPhysicalRegionalTableTest_meets
    {lim : Limits} {P : Program} {d entry pXor M k powers table ctx : ℕ} {μ : ℕ → ℤ}
    {Region : Type*} (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Q : WalshBandBlock M k)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (cap : Region → ℕ)
    (word : Fin M → Bool) (shift : Fin M → ZMod 2)
    (he : P[entry]? = some (oracleLightPhysicalRegionalTableTestBody pXor))
    (hx : P[pXor]? = some walshMiddleXorBody) (hDepth : d < lim.depth)
    (hPowers : ∀ i < M, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hPowersRegion : powers+M ≤ lim.space) (hTableRegion : table+2^M ≤ lim.space)
    (hCtx : ctx+3 ≤ lim.space) (hM : μ ctx = (M : ℤ)) (hP : μ (ctx+1) = (powers : ℤ))
    (hT : μ (ctx+2) = (table : ℤ))
    (hTable : ∀ w : Fin M → Bool, μ (table+(walshWordIndex M w).val) =
      walshLocatorBitWord (walshRegionalTranslationGood Γ Q regions sites cap (walshVectorEquiv M w) 0))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hThree : 3 ≤ lim.word)
    (hPow : ((2^M : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P entry d [(walshWordIndex M word).val,
      (walshWordIndex M (fun i => walshBitEquiv.symm (shift i))).val,ctx] μ
      (80*M+75) (fun ret out => ret = walshLocatorBitWord
        (walshRegionalTranslationGood Γ Q regions sites cap (walshVectorEquiv M word) shift) ∧
        out = μ) := by
  apply Meets.of_body he
  let w := (walshMiddleShift shift).symm word
  let r := (walshWordIndex M w).val
  let hit := walshLocatorBitWord
    (walshRegionalTranslationGood Γ Q regions sites cap (walshVectorEquiv M word) shift)
  have hPz : μ ((ctx : ℤ)+1).toNat = (powers : ℤ) := by
    rw [show ((ctx : ℤ)+1).toNat = ctx+1 by omega,hP]
  have hTz : μ ((ctx : ℤ)+2).toNat = (table : ℤ) := by
    rw [show ((ctx : ℤ)+2).toNat = ctx+2 by omega,hT]
  have hShift : walshVectorEquiv M w = walshVectorEquiv M word+shift := by
    have hh := walshMiddleShift_address shift w
    change walshVectorEquiv M w + shift = walshVectorEquiv M ((walshMiddleShift shift) w) at hh
    dsimp only [w] at hh
    rw [Equiv.apply_symm_apply] at hh
    have hss : shift+shift = 0 := by
      funext i
      change shift i + shift i = 0
      generalize shift i = a
      fin_cases a <;> decide
    rw [← hh, add_assoc,hss,add_zero]
  have hCell : μ (table+r) = hit := by
    dsimp only [r,hit]
    rw [hTable]
    simp only [walshRegionalTranslationGood,hShift,add_zero]
  have hCellZ : μ ((table : ℤ)+(r : ℤ)).toNat = hit := by
    rw [show ((table : ℤ)+(r : ℤ)).toNat = table+r by omega,hCell]
  have hRank : r < 2^M := (walshWordIndex M w).isLt
  have hMz : (M : ℤ) ≤ lim.word := by omega
  have hHit : 0 ≤ hit ∧ hit ≤ lim.word := by
    unfold hit walshLocatorBitWord
    split <;> omega
  have hX := walshMiddleInverseShift_meets (d := d+1) word shift hx hPowers hPowersRegion
    hSpace (by omega) hPow
  change Meets lim P pXor (d+1) _ μ _ (fun ret out => ret = (r : ℤ) ∧ out = μ) at hX
  unfold oracleLightPhysicalRegionalTableTestBody
  light_call hX using hM,hP,hPz with ret mem hPost
  obtain ⟨hr,hmem⟩ := hPost
  subst mem ret
  exact Ends.setTo hit ⟨by simp [setLocal,hit],rfl⟩
    (by light_side [hT,hTz,hCell,hCellZ]) (by light_time)


open Light in
/-- Use the native rank-ordered table writer to materialize regional
acceptance bits. The evaluator receives the unshifted rank in register 2
and its context in register 3. -/
theorem oracleLightPhysicalRegionalAcceptTable_meets
    {lim : Limits} {P : Program} {d entry pEval M k dst ctx fuel scratch : ℕ} {μ : ℕ → ℤ}
    {Region : Type*} (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Q : WalshBandBlock M k)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (cap : Region → ℕ)
    (he : P[entry]? = some (walshTranslationTableBody pEval))
    (hDepth : d < lim.depth) (hRoom : dst+2^M ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hCtx : (ctx : ℤ) ≤ lim.word)
    (hOne : 1 ≤ lim.word) (hApart : Apart dst (2^M) scratch M)
    (hEval : ∀ w : Fin M → Bool, ∀ mem, (∀ j, Outside dst (2^M) j → Outside scratch M j → mem j = μ j) →
      Meets lim P pEval (d+1) [1,0,(walshWordIndex M w).val,ctx] mem fuel
        (fun ret out => ret = walshLocatorBitWord
          (walshRegionalTranslationGood Γ Q regions sites cap (walshVectorEquiv M w) 0) ∧
          SameOutside mem out scratch M)) :
    Meets lim P entry d [dst,((2^M : ℕ) : ℤ),1,0,ctx] μ ((2^M)*(fuel+35)+25)
      (fun _ out =>
        (∀ w : Fin M → Bool, out (dst+(walshWordIndex M w).val) = walshLocatorBitWord
          (walshRegionalTranslationGood Γ Q regions sites cap (walshVectorEquiv M w) 0)) ∧
        ∀ j, Outside dst (2^M) j → Outside scratch M j → out j = μ j) := by
  let accept (w : Fin M → Bool) :=
    walshRegionalTranslationGood Γ Q regions sites cap (walshVectorEquiv M w) 0
  let wAt (i : ℕ) : Fin M → Bool :=
    if h : i < 2^M then (walshWordIndex M).symm ⟨i,h⟩ else fun _ => false
  let ordinal (i : ℕ) : ℕ := if accept (wAt i) then 1 else 0
  have hOrd (i : ℕ) : ordinal i ≤ 1 := by
    unfold ordinal
    split <;> omega
  have hWord (i : ℕ) : (ordinal i : ℤ) = walshLocatorBitWord (accept (wAt i)) := by
    unfold ordinal walshLocatorBitWord
    split <;> rfl
  have hRank (i : ℕ) (hi : i < 2^M) : (walshWordIndex M (wAt i)).val = i := by
    simp [wAt,hi]
  have hUnrank (w : Fin M → Bool) : wAt (walshWordIndex M w).val = w := by
    simp [wAt,(walshWordIndex M w).isLt]
  apply Meets.of_body he
  unfold walshTranslationTableBody
  let v' : ℕ → ℤ := fun j => ordinal j
  let inv (i : ℕ) (mem : ℕ → ℤ) :=
    (∀ j < i, mem (dst+j) = v' j) ∧
    ∀ j, Outside dst (2^M) j → Outside scratch M j → mem j = μ j
  have hCount : (((2^M : ℕ) : ℤ)) ≤ lim.word := by omega
  refine Ends.next ((2^M)*(fuel+35)+15) (Ends.forScratch [6] inv (2^M) (fuel+25)
    ⟨by omega,fun _ _ _ => rfl⟩ ?_ ?_ (by intros; light_side)
    (by simp) (by simp) hCount ?_) ?_
  · intro i loc mem hi hm
    have hCall := hEval (wAt i) mem hm.2
    rw [hRank i hi] at hCall
    have hFit : (ordinal i : ℤ) ≤ lim.word :=
      (Int.ofNat_le.mpr (hOrd i)).trans hOne
    have hCall' := hCall.mono le_rfl fun ret out h =>
      show ret = v' i ∧ SameOutside mem out scratch M from ⟨h.1.trans (hWord i).symm,h.2⟩
    light_call hCall' using v' with ret out hPost
    obtain ⟨hRet,hKeep⟩ := hPost
    subst ret
    light_store (dst+i) (v' i) using v'
    refine ⟨?_,?_⟩
    · intro j hj
      change Function.update out (dst+i) (v' i) (dst+j) = v' j
      obtain hlt | rfl := Nat.lt_succ_iff_lt_or_eq.mp hj
      · rw [Function.update_of_ne (by omega),hKeep _ ?_,hm.1 _ hlt]
        unfold Apart at hApart
        unfold Outside
        omega
      · exact Function.update_self ..
    · intro j hj hs
      change Function.update out (dst+i) (v' i) j = μ j
      rw [Function.update_of_ne (by unfold Outside at hj; omega),hKeep _ hs,hm.2 _ hj hs]
  · intro loc mem hm
    exact Ends.setTo 0 ⟨fun w => by
      change mem (dst+(walshWordIndex M w).val) = _
      rw [hm.1 _ (walshWordIndex M w).isLt]
      dsimp only [v']
      rw [hWord,hUnrank],hm.2⟩ (by light_side) (by light_time)
  · light_time
  · light_time

/-- It suffices to pull each mask back to the decoder's retained
coordinates. This avoids scattering the decoded bits into physical order. -/
theorem oracleLightPhysicalRegionalAccept_retained {M k : ℕ} {Region : Type*}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Q : WalshBandBlock M k)
    (B : Matrix (Fin M) (Fin M) (ZMod 2))
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (cap : Region → ℕ)
    (hGood : goodRestriction (binaryLocatorIndex M k Q) Γ = true)
    (hInverse : ∀ z, (walshInnerRestriction Γ Q) *ᵥ (B *ᵥ z) = z)
    (address shift : Fin M → ZMod 2) :
    let decoded := B *ᵥ (address+shift)
    let e := binaryLocatorIndex M k Q
    walshRegionalTranslationGood Γ Q regions sites cap address shift = true ↔
      ∀ r ∈ regions, (Finset.univ.filter fun j : Fin M =>
        e (.inl j) ∈ sites r ∧ decoded j ≠ 0).card ≤ cap r := by
  intro decoded e
  have hd := decodeBinaryAddress_correct e Γ hGood 0 decoded
  rw [binaryColumnSplit_mulVec, Matrix.mulVec_zero, add_zero] at hd
  change decodeBinaryAddress e Γ 0 ((walshInnerRestriction Γ Q) *ᵥ decoded) = some decoded at hd
  have hD : decodeBinaryAddress e Γ 0 (address+shift) = some decoded := hInverse (address+shift) ▸ hd
  unfold walshRegionalTranslationGood
  dsimp only
  rw [hD]
  simp only [Option.map_some, Option.getD_some, decide_eq_true_eq]
  have hCard (r : Region) :
      ((sites r).filter (fun i => Sum.elim decoded (0 : Fin k → ZMod 2) (e.symm i) ≠ 0)).card =
      (Finset.univ.filter fun j : Fin M => e (.inl j) ∈ sites r ∧ decoded j ≠ 0).card := by
    let f : Fin M ↪ Fin (M+k) :=
      ⟨fun j => e (.inl j), fun _ _ h => Sum.inl.inj (e.injective h)⟩
    have hSet : (sites r).filter
        (fun i => Sum.elim decoded (0 : Fin k → ZMod 2) (e.symm i) ≠ 0) =
        (Finset.univ.filter fun j : Fin M => e (.inl j) ∈ sites r ∧ decoded j ≠ 0).map f := by
      ext i
      obtain ⟨j,rfl⟩ := e.surjective i
      cases j with
      | inl j =>
        simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
          Equiv.symm_apply_apply, Sum.elim_inl]
        constructor
        · intro h
          exact ⟨j,h,rfl⟩
        · rintro ⟨l,hl,he⟩
          have hlj : l = j := f.injective he
          simpa [hlj] using hl
      | inr j =>
        simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
          Equiv.symm_apply_apply, Sum.elim_inr, Pi.zero_apply, ne_eq, not_true_eq_false, and_false]
        refine ⟨False.elim,?_⟩
        rintro ⟨l,_,hl⟩
        change e (.inl l) = e (.inr j) at hl
        have hBad : (Sum.inl l : Fin M ⊕ Fin k) = Sum.inr j := e.injective hl
        cases hBad
    rw [hSet,Finset.card_map]
  change (∀ r ∈ regions, ((sites r).filter (fun i =>
    Sum.elim decoded (0 : Fin k → ZMod 2) (e.symm i) ≠ 0)).card ≤ cap r) ↔ _
  simp only [hCard]


open Light in
/-- Count the decoded support using the gathered mask and the existing
single-symbol native counter. Both inputs are packed as ordinary bits. -/
theorem oracleLightPhysicalRegionalRetainedCount_meets
    {M k d entry ptr mask : ℕ} {lim : Limits} {P : Program} {μ : ℕ → ℤ}
    (Q : WalshBandBlock M k) (sites : Finset (Fin (M+k))) (decoded : Fin M → ZMod 2)
    (he : P[entry]? = some walshRegionalCountBody)
    (hDecoded : ∀ j : Fin M, μ (ptr+j.val) = walshLocatorBitWord (decide (decoded j ≠ 0)))
    (hMask : ∀ j : Fin M, μ (mask+j.val) =
      walshLocatorBitWord (decide ((binaryLocatorIndex M k Q) (.inl j) ∈ sites)))
    (hPtrRoom : ptr+M ≤ lim.space) (hMaskRoom : mask+M ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word) :
    Meets lim P entry d [ptr,mask,M,1] μ (walshRegionalCountTime M) (fun ret out =>
      ret = ((Finset.univ.filter fun j : Fin M =>
        (binaryLocatorIndex M k Q) (.inl j) ∈ sites ∧ decoded j ≠ 0).card : ℤ) ∧ out = μ) := by
  let region : Finset (Fin M) :=
    Finset.univ.filter fun j => (binaryLocatorIndex M k Q) (.inl j) ∈ sites
  let word (j : Fin M) : Fin 2 := if decoded j ≠ 0 then 1 else 0
  let raw (j : ℕ) := if hj : j < M then (word ⟨j,hj⟩).val else 0
  let bitmap (j : ℕ) := if hj : j < M then decide (⟨j,hj⟩ ∈ region) else false
  have hRaw (j : ℕ) (hj : j < M) : μ (ptr+j) = (raw j : ℤ) := by
    rw [hDecoded ⟨j,hj⟩]
    simp only [raw,dif_pos hj,word]
    by_cases h : decoded ⟨j,hj⟩ ≠ 0 <;> simp [h,walshLocatorBitWord]
  have hBitmap (j : ℕ) (hj : j < M) : μ (mask+j) = walshLocatorBitWord (bitmap j) := by
    simpa [bitmap,region,hj] using hMask ⟨j,hj⟩
  have hFit (j : ℕ) (hj : j < M) : (raw j : ℤ) ≤ lim.word := by
    simp only [raw,dif_pos hj,word]
    split <;> simp <;> omega
  have hc := walshRegionalCount_eq_card word (1 : Fin 2) region
  change walshRegionalCount raw bitmap 1 M = _ at hc
  have hSet : (Finset.univ.filter (fun j => word j = 1)) ∩ region =
      Finset.univ.filter (fun j : Fin M =>
        (binaryLocatorIndex M k Q) (.inl j) ∈ sites ∧ decoded j ≠ 0) := by
    ext j
    by_cases h : decoded j ≠ 0 <;> simp [word,region,h]
  rw [hSet] at hc
  exact (walshRegionalCount_meets raw bitmap he hRaw hFit hBitmap hPtrRoom hMaskRoom
    hSpace hOne hOne).mono le_rfl fun _ _ h => ⟨by simpa only [hc] using h.1,h.2⟩

open Light in
/-- Scan (mask pointer, cap) records against one dense decoded bit
column. The accumulator is cleared on the first failing count. -/
def oracleLightPhysicalRegionalRetainedCapsBody (pCount : ℕ) : Stmt :=
  .set 4 (k 1) ;;
  .for 6 (v 1)
    (.call pCount [v 0,M (v 3 +' k 2 *' v 6),v 2,k 1] 5 ;;
      .ite (M (v 3 +' k 2 *' v 6 +' k 1) <' v 5) (.set 4 (k 0)) .skip ;;
      .set 5 (k 0)) ;;
  .set 0 (v 4)

open Light in
theorem oracleLightPhysicalRegionalRetainedCaps_meets
    {M k d entry pCount ptr rows count : ℕ} {lim : Limits} {P : Program} {μ : ℕ → ℤ}
    (Q : WalshBandBlock M k) (sites : ℕ → Finset (Fin (M+k))) (mask cap : ℕ → ℕ)
    (decoded : Fin M → ZMod 2)
    (he : P[entry]? = some (oracleLightPhysicalRegionalRetainedCapsBody pCount))
    (hCount : P[pCount]? = some walshRegionalCountBody) (hDepth : d < lim.depth)
    (hDecoded : ∀ j : Fin M, μ (ptr+j.val) = walshLocatorBitWord (decide (decoded j ≠ 0)))
    (hMask : ∀ r < count, ∀ j : Fin M, μ (mask r+j.val) =
      walshLocatorBitWord (decide ((binaryLocatorIndex M k Q) (.inl j) ∈ sites r)))
    (hRecords : ∀ r < count, Seg μ (rows+2*r) [mask r,cap r])
    (hCaps : ∀ r < count, (cap r : ℤ) ≤ lim.word)
    (hPtrRoom : ptr+M ≤ lim.space) (hRows : rows+2*count ≤ lim.space)
    (hMaskRoom : ∀ r < count, mask r+M ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hTwo : 2 ≤ lim.word) :
    Meets lim P entry d [ptr,count,M,rows] μ (count*(walshRegionalCountTime M+110)+30)
      (fun ret out => ret = (if ∀ r < count, (Finset.univ.filter fun j : Fin M =>
        (binaryLocatorIndex M k Q) (.inl j) ∈ sites r ∧ decoded j ≠ 0).card ≤ cap r then 1 else 0) ∧
        out = μ) := by
  let n (r : ℕ) := (Finset.univ.filter fun j : Fin M =>
    (binaryLocatorIndex M k Q) (.inl j) ∈ sites r ∧ decoded j ≠ 0).card
  let bit (j : ℕ) : ℤ := if ∀ r < j, n r ≤ cap r then 1 else 0
  let state (j : ℕ) := State.mk (frame [ptr,count,M,rows,bit j,0,j]) μ
  have hb (j : ℕ) : 0 ≤ bit j ∧ bit j ≤ 1 := by unfold bit; split <;> omega
  have hs (j : ℕ) : bit (j+1) = if cap j < n j then 0 else bit j := by
    have h : (∀ r < j+1, n r ≤ cap r) ↔ (∀ r < j, n r ≤ cap r) ∧ n j ≤ cap j := by
      constructor
      · exact fun hp => ⟨fun r hr => hp r (by omega),hp j (by omega)⟩
      · rintro ⟨hl,hj⟩ r hr
        obtain hlt | rfl := Nat.lt_succ_iff_lt_or_eq.mp hr
        · exact hl r hlt
        · exact hj
    unfold bit
    by_cases hlt : cap j < n j
    · rw [if_pos hlt, if_neg (fun hp => (Nat.not_le_of_lt hlt) (h.mp hp).2)]
    · rw [if_neg hlt]
      by_cases hp : ∀ r < j, n r ≤ cap r
      · rw [if_pos hp, if_pos (h.mpr ⟨hp,Nat.le_of_not_gt hlt⟩)]
      · rw [if_neg hp, if_neg (fun hh => hp (h.mp hh).1)]
  apply Meets.of_body he
  unfold oracleLightPhysicalRegionalRetainedCapsBody
  refine Ends.next 4 (Ends.setVal 1 ?_ (by light_side) (by light_time)) (by light_time)
  refine Ends.next (count*(walshRegionalCountTime M+110)+15)
    (Ends.for (fun j σ => σ = state j) count (walshRegionalCountTime M+100)
      ?_ ?_ ?_ ?_ (by omega) ?_) ?_
  · congr 1
    funext i
    change Function.update (Function.update (frame [↑ptr,↑count,↑M,↑rows]) 4 1) 6 0 i =
      frame [↑ptr,↑count,↑M,↑rows,bit 0,0,↑(0 : ℕ)] i
    have hz : bit 0 = 1 := by simp [bit]
    by_cases h6 : i = 6
    · subst i; rfl
    by_cases h4 : i = 4
    · subst i; simp [hz,frame]
    rw [Function.update_of_ne h6, Function.update_of_ne h4]
    by_cases hi : i < 7
    · interval_cases i <;> simp_all [frame]
    · simp [frame,show 4 ≤ i by omega,show 7 ≤ i by omega]
  · rintro j σ hj _ rfl
    have hRun := oracleLightPhysicalRegionalRetainedCount_meets (d := d+1) Q (sites j)
      decoded hCount hDecoded (hMask j hj) hPtrRoom (hMaskRoom j hj) hSpace (by omega)
    have hR0 : μ (rows+2*j) = (mask j : ℤ) := by simpa using hRecords j hj 0 (by simp)
    have hR1 : μ (rows+2*j+1) = (cap j : ℤ) := hRecords j hj 1 (by simp)
    have hC0 : ((rows : ℤ)+2*j).toNat = rows+2*j := by omega
    have hC1 : ((rows : ℤ)+2*j+1).toNat = rows+2*j+1 := by omega
    have hCap := hCaps j hj
    have hRoom := hMaskRoom j hj
    have hJ := hb j
    have hNext := hb (j+1)
    have hn : n j ≤ M := (Finset.card_filter_le _ _).trans_eq (by simp)
    refine Ends.callToThen hRun ?_ (by light_side [state,hR0,hC0]) (by omega) (by light_time)
    intro ret out ⟨hr,hout⟩
    subst out
    change ret = (n j : ℤ) at hr
    subst ret
    refine Ends.next 20 (Ends.iteLast ?_ ?_ (by light_side [state,hR1,hC1])
      (by light_time)) (by light_time)
    · intro hc
      have hlt : cap j < n j := by
        exact_mod_cast (show (cap j : ℤ) < n j by
          simpa [Cond.Holds,Expr.val,Op.eval,state,frame,setLocal,hR1,hC1] using hc)
      refine Ends.setTo 0 ?_ (by light_side) (by light_time)
      exact Ends.setTo 0 (by simp [state,setLocal,update_frame_setLocal,hs,hlt])
        (by light_side) (by light_time)
    · intro hc
      have hlt : ¬ cap j < n j := by
        exact_mod_cast (show ¬ (cap j : ℤ) < n j by
          simpa [Cond.Holds,Expr.val,Op.eval,state,frame,setLocal,hR1,hC1] using hc)
      apply Ends.skip
      exact Ends.setTo 0 (by simp [state,setLocal,update_frame_setLocal,hs,hlt])
        (by light_side) (by light_time)
  · rintro _ _ rfl
    have h := hb count
    exact Ends.setTo (bit count) ⟨rfl,rfl⟩ (by light_side [state]) (by light_time)
  · rintro _ _ _ _ rfl
    light_side [state]
  · light_time
  · omega

open Light in
/-- Evaluate an unshifted packed address using the inverse decoder and
the retained-coordinate cap loop. Context words are scratch, powers,
middle width, inverse matrix, region count and cap record base. -/
def oracleLightPhysicalRegionalAddressBody (pDecode pCaps : ℕ) : Stmt :=
  .call pDecode [v 2,M (v 3),M (v 3 +' k 1),M (v 3 +' k 2),M (v 3 +' k 3)] 4 ;;
  .call pCaps [M (v 3),M (v 3 +' k 4),M (v 3 +' k 2),M (v 3 +' k 5)] 0

open Light in
theorem oracleLightPhysicalRegionalAddress_meets
    {M k d entry pDecode pCaps pCount pFactors pFactor pConvert pRank pRow
      scratch powers matrix count rows ctx : ℕ}
    {lim : Limits} {P : Program} {μ : ℕ → ℤ}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Q : WalshBandBlock M k)
    (B : Matrix (Fin M) (Fin M) (ZMod 2)) (word : Fin M → Bool)
    (sites : ℕ → Finset (Fin (M+k))) (mask cap : ℕ → ℕ)
    (he : P[entry]? = some (oracleLightPhysicalRegionalAddressBody pDecode pCaps))
    (hCaps : P[pCaps]? = some (oracleLightPhysicalRegionalRetainedCapsBody pCount))
    (hCount : P[pCount]? = some walshRegionalCountBody) (hDepth : d+2 < lim.depth)
    (hDecoder : P[pDecode]? = some (walshInverseDecodeBody pFactors pConvert pRank))
    (hFactors : P[pFactors]? = some (walshFrequencyFactorsBody pFactor))
    (hFactor : P[pFactor]? = some walshFrequencyFactorBody)
    (hConvert : P[pConvert]? = some walshSignsToBitsBody)
    (hRankCode : P[pRank]? = some (walshLocatorRankBody pRow))
    (hRow : P[pRow]? = some walshLocatorParityRowBody)
    (hGood : goodRestriction (binaryLocatorIndex M k Q) Γ = true)
    (hInverse : ∀ z, (walshInnerRestriction Γ Q) *ᵥ (B *ᵥ z) = z)
    (hPowersRoom : powers+M ≤ lim.space) (hMatrixRoom : matrix+M*M ≤ lim.space)
    (hApartPowers : Apart scratch M powers M) (hApartMatrix : Apart scratch M matrix (M*M))
    (hPowData : ∀ j < M, μ (powers+j) = ((2^j : ℕ) : ℤ))
    (hMatrixData : ∀ i j : Fin M, μ (matrix+i.val*M+j.val) = ((B i j).val : ℤ))
    (hContext : Seg μ ctx [scratch,powers,M,matrix,count,rows])
    (hMask : ∀ r < count, ∀ j : Fin M, μ (mask r+j.val) =
      walshLocatorBitWord (decide ((binaryLocatorIndex M k Q) (.inl j) ∈ sites r)))
    (hRecords : ∀ r < count, Seg μ (rows+2*r) [mask r,cap r])
    (hCapWords : ∀ r < count, (cap r : ℤ) ≤ lim.word)
    (hScratch : scratch+M ≤ lim.space) (hRows : rows+2*count ≤ lim.space)
    (hCtx : ctx+6 ≤ lim.space)
    (hApartRows : Apart scratch M rows (2*count)) (hApartCtx : Apart scratch M ctx 6)
    (hMaskRoom : ∀ r < count, mask r+M ≤ lim.space)
    (hApartMask : ∀ r < count, Apart scratch M (mask r) M)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSix : 6 ≤ lim.word)
    (hPow : ((2^M : ℕ) : ℤ) ≤ lim.word)
    (hPowers : (powers : ℤ) ≤ lim.word) (hMatrix : (matrix : ℤ) ≤ lim.word) :
    Meets lim P entry d [1,0,(walshWordIndex M word).val,ctx] μ
      (walshInverseDecodeTime M+count*(walshRegionalCountTime M+110)+150)
      (fun ret out => ret = walshLocatorBitWord
        (walshRegionalTranslationGood Γ Q (Finset.range count) sites cap (walshVectorEquiv M word) 0) ∧
        SameOutside μ out scratch M) := by
  apply Meets.of_body he
  let addr := (walshWordIndex M word).val
  have hRank : addr < 2^M := (walshWordIndex M word).isLt
  have h0 : μ ctx = (scratch : ℤ) := by simpa using hContext 0 (by simp)
  have h1 : μ (ctx+1) = (powers : ℤ) := hContext 1 (by simp)
  have h2 : μ (ctx+2) = (M : ℤ) := hContext 2 (by simp)
  have h3 : μ (ctx+3) = (matrix : ℤ) := hContext 3 (by simp)
  have h4 : μ (ctx+4) = (count : ℤ) := hContext 4 (by simp)
  have h5 : μ (ctx+5) = (rows : ℤ) := hContext 5 (by simp)
  have hz1 : μ ((ctx : ℤ)+1).toNat = (powers : ℤ) := by convert h1 using 2 <;> omega
  have hz2 : μ ((ctx : ℤ)+2).toNat = (M : ℤ) := by convert h2 using 2 <;> omega
  have hz3 : μ ((ctx : ℤ)+3).toNat = (matrix : ℤ) := by convert h3 using 2 <;> omega
  have hOutside (i : ℕ) (hi : i < 6) : Outside scratch M (ctx+i) := by
    unfold Apart at hApartCtx
    unfold Outside
    omega
  have hDecode := walshInverseDecode_meets (d := d+1) B word hDecoder hFactors hFactor
    hConvert hRankCode hRow (by omega) hScratch hPowersRoom hMatrixRoom hApartPowers
    hApartMatrix hSpace (by omega) hPow hPowData hMatrixData
  unfold oracleLightPhysicalRegionalAddressBody
  light_call hDecode using h0,h1,h2,h3,hz1,hz2,hz3 with ret out hd
  obtain ⟨hr,hw,hf⟩ := hd
  subst ret
  have h0' : out ctx = (scratch : ℤ) := by rw [hf _ (by simpa using hOutside 0 (by decide)),h0]
  have h2' : out (ctx+2) = (M : ℤ) := (hf _ (hOutside 2 (by decide))).trans h2
  have h4' : out (ctx+4) = (count : ℤ) := (hf _ (hOutside 4 (by decide))).trans h4
  have h5' : out (ctx+5) = (rows : ℤ) := (hf _ (hOutside 5 (by decide))).trans h5
  have hm (r : ℕ) (hr : r < count) (j : Fin M) : out (mask r+j.val) =
      walshLocatorBitWord (decide ((binaryLocatorIndex M k Q) (.inl j) ∈ sites r)) := by
    have ha := hApartMask r hr
    rw [hf _ (by unfold Apart at ha; unfold Outside; have := j.isLt; omega)]
    exact hMask r hr j
  have hre (r : ℕ) (hr : r < count) : Seg out (rows+2*r) [mask r,cap r] := by
    intro i hi
    have hd : i < 2 := by simpa using hi
    have hi' := Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt hr)
    rw [Nat.mul_succ] at hi'
    rw [hf _ (by unfold Apart at hApartRows; unfold Outside; omega)]
    exact hRecords r hr i hi
  have hRun := oracleLightPhysicalRegionalRetainedCaps_meets (d := d+1) Q sites mask cap
    (B *ᵥ walshVectorEquiv M word) hCaps hCount (by omega) hw hm hre hCapWords
    hScratch hRows hMaskRoom hSpace (by omega)
  have hSpec := oracleLightPhysicalRegionalAccept_retained Γ Q B (Finset.range count)
    sites cap hGood hInverse (walshVectorEquiv M word) 0
  simp only [add_zero,Finset.mem_range] at hSpec
  have hz2' : out ((ctx : ℤ)+2).toNat = (M : ℤ) := by convert h2' using 2 <;> omega
  have hz4' : out ((ctx : ℤ)+4).toNat = (count : ℤ) := by convert h4' using 2 <;> omega
  have hz5' : out ((ctx : ℤ)+5).toNat = (rows : ℤ) := by convert h5' using 2 <;> omega
  refine Ends.callTo hRun ?_ (by light_side [h0',h2',h4',h5',hz2',hz4',hz5']) (by omega) (by light_time)
  intro res mem ⟨hres,hm⟩
  subst mem
  refine ⟨?_,hf⟩
  change res = _
  by_cases h : walshRegionalTranslationGood Γ Q (Finset.range count) sites cap
      (walshVectorEquiv M word) 0 = true
  · rw [hres, if_pos (hSpec.mp h),h]
    rfl
  · have hFalse := Bool.eq_false_iff.mpr h
    rw [hres, if_neg (fun hc => h (hSpec.mpr hc)),hFalse]
    rfl

open Light in
/-- Build the full acceptance table using the concrete decoder and cap loop. -/
theorem oracleLightPhysicalRegionalBuildTable_meets
    {M k d entry pEval dst pDecode pCaps pCount pFactors pFactor pConvert pRank pRow
      scratch powers matrix count rows ctx : ℕ}
    {lim : Limits} {P : Program} {μ : ℕ → ℤ}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Q : WalshBandBlock M k)
    (B : Matrix (Fin M) (Fin M) (ZMod 2))
    (sites : ℕ → Finset (Fin (M+k))) (mask cap : ℕ → ℕ)
    (he : P[entry]? = some (walshTranslationTableBody pEval))
    (hEval : P[pEval]? = some (oracleLightPhysicalRegionalAddressBody pDecode pCaps))
    (hCaps : P[pCaps]? = some (oracleLightPhysicalRegionalRetainedCapsBody pCount))
    (hCount : P[pCount]? = some walshRegionalCountBody) (hDepth : d+3 < lim.depth)
    (hDecoder : P[pDecode]? = some (walshInverseDecodeBody pFactors pConvert pRank))
    (hFactors : P[pFactors]? = some (walshFrequencyFactorsBody pFactor))
    (hFactor : P[pFactor]? = some walshFrequencyFactorBody)
    (hConvert : P[pConvert]? = some walshSignsToBitsBody)
    (hRankCode : P[pRank]? = some (walshLocatorRankBody pRow))
    (hRow : P[pRow]? = some walshLocatorParityRowBody)
    (hGood : goodRestriction (binaryLocatorIndex M k Q) Γ = true)
    (hInverse : ∀ z, (walshInnerRestriction Γ Q) *ᵥ (B *ᵥ z) = z)
    (hPowersRoom : powers+M ≤ lim.space) (hMatrixRoom : matrix+M*M ≤ lim.space)
    (hApartPowers : Apart scratch M powers M) (hApartMatrix : Apart scratch M matrix (M*M))
    (hPowData : ∀ j < M, μ (powers+j) = ((2^j : ℕ) : ℤ))
    (hMatrixData : ∀ i j : Fin M, μ (matrix+i.val*M+j.val) = ((B i j).val : ℤ))
    (hContext : Seg μ ctx [scratch,powers,M,matrix,count,rows])
    (hMask : ∀ r < count, ∀ j : Fin M, μ (mask r+j.val) =
      walshLocatorBitWord (decide ((binaryLocatorIndex M k Q) (.inl j) ∈ sites r)))
    (hRecords : ∀ r < count, Seg μ (rows+2*r) [mask r,cap r])
    (hCapWords : ∀ r < count, (cap r : ℤ) ≤ lim.word)
    (hScratch : scratch+M ≤ lim.space) (hRows : rows+2*count ≤ lim.space)
    (hCtx : ctx+6 ≤ lim.space)
    (hApartRows : Apart scratch M rows (2*count)) (hApartCtx : Apart scratch M ctx 6)
    (hMaskRoom : ∀ r < count, mask r+M ≤ lim.space)
    (hApartMask : ∀ r < count, Apart scratch M (mask r) M)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSix : 6 ≤ lim.word)
    (hPow : ((2^M : ℕ) : ℤ) ≤ lim.word)
    (hPowers : (powers : ℤ) ≤ lim.word) (hMatrix : (matrix : ℤ) ≤ lim.word)
    (hDst : dst+2^M ≤ lim.space)
    (hDstScratch : Apart dst (2^M) scratch M) (hDstCtx : Apart dst (2^M) ctx 6)
    (hDstRows : Apart dst (2^M) rows (2*count))
    (hDstPowers : Apart dst (2^M) powers M) (hDstMatrix : Apart dst (2^M) matrix (M*M))
    (hDstMasks : ∀ r < count, Apart dst (2^M) (mask r) M) :
    Meets lim P entry d [dst,((2^M : ℕ) : ℤ),1,0,ctx] μ
      (2^M*(walshInverseDecodeTime M+count*(walshRegionalCountTime M+110)+185)+25)
      (fun _ out =>
        (∀ w : Fin M → Bool, out (dst+(walshWordIndex M w).val) = walshLocatorBitWord
          (walshRegionalTranslationGood Γ Q (Finset.range count) sites cap (walshVectorEquiv M w) 0)) ∧
        ∀ j, Outside dst (2^M) j → Outside scratch M j → out j = μ j) := by
  have hCall := oracleLightPhysicalRegionalAcceptTable_meets (d := d) (ctx := ctx) (scratch := scratch) Γ Q (Finset.range count) sites cap he
    (by omega) hDst hSpace (by omega) (by omega) hDstScratch
    (fuel := walshInverseDecodeTime M+count*(walshRegionalCountTime M+110)+150)
    (fun w mem frame => by
      have keep {base len : ℕ} (hD : Apart dst (2^M) base len) (hS : Apart scratch M base len)
          (i : ℕ) (hi : i < len) : mem (base+i) = μ (base+i) := by
        unfold Apart at hD hS
        apply frame <;> unfold Outside <;> omega
      have hp (j : ℕ) (hj : j < M) : mem (powers+j) = ((2^j : ℕ) : ℤ) :=
        (keep hDstPowers hApartPowers j hj).trans (hPowData j hj)
      have hm (i j : Fin M) : mem (matrix+i.val*M+j.val) = ((B i j).val : ℤ) := by
        have hBound : M*(i.val+1) ≤ M*M := Nat.mul_le_mul_left M (Nat.succ_le_of_lt i.isLt)
        rw [Nat.mul_succ,Nat.mul_comm M i.val] at hBound
        have hj := j.isLt
        rw [Nat.add_assoc,keep hDstMatrix hApartMatrix _ (by omega),← Nat.add_assoc]
        exact hMatrixData i j
      have hCtx' : Seg mem ctx [scratch,powers,M,matrix,count,rows] := by
        intro i hi
        exact (keep hDstCtx hApartCtx i (by simpa using hi)).trans (hContext i hi)
      have hMasks' (r : ℕ) (hr : r < count) (j : Fin M) :
          mem (mask r+j.val) =
            walshLocatorBitWord (decide ((binaryLocatorIndex M k Q) (.inl j) ∈ sites r)) :=
        (keep (hDstMasks r hr) (hApartMask r hr) j.val j.isLt).trans (hMask r hr j)
      have hRows' (r : ℕ) (hr : r < count) : Seg mem (rows+2*r) [mask r,cap r] := by
        intro i hi
        have hBound := Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt hr)
        rw [Nat.mul_succ] at hBound
        have hi' : i < 2 := by simpa using hi
        rw [Nat.add_assoc,keep hDstRows hApartRows _ (by omega),← Nat.add_assoc]
        exact hRecords r hr i hi
      exact oracleLightPhysicalRegionalAddress_meets (d := d+1) (ctx := ctx) (rows := rows) Γ Q B w sites mask cap hEval hCaps hCount
        (by omega) hDecoder hFactors hFactor hConvert hRankCode hRow hGood hInverse hPowersRoom
        hMatrixRoom hApartPowers hApartMatrix hp hm hCtx' hMasks' hRows' hCapWords hScratch
        hRows hCtx hApartRows hApartCtx hMaskRoom hApartMask hSpace hSix hPow hPowers hMatrix)
  exact hCall.mono (by rw [show
    walshInverseDecodeTime M+count*(walshRegionalCountTime M+110)+150+35 =
    walshInverseDecodeTime M+count*(walshRegionalCountTime M+110)+185 by omega])
    (fun _ _ h => h)

open Light in
/-- Select a highest-scoring candidate from a nonempty dense score array. -/
def oracleLightPhysicalRegionalBestBody : Stmt :=
  .for 3 (v 1)
    (.ite (M (v 0 +' v 2) <' M (v 0 +' v 3)) (.set 2 (v 3)) .skip) ;;
  .set 0 (v 2)

open Light in
theorem oracleLightPhysicalRegionalBest_meets
    {d entry ptr count : ℕ} {lim : Limits} {P : Program} {μ : ℕ → ℤ}
    (score : ℕ → ℕ) (he : P[entry]? = some oracleLightPhysicalRegionalBestBody)
    (hCount : 0 < count) (hRoom : ptr+count ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hScore : ∀ i < count, μ (ptr+i) = (score i : ℤ) ∧ (score i : ℤ) ≤ lim.word) :
    Meets lim P entry d [ptr,count] μ (50*count+20) (fun ret out =>
      ∃ best < count, ret = (best : ℤ) ∧ (∀ i < count, score i ≤ score best) ∧ out = μ) := by
  let state (j best : ℕ) := State.mk (frame [ptr,count,best,j]) μ
  let inv (j : ℕ) (σ : State) :=
    ∃ best : ℕ, best < count ∧ σ = state j best ∧ ∀ i < j, score i ≤ score best
  apply Meets.of_body he
  unfold oracleLightPhysicalRegionalBestBody
  refine Ends.next (50*count+10) (Ends.for inv count 40 ?_ ?_ ?_ ?_ (by omega) ?_) ?_
  · refine ⟨0,hCount,?_,by omega⟩
    congr 1
    funext i
    have hframe := frame_append_zeros [↑ptr,↑count] 2
    rw [Function.update_apply]
    by_cases hi : i = 3
    · subst i; rfl
    · simpa [state,hi] using congrFun hframe.symm i
  · intro j σ hj _ hInv
    obtain ⟨best,hBest,hState,hMax⟩ := hInv
    rw [hState]
    have hBestWord := hScore best hBest
    have hNewWord := hScore j hj
    have hAddr (i : ℕ) : ((ptr : ℤ)+(i : ℤ)).toNat = ptr+i := by omega
    have hKeep {winner : ℕ} (hw : winner < count) (hle : score j ≤ score winner)
        (hOld : score best ≤ score winner) :
        ∀ i < j+1, score i ≤ score winner := by
      intro i hi
      obtain hlt | rfl := Nat.lt_succ_iff_lt_or_eq.mp hi
      · exact (hMax i hlt).trans hOld
      · exact hle
    refine Ends.iteLast ?_ ?_ (by light_side [state,hAddr,hBestWord.1,hNewWord.1])
      (by light_time)
    · intro h
      have hlt : score best < score j := by
        exact_mod_cast (show (score best : ℤ) < score j by
          simpa [Cond.Holds,Expr.val,Op.eval,state,frame,hAddr,hBestWord.1,hNewWord.1] using h)
      refine Ends.setTo (j : ℤ) ?_ (by light_side [state]) (by light_time)
      refine ⟨?_,j,hj,?_,hKeep hj le_rfl hlt.le⟩
      · simp [frame,setLocal]
      · simp [state,setLocal,update_frame_setLocal]
    · intro h
      have hle : score j ≤ score best := by
        exact_mod_cast (show (score j : ℤ) ≤ score best by
          simpa [Cond.Holds,Expr.val,Op.eval,state,frame,hAddr,hBestWord.1,hNewWord.1,not_lt] using h)
      exact Ends.skip ⟨by simp [state,frame],best,hBest,
        by simp [state,update_frame_setLocal],hKeep hBest hle le_rfl⟩
  · intro σ _ hInv
    obtain ⟨best,hBest,hState,hMax⟩ := hInv
    rw [hState]
    exact Ends.setTo (best : ℤ) ⟨best,hBest,rfl,hMax,rfl⟩ (by light_side [state]) (by light_time)
  · intro j σ hj _ hInv
    obtain ⟨best,hBest,hState,_⟩ := hInv
    rw [hState]
    light_side [state]
  · light_time
  · light_time

/-- A scan may return any maximizing rank. Its residual has the same
contraction guarantee as the mathematical greedy selection. -/
theorem oracleLightPhysicalRegionalBest_contracts {Query : Type*} (alphabet : ℕ)
    (hAlphabet : 0 < alphabet) (requests : Finset Query)
    (accept : Query → Fin alphabet → Bool) (volume : ℕ)
    (hVolume : ∀ q ∈ requests, volume ≤ (Finset.univ.filter fun t => accept q t = true).card)
    (best : Fin alphabet)
    (hMax : ∀ t, (requests.filter fun q => accept q t = true).card ≤
      (requests.filter fun q => accept q best = true).card) :
    alphabet*(requests.filter fun q => !(accept q best)).card ≤
      (alphabet-volume)*requests.card := by
  let candidates := List.ofFn (fun t : Fin alphabet => t)
  let fallback : Fin alphabet := ⟨0,hAlphabet⟩
  have hAll (t : Fin alphabet) : t ∈ candidates := List.mem_ofFn.mpr ⟨t,rfl⟩
  have hGreedy := bestTranslation_covers_fraction candidates fallback hAll accept requests volume hVolume
  dsimp only at hGreedy
  rw [Fintype.card_fin] at hGreedy
  have hScore := hGreedy.trans (Nat.mul_le_mul_left alphabet
    (hMax (bestTranslation candidates fallback accept requests)))
  have hPart := Finset.card_filter_add_card_filter_not (s := requests) (p := fun q => accept q best = true)
  have hEq : (requests.filter fun q => ¬accept q best = true) =
      (requests.filter fun q => !(accept q best)) := by
    ext q
    cases hq : accept q best <;> simp [hq]
  rw [hEq] at hPart
  have hTotal := congrArg (alphabet * ·) hPart
  rw [Nat.mul_add] at hTotal
  rw [Nat.sub_mul]
  omega

open Light in
/-- Score a candidate by testing only uncovered requests. The caller
provides the request-indexed acceptance lookup and a live bitmap. -/
def oracleLightPhysicalRegionalScoreBody (pTest : ℕ) : Stmt :=
  .for 6 (v 1)
    (.ite (M (v 0 +' v 6) =' k 1)
      (.call pTest [v 6,v 2,v 3] 5 ;;
        .set 4 (v 4 +' v 5) ;;
        .set 5 (k 0)) .skip) ;;
  .set 0 (v 4)

open Light in
theorem oracleLightPhysicalRegionalScore_meets
    {d entry pTest active count shift ctx fuel : ℕ}
    {lim : Limits} {P : Program} {μ : ℕ → ℤ}
    (live accept : ℕ → Bool)
    (he : P[entry]? = some (oracleLightPhysicalRegionalScoreBody pTest))
    (hDepth : d < lim.depth)
    (hRoom : active+count ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hOne : 1 ≤ lim.word) (hShift : (shift : ℤ) ≤ lim.word) (hCtx : (ctx : ℤ) ≤ lim.word)
    (hLive : ∀ i < count, μ (active+i) = walshLocatorBitWord (live i))
    (hTest : ∀ i < count, live i = true →
      Meets lim P pTest (d+1) [i,shift,ctx] μ fuel
        (fun ret out => ret = walshLocatorBitWord (accept i) ∧ out = μ)) :
    Meets lim P entry d [active,count,shift,ctx] μ (count*(fuel+85)+20)
      (fun ret out => ret = (((Finset.range count).filter fun i => live i && accept i).card : ℤ) ∧
        out = μ) := by
  let score (j : ℕ) := ((Finset.range j).filter fun i => live i && accept i).card
  let state (j : ℕ) := State.mk (frame [active,count,shift,ctx,score j,0,j]) μ
  have hSmall (j : ℕ) : score j ≤ j := (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
  have hStep (j : ℕ) :
      score (j+1) = score j + if live j && accept j then 1 else 0 := by
    simp only [score, Finset.card_filter, Finset.sum_range_succ]
  apply Meets.of_body he
  unfold oracleLightPhysicalRegionalScoreBody
  refine Ends.next (count*(fuel+85)+10)
    (Ends.for (fun j σ => σ = state j) count (fuel+75) ?_ ?_ ?_ ?_ (by omega) ?_) ?_
  · change (⟨Function.update (frame [↑active,↑count,↑shift,↑ctx]) 6 0, μ⟩ : State) = state 0
    congr 1
    funext i
    have hFrame := frame_append_zeros [↑active,↑count,↑shift,↑ctx] 3
    rw [Function.update_apply]
    by_cases hi : i = 6
    · subst i; rfl
    · simpa [state,score,hi] using congrFun hFrame.symm i
  · rintro j σ hj _ rfl
    have hCell := hLive j hj
    have hAddress : ((active : ℤ)+(j : ℤ)).toNat = active+j := by omega
    have hBit : 0 ≤ walshLocatorBitWord (live j) ∧ walshLocatorBitWord (live j) ≤ 1 := by
      cases live j <;> decide
    refine Ends.iteLast ?_ ?_ (by light_side [state,hCell,hAddress]) (by light_time)
    · intro hc
      have hL : live j = true := by
        cases hh : live j <;>
          simp [state,Cond.Holds,Expr.val,Op.eval,frame,hCell,hAddress,walshLocatorBitWord,hh] at hc ⊢
      refine Ends.callToThen (hTest j hj hL) ?_ (by light_side [state]) (by omega) (by light_time)
      intro ret out ⟨hret,hmem⟩
      subst out ret
      have hB : 0 ≤ walshLocatorBitWord (accept j) ∧ walshLocatorBitWord (accept j) ≤ 1 := by
        cases accept j <;> decide
      have hNext : (score (j+1) : ℤ) = (score j : ℤ)+walshLocatorBitWord (accept j) := by
        rw [hStep]
        cases accept j <;> simp [hL,walshLocatorBitWord]
      have hBound := hSmall (j+1)
      refine Ends.next 12 (Ends.setTo (score (j+1) : ℤ) ?_
        (by light_side [state,← hNext]) (by light_time)) (by light_time)
      exact Ends.setTo 0 (by simp [state,setLocal,update_frame_setLocal])
        (by light_side) (by light_time)
    · intro hc
      have hL : live j = false := by
        cases hh : live j <;>
          simp [state,Cond.Holds,Expr.val,Op.eval,frame,hCell,hAddress,walshLocatorBitWord,hh] at hc ⊢
      have hNext : score (j+1) = score j := by simp [hStep,hL]
      exact Ends.skip (by simp [state,update_frame_setLocal,hNext])
  · rintro _ _ rfl
    have hb := hSmall count
    exact Ends.setTo (score count : ℤ) ⟨rfl,rfl⟩ (by light_side [state]) (by light_time)
  · rintro _ _ _ _ rfl
    light_side [state]
  · light_time
  · light_time

open Light in
/-- Dispatch request-indexed lookups through records holding the packed
address and the corresponding acceptance-table context. -/
def oracleLightPhysicalRegionalRequestTestBody (pTable : ℕ) : Stmt :=
  .call pTable [M (v 2 +' k 2 *' v 0),v 1,M (v 2 +' k 2 *' v 0 +' k 1)] 0

open Light in
theorem oracleLightPhysicalRegionalRequestTest_meets
    {d entry pTable req shift records addr ctx fuel : ℕ} {lim : Limits} {P : Program}
    {μ : ℕ → ℤ} (accept : Bool)
    (he : P[entry]? = some (oracleLightPhysicalRegionalRequestTestBody pTable))
    (hDepth : d < lim.depth)
    (hRecords : records+2*req+2 ≤ lim.space)
    (hData : Seg μ (records+2*req) [addr,ctx])
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hTwo : 2 ≤ lim.word)
    (hAddr : (addr : ℤ) ≤ lim.word) (hCtx : (ctx : ℤ) ≤ lim.word)
    (hShift : (shift : ℤ) ≤ lim.word)
    (hRead : Meets lim P pTable (d+1) [addr,shift,ctx] μ fuel
      (fun ret out => ret = walshLocatorBitWord accept ∧ out = μ)) :
    Meets lim P entry d [req,shift,records] μ (fuel+40)
      (fun ret out => ret = walshLocatorBitWord accept ∧ out = μ) := by
  have h0 : μ (records+2*req) = (addr : ℤ) := by simpa using hData 0 (by simp)
  have h1 : μ (records+2*req+1) = (ctx : ℤ) := hData 1 (by simp)
  have hZ0 : ((records : ℤ)+2*req).toNat = records+2*req := by omega
  have hZ1 : ((records : ℤ)+2*req+1).toNat = records+2*req+1 := by omega
  apply Meets.of_body he
  unfold oracleLightPhysicalRegionalRequestTestBody
  exact Ends.callTo hRead (fun _ _ h => h)
    (by light_side [h0,h1,hZ0,hZ1]) (by omega) (by light_time)

open Light in
/-- Build the full candidate score array for one greedy round. The
rank-ordered writer calls the score scan with one shift at a time. -/
theorem oracleLightPhysicalRegionalScoreTable_meets
    {d entry pScore pTest dst alphabet active count ctx fuel : ℕ}
    {lim : Limits} {P : Program} {μ : ℕ → ℤ}
    (live : ℕ → Bool) (accept : ℕ → ℕ → Bool)
    (he : P[entry]? = some (walshTranslationTableBody pScore))
    (hScore : P[pScore]? = some (oracleLightPhysicalRegionalScoreBody pTest))
    (hDepth : d+1 < lim.depth) (hDst : dst+alphabet ≤ lim.space)
    (hRoom : active+count ≤ lim.space) (hApart : Apart dst alphabet active count)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hCtx : (ctx : ℤ) ≤ lim.word) (hActiveWord : (active : ℤ) ≤ lim.word)
    (hLive : ∀ i < count, μ (active+i) = walshLocatorBitWord (live i))
    (hTest : ∀ shift < alphabet, ∀ i < count, live i = true →
      ∀ mem, SameOutside μ mem dst alphabet →
        Meets lim P pTest (d+2) [i,shift,ctx] mem fuel
          (fun ret out => ret = walshLocatorBitWord (accept shift i) ∧ out = mem)) :
    Meets lim P entry d [dst,alphabet,active,count,ctx] μ
      (alphabet*(count*(fuel+85)+55)+25)
      (fun _ out =>
        (∀ shift < alphabet, out (dst+shift) =
          (((Finset.range count).filter fun i => live i && accept shift i).card : ℤ)) ∧
        SameOutside μ out dst alphabet) := by
  let score (shift : ℕ) := ((Finset.range count).filter fun i => live i && accept shift i).card
  have hc (shift : ℕ) : score shift ≤ count := (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
  apply Meets.of_body he
  unfold walshTranslationTableBody
  let value (j : ℕ) : ℤ := score j
  let inv (j : ℕ) (mem : ℕ → ℤ) := mem = wrote μ dst value j
  refine Ends.next (alphabet*(count*(fuel+85)+55)+15)
    (Ends.forScratch [6] inv alphabet (count*(fuel+85)+45)
      (by simp [inv,wrote_zero]) ?_ ?_ (by intros; light_side) (by simp) (by simp)
      (by omega) ?_) ?_
  · intro shift loc mem hi hInv
    have hFrame : SameOutside μ mem dst alphabet := hInv.symm ▸ sameOutside_wrote (j := shift) hi.le
    have hShiftWord : (shift : ℤ) ≤ lim.word := by omega
    have hLive' (i : ℕ) (hi : i < count) : mem (active+i) = walshLocatorBitWord (live i) := by
      rw [hFrame _ (by unfold Apart at hApart; unfold Outside; omega)]
      exact hLive i hi
    have hCall := oracleLightPhysicalRegionalScore_meets (d := d+1) (ctx := ctx) live (accept shift)
      hScore hDepth hRoom hSpace hOne hShiftWord hCtx hLive'
      (fun i hi' h => hTest shift hi i hi' h mem hFrame)
    have hFit : (score shift : ℤ) ≤ lim.word := by have := hc shift; omega
    light_call hCall using value with ret out hpost
    obtain ⟨hrt,hMem⟩ := hpost
    change ret = value shift at hrt
    subst out ret
    light_store (dst+shift) (value shift) using value
    change Function.update mem (dst+shift) (value shift) = wrote μ dst value (shift+1)
    rw [hInv,wrote_succ]
  · intro loc mem hInv
    change mem = _ at hInv
    subst mem
    exact Ends.setTo 0 ⟨fun i hi => wrote_done (μ := μ) (dst := dst) (f := value) hi,
      sameOutside_wrote (μ := μ) (dst := dst) (f := value) (j := alphabet) le_rfl⟩
      (by light_side) (by light_time)
  · light_time
  · light_time

open Light in
/-- Produce scores and immediately select a maximizing candidate. -/
def oracleLightPhysicalRegionalSelectBody (pScores pBest : ℕ) : Stmt :=
  .call pScores [v 0,v 1,v 2,v 3,v 4] 5 ;;
  .call pBest [v 0,v 1] 0

open Light in
theorem oracleLightPhysicalRegionalSelect_meets
    {d entry pScores pScore pTest pBest dst alphabet active count ctx fuel : ℕ}
    {lim : Limits} {P : Program} {μ : ℕ → ℤ}
    (live : ℕ → Bool) (accept : ℕ → ℕ → Bool)
    (he : P[entry]? = some (oracleLightPhysicalRegionalSelectBody pScores pBest))
    (hScores : P[pScores]? = some (walshTranslationTableBody pScore))
    (hScore : P[pScore]? = some (oracleLightPhysicalRegionalScoreBody pTest))
    (hBest : P[pBest]? = some oracleLightPhysicalRegionalBestBody)
    (hDepth : d+2 < lim.depth) (hAlphabet : 0 < alphabet)
    (hDst : dst+alphabet ≤ lim.space)
    (hRoom : active+count ≤ lim.space) (hApart : Apart dst alphabet active count)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hCtx : (ctx : ℤ) ≤ lim.word) (hActiveWord : (active : ℤ) ≤ lim.word)
    (hLive : ∀ i < count, μ (active+i) = walshLocatorBitWord (live i))
    (hTest : ∀ shift < alphabet, ∀ i < count, live i = true →
      ∀ mem, SameOutside μ mem dst alphabet →
        Meets lim P pTest (d+3) [i,shift,ctx] mem fuel
          (fun ret out => ret = walshLocatorBitWord (accept shift i) ∧ out = mem)) :
    let score (shift : ℕ) := ((Finset.range count).filter fun i => live i && accept shift i).card
    Meets lim P entry d [dst,alphabet,active,count,ctx] μ
      (alphabet*(count*(fuel+85)+105)+100)
      (fun ret out => ∃ best < alphabet, ret = (best : ℤ) ∧
        (∀ shift < alphabet, score shift ≤ score best) ∧ SameOutside μ out dst alphabet) := by
  intro score
  have hRun := oracleLightPhysicalRegionalScoreTable_meets (d := d+1) live accept
    hScores hScore (by omega) hDst hRoom hApart hSpace hOne hCtx hActiveWord hLive hTest
  apply Meets.of_body he
  unfold oracleLightPhysicalRegionalSelectBody
  light_call hRun with ret out hPost
  obtain ⟨hLoaded,hFrame⟩ := hPost
  have hFit (i : ℕ) (hi : i < alphabet) : out (dst+i) = (score i : ℤ) ∧
      (score i : ℤ) ≤ lim.word := by
    have hBound : score i ≤ count := (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
    exact ⟨hLoaded i hi,by omega⟩
  have hFind := oracleLightPhysicalRegionalBest_meets (d := d+1) score hBest hAlphabet
    hDst hSpace hOne hFit
  refine Ends.callTo hFind ?_ (by light_side) (by omega) (by light_time)
  rintro _ _ ⟨best,hbest,hr,hm,rfl⟩
  exact ⟨best,hbest,hr,hm,hFrame⟩

open Light in
/-- Mark each request accepted by this shift as covered in place. -/
def oracleLightPhysicalRegionalResidualBody (pTest : ℕ) : Stmt :=
  .for 4 (v 1)
    (.ite (M (v 0 +' v 4) =' k 1)
      (.call pTest [v 4,v 2,v 3] 5 ;;
        .store (v 0 +' v 4) (k 1 -' v 5)) .skip) ;;
  .set 0 (k 0)

open Light in
theorem oracleLightPhysicalRegionalResidual_meets
    {d entry pTest active count shift ctx fuel : ℕ}
    {lim : Limits} {P : Program} {μ : ℕ → ℤ}
    (live accept : ℕ → Bool)
    (he : P[entry]? = some (oracleLightPhysicalRegionalResidualBody pTest))
    (hDepth : d < lim.depth)
    (hRoom : active+count ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hOne : 1 ≤ lim.word) (hShift : (shift : ℤ) ≤ lim.word) (hCtx : (ctx : ℤ) ≤ lim.word)
    (hLive : ∀ i < count, μ (active+i) = walshLocatorBitWord (live i))
    (hTest : ∀ i < count, live i = true → ∀ mem, SameOutside μ mem active count →
      Meets lim P pTest (d+1) [i,shift,ctx] mem fuel
        (fun ret out => ret = walshLocatorBitWord (accept i) ∧ out = mem)) :
    Meets lim P entry d [active,count,shift,ctx] μ (count*(fuel+90)+25)
      (fun ret out => ret = 0 ∧
        (∀ i < count, out (active+i) = walshLocatorBitWord (live i && !(accept i))) ∧
        SameOutside μ out active count) := by
  let value (i : ℕ) := walshLocatorBitWord (live i && !(accept i))
  let inv (j : ℕ) (mem : ℕ → ℤ) := mem = wrote μ active value j
  apply Meets.of_body he
  unfold oracleLightPhysicalRegionalResidualBody
  refine Ends.next (count*(fuel+90)+15)
    (Ends.forScratch [5] inv count (fuel+80) (by simp [inv,wrote_zero]) ?_ ?_
      (by intros; light_side) (by simp) (by simp) (by omega) ?_) ?_
  · intro i loc mem hi hInv
    have hFrame : SameOutside μ mem active count := hInv.symm ▸ sameOutside_wrote (j := i) hi.le
    have hCell : mem (active+i) = walshLocatorBitWord (live i) := by
      rw [hInv,wrote_rest (by unfold Outside; omega)]
      exact hLive i hi
    have hAddress : ((active : ℤ)+(i : ℤ)).toNat = active+i := by omega
    have hBit : 0 ≤ walshLocatorBitWord (live i) ∧ walshLocatorBitWord (live i) ≤ 1 := by
      cases live i <;> decide
    refine Ends.iteLast ?_ ?_ (by light_side [hCell,hAddress]) (by light_time)
    · intro hc
      have hL : live i = true := by
        cases hh : live i <;>
          simp [Cond.Holds,Expr.val,Op.eval,frame,hCell,hAddress,walshLocatorBitWord,hh] at hc ⊢
      light_call (hTest i hi hL mem hFrame) with ret out hPost
      obtain ⟨hr,hm⟩ := hPost
      subst out ret
      have hVal : 1 - walshLocatorBitWord (accept i) = value i := by
        cases ha : accept i <;> simp [value,hL,ha,walshLocatorBitWord]
      have hFit : 0 ≤ value i ∧ value i ≤ 1 := by
        unfold value walshLocatorBitWord
        split <;> omega
      light_store (active+i) (value i) using hVal
      change Function.update mem (active+i) (value i) = wrote μ active value (i+1)
      rw [hInv,wrote_succ]
    · intro hc
      have hL : live i = false := by
        cases hh : live i <;>
          simp [Cond.Holds,Expr.val,Op.eval,frame,hCell,hAddress,walshLocatorBitWord,hh] at hc ⊢
      have hV : mem (active+i) = value i := by simp [hCell,value,hL]
      exact Ends.skip (by
        change mem = wrote μ active value (i+1)
        rw [← wrote_succ,← hInv,← hV]
        exact (Function.update_eq_self _ _).symm)
  · intro _ mem hInv
    change mem = _ at hInv
    subst mem
    exact Ends.setTo 0 ⟨rfl,fun _ hi => wrote_done (μ := μ) (dst := active) (f := value) hi,
      sameOutside_wrote (μ := μ) (dst := active) (f := value) (j := count) le_rfl⟩
      (by light_side) (by light_time)
  · light_time
  · light_time

open Light in
/-- Select a shift, update the live bitmap, and return the selected rank. -/
def oracleLightPhysicalRegionalRoundBody (pSelect pResidual : ℕ) : Stmt :=
  .call pSelect [v 0,v 1,v 2,v 3,v 4] 5 ;;
  .call pResidual [v 2,v 3,v 5,v 4] 6 ;;
  .set 0 (v 5)

open Light in
theorem oracleLightPhysicalRegionalRound_meets
    {d entry pSelect pResidual dst alphabet active count ctx selectTime residualTime : ℕ}
    {lim : Limits} {P : Program} {μ : ℕ → ℤ}
    (live : ℕ → Bool) (accept : ℕ → ℕ → Bool)
    (he : P[entry]? = some (oracleLightPhysicalRegionalRoundBody pSelect pResidual))
    (hDepth : d < lim.depth) (hDst : dst+alphabet ≤ lim.space)
    (hRoom : active+count ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hCtx : (ctx : ℤ) ≤ lim.word)
    (hSelect : Meets lim P pSelect (d+1) [dst,alphabet,active,count,ctx] μ selectTime
      (fun ret out => ∃ best < alphabet, ret = (best : ℤ) ∧
        (∀ shift < alphabet, ((Finset.range count).filter fun i => live i && accept shift i).card ≤
          ((Finset.range count).filter fun i => live i && accept best i).card) ∧
        SameOutside μ out dst alphabet))
    (hResidual : ∀ best < alphabet, ∀ mem, SameOutside μ mem dst alphabet →
      Meets lim P pResidual (d+1) [active,count,best,ctx] mem residualTime
        (fun ret out => ret = 0 ∧
          (∀ i < count, out (active+i) = walshLocatorBitWord (live i && !(accept best i))) ∧
          SameOutside mem out active count)) :
    Meets lim P entry d [dst,alphabet,active,count,ctx] μ (selectTime+residualTime+40)
      (fun ret out => ∃ best < alphabet, ret = (best : ℤ) ∧
        (∀ shift < alphabet, ((Finset.range count).filter fun i => live i && accept shift i).card ≤
          ((Finset.range count).filter fun i => live i && accept best i).card) ∧
        (∀ i < count, out (active+i) = walshLocatorBitWord (live i && !(accept best i))) ∧
        ∀ j, Outside dst alphabet j → Outside active count j → out j = μ j) := by
  apply Meets.of_body he
  unfold oracleLightPhysicalRegionalRoundBody
  light_call hSelect with ret mem hPost
  obtain ⟨best,hBest,hr,hMax,hFrame⟩ := hPost
  subst ret
  have hFit : (best : ℤ) ≤ lim.word := by omega
  light_call (hResidual best hBest mem hFrame) with res out hPost
  obtain ⟨_,hLive,hKeep⟩ := hPost
  exact Ends.setTo (best : ℤ) ⟨best,hBest,rfl,hMax,hLive,
    fun j hd ha => (hKeep j ha).trans (hFrame j hd)⟩ (by light_side) (by light_time)

open Light in
/-- Record the selected rank from each scheduled greedy round. -/
def oracleLightPhysicalRegionalCoverBody (pRound : ℕ) : Stmt :=
  .for 7 (v 6)
    (.call pRound [v 0,v 1,v 2,v 3,v 4] 8 ;;
      .store (v 5 +' v 7) (v 8)) ;;
  .set 0 (v 6)

/-- A request survives precisely when no shift in the recorded prefix
accepts it. -/
def oracleLightPhysicalRegionalLive
    (initial : ℕ → Bool) (accept : ℕ → ℕ → Bool) (shifts : List ℕ) (i : ℕ) : Bool :=
  initial i && shifts.all (fun shift => !(accept shift i))

open Light in
theorem oracleLightPhysicalRegionalCover_meets
    {d entry pRound dst alphabet active count ctx output rounds fuel : ℕ}
    {lim : Limits} {P : Program} {μ : ℕ → ℤ}
    (initial : ℕ → Bool) (accept : ℕ → ℕ → Bool)
    (he : P[entry]? = some (oracleLightPhysicalRegionalCoverBody pRound))
    (hDepth : d < lim.depth)
    (hDst : dst+alphabet ≤ lim.space) (hActive : active+count ≤ lim.space)
    (hOutput : output+rounds ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hCtx : (ctx : ℤ) ≤ lim.word)
    (hOutputDst : Apart output rounds dst alphabet) (hOutputActive : Apart output rounds active count)
    (hInit : ∀ i < count, μ (active+i) = walshLocatorBitWord (initial i))
    (hRound : ∀ shifts : List ℕ, ∀ mem,
      (∀ i < count, mem (active+i) =
        walshLocatorBitWord (oracleLightPhysicalRegionalLive initial accept shifts i)) →
      (∀ j, Outside dst alphabet j → Outside active count j → Outside output rounds j → mem j = μ j) →
      Meets lim P pRound (d+1) [dst,alphabet,active,count,ctx] mem fuel
        (fun ret out => ∃ best < alphabet, ret = (best : ℤ) ∧
          (∀ shift < alphabet, ((Finset.range count).filter fun i =>
            oracleLightPhysicalRegionalLive initial accept shifts i && accept shift i).card ≤
            ((Finset.range count).filter fun i =>
            oracleLightPhysicalRegionalLive initial accept shifts i && accept best i).card) ∧
          (∀ i < count, out (active+i) = walshLocatorBitWord
            (oracleLightPhysicalRegionalLive initial accept shifts i && !(accept best i))) ∧
          ∀ j, Outside dst alphabet j → Outside active count j → out j = mem j)) :
    Meets lim P entry d [dst,alphabet,active,count,ctx,output,rounds] μ (rounds*(fuel+40)+25)
      (fun ret out => ret = (rounds : ℤ) ∧ ∃ shifts : List ℕ, shifts.length = rounds ∧
        (∀ i : Fin shifts.length, out (output+i.val) = (shifts.get i : ℤ) ∧ shifts.get i < alphabet) ∧
        (∀ i : Fin shifts.length, ∀ candidate < alphabet,
          ((Finset.range count).filter fun q =>
            oracleLightPhysicalRegionalLive initial accept (shifts.take i.val) q && accept candidate q).card ≤
          ((Finset.range count).filter fun q =>
            oracleLightPhysicalRegionalLive initial accept (shifts.take i.val) q && accept (shifts.get i) q).card) ∧
        (∀ i < count, out (active+i) =
          walshLocatorBitWord (oracleLightPhysicalRegionalLive initial accept shifts i)) ∧
        ∀ j, Outside dst alphabet j → Outside active count j → Outside output rounds j → out j = μ j) := by
  let live := oracleLightPhysicalRegionalLive initial accept
  let good (shifts : List ℕ) :=
    ∀ i : Fin shifts.length, ∀ candidate < alphabet,
      ((Finset.range count).filter fun q => live (shifts.take i.val) q && accept candidate q).card ≤
      ((Finset.range count).filter fun q => live (shifts.take i.val) q && accept (shifts.get i) q).card
  let inv (j : ℕ) (mem : ℕ → ℤ) := ∃ shifts : List ℕ, shifts.length = j ∧
    (∀ i : Fin shifts.length, mem (output+i.val) = (shifts.get i : ℤ) ∧ shifts.get i < alphabet) ∧
    good shifts ∧ (∀ i < count, mem (active+i) = walshLocatorBitWord (live shifts i)) ∧
    ∀ j, Outside dst alphabet j → Outside active count j → Outside output rounds j → mem j = μ j
  have hInv : inv 0 μ := by
    refine ⟨[],rfl,fun i => Fin.elim0 i,fun i => Fin.elim0 i,?_,fun _ _ _ _ => rfl⟩
    simpa [live,oracleLightPhysicalRegionalLive] using hInit
  apply Meets.of_body he
  unfold oracleLightPhysicalRegionalCoverBody
  refine Ends.next (rounds*(fuel+40)+15)
    (Ends.forScratch [8] inv rounds (fuel+30) hInv ?_ ?_ (by intros; light_side)
      (by simp) (by simp) (by omega) ?_) ?_
  · intro j loc mem hj hPrev
    obtain ⟨shifts,hLen,hWrites,hGood,hLive,hFrame⟩ := hPrev
    light_call (hRound shifts mem hLive hFrame) with ret out hPost
    obtain ⟨best,hBest,hr,hMax,hBitmap,hKeep⟩ := hPost
    subst ret
    have hFit : (best : ℤ) ≤ lim.word := by omega
    light_store (output+j) (best : ℤ)
    change inv (j+1) (Function.update out (output+j) (best : ℤ))
    have hLen' : (shifts ++ [best]).length = j+1 := by simp [hLen]
    refine ⟨shifts ++ [best],hLen',?_,?_,?_,?_⟩
    · intro i
      by_cases hi : i.val < shifts.length
      · have hOld := hWrites ⟨i.val,hi⟩
        have hD : Outside dst alphabet (output+i.val) := by
          unfold Apart at hOutputDst; unfold Outside
          omega
        have hA : Outside active count (output+i.val) := by
          unfold Apart at hOutputActive; unfold Outside
          omega
        rw [Function.update_of_ne (by omega),hKeep _ hD hA]
        simpa only [List.get_eq_getElem,List.getElem_append_left hi] using hOld
      · have hIj : i.val = j := by have := i.isLt; omega
        have hGet : (shifts ++ [best]).get i = best := by simp [List.get_eq_getElem,List.getElem_append_right,hi,hIj,hLen]
        rw [hIj,Function.update_self,hGet]
        exact ⟨rfl,hBest⟩
    · intro i candidate hc
      by_cases hi : i.val < shifts.length
      · have hOld := hGood ⟨i.val,hi⟩ candidate hc
        simpa only [List.take_append_of_le_length hi.le,List.get_eq_getElem,List.getElem_append_left hi] using hOld
      · have hIj : i.val = shifts.length := by have := i.isLt; omega
        have hGet : (shifts ++ [best]).get i = best := by simp [List.get_eq_getElem,List.getElem_append_right,hi,hIj]
        have hTake : (shifts ++ [best]).take i.val = shifts := by simp [hIj]
        simpa only [hGet,hTake] using hMax candidate hc
    · intro i hi
      rw [Function.update_of_ne (by unfold Apart at hOutputActive; omega),hBitmap i hi]
      simp [live,oracleLightPhysicalRegionalLive,Bool.and_assoc]
    · intro i hd ha ho
      rw [Function.update_of_ne (by unfold Outside at ho; omega),hKeep _ hd ha,hFrame _ hd ha ho]
  · intro loc mem h
    exact Ends.setTo (rounds : ℤ) ⟨rfl,h⟩ (by light_side) (by light_time)
  · light_time
  · light_time

open Light in
/-- Run the greedy cover using the native scoring, selection and bitmap
update procedures. Request testing sees only the immutable request data. -/
theorem oracleLightPhysicalRegionalCoverConcrete_meets
    {d entry pRound pSelect pResidual pScores pScore pBest pTest
      dst alphabet active count ctx output rounds testTime : ℕ}
    {lim : Limits} {P : Program} {μ : ℕ → ℤ}
    (initial : ℕ → Bool) (accept : ℕ → ℕ → Bool)
    (he : P[entry]? = some (oracleLightPhysicalRegionalCoverBody pRound))
    (hRoundCode : P[pRound]? = some (oracleLightPhysicalRegionalRoundBody pSelect pResidual))
    (hSelectCode : P[pSelect]? = some (oracleLightPhysicalRegionalSelectBody pScores pBest))
    (hResidualCode : P[pResidual]? = some (oracleLightPhysicalRegionalResidualBody pTest))
    (hScoresCode : P[pScores]? = some (walshTranslationTableBody pScore))
    (hScoreCode : P[pScore]? = some (oracleLightPhysicalRegionalScoreBody pTest))
    (hBestCode : P[pBest]? = some oracleLightPhysicalRegionalBestBody)
    (hDepth : d+4 < lim.depth) (hAlphabet : 0 < alphabet)
    (hDst : dst+alphabet ≤ lim.space) (hActive : active+count ≤ lim.space)
    (hOutput : output+rounds ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hOne : 1 ≤ lim.word) (hCtx : (ctx : ℤ) ≤ lim.word)
    (hOutputDst : Apart output rounds dst alphabet) (hOutputActive : Apart output rounds active count)
    (hDstActive : Apart dst alphabet active count)
    (hInit : ∀ i < count, μ (active+i) = walshLocatorBitWord (initial i))
    (hTest : ∀ depth ≤ d+5, ∀ i < count, ∀ shift < alphabet, ∀ mem,
      (∀ j, Outside dst alphabet j → Outside active count j → Outside output rounds j → mem j = μ j) →
      Meets lim P pTest depth [i,shift,ctx] mem testTime
        (fun ret out => ret = walshLocatorBitWord (accept shift i) ∧ out = mem)) :
    let roundTime := alphabet*(count*(testTime+85)+105)+100+(count*(testTime+90)+25)+40
    Meets lim P entry d [dst,alphabet,active,count,ctx,output,rounds] μ
      (rounds*(roundTime+40)+25)
      (fun ret out => ret = (rounds : ℤ) ∧ ∃ shifts : List ℕ, shifts.length = rounds ∧
        (∀ i : Fin shifts.length, out (output+i.val) = (shifts.get i : ℤ) ∧ shifts.get i < alphabet) ∧
        (∀ i : Fin shifts.length, ∀ candidate < alphabet,
          ((Finset.range count).filter fun q =>
            oracleLightPhysicalRegionalLive initial accept (shifts.take i.val) q && accept candidate q).card ≤
          ((Finset.range count).filter fun q =>
            oracleLightPhysicalRegionalLive initial accept (shifts.take i.val) q && accept (shifts.get i) q).card) ∧
        (∀ i < count, out (active+i) =
          walshLocatorBitWord (oracleLightPhysicalRegionalLive initial accept shifts i)) ∧
        ∀ j, Outside dst alphabet j → Outside active count j → Outside output rounds j → out j = μ j) := by
  intro roundTime
  refine oracleLightPhysicalRegionalCover_meets (d := d) (ctx := ctx) initial accept he (by omega)
    hDst hActive hOutput hSpace hCtx hOutputDst hOutputActive hInit ?_
  intro shifts mem hLive hFrame
  let live := oracleLightPhysicalRegionalLive initial accept shifts
  have hSel := oracleLightPhysicalRegionalSelect_meets (d := d+2) (ctx := ctx) live accept
    hSelectCode hScoresCode hScoreCode hBestCode (by omega) hAlphabet hDst hActive hDstActive
    hSpace hOne hCtx (by omega) hLive (fun shift hs i hi _ mem' hm =>
      hTest (d+5) le_rfl i hi shift hs mem'
        (fun j hd ha ho => (hm j hd).trans (hFrame j hd ha ho)))
  refine oracleLightPhysicalRegionalRound_meets (d := d+1) (ctx := ctx) live accept hRoundCode
    (by omega) hDst hActive hSpace hCtx hSel ?_
  intro best hBest mid hMid
  have hLive' (i : ℕ) (hi : i < count) :
      mid (active+i) = walshLocatorBitWord (live i) := by
    rw [hMid _ (by unfold Apart at hDstActive; unfold Outside; omega)]
    exact hLive i hi
  exact oracleLightPhysicalRegionalResidual_meets (d := d+2) (ctx := ctx) live (accept best)
    hResidualCode (by omega) hActive hSpace hOne (by omega) hCtx hLive'
    (fun i hi _ mem' hm => hTest (d+3) (by omega) i hi best hBest mem'
      (fun j hd ha ho => (hm j ha).trans ((hMid j hd).trans (hFrame j hd ha ho))))

/-- The recorded maximizing trace covers every initially live request
after the same number of rounds as the abstract greedy construction. -/
theorem oracleLightPhysicalRegionalTrace_covers
    {alphabet count volume bits : ℕ} (initial : ℕ → Bool) (accept : ℕ → ℕ → Bool)
    (shifts : List ℕ) (hVol : 0 < volume) (hAV : volume ≤ alphabet)
    (hCount : count < 2^bits)
    (hLen : shifts.length = translationCoverRounds alphabet volume bits)
    (hShift : ∀ i : Fin shifts.length, shifts.get i < alphabet)
    (hVolReq : ∀ i < count, initial i = true →
      volume ≤ (Finset.univ.filter fun t : Fin alphabet => accept t.val i = true).card)
    (hMax : ∀ i : Fin shifts.length, ∀ t < alphabet,
      ((Finset.range count).filter fun q =>
        oracleLightPhysicalRegionalLive initial accept (shifts.take i.val) q && accept t q).card ≤
      ((Finset.range count).filter fun q =>
        oracleLightPhysicalRegionalLive initial accept (shifts.take i.val) q && accept (shifts.get i) q).card) :
    ∀ i < count, initial i = true → ∃ shift ∈ shifts, accept shift i = true := by
  let live (j : ℕ) := (Finset.range count).filter
    (fun q => oracleLightPhysicalRegionalLive initial accept (shifts.take j) q = true)
  let ratio : ℚ := ((alphabet-volume : ℕ) : ℚ)/alphabet
  have hAlpha : 0 < alphabet := hVol.trans_le hAV
  have hAlphaQ : (0 : ℚ) < alphabet := by exact_mod_cast hAlpha
  have hRatio : 0 ≤ ratio := by unfold ratio; positivity
  have hStep (j : ℕ) (hj : j < shifts.length) : ((live (j+1)).card : ℚ) ≤ ratio*(live j).card := by
    let ix : Fin shifts.length := ⟨j,hj⟩
    let best : Fin alphabet := ⟨shifts.get ix,hShift ix⟩
    have hlive : live (j+1) = (live j).filter (fun q => !accept best.val q) := by
      ext q
      simp only [live,Finset.mem_filter,oracleLightPhysicalRegionalLive,
        List.take_succ_eq_append_getElem hj,List.all_append,List.all_cons,List.all_nil,
        Bool.and_true,Bool.and_eq_true_iff,List.get_eq_getElem,best,ix,and_assoc]

    have hVolume (q : ℕ) (hq : q ∈ live j) :
        volume ≤ (Finset.univ.filter fun t : Fin alphabet => accept t.val q = true).card := by
      have hh := Finset.mem_filter.mp hq
      have hi : initial q = true := (Bool.and_eq_true_iff.mp hh.2).1
      exact hVolReq q (Finset.mem_range.mp hh.1) hi
    have hScore (t : Fin alphabet) :
        ((live j).filter fun q => accept t.val q = true).card =
        ((Finset.range count).filter fun q =>
          oracleLightPhysicalRegionalLive initial accept (shifts.take j) q && accept t.val q).card := by
      congr 1
      ext q
      simp [live,and_assoc]
    have hc := oracleLightPhysicalRegionalBest_contracts alphabet hAlpha (live j)
      (fun q t => accept t.val q) volume hVolume best (fun t => by
        rw [hScore t,hScore best]
        exact hMax ix t.val t.isLt)
    rw [hlive]
    unfold ratio
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hAlphaQ).mpr
    rw [mul_comm ((↑((live j).filter fun q => !accept best.val q).card : ℚ))]
    exact_mod_cast hc
  have hIter (j : ℕ) (hj : j ≤ shifts.length) : ((live j).card : ℚ) ≤ ratio^j*count := by
    induction j with
    | zero =>
      simp only [pow_zero,one_mul]
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
    | succ j ih =>
      calc
        _ ≤ ratio*(live j).card := hStep j (by omega)
        _ ≤ ratio*(ratio^j*count) := mul_le_mul_of_nonneg_left (ih (by omega)) hRatio
        _ = _ := by rw [pow_succ]; ring
  have hLast := (hIter shifts.length le_rfl).trans_lt
    (by rw [hLen]; exact translationCoverRounds_suffice alphabet volume bits count hVol hAV hCount)
  have hEmpty : (live shifts.length).card = 0 := by
    have hNat : (live shifts.length).card < 1 := by exact_mod_cast hLast
    omega
  intro i hi hInitial
  by_contra h
  have hAll : shifts.all (fun shift => !(accept shift i)) = true := by
    rw [List.all_eq_true]
    intro shift hs
    cases ha : accept shift i
    · rfl
    · exact (h ⟨shift,hs,ha⟩).elim
  have hMem : i ∈ live shifts.length := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr hi,?_⟩
    simp only [oracleLightPhysicalRegionalLive,List.take_length,hInitial,hAll,Bool.and_true]
  exact (Nat.ne_of_gt (Finset.card_pos.mpr ⟨i,hMem⟩)) hEmpty

open Light in
/-- The request dispatch and shifted acceptance lookup together provide
the read-only test called by both phases of each greedy round. -/
theorem oracleLightPhysicalRegionalRequestLookup_meets
    {lim : Limits} {P : Program}
    {d entry pTable pXor M k powers table ctx records req : ℕ} {μ : ℕ → ℤ}
    {Region : Type*} (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Q : WalshBandBlock M k)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (cap : Region → ℕ)
    (word : Fin M → Bool) (shift : Fin M → ZMod 2)
    (he : P[entry]? = some (oracleLightPhysicalRegionalRequestTestBody pTable))
    (ht : P[pTable]? = some (oracleLightPhysicalRegionalTableTestBody pXor))
    (hx : P[pXor]? = some walshMiddleXorBody) (hDepth : d+1 < lim.depth)
    (hPowers : ∀ i < M, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hPowersRegion : powers+M ≤ lim.space) (hTableRegion : table+2^M ≤ lim.space)
    (hCtx : ctx+3 ≤ lim.space) (hM : μ ctx = (M : ℤ)) (hP : μ (ctx+1) = (powers : ℤ))
    (hT : μ (ctx+2) = (table : ℤ))
    (hRecords : records+2*req+2 ≤ lim.space)
    (hRecord : Seg μ (records+2*req) [(walshWordIndex M word).val,ctx])
    (hTable : ∀ w : Fin M → Bool, μ (table+(walshWordIndex M w).val) =
      walshLocatorBitWord (walshRegionalTranslationGood Γ Q regions sites cap (walshVectorEquiv M w) 0))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hThree : 3 ≤ lim.word)
    (hPow : ((2^M : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P entry d [req,(walshWordIndex M (fun i => walshBitEquiv.symm (shift i))).val,records] μ
      (80*M+115) (fun ret out => ret = walshLocatorBitWord
        (walshRegionalTranslationGood Γ Q regions sites cap (walshVectorEquiv M word) shift) ∧ out = μ) := by
  have hAddr := (walshWordIndex M word).isLt
  have hShift := (walshWordIndex M (fun i => walshBitEquiv.symm (shift i))).isLt
  have hLookup := oracleLightPhysicalRegionalTableTest_meets (d := d+1)
    Γ Q regions sites cap word shift ht hx hDepth hPowers hPowersRegion hTableRegion hCtx hM hP hT
    hTable hSpace hThree hPow
  have hRun := oracleLightPhysicalRegionalRequestTest_meets (ctx := ctx)
    _ he (by omega) hRecords hRecord hSpace (by omega) (by omega) (by omega) (by omega) hLookup
  exact hRun.mono (by omega) fun _ _ h => h

/-- The loaded driver may execute extra rounds after all requests are
covered. Its first alphabet-many ranks already cover every request:
while a request survives, a previously selected rank has zero score. -/
theorem oracleLightPhysicalRegionalTrace_prefix_covers
    {alphabet count : ℕ} (initial : ℕ → Bool) (accept : ℕ → ℕ → Bool)
    (shifts : List ℕ)
    (hShift : ∀ i : Fin shifts.length, shifts.get i < alphabet)
    (hMax : ∀ i : Fin shifts.length, ∀ t < alphabet,
      ((Finset.range count).filter fun q =>
        oracleLightPhysicalRegionalLive initial accept (shifts.take i.val) q && accept t q).card ≤
      ((Finset.range count).filter fun q =>
        oracleLightPhysicalRegionalLive initial accept (shifts.take i.val) q && accept (shifts.get i) q).card)
    (hCover : ∀ i < count, initial i = true → ∃ s ∈ shifts, accept s i = true) :
    ∀ i < count, initial i = true → ∃ s ∈ shifts.take alphabet, accept s i = true := by
  intro q hq hInit
  by_cases hLen : shifts.length ≤ alphabet
  · rw [List.take_of_length_le hLen]
    exact hCover q hq hInit
  · have hLong : alphabet ≤ shifts.length := by omega
    by_contra hMiss
    have hPrefix (s : ℕ) (hs : s ∈ shifts.take alphabet) : accept s q = false :=
      Bool.eq_false_iff.mpr (fun ha => hMiss ⟨s,hs,ha⟩)
    let ix (i : Fin alphabet) : Fin shifts.length := ⟨i.val,i.isLt.trans_le hLong⟩
    let rank (i : Fin alphabet) : Fin alphabet := ⟨shifts.get (ix i),hShift (ix i)⟩
    have hPrefixGet (i : Fin alphabet) : shifts.get (ix i) ∈ shifts.take alphabet := by
      have hi : i.val < (shifts.take alphabet).length := by
        rw [List.length_take,min_eq_left hLong]; exact i.isLt
      simpa only [List.get_eq_getElem,List.getElem_take] using
        List.getElem_mem (l := shifts.take alphabet) hi
    obtain ⟨target,hTarget,hAccept⟩ := hCover q hq hInit
    obtain ⟨t,ht⟩ := List.mem_iff_get.mp hTarget
    have hTargetBound : target < alphabet := ht ▸ hShift t
    have hLivePrefix (i : Fin alphabet) :
        oracleLightPhysicalRegionalLive initial accept (shifts.take i.val) q = true := by
      unfold oracleLightPhysicalRegionalLive
      rw [hInit,Bool.true_and,List.all_eq_true]
      intro s hs
      have hs' : s ∈ (shifts.take alphabet).take i.val := by
        rw [List.take_take,min_eq_left i.isLt.le]
        exact hs
      rw [hPrefix s (List.mem_of_mem_take hs')]
      rfl
    have hPositive (i : Fin alphabet) :
        0 < ((Finset.range count).filter fun r =>
          oracleLightPhysicalRegionalLive initial accept (shifts.take i.val) r &&
            accept (rank i).val r).card := by
      apply lt_of_lt_of_le _ (hMax (ix i) target hTargetBound)
      apply Finset.card_pos.mpr
      refine ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq,?_⟩⟩
      change (oracleLightPhysicalRegionalLive initial accept (shifts.take i.val) q && accept target q) = true
      simp only [hLivePrefix i,hAccept,Bool.and_true]
    have hDistinct {i j : Fin alphabet} (hij : i < j) : rank i ≠ rank j := by
      intro he
      obtain ⟨r,hr⟩ := Finset.card_pos.mp (hPositive j)
      have hBoth := Bool.and_eq_true_iff.mp (Finset.mem_filter.mp hr).2
      have hi : i.val < (shifts.take j.val).length := by
        rw [List.length_take,min_eq_left (j.isLt.le.trans hLong)]
        exact hij
      have hMember : (rank i).val ∈ shifts.take j.val := by
        simpa only [rank,List.get_eq_getElem,List.getElem_take] using
          List.getElem_mem (l := shifts.take j.val) hi
      have hAll := (Bool.and_eq_true_iff.mp hBoth.1).2
      have hOff := List.all_eq_true.mp hAll _ hMember
      rw [he,hBoth.2] at hOff
      contradiction
    have hInjective : Function.Injective rank := by
      intro i j he
      rcases lt_trichotomy i j with hh | rfl | hh
      · exact (hDistinct hh he).elim
      · rfl
      · exact (hDistinct hh he.symm).elim
    have hSurjective := (Finite.injective_iff_surjective (f := rank)).mp hInjective
    obtain ⟨i,hi⟩ := hSurjective ⟨target,hTargetBound⟩
    have heq : shifts.get (ix i) = target := congrArg Fin.val hi
    exact hMiss ⟨target,heq ▸ hPrefixGet i,hAccept⟩

open Light in
/-- The concrete cover driver with its request test discharged by loaded catalog records. -/
theorem oracleLightPhysicalRegionalCoverLoaded_meets
    {d entry pRound pSelect pResidual pScores pScore pBest pTest pTable pXor M k
      dst active count records output rounds powers volume bits : ℕ}
    {lim : Limits} {P : Program} {μ : ℕ → ℤ}
    {Region : Type*} (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (block : ℕ → WalshBandBlock M k) (word : ℕ → Fin M → Bool)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (cap : Region → ℕ)
    (initial : ℕ → Bool) (ctx table : ℕ → ℕ)
    (he : P[entry]? = some (oracleLightPhysicalRegionalCoverBody pRound))
    (hRoundCode : P[pRound]? = some (oracleLightPhysicalRegionalRoundBody pSelect pResidual))
    (hSelectCode : P[pSelect]? = some (oracleLightPhysicalRegionalSelectBody pScores pBest))
    (hResidualCode : P[pResidual]? = some (oracleLightPhysicalRegionalResidualBody pTest))
    (hScoresCode : P[pScores]? = some (walshTranslationTableBody pScore))
    (hScoreCode : P[pScore]? = some (oracleLightPhysicalRegionalScoreBody pTest))
    (hBestCode : P[pBest]? = some oracleLightPhysicalRegionalBestBody)
    (hTestCode : P[pTest]? = some (oracleLightPhysicalRegionalRequestTestBody pTable))
    (hTableCode : P[pTable]? = some (oracleLightPhysicalRegionalTableTestBody pXor))
    (hXor : P[pXor]? = some walshMiddleXorBody)
    (hDepth : d+6 < lim.depth)
    (hDst : dst+2^M ≤ lim.space) (hActive : active+count ≤ lim.space)
    (hOutput : output+rounds ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hThree : 3 ≤ lim.word) (hRecords : records+2*count ≤ lim.space)
    (hOutputDst : Apart output rounds dst (2^M)) (hOutputActive : Apart output rounds active count)
    (hDstActive : Apart dst (2^M) active count)
    (hInit : ∀ i < count, μ (active+i) = walshLocatorBitWord (initial i))
    (hPowersRegion : powers+M ≤ lim.space)
    (hCtxRegion : ∀ i < count, ctx i+3 ≤ lim.space)
    (hTableRegion : ∀ i < count, table i+2^M ≤ lim.space)
    (hReadOnly : ∀ j ∈ (Finset.range (2*count)).image (records+·) ∪
      (Finset.range M).image (powers+·) ∪
      (Finset.range count).biUnion (fun i => (Finset.range 3).image (ctx i+·) ∪
        (Finset.range (2^M)).image (table i+·)),
      Outside dst (2^M) j ∧ Outside active count j ∧ Outside output rounds j)
    (hPowerData : ∀ j < M, μ (powers+j) = ((2^j : ℕ) : ℤ))
    (hCtxData : ∀ i < count, Seg μ (ctx i) [M,powers,table i])
    (hReqData : ∀ i < count, Seg μ (records+2*i) [(walshWordIndex M (word i)).val,ctx i])
    (hTableData : ∀ i < count, ∀ w : Fin M → Bool, μ (table i+(walshWordIndex M w).val) =
      walshLocatorBitWord (walshRegionalTranslationGood Γ (block i) regions sites cap (walshVectorEquiv M w) 0)) :
    let decodeShift := fun rank : ℕ =>
      if h : rank < 2^M then walshVectorEquiv M ((walshWordIndex M).symm ⟨rank,h⟩) else 0
    let accept := fun rank i =>
      walshRegionalTranslationGood Γ (block i) regions sites cap (walshVectorEquiv M (word i)) (decodeShift rank)
    0 < volume → volume ≤ 2^M → count < 2^bits →
    rounds = translationCoverRounds (2^M) volume bits →
    (∀ i < count, initial i = true →
      volume ≤ (Finset.univ.filter (fun rank : Fin (2^M) => accept rank.val i = true)).card) →
    let testTime := 80*M+115
    let roundTime := 2^M*(count*(testTime+85)+105)+100+(count*(testTime+90)+25)+40
    Meets lim P entry d [dst,((2^M : ℕ) : ℤ),active,count,records,output,rounds] μ
      (rounds*(roundTime+40)+25)
      (fun ret out => ret = (rounds : ℤ) ∧ ∃ shifts : List ℕ, shifts.length = min (2^M) rounds ∧
        (∀ i : Fin shifts.length, out (output+i.val) = (shifts.get i : ℤ) ∧ shifts.get i < 2^M) ∧
        (∀ i < count, initial i = true → ∃ rank ∈ shifts,
          walshRegionalTranslationGood Γ (block i) regions sites cap
            (walshVectorEquiv M (word i)) (decodeShift rank) = true) ∧
        (∀ i < count, out (active+i) = 0) ∧
        ∀ j, Outside dst (2^M) j → Outside active count j → Outside output rounds j → out j = μ j) := by
  intro decodeShift accept hVol hAV hCount hRounds hVolReq testTime roundTime
  refine (oracleLightPhysicalRegionalCoverConcrete_meets (d := d) (ctx := records) initial accept
    he hRoundCode hSelectCode hResidualCode hScoresCode hScoreCode hBestCode (by omega)
    (by positivity) hDst hActive hOutput hSpace (by omega) (by omega) hOutputDst hOutputActive
    hDstActive hInit ?_).mono le_rfl ?_
  · intro depth hd i hi rank hr mem hFrame
    let addr := (walshWordIndex M).symm ⟨rank,hr⟩
    have hShift : decodeShift rank = walshVectorEquiv M addr := by simp [decodeShift,hr,addr]
    have hRank : (walshWordIndex M (fun j => walshBitEquiv.symm (decodeShift rank j))).val = rank := by
      rw [hShift]
      have heq : (fun j => walshBitEquiv.symm (walshVectorEquiv M addr j)) = addr := by
        funext j
        exact walshBitEquiv.symm_apply_apply (addr j)
      rw [heq]
      simp [addr]
    have hKeep (j : ℕ) (hj : j ∈ (Finset.range (2*count)).image (records+·) ∪
        (Finset.range M).image (powers+·) ∪
        (Finset.range count).biUnion (fun s => (Finset.range 3).image (ctx s+·) ∪
          (Finset.range (2^M)).image (table s+·))) : mem j = μ j := by
      obtain ⟨ha,hb,hc⟩ := hReadOnly j hj
      exact hFrame j ha hb hc
    have hp (j : ℕ) (hj : j < M) : mem (powers+j) = ((2^j : ℕ) : ℤ) := by
      rw [hKeep _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj))))]
      exact hPowerData j hj
    have hCtxKeep (j : ℕ) (hj : j < 3) : mem (ctx i+j) = μ (ctx i+j) :=
      hKeep _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr hi,
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj))⟩))
    have hReqRoom : records+2*i+2 ≤ lim.space := by omega
    have hRec : Seg mem (records+2*i) [(walshWordIndex M (word i)).val,ctx i] := by
      intro j hj
      have hj' : 2*i+j < 2*count := by simp at hj; omega
      rw [Nat.add_assoc,hKeep _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj')))),← Nat.add_assoc]
      exact hReqData i hi j hj
    have hTab (w : Fin M → Bool) : mem (table i+(walshWordIndex M w).val) =
        walshLocatorBitWord (walshRegionalTranslationGood Γ (block i) regions sites cap (walshVectorEquiv M w) 0) := by
      rw [hKeep _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr hi,
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (walshWordIndex M w).isLt))⟩))]
      exact hTableData i hi w
    have hC0 : mem (ctx i) = (M : ℤ) := by
      simpa using (hCtxKeep 0 (by decide)).trans (hCtxData i hi 0 (by simp))
    have hC1 : mem (ctx i+1) = (powers : ℤ) := (hCtxKeep 1 (by decide)).trans (hCtxData i hi 1 (by simp))
    have hC2 : mem (ctx i+2) = (table i : ℤ) := (hCtxKeep 2 (by decide)).trans (hCtxData i hi 2 (by simp))
    have hRun := oracleLightPhysicalRegionalRequestLookup_meets (d := depth)
      Γ (block i) regions sites cap (word i) (decodeShift rank) hTestCode hTableCode hXor (by omega)
      hp hPowersRegion (hTableRegion i hi) (hCtxRegion i hi) hC0 hC1 hC2 hReqRoom hRec
      hTab hSpace hThree (by omega)
    rw [hRank] at hRun
    exact hRun

  · intro ret out h
    obtain ⟨hRet,shifts,hLen,hStored,hMax,hLive,hFrame⟩ := h
    have hCover := oracleLightPhysicalRegionalTrace_covers initial accept shifts hVol hAV hCount
      (hLen.trans hRounds) (fun i => (hStored i).2) hVolReq hMax
    have hPrefix := oracleLightPhysicalRegionalTrace_prefix_covers initial accept shifts
      (fun i => (hStored i).2) hMax hCover
    refine ⟨hRet,shifts.take (2^M),by rw [List.length_take,hLen],?_,hPrefix,?_,hFrame⟩
    · intro i
      have ht : (shifts.take (2^M)).length ≤ shifts.length := by
        rw [List.length_take]
        exact min_le_right _ _
      have hi : i.val < shifts.length := i.isLt.trans_le ht
      simpa only [List.get_eq_getElem,List.getElem_take] using hStored ⟨i.val,hi⟩
    intro i hi
    rw [hLive i hi]
    have hOff : oracleLightPhysicalRegionalLive initial accept shifts i = false := by
      cases he : initial i
      · simp [oracleLightPhysicalRegionalLive,he]
      · obtain ⟨rank,hMem,hYes⟩ := hCover i hi he
        have hAll : shifts.all (fun r => !(accept r i)) = false := by
          apply Bool.eq_false_iff.mpr
          intro ht
          have hh := List.all_eq_true.mp ht rank hMem
          simp [hYes] at hh
        simp [oracleLightPhysicalRegionalLive,hAll]
    rw [hOff]
    rfl


open Light in
/-- Enumerate all packed addresses of one catalog block. Every request
record points to the same context of that block. -/
def oracleLightPhysicalRegionalRequestRecordsBody : Stmt :=
  .for 3 (v 1)
    (.store (v 0 +' k 2 *' v 3) (v 3) ;;
      .store (v 0 +' k 2 *' v 3 +' k 1) (v 2)) ;;
  .set 0 (v 1)

open Light in
theorem oracleLightPhysicalRegionalRequestRecords_meets
    {d entry dst alphabet ctx : ℕ} {lim : Limits} {P : Program} {μ : ℕ → ℤ}
    (he : P[entry]? = some oracleLightPhysicalRegionalRequestRecordsBody)
    (hDst : dst+2*alphabet ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hCtx : (ctx : ℤ) ≤ lim.word) (hTwo : 2 ≤ lim.word) :
    Meets lim P entry d [dst,alphabet,ctx] μ (65*alphabet+20)
      (fun ret out => ret = (alphabet : ℤ) ∧
        (∀ i < alphabet, Seg out (dst+2*i) [i,ctx]) ∧ SameOutside μ out dst (2*alphabet)) := by
  let inv (j : ℕ) (mem : ℕ → ℤ) :=
    (∀ i < j, Seg mem (dst+2*i) [i,ctx]) ∧ SameOutside μ mem dst (2*alphabet)
  have hCount : (alphabet : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold oracleLightPhysicalRegionalRequestRecordsBody
  refine Ends.next (65*alphabet+10) (Ends.forScratch [] inv alphabet 55
    ⟨by omega,SameOn.refl⟩ ?_ ?_ (by intros; light_side) (by simp) (by simp) hCount ?_) ?_
  · intro j loc mem hj hInv
    have hRange := Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt hj)
    rw [Nat.mul_succ] at hRange
    light_store (dst+2*j) (j : ℤ)
    light_store (dst+2*j+1) (ctx : ℤ)
    let next := Function.update (Function.update mem (dst+2*j) (j : ℤ)) (dst+2*j+1) (ctx : ℤ)
    change inv (j+1) next
    refine ⟨?_,(hInv.2.write (by unfold Outside; omega) _).write (by unfold Outside; omega) _⟩
    intro i hi offset hOffset
    have hO : offset < 2 := by simpa using hOffset
    obtain hlt | rfl := Nat.lt_succ_iff_lt_or_eq.mp hi
    · change next (dst+2*i+offset) = _
      unfold next
      rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
      exact hInv.1 i hlt offset hOffset
    · interval_cases offset
      · change next (dst+2*i) = (i : ℤ)
        unfold next
        rw [Function.update_of_ne (by omega),Function.update_self]
      · change next (dst+2*i+1) = (ctx : ℤ)
        exact Function.update_self ..
  · intro _ _ h
    exact Ends.setTo (alphabet : ℤ) ⟨rfl,h⟩ (by light_side) (by light_time)
  · light_time
  · light_time

open Light in
/-- Write the rectangular catalog-by-address request inventory in block
order. The block contexts occupy equally spaced records. -/
def oracleLightPhysicalRegionalCatalogRequestsBody (pRecords : ℕ) : Stmt :=
  .for 5 (v 2)
    (.call pRecords [v 0 +' (k 2 *' v 1) *' v 5,v 1,v 3 +' v 4 *' v 5] 6) ;;
  .set 0 (k 0)

open Light in
theorem oracleLightPhysicalRegionalCatalogRequests_meets
    {d entry pRecords dst blocks M contexts stride : ℕ} {lim : Limits}
    {P : Program} {μ : ℕ → ℤ}
    (he : P[entry]? = some (oracleLightPhysicalRegionalCatalogRequestsBody pRecords))
    (hRecords : P[pRecords]? = some oracleLightPhysicalRegionalRequestRecordsBody)
    (hDepth : d < lim.depth)
    (hRoom : dst+2*2^M*blocks ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hContext : contexts+stride*blocks ≤ lim.space)
    (hTwo : 2 ≤ lim.word) (hStep : ((2*2^M : ℕ) : ℤ) ≤ lim.word)
    (hBlocks : (blocks : ℤ) ≤ lim.word) (hStride : (stride : ℤ) ≤ lim.word) :
    Meets lim P entry d [dst,((2^M : ℕ) : ℤ),blocks,contexts,stride] μ
      (blocks*(65*2^M+90)+25)
      (fun ret out => ret = 0 ∧
        (∀ b < blocks, ∀ w : Fin M → Bool,
          Seg out (dst+2*(2^M*b+(walshWordIndex M w).val)) [(walshWordIndex M w).val,contexts+stride*b]) ∧
        SameOutside μ out dst (2*2^M*blocks)) := by
  let width : ℕ := 2*2^M
  let base (b : ℕ) := dst+width*b
  let inv (j : ℕ) (mem : ℕ → ℤ) :=
    (∀ b < j, ∀ i < 2^M, Seg mem (base b+2*i) [i,contexts+stride*b]) ∧
    SameOutside μ mem dst (width*blocks)
  apply Meets.of_body he
  unfold oracleLightPhysicalRegionalCatalogRequestsBody
  refine Ends.next (blocks*(65*2^M+90)+15)
    (Ends.forScratch [6] inv blocks (65*2^M+80)
      ⟨by omega,SameOn.refl⟩ ?_ ?_ (by intros; light_side)
      (by simp) (by simp) hBlocks ?_) ?_
  · intro b loc mem hb hInv
    have hW := Nat.mul_le_mul_left width (Nat.succ_le_of_lt hb)
    have hS := Nat.mul_le_mul_left stride hb.le
    rw [Nat.mul_succ] at hW
    have hBase : base b+width ≤ lim.space := by
      change dst+width*b+width ≤ lim.space
      change dst+width*blocks ≤ lim.space at hRoom
      omega
    have hCtx : ((contexts+stride*b : ℕ) : ℤ) ≤ lim.word := by omega
    have hAddr : ((base b : ℕ) : ℤ) = (dst : ℤ)+(2*(2 : ℤ)^M)*b := by
      simp [base,width]
    have hCall := oracleLightPhysicalRegionalRequestRecords_meets (d := d+1)
      (μ := mem) (alphabet := 2^M) (dst := base b) (ctx := contexts+stride*b)
      hRecords hBase hSpace hCtx hTwo
    have hWidthWord : (2 * (2 : ℤ)^M) ≤ lim.word := by exact_mod_cast hStep
    have hPowNonneg : 0 ≤ (2 : ℤ)^M := by positivity
    have hOffsetNonneg : 0 ≤ 2*(2 : ℤ)^M*(b : ℤ) := by positivity
    have hOffsetWord : 2*(2 : ℤ)^M*(b : ℤ) ≤ lim.word := by omega
    have hPowWord : ((2^M : ℕ) : ℤ) ≤ lim.word := by omega
    light_call hCall using hAddr,base,width,hWidthWord,hPowWord with ret out hPost
    obtain ⟨_,hNew,hFrame⟩ := hPost
    refine ⟨?_,?_⟩
    · intro j hj i hi
      obtain hj' | rfl := Nat.lt_succ_iff_lt_or_eq.mp hj
      · intro offset ho
        have hoff : offset < 2 := by simpa using ho
        have hBefore := Nat.mul_le_mul_left width (Nat.succ_le_of_lt hj')
        rw [Nat.mul_succ] at hBefore
        change out (base j+2*i+offset) = _
        have hOut : Outside (base b) width (base j+2*i+offset) := by
          dsimp [base]
          unfold Outside
          have hInner : 2*i+offset < width := by dsimp [width]; omega
          omega
        rw [hFrame _ hOut]
        exact hInv.1 j hj' i hi offset ho
      · exact hNew i hi
    · intro x hx
      have hOutside : Outside (base b) width x := by
        dsimp [base]
        unfold Outside at hx ⊢
        omega
      exact (hFrame _ hOutside).trans (hInv.2 x hx)
  · intro loc mem hInv
    refine Ends.setTo 0 ⟨rfl,?_,hInv.2⟩ (by light_side) (by light_time)
    intro b hb w
    have hr := hInv.1 b hb (walshWordIndex M w).val (walshWordIndex M w).isLt
    have hEq : base b+2*(walshWordIndex M w).val =
        dst+2*(2^M*b+(walshWordIndex M w).val) := by
      simp [base,width,Nat.mul_assoc,Nat.mul_add,Nat.add_assoc]
    rw [hEq] at hr
    exact hr
  · light_time
  · light_time

open Light in
/-- Publish one three-word lookup context per catalog block. The table
entries occupy consecutive equal-width slabs. -/
def oracleLightPhysicalRegionalLookupContextsBody : Stmt :=
  .for 6 (v 1)
    (.store (v 0 +' k 3 *' v 6) (v 2) ;;
      .store (v 0 +' k 3 *' v 6 +' k 1) (v 3) ;;
      .store (v 0 +' k 3 *' v 6 +' k 2) (v 4 +' v 5 *' v 6)) ;;
  .set 0 (k 0)

open Light in
theorem oracleLightPhysicalRegionalLookupContexts_meets
    {d entry dst count M powers tables : ℕ} {lim : Limits} {P : Program} {μ : ℕ → ℤ}
    (he : P[entry]? = some oracleLightPhysicalRegionalLookupContextsBody)
    (hDst : dst+3*count ≤ lim.space)
    (hTable : tables+2^M*count ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hM : (M : ℤ) ≤ lim.word) (hP : (powers : ℤ) ≤ lim.word)
    (hWidth : ((2^M : ℕ) : ℤ) ≤ lim.word) (hThree : 3 ≤ lim.word) :
    Meets lim P entry d [dst,count,M,powers,tables,((2^M : ℕ) : ℤ)] μ (95*count+20)
      (fun ret out => ret = 0 ∧
        (∀ b < count, Seg out (dst+3*b) [M,powers,tables+2^M*b]) ∧
        SameOutside μ out dst (3*count)) := by
  let inv (j : ℕ) (mem : ℕ → ℤ) :=
    (∀ b < j, Seg mem (dst+3*b) [M,powers,tables+2^M*b]) ∧ SameOutside μ mem dst (3*count)
  apply Meets.of_body he
  unfold oracleLightPhysicalRegionalLookupContextsBody
  refine Ends.next (95*count+10) (Ends.forScratch [] inv count 85
    ⟨by omega,SameOn.refl⟩ ?_ ?_ (by intros; light_side)
    (by simp) (by simp) (by omega) ?_) ?_
  · intro j loc mem hj hInv
    have hR := Nat.mul_le_mul_left 3 (Nat.succ_le_of_lt hj)
    rw [Nat.mul_succ] at hR
    have hTableIndex := Nat.mul_le_mul_left (2^M) hj.le
    have hz : ((tables+2^M*j : ℕ) : ℤ) = (tables : ℤ)+(2 : ℤ)^M*j := by simp
    have hOffset : 0 ≤ (2 : ℤ)^M*(j : ℤ) := by positivity
    have hOffsetWord : (2 : ℤ)^M*(j : ℤ) ≤ lim.word := by
      have hh : ((2^M*j : ℕ) : ℤ) ≤ lim.word := by omega
      exact_mod_cast hh
    light_store (dst+3*j) (M : ℤ)
    light_store (dst+3*j+1) (powers : ℤ)
    light_store (dst+3*j+2) ((tables+2^M*j : ℕ) : ℤ) using hz
    let next := Function.update (Function.update (Function.update mem (dst+3*j) (M : ℤ))
      (dst+3*j+1) (powers : ℤ)) (dst+3*j+2) ((tables+2^M*j : ℕ) : ℤ)
    change inv (j+1) next
    refine ⟨?_,((hInv.2.write (by unfold Outside; omega) _).write
      (by unfold Outside; omega) _).write (by unfold Outside; omega) _⟩
    intro b hb offset ho
    have hoff : offset < 3 := by simpa using ho
    obtain hlt | rfl := Nat.lt_succ_iff_lt_or_eq.mp hb
    · change next (dst+3*b+offset) = _
      unfold next
      rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
      exact hInv.1 b hlt offset ho
    · interval_cases offset
      · change next (dst+3*b) = (M : ℤ)
        unfold next
        rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega),Function.update_self]
      · change next (dst+3*b+1) = (powers : ℤ)
        unfold next
        rw [Function.update_of_ne (by omega),Function.update_self]
      · change next (dst+3*b+2) = ((tables+2^M*b : ℕ) : ℤ)
        exact Function.update_self ..
  · intro _ _ h
    exact Ends.setTo 0 ⟨rfl,h⟩ (by light_side) (by light_time)
  · light_time
  · light_time

open Light in
/-- Build every block's acceptance table. All calls share decoder scratch
and receive their own six-word evaluator context. -/
def oracleLightPhysicalRegionalCatalogTablesBody (pBuild : ℕ) : Stmt :=
  .for 4 (v 2)
    (.call pBuild [v 0 +' v 1 *' v 4,v 1,k 1,k 0,v 3 +' k 6 *' v 4] 5) ;;
  .set 0 (k 0)

open Light in
theorem oracleLightPhysicalRegionalCatalogTables_meets
    {d entry pBuild tables blocks M contexts scratch fuel : ℕ}
    {lim : Limits} {P : Program} {μ : ℕ → ℤ}
    (accept : ℕ → (Fin M → Bool) → Bool)
    (he : P[entry]? = some (oracleLightPhysicalRegionalCatalogTablesBody pBuild))
    (hDepth : d < lim.depth)
    (hTables : tables+2^M*blocks ≤ lim.space)
    (hContexts : contexts+6*blocks ≤ lim.space)
    (hApart : Apart tables (2^M*blocks) scratch M)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hWidth : ((2^M : ℕ) : ℤ) ≤ lim.word) (hBlocks : (blocks : ℤ) ≤ lim.word)
    (hSix : 6 ≤ lim.word)
    (hBuild : ∀ b < blocks, ∀ mem,
      (∀ x, Outside tables (2^M*blocks) x → Outside scratch M x → mem x = μ x) →
      Meets lim P pBuild (d+1) [((tables+2^M*b : ℕ) : ℤ),((2^M : ℕ) : ℤ),1,0,
        ((contexts+6*b : ℕ) : ℤ)] mem fuel
        (fun _ out =>
          (∀ w : Fin M → Bool, out (tables+2^M*b+(walshWordIndex M w).val) =
            walshLocatorBitWord (accept b w)) ∧
          ∀ x, Outside (tables+2^M*b) (2^M) x → Outside scratch M x → out x = mem x)) :
    Meets lim P entry d [tables,((2^M : ℕ) : ℤ),blocks,contexts] μ (blocks*(fuel+60)+25)
      (fun ret out => ret = 0 ∧
        (∀ b < blocks, ∀ w : Fin M → Bool, out (tables+2^M*b+(walshWordIndex M w).val) =
          walshLocatorBitWord (accept b w)) ∧
        ∀ x, Outside tables (2^M*blocks) x → Outside scratch M x → out x = μ x) := by
  let inv (j : ℕ) (mem : ℕ → ℤ) :=
    (∀ b < j, ∀ w : Fin M → Bool, mem (tables+2^M*b+(walshWordIndex M w).val) =
      walshLocatorBitWord (accept b w)) ∧
    ∀ x, Outside tables (2^M*blocks) x → Outside scratch M x → mem x = μ x
  apply Meets.of_body he
  unfold oracleLightPhysicalRegionalCatalogTablesBody
  refine Ends.next (blocks*(fuel+60)+15)
    (Ends.forScratch [5] inv blocks (fuel+50)
      ⟨by omega,fun _ _ _ => rfl⟩ ?_ ?_ (by intros; light_side)
      (by simp) (by simp) hBlocks ?_) ?_
  · intro b loc mem hb hInv
    have hW := Nat.mul_le_mul_left (2^M) (Nat.succ_le_of_lt hb)
    rw [Nat.mul_succ] at hW
    have hLe : (2^M : ℕ)*b ≤ 2^M*blocks := Nat.mul_le_mul_left _ hb.le
    have hTableOffset : ((2^M*b : ℕ) : ℤ) ≤ lim.word := by omega
    have hPowZ : (0 : ℤ) ≤ (2 : ℤ)^M := by positivity
    have hOffsetZ : 0 ≤ (2 : ℤ)^M*(b : ℤ) := by positivity
    have hOffsetWord : (2 : ℤ)^M*(b : ℤ) ≤ lim.word := by exact_mod_cast hTableOffset
    have hTableAddr : ((tables+2^M*b : ℕ) : ℤ) = (tables : ℤ)+(2 : ℤ)^M*b := by simp
    light_call (hBuild b hb mem hInv.2) using hTableAddr with ret out hPost
    obtain ⟨hNew,hKeep⟩ := hPost
    refine ⟨?_,?_⟩
    · intro j hj w
      obtain hlt | rfl := Nat.lt_succ_iff_lt_or_eq.mp hj
      · let i := (walshWordIndex M w).val
        have hi : i < 2^M := (walshWordIndex M w).isLt
        have hBefore := Nat.mul_le_mul_left (2^M) (Nat.succ_le_of_lt hlt)
        rw [Nat.mul_succ] at hBefore
        have hTableOut : Outside (tables+2^M*b) (2^M) (tables+2^M*j+i) := by
          unfold Outside
          omega
        have hScratchOut : Outside scratch M (tables+2^M*j+i) := by
          unfold Apart at hApart
          unfold Outside
          omega
        change out (tables+2^M*j+i) = _
        rw [hKeep _ hTableOut hScratchOut]
        exact hInv.1 j hlt w
      · exact hNew w
    · intro x ht hs
      have hout : Outside (tables+2^M*b) (2^M) x := by
        unfold Outside at ht ⊢
        omega
      exact (hKeep x hout hs).trans (hInv.2 x ht hs)
  · intro _ _ hInv
    exact Ends.setTo 0 ⟨rfl,hInv⟩ (by light_side) (by light_time)
  · light_time
  · light_time

open Light in
/-- Build the catalog of acceptance tables with the concrete per-block
builder. The inverse matrices, retained masks and cap records are input
segments furnished by catalog preparation. -/
theorem oracleLightPhysicalRegionalCatalogTablesConcrete_meets
    {d entry pBuild pEval pDecode pCaps pCount pFactors pFactor pConvert pRank pRow
      M k tables blocks contexts scratch powers count : ℕ}
    {lim : Limits} {P : Program} {μ : ℕ → ℤ}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Q : ℕ → WalshBandBlock M k)
    (B : ℕ → Matrix (Fin M) (Fin M) (ZMod 2))
    (sites : ℕ → Finset (Fin (M+k))) (cap : ℕ → ℕ)
    (matrix rows : ℕ → ℕ) (mask : ℕ → ℕ → ℕ)
    (he : P[entry]? = some (oracleLightPhysicalRegionalCatalogTablesBody pBuild))
    (hBuild : P[pBuild]? = some (walshTranslationTableBody pEval))
    (hEval : P[pEval]? = some (oracleLightPhysicalRegionalAddressBody pDecode pCaps))
    (hCaps : P[pCaps]? = some (oracleLightPhysicalRegionalRetainedCapsBody pCount))
    (hCount : P[pCount]? = some walshRegionalCountBody)
    (hDecoder : P[pDecode]? = some (walshInverseDecodeBody pFactors pConvert pRank))
    (hFactors : P[pFactors]? = some (walshFrequencyFactorsBody pFactor))
    (hFactor : P[pFactor]? = some walshFrequencyFactorBody)
    (hConvert : P[pConvert]? = some walshSignsToBitsBody)
    (hRank : P[pRank]? = some (walshLocatorRankBody pRow))
    (hRow : P[pRow]? = some walshLocatorParityRowBody)
    (hDepth : d+4 < lim.depth)
    (hGood : ∀ b < blocks, goodRestriction (binaryLocatorIndex M k (Q b)) Γ = true)
    (hInverse : ∀ b < blocks, ∀ z, (walshInnerRestriction Γ (Q b)) *ᵥ (B b *ᵥ z) = z)
    (hTables : tables+2^M*blocks ≤ lim.space) (hContexts : contexts+6*blocks ≤ lim.space)
    (hApart : Apart tables (2^M*blocks) scratch M)
    (hScratch : scratch+M ≤ lim.space) (hPowers : powers+M ≤ lim.space)
    (hMatrix : ∀ b < blocks, matrix b+M*M ≤ lim.space)
    (hRows : ∀ b < blocks, rows b+2*count ≤ lim.space)
    (hMask : ∀ b < blocks, ∀ r < count, mask b r+M ≤ lim.space)
    (hKeep : ∀ base len, (base = powers ∧ len = M) ∨ (base = contexts ∧ len = 6*blocks) ∨
      (∃ b < blocks, (base = matrix b ∧ len = M*M) ∨ (base = rows b ∧ len = 2*count) ∨
        ∃ r < count, base = mask b r ∧ len = M) →
      Apart tables (2^M*blocks) base len ∧ Apart scratch M base len)
    (hPowData : ∀ j < M, μ (powers+j) = ((2^j : ℕ) : ℤ))
    (hMatrixData : ∀ b < blocks, ∀ i j : Fin M, μ (matrix b+i.val*M+j.val) = ((B b i j).val : ℤ))
    (hCtxData : ∀ b < blocks, Seg μ (contexts+6*b) [scratch,powers,M,matrix b,count,rows b])
    (hMaskData : ∀ b < blocks, ∀ r < count, ∀ j : Fin M, μ (mask b r+j.val) =
      walshLocatorBitWord (decide ((binaryLocatorIndex M k (Q b)) (.inl j) ∈ sites r)))
    (hRecords : ∀ b < blocks, ∀ r < count, Seg μ (rows b+2*r) [mask b r,cap r])
    (hCap : ∀ r < count, (cap r : ℤ) ≤ lim.word)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hWidth : ((2^M : ℕ) : ℤ) ≤ lim.word) (hBlocks : (blocks : ℤ) ≤ lim.word)
    (hSix : 6 ≤ lim.word) :
    let fuel := 2^M*(walshInverseDecodeTime M+count*(walshRegionalCountTime M+110)+185)+25
    Meets lim P entry d [tables,((2^M : ℕ) : ℤ),blocks,contexts] μ (blocks*(fuel+60)+25)
      (fun ret out => ret = 0 ∧
        (∀ b < blocks, ∀ w : Fin M → Bool, out (tables+2^M*b+(walshWordIndex M w).val) =
          walshLocatorBitWord (walshRegionalTranslationGood Γ (Q b) (Finset.range count) sites cap
            (walshVectorEquiv M w) 0)) ∧
        ∀ x, Outside tables (2^M*blocks) x → Outside scratch M x → out x = μ x) := by
  intro fuel
  refine oracleLightPhysicalRegionalCatalogTables_meets (scratch := scratch) _ he (by omega)
    hTables hContexts hApart hSpace hWidth hBlocks hSix ?_
  intro b hb mem hFrame
  let dst := tables+2^M*b
  let ctx := contexts+6*b
  have hTbl := Nat.mul_le_mul_left (2^M) (Nat.succ_le_of_lt hb)
  have hCtx := Nat.mul_le_mul_left 6 (Nat.succ_le_of_lt hb)
  rw [Nat.mul_succ] at hTbl hCtx
  have hTbl' : dst+2^M ≤ tables+2^M*blocks := by dsimp [dst]; omega
  have hCtx' : ctx+6 ≤ contexts+6*blocks := by dsimp [ctx]; omega
  have hShrink {a n c m : ℕ} (h : Apart a n c m) {a' n' : ℕ}
      (hL : a ≤ a') (hR : a'+n' ≤ a+n) : Apart a' n' c m := by
    unfold Apart at h ⊢
    omega
  have hSym {a n c m : ℕ} (h : Apart a n c m) : Apart c m a n := by
    unfold Apart at *
    omega
  have hDstKeep {base len : ℕ} (h : Apart tables (2^M*blocks) base len) :
      Apart dst (2^M) base len := hShrink h (by dsimp [dst]; omega) hTbl'
  have hRead {base len : ℕ} (h : Apart tables (2^M*blocks) base len ∧ Apart scratch M base len)
      (j : ℕ) (hj : j < len) : mem (base+j) = μ (base+j) := by
    obtain ⟨hd,hs⟩ := h
    unfold Apart at hd hs
    exact hFrame _ (by unfold Outside; omega) (by unfold Outside; omega)
  have hp := hKeep powers M (Or.inl ⟨rfl,rfl⟩)
  have hc := hKeep contexts (6*blocks) (Or.inr (Or.inl ⟨rfl,rfl⟩))
  have hm := hKeep (matrix b) (M*M) (Or.inr (Or.inr ⟨b,hb,Or.inl ⟨rfl,rfl⟩⟩))
  have hr := hKeep (rows b) (2*count) (Or.inr (Or.inr ⟨b,hb,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩))
  have hMaskKeep (r : ℕ) (hr' : r < count) := hKeep (mask b r) M
    (Or.inr (Or.inr ⟨b,hb,Or.inr (Or.inr ⟨r,hr',rfl,rfl⟩)⟩))
  have hPow (i : ℕ) (hi : i < M) := (hRead hp i hi).trans (hPowData i hi)
  have hMat (i j : Fin M) : mem (matrix b+i.val*M+j.val) = ((B b i j).val : ℤ) := by
    have hBound : M*(i.val+1) ≤ M*M := Nat.mul_le_mul_left M (Nat.succ_le_of_lt i.isLt)
    rw [Nat.mul_succ,Nat.mul_comm M i.val] at hBound
    have hj := j.isLt
    rw [Nat.add_assoc,hRead hm _ (by omega),← Nat.add_assoc]
    exact hMatrixData b hb i j
  have hCtxData' : Seg mem ctx [scratch,powers,M,matrix b,count,rows b] := by
    intro j hj
    have hj' : j < 6 := by simpa using hj
    change mem (contexts+6*b+j) = _
    rw [Nat.add_assoc,hRead hc _ (by omega),← Nat.add_assoc]
    exact hCtxData b hb j hj
  have hMaskData' (r : ℕ) (hr' : r < count) (j : Fin M) :=
    (hRead (hMaskKeep r hr') j.val j.isLt).trans (hMaskData b hb r hr' j)
  have hRecords' (r : ℕ) (hr' : r < count) : Seg mem (rows b+2*r) [mask b r,cap r] := by
    intro j hj
    have hj' : j < 2 := by simpa using hj
    rw [Nat.add_assoc,hRead hr _ (by omega),← Nat.add_assoc]
    exact hRecords b hb r hr' j hj
  exact oracleLightPhysicalRegionalBuildTable_meets (d := d+1) (ctx := ctx) Γ (Q b) (B b)
    sites (mask b) cap hBuild hEval hCaps hCount (by omega) hDecoder hFactors hFactor hConvert hRank hRow
    (hGood b hb) (hInverse b hb) hPowers (hMatrix b hb) hp.2 hm.2 hPow hMat hCtxData' hMaskData'
    hRecords' hCap hScratch (hRows b hb) (hCtx'.trans hContexts) hr.2
    (hSym (hShrink (hSym hc.2) (by dsimp [ctx]; omega) hCtx')) (hMask b hb)
    (fun r hr' => (hMaskKeep r hr').2) hSpace hSix hWidth (by omega) (by have := hMatrix b hb; omega)
    (hTbl'.trans hTables) (hDstKeep hApart) (hSym (hShrink (hSym (hDstKeep hc.1))
      (by dsimp [ctx]; omega) hCtx')) (hDstKeep hr.1) (hDstKeep hp.1) (hDstKeep hm.1)
    (fun r hr' => hDstKeep (hMaskKeep r hr').1)


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
set_option maxHeartbeats 1000000 in
/-- Bound the actual loaded cover clock for the rectangular
catalog-by-address inventory. The catalog can be bounded by all subsets
of the rounded witness width, so no entropy estimate is needed here. -/
theorem oracleLightPhysicalRegionalCoverClock_le
    {M k blocks rounds K L : ℕ} (hL : 1 ≤ L) (hM : M ≤ L)
    (hDim : M+k ≤ 11*M) (hBlocks : blocks ≤ 2^(M+k)) (hRounds : rounds ≤ K*L) :
    let A : ℕ := 2^M
    let count := blocks*A
    let testTime := 80*M+115
    let roundTime := A*(count*(testTime+85)+105)+100+(count*(testTime+90)+25)+40
    rounds*(roundTime+40)+25 ≤ 1000*(K+1)*A^13*L^2 := by
  intro A count testTime roundTime
  have hA : 1 ≤ A := Nat.succ_le_of_lt (by dsimp [A]; positivity)
  have hA12 : 1 ≤ A^12 := Nat.one_le_pow _ _ hA
  have hA13 : 1 ≤ A^13 := Nat.one_le_pow _ _ hA
  have hCount : count ≤ A^12 := by
    calc
      _ ≤ 2^(M+k)*A := Nat.mul_le_mul_right _ hBlocks
      _ ≤ 2^(11*M)*A := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hDim)
      _ = _ := by dsimp [A]; rw [← pow_add,← pow_mul]; congr 1; omega
  have hTest1 : testTime+85 ≤ 285*L := by dsimp [testTime]; omega
  have hTest2 : testTime+90 ≤ 285*L := by dsimp [testTime]; omega
  have hTerm1 : count*(testTime+85)+105 ≤ 390*A^12*L := by
    have h := Nat.mul_le_mul hCount hTest1
    have hOne : 105 ≤ 105*A^12*L := by
      simpa using Nat.mul_le_mul (Nat.mul_le_mul_left 105 hA12) hL
    calc
      _ ≤ A^12*(285*L)+105*A^12*L := Nat.add_le_add h hOne
      _ = _ := by ring
  have hTerm2 : count*(testTime+90)+25 ≤ 310*A^12*L := by
    have h := Nat.mul_le_mul hCount hTest2
    have hOne : 25 ≤ 25*A^12*L := by
      simpa using Nat.mul_le_mul (Nat.mul_le_mul_left 25 hA12) hL
    calc
      _ ≤ A^12*(285*L)+25*A^12*L := Nat.add_le_add h hOne
      _ = _ := by ring
  have hLift : A^12 ≤ A^13 := by
    rw [pow_succ A 12]
    simpa using Nat.mul_le_mul_left (A^12) hA
  have hRound : roundTime+40 ≤ 880*A^13*L := by
    have hConst : 180 ≤ 180*A^13*L := by
      simpa using Nat.mul_le_mul (Nat.mul_le_mul_left 180 hA13) hL
    calc
      _ ≤ A*(390*A^12*L)+310*A^13*L+180*A^13*L := by
        dsimp only [roundTime]
        have ht := Nat.mul_le_mul_left A hTerm1
        have hs := hTerm2.trans (Nat.mul_le_mul_right L (Nat.mul_le_mul_left 310 hLift))
        omega
      _ = _ := by rw [pow_succ A 12]; ring
  have hL2 : 1 ≤ L^2 := Nat.one_le_pow _ _ hL
  have hConst : 25 ≤ 25*A^13*L^2 := by
    simpa using Nat.mul_le_mul (Nat.mul_le_mul_left 25 hA13) hL2
  calc
    _ ≤ (K*L)*(880*A^13*L)+25*A^13*L^2 :=
      Nat.add_le_add (Nat.mul_le_mul hRounds hRound) hConst
    _ = (880*K+25)*(A^13*L^2) := by ring
    _ ≤ (1000*(K+1))*(A^13*L^2) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

/-- The native fast-branch guard supplies a polynomial bound on the
packed alphabet even after rounding the base-four logarithm. -/
theorem oracleLightPhysicalRegionalAlphabet_pow_le {n s p : ℕ}
    (hPos : 0 < s*p) (hFast : (s*p)^4 ≤ n) :
    (2^Nat.clog 4 (s*p))^13 ≤ 65536*n^2 := by
  let M := Nat.clog 4 (s*p)
  change ((2 : ℕ)^M)^13 ≤ _
  have h4 : (4 : ℕ)^M ≤ 4*(s*p) := by
    by_cases hM : M = 0
    · rw [hM,pow_zero]
      omega
    · have hp := Nat.pow_pred_clog_lt_self (by decide : 1 < 4)
        (show 1 < s*p by
          by_contra h
          exact hM (Nat.clog_of_right_le_one (by omega) 4))
      change 4^(M-1) < s*p at hp
      calc
        _ = 4*4^(M-1) := by rw [← pow_succ']; congr 1; omega
        _ ≤ _ := Nat.mul_le_mul_left _ hp.le
  have h8 : ((2 : ℕ)^M)^8 ≤ 256*n := by
    calc
      _ = (4^M)^4 := by
        rw [← pow_mul (2 : ℕ) M 8, ← pow_mul (4 : ℕ) M 4]
        change 2^(M*8) = ((2 : ℕ)^2)^(M*4)
        rw [← pow_mul]
        congr 1
        omega
      _ ≤ (4*(s*p))^4 := Nat.pow_le_pow_left h4 _
      _ = 256*(s*p)^4 := by rw [mul_pow]; norm_num
      _ ≤ _ := Nat.mul_le_mul_left _ hFast
  calc
    _ ≤ ((2 : ℕ)^M)^16 := Nat.pow_le_pow_right (by positivity) (by decide)
    _ = (((2 : ℕ)^M)^8)^2 := (pow_mul ((2 : ℕ)^M) 8 2)
    _ ≤ (256*n)^2 := Nat.pow_le_pow_left h8 _
    _ = _ := by rw [mul_pow]; norm_num

/-- Charge acceptance-table construction, request materialization and
lookup contexts with the same polynomial envelope as the cover loop. -/
theorem oracleLightPhysicalRegionalSetupClock_le
    {M k blocks regions R L : ℕ} (hL : 1 ≤ L) (hM : M ≤ L)
    (hDim : M+k ≤ 11*M) (hBlocks : blocks ≤ 2^(M+k)) (hRegions : regions ≤ R) :
    let A : ℕ := 2^M
    let tableFuel := A*(walshInverseDecodeTime M+regions*(walshRegionalCountTime M+110)+185)+25
    blocks*(tableFuel+60)+25 + (blocks*(65*A+90)+25) + (95*blocks+20) ≤
      (1240+185*R)*A^12*L^2 := by
  intro A tableFuel
  have hA : 1 ≤ A := Nat.succ_le_of_lt (by dsimp [A]; positivity)
  have hAL : 1 ≤ A^12 := Nat.one_le_pow _ _ hA
  have hL2 : 1 ≤ L^2 := Nat.one_le_pow _ _ hL
  have hLL : L ≤ L^2 := by
    simpa only [pow_two,Nat.mul_one] using Nat.mul_le_mul_left L hL
  have hb : blocks*A ≤ A^12 := by
    calc
      _ ≤ 2^(M+k)*A := Nat.mul_le_mul_right _ hBlocks
      _ ≤ 2^(11*M)*A := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hDim)
      _ = _ := by dsimp [A]; rw [← pow_add,← pow_mul]; congr 1; omega
  have hDecode : walshInverseDecodeTime M ≤ 650*L^2 := by
    have hSquare : M*M ≤ L^2 := by rw [pow_two]; exact Nat.mul_le_mul hM hM
    unfold walshInverseDecodeTime walshLocatorRankTime walshLocatorParityRowTime
    have hExpand : M*(60*M+20+55) = 60*(M*M)+75*M := by ring
    rw [hExpand]
    omega
  have hRegion : regions*(walshRegionalCountTime M+110) ≤ (185*R)*L^2 := by
    have hCount : walshRegionalCountTime M+110 ≤ 185*L := by
      unfold walshRegionalCountTime
      omega
    calc
      _ ≤ R*(185*L) := Nat.mul_le_mul hRegions hCount
      _ = (185*R)*L := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hLL
  have hCharge : walshInverseDecodeTime M+regions*(walshRegionalCountTime M+110)+185 ≤
      (835+185*R)*L^2 := by
    have hc := Nat.mul_le_mul_left 185 hL2
    calc
      _ ≤ 650*L^2+(185*R)*L^2+185*L^2 := Nat.add_le_add (Nat.add_le_add hDecode hRegion) (by simpa using hc)
      _ = _ := by ring
  have hBlocks' : blocks ≤ A^12 := by
    have hh : blocks ≤ blocks*A := by simpa using Nat.mul_le_mul_left blocks hA
    exact hh.trans hb
  have hMain : blocks*(A*(walshInverseDecodeTime M+regions*(walshRegionalCountTime M+110)+185)) ≤
      (835+185*R)*A^12*L^2 := by
    calc
      _ = (blocks*A)*(walshInverseDecodeTime M+regions*(walshRegionalCountTime M+110)+185) := by ring
      _ ≤ A^12*((835+185*R)*L^2) := Nat.mul_le_mul hb hCharge
      _ = _ := by ring
  have hExtra : 270*blocks+65*(blocks*A)+70 ≤ 405*A^12*L^2 := by
    have hc := Nat.mul_le_mul_left 70 hAL
    calc
      _ ≤ 270*A^12+65*A^12+70*A^12 := by
        exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 270 hBlocks')
          (Nat.mul_le_mul_left 65 hb)) (by simpa using hc)
      _ = 405*A^12 := by ring
      _ ≤ _ := by simpa using Nat.mul_le_mul_left (405*A^12) hL2
  have hExpand :
      blocks*(tableFuel+60)+25 + (blocks*(65*A+90)+25) + (95*blocks+20) =
        blocks*(A*(walshInverseDecodeTime M+regions*(walshRegionalCountTime M+110)+185))+
          (270*blocks+65*(blocks*A)+70) := by dsimp only [tableFuel]; ring
  rw [hExpand]
  calc
    _ ≤ (835+185*R)*A^12*L^2+405*A^12*L^2 := Nat.add_le_add hMain hExtra
    _ = (1240+185*R)*A^12*L^2 := by ring

/-- The verified table, request, context and cover loops together fit
a quadratic input-size bound times a squared logarithm. The parameters
R and K bound the region count and the rounds per logarithmic unit. -/
theorem oracleLightPhysicalRegionalPlannerClock_le
    {n s p k blocks regions rounds R K : ℕ}
    (hPos : 0 < s*p) (hFast : (s*p)^4 ≤ n)
    (hDim : Nat.clog 4 (s*p)+k ≤ 11*Nat.clog 4 (s*p))
    (hBlocks : blocks ≤ 2^(Nat.clog 4 (s*p)+k)) (hRegions : regions ≤ R)
    (hRounds : rounds ≤ K*(Nat.log 2 n+1)) :
    let M := Nat.clog 4 (s*p)
    let A : ℕ := 2^M
    let count := blocks*A
    let tableFuel := A*(walshInverseDecodeTime M+regions*(walshRegionalCountTime M+110)+185)+25
    let roundTime := A*(count*(80*M+200)+105)+100+(count*(80*M+205)+25)+40
    blocks*(tableFuel+60)+25 + (blocks*(65*A+90)+25) + (95*blocks+20) +
      (rounds*(roundTime+40)+25) ≤
      65536*(1240+185*R+1000*(K+1))*n^2*(Nat.log 2 n+1)^2 := by
  intro M A count tableFuel roundTime
  let L := Nat.log 2 n+1
  have hL : 1 ≤ L := by dsimp [L]; omega
  have hn : 0 < n := lt_of_lt_of_le (Nat.pow_pos hPos) hFast
  have hsp : s*p ≤ n := by
    have hh : s*p ≤ (s*p)^4 := by
      simpa only [pow_one] using (Nat.pow_le_pow_right hPos (by decide : 1 ≤ 4))
    exact hh.trans hFast
  have hM : M ≤ L := by
    change Nat.clog 4 (s*p) ≤ L
    apply (Nat.clog_le_iff_le_pow (by decide)).mpr
    calc
      s*p ≤ n := hsp
      _ ≤ 2^L := by dsimp [L]; exact Nat.lt_pow_succ_log_self (by decide) n |>.le
      _ ≤ 4^L := Nat.pow_le_pow_left (by decide) _
  have hSetup := oracleLightPhysicalRegionalSetupClock_le hL hM hDim hBlocks hRegions
  have hCover := oracleLightPhysicalRegionalCoverClock_le hL hM hDim hBlocks hRounds
  have hA : 1 ≤ A := Nat.succ_le_of_lt (by dsimp [A]; positivity)
  have hLift : A^12 ≤ A^13 := by
    rw [pow_succ A 12]
    simpa using Nat.mul_le_mul_left (A^12) hA
  have hAlphabet : A^13 ≤ 65536*n^2 := oracleLightPhysicalRegionalAlphabet_pow_le hPos hFast
  change blocks*(tableFuel+60)+25 + (blocks*(65*A+90)+25) + (95*blocks+20) ≤
    (1240+185*R)*A^12*L^2 at hSetup
  change rounds*(roundTime+40)+25 ≤ 1000*(K+1)*A^13*L^2 at hCover
  calc
    _ ≤ (1240+185*R)*A^12*L^2+1000*(K+1)*A^13*L^2 := Nat.add_le_add hSetup hCover
    _ ≤ (1240+185*R)*A^13*L^2+1000*(K+1)*A^13*L^2 :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hLift)) _
    _ = (1240+185*R+1000*(K+1))*A^13*L^2 := by ring
    _ ≤ (1240+185*R+1000*(K+1))*(65536*n^2)*L^2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hAlphabet)
    _ = _ := by change _ = 65536*(1240+185*R+1000*(K+1))*n^2*L^2; ring

/-- Over the binary field, an inverse entry is one determinant of a
column replacement. This lets catalog preparation reuse the verified
determinant program for inverse construction. -/
def oracleLightPhysicalRegionalInverse {M : ℕ} (A : Matrix (Fin M) (Fin M) (ZMod 2)) :
    Matrix (Fin M) (Fin M) (ZMod 2) :=
  Matrix.of fun i j => (A.updateCol i (Pi.single j 1)).det

theorem oracleLightPhysicalRegionalInverse_right {M : ℕ}
    (A : Matrix (Fin M) (Fin M) (ZMod 2)) (hA : IsUnit A) :
    ∀ z, A *ᵥ (oracleLightPhysicalRegionalInverse A *ᵥ z) = z := by
  have hDetUnit : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hDet : A.det = 1 := by
    have hn := hDetUnit.ne_zero
    generalize A.det = x at hn ⊢
    fin_cases x
    · change (0 : ZMod 2) ≠ 0 at hn
      exact (hn rfl).elim
    · rfl
  have hProduct : A * oracleLightPhysicalRegionalInverse A = 1 := by
    ext i j
    have hCramer := congrFun (Matrix.mulVec_cramer A (Pi.single j 1)) i
    rw [hDet,one_smul] at hCramer
    simp only [Matrix.mulVec, dotProduct, Matrix.cramer_apply] at hCramer
    rw [Matrix.mul_apply,Matrix.one_apply]
    simpa [oracleLightPhysicalRegionalInverse,Pi.single_apply,eq_comm] using hCramer
  intro z
  rw [Matrix.mulVec_mulVec,hProduct,Matrix.one_mulVec]

theorem oracleLightPhysicalRegionalInverse_entry {M : ℕ}
    (A : Matrix (Fin M) (Fin M) (ZMod 2)) (i j : Fin M) :
    (if (A.updateCol i (Pi.single j 1)).det = 0 then (0 : ℤ) else 1) =
      ((oracleLightPhysicalRegionalInverse A i j).val : ℤ) := by
  change _ = (((A.updateCol i (Pi.single j 1)).det).val : ℤ)
  generalize (A.updateCol i (Pi.single j 1)).det = x
  fin_cases x <;> decide

open Light in
/-- Once a replacement matrix is loaded into the determinant's work
arena, its return value is exactly the requested inverse entry. -/
theorem oracleLightPhysicalRegionalInverseEntry_meets
    {lim : Limits} {P : Program} {d entry pStage pFind pChooseSwap pSwap pCopy pEliminate pAdd
      base scratch M : ℕ} {μ : ℕ → ℤ}
    (A : Matrix (Fin M) (Fin M) (ZMod 2)) (i j : Fin M)
    (he : P[entry]? = some (selectorGoodBinaryDeterminantBody pStage))
    (hStage : P[pStage]? = some (selectorGoodBinaryStageBody pFind pChooseSwap pEliminate))
    (hFind : P[pFind]? = some selectorGoodBinaryPivotBody)
    (hChooseSwap : P[pChooseSwap]? = some (selectorGoodBinaryMaybeSwapBody pSwap))
    (hSwap : P[pSwap]? = some (selectorGoodBinarySwapBody pCopy))
    (hCopy : P[pCopy]? = some copyBody)
    (hEliminate : P[pEliminate]? = some (selectorGoodBinaryEliminateBody pAdd))
    (hAdd : P[pAdd]? = some selectorGoodBinaryRowAddBody)
    (hDepth : d+3 < lim.depth) (hRoom : base+M*M+M ≤ lim.space)
    (hScratch : scratch+M ≤ lim.space) (hApart : Apart base (M*M) scratch M)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hLoad : SelectorGoodBinaryMatrixLoaded μ base (A.updateCol i (Pi.single j 1))) :
    Meets lim P entry d [base,M,scratch] μ (selectorGoodBinaryDeterminantTime M) (fun ret out =>
      ret = ((oracleLightPhysicalRegionalInverse A i j).val : ℤ) ∧
      ∀ z, Outside base (M*M) z → Outside scratch M z → out z = μ z) := by
  exact (selectorGoodBinaryDeterminant_meets _ he hStage hFind hChooseSwap hSwap hCopy
    hEliminate hAdd hDepth hRoom hScratch hApart hSpace hOne hLoad).mono le_rfl
      (fun _ _ h => ⟨h.1.trans (oracleLightPhysicalRegionalInverse_entry A i j),h.2⟩)

open Light in
/-- Replace one column of a copied matrix by a standard basis vector. -/
def oracleLightPhysicalRegionalBasisColumnBody : Stmt :=
  .for 4 (v 1)
    (.ite (v 4 =' v 3)
      (.store (v 0 +' v 4 *' v 1 +' v 2) (k 1))
      (.store (v 0 +' v 4 *' v 1 +' v 2) (k 0))) ;;
  .set 0 (k 0)

open Light in
theorem oracleLightPhysicalRegionalBasisColumn_meets
    {lim : Limits} {P : Program} {d entry base M : ℕ} {μ : ℕ → ℤ}
    (A : Matrix (Fin M) (Fin M) (ZMod 2)) (col basis : Fin M)
    (he : P[entry]? = some oracleLightPhysicalRegionalBasisColumnBody)
    (hRoom : base+M*M ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hOne : 1 ≤ lim.word) (hLoad : SelectorGoodBinaryMatrixLoaded μ base A) :
    Meets lim P entry d [base,M,col.val,basis.val] μ (65*M+20)
      (fun ret out => ret = 0 ∧
        SelectorGoodBinaryMatrixLoaded out base (A.updateCol col (Pi.single basis 1)) ∧
        SameOutside μ out base (M*M)) := by
  let value (r : ℕ) : ℤ := if r = basis.val then 1 else 0
  let inv (j : ℕ) (mem : ℕ → ℤ) :=
    (∀ r c : Fin M, mem (base+r.val*M+c.val) =
      if r.val < j ∧ c = col then value r.val else ((A r c).val : ℤ)) ∧
    SameOutside μ mem base (M*M)
  have hM : (M : ℤ) ≤ lim.word := by
    have h := Nat.le_mul_of_pos_right M col.isLt.pos
    omega
  apply Meets.of_body he
  unfold oracleLightPhysicalRegionalBasisColumnBody
  refine Ends.next (65*M+10) (Ends.forScratch [] inv M 55 ?_ ?_ ?_
    (by intros; light_side) (by simp) (by simp) hM ?_) ?_
  · exact ⟨by simpa [SelectorGoodBinaryMatrixLoaded] using hLoad,SameOn.refl⟩
  · intro j loc mem hj hInv
    have hRowEnd (r : ℕ) (hr : r < M) : r*M+M ≤ M*M := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ hr
    have hBound := hRowEnd j hj
    have hCol := col.isLt
    have hBasis := basis.isLt
    have hc (r c : Fin M) :
        base+r.val*M+c.val = base+j*M+col.val ↔ r.val = j ∧ c = col := by
      constructor
      · intro heq
        have hr : r.val = j := by
          by_contra hne
          obtain hlt | hgt := lt_or_gt_of_ne hne
          · have hh := Nat.mul_le_mul_right M (Nat.succ_le_of_lt hlt)
            rw [Nat.succ_mul] at hh
            have := c.isLt
            omega
          · have hh := Nat.mul_le_mul_right M (Nat.succ_le_of_lt hgt)
            rw [Nat.succ_mul] at hh
            omega
        have hMul := congrArg (fun t : ℕ => t*M) hr
        exact ⟨hr,Fin.ext (by change c.val = col.val; omega)⟩
      · rintro ⟨hr,rfl⟩
        rw [hr]
    have hStep : inv (j+1) (Function.update mem (base+j*M+col.val) (value j)) := by
      refine ⟨?_,hInv.2.write (by unfold Outside; omega) _⟩
      intro r c
      by_cases hNew : r.val = j ∧ c = col
      · rw [(hc r c).mpr hNew,Function.update_self]
        rw [if_pos ⟨by omega,hNew.2⟩,hNew.1]
      · rw [Function.update_of_ne (fun h => hNew ((hc r c).mp h)),hInv.1]
        have hSame : (r.val < j+1 ∧ c = col) ↔ (r.val < j ∧ c = col) := by
          constructor
          · rintro ⟨hr,hcol⟩
            exact ⟨by have := fun h => hNew ⟨h,hcol⟩; omega,hcol⟩
          · exact fun h => ⟨by omega,h.2⟩
        simp only [hSame]
    refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
    · intro h
      have hjb : j = basis.val := by simpa [Cond.Holds,Expr.val,frame] using h
      exact Ends.storeTo (base+j*M+col.val) 1 (by simpa [value,hjb] using hStep)
        (by light_side) (by light_time)
    · intro h
      have hjb : j ≠ basis.val := by simpa [Cond.Holds,Expr.val,frame] using h
      exact Ends.storeTo (base+j*M+col.val) 0 (by simpa [value,hjb] using hStep)
        (by light_side) (by light_time)
  · intro _ mem hInv
    refine Ends.setTo 0 ⟨rfl,?_,hInv.2⟩ (by light_side) (by light_time)
    intro r c
    change mem (base+r.val*M+c.val) = _
    rw [hInv.1]
    by_cases h : c = col
    · subst c
      simp [r.isLt,value,Matrix.updateCol_apply,Pi.single_apply,Fin.ext_iff,eq_comm]
      split <;> rfl
    · simp [h,Matrix.updateCol_apply]
  · light_time
  · light_time

open Light in
/-- Prepare a Cramer matrix without mutating the catalog restriction. -/
def oracleLightPhysicalRegionalCramerPrepareBody (pCopy pBasis : ℕ) : Stmt :=
  .call pCopy [v 0,v 1,v 2 *' v 2] 5 ;;
  .call pBasis [v 1,v 2,v 3,v 4] 0

open Light in
theorem oracleLightPhysicalRegionalCramerPrepare_meets
    {lim : Limits} {P : Program} {d entry pCopy pBasis src dst M : ℕ} {μ : ℕ → ℤ}
    (A : Matrix (Fin M) (Fin M) (ZMod 2)) (col basis : Fin M)
    (he : P[entry]? = some (oracleLightPhysicalRegionalCramerPrepareBody pCopy pBasis))
    (hCopy : P[pCopy]? = some copyBody)
    (hBasis : P[pBasis]? = some oracleLightPhysicalRegionalBasisColumnBody)
    (hDepth : d < lim.depth) (hSrc : src+M*M ≤ lim.space)
    (hDst : dst+M*M ≤ lim.space) (hApart : Apart src (M*M) dst (M*M))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hLoad : SelectorGoodBinaryMatrixLoaded μ src A) :
    Meets lim P entry d [src,dst,M,col.val,basis.val] μ (copyTime (M*M)+65*M+65)
      (fun ret out => ret = 0 ∧
        SelectorGoodBinaryMatrixLoaded out dst (A.updateCol col (Pi.single basis 1)) ∧
        SameOutside μ out dst (M*M)) := by
  have hWidth : (M : ℤ) ≤ lim.word := by
    have h := Nat.le_mul_of_pos_right M col.isLt.pos
    omega
  have hi := col.isLt
  have hj := basis.isLt
  apply Meets.of_body he
  unfold oracleLightPhysicalRegionalCramerPrepareBody
  refine Ends.callToThen (copy_meets (d := d+1) hCopy hSpace hSrc hDst hApart) ?_
    (by light_side) hDepth (by light_time)
  intro ret mem ⟨hCopyData,hFrame⟩
  have hLoaded : SelectorGoodBinaryMatrixLoaded mem dst A := by
    intro i j
    have hRow := Nat.mul_le_mul_right M (Nat.succ_le_of_lt i.isLt)
    rw [Nat.succ_mul] at hRow
    have hEnd : i.val*M+j.val < M*M := by have := j.isLt; omega
    rw [Nat.add_assoc,hCopyData _ hEnd,← Nat.add_assoc]
    exact hLoad i j
  have hRewrite := oracleLightPhysicalRegionalBasisColumn_meets (d := d+1) A col basis hBasis
    hDst hSpace hOne hLoaded
  exact Ends.callTo hRewrite (fun _ _ h => ⟨h.1,h.2.1,
    fun x hx => (h.2.2 x hx).trans (hFrame x hx)⟩) (by light_side) hDepth (by light_time)

open Light in
/-- Compute an inverse entry from the original loaded restriction. -/
def oracleLightPhysicalRegionalComputeInverseEntryBody (pPrepare pDet : ℕ) : Stmt :=
  .call pPrepare [v 0,v 1,v 2,v 3,v 4] 6 ;;
  .call pDet [v 1,v 2,v 5] 0

open Light in
theorem oracleLightPhysicalRegionalComputeInverseEntry_meets
    {lim : Limits} {P : Program} {d entry pPrepare pBasis pDet pStage pFind pChooseSwap pSwap pCopy pEliminate pAdd
      src base scratch M : ℕ} {μ : ℕ → ℤ}
    (A : Matrix (Fin M) (Fin M) (ZMod 2)) (i j : Fin M)
    (he : P[entry]? = some (oracleLightPhysicalRegionalComputeInverseEntryBody pPrepare pDet))
    (hPrep : P[pPrepare]? = some (oracleLightPhysicalRegionalCramerPrepareBody pCopy pBasis))
    (hBasis : P[pBasis]? = some oracleLightPhysicalRegionalBasisColumnBody)
    (hDet : P[pDet]? = some (selectorGoodBinaryDeterminantBody pStage))
    (hStage : P[pStage]? = some (selectorGoodBinaryStageBody pFind pChooseSwap pEliminate))
    (hFind : P[pFind]? = some selectorGoodBinaryPivotBody)
    (hChooseSwap : P[pChooseSwap]? = some (selectorGoodBinaryMaybeSwapBody pSwap))
    (hSwap : P[pSwap]? = some (selectorGoodBinarySwapBody pCopy))
    (hCopy : P[pCopy]? = some copyBody)
    (hEliminate : P[pEliminate]? = some (selectorGoodBinaryEliminateBody pAdd))
    (hAdd : P[pAdd]? = some selectorGoodBinaryRowAddBody)
    (hDepth : d+4 < lim.depth) (hRoom : base+M*M+M ≤ lim.space)
    (hScratch : scratch+M ≤ lim.space) (hApart : Apart base (M*M) scratch M)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hSrc : src+M*M ≤ lim.space) (hSep : Apart src (M*M) base (M*M))
    (hLoad : SelectorGoodBinaryMatrixLoaded μ src A) :
    Meets lim P entry d [src,base,M,i.val,j.val,scratch] μ
      (copyTime (M*M)+65*M+selectorGoodBinaryDeterminantTime M+120) (fun ret out =>
      ret = ((oracleLightPhysicalRegionalInverse A i j).val : ℤ) ∧
      ∀ z, Outside base (M*M) z → Outside scratch M z → out z = μ z) := by
  have hWidth : (M : ℤ) ≤ lim.word := by
    have h := Nat.le_mul_of_pos_right M i.isLt.pos
    omega
  have hi := i.isLt
  have hj := j.isLt
  have hRun := oracleLightPhysicalRegionalCramerPrepare_meets (d := d+1) A i j
    hPrep hCopy hBasis (by omega) hSrc (by omega) hSep hSpace hOne hLoad
  apply Meets.of_body he
  unfold oracleLightPhysicalRegionalComputeInverseEntryBody
  light_call hRun with ret mem hPost
  obtain ⟨_,hData,hFrame⟩ := hPost
  have hEntry := oracleLightPhysicalRegionalInverseEntry_meets (d := d+1) A i j
    hDet hStage hFind hChooseSwap hSwap hCopy hEliminate hAdd (by omega) hRoom hScratch
    hApart hSpace hOne hData
  exact Ends.callTo hEntry (fun _ _ h => ⟨h.1,
    fun z hz hs => (h.2 z hz hs).trans (hFrame z hz)⟩)
    (by light_side) (by omega) (by light_time)

open Light in
/-- Publish one row of inverse entries into a row-major output slab. -/
def oracleLightPhysicalRegionalInverseRowBody (pEntry : ℕ) : Stmt :=
  .for 6 (v 3)
    (.call pEntry [v 1,v 2,v 3,v 4,v 6,v 5] 7 ;;
      .store (v 0 +' v 6) (v 7)) ;;
  .set 0 (k 0)

open Light in
theorem oracleLightPhysicalRegionalInverseRow_meets
    {lim : Limits} {P : Program} {d entry pEntry dst src work scratch M fuel : ℕ}
    {μ : ℕ → ℤ} (A : Matrix (Fin M) (Fin M) (ZMod 2)) (row : Fin M)
    (he : P[entry]? = some (oracleLightPhysicalRegionalInverseRowBody pEntry))
    (hDepth : d < lim.depth) (hDst : dst+M ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hSrc : (src : ℤ) ≤ lim.word) (hWork : (work : ℤ) ≤ lim.word)
    (hScratch : (scratch : ℤ) ≤ lim.word)
    (hApartWork : Apart dst M work (M*M)) (hApartScratch : Apart dst M scratch M)
    (hEntry : ∀ j : Fin M, ∀ mem,
      (∀ x, Outside dst M x → Outside work (M*M) x → Outside scratch M x → mem x = μ x) →
      Meets lim P pEntry (d+1) [src,work,M,row.val,j.val,scratch] mem fuel
        (fun ret out => ret = ((oracleLightPhysicalRegionalInverse A row j).val : ℤ) ∧
          ∀ x, Outside work (M*M) x → Outside scratch M x → out x = mem x)) :
    Meets lim P entry d [dst,src,work,M,row.val,scratch] μ (M*(fuel+60)+25)
      (fun ret out => ret = 0 ∧
        (∀ j : Fin M, out (dst+j.val) = ((oracleLightPhysicalRegionalInverse A row j).val : ℤ)) ∧
        ∀ x, Outside dst M x → Outside work (M*M) x → Outside scratch M x → out x = μ x) := by
  let inv (k : ℕ) (mem : ℕ → ℤ) :=
    (∀ j : Fin M, j.val < k → mem (dst+j.val) = ((oracleLightPhysicalRegionalInverse A row j).val : ℤ)) ∧
    ∀ x, Outside dst M x → Outside work (M*M) x → Outside scratch M x → mem x = μ x
  have hRow : row.val < M := row.isLt
  apply Meets.of_body he
  unfold oracleLightPhysicalRegionalInverseRowBody
  refine Ends.next (M*(fuel+60)+15) (Ends.forScratch [7] inv M (fuel+50)
    ⟨by omega,fun _ _ _ _ => rfl⟩ ?_ ?_ (by intros; light_side)
    (by simp) (by simp) (by omega) ?_) ?_
  · intro j loc mem hj hm
    let col : Fin M := ⟨j,hj⟩
    let v : ℤ := ((oracleLightPhysicalRegionalInverse A row col).val : ℤ)
    have hV : 0 ≤ v ∧ v ≤ lim.word := by
      have h := (oracleLightPhysicalRegionalInverse A row col).val_lt
      change (oracleLightPhysicalRegionalInverse A row col).val < 2 at h
      dsimp only [v]
      omega
    have hRun := hEntry col mem hm.2
    change Meets lim P pEntry (d+1) [src,work,M,row.val,j,scratch] mem fuel
      (fun ret out => ret = v ∧ _) at hRun
    light_call hRun with ret out hPost
    obtain ⟨hr,hKeep⟩ := hPost
    subst ret
    light_store (dst+j) v
    change inv (j+1) (Function.update out (dst+j) v)
    refine ⟨?_,?_⟩
    · intro c hc
      obtain hlt | heq := Nat.lt_succ_iff_lt_or_eq.mp hc
      · rw [Function.update_of_ne (by omega),hKeep _ ?_ ?_,hm.1 c hlt]
        · unfold Apart at hApartWork; unfold Outside; have := c.isLt; omega
        · unfold Apart at hApartScratch; unfold Outside; have := c.isLt; omega
      · have he' : c = col := Fin.ext heq
        subst c
        exact Function.update_self ..
    · intro x hd hw hs
      rw [Function.update_of_ne (by unfold Outside at hd; omega),hKeep _ hw hs,hm.2 _ hd hw hs]
  · intro _ _ h
    exact Ends.setTo 0 ⟨rfl,fun j => h.1 j j.isLt,h.2⟩ (by light_side) (by light_time)
  · light_time
  · light_time

open Light in
/-- Assemble every row using a shared determinant work area. -/
def oracleLightPhysicalRegionalInverseMatrixBody (pRow : ℕ) : Stmt :=
  .for 5 (v 3)
    (.call pRow [v 0 +' v 5 *' v 3,v 1,v 2,v 3,v 5,v 4] 6) ;;
  .set 0 (k 0)

open Light in
theorem oracleLightPhysicalRegionalInverseMatrix_meets
    {lim : Limits} {P : Program} {d entry pRow pEntry dst src work scratch M fuel : ℕ}
    {μ : ℕ → ℤ} (A : Matrix (Fin M) (Fin M) (ZMod 2))
    (he : P[entry]? = some (oracleLightPhysicalRegionalInverseMatrixBody pRow))
    (hRowCode : P[pRow]? = some (oracleLightPhysicalRegionalInverseRowBody pEntry))
    (hDepth : d+1 < lim.depth) (hDst : dst+M*M ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hSrc : (src : ℤ) ≤ lim.word) (hWork : (work : ℤ) ≤ lim.word)
    (hScratch : (scratch : ℤ) ≤ lim.word) (hWidth : (M : ℤ) ≤ lim.word)
    (hApartWork : Apart dst (M*M) work (M*M)) (hApartScratch : Apart dst (M*M) scratch M)
    (hEntry : ∀ i j : Fin M, ∀ mem,
      (∀ x, Outside dst (M*M) x → Outside work (M*M) x → Outside scratch M x → mem x = μ x) →
      Meets lim P pEntry (d+2) [src,work,M,i.val,j.val,scratch] mem fuel
        (fun ret out => ret = ((oracleLightPhysicalRegionalInverse A i j).val : ℤ) ∧
          ∀ x, Outside work (M*M) x → Outside scratch M x → out x = mem x)) :
    Meets lim P entry d [dst,src,work,M,scratch] μ (M*(M*(fuel+60)+80)+25)
      (fun ret out => ret = 0 ∧ SelectorGoodBinaryMatrixLoaded out dst (oracleLightPhysicalRegionalInverse A) ∧
        ∀ x, Outside dst (M*M) x → Outside work (M*M) x → Outside scratch M x → out x = μ x) := by
  let inv (k : ℕ) (mem : ℕ → ℤ) :=
    (∀ i j : Fin M, i.val < k → mem (dst+i.val*M+j.val) =
      ((oracleLightPhysicalRegionalInverse A i j).val : ℤ)) ∧
    ∀ x, Outside dst (M*M) x → Outside work (M*M) x → Outside scratch M x → mem x = μ x
  apply Meets.of_body he
  unfold oracleLightPhysicalRegionalInverseMatrixBody
  refine Ends.next (M*(M*(fuel+60)+80)+15)
    (Ends.forScratch [6] inv M (M*(fuel+60)+70)
      ⟨by omega,fun _ _ _ _ => rfl⟩ ?_ ?_ (by intros; light_side)
      (by simp) (by simp) hWidth ?_) ?_
  · intro i loc mem hi hm
    let row : Fin M := ⟨i,hi⟩
    have hEnd := Nat.mul_le_mul_right M (Nat.succ_le_of_lt hi)
    rw [Nat.succ_mul] at hEnd
    have hWork' : Apart (dst+i*M) M work (M*M) := by
      unfold Apart at hApartWork ⊢; omega
    have hScratch' : Apart (dst+i*M) M scratch M := by
      unfold Apart at hApartScratch ⊢; omega
    have hRun := oracleLightPhysicalRegionalInverseRow_meets (d := d+1)
      (dst := dst+i*M) A row hRowCode (by omega) (by omega) hSpace hOne hSrc hWork hScratch
      hWork' hScratch' (fun j m hm' =>
        hEntry row j m fun x hd hw hs => (hm' x (by unfold Outside at hd ⊢; omega) hw hs).trans (hm.2 x hd hw hs))
    light_call hRun using row with ret out hPost
    obtain ⟨_,hValues,hFrame⟩ := hPost
    refine ⟨?_,?_⟩
    · intro r c hr
      obtain hlt | heq := Nat.lt_succ_iff_lt_or_eq.mp hr
      · have hBefore := Nat.mul_le_mul_right M (Nat.succ_le_of_lt hlt)
        rw [Nat.succ_mul] at hBefore
        have hc := c.isLt
        change out (dst+r.val*M+c.val) = _
        rw [hFrame _ (by unfold Outside; omega)
          (by unfold Apart at hApartWork; unfold Outside; omega)
          (by unfold Apart at hApartScratch; unfold Outside; omega)]
        exact hm.1 r c hlt
      · have he' : r = row := Fin.ext heq
        subst r
        exact hValues c
    · intro x hd hw hs
      exact (hFrame x (by unfold Outside at hd ⊢; omega) hw hs).trans (hm.2 x hd hw hs)
  · intro _ _ h
    exact Ends.setTo 0 ⟨rfl,fun i j => h.1 i j i.isLt,h.2⟩ (by light_side) (by light_time)
  · light_time
  · light_time

open Light in
/-- Build the binary inverse from its loaded restriction without assuming
an entry evaluator. -/
theorem oracleLightPhysicalRegionalInverseMatrixConcrete_meets
    {lim : Limits} {P : Program}
    {d entry pRow pEntry pPrepare pBasis pDet pStage pFind pChooseSwap pSwap pCopy pEliminate pAdd
      dst src work scratch M : ℕ}
    {μ : ℕ → ℤ} (A : Matrix (Fin M) (Fin M) (ZMod 2))
    (he : P[entry]? = some (oracleLightPhysicalRegionalInverseMatrixBody pRow))
    (hRowCode : P[pRow]? = some (oracleLightPhysicalRegionalInverseRowBody pEntry))
    (hEntry : P[pEntry]? = some (oracleLightPhysicalRegionalComputeInverseEntryBody pPrepare pDet))
    (hPrep : P[pPrepare]? = some (oracleLightPhysicalRegionalCramerPrepareBody pCopy pBasis))
    (hBasis : P[pBasis]? = some oracleLightPhysicalRegionalBasisColumnBody)
    (hDet : P[pDet]? = some (selectorGoodBinaryDeterminantBody pStage))
    (hStage : P[pStage]? = some (selectorGoodBinaryStageBody pFind pChooseSwap pEliminate))
    (hFind : P[pFind]? = some selectorGoodBinaryPivotBody)
    (hChooseSwap : P[pChooseSwap]? = some (selectorGoodBinaryMaybeSwapBody pSwap))
    (hSwap : P[pSwap]? = some (selectorGoodBinarySwapBody pCopy))
    (hCopy : P[pCopy]? = some copyBody)
    (hEliminate : P[pEliminate]? = some (selectorGoodBinaryEliminateBody pAdd))
    (hAdd : P[pAdd]? = some selectorGoodBinaryRowAddBody)
    (hDepth : d+6 < lim.depth) (hDst : dst+M*M ≤ lim.space) (hSrc : src+M*M ≤ lim.space)
    (hWork : work+M*M+M ≤ lim.space) (hScratch : scratch+M ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word) (hWidth : (M : ℤ) ≤ lim.word)
    (hDstWork : Apart dst (M*M) work (M*M)) (hDstScratch : Apart dst (M*M) scratch M)
    (hSrcDst : Apart src (M*M) dst (M*M)) (hSrcWork : Apart src (M*M) work (M*M))
    (hSrcScratch : Apart src (M*M) scratch M) (hWorkScratch : Apart work (M*M) scratch M)
    (hA : SelectorGoodBinaryMatrixLoaded μ src A) :
    let fuel := copyTime (M*M)+65*M+selectorGoodBinaryDeterminantTime M+120
    Meets lim P entry d [dst,src,work,M,scratch] μ (M*(M*(fuel+60)+80)+25)
      (fun ret out => ret = 0 ∧ SelectorGoodBinaryMatrixLoaded out dst (oracleLightPhysicalRegionalInverse A) ∧
        ∀ x, Outside dst (M*M) x → Outside work (M*M) x → Outside scratch M x → out x = μ x) := by
  intro fuel
  refine oracleLightPhysicalRegionalInverseMatrix_meets (d := d) A he hRowCode (by omega)
    hDst hSpace hOne (by omega) (by omega) (by omega) hWidth hDstWork hDstScratch ?_
  intro i j mem hFrame
  have hData : SelectorGoodBinaryMatrixLoaded mem src A := by
    intro r c
    have hBound := Nat.mul_le_mul_right M (Nat.succ_le_of_lt r.isLt)
    rw [Nat.succ_mul] at hBound
    have hc := c.isLt
    rw [hFrame _ (by unfold Apart at hSrcDst; unfold Outside; omega)
      (by unfold Apart at hSrcWork; unfold Outside; omega)
      (by unfold Apart at hSrcScratch; unfold Outside; omega)]
    exact hA r c
  exact oracleLightPhysicalRegionalComputeInverseEntry_meets (d := d+2) A i j
    hEntry hPrep hBasis hDet hStage hFind hChooseSwap hSwap hCopy hEliminate hAdd (by omega)
    hWork hScratch hWorkScratch hSpace hOne hSrc hSrcWork hData

open Light in
/-- Invert a contiguous catalog of loaded binary restrictions into
equally spaced output matrices. -/
def oracleLightPhysicalRegionalCatalogInversesBody (pInverse : ℕ) : Stmt :=
  .set 6 (v 3 *' v 3) ;;
  .for 7 (v 5)
    (.call pInverse [v 0 +' v 6 *' v 7,v 1 +' v 6 *' v 7,v 2,v 3,v 4] 8) ;;
  .set 0 (k 0)

open Light in
theorem oracleLightPhysicalRegionalCatalogInverses_meets
    {lim : Limits} {P : Program} {d entry pInverse dst src work scratch M blocks fuel : ℕ}
    {μ : ℕ → ℤ} (A : ℕ → Matrix (Fin M) (Fin M) (ZMod 2))
    (he : P[entry]? = some (oracleLightPhysicalRegionalCatalogInversesBody pInverse))
    (hDepth : d < lim.depth)
    (hDst : dst+M*M*blocks ≤ lim.space) (hSrc : src+M*M*blocks ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hDstWork : Apart dst (M*M*blocks) work (M*M))
    (hDstScratch : Apart dst (M*M*blocks) scratch M)
    (hWork : work+M*M ≤ lim.space) (hScratch : scratch+M ≤ lim.space)
    (hWidth : (M : ℤ) ≤ lim.word) (hBlocks : (blocks : ℤ) ≤ lim.word)
    (hProduct : ((M*M : ℕ) : ℤ) ≤ lim.word)
    (hInverse : ∀ b < blocks, ∀ mem,
      (∀ x, Outside dst (M*M*blocks) x → Outside work (M*M) x → Outside scratch M x → mem x = μ x) →
      Meets lim P pInverse (d+1) [((dst+M*M*b : ℕ) : ℤ),((src+M*M*b : ℕ) : ℤ),work,M,scratch]
        mem fuel (fun ret out => ret = 0 ∧
          SelectorGoodBinaryMatrixLoaded out (dst+M*M*b) (oracleLightPhysicalRegionalInverse (A b)) ∧
          ∀ x, Outside (dst+M*M*b) (M*M) x → Outside work (M*M) x →
            Outside scratch M x → out x = mem x)) :
    Meets lim P entry d [dst,src,work,M,scratch,blocks] μ (blocks*(fuel+65)+40)
      (fun ret out => ret = 0 ∧
        (∀ b < blocks, SelectorGoodBinaryMatrixLoaded out (dst+M*M*b)
          (oracleLightPhysicalRegionalInverse (A b))) ∧
        ∀ x, Outside dst (M*M*blocks) x → Outside work (M*M) x → Outside scratch M x → out x = μ x) := by
  let state (j : ℕ) (mem : ℕ → ℤ) (res : ℤ) :=
    State.mk (frame [dst,src,work,M,scratch,blocks,((M*M : ℕ) : ℤ),j,res]) mem
  let inv (j : ℕ) (σ : State) := ∃ mem res, σ = state j mem res ∧
    (∀ b < j, SelectorGoodBinaryMatrixLoaded mem (dst+M*M*b)
      (oracleLightPhysicalRegionalInverse (A b))) ∧
    ∀ x, Outside dst (M*M*blocks) x → Outside work (M*M) x → Outside scratch M x → mem x = μ x
  apply Meets.of_body he
  unfold oracleLightPhysicalRegionalCatalogInversesBody
  refine Ends.next 8 (Ends.setVal (((M*M : ℕ) : ℤ)) ?_ (by light_side [Nat.cast_mul]) (by light_time))
    (by light_time)
  refine Ends.next (blocks*(fuel+65)+15)
    (Ends.for inv blocks (fuel+55) ?_ ?_ ?_ ?_ hBlocks ?_) ?_
  · refine ⟨μ,0,?_,by omega,fun _ _ _ _ => rfl⟩
    congr 1
    funext j
    change Function.update (Function.update (frame [↑dst,↑src,↑work,↑M,↑scratch,↑blocks]) 6
      ((M*M : ℕ) : ℤ)) 7 0 j =
      frame [↑dst,↑src,↑work,↑M,↑scratch,↑blocks,↑(M*M),↑(0 : ℕ),0] j
    by_cases h7 : j = 7
    · subst j; rfl
    by_cases h6 : j = 6
    · subst j; simp [frame]
    rw [Function.update_of_ne h7,Function.update_of_ne h6]
    by_cases hj : j < 9
    · interval_cases j <;> simp_all [frame]
    · simp [frame,show 6 ≤ j by omega,show 9 ≤ j by omega]
  · rintro b σ hb _ ⟨mem,res,rfl,hPrev,hFrame⟩
    have hBlock := Nat.mul_le_mul_left (M*M) (Nat.succ_le_of_lt hb)
    rw [Nat.mul_succ] at hBlock
    have hOffset : ((M*M*b : ℕ) : ℤ) ≤ lim.word := by omega
    have hOffsetExpanded : (M : ℤ)*M*b ≤ lim.word := by exact_mod_cast hOffset
    have hOffsetNonneg : 0 ≤ (M : ℤ)*M*b := by positivity
    have hLoc (x : ℕ) : ((x+M*M*b : ℕ) : ℤ) = (x : ℤ)+(M : ℤ)*M*b := by simp
    have hDWord : (dst : ℤ)+(M : ℤ)*M*b ≤ lim.word := by
      rw [← hLoc]; omega
    have hSWord : (src : ℤ)+(M : ℤ)*M*b ≤ lim.word := by
      rw [← hLoc]; omega
    have hReg : (state b mem res).loc 7 = (b : ℤ) := rfl
    refine Ends.callTo (hInverse b hb mem hFrame) ?_
      (by light_side [state,hLoc,Nat.cast_mul,hReg]) (by omega) (by light_time)
    intro ret out ⟨hRet,hData,hKeep⟩
    subst ret
    refine ⟨by simp [state,setLocal,frame],out,0,?_,?_,?_⟩
    · simp [state,update_frame_setLocal,setLocal]
    · intro a ha
      obtain hlt | rfl := Nat.lt_succ_iff_lt_or_eq.mp ha
      · intro i j
        have hij := Nat.mul_le_mul_right M (Nat.succ_le_of_lt i.isLt)
        rw [Nat.succ_mul] at hij
        have hj := j.isLt
        have ha' := Nat.mul_le_mul_left (M*M) (Nat.succ_le_of_lt hlt)
        rw [Nat.mul_succ] at ha'
        change out (dst+M*M*a+i.val*M+j.val) = _
        rw [hKeep _
          (by unfold Outside; omega)
          (by unfold Apart at hDstWork; unfold Outside; omega)
          (by unfold Apart at hDstScratch; unfold Outside; omega)]
        exact hPrev a hlt i j
      · exact hData
    · intro x hd hw hs
      exact (hKeep x (by unfold Outside at hd ⊢; omega) hw hs).trans (hFrame x hd hw hs)
  · rintro _ _ ⟨mem,res,rfl,hLoaded,hFrame⟩
    exact Ends.setTo 0 ⟨rfl,hLoaded,hFrame⟩ (by light_side [state]) (by light_time)
  · rintro _ _ _ _ ⟨mem,res,rfl,_,_⟩
    light_side [state]
  · light_time
  · light_time

open Light in
/-- Build the catalog of inverses using the concrete matrix routine. -/
theorem oracleLightPhysicalRegionalCatalogInversesConcrete_meets
    {lim : Limits} {P : Program}
    {d entry pInverse pRow pEntry pPrepare pBasis pDet pStage pFind pChooseSwap pSwap pCopy pEliminate pAdd
      dst src work scratch M blocks : ℕ}
    {μ : ℕ → ℤ} (A : ℕ → Matrix (Fin M) (Fin M) (ZMod 2))
    (he : P[entry]? = some (oracleLightPhysicalRegionalCatalogInversesBody pInverse))
    (hInverse : P[pInverse]? = some (oracleLightPhysicalRegionalInverseMatrixBody pRow))
    (hRowCode : P[pRow]? = some (oracleLightPhysicalRegionalInverseRowBody pEntry))
    (hEntry : P[pEntry]? = some (oracleLightPhysicalRegionalComputeInverseEntryBody pPrepare pDet))
    (hPrep : P[pPrepare]? = some (oracleLightPhysicalRegionalCramerPrepareBody pCopy pBasis))
    (hBasis : P[pBasis]? = some oracleLightPhysicalRegionalBasisColumnBody)
    (hDet : P[pDet]? = some (selectorGoodBinaryDeterminantBody pStage))
    (hStage : P[pStage]? = some (selectorGoodBinaryStageBody pFind pChooseSwap pEliminate))
    (hFind : P[pFind]? = some selectorGoodBinaryPivotBody)
    (hChooseSwap : P[pChooseSwap]? = some (selectorGoodBinaryMaybeSwapBody pSwap))
    (hSwap : P[pSwap]? = some (selectorGoodBinarySwapBody pCopy))
    (hCopy : P[pCopy]? = some copyBody)
    (hEliminate : P[pEliminate]? = some (selectorGoodBinaryEliminateBody pAdd))
    (hAdd : P[pAdd]? = some selectorGoodBinaryRowAddBody)
    (hDepth : d+7 < lim.depth)
    (hDst : dst+M*M*blocks ≤ lim.space) (hSrc : src+M*M*blocks ≤ lim.space)
    (hBlocks : (blocks : ℤ) ≤ lim.word)
    (hWork : work+M*M+M ≤ lim.space) (hScratch : scratch+M ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word) (hWidth : (M : ℤ) ≤ lim.word)
    (hDstWork : Apart dst (M*M*blocks) work (M*M)) (hDstScratch : Apart dst (M*M*blocks) scratch M)
    (hSrcDst : Apart src (M*M*blocks) dst (M*M*blocks)) (hSrcWork : Apart src (M*M*blocks) work (M*M))
    (hSrcScratch : Apart src (M*M*blocks) scratch M) (hWorkScratch : Apart work (M*M) scratch M)
    (hA : ∀ b < blocks, SelectorGoodBinaryMatrixLoaded μ (src+M*M*b) (A b)) :
    let fuel := copyTime (M*M)+65*M+selectorGoodBinaryDeterminantTime M+120
    Meets lim P entry d [dst,src,work,M,scratch,blocks] μ (blocks*(M*(M*(fuel+60)+80)+90)+40)
      (fun ret out => ret = 0 ∧
        (∀ b < blocks, SelectorGoodBinaryMatrixLoaded out (dst+M*M*b)
          (oracleLightPhysicalRegionalInverse (A b))) ∧
        ∀ x, Outside dst (M*M*blocks) x → Outside work (M*M) x → Outside scratch M x → out x = μ x) := by
  intro fuel
  have hCall := oracleLightPhysicalRegionalCatalogInverses_meets (d := d) (work := work)
    (scratch := scratch) A he (by omega) hDst hSrc hSpace hDstWork hDstScratch (by omega)
    hScratch hWidth hBlocks (by omega) (fun b hb mem hFrame => by
      have hBound := Nat.mul_le_mul_left (M*M) (Nat.succ_le_of_lt hb)
      rw [Nat.mul_succ] at hBound
      have hData : SelectorGoodBinaryMatrixLoaded mem (src+M*M*b) (A b) := by
        intro r c
        have hRowEnd := Nat.mul_le_mul_right M (Nat.succ_le_of_lt r.isLt)
        rw [Nat.succ_mul] at hRowEnd
        have hc := c.isLt
        rw [hFrame _ (by unfold Apart at hSrcDst; unfold Outside; omega)
          (by unfold Apart at hSrcWork; unfold Outside; omega)
          (by unfold Apart at hSrcScratch; unfold Outside; omega)]
        exact hA b hb r c
      have hDst' : Apart (dst+M*M*b) (M*M) work (M*M) := by
        unfold Apart at hDstWork ⊢; omega
      have hDstS' : Apart (dst+M*M*b) (M*M) scratch M := by
        unfold Apart at hDstScratch ⊢; omega
      have hSrcD' : Apart (src+M*M*b) (M*M) (dst+M*M*b) (M*M) := by
        unfold Apart at hSrcDst ⊢; omega
      have hSrcW' : Apart (src+M*M*b) (M*M) work (M*M) := by
        unfold Apart at hSrcWork ⊢; omega
      have hSrcS' : Apart (src+M*M*b) (M*M) scratch M := by
        unfold Apart at hSrcScratch ⊢; omega
      exact oracleLightPhysicalRegionalInverseMatrixConcrete_meets (d := d+1) (A b)
        hInverse hRowCode hEntry hPrep hBasis hDet hStage hFind hChooseSwap hSwap hCopy
        hEliminate hAdd (by omega) (by omega) (by omega) hWork hScratch hSpace hOne hWidth
        hDst' hDstS' hSrcD' hSrcW' hSrcS' hWorkScratch hData)
  exact hCall.mono (by
    change blocks*(M*(M*(fuel+60)+80)+25+65)+40 ≤ _
    rw [show M*(M*(fuel+60)+80)+25+65 = M*(M*(fuel+60)+80)+90 by omega])
    (fun _ _ h => h)

open Light in
/-- Invert the restrictions before building their acceptance tables. -/
def oracleLightPhysicalRegionalInverseTablesBody (pInverses pTables : ℕ) : Stmt :=
  .call pInverses [v 4,v 5,v 6,v 7,v 8,v 2] 9 ;;
  .call pTables [v 0,v 1,v 2,v 3] 0


open Light in
/-- The additional inversion pass has polynomial work per catalog
block, with degree five in the number of retained coordinates. -/
theorem oracleLightPhysicalRegionalInverseClock_le {M blocks L : ℕ}
    (hL : 1 ≤ L) (hM : M+1 ≤ L) :
    let fuel := copyTime (M*M)+65*M+selectorGoodBinaryDeterminantTime M+120
    blocks*(M*(M*(fuel+60)+80)+90)+40 ≤ 1200*(blocks+1)*L^5 := by
  intro fuel
  have hPow (e : ℕ) : 1 ≤ L^e := Nat.one_le_pow _ _ hL
  have hMon (a b : ℕ) (h : a ≤ b) : L^a ≤ L^b := Nat.pow_le_pow_right hL h
  have hD : selectorGoodBinaryDeterminantTime M ≤ 700*L^3 :=
    (selectorGoodBinaryDeterminantTime_le M).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM _))
  have hSquare : M*M ≤ L^3 := by
    calc
      _ ≤ L*L := Nat.mul_le_mul (by omega) (by omega)
      _ = L^2 := (pow_two L).symm
      _ ≤ _ := hMon 2 3 (by decide)
  have hLinear : M ≤ L^3 := (show M ≤ L by omega).trans (by simpa only [pow_one] using hMon 1 3 (by decide))
  have hFuel : fuel+60 ≤ 967*L^3 := by
    dsimp only [fuel]
    unfold copyTime
    have h1 := Nat.mul_le_mul_left 16 hSquare
    have h2 := Nat.mul_le_mul_left 65 hLinear
    have h3 := Nat.mul_le_mul_left 186 (hPow 3)
    omega
  have hRow : M*(fuel+60)+80 ≤ 1047*L^4 := by
    have h1 := Nat.mul_le_mul (show M ≤ L by omega) hFuel
    have hc := Nat.mul_le_mul_left 80 (hPow 4)
    calc
      _ ≤ L*(967*L^3)+80*L^4 := Nat.add_le_add h1 (by simpa using hc)
      _ = _ := by ring
  have hBlock : M*(M*(fuel+60)+80)+90 ≤ 1137*L^5 := by
    have h1 := Nat.mul_le_mul (show M ≤ L by omega) hRow
    have hc := Nat.mul_le_mul_left 90 (hPow 5)
    calc
      _ ≤ L*(1047*L^4)+90*L^5 := Nat.add_le_add h1 (by simpa using hc)
      _ = _ := by ring
  calc
    _ ≤ blocks*(1137*L^5)+40*L^5 :=
      Nat.add_le_add (Nat.mul_le_mul_left blocks hBlock) (by simpa using Nat.mul_le_mul_left 40 (hPow 5))
    _ = (1137*blocks+40)*L^5 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

open Light in
/-- Materialize the retained restriction of every catalog block using
the existing row-major selected-column reader. -/
def oracleLightPhysicalRegionalRestrictionsBody (pRestrict : ℕ) : Stmt :=
  .set 6 (v 2 *' v 2) ;;
  .for 7 (v 5)
    (.call pRestrict [v 0,v 1,v 2,v 3 +' v 1 *' v 7,v 4 +' v 6 *' v 7] 8) ;;
  .set 0 (k 0)

open Light in
theorem oracleLightPhysicalRegionalRestrictions_meets
    {lim : Limits} {P : Program} {d entry pRestrict pRow source ordered dst M k blocks : ℕ}
    {μ : ℕ → ℤ} (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Q : ℕ → WalshBandBlock M k)
    (he : P[entry]? = some (oracleLightPhysicalRegionalRestrictionsBody pRestrict))
    (hRestrict : P[pRestrict]? = some (selectorGoodRestrictionBody pRow))
    (hRow : P[pRow]? = some selectorGoodRestrictionRowBody)
    (hDepth : d+1 < lim.depth)
    (hSource : source+M*(M+k) ≤ lim.space) (hOrder : ordered+(M+k)*blocks ≤ lim.space)
    (hDst : dst+M*M*blocks ≤ lim.space)
    (hSourceSep : Apart dst (M*M*blocks) source (M*(M+k)))
    (hOrderSep : Apart dst (M*M*blocks) ordered ((M+k)*blocks))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hM : (M : ℤ) ≤ lim.word) (hCols : ((M+k : ℕ) : ℤ) ≤ lim.word)
    (hProduct : ((M*M : ℕ) : ℤ) ≤ lim.word) (hBlocks : (blocks : ℤ) ≤ lim.word)
    (hΓ : ∀ i j, μ (source+i.val*(M+k)+j.val) = ((Γ i j).val : ℤ))
    (hSites : ∀ b < blocks, ∀ j : Fin M, μ (ordered+(M+k)*b+j.val) =
      ((binaryLocatorIndex M k (Q b)) (.inl j)).val) :
    Meets lim P entry d [source,((M+k : ℕ) : ℤ),M,ordered,dst,blocks] μ
      (blocks*(selectorGoodRestrictionTime M+65)+40)
      (fun ret out => ret = 0 ∧
        (∀ b < blocks, SelectorGoodBinaryMatrixLoaded out (dst+M*M*b) (walshInnerRestriction Γ (Q b))) ∧
        SameOutside μ out dst (M*M*blocks)) := by
  let state (j : ℕ) (mem : ℕ → ℤ) (res : ℤ) :=
    State.mk (frame [source,((M+k : ℕ) : ℤ),M,ordered,dst,blocks,((M*M : ℕ) : ℤ),j,res]) mem
  let inv (j : ℕ) (σ : State) := ∃ mem res, σ = state j mem res ∧
    (∀ b < j, SelectorGoodBinaryMatrixLoaded mem (dst+M*M*b) (walshInnerRestriction Γ (Q b))) ∧
    SameOutside μ mem dst (M*M*blocks)
  apply Meets.of_body he
  unfold oracleLightPhysicalRegionalRestrictionsBody
  refine Ends.next 8 (Ends.setVal (((M*M : ℕ) : ℤ)) ?_ (by light_side [Nat.cast_mul]) (by light_time))
    (by light_time)
  refine Ends.next (blocks*(selectorGoodRestrictionTime M+65)+15)
    (Ends.for inv blocks (selectorGoodRestrictionTime M+55)
      ?_ ?_ ?_ ?_ hBlocks ?_) ?_
  · refine ⟨μ,0,?_,by omega,SameOn.refl⟩
    congr 1
    funext j
    change Function.update (Function.update (frame [↑source,↑(M+k),↑M,↑ordered,↑dst,↑blocks]) 6
      ((M*M : ℕ) : ℤ)) 7 0 j =
      frame [↑source,↑(M+k),↑M,↑ordered,↑dst,↑blocks,↑(M*M),↑(0 : ℕ),0] j
    by_cases h7 : j = 7
    · subst j; rfl
    by_cases h6 : j = 6
    · subst j; simp [frame]
    rw [Function.update_of_ne h7,Function.update_of_ne h6]
    by_cases hj : j < 9
    · interval_cases j <;> simp_all [frame]
    · simp [frame,show 6 ≤ j by omega,show 9 ≤ j by omega]
  · rintro b σ hb _ ⟨mem,res,rfl,hPrev,hFrame⟩
    have hBlock := Nat.mul_le_mul_left (M*M) (Nat.succ_le_of_lt hb)
    rw [Nat.mul_succ] at hBlock
    have hSiteBound := Nat.mul_le_mul_left (M+k) (Nat.succ_le_of_lt hb)
    rw [Nat.mul_succ] at hSiteBound
    have hDstRoom : dst+M*M*b+M*M ≤ lim.space := by omega
    have hSiteRoom : ordered+(M+k)*b+M ≤ lim.space := by omega
    have hSourceSep' : Apart (dst+M*M*b) (M*M) source (M*(M+k)) := by
      unfold Apart at hSourceSep ⊢; omega
    have hSiteSep : Apart (dst+M*M*b) (M*M) (ordered+(M+k)*b) M := by
      unfold Apart at hOrderSep ⊢; omega
    have hMatrix (i : Fin M) (j : Fin (M+k)) :
        mem (source+i.val*(M+k)+j.val) = ((Γ i j).val : ℤ) := by
      have hRowEnd := Nat.mul_le_mul_right (M+k) (Nat.succ_le_of_lt i.isLt)
      rw [Nat.succ_mul] at hRowEnd
      have hj := j.isLt
      rw [hFrame _ (by unfold Apart at hSourceSep; unfold Outside; omega)]
      exact hΓ i j
    have hSiteData (j : Fin M) : mem (ordered+(M+k)*b+j.val) =
        ((binaryLocatorIndex M k (Q b)) (.inl j)).val := by
      have hj := j.isLt
      rw [hFrame _ (by unfold Apart at hOrderSep; unfold Outside; omega)]
      exact hSites b hb j
    have hCall := selectorGoodRestriction_meets (d := d+1) Γ
      (fun j => (binaryLocatorIndex M k (Q b)) (.inl j))
      hRestrict hRow (by omega) hSpace hOne hCols hSource hDstRoom hSiteRoom
      hSourceSep' hSiteSep hMatrix hSiteData
    have hD : (dst : ℤ)+(M : ℤ)*M*b ≤ lim.word := by
      have hh : ((dst+M*M*b : ℕ) : ℤ) ≤ lim.word := by omega
      exact_mod_cast hh
    have hS : (ordered : ℤ)+((M+k : ℕ) : ℤ)*b ≤ lim.word := by
      have hh : ((ordered+(M+k)*b : ℕ) : ℤ) ≤ lim.word := by omega
      exact_mod_cast hh
    have hDO : (M : ℤ)*M*b ≤ lim.word := by
      have hh : ((M*M*b : ℕ) : ℤ) ≤ lim.word := by omega
      exact_mod_cast hh
    have hSO : ((M+k : ℕ) : ℤ)*b ≤ lim.word := by
      have hh : (((M+k)*b : ℕ) : ℤ) ≤ lim.word := by omega
      exact_mod_cast hh
    have hDON : 0 ≤ (M : ℤ)*M*b := by positivity
    have hSON : 0 ≤ ((M+k : ℕ) : ℤ)*b := by positivity
    have hS' : (ordered : ℤ)+(M+k : ℤ)*b ≤ lim.word := by exact_mod_cast hS
    have hSO' : (M+k : ℤ)*b ≤ lim.word := by exact_mod_cast hSO
    have hSON' : 0 ≤ (M+k : ℤ)*b := by positivity
    have hReg : (state b mem res).loc 7 = (b : ℤ) := rfl
    refine Ends.callTo hCall ?_ (by light_side [state,Nat.cast_mul,hReg]) (by omega) (by light_time)
    intro ret out ⟨hRet,hData,hKeep⟩
    subst ret
    refine ⟨by simp [setLocal,frame],out,0,?_,?_,?_⟩
    · simp [state,update_frame_setLocal,setLocal]
    · intro a ha
      obtain hlt | rfl := Nat.lt_succ_iff_lt_or_eq.mp ha
      · intro i j
        have hij := Nat.mul_le_mul_right M (Nat.succ_le_of_lt i.isLt)
        rw [Nat.succ_mul] at hij
        have hj := j.isLt
        have hBefore := Nat.mul_le_mul_left (M*M) (Nat.succ_le_of_lt hlt)
        rw [Nat.mul_succ] at hBefore
        change out (dst+M*M*a+i.val*M+j.val) = _
        rw [hKeep _ (by unfold Outside; omega)]
        exact hPrev a hlt i j
      · exact hData
    · intro x hx
      exact (hKeep x (by unfold Outside at hx ⊢; omega)).trans (hFrame x hx)
  · rintro _ _ ⟨mem,res,rfl,hLoaded,hFrame⟩
    exact Ends.setTo 0 ⟨rfl,hLoaded,hFrame⟩ (by light_side [state]) (by light_time)
  · rintro _ _ _ _ ⟨mem,res,rfl,_,_⟩
    light_side [state]
  · light_time
  · light_time

open Light in
/-- Hand the freshly materialized catalog restrictions to the native
inversion pass. -/
def oracleLightPhysicalRegionalRestrictInvertBody (pRestrict pInvert : ℕ) : Stmt :=
  .call pRestrict [v 0,v 1,v 2,v 3,v 4,v 5] 9 ;;
  .call pInvert [v 6,v 4,v 7,v 2,v 8,v 5] 0

open Light in
theorem oracleLightPhysicalRegionalRestrictInvert_meets
    {lim : Limits} {P : Program} {d entry pRestrict pInvert source ordered restricted M k blocks
      inverses work scratch restrictTime invertTime : ℕ} {μ : ℕ → ℤ}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Q : ℕ → WalshBandBlock M k)
    (he : P[entry]? = some (oracleLightPhysicalRegionalRestrictInvertBody pRestrict pInvert))
    (hDepth : d < lim.depth)
    (hArgs : ∀ x ∈ [source,M+k,M,ordered,restricted,blocks,inverses,work,scratch], (x : ℤ) ≤ lim.word)
    (hRestrict : Meets lim P pRestrict (d+1) [source,((M+k : ℕ) : ℤ),M,ordered,restricted,blocks]
      μ restrictTime (fun ret out => ret = 0 ∧
        (∀ b < blocks, SelectorGoodBinaryMatrixLoaded out (restricted+M*M*b) (walshInnerRestriction Γ (Q b))) ∧
        SameOutside μ out restricted (M*M*blocks)))
    (hInvert : ∀ mem,
      (∀ b < blocks, SelectorGoodBinaryMatrixLoaded mem (restricted+M*M*b) (walshInnerRestriction Γ (Q b))) →
      SameOutside μ mem restricted (M*M*blocks) →
      Meets lim P pInvert (d+1) [inverses,restricted,work,M,scratch,blocks] mem invertTime
        (fun ret out => ret = 0 ∧
          (∀ b < blocks, SelectorGoodBinaryMatrixLoaded out (inverses+M*M*b)
            (oracleLightPhysicalRegionalInverse (walshInnerRestriction Γ (Q b)))) ∧
          ∀ x, Outside inverses (M*M*blocks) x → Outside work (M*M) x →
            Outside scratch M x → out x = mem x)) :
    Meets lim P entry d [source,((M+k : ℕ) : ℤ),M,ordered,restricted,blocks,inverses,work,scratch]
      μ (restrictTime+invertTime+45)
      (fun ret out => ret = 0 ∧
        (∀ b < blocks, SelectorGoodBinaryMatrixLoaded out (inverses+M*M*b)
          (oracleLightPhysicalRegionalInverse (walshInnerRestriction Γ (Q b)))) ∧
        ∀ x, Outside restricted (M*M*blocks) x → Outside inverses (M*M*blocks) x →
          Outside work (M*M) x → Outside scratch M x → out x = μ x) := by
  have hSource := hArgs source (by simp)
  have hCols := hArgs (M+k) (by simp)
  have hM := hArgs M (by simp)
  have hOrder := hArgs ordered (by simp)
  have hRestricted := hArgs restricted (by simp)
  have hBlocks := hArgs blocks (by simp)
  have hInverses := hArgs inverses (by simp)
  have hWork := hArgs work (by simp)
  have hScratch := hArgs scratch (by simp)
  apply Meets.of_body he
  unfold oracleLightPhysicalRegionalRestrictInvertBody
  light_call hRestrict with ret mid hPost
  obtain ⟨_,hData,hFrame⟩ := hPost
  exact Ends.callTo (hInvert mid hData hFrame) (fun _ _ h => ⟨h.1,h.2.1,
    fun x hr hi hw hs => (h.2.2 x hi hw hs).trans (hFrame x hr)⟩)
    (by light_side) hDepth (by light_time)

open Light in
/-- Produce catalog inverses directly from the locator matrix and ordered sites. -/
theorem oracleLightPhysicalRegionalRestrictInvertConcrete_meets
    {lim : Limits} {P : Program}
    {d entry pRestrictCatalog pRestrict pRestrictRow pInvertCatalog pInverse pRow pEntry pPrepare pBasis pDet pStage pFind pChooseSwap pSwap pCopy pEliminate pAdd
      dst src work scratch M k blocks source ordered : ℕ}
    {μ : ℕ → ℤ} (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Q : ℕ → WalshBandBlock M k)
    (he : P[entry]? = some (oracleLightPhysicalRegionalRestrictInvertBody pRestrictCatalog pInvertCatalog))
    (hRestrictCatalog : P[pRestrictCatalog]? = some (oracleLightPhysicalRegionalRestrictionsBody pRestrict))
    (hRestrict : P[pRestrict]? = some (selectorGoodRestrictionBody pRestrictRow))
    (hRestrictRow : P[pRestrictRow]? = some selectorGoodRestrictionRowBody)
    (hInvertCatalog : P[pInvertCatalog]? = some (oracleLightPhysicalRegionalCatalogInversesBody pInverse))
    (hInverse : P[pInverse]? = some (oracleLightPhysicalRegionalInverseMatrixBody pRow))
    (hRowCode : P[pRow]? = some (oracleLightPhysicalRegionalInverseRowBody pEntry))
    (hEntry : P[pEntry]? = some (oracleLightPhysicalRegionalComputeInverseEntryBody pPrepare pDet))
    (hPrep : P[pPrepare]? = some (oracleLightPhysicalRegionalCramerPrepareBody pCopy pBasis))
    (hBasis : P[pBasis]? = some oracleLightPhysicalRegionalBasisColumnBody)
    (hDet : P[pDet]? = some (selectorGoodBinaryDeterminantBody pStage))
    (hStage : P[pStage]? = some (selectorGoodBinaryStageBody pFind pChooseSwap pEliminate))
    (hFind : P[pFind]? = some selectorGoodBinaryPivotBody)
    (hChooseSwap : P[pChooseSwap]? = some (selectorGoodBinaryMaybeSwapBody pSwap))
    (hSwap : P[pSwap]? = some (selectorGoodBinarySwapBody pCopy))
    (hCopy : P[pCopy]? = some copyBody)
    (hEliminate : P[pEliminate]? = some (selectorGoodBinaryEliminateBody pAdd))
    (hAdd : P[pAdd]? = some selectorGoodBinaryRowAddBody)
    (hDepth : d+8 < lim.depth)
    (hDst : dst+M*M*blocks ≤ lim.space) (hSrc : src+M*M*blocks ≤ lim.space)
    (hBlocks : (blocks : ℤ) ≤ lim.word)
    (hWork : work+M*M+M ≤ lim.space) (hScratch : scratch+M ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word) (hWidth : (M : ℤ) ≤ lim.word)
    (hDstWork : Apart dst (M*M*blocks) work (M*M)) (hDstScratch : Apart dst (M*M*blocks) scratch M)
    (hSrcDst : Apart src (M*M*blocks) dst (M*M*blocks)) (hSrcWork : Apart src (M*M*blocks) work (M*M))
    (hSrcScratch : Apart src (M*M*blocks) scratch M) (hWorkScratch : Apart work (M*M) scratch M)
    (hSource : source+M*(M+k) ≤ lim.space) (hOrder : ordered+(M+k)*blocks ≤ lim.space)
    (hSourceSep : Apart src (M*M*blocks) source (M*(M+k)))
    (hOrderSep : Apart src (M*M*blocks) ordered ((M+k)*blocks))
    (hCols : ((M+k : ℕ) : ℤ) ≤ lim.word)
    (hProduct : ((M*M : ℕ) : ℤ) ≤ lim.word)
    (hΓ : ∀ i j, μ (source+i.val*(M+k)+j.val) = ((Γ i j).val : ℤ))
    (hSites : ∀ b < blocks, ∀ j : Fin M, μ (ordered+(M+k)*b+j.val) =
      ((binaryLocatorIndex M k (Q b)) (.inl j)).val) :
    let fuel := copyTime (M*M)+65*M+selectorGoodBinaryDeterminantTime M+120
    let restrictTime := blocks*(selectorGoodRestrictionTime M+65)+40
    let invertTime := blocks*(M*(M*(fuel+60)+80)+90)+40
    Meets lim P entry d [source,((M+k : ℕ) : ℤ),M,ordered,src,blocks,dst,work,scratch]
      μ (restrictTime+invertTime+45)
      (fun ret out => ret = 0 ∧
        (∀ b < blocks, SelectorGoodBinaryMatrixLoaded out (dst+M*M*b)
          (oracleLightPhysicalRegionalInverse (walshInnerRestriction Γ (Q b)))) ∧
        ∀ x, Outside src (M*M*blocks) x → Outside dst (M*M*blocks) x →
          Outside work (M*M) x → Outside scratch M x → out x = μ x) := by
  intro fuel restrictTime invertTime
  have hRestrictRun := oracleLightPhysicalRegionalRestrictions_meets (d := d+1) Γ Q
    hRestrictCatalog hRestrict hRestrictRow (by omega) hSource hOrder hSrc hSourceSep hOrderSep
    hSpace hOne hWidth hCols hProduct hBlocks hΓ hSites
  refine oracleLightPhysicalRegionalRestrictInvert_meets (d := d) Γ Q he (by omega) ?_
    hRestrictRun ?_
  · intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · intro mem hA _
    exact oracleLightPhysicalRegionalCatalogInversesConcrete_meets (d := d+1)
      (fun b => walshInnerRestriction Γ (Q b)) hInvertCatalog hInverse hRowCode hEntry
      hPrep hBasis hDet hStage hFind hChooseSwap hSwap hCopy hEliminate hAdd
      (by omega) hDst hSrc hBlocks hWork hScratch hSpace hOne hWidth
      hDstWork hDstScratch hSrcDst hSrcWork hSrcScratch hWorkScratch hA

open Light in
/-- Decode the catalog's packed masks into ordered locator arrays.
The first M words of each array are the restriction's retained columns. -/
def oracleLightPhysicalRegionalOrderedSitesBody (pLocator : ℕ) : Stmt :=
  .for 7 (v 6)
    (.call pLocator [M (v 0 +' v 7),v 1,v 2,v 3 +' (v 4 +' v 5) *' v 7,v 4,v 5] 8) ;;
  .set 0 (k 0)

open Light in
theorem oracleLightPhysicalRegionalOrderedSites_meets
    {lim : Limits} {P : Program}
    {d entry pLocator pBits pLists packed powers scratch ordered M k blocks : ℕ}
    {μ : ℕ → ℤ} (Q : ℕ → WalshBandBlock M k)
    (he : P[entry]? = some (oracleLightPhysicalRegionalOrderedSitesBody pLocator))
    (hLocator : P[pLocator]? = some (walshPackedMaskLocatorBody pBits pLists))
    (hBits : P[pBits]? = some walshPackedSelectorBitsBody)
    (hLists : P[pLists]? = some walshMaskLocatorListsBody)
    (hDepth : d+1 < lim.depth)
    (hPacked : packed+blocks ≤ lim.space)
    (hPow : powers+(M+k) ≤ lim.space) (hScratch : scratch+(M+k) ≤ lim.space)
    (hOrder : ordered+(M+k)*blocks ≤ lim.space)
    (hPackOrder : Apart ordered ((M+k)*blocks) packed blocks)
    (hPackScratch : Apart scratch (M+k) packed blocks)
    (hPowOrder : Apart ordered ((M+k)*blocks) powers (M+k))
    (hPowScratch : Apart powers (M+k) scratch (M+k))
    (hOrderScratch : Apart ordered ((M+k)*blocks) scratch (M+k))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hCols : ((M+k : ℕ) : ℤ) ≤ lim.word)
    (hBound : ((2^(M+k) : ℕ) : ℤ) ≤ lim.word)
    (hPowers : ∀ i < M+k, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hMask : ∀ b < blocks, μ (packed+b) =
      ((walshWordIndex (M+k) (fun j => decide (j ∈ (Q b).val))).val : ℤ)) :
    Meets lim P entry d [packed,powers,scratch,ordered,M,k,blocks] μ
      (blocks*(walshPackedMaskLocatorTime M k+65)+25)
      (fun ret out => ret = 0 ∧
        (∀ b < blocks, ∀ j : Fin M, out (ordered+(M+k)*b+j.val) =
          (((binaryLocatorIndex M k (Q b)) (.inl j)).val : ℤ)) ∧
        ∀ x, Outside ordered ((M+k)*blocks) x → Outside scratch (M+k) x → out x = μ x) := by
  let state (j : ℕ) (mem : ℕ → ℤ) (res : ℤ) :=
    State.mk (frame [packed,powers,scratch,ordered,M,k,blocks,j,res]) mem
  let inv (j : ℕ) (σ : State) := ∃ mem res, σ = state j mem res ∧
    (∀ b < j, ∀ r : Fin M, mem (ordered+(M+k)*b+r.val) =
      (((binaryLocatorIndex M k (Q b)) (.inl r)).val : ℤ)) ∧
    ∀ x, Outside ordered ((M+k)*blocks) x → Outside scratch (M+k) x → mem x = μ x
  apply Meets.of_body he
  unfold oracleLightPhysicalRegionalOrderedSitesBody
  refine Ends.next (blocks*(walshPackedMaskLocatorTime M k+65)+15)
    (Ends.for inv blocks (walshPackedMaskLocatorTime M k+55)
      ?_ ?_ ?_ ?_ (by omega) ?_) ?_
  · refine ⟨μ,0,?_,by omega,fun _ _ _ => rfl⟩
    congr 1
    funext j
    have h := frame_append_zeros [↑packed,↑powers,↑scratch,↑ordered,↑M,↑k,↑blocks] 2
    rw [Function.update_apply]
    by_cases hj : j = 7
    · subst j; rfl
    · simpa [state,hj] using congrFun h.symm j
  · rintro b σ hb _ ⟨mem,res,rfl,hPrev,hFrame⟩
    have hBlock := Nat.mul_le_mul_left (M+k) (Nat.succ_le_of_lt hb)
    rw [Nat.mul_succ] at hBlock
    have hSep : Apart scratch (M+k) (ordered+(M+k)*b) (M+k) := by
      unfold Apart at hOrderScratch ⊢; omega
    have hP (i : ℕ) (hi : i < M+k) : mem (powers+i) = ((2^i : ℕ) : ℤ) := by
      rw [hFrame _ (by unfold Apart at hPowOrder; unfold Outside; omega)
        (by unfold Apart at hPowScratch; unfold Outside; omega)]
      exact hPowers i hi
    have hRank := hMask b hb
    have hr : mem (packed+b) = ((walshWordIndex (M+k) (fun j => decide (j ∈ (Q b).val))).val : ℤ) := by
      rw [hFrame _ (by unfold Apart at hPackOrder; unfold Outside; omega)
        (by unfold Apart at hPackScratch; unfold Outside; omega)]
      exact hRank
    have hRankFit : |mem (packed+b)| ≤ lim.word := by
      rw [hr]
      have h := (walshWordIndex (M+k) (fun j => decide (j ∈ (Q b).val))).isLt
      rw [abs_of_nonneg (by positivity)]
      omega
    have hZ : ((packed : ℤ)+(b : ℤ)).toNat = packed+b := by omega
    have hOff : ((M+k : ℕ) : ℤ)*b ≤ lim.word := by
      have h : (((M+k)*b : ℕ) : ℤ) ≤ lim.word := by omega
      exact_mod_cast h
    have hOffN : 0 ≤ ((M+k : ℕ) : ℤ)*b := by positivity
    have hAddr : (ordered : ℤ)+((M+k : ℕ) : ℤ)*b ≤ lim.word := by
      have h : ((ordered+(M+k)*b : ℕ) : ℤ) ≤ lim.word := by omega
      exact_mod_cast h
    have hCall := walshPackedMaskLocator_meets (d := d+1) (dst := ordered+(M+k)*b)
      (Q b) hLocator hBits hLists (by omega) hP hPow hScratch (by omega) hPowScratch hSep hSpace hOne hBound
    have hOff' : (M+k : ℤ)*b ≤ lim.word := by exact_mod_cast hOff
    have hOffN' : 0 ≤ (M+k : ℤ)*b := by positivity
    have hAddr' : (ordered : ℤ)+(M+k : ℤ)*b ≤ lim.word := by exact_mod_cast hAddr
    have hReg : (state b mem res).loc 7 = (b : ℤ) := rfl
    have hRankNonneg : 0 ≤ mem (packed+b) := by rw [hr]; positivity
    refine Ends.callTo hCall ?_ (by light_side [state,hZ,hr,Nat.cast_add,Nat.cast_mul,hReg]) (by omega) (by light_time)
    intro ret out ⟨hRet,hData,hKeep⟩
    subst ret
    refine ⟨by simp [setLocal,frame],out,0,?_,?_,?_⟩
    · simp [state,update_frame_setLocal,setLocal]
    · intro a ha r
      obtain hlt | rfl := Nat.lt_succ_iff_lt_or_eq.mp ha
      · have hBefore := Nat.mul_le_mul_left (M+k) (Nat.succ_le_of_lt hlt)
        rw [Nat.mul_succ] at hBefore
        have hr' := r.isLt
        change out (ordered+(M+k)*a+r.val) = _
        rw [hKeep _ (by unfold Apart at hOrderScratch; unfold Outside; omega)
          (by unfold Outside; omega)]
        exact hPrev a hlt r
      · simpa using hData (finSumFinEquiv (.inl r))
    · intro x ho hs
      exact (hKeep x hs (by unfold Outside at ho ⊢; omega)).trans (hFrame x ho hs)
  · rintro _ _ ⟨mem,res,rfl,hLoaded,hFrame⟩
    exact Ends.setTo 0 ⟨rfl,hLoaded,hFrame⟩ (by light_side [state]) (by light_time)
  · rintro _ _ _ _ ⟨mem,res,rfl,_,_⟩
    light_side [state]
  · light_time
  · light_time

open Light in
/-- Decode the packed masks and immediately use the retained arrays to
construct the catalog inverses. -/
def oracleLightPhysicalRegionalPackedInversesBody (pSites pInvert : ℕ) : Stmt :=
  .call pSites [v 0,v 1,v 2,v 3,v 4,v 5,v 6] 12 ;;
  .call pInvert [v 7,v 4 +' v 5,v 4,v 3,v 8,v 6,v 9,v 10,v 11] 0

open Light in
theorem oracleLightPhysicalRegionalPackedInverses_meets
    {lim : Limits} {P : Program}
    {d entry pSites pInvert packed powers siteScratch ordered M k blocks
      source restricted inverses work scratch siteTime invertTime : ℕ} {μ : ℕ → ℤ}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Q : ℕ → WalshBandBlock M k)
    (he : P[entry]? = some (oracleLightPhysicalRegionalPackedInversesBody pSites pInvert))
    (hDepth : d < lim.depth)
    (hArgs : ∀ x ∈ [packed,powers,siteScratch,ordered,M,k,blocks,source,restricted,inverses,
      work,scratch,M+k], (x : ℤ) ≤ lim.word)
    (hSites : Meets lim P pSites (d+1) [packed,powers,siteScratch,ordered,M,k,blocks]
      μ siteTime (fun ret out => ret = 0 ∧
        (∀ b < blocks, ∀ j : Fin M, out (ordered+(M+k)*b+j.val) =
          (((binaryLocatorIndex M k (Q b)) (.inl j)).val : ℤ)) ∧
        ∀ x, Outside ordered ((M+k)*blocks) x → Outside siteScratch (M+k) x → out x = μ x))
    (hInvert : ∀ mem,
      (∀ b < blocks, ∀ j : Fin M, mem (ordered+(M+k)*b+j.val) =
        (((binaryLocatorIndex M k (Q b)) (.inl j)).val : ℤ)) →
      (∀ x, Outside ordered ((M+k)*blocks) x → Outside siteScratch (M+k) x → mem x = μ x) →
      Meets lim P pInvert (d+1) [source,((M+k : ℕ) : ℤ),M,ordered,restricted,blocks,inverses,work,scratch]
        mem invertTime (fun ret out => ret = 0 ∧
          (∀ b < blocks, SelectorGoodBinaryMatrixLoaded out (inverses+M*M*b)
            (oracleLightPhysicalRegionalInverse (walshInnerRestriction Γ (Q b)))) ∧
          ∀ x, Outside restricted (M*M*blocks) x → Outside inverses (M*M*blocks) x →
            Outside work (M*M) x → Outside scratch M x → out x = mem x)) :
    Meets lim P entry d
      [packed,powers,siteScratch,ordered,M,k,blocks,source,restricted,inverses,work,scratch] μ
      (siteTime+invertTime+60)
      (fun ret out => ret = 0 ∧
        (∀ b < blocks, SelectorGoodBinaryMatrixLoaded out (inverses+M*M*b)
          (oracleLightPhysicalRegionalInverse (walshInnerRestriction Γ (Q b)))) ∧
        ∀ x, Outside ordered ((M+k)*blocks) x → Outside siteScratch (M+k) x →
          Outside restricted (M*M*blocks) x → Outside inverses (M*M*blocks) x →
          Outside work (M*M) x → Outside scratch M x → out x = μ x) := by
  have hPacked := hArgs packed (by simp)
  have hPowers := hArgs powers (by simp)
  have hSiteScratch := hArgs siteScratch (by simp)
  have hOrdered := hArgs ordered (by simp)
  have hM := hArgs M (by simp)
  have hk := hArgs k (by simp)
  have hBlocks := hArgs blocks (by simp)
  have hSource := hArgs source (by simp)
  have hRestricted := hArgs restricted (by simp)
  have hInverses := hArgs inverses (by simp)
  have hWork := hArgs work (by simp)
  have hScratch := hArgs scratch (by simp)
  have hCols := hArgs (M+k) (by simp)
  apply Meets.of_body he
  unfold oracleLightPhysicalRegionalPackedInversesBody
  light_call hSites with ret mid hPost
  obtain ⟨_,hData,hFrame⟩ := hPost
  exact Ends.callTo (hInvert mid hData hFrame) (fun _ _ h => ⟨h.1,h.2.1,
    fun x ho hss hr hi hw hs => (h.2.2 x hr hi hw hs).trans (hFrame x ho hss)⟩)
    (by light_side [Nat.cast_add]) hDepth (by light_time)

open Light in
/-- Instantiate packed-mask decoding and inversion with all native procedures. -/
theorem oracleLightPhysicalRegionalPackedInversesConcrete_meets
    {lim : Limits} {P : Program}
    {d entry pSites pLocator pBits pLists pRestrictInvert pRestrictCatalog pRestrict pRestrictRow pInvertCatalog pInverse pRow pEntry pPrepare pBasis pDet pStage pFind pChooseSwap pSwap pCopy pEliminate pAdd
      dst src work scratch M k blocks source ordered packed powers siteScratch : ℕ}
    {μ : ℕ → ℤ} (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Q : ℕ → WalshBandBlock M k)
    (he : P[entry]? = some (oracleLightPhysicalRegionalPackedInversesBody pSites pRestrictInvert))
    (hSiteCode : P[pSites]? = some (oracleLightPhysicalRegionalOrderedSitesBody pLocator))
    (hLocator : P[pLocator]? = some (walshPackedMaskLocatorBody pBits pLists))
    (hBits : P[pBits]? = some walshPackedSelectorBitsBody)
    (hLists : P[pLists]? = some walshMaskLocatorListsBody)
    (hRestrictInvert : P[pRestrictInvert]? = some (oracleLightPhysicalRegionalRestrictInvertBody pRestrictCatalog pInvertCatalog))
    (hRestrictCatalog : P[pRestrictCatalog]? = some (oracleLightPhysicalRegionalRestrictionsBody pRestrict))
    (hRestrict : P[pRestrict]? = some (selectorGoodRestrictionBody pRestrictRow))
    (hRestrictRow : P[pRestrictRow]? = some selectorGoodRestrictionRowBody)
    (hInvertCatalog : P[pInvertCatalog]? = some (oracleLightPhysicalRegionalCatalogInversesBody pInverse))
    (hInverse : P[pInverse]? = some (oracleLightPhysicalRegionalInverseMatrixBody pRow))
    (hRowCode : P[pRow]? = some (oracleLightPhysicalRegionalInverseRowBody pEntry))
    (hEntry : P[pEntry]? = some (oracleLightPhysicalRegionalComputeInverseEntryBody pPrepare pDet))
    (hPrep : P[pPrepare]? = some (oracleLightPhysicalRegionalCramerPrepareBody pCopy pBasis))
    (hBasis : P[pBasis]? = some oracleLightPhysicalRegionalBasisColumnBody)
    (hDet : P[pDet]? = some (selectorGoodBinaryDeterminantBody pStage))
    (hStage : P[pStage]? = some (selectorGoodBinaryStageBody pFind pChooseSwap pEliminate))
    (hFind : P[pFind]? = some selectorGoodBinaryPivotBody)
    (hChooseSwap : P[pChooseSwap]? = some (selectorGoodBinaryMaybeSwapBody pSwap))
    (hSwap : P[pSwap]? = some (selectorGoodBinarySwapBody pCopy))
    (hCopy : P[pCopy]? = some copyBody)
    (hEliminate : P[pEliminate]? = some (selectorGoodBinaryEliminateBody pAdd))
    (hAdd : P[pAdd]? = some selectorGoodBinaryRowAddBody)
    (hDepth : d+9 < lim.depth)
    (hDst : dst+M*M*blocks ≤ lim.space) (hSrc : src+M*M*blocks ≤ lim.space)
    (hBlocks : (blocks : ℤ) ≤ lim.word)
    (hWork : work+M*M+M ≤ lim.space) (hScratch : scratch+M ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word) (hWidth : (M : ℤ) ≤ lim.word)
    (hDstWork : Apart dst (M*M*blocks) work (M*M)) (hDstScratch : Apart dst (M*M*blocks) scratch M)
    (hSrcDst : Apart src (M*M*blocks) dst (M*M*blocks)) (hSrcWork : Apart src (M*M*blocks) work (M*M))
    (hSrcScratch : Apart src (M*M*blocks) scratch M) (hWorkScratch : Apart work (M*M) scratch M)
    (hSource : source+M*(M+k) ≤ lim.space) (hOrder : ordered+(M+k)*blocks ≤ lim.space)
    (hSourceSep : Apart src (M*M*blocks) source (M*(M+k)))
    (hOrderSep : Apart src (M*M*blocks) ordered ((M+k)*blocks))
    (hCols : ((M+k : ℕ) : ℤ) ≤ lim.word)
    (hProduct : ((M*M : ℕ) : ℤ) ≤ lim.word)
    (hΓ : ∀ i j, μ (source+i.val*(M+k)+j.val) = ((Γ i j).val : ℤ))
    (hPacked : packed+blocks ≤ lim.space)
    (hPowerRoom : powers+(M+k) ≤ lim.space) (hSiteScratch : siteScratch+(M+k) ≤ lim.space)
    (hPackOrder : Apart ordered ((M+k)*blocks) packed blocks)
    (hPackScratch : Apart siteScratch (M+k) packed blocks)
    (hPowOrder : Apart ordered ((M+k)*blocks) powers (M+k))
    (hPowScratch : Apart powers (M+k) siteScratch (M+k))
    (hOrderScratch : Apart ordered ((M+k)*blocks) siteScratch (M+k))
    (hΓOrder : Apart ordered ((M+k)*blocks) source (M*(M+k)))
    (hΓScratch : Apart siteScratch (M+k) source (M*(M+k)))
    (hBound : ((2^(M+k) : ℕ) : ℤ) ≤ lim.word)
    (hPowers : ∀ i < M+k, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hMask : ∀ b < blocks, μ (packed+b) =
      ((walshWordIndex (M+k) (fun j => decide (j ∈ (Q b).val))).val : ℤ)) :
    let fuel := copyTime (M*M)+65*M+selectorGoodBinaryDeterminantTime M+120
    let restrictTime := blocks*(selectorGoodRestrictionTime M+65)+40
    let invertTime := blocks*(M*(M*(fuel+60)+80)+90)+40
    let siteTime := blocks*(walshPackedMaskLocatorTime M k+65)+25
    Meets lim P entry d [packed,powers,siteScratch,ordered,M,k,blocks,source,src,dst,work,scratch] μ
      (siteTime+(restrictTime+invertTime+45)+60)
      (fun ret out => ret = 0 ∧
        (∀ b < blocks, SelectorGoodBinaryMatrixLoaded out (dst+M*M*b)
          (oracleLightPhysicalRegionalInverse (walshInnerRestriction Γ (Q b)))) ∧
        ∀ x, Outside ordered ((M+k)*blocks) x → Outside siteScratch (M+k) x →
          Outside src (M*M*blocks) x → Outside dst (M*M*blocks) x →
          Outside work (M*M) x → Outside scratch M x → out x = μ x) := by
  intro fuel restrictTime invertTime siteTime
  have hSites := oracleLightPhysicalRegionalOrderedSites_meets (d := d+1) Q
    hSiteCode hLocator hBits hLists (by omega) hPacked hPowerRoom hSiteScratch hOrder
    hPackOrder hPackScratch hPowOrder hPowScratch hOrderScratch hSpace hOne hCols hBound hPowers hMask
  refine oracleLightPhysicalRegionalPackedInverses_meets (d := d) Γ Q he (by omega) ?_ hSites ?_
  · intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · intro mem hSiteData hFrame
    have hLoaded (i : Fin M) (j : Fin (M+k)) :
        mem (source+i.val*(M+k)+j.val) = ((Γ i j).val : ℤ) := by
      have hRowEnd := Nat.mul_le_mul_right (M+k) (Nat.succ_le_of_lt i.isLt)
      rw [Nat.succ_mul] at hRowEnd
      have hj := j.isLt
      rw [hFrame _ (by unfold Apart at hΓOrder; unfold Outside; omega)
        (by unfold Apart at hΓScratch; unfold Outside; omega)]
      exact hΓ i j
    exact oracleLightPhysicalRegionalRestrictInvertConcrete_meets (d := d+1) Γ Q
      hRestrictInvert hRestrictCatalog hRestrict hRestrictRow hInvertCatalog hInverse
      hRowCode hEntry hPrep hBasis hDet hStage hFind hChooseSwap hSwap hCopy hEliminate hAdd
      (by omega) hDst hSrc hBlocks hWork hScratch hSpace hOne hWidth hDstWork hDstScratch
      hSrcDst hSrcWork hSrcScratch hWorkScratch hSource hOrder hSourceSep hOrderSep
      hCols hProduct hLoaded hSiteData

open Light in
/-- Prepare one retained region bitmap and publish its pointer and cap. -/
def oracleLightPhysicalRegionalMaskRecordBody (pGather : ℕ) : Stmt :=
  .call pGather [v 0,v 1,v 2,v 3] 6 ;;
  .store (v 4) (v 3) ;;
  .store (v 4 +' k 1) (v 5) ;;
  .set 0 (k 0)


open Light in
/-- Build all gathered masks and cap records for one catalog block. -/
def oracleLightPhysicalRegionalMaskBatchBody (pRecord : ℕ) : Stmt :=
  .for 8 (v 7)
    (.call pRecord [v 0,v 1,v 2 +' v 3 *' v 8,v 4 +' v 1 *' v 8,
      v 5 +' k 2 *' v 8,M (v 6 +' v 8)] 9) ;;
  .set 0 (k 0)


open Light in
/-- Materialize the regional cap inputs for the full catalog. -/
def oracleLightPhysicalRegionalMaskCatalogBody (pBatch : ℕ) : Stmt :=
  .for 9 (v 8)
    (.call pBatch [v 0 +' v 3 *' v 9,v 1,v 2,v 3,
      v 4 +' (v 1 *' v 7) *' v 9,v 5 +' (k 2 *' v 7) *' v 9,v 6,v 7] 10) ;;
  .set 0 (k 0)


/-- Decode the natural-number format shared by the cover writer and
the evaluator's packed shift reads. -/
def oracleLightPhysicalRegionalDecodeShift (M rank : ℕ) : Fin M → ZMod 2 :=
  if h : rank < 2^M then walshVectorEquiv M ((walshWordIndex M).symm ⟨rank,h⟩) else 0

theorem oracleLightPhysicalRegionalDecodeShift_rank {M rank : ℕ} (hRank : rank < 2^M) :
    (walshWordIndex M (fun i => walshBitEquiv.symm (oracleLightPhysicalRegionalDecodeShift M rank i))).val =
      rank := by
  let w := (walshWordIndex M).symm ⟨rank,hRank⟩
  have he : (fun i => walshBitEquiv.symm (oracleLightPhysicalRegionalDecodeShift M rank i)) = w := by
    funext i
    rw [oracleLightPhysicalRegionalDecodeShift,dif_pos hRank]
    exact walshBitEquiv.symm_apply_apply (w i)
  rw [he]
  simp [w]


/-- The catalog-major request order used by the native record writer
is the product of the catalog and packed address orders. -/
def oracleLightPhysicalRegionalRequestIndex (blocks M : ℕ) :
    Fin blocks × (Fin M → Bool) ≃ Fin (blocks*2^M) :=
  (Equiv.prodCongr (Equiv.refl _) (walshWordIndex M)).trans finProdFinEquiv



open Light in
/-- ABI: [records, alphabet, blocks, contexts, stride, score, active, output, rounds]. -/
def oracleLightPhysicalRegionalWriteAndCoverBody (pWrite pCover : ℕ) : Stmt :=
  .call pWrite [v 0,v 1,v 2,v 3,v 4] 9 ;;
  .call pCover [v 5,v 1,v 6,v 2 *' v 1,v 0,v 7,v 8] 0


open Light in
/-- Build the acceptance tables before writing records and running the cover.
The final two arguments are the table base and the table-builder contexts. -/
def oracleLightPhysicalRegionalTablesAndCoverBody (pTables pWriteCover : ℕ) : Stmt :=
  .call pTables [v 9,v 1,v 2,v 10] 11 ;;
  .call pWriteCover [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8] 0







open Light in
/-- Publish the first-hit routes for all catalog blocks on one axis. -/
def oracleLightPhysicalRegionalOrdinalCatalogBody (pOrdinal : ℕ) : Stmt :=
  .for 6 (v 2)
    (.call pOrdinal [v 0 +' v 1 *' v 6,v 1,v 3,v 4,v 5 +' k 3 *' v 6] 7) ;;
  .set 0 (k 0)




open Light in
/-- Build the shared active ordinal catalog and the inactive axis's
constant rows once, using disjoint output regions. -/
def oracleLightPhysicalRegionalSourceRouteSetupBody (pCatalog pConstant : ℕ) : Stmt :=
  .call pCatalog [v 0,v 1,v 2,v 3,v 4,v 5] 8 ;;
  .call pConstant [v 6,v 1,v 7] 0




open Light in
/-- The regional acceptance probe reads the initialized context and
XOR powers, then reads the acceptance bit at the proved XOR address. -/
theorem oracleLightPhysicalRegionalTableTest_initialized
    {lim : Limits} {P : Program} {d t pXor M ctx powers table : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (word : Fin M → Bool) (shift : Fin M → ZMod 2)
    (hx : P[pXor]? = some walshMiddleXorBody)
    (hPowers : ∀ i < M, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hPowersRegion : powers+M ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hOne : 1 ≤ lim.word) (hPow : ((2^M : ℕ) : ℤ) ≤ lim.word)
    (hM : μ ctx = (M : ℤ)) (hP : μ (ctx+1) = (powers : ℤ)) (hT : μ (ctx+2) = (table : ℤ))
    (hCtxLive : OracleWalshInitializedRange r ctx 3)
    (hPowersLive : OracleWalshInitializedRange r powers M)
    (hTableLive : OracleWalshInitializedRange r table ((2^M : ℕ) : ℤ))
    (h : Exec lim P d (oracleLightPhysicalRegionalTableTestBody pXor)
      ⟨frame [(walshWordIndex M word).val,
        (walshWordIndex M (fun i => walshBitEquiv.symm (shift i))).val,ctx],μ⟩ out t) :
    OracleNativeInitializedExec lim P d (oracleLightPhysicalRegionalTableTestBody pXor)
      ⟨frame [(walshWordIndex M word).val,
        (walshWordIndex M (fun i => walshBitEquiv.symm (shift i))).val,ctx],μ⟩ out t r r ∧
      out.mem = μ := by
  unfold oracleLightPhysicalRegionalTableTestBody at h ⊢
  cases h with | seq hCall hRead =>
  cases hCall with | call hSafe hCode hDepth hRun =>
  rw [hx,Option.some.injEq] at hCode
  cases hCode
  have hCtx1 : μ ((ctx : ℤ)+1).toNat = (powers : ℤ) := by
    rwa [show ((ctx : ℤ)+1).toNat = ctx+1 by omega]
  have hCtx2 : μ ((ctx : ℤ)+2).toNat = (table : ℤ) := by
    rwa [show ((ctx : ℤ)+2).toNat = ctx+2 by omega]
  change Exec lim P (d+1) walshMiddleXorBody
    ⟨frame [(walshWordIndex M word).val,(walshWordIndex M (fun i => walshBitEquiv.symm (shift i))).val,
      μ ((ctx : ℤ)+1).toNat,μ ctx],μ⟩ _ _ at hRun
  rw [hCtx1,hM] at hRun
  have hX := walshMiddleInverseShift_meets (d := d+1) word shift hx hPowers hPowersRegion hSpace hOne hPow
  obtain ⟨_,hXCode,hEnd⟩ := hX
  rw [hx,Option.some.injEq] at hXCode
  cases hXCode
  obtain ⟨reference,work,hReference,_,hVal⟩ := hEnd
  obtain ⟨rfl,_⟩ := oracleNativeExec_unique hReference hRun
  obtain ⟨hTrace,hMem⟩ := oracleLightWalshMiddleXor_initialized (r := r) hPowersLive hRun
  have hReads : ∀ e ∈ [v 0,v 1,.load (v 2 +' k 1),.load (v 2)], OracleNativeExpressionReads
      ⟨frame [(walshWordIndex M word).val,
        (walshWordIndex M (fun i => walshBitEquiv.symm (shift i))).val,ctx],μ⟩ r e := by
    have h0 : (ctx : ℤ) ∈ r := by simpa using hCtxLive 0 (by decide) (by decide)
    have h1 := hCtxLive 1 (by decide) (by decide)
    simp [OracleNativeExpressionReads,Expr.val,Op.eval,frame,h0,h1]
  cases hRead with | set hRead =>
  refine ⟨.seq (.call hSafe hReads hx hDepth (by
    simpa [Expr.val,Op.eval,frame,hCtx1,hP,hM] using hTrace)) (.set hRead ?_),hMem⟩
  have hOffset := (walshWordIndex M ((walshMiddleShift shift).symm word)).isLt
  have hCell := hTableLive ((walshWordIndex M ((walshMiddleShift shift).symm word)).val : ℤ) (by positivity) (by exact_mod_cast hOffset)
  have hCtxLive2 := hCtxLive 2 (by decide) (by decide)
  simpa [OracleNativeExpressionReads,Expr.val,Op.eval,frame,hMem,hCtx2,hVal.1,hCtxLive2] using hCell



open Light in
/-- Publish one initialized ordinal row by tracking each native search
call and the following store. -/
theorem oracleLightWalshTranslationTable_initialized
    {lim : Limits} {P : Program} {d t pRoute : ℕ}
    {callee : Stmt} {a b : State} {r : Set ℤ}
    (keep : ℕ → Prop)
    (hDisjoint : ∀ i, 0 ≤ i → i < a.loc 1 → ∀ z, keep z → (a.loc 0+i).toNat ≠ z)
    (hRoute : P[pRoute]? = some callee)
    (h : Exec lim P d (walshTranslationTableBody pRoute) a b t)
    (hSearch : ∀ i, 0 ≤ i → i < a.loc 1 → ∀ mem after work live, r ⊆ live →
      (∀ z, keep z → mem z = a.mem z) →
      let args := [a.loc 2,a.loc 3,i,a.loc 4]
      Exec lim P (d+1) callee ⟨frame args,mem⟩ after work →
      ∃ final, OracleNativeInitializedExec lim P (d+1) callee
        ⟨frame args,mem⟩ after work live final ∧ after.mem = mem) :
    ∃ final, OracleNativeInitializedExec lim P d (walshTranslationTableBody pRoute) a b t r final ∧
      OracleWalshInitializedRange final (a.loc 0) (a.loc 1) ∧
      (∀ z, keep z → b.mem z = a.mem z) := by
  let body := .call pRoute [v 2,v 3,v 5,v 4] 6 ;; .store (v 0 +' v 5) (v 6)
  have loop {before after : State} {code : Stmt} {dep work : ℕ}
      (hRun : Exec lim P dep code before after work) (hDep : dep = d)
      (hCode : code = .while (v 5 <' v 1) (body ;; .set 5 (v 5 +' k 1)))
      (live : Set ℤ) (hLive : r ⊆ live)
      (hLoc : ∀ j ≠ 5, j ≠ 6 → before.loc j = a.loc j)
      (hIndex : 0 ≤ before.loc 5)
      (hStable : ∀ z, keep z → before.mem z = a.mem z)
      (hPrefix : OracleWalshInitializedRange live (a.loc 0) (before.loc 5)) :
      ∃ final, OracleNativeInitializedExec lim P dep code before after work live final ∧
        OracleWalshInitializedRange final (a.loc 0) (a.loc 1) ∧
        (∀ z, keep z → after.mem z = a.mem z) := by
    induction hRun generalizing live with
    | @whileFalse dep before c step hSafe hStop =>
      cases hCode
      have hGe : ¬ before.loc 5 < a.loc 1 := by
        simpa only [Cond.Holds,Expr.val,hLoc 1 (by decide) (by decide)] using hStop
      exact ⟨live,.whileFalse hSafe hStop (by trivial),fun i hi hb => hPrefix i hi (by omega),hStable⟩
    | @whileTrue dep before mid after c code k₁ k₂ hSafe hCond hStep _ _ ih =>
      cases hCode
      have hLt : before.loc 5 < a.loc 1 := by
        simpa only [Cond.Holds,Expr.val,hLoc 1 (by decide) (by decide)] using hCond
      have hFixed (j : ℕ) (hj : j ≠ 5) (hk : j ≠ 6) : mid.loc j = a.loc j :=
        (hStep.loc_eq_of_notMem_assigns (by simp [body,hj,hk])).trans (hLoc j hj hk)
      cases hStep with | seq hBody hInc =>
      change Exec lim P dep (.call pRoute [v 2,v 3,v 5,v 4] 6 ;; .store (v 0 +' v 5) (v 6)) _ _ _ at hBody
      cases hBody with | seq hCall hStore =>
      cases hCall with | call hArgs hLink hDepth hSub =>
      rw [hRoute,Option.some.injEq] at hLink
      cases hLink
      subst dep
      have hArgsEq : [v 2,v 3,v 5,v 4].map (·.val before) =
          [a.loc 2,a.loc 3,before.loc 5,a.loc 4] := by
        simp [Expr.val,hLoc 2 (by decide) (by decide),hLoc 3 (by decide) (by decide),
          hLoc 4 (by decide) (by decide)]
      rw [hArgsEq] at hSub
      obtain ⟨ready,hTrace,hReadOnly⟩ := hSearch _ hIndex hLt _ _ _ live hLive hStable hSub
      cases hStore with | store hs0 hs1 hs2 =>
      cases hInc with | set hSet =>
      have hStored := OracleNativeInitializedExec.store (P := P) (d := d) (r := ready)
        hs0 hs1 hs2 (by trivial) (by trivial)
      have hNew : OracleWalshInitializedRange (insert (a.loc 0+before.loc 5) ready)
          (a.loc 0) (before.loc 5+1) := by
        intro i hi hb
        by_cases he : i = before.loc 5
        · exact Or.inl (by rw [he])
        · exact Or.inr (hTrace.keeps (hPrefix i hi (by omega)))
      obtain ⟨final,hTail,hResult,hPreserved⟩ := ih rfl rfl _ (hLive.trans (hTrace.keeps.trans hStored.keeps))
        hFixed (by simp [Expr.val,Op.eval]; omega)
        (by
          intro z hz
          simp only [State.mem,Expr.val,Op.eval,Function.update_of_ne (by decide : 0 ≠ 6),
            Function.update_of_ne (by decide : 5 ≠ 6),hLoc 0 (by decide) (by decide)]
          rw [Function.update_of_ne (Ne.symm (hDisjoint _ hIndex hLt z hz)),hReadOnly]
          exact hStable z hz)
        (by simpa [Expr.val,Op.eval,hLoc 0 (by decide) (by decide)] using hNew)
      exact ⟨final,.whileTrue hSafe hCond (by trivial)
        (.seq (.seq (.call hArgs (by simp [OracleNativeExpressionReads]) hRoute hDepth
          (by rwa [hArgsEq])) hStored) (.set hSet (by trivial))) hTail,hResult,hPreserved⟩
    | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode
  unfold walshTranslationTableBody Stmt.for at h ⊢
  cases h with | seq hFor hRet =>
  cases hFor with | seq hZero hLoop =>
  cases hZero with | set hZero =>
  obtain ⟨final,hTrace,hRange,hPreserved⟩ := loop hLoop rfl rfl r Set.Subset.rfl
    (fun j hj _ => by simp [Function.update_of_ne hj]) (by simp [Expr.val]) (fun _ _ => rfl)
    (by intro i hi hb; simp [Expr.val] at hb; omega)
  cases hRet with | set hRet =>
  exact ⟨final,.seq (.seq (.set hZero (by trivial)) hTrace) (.set hRet (by trivial)),hRange,hPreserved⟩











open Light in
/-- Run the same routing writer for both axes. -/
def oracleLightPhysicalRegionalTwoOrdinalsBody (pCatalog : ℕ) : Stmt :=
  .call pCatalog [v 0,v 2,v 3,v 4,v 5,v 6] 10 ;;
  .call pCatalog [v 1,v 2,v 3,v 7,v 8,v 9] 0





open Classical in
/-- Candidate locators with prescribed private-site counts in the
physical regions. These quotas are imposed before choosing the maps. -/
noncomputable def oracleLightPhysicalQuotaFamily {Region : Type*} (M k : ℕ)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (quota : Region → ℕ) :
    Finset (WalshBandBlock M k) :=
  Finset.univ.filter fun Q => ∀ r ∈ regions, (Q.val ∩ sites r).card = quota r

open Classical in
/-- Select good locators inside the quota-constrained family. -/
noncomputable def oracleLightPhysicalQuotaCatalog {M k : ℕ}
    (family : Finset (WalshBandBlock M k)) : Finset (WalshBandBlock M k) :=
  family.filter fun Q => binaryLocatorGood (deterministicBinaryLocatorMatrices M k family) Q = true



open Classical in
/-- Independent complementation in the tracked regions sends every
retained vector to one meeting all half caps. Record the flipped regions
to keep the map injective. -/
theorem oracleLightPhysicalRegionalVolume_half_lower {M k : ℕ} {Region : Type*}
    (Q : WalshBandBlock M k) (regions : Finset Region)
    (sites : Region → Finset (Fin (M+k))) (cap : Region → ℕ)
    (hDisjoint : ∀ r ∈ regions, ∀ s ∈ regions, r ≠ s → Disjoint (sites r) (sites s))
    (hHalf : ∀ r ∈ regions, (Q.val ∩ sites r).card/2 ≤ cap r) :
    2^M ≤ walshRegionalVolume Q regions sites cap * 2^regions.card := by
  let e := binaryLocatorIndex M k Q
  let value (x : Fin M → ZMod 2) (i : Fin (M+k)) :=
    Sum.elim x (0 : Fin k → ZMod 2) (e.symm i)
  let weight (x : Fin M → ZMod 2) (r : Region) :=
    ((sites r).filter (fun i => value x i ≠ 0)).card
  let bad (x : Fin M → ZMod 2) := regions.filter (fun r => cap r < weight x r)
  let flip (b : Finset Region) (x : Fin M → ZMod 2) (j : Fin M) :=
    x j + if ∃ r ∈ b, e (.inl j) ∈ sites r then 1 else 0
  have hRestrict (x : Fin M → ZMod 2) (r : Region) :
      weight x r = ((Q.val ∩ sites r).filter (fun i => value x i ≠ 0)).card := by
    change ((sites r).filter (fun i => value x i ≠ 0)).card = _
    apply congrArg Finset.card
    ext i
    simp only [Finset.mem_filter,Finset.mem_inter]
    constructor
    · rintro ⟨hi,hv⟩
      refine ⟨⟨?_,hi⟩,hv⟩
      rcases h : e.symm i with j | j
      · have he := e.apply_symm_apply i
        rw [h] at he
        rw [← he]
        exact binaryLocatorIndex_left M k Q j
      · have hz : value x i = 0 := by simp [value,h]
        exact (hv hz).elim
    · exact fun ⟨⟨_,hi⟩,hv⟩ => ⟨hi,hv⟩
  have hFlip (x : Fin M → ZMod 2) (r : Region) (hr : r ∈ regions)
      (i : Fin (M+k)) (hi : i ∈ Q.val ∩ sites r) :
      value (flip (bad x) x) i = value x i + if r ∈ bad x then 1 else 0 := by
    obtain ⟨hq,hs⟩ := Finset.mem_inter.mp hi
    rcases h : e.symm i with j | j
    · have he := e.apply_symm_apply i
      rw [h] at he
      have hh : (∃ s ∈ bad x, e (.inl j) ∈ sites s) ↔ r ∈ bad x := by
        constructor
        · rintro ⟨s,hb,hsite⟩
          have hs' := (Finset.mem_filter.mp hb).1
          have eq : s = r := by
            by_contra hne
            exact (Finset.disjoint_left.mp (hDisjoint s hs' r hr hne)) (he ▸ hsite) hs
          simpa [eq] using hb
        · intro hb
          exact ⟨r,hb,he ▸ hs⟩
      simp [value,h,flip,hh]
    · have he := e.apply_symm_apply i
      rw [h] at he
      exact (binaryLocatorIndex_right M k Q j (he ▸ hq)).elim
  let accepted : Finset (Fin M → ZMod 2) := Finset.univ.filter (fun x =>
    ∀ r ∈ regions, weight x r ≤ cap r)
  have hAccept (x : Fin M → ZMod 2) : flip (bad x) x ∈ accepted := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    intro r hr
    by_cases hb : r ∈ bad x
    · have hComp :
          ((Q.val ∩ sites r).filter (fun i => value (flip (bad x) x) i ≠ 0)) =
            ((Q.val ∩ sites r).filter (fun i => ¬(value x i ≠ 0))) := by
        ext i
        simp only [Finset.mem_filter]
        by_cases hi : i ∈ Q.val ∩ sites r
        · simp only [hi,true_and,hFlip x r hr i hi,if_pos hb]
          generalize value x i = z
          fin_cases z
          · change (0 : ZMod 2)+1 ≠ 0 ↔ ¬((0 : ZMod 2) ≠ 0)
            simp
          · change (1 : ZMod 2)+1 ≠ 0 ↔ ¬((1 : ZMod 2) ≠ 0)
            simp [show (1 : ZMod 2)+1 = 0 by decide]
        · simp [hi]
      rw [hRestrict,hComp]
      have hCount := Finset.card_filter_add_card_filter_not
        (s := Q.val ∩ sites r) (fun i => value x i ≠ 0)
      have hBad := (Finset.mem_filter.mp hb).2
      rw [hRestrict x r] at hBad
      have hCap := hHalf r hr
      omega
    · have hEq :
          ((Q.val ∩ sites r).filter (fun i => value (flip (bad x) x) i ≠ 0)) =
            ((Q.val ∩ sites r).filter (fun i => value x i ≠ 0)) := by
        ext i
        simp only [Finset.mem_filter]
        by_cases hi : i ∈ Q.val ∩ sites r
        · simp [hi,hFlip x r hr i hi,hb]
        · simp [hi]
      rw [hRestrict,hEq,← hRestrict]
      exact Nat.le_of_not_gt (fun h => hb (Finset.mem_filter.mpr ⟨hr,h⟩))
  let encode (x : Fin M → ZMod 2) := (flip (bad x) x,bad x)
  have hCard := Finset.card_le_card_of_injOn encode
    (s := (Finset.univ : Finset (Fin M → ZMod 2))) (t := accepted ×ˢ regions.powerset)
    (fun x _ => Finset.mem_product.mpr ⟨hAccept x,Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩)
    (by
      intro x _ y _ h
      have hBad : bad x = bad y := congrArg Prod.snd h
      have hFlipEq : flip (bad x) x = flip (bad y) y := congrArg Prod.fst h
      rw [← hBad] at hFlipEq
      funext j
      exact add_right_cancel (congrFun hFlipEq j))
  simpa [accepted,weight,value,e,walshRegionalVolume,Finset.card_product,Finset.card_powerset,
    Fintype.card_fun,Fintype.card_fin,ZMod.card] using hCard

/-- Convert the half-cap volume guarantee to the packed shift ranks
actually enumerated by the loaded cover driver. -/
theorem oracleLightPhysicalRegionalPacked_half {M k : ℕ} {Region : Type*}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Q : WalshBandBlock M k)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (cap : Region → ℕ)
    (address : Fin M → ZMod 2)
    (hGood : goodRestriction (binaryLocatorIndex M k Q) Γ = true)
    (hDisjoint : ∀ r ∈ regions, ∀ s ∈ regions, r ≠ s → Disjoint (sites r) (sites s))
    (hHalf : ∀ r ∈ regions, (Q.val ∩ sites r).card/2 ≤ cap r) :
    let alphabet := 2^M
    let loss := (2 : ℕ)^regions.card
    let volume := alphabet ⌈/⌉ loss
    0 < volume ∧ volume ≤ alphabet ∧
      volume ≤ (Finset.univ.filter fun rank : Fin alphabet =>
        walshRegionalTranslationGood Γ Q regions sites cap address
          (walshVectorEquiv M ((walshWordIndex M).symm rank)) = true).card ∧
      ∀ bits, translationCoverRounds alphabet volume bits ≤ (loss+1)*bits := by
  intro alphabet loss volume
  have hLoss : 0 < loss := by dsimp [loss]; positivity
  have ha : 0 < alphabet := by dsimp [alphabet]; positivity
  have hc : alphabet ≤ loss*volume := le_smul_ceilDiv hLoss
  have hv : 0 < volume := by
    by_contra h
    have hz : volume = 0 := by omega
    rw [hz,Nat.mul_zero] at hc
    omega
  have hva : volume ≤ alphabet :=
    (ceilDiv_le_iff_le_mul hLoss).mpr (Nat.le_mul_of_pos_left _ hLoss)
  refine ⟨hv,hva,?_,?_⟩
  · let convert := (walshWordIndex M).symm.trans (walshVectorEquiv M)
    let accept := walshRegionalTranslationGood Γ Q regions sites cap address
    have hCounts :
        (Finset.univ.filter fun rank : Fin alphabet => accept (convert rank) = true).card =
          (Finset.univ.filter fun shift => accept shift = true).card := by
      apply Finset.card_equiv convert
      intro rank
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    change volume ≤ (Finset.univ.filter fun rank : Fin alphabet => accept (convert rank) = true).card
    rw [hCounts,walshRegionalTranslationGood_card Γ Q hGood]
    apply (ceilDiv_le_iff_le_mul hLoss).mpr
    rw [Nat.mul_comm]
    exact oracleLightPhysicalRegionalVolume_half_lower Q regions sites cap hDisjoint hHalf
  · intro bits
    have hDiv : alphabet/volume ≤ loss := by
      apply Nat.le_of_lt_succ
      apply (Nat.div_lt_iff_lt_mul hv).mpr
      rw [Nat.succ_mul]
      omega
    exact Nat.mul_le_mul_right _ (by omega : alphabet/volume+1 ≤ loss+1)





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

open Light Light.Filter2

/-- Build the power table once and return the shared LCM. The two
consumers can use the returned integer and different prefixes of the table. -/
def oracleLightPhysicalCommonLCMBody : Stmt :=
  .call 52 [v 0,v 1] 4 ;;
  .call 49 [v 2,v 3,v 1,v 4 -' k 2] 0

def oracleLightPhysicalCommonLCMProgram : Program :=
  oracleLightLCMPowerSetupProcedures ++ [oracleLightPhysicalCommonLCMBody]

def oracleLightPhysicalCommonLCMTime (n H : ℕ) : ℕ :=
  oracleLightLCMPowerSetupTime n+
    walshLCMTime H (2^(60*(Nat.log 2 n+1))) (60*(Nat.log 2 n+1)+1)+13

theorem oracleLightPhysicalCommonLCMTime_log_le {n H : ℕ}
    (hn : 0 < n) (hH : H ≤ 6*(Nat.log 2 n+1)) :
    oracleLightPhysicalCommonLCMTime n H ≤ 122000*(Nat.log 2 n+1)^3 := by
  let L := Nat.log 2 n+1
  have hL : 1 ≤ L := by dsimp [L]; omega
  have hPow : L ≤ L^3 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < L) (by decide : 1 ≤ 3)
  have hOne : 1 ≤ L^3 := hL.trans hPow
  have hLCM := walshLCMTime_log_le (n := n) hH
  change walshLCMTime H (2^(60*L)) (60*L+1) ≤ 120000*L^3 at hLCM
  unfold oracleLightPhysicalCommonLCMTime
  rw [oracleLightLCMPowerSetupTime_eq hn]
  change 1040*L+128+walshLCMTime H (2^(60*L)) (60*L+1)+13 ≤ 122000*L^3
  omega



/-- Initialize the common state and seed the first high-weight row.
The LCM stays in the return register for later rows and finalization. -/
def oracleLightPhysicalCommonWeightBody : Stmt :=
  .call 53 [v 0,v 1,v 2,v 3] 0 ;;
  .call 54 [v 4,v 2,v 0,v 1,k 10 *' v 2 +' k 3,v 5] 7

def oracleLightPhysicalCommonWeightProgram : Program :=
  oracleLightPhysicalCommonLCMProgram ++ [walshRedistributionWeightsBody 32,oracleLightPhysicalCommonWeightBody]


/-- Retain the shared LCM at a separately allocated address. The high
stages and the finalizer can load it without depending on caller registers. -/
def oracleLightPhysicalPublishedWeightsBody : Stmt :=
  .call 55 [v 0,v 1,v 2,v 3,v 4,v 5] 7 ;;
  .store (v 6) (v 7) ;;
  .set 0 (v 7)

def oracleLightPhysicalPublishedWeightsProgram : Program :=
  oracleLightPhysicalCommonWeightProgram ++ [oracleLightPhysicalPublishedWeightsBody]


/-- Later rows read the authenticated shared LCM from its slot. -/
def oracleLightPhysicalStoredWeightBody (pWeight : ℕ) : Stmt :=
  .call pWeight [v 0,v 1,M (v 2),v 3,v 4,v 5] 0


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / C1: the raw-word interpreter loop as an initialized native execution

`oracleLightWordTrackedUntil_meets` gives an ordinary `Exec`. Here every Light heap read made by
the interpreter (operand cells, pointer cells, and the remainder routine's own table) is shown to
hit a live cell, provided the initialized raw cells map into the live set.
-/

set_option linter.unusedSimpArgs false

namespace APSPResearch

open Light ThreeSumApsp.WordRam

/-! ## Procedure bodies -/

theorem h2c1_one {lim : Limits} {P : Program} {d t : ℕ} {vals : List ℤ} {μ : ℕ → ℤ} {out : State}
    {r : Set ℤ} (h : Exec lim P d oracleLightWordOneBody ⟨frame vals,μ⟩ out t) :
    OracleNativeInitializedExec lim P d oracleLightWordOneBody ⟨frame vals,μ⟩ out t r
      (insert (frame vals 0) r) := by
  cases h with
  | store ha he haddr => exact .store ha he haddr trivial trivial

theorem h2c1_zero {lim : Limits} {P : Program} {d t : ℕ} {vals : List ℤ} {μ : ℕ → ℤ} {out : State}
    {r : Set ℤ} (h : Exec lim P d oracleLightWordZeroBody ⟨frame vals,μ⟩ out t) :
    OracleNativeInitializedExec lim P d oracleLightWordZeroBody ⟨frame vals,μ⟩ out t r
      (insert (frame vals 0) r) := by
  cases h with
  | store ha he haddr => exact .store ha he haddr trivial trivial

theorem h2c1_load {lim : Limits} {P : Program} {d t : ℕ} {vals : List ℤ} {μ : ℕ → ℤ} {out : State}
    {r : Set ℤ} (h : Exec lim P d oracleLightWordLoadBody ⟨frame vals,μ⟩ out t)
    (h1 : frame vals 1 ∈ r) (h2 : frame vals 2+μ (frame vals 1).toNat ∈ r) :
    OracleNativeInitializedExec lim P d oracleLightWordLoadBody ⟨frame vals,μ⟩ out t r
      (insert (frame vals 0) r) := by
  cases h with
  | store ha he haddr => exact .store ha he haddr trivial ⟨⟨trivial,trivial,h1⟩,h2⟩

theorem h2c1_store {lim : Limits} {P : Program} {d t : ℕ} {vals : List ℤ} {μ : ℕ → ℤ} {out : State}
    {r : Set ℤ} (h : Exec lim P d oracleLightWordStoreBody ⟨frame vals,μ⟩ out t)
    (h0 : frame vals 0 ∈ r) (h1 : frame vals 1 ∈ r) :
    OracleNativeInitializedExec lim P d oracleLightWordStoreBody ⟨frame vals,μ⟩ out t r
      (insert (frame vals 2+μ (frame vals 0).toNat) r) := by
  cases h with
  | store ha he haddr => exact .store ha he haddr ⟨trivial,trivial,h0⟩ ⟨trivial,h1⟩

theorem h2c1_branch {lim : Limits} {P : Program} {d t : ℕ} {vals : List ℤ} {μ : ℕ → ℤ} {out : State}
    {r : Set ℤ} (h : Exec lim P d oracleLightWordBranchBody ⟨frame vals,μ⟩ out t)
    (h0 : frame vals 0 ∈ r) :
    OracleNativeInitializedExec lim P d oracleLightWordBranchBody ⟨frame vals,μ⟩ out t r r := by
  cases h with
  | iteTrue hs hc hb =>
    cases hb with
    | set he => exact .iteTrue hs hc ⟨⟨trivial,h0⟩,trivial⟩ (.set he trivial)
  | iteFalse hs hc hb =>
    cases hb with
    | set he => exact .iteFalse hs hc ⟨⟨trivial,h0⟩,trivial⟩ (.set he trivial)

theorem h2c1_wrap {lim : Limits} {P : Program} {d t pMod : ℕ} {σ out : State} {r : Set ℤ}
    (hm : P[pMod]? = some emodBody)
    (h : Exec lim P d (oracleLightWordWrapBody pMod) σ out t) :
    ∃ r', OracleNativeInitializedExec lim P d (oracleLightWordWrapBody pMod) σ out t r r' := by
  cases h with
  | seq hCall hTail =>
    cases hCall with
    | call hs hp hd hBody =>
      rw [hm,Option.some.injEq] at hp
      subst hp
      obtain ⟨r₁,hBody'⟩ := oracleLightEmod_initialized (r := r) hBody
      obtain ⟨r₂,hTail'⟩ := oracleNativeInitializedExec_of_noHeapReads (allowed := fun _ => false) hTail
        (fun _ _ h _ => Bool.noConfusion h) (by decide) r₁
      exact ⟨r₂,.seq (.call hs (fun e he => by
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
        rcases he with rfl|rfl|rfl <;> trivial) hm hd hBody') hTail'⟩

theorem h2c1_arith {lim : Limits} {P : Program} {d t pWrap pMod : ℕ} {op : Op} {vals : List ℤ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (hWrap : P[pWrap]? = some (oracleLightWordWrapBody pMod)) (hm : P[pMod]? = some emodBody)
    (h : Exec lim P d (oracleLightWordArithmeticBody pWrap op) ⟨frame vals,μ⟩ out t)
    (h1 : frame vals 1 ∈ r) (h2 : frame vals 2 ∈ r) :
    ∃ r', r ⊆ r' ∧ OracleNativeInitializedExec lim P d (oracleLightWordArithmeticBody pWrap op)
      ⟨frame vals,μ⟩ out t r (insert (frame vals 0) r') := by
  cases h with
  | seq hCall hStore =>
    cases hCall with
    | call hs hp hd hBody =>
      rw [hWrap,Option.some.injEq] at hp
      subst hp
      obtain ⟨r₁,hBody'⟩ := h2c1_wrap (r := r) hm hBody
      cases hStore with
      | store ha he haddr =>
        refine ⟨r₁,hBody'.keeps,.seq (.call hs ?_ hWrap hd hBody') (.store ha he haddr trivial trivial)⟩
        intro e he
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
        rcases he with rfl|rfl|rfl|rfl
        · exact ⟨⟨trivial,h1⟩,⟨trivial,h2⟩⟩
        all_goals trivial

/-! ## One handler -/

/-- Raw cells already initialized are mirrored by live Light cells. -/
def H2C1Live (bias lower bound : ℕ) (I r : Set ℤ) : Prop :=
  ∀ z ∈ I, OracleWordAddressValid bias lower bound z → ((oracleWordAddress bias z : ℕ) : ℤ) ∈ r


theorem H2C1Live.insert {bias lower bound : ℕ} {I r r' : Set ℤ} {z : ℤ}
    (h : H2C1Live bias lower bound I r) (hr : r ⊆ r')
    (hz : OracleWordAddressValid bias lower bound z → ((oracleWordAddress bias z : ℕ) : ℤ) ∈ r') :
    H2C1Live bias lower bound (Insert.insert z I) r' := by
  intro y hy hv
  rcases hy with rfl|hy
  · exact hz hv
  · exact hr (h y hy hv)

theorem h2c1_addressExpr_reg (z : ℤ) : oracleNativeRegisterExpr (oracleLightWordAddressExpr z) = true := by
  unfold oracleLightWordAddressExpr
  split <;> rfl

theorem h2c1_handlerCall {lim : Limits} {P : Program} {d t : ℕ} {σ out : State} {r : Set ℤ}
    {p : OracleWordProcedures} {instr : EndStatement.Instr} {entry : ℕ} {args : List Expr} {flag : Bool}
    (hExpr : oracleLightWordInstructionExprs p instr = some (entry,args,flag))
    (hArgs : ∀ e ∈ args, oracleNativeRegisterExpr e = true)
    (h : Exec lim P d (oracleLightWordHandler p instr) σ out t) (Good : Set ℤ → Prop)
    (hBody : ∀ body σ' t', P[entry]? = some body →
      Exec lim P (d+1) body ⟨frame (args.map (·.val σ)),σ.mem⟩ σ' t' →
      ∃ r', Good r' ∧ OracleNativeInitializedExec lim P (d+1) body
        ⟨frame (args.map (·.val σ)),σ.mem⟩ σ' t' r r') :
    ∃ r', Good r' ∧ OracleNativeInitializedExec lim P d (oracleLightWordHandler p instr) σ out t r r' := by
  rw [oracleLightWordHandler,hExpr] at h ⊢
  cases h with
  | seq hCall hSet =>
    cases hCall with
    | call hs hp hd hB =>
      obtain ⟨r',hGood,hB'⟩ := hBody _ _ _ hp hB
      cases hSet with
      | set he =>
        refine ⟨r',hGood,.seq (.call hs (fun e he => oracleNativeRegisterExpr_reads (hArgs e he) _ _) hp hd hB')
          (.set he ?_)⟩
        cases flag <;> trivial

theorem h2c1_handler {lim : Limits} {P : Program} {d t w V bias lower bound pc : ℕ} {μ : ℕ → ℤ}
    {m : ℤ → BitVec w} {out : State} {I r : Set ℤ} {instr : EndStatement.Instr}
    (p : OracleWordProcedures) (hLink : p.Linked P)
    (hBias : (bias : ℤ) ≤ lim.word) (hBound : (bound : ℤ) ≤ lim.word)
    (hPC : ((pc+1 : ℕ) : ℤ) ≤ lim.word)
    (hJump : ∀ i target, instr = .bltz i target → (target : ℤ) ≤ lim.word)
    (hHeap : OracleWordTrackedHeap bias lower bound I μ m)
    (hRead : OracleWordReadsInitialized m I instr)
    (hSafe : OracleWordInstructionSafe bias lower bound V m instr)
    (hLive : H2C1Live bias lower bound I r)
    (h : Exec lim P d (oracleLightWordHandler p instr)
      ⟨frame (oracleLightWordHandlerLocals pc bias bound w),μ⟩ out t) :
    ∃ r', H2C1Live bias lower bound (oracleWordInitializedAfter m I instr) r' ∧
      OracleNativeInitializedExec lim P d (oracleLightWordHandler p instr)
        ⟨frame (oracleLightWordHandlerLocals pc bias bound w),μ⟩ out t r r' := by
  obtain ⟨hOne,hArith,hLoad,hStore,hBranch,hWrap,hMod,hZero⟩ := hLink
  have hAddr (z : ℤ) (hz : -(bias : ℤ) ≤ z) : ((oracleWordAddress bias z : ℕ) : ℤ) = bias+z :=
    oracleWordAddress_cast hz
  have hCell (z : ℤ) (hz : z ∈ I) (hv : OracleWordAddressValid bias lower bound z) :
      μ (oracleWordAddress bias z) = (m z).toInt := hHeap z hv.1 hv.2.1 hv.2.2 hz
  -- generic arithmetic case
  have arith (op : Op) (i j k : ℤ) (hj : j ∈ I) (hk : k ∈ I)
      (hi : OracleWordAddressValid bias lower bound i) (hjv : OracleWordAddressValid bias lower bound j)
      (hkv : OracleWordAddressValid bias lower bound k) (body : Stmt) (σ' : State) (t' : ℕ)
      (hp : P[p.arithmetic op]? = some body)
      (hB : Exec lim P (d+1) body ⟨frame (oracleWordArithmeticArgs bias bound w i j k),μ⟩ σ' t') :
      ∃ r', H2C1Live bias lower bound (insert i I) r' ∧ OracleNativeInitializedExec lim P (d+1) body
        ⟨frame (oracleWordArithmeticArgs bias bound w i j k),μ⟩ σ' t' r r' := by
    rw [hArith op,Option.some.injEq] at hp
    subst hp
    obtain ⟨r',hr',hE⟩ := h2c1_arith (r := r) hWrap hMod hB (hLive j hj hjv) (hLive k hk hkv)
    exact ⟨_,hLive.insert (hr'.trans (Set.subset_insert _ _)) (fun _ => Set.mem_insert _ _),hE⟩
  cases instr with
  | accept | reject => exact hSafe.elim
  | one i =>
    obtain ⟨args,hExpr,_,hVals⟩ := oracleLightWordInstructionExprs_correct (μ := μ) (m := m) (V := V)
      (lower := lower) (w := w) p hBias hBound hPC hJump hSafe rfl
    refine h2c1_handlerCall hExpr ?_ h _ (fun body σ' t' hp hB => ?_)
    · cases hExpr; simp [h2c1_addressExpr_reg,oracleNativeRegisterExpr,oracleLightWordArithmeticExprs]
    · change args.map (·.val ⟨frame (oracleLightWordHandlerLocals pc bias bound w),μ⟩) = _ at hVals
      rw [hVals] at hB ⊢
      rw [hOne,Option.some.injEq] at hp
      subst hp
      exact ⟨_,hLive.insert (Set.subset_insert _ _) (fun _ => Set.mem_insert _ _),h2c1_one hB⟩
  | add i j k | mul i j k =>
    obtain ⟨args,hExpr,_,hVals⟩ := oracleLightWordInstructionExprs_correct (μ := μ) (m := m) (V := V)
      (lower := lower) (w := w) p hBias hBound hPC hJump hSafe rfl
    refine h2c1_handlerCall hExpr ?_ h _ (fun body σ' t' hp hB => ?_)
    · cases hExpr; simp [h2c1_addressExpr_reg,oracleNativeRegisterExpr,oracleLightWordArithmeticExprs]
    · change args.map (·.val ⟨frame (oracleLightWordHandlerLocals pc bias bound w),μ⟩) = _ at hVals
      rw [hVals] at hB ⊢
      exact arith _ i j k hRead.1 hRead.2 hSafe.1 hSafe.2.1 hSafe.2.2.1 body σ' t' hp hB
  | sub i j k =>
    by_cases hjk : j = k
    · have hCall : oracleWordInstructionCall p bias bound w pc (.sub i j k) =
          some (p.zero,[(oracleWordAddress bias i : ℤ)],false) := by
        simp [oracleWordInstructionCall,hjk]
      obtain ⟨args,hExpr,_,hVals⟩ := oracleLightWordInstructionExprs_correct (μ := μ) (m := m) (V := V)
        (lower := lower) (w := w) p hBias hBound hPC hJump hSafe hCall
      refine h2c1_handlerCall hExpr ?_ h _ (fun body σ' t' hp hB => ?_)
      · simp [oracleLightWordInstructionExprs,hjk] at hExpr
        obtain ⟨-,rfl⟩ := hExpr
        simp [h2c1_addressExpr_reg,oracleNativeRegisterExpr,oracleLightWordArithmeticExprs]
      · change args.map (·.val ⟨frame (oracleLightWordHandlerLocals pc bias bound w),μ⟩) = _ at hVals
        rw [hVals] at hB ⊢
        rw [hZero,Option.some.injEq] at hp
        subst hp
        exact ⟨_,hLive.insert (Set.subset_insert _ _) (fun _ => Set.mem_insert _ _),h2c1_zero hB⟩
    · have hCall : oracleWordInstructionCall p bias bound w pc (.sub i j k) =
          some (p.arithmetic .sub,oracleWordArithmeticArgs bias bound w i j k,false) := by
        simp [oracleWordInstructionCall,hjk]
      obtain ⟨args,hExpr,_,hVals⟩ := oracleLightWordInstructionExprs_correct (μ := μ) (m := m) (V := V)
        (lower := lower) (w := w) p hBias hBound hPC hJump hSafe hCall
      have hRead' : j ∈ I ∧ k ∈ I := hRead.resolve_left hjk
      refine h2c1_handlerCall hExpr ?_ h _ (fun body σ' t' hp hB => ?_)
      · simp [oracleLightWordInstructionExprs,hjk] at hExpr
        obtain ⟨-,rfl⟩ := hExpr
        simp [h2c1_addressExpr_reg,oracleNativeRegisterExpr,oracleLightWordArithmeticExprs]
      · change args.map (·.val ⟨frame (oracleLightWordHandlerLocals pc bias bound w),μ⟩) = _ at hVals
        rw [hVals] at hB ⊢
        exact arith _ i j k hRead'.1 hRead'.2 hSafe.1 hSafe.2.1 hSafe.2.2.1 body σ' t' hp hB
  | load i j =>
    obtain ⟨args,hExpr,_,hVals⟩ := oracleLightWordInstructionExprs_correct (μ := μ) (m := m) (V := V)
      (lower := lower) (w := w) p hBias hBound hPC hJump hSafe rfl
    refine h2c1_handlerCall hExpr ?_ h _ (fun body σ' t' hp hB => ?_)
    · cases hExpr; simp [h2c1_addressExpr_reg,oracleNativeRegisterExpr,oracleLightWordArithmeticExprs]
    · change args.map (·.val ⟨frame (oracleLightWordHandlerLocals pc bias bound w),μ⟩) = _ at hVals
      rw [hVals] at hB ⊢
      rw [hLoad,Option.some.injEq] at hp
      subst hp
      obtain ⟨hi,hj,hp⟩ := hSafe
      have h1 := hLive j hRead.1 hj
      have h2 : (bias : ℤ)+μ (oracleWordAddress bias j) ∈ r := by
        rw [hCell j hRead.1 hj,← hAddr _ hp.1]
        exact hLive _ hRead.2 hp
      exact ⟨_,hLive.insert (Set.subset_insert _ _) (fun _ => Set.mem_insert _ _),
        h2c1_load hB h1 (by simpa [frame] using h2)⟩
  | store i j =>
    obtain ⟨args,hExpr,_,hVals⟩ := oracleLightWordInstructionExprs_correct (μ := μ) (m := m) (V := V)
      (lower := lower) (w := w) p hBias hBound hPC hJump hSafe rfl
    refine h2c1_handlerCall hExpr ?_ h _ (fun body σ' t' hp hB => ?_)
    · cases hExpr; simp [h2c1_addressExpr_reg,oracleNativeRegisterExpr,oracleLightWordArithmeticExprs]
    · change args.map (·.val ⟨frame (oracleLightWordHandlerLocals pc bias bound w),μ⟩) = _ at hVals
      rw [hVals] at hB ⊢
      rw [hStore,Option.some.injEq] at hp
      subst hp
      obtain ⟨hi,hj,hp⟩ := hSafe
      have hE := h2c1_store (r := r) hB (hLive i hRead.1 hi) (hLive j hRead.2 hj)
      have hDest : (bias : ℤ)+μ (oracleWordAddress bias i) =
          ((oracleWordAddress bias (m i).toInt : ℕ) : ℤ) := by
        rw [hCell i hRead.1 hi,hAddr _ hp.1]
      refine ⟨_,hLive.insert (Set.subset_insert _ _) (fun _ => ?_),hE⟩
      simp only [frame,List.getD_cons_zero,List.getD_cons_succ,Int.toNat_natCast]
      rw [hDest]
      exact Set.mem_insert _ _
  | bltz i jump =>
    obtain ⟨args,hExpr,_,hVals⟩ := oracleLightWordInstructionExprs_correct (μ := μ) (m := m) (V := V)
      (lower := lower) (w := w) p hBias hBound hPC hJump hSafe rfl
    refine h2c1_handlerCall hExpr ?_ h _ (fun body σ' t' hp hB => ?_)
    · cases hExpr; simp [h2c1_addressExpr_reg,oracleNativeRegisterExpr,oracleLightWordArithmeticExprs]
    · change args.map (·.val ⟨frame (oracleLightWordHandlerLocals pc bias bound w),μ⟩) = _ at hVals
      rw [hVals] at hB ⊢
      rw [hBranch,Option.some.injEq] at hp
      subst hp
      exact ⟨r,hLive,h2c1_branch hB (hLive i hRead hSafe)⟩

/-! ## Dispatch table and loop -/

theorem h2c1_dispatchChain {lim : Limits} {P : Program} {d t : ℕ} {σ out : State} {r : Set ℤ}
    (Good : Set ℤ → Prop) (handlers : List Stmt) {base pc : ℕ}
    (hpc : σ.loc 0 = (pc : ℤ)) (hbase : base ≤ pc)
    (h : Exec lim P d (oracleLightWordDispatch base handlers) σ out t)
    (hH : ∀ out t, Exec lim P d (handlers.getD (pc-base) .skip) σ out t →
      ∃ r', Good r' ∧ OracleNativeInitializedExec lim P d (handlers.getD (pc-base) .skip) σ out t r r') :
    ∃ r', Good r' ∧ OracleNativeInitializedExec lim P d (oracleLightWordDispatch base handlers) σ out t r r' := by
  induction handlers generalizing base t with
  | nil =>
    rw [oracleLightWordDispatch] at h ⊢
    simpa using hH out t (by simpa using h)
  | cons handler rest ih =>
    rw [oracleLightWordDispatch] at h ⊢
    cases h with
    | iteTrue hs hc hb =>
      change σ.loc 0 = (base : ℤ) at hc
      rw [hpc] at hc
      have hp : pc = base := by exact_mod_cast hc
      subst pc
      obtain ⟨r',hg,he⟩ := hH out _ (by simpa using hb)
      exact ⟨r',hg,.iteTrue hs (by change σ.loc 0 = (base : ℤ); exact hpc) ⟨trivial,trivial⟩ (by simpa using he)⟩
    | iteFalse hs hc hb =>
      have hne : pc ≠ base := fun e => hc (by change σ.loc 0 = (base : ℤ); rw [hpc,e])
      have hOffset : pc-base = (pc-(base+1))+1 := by omega
      obtain ⟨r',hg,he⟩ := ih (base := base+1) (by omega) hb (fun out t hx => by
        have := hH out t (by rw [hOffset]; simpa using hx)
        rw [hOffset] at this
        simpa using this)
      exact ⟨r',hg,.iteFalse hs hc ⟨trivial,trivial⟩ he⟩

theorem h2c1_dispatchBody {lim : Limits} {P : Program} {raw : List EndStatement.Instr}
    {d t w V bias lower bound : ℕ} {μ : ℕ → ℤ} {c : Cfg w} {out : State} {I r : Set ℤ}
    (p : OracleWordProcedures) (hLink : p.Linked P)
    (hBias : (bias : ℤ) ≤ lim.word) (hBound : (bound : ℤ) ≤ lim.word) (hCode : (raw.length : ℤ) ≤ lim.word)
    (hIdx : c.pc < raw.length)
    (hJump : ∀ i target, raw.getD c.pc .reject = .bltz i target → (target : ℤ) ≤ lim.word)
    (hHeap : OracleWordTrackedHeap bias lower bound I μ c.mem)
    (hRead : OracleWordReadsInitialized c.mem I (raw.getD c.pc .reject))
    (hSafe : OracleWordInstructionSafe bias lower bound V c.mem (raw.getD c.pc .reject))
    (hLive : H2C1Live bias lower bound I r)
    (h : Exec lim P d (oracleLightWordDispatchBody p raw)
      ⟨frame (oracleLightWordHandlerLocals c.pc bias bound w),μ⟩ out t) :
    ∃ r', H2C1Live bias lower bound (oracleWordInitializedAfter c.mem I (raw.getD c.pc .reject)) r' ∧
      OracleNativeInitializedExec lim P d (oracleLightWordDispatchBody p raw)
        ⟨frame (oracleLightWordHandlerLocals c.pc bias bound w),μ⟩ out t r r' := by
  have hPC : ((c.pc+1 : ℕ) : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (Nat.succ_le_of_lt hIdx)).trans hCode
  have hMap : (raw.map (oracleLightWordHandler p)).getD (c.pc-0) .skip =
      oracleLightWordHandler p (raw.getD c.pc .reject) := by
    simp only [Nat.sub_zero,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hIdx,
      Option.map_some,Option.getD_some]
  unfold oracleLightWordDispatchBody at h ⊢
  refine h2c1_dispatchChain _ _ (pc := c.pc) rfl (Nat.zero_le _) h (fun out t hx => ?_)
  rw [hMap] at hx ⊢
  exact h2c1_handler p hLink hBias hBound hPC hJump hHeap hRead hSafe hLive hx

theorem h2c1_frame_step (pc pc' bias bound w : ℕ) (rest : List ℤ) :
    Function.update (frame (oracleLightWordHandlerLocals pc bias bound w ++ rest)) 0 (pc' : ℤ) =
      frame (oracleLightWordHandlerLocals pc' bias bound w ++ rest) := by
  funext i
  rcases i with _|i
  · simp [frame,oracleLightWordHandlerLocals]
  · simp [frame,oracleLightWordHandlerLocals,Function.update]

theorem h2c1_until {lim : Limits} {P : Program} {raw : List EndStatement.Instr}
    {pDispatch d w V bias lower bound n : ℕ} {μ : ℕ → ℤ} {first last : Cfg w}
    {initialized final : Set ℤ} {live : Set ℤ}
    (p : OracleWordProcedures) (hLink : p.Linked P)
    (hDispatch : P[pDispatch]? = some (oracleLightWordDispatchBody p raw))
    (hd : d+3 < lim.depth) (hw : 1 < w) (hpre : Light.Emod.Pre lim (2^w) V bound)
    (hBias : (bias : ℤ) ≤ lim.word) (hCode : (raw.length : ℤ) ≤ lim.word)
    (hJump : ∀ i target, EndStatement.Instr.bltz i target ∈ raw → (target : ℤ) ≤ lim.word)
    (hHeap : OracleWordTrackedHeap bias lower bound initialized μ first.mem)
    (hInit : OracleWordInitializationTrace raw n first initialized final)
    (hTrace : OracleWordSafeTrace raw bias lower bound V n first last)
    (hBefore : OracleWordBeforeExit raw last.pc n first)
    (hLive : H2C1Live bias lower bound initialized live) :
    ∃ (out : State) (t : ℕ) (live' : Set ℤ), t ≤ oracleLightWordUntilTime w raw.length n ∧
      OracleNativeInitializedExec lim P d (oracleLightWordUntilBody pDispatch)
        ⟨frame (oracleLightWordHandlerLocals first.pc bias bound w ++ [(last.pc : ℤ)]),μ⟩
        out t live live' ∧
      OracleWordTrackedHeap bias lower bound final out.mem last.mem ∧ Kept μ out.mem lower ∧
      H2C1Live bias lower bound final live' := by
  have hBound : (bound : ℤ) ≤ lim.word := by
    have h := hpre.free
    exact (Int.ofNat_le.mpr (by omega)).trans hpre.space
  induction n generalizing μ first initialized live with
  | zero =>
    obtain rfl : first = last := hTrace
    obtain rfl : initialized = final := hInit
    refine ⟨_,_,live,?_,.whileFalse (by simp [Cond.Safe,Expr.Safe])
      (by simp [Cond.Holds,oracleLightWordHandlerLocals,frame,Expr.val]) ⟨trivial,trivial⟩,hHeap,
      fun _ _ => rfl,hLive⟩
    simp [Cond.cost,Expr.cost,oracleLightWordUntilTime]
  | succ n ih =>
    obtain ⟨hPC,hSafe,next,hStep,hRest⟩ := hTrace
    obtain ⟨hBefore,hLater⟩ := hBefore
    obtain ⟨hRead,hInitRest⟩ := hInit
    have hJump' i target (hh : raw.getD first.pc .reject = .bltz i target) : (target : ℤ) ≤ lim.word := by
      apply hJump i target
      rw [← hh,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hPC,Option.getD_some]
      exact List.getElem_mem _
    obtain ⟨result,hRaw,σ₁,t₁,hE₁,ht₁,hHeap₁,hKeep₁,tmp,hLoc₁⟩ :=
      oracleLightWordTrackedDispatchBody_ends (d := d+1) p hLink (by omega) hw hpre hBias hCode hPC hJump'
        hHeap hRead hSafe
    have heq : result = next := Sum.inl.inj (hRaw.symm.trans hStep)
    subst result
    obtain ⟨r₁,hLive₁,hI₁⟩ := h2c1_dispatchBody p hLink hBias hBound hCode hPC hJump' hHeap hRead hSafe hLive hE₁
    obtain ⟨out,t,live',ht,hI,hHeapF,hKeepF,hLiveF⟩ :=
      ih (μ := σ₁.mem) (first := next) (live := r₁) hHeap₁ (hInitRest next hStep) hRest (hLater next hStep) hLive₁
    let σ : State := ⟨frame (oracleLightWordHandlerLocals first.pc bias bound w ++ [(last.pc : ℤ)]),μ⟩
    have hArgs : ([v 0,v 1,v 2,v 3,v 4] : List Expr).map (·.val σ) =
        oracleLightWordHandlerLocals first.pc bias bound w := by
      simp [σ,Expr.val,frame,oracleLightWordHandlerLocals]
    have hCall : OracleNativeInitializedExec lim P d (.call pDispatch [v 0,v 1,v 2,v 3,v 4] 0) σ
        ⟨frame (oracleLightWordHandlerLocals next.pc bias bound w ++ [(last.pc : ℤ)]),σ₁.mem⟩
        (5+2+t₁) live r₁ := by
      have hc := OracleNativeInitializedExec.call (lim := lim) (P := P) (d := d) (σ := σ) (p := pDispatch)
        (args := [v 0,v 1,v 2,v 3,v 4]) (x := 0) (r := live) (r' := r₁) (t := t₁)
        (by simp [Expr.Safe]) (by simp [OracleNativeExpressionReads]) hDispatch (by omega)
        (by rw [hArgs]; exact hI₁)
      have hRet : σ₁.loc 0 = (next.pc : ℤ) := by
        rw [hLoc₁]; simp [frame,oracleLightWordHandlerLocals]
      have hLocEq : Function.update σ.loc 0 (σ₁.loc 0) =
          frame (oracleLightWordHandlerLocals next.pc bias bound w ++ [(last.pc : ℤ)]) := by
        rw [hRet]; exact h2c1_frame_step _ _ _ _ _ _
      simpa [hLocEq] using hc
    refine ⟨out,_,live',?_,.whileTrue (by simp [Cond.Safe,Expr.Safe])
      (by
        change (first.pc : ℤ) < (last.pc : ℤ)
        exact_mod_cast hBefore) ⟨trivial,trivial⟩ hCall hI,hHeapF,hKeep₁.trans hKeepF,hLiveF⟩
    dsimp [Cond.cost,Expr.cost,oracleLightWordUntilTime] at ht ⊢
    rw [show (n+1)*(43*(w+1)+143+4*raw.length) =
      n*(43*(w+1)+143+4*raw.length)+(43*(w+1)+143+4*raw.length) from Nat.succ_mul ..]
    omega

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Emit the omitted indices in increasing order, and compute the
positive binary key of the selected set. ABI [flags,sites,dst,powers]. -/
def selectorGoodComplementBody : Stmt :=
  .for 4 (v 1)
    (.ite (M (v 0 +' v 4) =' k 1)
      (.set 6 (v 6 +' M (v 3 +' v 4)))
      (.store (v 2 +' v 5) (v 4) ;; .set 5 (v 5 +' k 1))) ;;
  .set 0 (v 6 +' k 1)

def selectorGoodComplementTime (n : ℕ) : ℕ := 65*n+30

def selectorGoodOmittedPrefix (selected : ℕ → Bool) (j : ℕ) : List ℕ :=
  (List.range j).filter (fun i => !(selected i))

def selectorGoodMaskPrefix (selected : ℕ → Bool) (j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range j, if selected i then 2^i else 0

private theorem goodOmitted_succ (selected : ℕ → Bool) (j : ℕ) :
    selectorGoodOmittedPrefix selected (j+1) =
      selectorGoodOmittedPrefix selected j ++ if selected j then [] else [j] := by
  unfold selectorGoodOmittedPrefix
  rw [List.range_succ,List.filter_append]
  cases h : selected j <;> simp [h]

private theorem goodOmitted_le (selected : ℕ → Bool) (j : ℕ) :
    (selectorGoodOmittedPrefix selected j).length ≤ j := by
  simpa [selectorGoodOmittedPrefix] using List.length_filter_le (fun i => !(selected i)) (List.range j)

private theorem goodMask_lt (selected : ℕ → Bool) (j : ℕ) : selectorGoodMaskPrefix selected j < 2^j := by
  induction j with
  | zero => simp [selectorGoodMaskPrefix]
  | succ j ih =>
    unfold selectorGoodMaskPrefix at *
    rw [Finset.sum_range_succ,pow_succ]
    split <;> omega

set_option maxHeartbeats 1500000 in
theorem selectorGoodComplement_meets
    {lim : Limits} {P : Program} {d entry flags n dst powers : ℕ} {μ : ℕ → ℤ}
    (selected : ℕ → Bool)
    (he : P[entry]? = some selectorGoodComplementBody)
    (hFlags : flags+n ≤ lim.space) (hDst : dst+n ≤ lim.space) (hPowers : powers+n ≤ lim.space)
    (hFlagSep : Apart dst n flags n) (hPowSep : Apart dst n powers n)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hWord : ((2^n : ℕ) : ℤ) ≤ lim.word)
    (hOne : 1 ≤ lim.word)
    (hFlag : ∀ i < n, μ (flags+i) = selectorGoodBinaryWord (selected i))
    (hPow : ∀ i < n, μ (powers+i) = ((2^i : ℕ) : ℤ)) :
    Meets lim P entry d [flags,n,dst,powers] μ (selectorGoodComplementTime n)
      (fun ret out => ret = ((selectorGoodMaskPrefix selected n+1 : ℕ) : ℤ) ∧
        (∀ i (hi : i < (selectorGoodOmittedPrefix selected n).length),
          out (dst+i) = ((selectorGoodOmittedPrefix selected n)[i] : ℤ)) ∧ SameOutside μ out dst n) := by
  let omitted := selectorGoodOmittedPrefix selected
  let key := selectorGoodMaskPrefix selected
  let state (j : ℕ) (mem : ℕ → ℤ) :=
    State.mk (frame [flags,n,dst,powers,j,(omitted j).length,key j]) mem
  let inv (j : ℕ) (σ : State) := ∃ mem, σ = state j mem ∧
    (∀ i (hi : i < (omitted j).length), mem (dst+i) = ((omitted j)[i] : ℤ)) ∧ SameOutside μ mem dst n
  have hN : (n : ℤ) ≤ lim.word := by omega
  have hF : (flags : ℤ) ≤ lim.word := by omega
  have hD : (dst : ℤ) ≤ lim.word := by omega
  have hP : (powers : ℤ) ≤ lim.word := by omega
  have hw (j : ℕ) (hj : j ≤ n) : ((2^j : ℕ) : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) hj)).trans hWord
  apply Meets.of_body he
  unfold selectorGoodComplementBody selectorGoodComplementTime
  refine Ends.next (65*n+18) (Ends.for inv n 55 ?_ ?_ ?_ ?_ hN ?_) ?_
  · refine ⟨μ,?_,by simp [omitted,selectorGoodOmittedPrefix],fun _ _ => rfl⟩
    rw [update_frame_setLocal]
    exact congrArg (fun z => State.mk z μ) (frame_append_zeros _ 2).symm
  · rintro j _ hj _ ⟨mem,rfl,hPrefix,hFrame⟩
    have hAddr (x : ℕ) : ((x : ℤ)+j).toNat = x+j := by omega
    have hFlagRead : mem (flags+j) = selectorGoodBinaryWord (selected j) :=
      (hFrame _ (by unfold Apart Outside at *; omega)).trans (hFlag j hj)
    have hPowRead : mem (powers+j) = ((2^j : ℕ) : ℤ) :=
      (hFrame _ (by unfold Apart Outside at *; omega)).trans (hPow j hj)
    have hFlagW : |selectorGoodBinaryWord (selected j)| ≤ lim.word := by
      cases selected j <;> simp [selectorGoodBinaryWord] <;> omega
    have hFW := abs_le.mp hFlagW
    have hPowW := hw j hj.le
    have hKeyW : (key j : ℤ) ≤ lim.word := (Nat.cast_le.mpr (goodMask_lt selected j).le).trans hPowW
    have hLen : (omitted j).length ≤ j := goodOmitted_le selected j
    have hLenW : ((omitted j).length : ℤ) ≤ lim.word := (Nat.cast_le.mpr hLen).trans (by omega)
    have hKeyStep : key (j+1) = key j + if selected j then 2^j else 0 :=
      Finset.sum_range_succ _ _
    have hOmit := goodOmitted_succ selected j
    refine Ends.iteLast ?_ ?_ (by light_side [state,hAddr,hFlagRead]) (by light_time)
    · intro hHit
      have hSel : selected j = true := by
        cases h : selected j <;> simp [state,Cond.Holds,Expr.val,Op.eval,frame,hAddr,hFlagRead,selectorGoodBinaryWord,h] at hHit ⊢
      have hSame : omitted (j+1) = omitted j := by simpa [hSel] using hOmit
      have hNew : key (j+1) = key j+2^j := by simpa [hSel] using hKeyStep
      have hW := hw (j+1) (by omega)
      have hK : key (j+1) < 2^(j+1) := goodMask_lt selected (j+1)
      have hNewW : (key j : ℤ)+((2^j : ℕ) : ℤ) ≤ lim.word := by
        rw [← Nat.cast_add,← hNew]
        exact (Nat.cast_le.mpr hK.le).trans hW
      have hNewWZ : (key j : ℤ)+(2 : ℤ)^j ≤ lim.word := by exact_mod_cast hNewW
      have hNonneg : 0 ≤ (key j : ℤ)+(2 : ℤ)^j := by positivity
      have hKeyValue : (key (j+1) : ℤ) = (key j : ℤ)+(2 : ℤ)^j := by exact_mod_cast hNew
      refine Ends.setTo ((key (j+1) : ℕ) : ℤ) ⟨by rfl,mem,?_,?_,hFrame⟩
        (by light_side [state,hAddr,hPowRead,hKeyValue,hSel]) (by light_time)
      · simp [state,setLocal,update_frame_setLocal,Nat.cast_succ,hSame]
      · simpa [hSame] using hPrefix
    · intro hMiss
      have hSel : selected j = false := by
        cases h : selected j <;> simp [state,Cond.Holds,Expr.val,Op.eval,frame,hAddr,hFlagRead,selectorGoodBinaryWord,h] at hMiss ⊢
      have hNew : key (j+1) = key j := by simpa [hSel] using hKeyStep
      have hAppend : omitted (j+1) = omitted j++[j] := by simpa [hSel] using hOmit
      have hStore : dst+(omitted j).length < lim.space := by omega
      light_store (dst+(omitted j).length) (j : ℤ) using state
      refine Ends.setTo (((omitted j).length+1 : ℕ) : ℤ) ⟨by rfl,Function.update mem (dst+(omitted j).length) (j : ℤ),?_,?_,?_⟩
        (by light_side [state,Nat.cast_add]) (by light_time)
      · simp [state,setLocal,update_frame_setLocal,Nat.cast_succ,hAppend,hNew]
      · intro i hi
        revert hi
        rw [hAppend]
        intro hi
        by_cases hAt : i < (omitted j).length
        · rw [List.getElem_append_left hAt,Function.update_of_ne (by omega)]
          exact hPrefix i hAt
        · have hi' : i = (omitted j).length := by simp at hi; omega
          subst i
          simp
      · intro z hz
        rw [Function.update_of_ne (by unfold Outside at hz; omega)]
        exact hFrame z hz
  · rintro _ _ ⟨mem,rfl,hPrefix,hFrame⟩
    have hKey : key n < 2^n := goodMask_lt selected n
    exact Ends.setTo (((key n+1 : ℕ) : ℤ)) ⟨rfl,hPrefix,hFrame⟩
      (by light_side [state,Nat.cast_add]) (by light_time)
  · rintro _ _ _ _ ⟨mem,rfl,_,_⟩
    light_side [state]
  · light_time
  · light_time


noncomputable def selectorGoodSelected {m k : ℕ} (s : WalshBandBlock m k) (j : ℕ) : Bool :=
  if hj : j < m+k then decide ((⟨j,hj⟩ : Fin (m+k)) ∈ s.val) else false

theorem selectorGoodMaskPrefix_eq_physical {m k : ℕ} (s : WalshBandBlock m k) :
    selectorGoodMaskPrefix (selectorGoodSelected s) (m+k) = selectorPhysicalGoodMask s := by
  change (∑ i ∈ Finset.range (m+k), if selectorGoodSelected s i then 2^i else 0) =
    (finFunctionFinEquiv (fun i : Fin (m+k) => finTwoEquiv.symm (decide (i ∈ s.val)))).val
  rw [finFunctionFinEquiv_apply,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [selectorGoodSelected,dif_pos i.isLt,Fin.eta]
  by_cases hs : i ∈ s.val <;> simp [hs,finTwoEquiv]

theorem selectorGoodOmittedPrefix_mem {m k : ℕ} (s : WalshBandBlock m k) (i : Fin (m+k)) :
    i.val ∈ selectorGoodOmittedPrefix (selectorGoodSelected s) (m+k) ↔ i ∉ s.val := by
  simp [selectorGoodOmittedPrefix,selectorGoodSelected,i.isLt]

theorem selectorGoodOmittedPrefix_length {m k : ℕ} (s : WalshBandBlock m k) :
    (selectorGoodOmittedPrefix (selectorGoodSelected s) (m+k)).length = k := by
  let l := selectorGoodOmittedPrefix (selectorGoodSelected s) (m+k)
  have hNodup : l.Nodup := (List.nodup_range).filter _
  have hCard : l.toFinset.card = l.length := List.toFinset_card_of_nodup hNodup
  have hEq : l.toFinset = (s.valᶜ).map Fin.valEmbedding := by
    ext i
    constructor
    · intro hi
      have hm : i ∈ l := List.mem_toFinset.mp hi
      have hb : i < m+k := List.mem_range.mp (List.mem_filter.mp hm).1
      let j : Fin (m+k) := ⟨i,hb⟩
      apply Finset.mem_map.mpr
      exact ⟨j,Finset.mem_compl.mpr ((selectorGoodOmittedPrefix_mem s j).mp hm),rfl⟩
    · intro hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
      exact List.mem_toFinset.mpr ((selectorGoodOmittedPrefix_mem s j).mpr (Finset.mem_compl.mp hj))
  change l.length = k
  rw [← hCard,hEq,Finset.card_map,Finset.card_compl,Fintype.card_fin,s.property]
  omega


/-- Build the selected-site indicator from the current sparse subset and
emit the ordered complement and positive mask tag. -/
def selectorGoodPrepareCandidateBody (pFill pScatter pComplement : ℕ) : Stmt :=
  .call pFill [v 2,v 3,k 0] 6 ;;
  .call pScatter [v 0,v 1,v 2] 6 ;;
  .call pComplement [v 2,v 3,v 4,v 5] 0

def selectorGoodPrepareCandidateTime (m n : ℕ) :=
  fillTime n+walshSupportScatterTime m+selectorGoodComplementTime n+65

set_option maxHeartbeats 1000000 in
theorem selectorGoodPrepareCandidate_meets
    {lim : Limits} {P : Program} {d entry pFill pScatter pComplement m k sites flags dst powers : ℕ}
    {μ : ℕ → ℤ} (s : WalshBandBlock m k) (rank : ℕ → ℕ)
    (he : P[entry]? = some (selectorGoodPrepareCandidateBody pFill pScatter pComplement))
    (hf : P[pFill]? = some fillBody) (hsc : P[pScatter]? = some walshSupportScatterBody)
    (hc : P[pComplement]? = some selectorGoodComplementBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hWord : ((2^(m+k) : ℕ) : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hSites : sites+m ≤ lim.space)
    (hFlags : flags+(m+k) ≤ lim.space) (hDst : dst+(m+k) ≤ lim.space)
    (hPowers : powers+(m+k) ≤ lim.space)
    (hSitesSep : Apart flags (m+k) sites m)
    (hPowerSep : Apart flags (m+k) powers (m+k))
    (hFlagDst : Apart flags (m+k) dst (m+k))
    (hPowerDst : Apart powers (m+k) dst (m+k))
    (hRead : ∀ i < m, rank i < m+k ∧ μ (sites+i) = (rank i : ℤ))
    (hSelected : ∀ j : Fin (m+k), j ∈ s.val ↔ ∃ i < m, rank i = j.val)
    (hPow : ∀ i < m+k, μ (powers+i) = ((2^i : ℕ) : ℤ)) :
    Meets lim P entry d [sites,m,flags,((m+k : ℕ) : ℤ),dst,powers] μ
      (selectorGoodPrepareCandidateTime m (m+k)) (fun ret out =>
        ret = ((selectorPhysicalGoodMask s+1 : ℕ) : ℤ) ∧
        (∀ i (hi : i < (selectorGoodOmittedPrefix (selectorGoodSelected s) (m+k)).length),
          out (dst+i) = ((selectorGoodOmittedPrefix (selectorGoodSelected s) (m+k))[i] : ℤ)) ∧
        SameOutside2 μ out flags (m+k) dst (m+k)) := by
  have hSiteW : (sites : ℤ) ≤ lim.word := by omega
  have hM : (m : ℤ) ≤ lim.word := by omega
  have hFlagW : (flags : ℤ) ≤ lim.word := by omega
  have hN : ((m+k : ℕ) : ℤ) ≤ lim.word := by omega
  have hDstW : (dst : ℤ) ≤ lim.word := by omega
  have hPowW : (powers : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorGoodPrepareCandidateBody selectorGoodPrepareCandidateTime
  refine Ends.callToThen (fill_meets (d := d+1) (μ := μ) (x := 0) hf hSpace hFlags) ?_
    (by light_side) hDepth (by light_time)
  rintro _ filled ⟨hZero,hFillFrame⟩
  have hSparse := walshSupportScatter_meets (d := d+1) (μ := filled) rank hsc hSpace hOne
    hSites hFlags hSitesSep.symm (by
      intro i hi
      exact ⟨(hRead i hi).1,(hFillFrame _ (by unfold Apart Outside at *; omega)).trans (hRead i hi).2⟩)
    (by
      intro i hi
      have h := hZero i (by simpa using hi)
      simpa using h)
  refine Ends.callToThen hSparse ?_ (by light_side) hDepth (by light_time)
  rintro _ scattered ⟨hMask,hScatterFrame⟩
  have hFlag (i : ℕ) (hi : i < m+k) :
      scattered (flags+i) = selectorGoodBinaryWord (selectorGoodSelected s i) := by
    rw [hMask i hi]
    simp only [selectorGoodSelected,dif_pos hi,selectorGoodBinaryWord,decide_eq_true_eq]
    simp [hSelected ⟨i,hi⟩]
  have hPRead (i : ℕ) (hi : i < m+k) : scattered (powers+i) = ((2^i : ℕ) : ℤ) := by
    have hout : Outside flags (m+k) (powers+i) := by unfold Outside Apart at *; omega
    exact (hScatterFrame _ hout).trans ((hFillFrame _ hout).trans (hPow i hi))
  refine Ends.callTo (selectorGoodComplement_meets (d := d+1) (selectorGoodSelected s) hc
    hFlags hDst hPowers hFlagDst.symm hPowerDst.symm hSpace hWord hOne hFlag hPRead)
    ?_ (by light_side) hDepth (by light_time)
  intro ret out hPost
  refine ⟨by rw [← selectorGoodMaskPrefix_eq_physical]; exact hPost.1,hPost.2.1,?_⟩
  intro z h
  exact (hPost.2.2 z h.2).trans ((hScatterFrame z h.1).trans (hFillFrame z h.1))


/-- The exact native order of the omitted site buffer. -/
noncomputable def selectorGoodOmittedSite {m k : ℕ} (s : WalshBandBlock m k)
    (j : Fin k) : Fin (m+k) :=
  let l := selectorGoodOmittedPrefix (selectorGoodSelected s) (m+k)
  have hj : j.val < l.length := by rw [selectorGoodOmittedPrefix_length]; exact j.isLt
  ⟨l[j.val],List.mem_range.mp (List.mem_filter.mp (List.getElem_mem hj)).1⟩

theorem selectorGoodOmittedSite_omitted {m k : ℕ} (s : WalshBandBlock m k) (j : Fin k) :
    selectorGoodOmittedSite s j ∉ s.val := by
  apply (selectorGoodOmittedPrefix_mem s _).mp
  exact List.getElem_mem _

/-- The visiter's selected addresses and the scan's omitted addresses
form an exact enumeration of the full coordinate range. -/
noncomputable def selectorGoodCandidateOrder {m k : ℕ} (s : WalshBandBlock m k)
    (selected : Fin m ↪ Fin (m+k))
    (hSelected : ∀ j : Fin (m+k), j ∈ s.val ↔ ∃ i, selected i = j) :
    Fin m ⊕ Fin k ≃ Fin (m+k) := by
  apply Equiv.ofBijective (Sum.elim selected (selectorGoodOmittedSite s))
  constructor
  · intro a b h
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (selected.injective h)
      | inr b =>
        exact (selectorGoodOmittedSite_omitted s b ((hSelected _).mpr ⟨a,h⟩)).elim
    | inr a =>
      cases b with
      | inl b =>
        exact (selectorGoodOmittedSite_omitted s a ((hSelected _).mpr ⟨b,h.symm⟩)).elim
      | inr b =>
        let l := selectorGoodOmittedPrefix (selectorGoodSelected s) (m+k)
        have hNodup : l.Nodup := List.nodup_range.filter _
        have ha : a.val < l.length := by rw [selectorGoodOmittedPrefix_length]; exact a.isLt
        have hb : b.val < l.length := by rw [selectorGoodOmittedPrefix_length]; exact b.isLt
        have hv : l[a.val] = l[b.val] := congrArg Fin.val h
        exact congrArg Sum.inr (Fin.ext (hNodup.getElem_inj_iff.mp hv))
  · intro j
    by_cases hIn : j ∈ s.val
    · obtain ⟨i,hi⟩ := (hSelected j).mp hIn
      exact ⟨.inl i,hi⟩
    · have hMem := (selectorGoodOmittedPrefix_mem s j).mpr hIn
      obtain ⟨i,hi,hEq⟩ := List.mem_iff_getElem.mp hMem
      have hFit : i < k := by rwa [selectorGoodOmittedPrefix_length] at hi
      exact ⟨.inr ⟨i,hFit⟩,Fin.ext hEq⟩

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light APSP.PriceCertificate

/-- Build the complement and tag once. Both square restrictions are
tested in sequence in the same reusable matrix and row workspace.
ABI [left matrix,right matrix,m,k,sites,flags,omitted,powers,matrix work,row work]. -/
def selectorGoodCandidateTestBody (pPrepare pTest : ℕ) : Stmt :=
  .call pPrepare [v 4,v 2,v 5,v 2 +' v 3,v 6,v 7] 10 ;;
  .call pTest [v 0,v 2 +' v 3,v 2,v 4,v 8,v 9] 11 ;;
  .ite (v 11 =' k 1)
    (.call pTest [v 1,v 2 +' v 3,v 3,v 6,v 8,v 9] 11 ;;
      .ite (v 11 =' k 1) (.set 0 (v 10)) (.set 0 (k 0)))
    (.set 0 (k 0))

def selectorGoodCandidateTestTime (m k : ℕ) :=
  selectorGoodPrepareCandidateTime m (m+k)+selectorGoodRestrictionTestTime m+
    selectorGoodRestrictionTestTime k+125

set_option maxHeartbeats 1300000 in
theorem selectorGoodCandidateTest_meets
    {lim : Limits} {P : Program} {d entry pPrepare pTest m k srcLeft srcRight sites flags omitted powers
      work scratch : ℕ}
    {μ : ℕ → ℤ} {R : (ℕ → ℤ) → Prop}
    (M : BinaryLocatorMatrixPair m k) (s : WalshBandBlock m k) (e : Fin m ⊕ Fin k ≃ Fin (m+k))
    (hl : ∀ j, e (.inl j) ∈ s.val) (hr : ∀ j, e (.inr j) ∉ s.val)
    (he : P[entry]? = some (selectorGoodCandidateTestBody pPrepare pTest))
    (hDepth : d < lim.depth) (hOne : 1 ≤ lim.word)
    (hSum : ((m+k : ℕ) : ℤ) ≤ lim.word)
    (hTag : ((selectorPhysicalGoodMask s+1 : ℕ) : ℤ) ≤ lim.word)
    (hArgs : ∀ v ∈ ([srcLeft,srcRight,m,k,sites,flags,omitted,powers,work,scratch] : List ℤ),
      |v| ≤ lim.word)
    (hPrepare : Meets lim P pPrepare (d+1) [sites,m,flags,((m+k : ℕ) : ℤ),omitted,powers] μ
      (selectorGoodPrepareCandidateTime m (m+k)) (fun ret out =>
        ret = ((selectorPhysicalGoodMask s+1 : ℕ) : ℤ) ∧ R out))
    (hLeft : ∀ mem, R mem →
      Meets lim P pTest (d+1) [srcLeft,((m+k : ℕ) : ℤ),m,sites,work,scratch] mem
        (selectorGoodRestrictionTestTime m) (fun ret out =>
          ret = (if (M.1.submatrix id (fun j => e (.inl j))).det = 0 then 0 else 1) ∧ R out))
    (hRight : ∀ mem, R mem →
      Meets lim P pTest (d+1) [srcRight,((m+k : ℕ) : ℤ),k,omitted,work,scratch] mem
        (selectorGoodRestrictionTestTime k) (fun ret out =>
          ret = (if (M.2.submatrix id (fun j => e (.inr j))).det = 0 then 0 else 1) ∧ R out)) :
    Meets lim P entry d [srcLeft,srcRight,m,k,sites,flags,omitted,powers,work,scratch] μ
      (selectorGoodCandidateTestTime m k)
      (fun ret out => ret = (if binaryLocatorGood M s then ((selectorPhysicalGoodMask s+1 : ℕ) : ℤ) else 0)
        ∧ R out) := by
  let L := (M.1.submatrix id (fun j => e (.inl j))).det
  let Rdet := (M.2.submatrix id (fun j => e (.inr j))).det
  let tag := ((selectorPhysicalGoodMask s+1 : ℕ) : ℤ)
  classical
  have hAccept := selectorGoodLocator_determinants_iff M s e hl hr
  change binaryLocatorGood M s = true ↔ L ≠ 0 ∧ Rdet ≠ 0 at hAccept
  have hTagVal : (if binaryLocatorGood M s then tag else 0) =
      if L = 0 then 0 else if Rdet = 0 then 0 else tag := by
    by_cases hL : L = 0 <;> by_cases hR : Rdet = 0 <;> simp_all
  have hSum' : (m : ℤ)+k ≤ lim.word := by exact_mod_cast hSum
  have hWord (z : ℕ) (hz : (z : ℤ) ∈ ([srcLeft,srcRight,m,k,sites,flags,omitted,powers,work,scratch] : List ℤ)) :
      (z : ℤ) ≤ lim.word := (abs_le.mp (hArgs _ hz)).2
  have hSL := hWord srcLeft (by simp)
  have hSR := hWord srcRight (by simp)
  have hm := hWord m (by simp)
  have hk := hWord k (by simp)
  have hS := hWord sites (by simp)
  have hf := hWord flags (by simp)
  have ho := hWord omitted (by simp)
  have hp := hWord powers (by simp)
  have hw := hWord work (by simp)
  have hs := hWord scratch (by simp)
  apply Meets.of_body he
  unfold selectorGoodCandidateTestBody selectorGoodCandidateTestTime
  change Ends _ _ _ _ _ _ (fun out => out.loc 0 =
    (if binaryLocatorGood M s then tag else 0) ∧ R out.mem)
  simp only [hTagVal]
  refine Ends.callToThen hPrepare ?_ (by light_side [Nat.cast_add]) hDepth (by light_time)
  rintro _ prepared ⟨rfl,hPrepared⟩
  have hL := hLeft prepared hPrepared
  change Meets _ _ _ _ _ _ _ (fun ret out => ret = (if L = 0 then 0 else 1) ∧ R out) at hL
  refine Ends.callToThen hL ?_ (by light_side [Nat.cast_add]) hDepth (by light_time)
  rintro _ afterL ⟨rfl,hAfterL⟩
  by_cases hFailL : L = 0
  · simp only [hFailL,ite_true]
    refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
    · intro hFalse
      simp [Cond.Holds,Expr.val,frame] at hFalse
    · intro _
      exact Ends.setTo 0 ⟨rfl,hAfterL⟩ (by light_side) (by light_time)
  · simp only [hFailL,ite_false]
    refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
    swap
    · intro hFalse
      simp [Cond.Holds,Expr.val,frame] at hFalse
    intro _
    have hR := hRight afterL hAfterL
    change Meets _ _ _ _ _ _ _ (fun ret out => ret = (if Rdet = 0 then 0 else 1) ∧ R out) at hR
    refine Ends.callToThen hR ?_ (by light_side [Nat.cast_add]) hDepth (by light_time)
    rintro _ afterR ⟨rfl,hAfterR⟩
    by_cases hFailR : Rdet = 0
    · simp only [hFailR,ite_true]
      refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
      · intro hFalse
        simp [Cond.Holds,Expr.val,frame] at hFalse
      · intro _
        exact Ends.setTo 0 ⟨rfl,hAfterR⟩ (by light_side) (by light_time)
    · simp only [hFailR,ite_false]
      refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
      · intro _
        exact Ends.setTo tag ⟨rfl,hAfterR⟩ (by light_side [tag]) (by light_time)
      · intro hFalse
        simp [Cond.Holds,Expr.val,frame] at hFalse

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light APSP.PriceCertificate

def selectorGoodCandidateScratch (n : ℕ) := n*n+4*n

set_option maxHeartbeats 2000000 in
/-- Use one contiguous candidate workspace following the loaded
matrices, selected sites and powers. Every linked subcall is verified
and the only memory writes are within this workspace. -/
theorem selectorGoodCandidateConcrete_meets
    {lim : Limits} {P : Program} {d entry pPrepare pTest pFill pScatter pComplement pRestrict pRow
      pDet pStage pFind pChooseSwap pSwap pCopy pEliminate pAdd m k srcLeft srcRight sites powers fr : ℕ}
    {μ : ℕ → ℤ}
    (M : BinaryLocatorMatrixPair m k) (s : WalshBandBlock m k)
    (pick : Fin m ↪ Fin (m+k))
    (hSelected : ∀ j : Fin (m+k), j ∈ s.val ↔ ∃ i, pick i = j)
    (he : P[entry]? = some (selectorGoodCandidateTestBody pPrepare pTest))
    (hPrepare : P[pPrepare]? = some (selectorGoodPrepareCandidateBody pFill pScatter pComplement))
    (hFill : P[pFill]? = some fillBody)
    (hScatter : P[pScatter]? = some walshSupportScatterBody)
    (hComplement : P[pComplement]? = some selectorGoodComplementBody)
    (hTest : P[pTest]? = some (selectorGoodRestrictionTestBody pRestrict pDet))
    (hRestrict : P[pRestrict]? = some (selectorGoodRestrictionBody pRow))
    (hRow : P[pRow]? = some selectorGoodRestrictionRowBody)
    (hDet : P[pDet]? = some (selectorGoodBinaryDeterminantBody pStage))
    (hStage : P[pStage]? = some (selectorGoodBinaryStageBody pFind pChooseSwap pEliminate))
    (hFind : P[pFind]? = some selectorGoodBinaryPivotBody)
    (hChooseSwap : P[pChooseSwap]? = some (selectorGoodBinaryMaybeSwapBody pSwap))
    (hSwap : P[pSwap]? = some (selectorGoodBinarySwapBody pCopy))
    (hCopy : P[pCopy]? = some copyBody)
    (hEliminate : P[pEliminate]? = some (selectorGoodBinaryEliminateBody pAdd))
    (hAdd : P[pAdd]? = some selectorGoodBinaryRowAddBody)
    (hDepth : d+5 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hWord : ((2^(m+k) : ℕ) : ℤ) ≤ lim.word)
    (hLeft : srcLeft+m*(m+k) ≤ fr) (hRight : srcRight+k*(m+k) ≤ fr)
    (hSites : sites+m ≤ fr) (hPowers : powers+(m+k) ≤ fr)
    (hRoom : fr+selectorGoodCandidateScratch (m+k) ≤ lim.space)
    (hA : ∀ i j, μ (srcLeft+i.val*(m+k)+j.val) = ((M.1 i j).val : ℤ))
    (hB : ∀ i j, μ (srcRight+i.val*(m+k)+j.val) = ((M.2 i j).val : ℤ))
    (hPick : ∀ i : Fin m, μ (sites+i.val) = ((pick i).val : ℤ))
    (hPow : ∀ i < m+k, μ (powers+i) = ((2^i : ℕ) : ℤ)) :
    let n := m+k
    let omitted := fr+n
    let work := omitted+n
    let scratch := work+n*n+n
    Meets lim P entry d [srcLeft,srcRight,m,k,sites,fr,omitted,powers,work,scratch] μ
      (selectorGoodCandidateTestTime m k)
      (fun ret out => ret = (if binaryLocatorGood M s then ((selectorPhysicalGoodMask s+1 : ℕ) : ℤ) else 0)
        ∧ SameOutside μ out fr (selectorGoodCandidateScratch n)) := by
  intro n omitted work scratch
  let e := selectorGoodCandidateOrder s pick hSelected
  let R (mem : ℕ → ℤ) :=
    (∀ i : Fin k, mem (omitted+i.val) = ((selectorGoodOmittedSite s i).val : ℤ)) ∧
    SameOutside μ mem fr (selectorGoodCandidateScratch n)
  have hScratchEnd : scratch+n = fr+selectorGoodCandidateScratch n := by
    dsimp [scratch,work,omitted,selectorGoodCandidateScratch]
    omega
  have hScratchSpace : scratch+n ≤ lim.space := hScratchEnd.trans_le hRoom
  have hM : m ≤ n := by dsimp [n]; omega
  have hK : k ≤ n := by dsimp [n]; omega
  have hM2 : m*m ≤ n*n := Nat.mul_le_mul hM hM
  have hK2 : k*k ≤ n*n := Nat.mul_le_mul hK hK
  have hN : (n : ℤ) ≤ lim.word := by omega
  have hTag : ((selectorPhysicalGoodMask s+1 : ℕ) : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr (show selectorPhysicalGoodMask s+1 ≤ 2^(m+k) from
      (walshWordIndex (m+k) (fun i => decide (i ∈ s.val))).isLt)).trans hWord
  have hLeftIndex (i : Fin m) (j : Fin n) : srcLeft+i.val*n+j.val < fr := by
    have hI := Nat.mul_le_mul_right n i.isLt
    rw [Nat.succ_mul] at hI
    have hj := j.isLt
    change srcLeft+m*n ≤ fr at hLeft
    omega
  have hRightIndex (i : Fin k) (j : Fin n) : srcRight+i.val*n+j.val < fr := by
    have hI := Nat.mul_le_mul_right n i.isLt
    rw [Nat.succ_mul] at hI
    have hj := j.isLt
    change srcRight+k*n ≤ fr at hRight
    omega
  have hOutPrefix {mem : ℕ → ℤ} (h : R mem) (z : ℕ) (hz : z < fr) :
      mem z = μ z := h.2 z (Or.inl hz)
  have hl (j : Fin m) : e (.inl j) ∈ s.val := (hSelected _).mpr ⟨j,rfl⟩
  have hr (j : Fin k) : e (.inr j) ∉ s.val := selectorGoodOmittedSite_omitted s j
  refine (selectorGoodCandidateTest_meets (R := R) M s e hl hr he (by omega) hOne
    hN hTag ?_ ?_ ?_ ?_).mono le_rfl (fun _ _ h => ⟨h.1,h.2.2⟩)
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals rw [abs_of_nonneg (by positivity)]
    all_goals simp only [work,omitted,scratch] at hScratchSpace ⊢
    all_goals omega
  · let rank (i : ℕ) := if hi : i < m then (pick ⟨i,hi⟩).val else 0
    have hRank (i : ℕ) (hi : i < m) : rank i < n ∧ μ (sites+i) = (rank i : ℤ) := by
      simp only [rank,dif_pos hi]
      exact ⟨(pick ⟨i,hi⟩).isLt,hPick ⟨i,hi⟩⟩
    have hMem (j : Fin n) : j ∈ s.val ↔ ∃ i < m, rank i = j.val := by
      rw [hSelected]
      constructor
      · rintro ⟨i,rfl⟩
        exact ⟨i.val,i.isLt,by simp [rank,i.isLt]⟩
      · rintro ⟨i,hi,heq⟩
        exact ⟨⟨i,hi⟩,Fin.ext (by simpa [rank,hi] using heq)⟩
    refine (selectorGoodPrepareCandidate_meets (d := d+1) (dst := omitted) (flags := fr) s rank hPrepare hFill hScatter hComplement
      (by omega) hSpace hWord hOne (hSites.trans (by omega)) (by omega) (by
        simp only [omitted,work,scratch] at hScratchSpace ⊢; omega) (hPowers.trans (by omega))
      (Or.inr hSites) (Or.inr hPowers) (Or.inl le_rfl) (Or.inl (by simp only [omitted]; omega))
      hRank hMem hPow).mono le_rfl ?_
    intro ret out hResult
    refine ⟨hResult.1,?_,?_⟩
    · intro i
      have hi : i.val < (selectorGoodOmittedPrefix (selectorGoodSelected s) n).length := by
        rw [selectorGoodOmittedPrefix_length]
        exact i.isLt
      exact hResult.2.1 i.val hi
    · intro z hz
      apply hResult.2.2 z
      dsimp [omitted,selectorGoodCandidateScratch] at *
      unfold Outside at *
      constructor <;> omega
  · intro mem hm
    have hLoaded (i : Fin m) (j : Fin n) : mem (srcLeft+i.val*n+j.val) = ((M.1 i j).val : ℤ) :=
      (hOutPrefix hm _ (hLeftIndex i j)).trans (hA i j)
    have hRead (i : Fin m) : mem (sites+i.val) = ((pick i).val : ℤ) :=
      (hOutPrefix hm _ (by have := i.isLt; omega)).trans (hPick i)
    have hTestRun := selectorGoodRestrictionTest_meets (d := d+1) M.1 pick hTest hRestrict hRow hDet hStage hFind
      hChooseSwap hSwap hCopy hEliminate hAdd (by omega) hSpace hOne hN
      (hLeft.trans (by omega)) (dst := work) (scratch := scratch) (by dsimp [scratch] at hScratchSpace; omega)
      (hSites.trans (by omega)) (by omega) (Or.inr (by dsimp [work,omitted]; omega))
      (Or.inr (by dsimp [work,omitted]; omega)) (Or.inl (by dsimp [scratch]; omega)) hLoaded hRead
    refine hTestRun.mono le_rfl ?_
    intro ret out hResult
    refine ⟨hResult.1,?_,?_⟩
    · intro i
      have hi := i.isLt
      exact (hResult.2 _ (by dsimp [omitted,work,scratch]; unfold Outside; constructor <;> omega)).trans (hm.1 i)
    · intro z hz
      exact (hResult.2 z (by
        simp only [omitted,work,scratch,selectorGoodCandidateScratch] at *
        unfold Outside at *
        constructor <;> omega)).trans (hm.2 z hz)
  · intro mem hm
    have hLoaded (i : Fin k) (j : Fin n) : mem (srcRight+i.val*n+j.val) = ((M.2 i j).val : ℤ) :=
      (hOutPrefix hm _ (hRightIndex i j)).trans (hB i j)
    have hTestRun := selectorGoodRestrictionTest_meets (d := d+1) M.2 (selectorGoodOmittedSite s)
      hTest hRestrict hRow hDet hStage hFind hChooseSwap hSwap hCopy hEliminate hAdd (by omega)
      hSpace hOne hN (hRight.trans (by omega)) (dst := work) (scratch := scratch)
      (by dsimp [scratch] at hScratchSpace; omega) (by dsimp [omitted,work,scratch] at hScratchSpace ⊢; omega)
      (by omega) (Or.inr (by dsimp [work,omitted]; omega)) (Or.inr (by dsimp [work]; omega))
      (Or.inl (by dsimp [scratch]; omega)) hLoaded hm.1
    refine hTestRun.mono le_rfl ?_
    intro ret out hResult
    refine ⟨hResult.1,?_,?_⟩
    · intro i
      have hi := i.isLt
      exact (hResult.2 _ (by dsimp [omitted,work,scratch]; unfold Outside; constructor <;> omega)).trans (hm.1 i)
    · intro z hz
      exact (hResult.2 z (by
        simp only [omitted,work,scratch,selectorGoodCandidateScratch] at *
        unfold Outside at *
        constructor <;> omega)).trans (hm.2 z hz)

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light APSP.PriceCertificate

/-- Adapt the subset visitor's [selected count, subset pointer, context]
ABI to the concrete restriction tester. Context fields 0–7 load the
matrix addresses, omitted count, and the workspace addresses. -/
def selectorGoodCatalogVisitorBody (pTest : ℕ) : Stmt :=
  let field (i : ℕ) := M (v 2 +' k i)
  .call pTest [field 0,field 1,v 0,field 2,v 1,field 3,field 4,field 5,field 6,field 7] 0

def selectorGoodCatalogVisitorTime (m k : ℕ) := selectorGoodCandidateTestTime m k+100

set_option maxHeartbeats 1200000 in
theorem selectorGoodCatalogVisitor_meets
    {lim : Limits} {P : Program} {d entry pTest m k srcLeft srcRight sites flags omitted powers work scratch ctx : ℕ}
    {μ : ℕ → ℤ} {Q : ℤ → (ℕ → ℤ) → Prop}
    (he : P[entry]? = some (selectorGoodCatalogVisitorBody pTest))
    (hDepth : d < lim.depth)
    (hRoom : ctx+8 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (_hSmall : 7 ≤ lim.word)
    (_hM : (m : ℤ) ≤ lim.word) (_hSites : (sites : ℤ) ≤ lim.word)
    (hFit : ∀ z ∈ ([srcLeft,srcRight,k,flags,omitted,powers,work,scratch] : List ℤ), |z| ≤ lim.word)
    (hContext : Seg μ ctx [srcLeft,srcRight,k,flags,omitted,powers,work,scratch])
    (hTest : Meets lim P pTest (d+1) [srcLeft,srcRight,m,k,sites,flags,omitted,powers,work,scratch] μ
      (selectorGoodCandidateTestTime m k) Q) :
    Meets lim P entry d [m,sites,ctx] μ (selectorGoodCatalogVisitorTime m k) Q := by
  have hWord (z : ℕ) (hz : (z : ℤ) ∈ ([srcLeft,srcRight,k,flags,omitted,powers,work,scratch] : List ℤ)) :
      (z : ℤ) ≤ lim.word := (abs_le.mp (hFit _ hz)).2
  have hL := hWord srcLeft (by simp)
  have hR := hWord srcRight (by simp)
  have hk := hWord k (by simp)
  have hf := hWord flags (by simp)
  have ho := hWord omitted (by simp)
  have hp := hWord powers (by simp)
  have hw := hWord work (by simp)
  have hs := hWord scratch (by simp)
  have hA (i : ℕ) : ((ctx : ℤ)+i).toNat = ctx+i := by omega
  have hA1 : ((ctx : ℤ)+1).toNat = ctx+1 := by omega
  have hA2 : ((ctx : ℤ)+2).toNat = ctx+2 := by omega
  have hA3 : ((ctx : ℤ)+3).toNat = ctx+3 := by omega
  have hA4 : ((ctx : ℤ)+4).toNat = ctx+4 := by omega
  have hA5 : ((ctx : ℤ)+5).toNat = ctx+5 := by omega
  have hA6 : ((ctx : ℤ)+6).toNat = ctx+6 := by omega
  have hA7 : ((ctx : ℤ)+7).toNat = ctx+7 := by omega
  have h0 : μ ctx = (srcLeft : ℤ) := by simpa using hContext 0 (by change 0 < 8; decide)
  have h1 : μ (ctx+1) = (srcRight : ℤ) := hContext 1 (by change 1 < 8; decide)
  have h2 : μ (ctx+2) = (k : ℤ) := hContext 2 (by change 2 < 8; decide)
  have h3 : μ (ctx+3) = (flags : ℤ) := hContext 3 (by change 3 < 8; decide)
  have h4 : μ (ctx+4) = (omitted : ℤ) := hContext 4 (by change 4 < 8; decide)
  have h5 : μ (ctx+5) = (powers : ℤ) := hContext 5 (by change 5 < 8; decide)
  have h6 : μ (ctx+6) = (work : ℤ) := hContext 6 (by change 6 < 8; decide)
  have h7 : μ (ctx+7) = (scratch : ℤ) := hContext 7 (by change 7 < 8; decide)
  apply Meets.of_body he
  unfold selectorGoodCatalogVisitorBody selectorGoodCatalogVisitorTime
  exact Ends.callTo hTest (fun _ _ hp => hp)
    (by light_side [hA,hA1,hA2,hA3,hA4,hA5,hA6,hA7,h0,h1,h2,h3,h4,h5,h6,h7]) hDepth (by light_time)

private noncomputable def selectorGoodVisitorPick (m k j : ℕ) : Fin m ↪ Fin (m+k) :=
  (SelectorSubset.embeddingEquiv (m+k) m (selectorSubsetSequence (Nat.le_add_right _ _) j)).toEmbedding

private theorem selectorGoodVisitorPick_val {m k j : ℕ} (i : Fin m) :
    (selectorGoodVisitorPick m k j i).val =
      (selectorSubsetSequence (Nat.le_add_right m k) j).coords i.val := by
  rw [SelectorSubset.coords,dif_pos i.isLt]
  rfl

private theorem selectorGoodVisitorPick_mem {m k j : ℕ} (hj : j < (m+k).choose m)
    (i : Fin (m+k)) :
    i ∈ (selectorGoodLocatorRank m k ⟨j,hj⟩).val ↔ ∃ r : Fin m, selectorGoodVisitorPick m k j r = i := by
  rw [selectorGoodLocatorRank_mem (Nat.le_add_right m k) hj]
  constructor
  · rintro ⟨r,hr,heq⟩
    exact ⟨⟨r,hr⟩,Fin.ext ((selectorGoodVisitorPick_val ⟨r,hr⟩).trans heq)⟩
  · rintro ⟨r,hr⟩
    exact ⟨r.val,r.isLt,(selectorGoodVisitorPick_val r).symm.trans (congrArg Fin.val hr)⟩

/-- Links for the concrete good-locator tester. The visitor uses these
same procedures at every subset rank. -/
structure SelectorGoodCatalogTestLinks (P : Program) (entry : ℕ) where
  (tester prepare test fill scatter complement restrict row determinant stage find chooseSwap swap copy eliminate addRow : ℕ)
  visitor : P[entry]? = some (selectorGoodCatalogVisitorBody tester)
  testerCode : P[tester]? = some (selectorGoodCandidateTestBody prepare test)
  prepareCode : P[prepare]? = some (selectorGoodPrepareCandidateBody fill scatter complement)
  fillCode : P[fill]? = some fillBody
  scatterCode : P[scatter]? = some walshSupportScatterBody
  complementCode : P[complement]? = some selectorGoodComplementBody
  testCode : P[test]? = some (selectorGoodRestrictionTestBody restrict determinant)
  restrictCode : P[restrict]? = some (selectorGoodRestrictionBody row)
  rowCode : P[row]? = some selectorGoodRestrictionRowBody
  determinantCode : P[determinant]? = some (selectorGoodBinaryDeterminantBody stage)
  stageCode : P[stage]? = some (selectorGoodBinaryStageBody find chooseSwap eliminate)
  findCode : P[find]? = some selectorGoodBinaryPivotBody
  chooseSwapCode : P[chooseSwap]? = some (selectorGoodBinaryMaybeSwapBody swap)
  swapCode : P[swap]? = some (selectorGoodBinarySwapBody copy)
  copyCode : P[copy]? = some copyBody
  eliminateCode : P[eliminate]? = some (selectorGoodBinaryEliminateBody addRow)
  addRowCode : P[addRow]? = some selectorGoodBinaryRowAddBody

/-- The concrete tester consumes the exact subset emitted by the
enumerator and returns that rank's authenticated output tag. -/
theorem selectorGoodCatalogVisitor_rank_meets
    {lim : Limits} {P : Program} {d entry m k j srcLeft srcRight sites powers fr ctx : ℕ}
    {μ : ℕ → ℤ} (M : BinaryLocatorMatrixPair m k) (L : SelectorGoodCatalogTestLinks P entry)
    (hj : j < (m+k).choose m)
    (hDepth : d+6 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 7 ≤ lim.word)
    (hWord : ((2^(m+k) : ℕ) : ℤ) ≤ lim.word)
    (hLeft : srcLeft+m*(m+k) ≤ fr) (hRight : srcRight+k*(m+k) ≤ fr)
    (hSites : sites+m ≤ fr) (hPowers : powers+(m+k) ≤ fr)
    (hRoom : fr+selectorGoodCandidateScratch (m+k) ≤ lim.space)
    (hCtx : ctx+8 ≤ lim.space)
    (hA : ∀ i q, μ (srcLeft+i.val*(m+k)+q.val) = ((M.1 i q).val : ℤ))
    (hB : ∀ i q, μ (srcRight+i.val*(m+k)+q.val) = ((M.2 i q).val : ℤ))
    (hPick : ∀ i < m, μ (sites+i) =
      ((selectorSubsetSequence (Nat.le_add_right m k) j).coords i : ℤ))
    (hPow : ∀ i < m+k, μ (powers+i) = ((2^i : ℕ) : ℤ)) :
    let n := m+k
    let omitted := fr+n
    let work := omitted+n
    let scratch := work+n*n+n
    Seg μ ctx [srcLeft,srcRight,k,fr,omitted,powers,work,scratch] →
    Meets lim P entry d [m,sites,ctx] μ (selectorGoodCatalogVisitorTime m k)
      (fun ret out => ret = selectorGoodLocatorTag M j ∧ SameOutside μ out fr (selectorGoodCandidateScratch n)) := by
  intro n omitted work scratch hContext
  let s := selectorGoodLocatorRank m k ⟨j,hj⟩
  let pick := selectorGoodVisitorPick m k j
  have hPick' (i : Fin m) : μ (sites+i.val) = ((pick i).val : ℤ) := by
    rw [selectorGoodVisitorPick_val]
    exact hPick i.val i.isLt
  have hNative := selectorGoodCandidateConcrete_meets (d := d+1) M s pick
    (selectorGoodVisitorPick_mem hj) L.testerCode L.prepareCode L.fillCode L.scatterCode L.complementCode
    L.testCode L.restrictCode L.rowCode L.determinantCode L.stageCode L.findCode L.chooseSwapCode
    L.swapCode L.copyCode L.eliminateCode L.addRowCode (by omega) hSpace (by omega) hWord
    hLeft hRight hSites hPowers hRoom hA hB hPick' hPow
  have hArgs : ∀ z ∈ ([srcLeft,srcRight,k,fr,omitted,powers,work,scratch] : List ℤ), |z| ≤ lim.word := by
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals rw [abs_of_nonneg (by positivity)]
    all_goals simp only [omitted,work,scratch,n,selectorGoodCandidateScratch] at hRoom ⊢
    all_goals omega
  refine (selectorGoodCatalogVisitor_meets L.visitor (by omega) hCtx hSpace hSmall (by omega)
    (by omega) hArgs hContext hNative).mono le_rfl ?_
  intro ret out hPost
  refine ⟨?_,hPost.2⟩
  rw [hPost.1,selectorGoodLocatorTag,dif_pos hj]
  simp [s,Nat.cast_add]

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light APSP.PriceCertificate

structure SelectorGoodCatalogScanLinks (P : Program) (entry : ℕ) where
  (visit init loop emit step pivot suffix sink test : ℕ)
  collectCode : P[entry]? = some (selectorBuildGoodCatalogBody visit)
  visitCode : P[visit]? = some (selectorInitVisitSubsetsBody init loop)
  initCode : P[init]? = some selectorSubsetSuffixBody
  loopCode : P[loop]? = some (selectorVisitSubsetsBody emit step)
  emitCode : P[emit]? = some (selectorEmitMaskVisitBody test sink)
  stepCode : P[step]? = some (selectorSubsetStepBody pivot suffix)
  pivotCode : P[pivot]? = some selectorSubsetPivotBody
  suffixCode : P[suffix]? = some selectorSubsetSuffixBody
  sinkCode : P[sink]? = some selectorAppendMaskTagBody
  tester : SelectorGoodCatalogTestLinks P test

def selectorGoodCatalogConcreteTime (m k : ℕ) :=
  16*m+(m+k).choose m*(selectorGoodCatalogVisitorTime m k+60*m+215)+100

set_option maxHeartbeats 1700000 in
/-- Starting from the loaded locator matrices, this native controller
enumerates each candidate, tests both restrictions, emits the positive
physical tags in visitor order, and returns the exact number of good sets.
The coordinate buffer, catalog, cursor, and test scratch are consecutive. -/
theorem selectorGoodCatalogConcrete_meets
    {lim : Limits} {P : Program} {d entry m k srcLeft srcRight sites powers ctx : ℕ}
    {μ : ℕ → ℤ} (M : BinaryLocatorMatrixPair m k) (L : SelectorGoodCatalogScanLinks P entry)
    (hDepth : d+10 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 17 ≤ lim.word)
    (hWord : ((2^(m+k) : ℕ) : ℤ) ≤ lim.word)
    (hLeft : srcLeft+m*(m+k) ≤ sites) (hRight : srcRight+k*(m+k) ≤ sites)
    (hPowers : powers+(m+k) ≤ sites) (hCtx : ctx+18 ≤ sites)
    (hRoom : sites+m+(m+k).choose m+1+selectorGoodCandidateScratch (m+k) ≤ lim.space)
    (hA : ∀ i q, μ (srcLeft+i.val*(m+k)+q.val) = ((M.1 i q).val : ℤ))
    (hB : ∀ i q, μ (srcRight+i.val*(m+k)+q.val) = ((M.2 i q).val : ℤ))
    (hPow : ∀ i < m+k, μ (powers+i) = ((2^i : ℕ) : ℤ)) :
    let n := m+k
    let capacity := n.choose m
    let dst := sites+m
    let cursor := dst+capacity
    let fr := cursor+1
    let omitted := fr+n
    let work := omitted+n
    let scratch := work+n*n+n
    Seg μ ctx [srcLeft,srcRight,k,fr,omitted,powers,work,scratch] →
    μ (ctx+16) = (cursor : ℤ) → μ (ctx+17) = (dst : ℤ) →
    Meets lim P entry d [m,n,sites,ctx,cursor] μ (selectorGoodCatalogConcreteTime m k)
      (fun ret out =>
        ret = (((Finset.univ.filter (fun s : WalshBandBlock m k => binaryLocatorGood M s)).card : ℕ) : ℤ) ∧
        SelectorTagStream cursor dst (selectorGoodCatalogPrefix (selectorGoodLocatorTag M) capacity) out ∧
        ∀ z < sites, out z = μ z) := by
  intro n capacity dst cursor fr omitted work scratch hCtxSeg hCurField hDstField
  let tag := selectorGoodLocatorTag M
  let tags := selectorGoodCatalogPrefix tag capacity
  let seed := Function.update μ cursor 0
  let span := selectorGoodCandidateScratch n
  have hRoom' : fr+span ≤ lim.space := hRoom
  have hSpan : n ≤ span := by unfold span selectorGoodCandidateScratch; omega
  have hN : (n : ℤ) ≤ lim.word := by omega
  have hCur : cursor < lim.space := by dsimp [fr] at hRoom'; omega
  have hDst : dst+capacity ≤ lim.space := hCur.le
  have hCtxRoom : ctx+18 ≤ lim.space := by dsimp [dst,cursor,fr] at hRoom'; omega
  have hSeedKeep (z : ℕ) (hz : z < sites) : seed z = μ z :=
    Function.update_of_ne (by dsimp [cursor,dst]; omega) ..
  have hTagsLen : tags.length ≤ capacity := by
    rw [selectorGoodCatalogPrefix_length]
    exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range capacity)
  have hScan := selectorVisitGoodCatalog_meets (d := d+1) (μ := seed) (n := n) (k := m)
    (pTest := L.test) (ptr := sites) (ctx := ctx) (cursor := cursor) (dst := dst)
    (scratch := fr) (span := span) (T := selectorGoodCatalogVisitorTime m k) tag
    (Nat.le_add_right m k)
    L.visitCode L.initCode L.loopCode L.stepCode L.pivotCode L.suffixCode L.emitCode L.sinkCode
    (by dsimp [dst,cursor,fr] at hRoom'; omega) hN hCtxRoom hCur hDst hSpace hSmall (by omega)
    (Or.inr le_rfl) (Or.inr (by dsimp [cursor,dst]; omega)) (Or.inr le_rfl)
    (Or.inl le_rfl) (Or.inl (by dsimp [fr,cursor]; omega))
    (Or.inl (by dsimp [fr,cursor,dst]; omega)) (Or.inl hCtx)
    (Or.inl (by dsimp [fr,cursor,dst]; omega)) (Or.inl (by dsimp [cursor,dst]; omega))
    (Or.inl (by dsimp [dst]; omega))
    (Function.update_self ..) ((hSeedKeep _ (by omega)).trans hCurField)
    ((hSeedKeep _ (by omega)).trans hDstField) ?_ ?_
  · have hArgs v (hv : v ∈ ([m,n,sites,ctx] : List ℤ)) : |v| ≤ lim.word := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl|rfl|rfl
      all_goals rw [abs_of_nonneg (by positivity)]
      all_goals dsimp [dst,cursor,fr] at hRoom'
      all_goals omega
    refine (selectorBuildGoodCatalog_meets (tags := tags) L.collectCode (by omega)
      hCur hSpace hArgs (by omega) hScan).mono ?_ ?_
    · unfold selectorGoodCatalogConcreteTime
      rfl
    · intro _ out hPost
      refine ⟨?_,hPost.2.1,?_⟩
      · rw [hPost.1]
        exact congrArg (fun a : ℕ => (a : ℤ)) (selectorGoodLocatorCatalog_card M)
      · intro z hz
        exact (hPost.2.2 z (Or.inl hz) (Or.inl (by dsimp [fr,cursor,dst]; omega))
          (by dsimp [cursor,dst]; omega) (Or.inl (by dsimp [dst]; omega))).trans (hSeedKeep z hz)
  · intro j hj
    let s := selectorGoodLocatorRank m k ⟨j,hj⟩
    have hBound : selectorPhysicalGoodMask s+1 ≤ 2^n :=
      (walshWordIndex n (fun i => decide (i ∈ s.val))).isLt
    have hTag := (Nat.cast_le.mpr hBound).trans hWord
    unfold tag selectorGoodLocatorTag
    rw [dif_pos hj]
    change |if binaryLocatorGood M s then (selectorPhysicalGoodMask s : ℤ)+1 else 0| ≤ lim.word
    cases hGood : binaryLocatorGood M s
    · simp [hGood]
      omega
    · simp only [hGood,ite_true]
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast hTag
  · intro j hj mem hKeep hCoordinates
    have hPrefix (z : ℕ) (hz : z < sites) : mem z = μ z :=
      (hKeep z (Or.inl hz) (Or.inl (by dsimp [fr,cursor,dst]; omega))
        (by dsimp [cursor,dst]; omega) (Or.inl (by dsimp [dst]; omega))).trans (hSeedKeep z hz)
    have hContext : Seg mem ctx [srcLeft,srcRight,k,fr,omitted,powers,work,scratch] := by
      apply hCtxSeg.congr
      intro i hi
      exact hPrefix _ (by change i < 8 at hi; omega)
    have hSrcIndex (rows src : ℕ) (i : Fin rows) (q : Fin n) (hSrc : src+rows*n ≤ sites) :
        src+i.val*n+q.val < sites := by
      have hI := Nat.mul_le_mul_right n i.isLt
      rw [Nat.succ_mul] at hI
      have hQ := q.isLt
      omega
    have hA' (i : Fin m) (q : Fin n) : mem (srcLeft+i.val*n+q.val) = ((M.1 i q).val : ℤ) :=
      (hPrefix _ (hSrcIndex _ _ i q hLeft)).trans (hA i q)
    have hB' (i : Fin k) (q : Fin n) : mem (srcRight+i.val*n+q.val) = ((M.2 i q).val : ℤ) :=
      (hPrefix _ (hSrcIndex _ _ i q hRight)).trans (hB i q)
    have hPow' (i : ℕ) (hi : i < n) : mem (powers+i) = ((2^i : ℕ) : ℤ) :=
      (hPrefix _ (by omega)).trans (hPow i hi)
    exact selectorGoodCatalogVisitor_rank_meets M L.tester hj (by omega) hSpace (by omega) hWord
      (hLeft.trans (by dsimp [fr,cursor,dst]; omega)) (hRight.trans (by dsimp [fr,cursor,dst]; omega))
      (by dsimp [fr,cursor,dst]; omega) (hPowers.trans (by dsimp [fr,cursor,dst]; omega))
      hRoom' (by omega) hA' hB' hCoordinates hPow' hContext

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open APSP.PriceCertificate

noncomputable def selectorGoodLocatorFamily {m k : ℕ} (M : BinaryLocatorMatrixPair m k) :
    Finset (WalshBandBlock m k) :=
  Finset.univ.filter (fun s => binaryLocatorGood M s)

private def selectorGoodPositiveKey (m k : ℕ) : WalshBandBlock m k ↪ ℤ :=
  ⟨fun s => (selectorPhysicalGoodMask s : ℤ)+1,
    fun a b h => selectorPhysicalGoodMask.injective (by exact_mod_cast add_right_cancel h)⟩

theorem selectorGoodCatalog_mem {m k : ℕ} (M : BinaryLocatorMatrixPair m k) (tag : ℤ) :
    tag ∈ selectorGoodCatalogPrefix (selectorGoodLocatorTag M) ((m+k).choose m) ↔
      ∃ s ∈ selectorGoodLocatorFamily M, tag = (selectorPhysicalGoodMask s : ℤ)+1 := by
  rw [selectorGoodCatalogPrefix,List.mem_filter,List.mem_map]
  constructor
  · rintro ⟨⟨j,hj,rfl⟩,hPositive⟩
    have hLt := List.mem_range.mp hj
    let s := selectorGoodLocatorRank m k ⟨j,hLt⟩
    have hGood := (selectorGoodLocatorTag_positive M hLt).mp (of_decide_eq_true hPositive)
    refine ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hGood⟩,?_⟩
    unfold selectorGoodLocatorTag
    rw [dif_pos hLt]
    change (if binaryLocatorGood M s then (selectorPhysicalGoodMask s : ℤ)+1 else 0) = _
    rw [show binaryLocatorGood M s = true from hGood]
    rfl
  · rintro ⟨s,hs,rfl⟩
    let i := (selectorGoodLocatorRank m k).symm s
    have hEq := (selectorGoodLocatorRank m k).apply_symm_apply s
    have hGood := (Finset.mem_filter.mp hs).2
    have hTag : selectorGoodLocatorTag M i.val = (selectorPhysicalGoodMask s : ℤ)+1 := by
      unfold selectorGoodLocatorTag
      rw [dif_pos i.isLt]
      change (if binaryLocatorGood M ((selectorGoodLocatorRank m k) i) then
        (selectorPhysicalGoodMask ((selectorGoodLocatorRank m k) i) : ℤ)+1 else 0) = _
      change selectorGoodLocatorRank m k i = s at hEq
      rw [hEq,hGood]
      rfl
    exact ⟨⟨i.val,List.mem_range.mpr i.isLt,hTag⟩,by exact decide_eq_true (by positivity)⟩




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Initialize the identity permutation, then use one stable binary pass
per digit. Each pass has just three counter cells. -/
def selectorGoodCatalogRadixBody (pCount pCopy : ℕ) : Stmt :=
  .for 6 (v 0) (.store (v 5 +' v 6) (v 6)) ;;
  .for 6 (v 2) (radixPass pCount pCopy (v 1) (v 2) (v 6) (k 2) (v 3)) ;;
  .set 0 (k 0)

def selectorGoodCatalogRadixTime (count bits : ℕ) : ℕ :=
  24*count+bits*(84*count+220)+60

set_option maxHeartbeats 2400000 in
theorem selectorGoodCatalogRadix_meets
    {lim : Limits} {P : Program} {d entry pCount pCopy count digits bits cnt perm : ℕ}
    {μ : ℕ → ℤ} (word : ℕ → Fin bits → Bool)
    (he : P[entry]? = some (selectorGoodCatalogRadixBody pCount pCopy))
    (hc : P[pCount]? = some countSortBody) (hp : P[pCopy]? = some copyBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hTwo : 2 ≤ lim.word) (hBits : (bits : ℤ) ≤ lim.word)
    (hDigits : digits+count*bits ≤ perm) (hCnt : perm+2*count ≤ cnt)
    (hRoom : cnt+3 ≤ lim.space)
    (hData : ∀ i < count, ∀ j : Fin bits,
      μ (digits+i*bits+j.val) = if word i j then 1 else 0) :
    Meets lim P entry d [count,digits,bits,cnt,0,perm] μ (selectorGoodCatalogRadixTime count bits)
      (fun ret out => ret = 0 ∧ ∃ π : List ℕ, π.Perm (List.range count) ∧ SegN out perm π ∧
        (π.map (fun i => (walshWordIndex bits (word i)).val)).Pairwise (· ≤ ·) ∧
        ∀ z < perm, out z = μ z) := by
  let f (i : ℕ) : ℤ := i
  let inv (j : ℕ) (mem : ℕ → ℤ) := ∃ π : List ℕ, π.Perm (List.range count) ∧ SegN mem perm π ∧
    (π.map (fun i => walshFrequencyPrefix (word i) j)).Pairwise (· ≤ ·) ∧
    ∀ z < perm, mem z = μ z
  have hCount : (count : ℤ) ≤ lim.word := by omega
  have hDigitsW : (digits : ℤ) ≤ lim.word := by omega
  have hCntW : (cnt : ℤ) ≤ lim.word := by omega
  have hPermW : (perm : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorGoodCatalogRadixBody selectorGoodCatalogRadixTime
  let input : List ℤ := [count,digits,bits,cnt,0,perm,count]
  refine Ends.pieceThen (T₁ := 24*count+20)
    (R := fun σ => σ.loc = frame input ∧ σ.mem = wrote μ perm f count)
    (Ends.forScratch [] (fun j mem => mem = wrote μ perm f j) count 16 wrote_zero.symm
      ?_ ?_ ?_ (by simp) (by simp) hCount ?_) ?_ (by light_time)
  · intro j loc mem hj h
    subst mem
    exact Ends.storeTo (perm+j) (j : ℤ) (wrote_succ (μ := μ) (dst := perm) (f := f) (j := j))
      (by light_side) (by light_time)
  · intro _ _ h
    exact ⟨rfl,h⟩
  · intros
    light_side
  · light_time
  · rintro ⟨_,initMem⟩ ⟨rfl,hInit⟩
    change initMem = wrote μ perm f count at hInit
    refine Ends.pieceThen (T₁ := bits*(84*count+220)+25)
      (Ends.forScratch (Q := fun σ => inv bits σ.mem) [7] inv bits (84*count+205) ?_ ?_ ?_ ?_ ?_ ?_ hBits ?_) ?_ (by light_time)
    · refine ⟨List.range count,List.Perm.refl _,?_,?_,?_⟩
      · intro j hj
        have hj' : j < count := by simpa using hj
        simp [hInit,f,wrote_done (μ := μ) (dst := perm) (f := f) hj']
      · simp [walshFrequencyPrefix]
      · intro z hz
        rw [hInit]
        exact wrote_rest (Or.inl hz)
    · intro j loc mem hj hInv
      obtain ⟨π,hπ,hSeg,hSorted,hKeep⟩ := hInv
      let kd (i : ℕ) : ℕ := if word i ⟨j,hj⟩ then 1 else 0
      let args : RadixPass.Args := ⟨count,perm,digits,bits,j,2,cnt,cnt+3-perm⟩
      have hLen : π.length = count := hπ.length_eq.trans List.length_range
      have hLt (i : ℕ) (hi : i ∈ π) : i < count := List.mem_range.mp (hπ.mem_iff.mp hi)
      have hBefore (i : ℕ) (hi : i < count) : digits+i*bits+j < perm := by
        have hs := Nat.mul_le_mul_right bits hi
        rw [Nat.succ_mul] at hs
        omega
      have hKey (i : ℕ) (hi : i < count) : mem (digits+i*bits+j) = (kd i : ℤ) := by
        rw [hKeep _ (hBefore i hi),hData i hi ⟨j,hj⟩]
        cases h : word i ⟨j,hj⟩ <;> simp [kd,h]
      have hPre : RadixPass.Pre lim mem args π kd :=
        ⟨hSpace,hLen,hLt,hSeg,hBefore,hKey,fun i _ => by cases h : word i ⟨j,hj⟩ <;> simp [args,kd,h],
          hCnt,by dsimp [args]; omega,by dsimp [args]; omega⟩
      refine (radixPass_ends hc hp hPre (ekey := v 1) (estride := v 2) (eoff := v 6)
        (enb := k 2) (ecnt := v 3) rfl rfl
        (by light_side [args,input]) (by light_side [args,input]) (by light_side [args,input])
        (by light_side [args,input]) (by light_side [args,input])
        hDepth (by dsimp [args]; light_time)).mono le_rfl ?_
      intro out hPost
      obtain ⟨π',hStable,hSeg'⟩ := hPost.2.sorted
      refine ⟨π',hStable.perm.trans hπ,hSeg',?_,fun z hz => (hPost.2.same z (Or.inl hz)).trans (hKeep z hz)⟩
      have hPair := hStable.sorted (fun i _ => walshFrequencyPrefix_lt (word i) j) hSorted
      have hNext (i : ℕ) : walshFrequencyPrefix (word i) (j+1) =
          kd i * 2^j + walshFrequencyPrefix (word i) j := by
        rw [walshFrequencyPrefix,Finset.sum_range_succ,← walshFrequencyPrefix,dif_pos hj]
        cases h : word i ⟨j,hj⟩ <;> simp [kd,h,Nat.add_comm]
      simpa only [hNext] using hPair
    · intro _ _ h
      exact h
    · intros
      light_side [input]
    · simp [radixPass,Stmt.assigns]
    · decide
    · light_time
    · rintro ⟨loc,mem⟩ h
      obtain ⟨π,hPerm,hSeg,hSorted,hKeep⟩ := h
      exact Ends.setLast ⟨rfl,π,hPerm,hSeg,by simpa only [walshFrequencyPrefix_full] using hSorted,hKeep⟩
        (by light_side [input]) (by light_time)


/-- Decode every positive tag, after removing its one-word bias, into
the physical low-digit-first binary keys for the radix passes. -/
def selectorGoodCatalogDigitsBody (pBits : ℕ) : Stmt :=
  .for 5 (v 0)
    (.call pBits [M (v 1 +' v 5) -' k 1,v 4,v 2 +' v 5 *' v 3,v 3] 6) ;;
  .set 0 (k 0)

def selectorGoodCatalogDigitsTime (count bits : ℕ) :=
  count*(walshPackedSelectorBitsTime bits+50)+25


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light APSP.PriceCertificate

/-- Decode the compact positive tags, sort their ranks, and gather the
unbiased physical mask keys. ABI [count,tags,bits,powers,workspace]. -/
def selectorGoodCatalogSortedBody (pDigits pRadix pGather : ℕ) : Stmt :=
  .set 5 (v 4 +' v 0 *' v 2) ;;
  .set 6 (v 5 +' k 2 *' v 0) ;;
  .set 7 (v 6 +' k 3) ;;
  .call pDigits [v 0,v 1,v 4,v 2,v 3] 8 ;;
  .call pRadix [v 0,v 4,v 2,v 6,k 0,v 5] 8 ;;
  .call pGather [v 0,v 5,v 1,v 7] 8 ;;
  .set 0 (v 0)

def selectorGoodCatalogSortedTime (count bits : ℕ) : ℕ :=
  selectorGoodCatalogDigitsTime count bits+selectorGoodCatalogRadixTime count bits+
    selectorSparseTagGatherTime count+155

def selectorGoodCatalogSortSpace (count bits : ℕ) := count*bits+3*count+3




/-- The final emitted count is passed directly to the sorter. -/
def selectorGoodCatalogCollectSortedBody (pCollect pSort : ℕ) : Stmt :=
  .call pCollect [v 0,v 1,v 2,v 3,v 4] 8 ;;
  .call pSort [v 8,v 5,v 1,v 6,v 7] 0


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Decode the little-endian physical mask, then compute the distinct
Horner key used by the reader's binary search. ABI [mask,powers,digits,
bits,radices], with the radices table filled with 2. -/
def selectorGoodCatalogReaderKeyBody (pBits pRank : ℕ) : Stmt :=
  .call pBits [v 0,v 1,v 2,v 3] 5 ;;
  .call pRank [v 3,v 4,v 2] 0

def selectorGoodCatalogReaderKeyTime (bits : ℕ) : ℕ :=
  walshPackedSelectorBitsTime bits+(40*bits+20)+60



/-- Convert all physical masks in place-order into search keys. The
unmodified position is the payload that must travel through the next sort.
ABI [physical masks, count, powers, scratch digits, bits, radices, output keys]. -/
def selectorGoodCatalogReaderKeysBody (pKey : ℕ) : Stmt :=
  .for 7 (v 1)
    (.call pKey [M (v 0 +' v 7),v 2,v 3,v 4,v 5] 8 ;;
      .store (v 6 +' v 7) (v 8)) ;;
  .set 0 (k 0)

def selectorGoodCatalogReaderKeysTime (count bits : ℕ) :=
  count*(selectorGoodCatalogReaderKeyTime bits+70)+25





end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Decode untagged reader keys into little-endian radix digits. -/
def selectorGoodReaderCatalogDigitsBody (pBits : ℕ) : Stmt :=
  .for 5 (v 0)
    (.call pBits [M (v 1 +' v 5),v 4,v 2 +' v 5 *' v 3,v 3] 6) ;;
  .set 0 (k 0)

def selectorGoodReaderCatalogDigitsTime (count bits : ℕ) :=
  count*(walshPackedSelectorBitsTime bits+50)+25



/-- Publish a sorted search key together with its original one-based
physical rank. The same sorted permutation selects both output words. -/
def selectorGoodReaderCatalogGatherBody : Stmt :=
  .for 5 (v 0)
    (.set 6 (M (v 1 +' v 5)) ;;
      .store (v 3 +' v 5) (M (v 2 +' v 6)) ;;
      .store (v 4 +' v 5) (v 6 +' k 1)) ;;
  .set 0 (k 0)

def selectorGoodReaderCatalogGatherTime (n : ℕ) : ℕ := n*60+25



/-- Stable binary radix with the original row IDs kept through the two
published columns. ABI [count, source keys, digits, bits, powers,
permutation, counters, sorted keys, one-based payload]. -/
def selectorGoodReaderCatalogPublishBody (pDigits pRadix pGather : ℕ) : Stmt :=
  .call pDigits [v 0,v 1,v 2,v 3,v 4] 9 ;;
  .call pRadix [v 0,v 2,v 3,v 6,k 0,v 5] 9 ;;
  .call pGather [v 0,v 5,v 1,v 7,v 8] 0

def selectorGoodReaderCatalogPublishTime (n bits : ℕ) : ℕ :=
  selectorGoodReaderCatalogDigitsTime n bits+selectorGoodCatalogRadixTime n bits+
    selectorGoodReaderCatalogGatherTime n+95



/-- Convert physical masks, sort by Horner key, and publish both reader
columns. ABI [count, physical masks, bits, powers, bit scratch, radices,
rekeyed words, radix digit bank, permutation, counters, keys, payload]. -/
def selectorGoodReaderCatalogBody (pRekey pPublish : ℕ) : Stmt :=
  .call pRekey [v 1,v 0,v 3,v 4,v 2,v 5,v 6] 12 ;;
  .call pPublish [v 0,v 6,v 7,v 2,v 3,v 8,v 9,v 10,v 11] 0



/-- Install the binary-search context for the published dictionary
columns. ABI [destination, levels, count, keys, powers, payload]. -/
def selectorGoodReaderCatalogContextBody : Stmt :=
  selectorArenaEmit (v 0) 0 [v 1,v 2,v 3,v 4,v 5]



/-- Finish catalog publication by installing its reader context. The
catalog ABI is followed by the context destination and binary search levels. -/
def selectorGoodReaderCatalogWithContextBody (pCatalog pContext : ℕ) : Stmt :=
  .call pCatalog [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11] 14 ;;
  .call pContext [v 12,v 13,v 0,v 10,v 3,v 11] 0


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light ThreeSumApsp

set_option maxHeartbeats 2600000 in
/-- One binary radix pass reads initialized keys and the old permutation,
then copies the freshly initialized stable counting-sort output back. -/
theorem oracleLightGoodCatalogRadixPass_initialized
    {lim : Limits} {P : Program} {d t pCount pCopy : ℕ} {a b : State} {ready : Set ℤ}
    {A : RadixPass.Args} {π : List ℕ} {kd : ℕ → ℕ}
    (hCount : P[pCount]? = some countSortBody) (hCopy : P[pCopy]? = some copyBody)
    (hPre : RadixPass.Pre lim a.mem A π kd)
    (hABI : a.loc 0 = A.w ∧ a.loc 5 = A.perm ∧ a.loc 1 = A.key ∧ a.loc 2 = A.stride ∧
      a.loc 6 = A.off ∧ a.loc 3 = A.cnt ∧ A.nb = 2)
    (hPerm : OracleWalshInitializedRange ready A.perm A.w)
    (hKeys : ∀ i < A.w, ((A.key+i*A.stride+A.off : ℕ) : ℤ) ∈ ready)
    (h : Exec lim P d (radixPass pCount pCopy (v 1) (v 2) (v 6) (k 2) (v 3)) a b t) :
    ∃ final, OracleNativeInitializedExec lim P d
      (radixPass pCount pCopy (v 1) (v 2) (v 6) (k 2) (v 3)) a b t ready final ∧
      OracleWalshInitializedRange final A.perm A.w ∧
      (∃ π', IsStablePass kd π π' ∧ SegN b.mem A.perm π') ∧
      ∀ z < A.perm, b.mem z = a.mem z := by
  obtain ⟨hN,hP,hK,hS,hO,hC,hNb⟩ := hABI
  have hAllKeys (i : ℕ) (hi : i < A.sort.n) :
      (A.sort.keyCell (π.getD i 0) : ℤ) ∈ ready := by
    have hl : i < π.length := by rw [hPre.len]; exact hi
    have hlt : π.getD i 0 < A.w := by
      rw [List.getD_eq_getElem _ _ hl]
      exact hPre.lt _ (List.getElem_mem hl)
    exact hKeys _ hlt
  unfold radixPass at h ⊢
  cases h with | seq hFirst hSecond =>
  cases hFirst with | @call _ _ counted _ _ _ _ _ hSafe hCode hDepth hRun =>
  rw [hCount,Option.some.injEq] at hCode
  cases hCode
  have hStart :
      ([v 0,v 5,v 5 +' v 0,v 1,v 2,v 6,k 2,v 3] : List Expr).map (Expr.val a) =
        [A.sort.n,A.sort.src,A.sort.dst,A.sort.key,A.sort.stride,A.sort.off,A.sort.nb,A.sort.cnt] := by
    simp [Expr.val,Op.eval,hN,hP,hK,hS,hO,hC,hNb,Nat.cast_add]
  rw [show List.map (fun x => Expr.val a x)
      [v RadixPass.Num,v RadixPass.Perm,v RadixPass.Perm +' v RadixPass.Num,v 1,v 2,v 6,k 2,v 3] =
        [A.sort.n,A.sort.src,A.sort.dst,A.sort.key,A.sort.stride,A.sort.off,A.sort.nb,A.sort.cnt] from hStart] at hRun
  obtain ⟨rCount,hTrack,hTemp,_,hPost,_⟩ :=
    oracleLightCountSort_initialized hCount hPre.sort hPerm hAllKeys hRun
  have hPlaced (j : ℕ) (hj : j < π.length) :
      counted.mem (A.perm+A.w+sortPos (keyAt kd π) π.length j) = (π[j] : ℤ) := by
    have hh : j < A.sort.n := by rw [hPre.len] at hj; exact hj
    have hp := hPost.placed j hh
    simpa only [← hPre.len,List.getD_eq_getElem _ _ hj] using hp
  obtain ⟨π',hStable,hSorted⟩ := exists_stablePass hPlaced
  cases hSecond with | @call _ _ copied _ _ _ _ _ hSafe' hCode' hDepth' hRun' =>
  rw [hCopy,Option.some.injEq] at hCode'
  cases hCode'
  have hCopyArgs :
      ([v 5 +' v 0,v 5,v 0] : List Expr).map
        (Expr.val ⟨Function.update a.loc 7 (counted.loc 0),counted.mem⟩) =
        [↑(A.perm+A.w),↑A.perm,↑A.w] := by
    simp [Expr.val,Op.eval,Function.update_of_ne,hP,hN,Nat.cast_add]
  rw [show List.map
      (fun x => Expr.val ⟨Function.update a.loc 7 (counted.loc 0),counted.mem⟩ x)
      [v 5 +' v 0,v 5,v 0] = [↑(A.perm+A.w),↑A.perm,↑A.w] from hCopyArgs] at hRun'
  obtain ⟨final,hTrackCopy,hLive⟩ := oracleLightCopy_initialized hRun'
    (by simpa [frame] using hTemp)
  have hDisj : Apart (A.perm+A.w) A.w A.perm A.w := Or.inr le_rfl
  have hW : A.perm+2*A.w ≤ lim.space := by
    have hh := hPre.cntAfter
    have hi := hPre.cntIn
    have hj := hPre.space
    omega
  obtain ⟨_,hCode,ref,_,hRef,_,hCopied,hCopyFrame⟩ := copy_meets (d := d+1) (μ := counted.mem)
    hCopy hPre.hw (show A.perm+A.w+A.w ≤ lim.space by omega)
    (show A.perm+A.w ≤ lim.space by omega) hDisj
  rw [hCopy,Option.some.injEq] at hCode
  cases hCode
  rw [(oracleNativeExec_unique hRef hRun').1] at hCopied hCopyFrame
  refine ⟨final,.seq (.call (r' := rCount) hSafe (by simp [OracleNativeExpressionReads,radixPass]) hCount hDepth ?_)
    (.call (r := rCount) hSafe' (by simp [OracleNativeExpressionReads,radixPass]) hCopy hDepth' ?_),?_,?_,?_⟩
  · rw [hStart]
    exact hTrack
  · rw [hCopyArgs]
    exact hTrackCopy
  · simpa [OracleWalshInitializedRange,frame] using hLive
  · refine ⟨π',hStable,?_⟩
    intro j hj
    have hlen : π'.length = A.w := hStable.perm.length_eq.trans hPre.len
    have hlt : j < A.w := by simpa [hlen] using hj
    exact (hCopied j hlt).trans (hSorted j hj)
  · intro z hz
    have h1 : Outside A.sort.dst A.sort.n z := by
      change Outside (A.perm+A.w) A.w z
      exact Or.inl (by omega)
    have h2 : Outside A.sort.cnt (A.sort.nb+1) z := by
      change Outside A.cnt (A.nb+1) z
      exact Or.inl (by have := hPre.cntAfter; omega)
    exact (hCopyFrame z (Or.inl hz)).trans (hPost.same z ⟨h1,h2⟩)


private theorem oracleGoodCatalogRadixLoop_initialized
    {lim : Limits} {P : Program} {d t pCount pCopy n digits bits cnt perm : ℕ}
    {s : Stmt} {a b : State} {known ready : Set ℤ} {μ : ℕ → ℤ}
    (word : ℕ → Fin bits → Bool)
    (hCount : P[pCount]? = some countSortBody) (hCopy : P[pCopy]? = some copyBody)
    (h : Exec lim P d s a b t)
    (hCode : s = .while (v 6 <' v 2)
      (.seq (radixPass pCount pCopy (v 1) (v 2) (v 6) (k 2) (v 3)) (.set 6 (v 6 +' k 1))))
    (hLoc : a.loc 0 = n ∧ a.loc 1 = digits ∧ a.loc 2 = bits ∧ a.loc 3 = cnt ∧ a.loc 5 = perm)
    (hStep : 0 ≤ a.loc 6)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hDigitEnd : digits+n*bits ≤ perm)
    (hCnt : perm+2*n ≤ cnt) (hRoom : cnt+3 ≤ lim.space)
    (hKnown : known ⊆ ready)
    (hDigit : ∀ i < n, ∀ j : Fin bits, ((digits+i*bits+j.val : ℕ) : ℤ) ∈ known)
    (hData : ∀ i < n, ∀ j : Fin bits, μ (digits+i*bits+j.val) = if word i j then 1 else 0)
    (hFrame : ∀ z < perm, a.mem z = μ z)
    (hPermLive : OracleWalshInitializedRange ready perm n)
    (hPerm : ∃ π : List ℕ, π.Perm (List.range n) ∧ SegN a.mem perm π) :
    ∃ final, OracleNativeInitializedExec lim P d s a b t ready final ∧
      OracleWalshInitializedRange final perm n ∧
      ∃ π : List ℕ, π.Perm (List.range n) ∧ SegN b.mem perm π := by
  induction h generalizing ready with
  | whileFalse hSafe hStop =>
    cases hCode
    exact ⟨ready,.whileFalse hSafe hStop ⟨trivial,trivial⟩,hPermLive,hPerm⟩
  | @whileTrue dep a mid _ _ _ _ _ hSafe hOn hRun hTail _ ihTail =>
    cases hCode
    have hj : a.loc 6 < bits := by simpa [Cond.Holds,Expr.val,hLoc.2.2.1] using hOn
    obtain ⟨j,hjEq⟩ := Int.eq_ofNat_of_zero_le hStep
    have hj' : j < bits := by exact_mod_cast (show (j : ℤ) < bits by simpa [hjEq] using hj)
    let J : Fin bits := ⟨j,hj'⟩
    let A : RadixPass.Args := ⟨n,perm,digits,bits,j,2,cnt,cnt+3-perm⟩
    let kd (i : ℕ) : ℕ := if word i J then 1 else 0
    obtain ⟨π,hπ,hSeg⟩ := hPerm
    have hBefore (i : ℕ) (hi : i < n) : digits+i*bits+j < perm := by
      have hh := Nat.mul_le_mul_right bits (Nat.succ_le_of_lt hi)
      rw [Nat.succ_mul] at hh
      omega
    have hPre : RadixPass.Pre lim a.mem A π kd := by
      refine ⟨hSpace,hπ.length_eq.trans List.length_range,?_,hSeg,hBefore,?_,?_,hCnt,?_,?_⟩
      · intro i hi
        exact List.mem_range.mp (hπ.mem_iff.mp hi)
      · intro i hi
        change a.mem (digits+i*bits+j) = (kd i : ℤ)
        rw [hFrame _ (hBefore i hi),hData i hi J]
        cases h : word i J <;> simp [kd,h]
      · intro i hi
        change kd i < 2
        cases h : word i J <;> simp [kd,h]
      · dsimp [A]; omega
      · dsimp [A]; omega
    cases hRun with | @seq _ _ passOut _ _ _ _ _ hPass hInc =>
    obtain ⟨next,hTrack,hSpan,⟨π',hStable,hSeg'⟩,hStableFrame⟩ :=
      oracleLightGoodCatalogRadixPass_initialized hCount hCopy hPre
        ⟨hLoc.1,hLoc.2.2.2.2,hLoc.2.1,hLoc.2.2.1,hjEq,hLoc.2.2.2.1,rfl⟩ hPermLive
        (fun i hi => hKnown (hDigit i hi J)) hPass
    have hElse : ∀ i, i ≠ 7 → passOut.loc i = a.loc i := by
      intro i hi
      unfold radixPass at hPass
      cases hPass with | seq h1 h2 =>
      cases h1 with | call =>
      cases h2 with | call =>
      simpa [Function.update_of_ne,hi]
    cases hInc with | set hIncSafe =>
    obtain ⟨final,hTail',hFinal,hPerm'⟩ := ihTail (ready := next) rfl
      (by simpa [Function.update_of_ne,hElse] using hLoc)
      (by simp [Expr.val,Op.eval,Function.update_of_ne]; rw [hElse 6 (by decide)]; omega)
      (hKnown.trans hTrack.keeps)
      (fun z hz => (hStableFrame z hz).trans (hFrame z hz))
      hSpan ⟨π',hStable.perm.trans hπ,hSeg'⟩
    exact ⟨final,.whileTrue hSafe hOn ⟨trivial,trivial⟩
      (.seq hTrack (.set hIncSafe ⟨trivial,trivial⟩)) hTail',hFinal,hPerm'⟩
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode


private def goodCatalogIdentity : Stmt :=
  .for 6 (v 0) (.store (v 5 +' v 6) (v 6))

private theorem goodCatalogIdentity_ends
    {lim : Limits} {P : Program} {d n digits bits cnt perm : ℕ} {μ : ℕ → ℤ}
    (hRoom : perm+n ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hMisc : ∀ z ∈ ([digits,bits,cnt] : List ℕ), (z : ℤ) ≤ lim.word) :
    Ends lim P d goodCatalogIdentity ⟨frame [n,digits,bits,cnt,0,perm],μ⟩ (24*n+20)
      (fun out => out.loc = frame [n,digits,bits,cnt,0,perm,n] ∧
        out.mem = wrote μ perm (fun i => (i : ℤ)) n) := by
  have hCount : (n : ℤ) ≤ lim.word := by omega
  have hDigits := hMisc digits (by simp)
  have hBits := hMisc bits (by simp)
  have hCnt := hMisc cnt (by simp)
  unfold goodCatalogIdentity
  refine Ends.forScratch [] (fun j mem => mem = wrote μ perm (fun i => (i : ℤ)) j) n 16
    wrote_zero.symm ?_ ?_ ?_ (by simp) (by simp) hCount ?_
  · intro j loc mem hj h
    subst mem
    exact Ends.storeTo (perm+j) (j : ℤ) (wrote_succ (μ := μ) (dst := perm)
      (f := fun i => (i : ℤ)) (j := j)) (by light_side) (by light_time)
  · intro _ _ h
    exact ⟨rfl,h⟩
  · intros
    light_side
  · light_time

/-- Initialize the identity permutation and track every actual binary
pass. The final permutation has no uninitialized cells. -/
theorem oracleLightGoodCatalogRadix_initialized
    {lim : Limits} {P : Program} {d t pCount pCopy n digits bits cnt perm : ℕ}
    {μ : ℕ → ℤ} {b : State} {ready : Set ℤ}
    (word : ℕ → Fin bits → Bool)
    (hCount : P[pCount]? = some countSortBody) (hCopy : P[pCopy]? = some copyBody)
    (hRoom : cnt+3 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hDigitEnd : digits+n*bits ≤ perm) (hCnt : perm+2*n ≤ cnt)
    (hBits : (bits : ℤ) ≤ lim.word)
    (hDigits : ∀ i < n, ∀ j : Fin bits, ((digits+i*bits+j.val : ℕ) : ℤ) ∈ ready)
    (hData : ∀ i < n, ∀ j : Fin bits, μ (digits+i*bits+j.val) = if word i j then 1 else 0)
    (h : Exec lim P d (selectorGoodCatalogRadixBody pCount pCopy)
      ⟨frame [n,digits,bits,cnt,0,perm],μ⟩ b t) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorGoodCatalogRadixBody pCount pCopy)
      ⟨frame [n,digits,bits,cnt,0,perm],μ⟩ b t ready final ∧
      OracleWalshInitializedRange final perm n ∧
      ∃ π : List ℕ, π.Perm (List.range n) ∧ SegN b.mem perm π := by
  unfold selectorGoodCatalogRadixBody at h ⊢
  cases h with | @seq _ _ initOut _ _ _ _ _ hInit hRest =>
  change Exec lim P d goodCatalogIdentity _ _ _ at hInit
  obtain ⟨ref,_,hRef,_,hLoc,hWrote⟩ :=
    goodCatalogIdentity_ends (P := P) (d := d) (n := n) (digits := digits) (bits := bits)
      (cnt := cnt) (perm := perm) (μ := μ) (by omega) hSpace (by
        intro z hz
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
        rcases hz with rfl|rfl|rfl <;> omega)
  rw [(oracleNativeExec_unique hRef hInit).1] at hLoc hWrote
  obtain ⟨first,hInitTrack,hWrites⟩ := oracleTrackedStoreFor_initialized (by decide)
    (fun i => ({(perm : ℤ)+i} : Set ℤ)) hInit (ready := ready) (by
      intro next live hLoc' _ _ _
      refine ⟨⟨trivial,trivial⟩,trivial,?_⟩
      rw [Set.singleton_subset_iff]
      simp only [Expr.val,Op.eval,hLoc' 5 (by decide)]
      exact Set.mem_insert _ _)
  have hInitReady : OracleWalshInitializedRange first perm n := by
    intro i hi hlt
    simpa [frame] using hWrites i hi (by simpa [frame] using hlt) (Set.mem_singleton _)
  have hInitSeg : SegN initOut.mem perm (List.range n) := by
    intro i hi
    have hi' : i < n := by simpa using hi
    simpa [hWrote] using (wrote_done (μ := μ) (dst := perm) (f := fun i => (i : ℤ)) hi')
  cases hRest with | seq hFor hRet =>
  unfold Stmt.for at hFor
  cases hFor with | seq hSet hLoop =>
  cases hSet with | set hSafe =>
  cases hRet with | set hDone =>
  obtain ⟨final,hTrack,hLive,hPerm⟩ := oracleGoodCatalogRadixLoop_initialized word hCount hCopy hLoop rfl
    (by simp [Function.update_of_ne,hLoc,frame]) (by simp [Expr.val]) hSpace hDigitEnd hCnt hRoom
    hInitTrack.keeps hDigits hData (by intro z hz; exact hWrote ▸ wrote_rest (Or.inl hz))
    hInitReady ⟨List.range n,List.Perm.refl _,hInitSeg⟩
  exact ⟨final,.seq hInitTrack (.seq (.seq (.set hSafe trivial) hTrack) (.set hDone trivial)),
    hLive,hPerm⟩





private def goodReaderGatherStep : Stmt :=
  .set 6 (M (v 1 +' v 5)) ;;
  .store (v 3 +' v 5) (M (v 2 +' v 6)) ;;
  .store (v 4 +' v 5) (v 6 +' k 1)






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
open Light


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Initialize the shared key tables once and run the existing packed-key
sweep. ABI `[context,base,count,k,powers,radices]`. -/
def selectorLowCanonicalPackedKeyBatchSetupBody (pPower pFill pBatch : ℕ) : Stmt :=
  .call pPower [v 4,k 2 *' v 3 +' k 1,k 2] 6 ;;
  .call pFill [v 5,k 2 *' v 3,k 2] 6 ;;
  .call pBatch [v 0,v 1,v 2,k 4,k 0] 0

def selectorLowCanonicalPackedKeyBatchSetupTime {k count : ℕ}
    (request : Fin count → SelectorLowPackedKeyInput k) : ℕ :=
  powTableTime (k+k+1)+fillTime (k+k)+selectorLowCanonicalPackedKeyBatchTime request+45


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light





private def packedKeyReadOnly : Stmt → Bool
  | .skip | .set _ _ => true
  | .seq x y | .ite _ x y => packedKeyReadOnly x && packedKeyReadOnly y
  | .while _ x => packedKeyReadOnly x
  | .store _ _ | .call _ _ _ => false






end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

private def readerDigitsArgs : List Expr :=
  [M (v 1 +' v 5),v 4,v 2 +' v 5 *' v 3,v 3]





private def readerRekeyArgs : List Expr := [M (v 0 +' v 7),v 2,v 3,v 4,v 5]






end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Track the two context lookups and the initialized cursor read. Both
the next compact tag and the cursor are live after a native append. -/
theorem oracleLightGoodCatalogAppend_initialized
    {lim : Limits} {P : Program} {d t ctx cursor dst used : ℕ} {tag : ℤ}
    {μ : ℕ → ℤ} {out : State} {ready : Set ℤ}
    (hCursorPtr : μ (ctx+16) = (cursor : ℤ)) (hDstPtr : μ (ctx+17) = (dst : ℤ))
    (hCursor : μ cursor = (used : ℤ))
    (hReadyCursorPtr : ((ctx+16 : ℕ) : ℤ) ∈ ready)
    (hReadyDstPtr : ((ctx+17 : ℕ) : ℤ) ∈ ready)
    (hReadyCursor : (cursor : ℤ) ∈ ready)
    (h : Exec lim P d selectorAppendMaskTagBody ⟨frame [tag,ctx],μ⟩ out t) :
    ∃ final, OracleNativeInitializedExec lim P d selectorAppendMaskTagBody
      ⟨frame [tag,ctx],μ⟩ out t ready final ∧ ((dst+used : ℕ) : ℤ) ∈ final ∧
      (cursor : ℤ) ∈ final := by
  unfold selectorAppendMaskTagBody at h ⊢
  cases h with | seq hSet2 hRest =>
  cases hRest with | seq hSet3 hRest =>
  cases hRest with | seq hSet4 hRest =>
  cases hRest with | seq hStore1 hRest =>
  cases hRest with | seq hStore2 hDone =>
  cases hSet2 with | set hs2 =>
  cases hSet3 with | set hs3 =>
  cases hSet4 with | set hs4 =>
  cases hStore1 with | store hAddr1 hVal1 hFit1 =>
  cases hStore2 with | store hAddr2 hVal2 hFit2 =>
  cases hDone with | set hRet =>
  have hCursorZ : μ ((ctx : ℤ)+16).toNat = (cursor : ℤ) := by exact_mod_cast hCursorPtr
  have hDstZ : μ ((ctx : ℤ)+17).toNat = (dst : ℤ) := by exact_mod_cast hDstPtr
  refine ⟨_,.seq (.set hs2 ?_) (.seq (.set hs3 ?_) (.seq (.set hs4 ?_) (.seq
    (.store hAddr1 hVal1 hFit1 ?_ ?_) (.seq (.store hAddr2 hVal2 hFit2 ?_ ?_)
      (.set hRet trivial))))),?_,?_⟩
  · simpa [OracleNativeExpressionReads,Expr.val,Op.eval,frame,Nat.cast_add] using hReadyCursorPtr
  · simpa [OracleNativeExpressionReads,Expr.val,Op.eval,frame,Function.update_of_ne,hCursorZ] using hReadyCursor
  · simpa [OracleNativeExpressionReads,Expr.val,Op.eval,frame,Function.update_of_ne,Nat.cast_add] using hReadyDstPtr
  · simp [OracleNativeExpressionReads]
  · trivial
  · trivial
  · simp [OracleNativeExpressionReads]
  · apply Set.mem_insert_of_mem
    apply Set.mem_insert_iff.mpr
    left
    simp [Expr.val,Op.eval,frame,Function.update_of_ne,hCursorZ,hDstZ,hCursor,Nat.cast_add]
  · apply Set.mem_insert_iff.mpr
    left
    simp [Expr.val,Op.eval,frame,Function.update_of_ne,hCursorZ,hDstZ,hCursor]


/-- Native visit tracking uses the candidate tester's postcondition to
authenticate the append fields. A rejected candidate leaves the tag span
unchanged, while an accepted candidate initializes its next entry. -/
theorem oracleLightGoodCatalogEmit_initialized
    {lim : Limits} {P : Program} {d t pVisit pSink candidate ptr ctx cursor dst used : ℕ}
    {body : Stmt} {μ : ℕ → ℤ} {out : State} {ready : Set ℤ} {tag : ℤ}
    (hVisit : P[pVisit]? = some body) (hSink : P[pSink]? = some selectorAppendMaskTagBody)
    (hCursorPtr : ((ctx+16 : ℕ) : ℤ) ∈ ready)
    (hDstPtr : ((ctx+17 : ℕ) : ℤ) ∈ ready)
    (hCursor : (cursor : ℤ) ∈ ready)
    (h : Exec lim P d (selectorEmitMaskVisitBody pVisit pSink)
      ⟨frame [candidate,ptr,ctx],μ⟩ out t)
    (hTest : ∀ mid steps, Exec lim P (d+1) body ⟨frame [candidate,ptr,ctx],μ⟩ mid steps →
      (mid.loc 0 = tag ∧ mid.mem (ctx+16) = (cursor : ℤ) ∧
        mid.mem (ctx+17) = (dst : ℤ) ∧ mid.mem cursor = (used : ℤ)) ∧
      ∃ final, OracleNativeInitializedExec lim P (d+1) body
        ⟨frame [candidate,ptr,ctx],μ⟩ mid steps ready final) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorEmitMaskVisitBody pVisit pSink)
      ⟨frame [candidate,ptr,ctx],μ⟩ out t ready final ∧
      (0 < tag → ((dst+used : ℕ) : ℤ) ∈ final) := by
  unfold selectorEmitMaskVisitBody at h ⊢
  cases h with | seq hFirst hBranch =>
  cases hFirst with | call hSafe hActual hDepth hRun =>
  rw [hVisit,Option.some.injEq] at hActual
  cases hActual
  obtain ⟨⟨hTag,hCursorPtrVal,hDstPtrVal,hCursorVal⟩,mid,hTrack⟩ :=
    hTest _ _ (by simpa [frame,Expr.val] using hRun)
  have hFirst := OracleNativeInitializedExec.call (x := 3) hSafe
    (by simp [OracleNativeExpressionReads]) hVisit hDepth
    (by simpa [frame,Expr.val] using hTrack)
  cases hBranch with
  | iteTrue hCondition hPositive hCall =>
    cases hCall with | call hArgs hCode hD hAppend =>
    rw [hSink,Option.some.injEq] at hCode
    cases hCode
    obtain ⟨final,hAppendTrack,hNew,_⟩ := oracleLightGoodCatalogAppend_initialized
      hCursorPtrVal hDstPtrVal hCursorVal (hTrack.keeps hCursorPtr) (hTrack.keeps hDstPtr)
      (hTrack.keeps hCursor) (by simp [frame,Expr.val,Function.update_of_ne,hTag] at hAppend ⊢; exact hAppend)
    refine ⟨final,.seq hFirst (.iteTrue hCondition hPositive ⟨trivial,trivial⟩
      (.call hArgs (by simp [OracleNativeExpressionReads]) hSink hD ?_)),fun _ => hNew⟩
    simpa [frame,Expr.val,Function.update_of_ne,hTag] using hAppendTrack
  | iteFalse hCondition hNonpositive hRet =>
    cases hRet with | set hSafeRet =>
    have hNeg : ¬ 0 < tag := by simpa [Cond.Holds,Expr.val,hTag] using hNonpositive
    exact ⟨mid,.seq hFirst (.iteFalse hCondition hNonpositive ⟨trivial,trivial⟩ (.set hSafeRet trivial)),
      fun hp => (hNeg hp).elim⟩


/-- The visitor loads exactly the first eight words of the tester context
and calls the linked tester under its certified natural-word ABI. -/
theorem oracleLightGoodCatalogVisitor_initialized
    {lim : Limits} {P : Program}
    {d t pTest m k srcLeft srcRight sites flags omitted powers work scratch ctx : ℕ}
    {body : Stmt} {μ : ℕ → ℤ} {out : State} {ready : Set ℤ}
    (hTestCode : P[pTest]? = some body)
    (hContext : Seg μ ctx [srcLeft,srcRight,k,flags,omitted,powers,work,scratch])
    (hLive : oracleLightDenseSpan ready ctx 8)
    (h : Exec lim P d (selectorGoodCatalogVisitorBody pTest) ⟨frame [m,sites,ctx],μ⟩ out t)
    (hTest : ∀ next steps,
      Exec lim P (d+1) body
        ⟨frame [srcLeft,srcRight,m,k,sites,flags,omitted,powers,work,scratch],μ⟩ next steps →
      ∃ final, OracleNativeInitializedExec lim P (d+1) body
        ⟨frame [srcLeft,srcRight,m,k,sites,flags,omitted,powers,work,scratch],μ⟩ next steps ready final) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorGoodCatalogVisitorBody pTest)
      ⟨frame [m,sites,ctx],μ⟩ out t ready final := by
  have h0 : μ ctx = (srcLeft : ℤ) := by simpa using hContext 0 (by change 0 < 8; decide)
  have h1 : μ (ctx+1) = (srcRight : ℤ) := hContext 1 (by change 1 < 8; decide)
  have h2 : μ (ctx+2) = (k : ℤ) := hContext 2 (by change 2 < 8; decide)
  have h3 : μ (ctx+3) = (flags : ℤ) := hContext 3 (by change 3 < 8; decide)
  have h4 : μ (ctx+4) = (omitted : ℤ) := hContext 4 (by change 4 < 8; decide)
  have h5 : μ (ctx+5) = (powers : ℤ) := hContext 5 (by change 5 < 8; decide)
  have h6 : μ (ctx+6) = (work : ℤ) := hContext 6 (by change 6 < 8; decide)
  have h7 : μ (ctx+7) = (scratch : ℤ) := hContext 7 (by change 7 < 8; decide)
  have hCtxZ : (((ctx : ℤ)+1).toNat = ctx+1) ∧ (((ctx : ℤ)+2).toNat = ctx+2) ∧
    (((ctx : ℤ)+3).toNat = ctx+3) ∧ (((ctx : ℤ)+4).toNat = ctx+4) ∧
    (((ctx : ℤ)+5).toNat = ctx+5) ∧ (((ctx : ℤ)+6).toNat = ctx+6) ∧
    (((ctx : ℤ)+7).toNat = ctx+7) := by omega
  obtain ⟨hAddr1,hAddr2,hAddr3,hAddr4,hAddr5,hAddr6,hAddr7⟩ := hCtxZ
  unfold selectorGoodCatalogVisitorBody at h ⊢
  cases h with | call hSafe hActual hD hRun =>
  rw [hTestCode,Option.some.injEq] at hActual
  cases hActual
  obtain ⟨final,hTrack⟩ := hTest _ _ (by
    simpa [frame,Expr.val,Op.eval,hAddr1,hAddr2,hAddr3,hAddr4,hAddr5,hAddr6,hAddr7,
      h0,h1,h2,h3,h4,h5,h6,h7] using hRun)
  refine ⟨final,.call hSafe ?_ hTestCode hD ?_⟩
  · have hCell (i : ℤ) (hi : 0 ≤ i) (hj : i < 8) := hLive i hi hj
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro e (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
    all_goals simp only [OracleNativeExpressionReads, Expr.val,Op.eval,frame,
      List.getD_cons_zero,List.getD_cons_succ,true_and]
    all_goals first | trivial | (apply hCell <;> omega)
  · simpa [frame,Expr.val,Op.eval,hAddr1,hAddr2,hAddr3,hAddr4,hAddr5,hAddr6,hAddr7,
      h0,h1,h2,h3,h4,h5,h6,h7] using hTrack

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

private theorem goodBinaryForLoop_initialized
    {lim : Limits} {P : Program} {d t idx size : ℕ} {body s : Stmt}
    {a b origin : State} {known ready : Set ℤ}
    (scratch : Finset ℕ)
    (hSize : size ≠ idx) (hKeepSize : size ∉ scratch)
    (h : Exec lim P d s a b t)
    (hCode : s = .while (v idx <' v size) (body ;; .set idx (v idx +' k 1)))
    (hLoc : ∀ i, i ≠ idx → i ∉ scratch → a.loc i = origin.loc i)
    (hStart : 0 ≤ a.loc idx) (hKeep : known ⊆ ready)
    (hBody : ∀ {work} {start stop : State} {live : Set ℤ},
      (∀ i, i ≠ idx → i ∉ scratch → start.loc i = origin.loc i) →
      0 ≤ start.loc idx → start.loc idx < origin.loc size → known ⊆ live →
      Exec lim P d body start stop work →
      ∃ next, OracleNativeInitializedExec lim P d body start stop work live next ∧
      stop.loc idx = start.loc idx ∧
      ∀ i, i ≠ idx → i ∉ scratch → stop.loc i = start.loc i) :
    ∃ final, OracleNativeInitializedExec lim P d s a b t ready final := by
  induction h generalizing ready with
  | whileFalse hs hf =>
    cases hCode
    exact ⟨ready,.whileFalse hs hf ⟨trivial,trivial⟩⟩
  | @whileTrue dep a _ _ _ _ _ _ hs ht hStep hTail _ ihTail =>
    cases hCode
    have hj : a.loc idx < origin.loc size := by
      simpa [Cond.Holds,Expr.val,hLoc size hSize hKeepSize] using ht
    cases hStep with | seq hRun hInc =>
    obtain ⟨next,hTrack,hIdx,hFrame⟩ := hBody hLoc hStart hj hKeep hRun
    cases hInc with | set hInc =>
    obtain ⟨final,hRest⟩ := ihTail (ready := next) rfl
      (by intro i hi hs; simp [Function.update_of_ne,hi,hFrame i hi hs,hLoc i hi hs])
      (by simp [Expr.val,Op.eval,hIdx]; omega) (hKeep.trans hTrack.keeps) hBody
    exact ⟨final,.whileTrue hs ht ⟨trivial,trivial⟩
      (.seq hTrack (.set hInc ⟨trivial,trivial⟩)) hRest⟩
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

private theorem goodBinaryFor_initialized
    {lim : Limits} {P : Program} {d t idx size : ℕ} {body : Stmt}
    {a b : State} {ready : Set ℤ}
    (scratch : Finset ℕ)
    (hSize : size ≠ idx) (hKeepSize : size ∉ scratch)
    (h : Exec lim P d (.for idx (v size) body) a b t)
    (hBody : ∀ {work} {start stop : State} {live : Set ℤ},
      (∀ i, i ≠ idx → i ∉ scratch → start.loc i = a.loc i) →
      0 ≤ start.loc idx → start.loc idx < a.loc size → ready ⊆ live →
      Exec lim P d body start stop work →
      ∃ next, OracleNativeInitializedExec lim P d body start stop work live next ∧
      stop.loc idx = start.loc idx ∧
      ∀ i, i ≠ idx → i ∉ scratch → stop.loc i = start.loc i) :
    ∃ final, OracleNativeInitializedExec lim P d (.for idx (v size) body) a b t ready final := by
  unfold Stmt.for at h ⊢
  cases h with | seq hSet hLoop =>
  cases hSet with | set hSafe =>
  obtain ⟨final,hTrack⟩ := goodBinaryForLoop_initialized (known := ready) (origin := a)
    scratch hSize hKeepSize hLoop rfl
    (by intro i hi _; simp [Function.update_of_ne,hi])
    (by simp [Expr.val]) Set.Subset.rfl hBody
  exact ⟨final,.seq (.set hSafe trivial) hTrack⟩

/-- Row addition reads only the two live row spans. -/
theorem oracleLightGoodBinaryRowAdd_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {ready : Set ℤ}
    (h : Exec lim P d selectorGoodBinaryRowAddBody a b t)
    (hLeft : oracleLightDenseSpan ready (a.loc 0) (a.loc 2))
    (hRight : oracleLightDenseSpan ready (a.loc 1) (a.loc 2)) :
    ∃ final, OracleNativeInitializedExec lim P d selectorGoodBinaryRowAddBody a b t ready final := by
  unfold selectorGoodBinaryRowAddBody at h ⊢
  cases h with | seq hFor hRet =>
  cases hRet with | set hDone =>
  obtain ⟨final,hTrack⟩ := goodBinaryFor_initialized ∅ (by decide) (by simp) hFor (ready := ready) (by
    intro work start stop live hLoc hi hj hKeep hRun
    have hReads : OracleNativeConditionReads start live (M (v 0 +' v 3) =' M (v 1 +' v 3)) := by
      refine ⟨⟨⟨trivial,trivial⟩,?_⟩,⟨⟨trivial,trivial⟩,?_⟩⟩
      · simpa [Expr.val,Op.eval,hLoc 0 (by decide) (by simp)] using hKeep (hLeft _ hi hj)
      · simpa [Expr.val,Op.eval,hLoc 1 (by decide) (by simp)] using hKeep (hRight _ hi hj)
    cases hRun with
    | iteTrue hSafe hOn hStore =>
      cases hStore with | store ha hv hf =>
      exact ⟨_,.iteTrue hSafe hOn hReads (.store ha hv hf ⟨trivial,trivial⟩ trivial),rfl,fun _ _ _ => rfl⟩
    | iteFalse hSafe hOff hStore =>
      cases hStore with | store ha hv hf =>
      exact ⟨_,.iteFalse hSafe hOff hReads (.store ha hv hf ⟨trivial,trivial⟩ trivial),rfl,fun _ _ _ => rfl⟩)
  exact ⟨final,.seq hTrack (.set hDone trivial)⟩

/-- Pivot search is read-only on an initialized strided column. -/
theorem oracleLightGoodBinaryPivot_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {ready : Set ℤ}
    (h : Exec lim P d selectorGoodBinaryPivotBody a b t)
    (hColumn : ∀ i : ℤ, 0 ≤ i → i < a.loc 2 → a.loc 0+i*a.loc 1 ∈ ready) :
    ∃ final, OracleNativeInitializedExec lim P d selectorGoodBinaryPivotBody a b t ready final := by
  unfold selectorGoodBinaryPivotBody at h ⊢
  cases h with | seq hFirst hRest =>
  cases hFirst with | set hInit =>
  cases hRest with | seq hFor hDone =>
  cases hDone with | set hRet =>
  obtain ⟨final,hTrack⟩ := goodBinaryFor_initialized {4} (by decide) (by decide) hFor (ready := ready) (by
    intro work start stop live hLoc hi hj hKeep hRun
    cases hRun with
    | iteFalse hs hf hSkip =>
      cases hSkip
      exact ⟨live,.iteFalse hs hf ⟨trivial,trivial⟩ .skip,rfl,fun _ _ _ => rfl⟩
    | iteTrue hs ht hCheck =>
      have hRead : OracleNativeConditionReads start live (M (v 0 +' v 5 *' v 1) =' k 1) := by
        refine ⟨⟨⟨trivial,⟨trivial,trivial⟩⟩,?_⟩,trivial⟩
        have hAt (i : ℕ) (h4 : i ≠ 4) (h5 : i ≠ 5) := hLoc i h5 (by simpa using h4)
        simpa [Expr.val,Op.eval,hAt 0 (by decide) (by decide),hAt 1 (by decide) (by decide),
          Function.update_of_ne] using hKeep (hColumn _ hi (by simpa [Function.update_of_ne] using hj))
      cases hCheck with
      | iteFalse hs' hf hSkip =>
        cases hSkip
        exact ⟨live,.iteTrue hs ht ⟨trivial,trivial⟩ (.iteFalse hs' hf hRead .skip),rfl,fun _ _ _ => rfl⟩
      | iteTrue hs' ht' hSet =>
        cases hSet with | set hSet =>
        refine ⟨live,.iteTrue hs ht ⟨trivial,trivial⟩ (.iteTrue hs' ht' hRead (.set hSet trivial)),
          by simp [Function.update_of_ne],?_⟩
        intro i _ h4
        simp [Function.update_of_ne (show i ≠ 4 by simpa using h4)])
  exact ⟨final,.seq (.set hInit trivial) (.seq hTrack (.set hRet trivial))⟩


private theorem goodBinaryCopyCall_initialized
    {lim : Limits} {P : Program} {d t pCopy x : ℕ} {a b : State}
    {args : List Expr} {ready : Set ℤ}
    (hCopy : P[pCopy]? = some copyBody)
    (h : Exec lim P d (.call pCopy args x) a b t)
    (hArgs : ∀ e ∈ args, OracleNativeExpressionReads a ready e)
    (hSource : oracleLightDenseSpan ready (frame (args.map (·.val a)) 0) (frame (args.map (·.val a)) 2)) :
    ∃ final, OracleNativeInitializedExec lim P d (.call pCopy args x) a b t ready final ∧
      oracleLightDenseSpan final (frame (args.map (·.val a)) 1) (frame (args.map (·.val a)) 2) := by
  cases h with | call hSafe hCode hDepth hRun =>
  rw [hCopy,Option.some.injEq] at hCode
  cases hCode
  obtain ⟨final,hTrack,hDst⟩ := oracleLightCopy_initialized hRun hSource
  exact ⟨final,.call hSafe hArgs hCopy hDepth hTrack,hDst⟩

/-- Swapping rows initializes temporary storage on its first copy, before
the third copy reads it. No prior scratch initialization is required. -/
theorem oracleLightGoodBinarySwap_initialized
    {lim : Limits} {P : Program} {d t pCopy : ℕ} {a b : State} {ready : Set ℤ}
    (hCopy : P[pCopy]? = some copyBody)
    (h : Exec lim P d (selectorGoodBinarySwapBody pCopy) a b t)
    (hLeft : oracleLightDenseSpan ready (a.loc 0) (a.loc 3))
    (hRight : oracleLightDenseSpan ready (a.loc 1) (a.loc 3)) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorGoodBinarySwapBody pCopy) a b t ready final := by
  unfold selectorGoodBinarySwapBody at h ⊢
  cases h with | seq hFirst hRest =>
  obtain ⟨r₁,hFirstTrack,hTmp⟩ := goodBinaryCopyCall_initialized hCopy hFirst
    (by simp [OracleNativeExpressionReads]) (by simpa [frame,Expr.val] using hLeft)
  cases hFirst with | call hSafe hCode hD hRun =>
  cases hRest with | seq hSecond hRest =>
  obtain ⟨r₂,hSecondTrack,_⟩ := goodBinaryCopyCall_initialized hCopy hSecond
    (by simp [OracleNativeExpressionReads]) (by
      simpa [frame,Expr.val,Function.update_of_ne] using
        (show oracleLightDenseSpan r₁ (a.loc 1) (a.loc 3) from fun i hi hj => hFirstTrack.keeps (hRight i hi hj)))
  cases hSecond with | call hSafe' hCode' hD' hRun' =>
  cases hRest with | seq hThird hDone =>
  obtain ⟨final,hThirdTrack,_⟩ := goodBinaryCopyCall_initialized hCopy hThird
    (by simp [OracleNativeExpressionReads]) (by
      have hTmp' : oracleLightDenseSpan r₁ (a.loc 2) (a.loc 3) := by simpa [frame,Expr.val] using hTmp
      simpa [frame,Expr.val,Function.update_of_ne] using
        (show oracleLightDenseSpan r₂ (a.loc 2) (a.loc 3) from fun i hi hj => hSecondTrack.keeps (hTmp' i hi hj)))
  cases hDone with | set hRet =>
  exact ⟨final,.seq hFirstTrack (.seq hSecondTrack (.seq hThirdTrack (.set hRet trivial)))⟩

theorem oracleLightGoodBinaryMaybeSwap_initialized
    {lim : Limits} {P : Program} {d t pSwap pCopy : ℕ} {a b : State} {ready : Set ℤ}
    (hSwap : P[pSwap]? = some (selectorGoodBinarySwapBody pCopy))
    (hCopy : P[pCopy]? = some copyBody)
    (h : Exec lim P d (selectorGoodBinaryMaybeSwapBody pSwap) a b t)
    (hLeft : oracleLightDenseSpan ready (a.loc 0) (a.loc 3))
    (hRight : oracleLightDenseSpan ready (a.loc 1) (a.loc 3)) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorGoodBinaryMaybeSwapBody pSwap) a b t ready final := by
  unfold selectorGoodBinaryMaybeSwapBody at h ⊢
  cases h with
  | iteTrue hs ht hSet =>
    cases hSet with | set hRet =>
    exact ⟨ready,.iteTrue hs ht ⟨trivial,trivial⟩ (.set hRet trivial)⟩
  | iteFalse hs hf hCall =>
    cases hCall with | call hArgs hCode hD hRun =>
    rw [hSwap,Option.some.injEq] at hCode
    cases hCode
    obtain ⟨final,hTrack⟩ := oracleLightGoodBinarySwap_initialized hCopy hRun
      (by simpa [frame,Expr.val] using hLeft) (by simpa [frame,Expr.val] using hRight)
    exact ⟨final,.iteFalse hs hf ⟨trivial,trivial⟩
      (.call hArgs (by simp [OracleNativeExpressionReads]) hSwap hD hTrack)⟩


private theorem goodBinaryRowSpan {ready : Set ℤ} {base n row : ℤ}
    (hMatrix : oracleLightDenseSpan ready base (n*n)) (hRow : 0 ≤ row) (hRowEnd : row < n) :
    oracleLightDenseSpan ready (base+row*n) n := by
  have hn : 0 ≤ n := by omega
  have hEnd := mul_le_mul_of_nonneg_right (show row+1 ≤ n by omega) hn
  rw [add_mul,one_mul] at hEnd
  intro i hi hj
  simpa [add_assoc] using hMatrix (row*n+i)
    (by have hp := mul_nonneg hRow hn; omega) (by omega)

/-- Each elimination iteration reads the current pivot-column cell and
conditionally adds the initialized pivot row to the initialized current row. -/
theorem oracleLightGoodBinaryEliminate_initialized
    {lim : Limits} {P : Program} {d t pAdd : ℕ} {a b : State} {ready : Set ℤ}
    (hAdd : P[pAdd]? = some selectorGoodBinaryRowAddBody)
    (h : Exec lim P d (selectorGoodBinaryEliminateBody pAdd) a b t)
    (hMatrix : oracleLightDenseSpan ready (a.loc 0) (a.loc 1*a.loc 1))
    (hPivot : 0 ≤ a.loc 2) (hPivotEnd : a.loc 2 < a.loc 1) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorGoodBinaryEliminateBody pAdd)
      a b t ready final := by
  unfold selectorGoodBinaryEliminateBody at h ⊢
  cases h with | seq hFor hDone =>
  cases hDone with | set hRet =>
  obtain ⟨final,hTrack⟩ := goodBinaryFor_initialized {4} (by decide) (by decide) hFor (ready := ready) (by
    intro work start stop live hLoc hi hj hKeep hRun
    have hAt (i : ℕ) (h3 : i ≠ 3) (h4 : i ≠ 4) := hLoc i h3 (by simpa using h4)
    have hLoc0 := hAt 0 (by decide) (by decide)
    have hLoc1 := hAt 1 (by decide) (by decide)
    have hLoc2 := hAt 2 (by decide) (by decide)
    have hTarget : oracleLightDenseSpan live (a.loc 0+start.loc 3*a.loc 1) (a.loc 1) :=
      fun j hj₀ hjEnd => hKeep (goodBinaryRowSpan hMatrix hi hj j hj₀ hjEnd)
    have hSrc : oracleLightDenseSpan live (a.loc 0+a.loc 2*a.loc 1) (a.loc 1) :=
      fun j hj₀ hjEnd => hKeep (goodBinaryRowSpan hMatrix hPivot hPivotEnd j hj₀ hjEnd)
    cases hRun with
    | iteTrue hSafe hEq hSkip =>
      cases hSkip
      exact ⟨live,.iteTrue hSafe hEq ⟨trivial,trivial⟩ .skip,rfl,fun _ _ _ => rfl⟩
    | iteFalse hSafe hNe hInner =>
      have hRead : OracleNativeConditionReads start live
        (M (v 0 +' v 3 *' v 1 +' v 2) =' k 1) := by
        refine ⟨⟨⟨⟨trivial,⟨trivial,trivial⟩⟩,trivial⟩,?_⟩,trivial⟩
        simpa [Expr.val,Op.eval,hLoc0,hLoc1,hLoc2] using hTarget _ hPivot hPivotEnd
      cases hInner with
      | iteFalse hCond hSkip hRun =>
        cases hRun
        exact ⟨live,.iteFalse hSafe hNe ⟨trivial,trivial⟩
          (.iteFalse hCond hSkip hRead .skip),rfl,fun _ _ _ => rfl⟩
      | iteTrue hCond hAddNow hCall =>
        cases hCall with | call hArgs hCode hDepth hRun =>
        rw [hAdd,Option.some.injEq] at hCode
        cases hCode
        obtain ⟨next,hAddTrack⟩ := oracleLightGoodBinaryRowAdd_initialized hRun
          (by simpa [frame,Expr.val,Op.eval,hLoc0,hLoc1,hLoc2] using hTarget)
          (by simpa [frame,Expr.val,Op.eval,hLoc0,hLoc1,hLoc2] using hSrc)
        refine ⟨next,.iteFalse hSafe hNe ⟨trivial,trivial⟩ (.iteTrue hCond hAddNow hRead
          (.call hArgs (by simp [OracleNativeExpressionReads]) hAdd hDepth hAddTrack)),
          by simp [Function.update_of_ne],?_⟩
        intro i _ h4
        simp [Function.update_of_ne (show i ≠ 4 by simpa using h4)])
  exact ⟨final,.seq hTrack (.set hRet trivial)⟩


private def goodBinaryPivotStep : Stmt :=
  .ite (v 4 =' v 2)
    (.ite (M (v 0 +' v 5 *' v 1) =' k 1) (.set 4 (v 5)) .skip) .skip

private theorem goodBinaryPivotLoop_bound
    {lim : Limits} {P : Program} {d t : ℕ} {s : Stmt} {a b : State} {rows : ℤ}
    (h : Exec lim P d s a b t)
    (hCode : s = .while (v 5 <' v 2) (goodBinaryPivotStep ;; .set 5 (v 5 +' k 1)))
    (hRows : a.loc 2 = rows) (hStart : 0 ≤ a.loc 5)
    (hBest : 0 ≤ a.loc 4 ∧ a.loc 4 ≤ rows) :
    0 ≤ b.loc 4 ∧ b.loc 4 ≤ rows := by
  induction h with
  | whileFalse hs hf =>
    cases hCode
    exact hBest
  | @whileTrue _ a _ _ _ _ _ _ hs ht hStep hTail _ ihTail =>
    cases hCode
    have hIndex : a.loc 5 < rows := by simpa [Cond.Holds,Expr.val,hRows] using ht
    cases hStep with | seq hBranch hNext =>
    unfold goodBinaryPivotStep at hBranch
    cases hBranch with
    | iteFalse hs hf hSkip =>
      cases hSkip
      cases hNext with | set hNext =>
      exact ihTail rfl (by simpa [Function.update_of_ne] using hRows)
        (by simp [Expr.val,Op.eval]; omega) (by simpa [Function.update_of_ne] using hBest)
    | iteTrue hs ht hInner =>
      cases hInner with
      | iteFalse hs hf hSkip =>
        cases hSkip
        cases hNext with | set hNext =>
        exact ihTail rfl (by simpa [Function.update_of_ne] using hRows)
          (by simp [Expr.val,Op.eval]; omega) (by simpa [Function.update_of_ne] using hBest)
      | iteTrue hs ht hSet =>
        cases hSet with | set hSet =>
        cases hNext with | set hNext =>
        exact ihTail rfl (by simpa [Function.update_of_ne] using hRows)
          (by simp [Expr.val,Op.eval,Function.update_of_ne]; omega)
          (by simpa [Expr.val,Function.update_of_ne] using And.intro hStart hIndex.le)
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

theorem oracleLightGoodBinaryPivot_bound
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State}
    (h : Exec lim P d selectorGoodBinaryPivotBody a b t) (hRows : 0 ≤ a.loc 2) :
    0 ≤ b.loc 0 ∧ b.loc 0 ≤ a.loc 2 := by
  unfold selectorGoodBinaryPivotBody Stmt.for at h
  cases h with | seq hInit hRest =>
  cases hInit with | set hInit =>
  cases hRest with | seq hFor hRet =>
  cases hFor with | seq hSet hLoop =>
  cases hSet with | set hSet =>
  cases hRet with | set hRet =>
  have hBound := goodBinaryPivotLoop_bound (rows := a.loc 2) hLoop rfl
    (by simp [Function.update_of_ne]) (by simp [Expr.val])
    (by simpa [Expr.val,Function.update_of_ne] using hRows)
  simpa [Expr.val] using hBound

theorem oracleLightGoodBinaryStage_initialized
    {lim : Limits} {P : Program} {d t pFind pMaybeSwap pSwap pCopy pEliminate pAdd : ℕ}
    {a b : State} {ready : Set ℤ}
    (hFind : P[pFind]? = some selectorGoodBinaryPivotBody)
    (hMaybeSwap : P[pMaybeSwap]? = some (selectorGoodBinaryMaybeSwapBody pSwap))
    (hSwap : P[pSwap]? = some (selectorGoodBinarySwapBody pCopy))
    (hCopy : P[pCopy]? = some copyBody)
    (hEliminate : P[pEliminate]? = some (selectorGoodBinaryEliminateBody pAdd))
    (hAdd : P[pAdd]? = some selectorGoodBinaryRowAddBody)
    (h : Exec lim P d (selectorGoodBinaryStageBody pFind pMaybeSwap pEliminate) a b t)
    (hMatrix : oracleLightDenseSpan ready (a.loc 0) (a.loc 1*a.loc 1))
    (hCurrent : 0 ≤ a.loc 3) (hCurrentEnd : a.loc 3 < a.loc 1) :
    ∃ final, OracleNativeInitializedExec lim P d
      (selectorGoodBinaryStageBody pFind pMaybeSwap pEliminate) a b t ready final := by
  unfold selectorGoodBinaryStageBody at h ⊢
  cases h with | seq hFirst hRest =>
  cases hFirst with | @call _ _ pivot _ _ _ _ _ hArgs hCode hDepth hRun =>
  rw [hFind,Option.some.injEq] at hCode
  cases hCode
  obtain ⟨r₁,hFindTrack⟩ := oracleLightGoodBinaryPivot_initialized hRun (ready := ready) (by
    intro i hi hj
    simp [frame,Expr.val,Op.eval] at hj ⊢
    have hRow := goodBinaryRowSpan hMatrix (row := a.loc 3+i) (by omega) (by omega)
      (a.loc 3) hCurrent hCurrentEnd
    simpa [add_mul,add_assoc,add_left_comm,add_comm] using hRow)
  have hPivot := oracleLightGoodBinaryPivot_bound hRun (by simp [frame,Expr.val,Op.eval]; omega)
  have hPivot' : 0 ≤ pivot.loc 0 ∧ pivot.loc 0 ≤ a.loc 1-a.loc 3 := by
    simpa [frame,Expr.val,Op.eval] using hPivot
  have hFirst := OracleNativeInitializedExec.call (x := 4) hArgs
    (by simp [OracleNativeExpressionReads]) hFind hDepth hFindTrack
  cases hRest with
  | iteTrue hSafe hEq hSet =>
    cases hSet with | set hRet =>
    exact ⟨r₁,.seq hFirst (.iteTrue hSafe hEq ⟨trivial,⟨trivial,trivial⟩⟩ (.set hRet trivial))⟩
  | iteFalse hSafe hNe hBody =>
    have hNe' : pivot.loc 0 ≠ a.loc 1-a.loc 3 := by
      simpa [Cond.Holds,Expr.val,Op.eval,Function.update_of_ne] using hNe
    have hOther : 0 ≤ a.loc 3+pivot.loc 0 := by omega
    have hOtherEnd : a.loc 3+pivot.loc 0 < a.loc 1 := by omega
    cases hBody with | seq hCall hRest =>
    cases hCall with | call hArgs' hCode' hDepth' hRun' =>
    rw [hMaybeSwap,Option.some.injEq] at hCode'
    cases hCode'
    obtain ⟨r₂,hSwapTrack⟩ := oracleLightGoodBinaryMaybeSwap_initialized hSwap hCopy hRun' (ready := r₁)
      (by simpa [frame,Expr.val,Op.eval,Function.update_of_ne] using
        (show oracleLightDenseSpan r₁ (a.loc 0+a.loc 3*a.loc 1) (a.loc 1) from
          fun i hi hj => hFindTrack.keeps (goodBinaryRowSpan hMatrix hCurrent hCurrentEnd i hi hj)))
      (by simpa [frame,Expr.val,Op.eval,Function.update_of_ne] using
        (show oracleLightDenseSpan r₁ (a.loc 0+(a.loc 3+pivot.loc 0)*a.loc 1) (a.loc 1) from
          fun i hi hj => hFindTrack.keeps (goodBinaryRowSpan hMatrix hOther hOtherEnd i hi hj)))
    cases hRest with | seq hCall hDone =>
    cases hCall with | call hArgs'' hCode'' hDepth'' hRun'' =>
    rw [hEliminate,Option.some.injEq] at hCode''
    cases hCode''
    obtain ⟨final,hEliminateTrack⟩ := oracleLightGoodBinaryEliminate_initialized hAdd hRun'' (ready := r₂)
      (by simpa [frame,Expr.val,Op.eval,Function.update_of_ne] using
        (show oracleLightDenseSpan r₂ (a.loc 0) (a.loc 1*a.loc 1) from
          fun i hi hj => hSwapTrack.keeps (hFindTrack.keeps (hMatrix i hi hj))))
      (by simpa [frame,Expr.val,Function.update_of_ne] using hCurrent)
      (by simpa [frame,Expr.val,Function.update_of_ne] using hCurrentEnd)
    cases hDone with | set hDone =>
    exact ⟨final,.seq hFirst (.iteFalse hSafe hNe ⟨trivial,⟨trivial,trivial⟩⟩ (.seq
      (.call hArgs' (by simp [OracleNativeExpressionReads]) hMaybeSwap hDepth' hSwapTrack)
      (.seq (.call hArgs'' (by simp [OracleNativeExpressionReads]) hEliminate hDepth'' hEliminateTrack)
        (.set hDone trivial))))⟩


/-- The actual determinant controller executes only initialized reads.
Its swap scratch needs no initial contents. -/
theorem oracleLightGoodBinaryDeterminant_initialized
    {lim : Limits} {P : Program} {d t pStage pFind pMaybeSwap pSwap pCopy pEliminate pAdd : ℕ}
    {a b : State} {ready : Set ℤ}
    (hStage : P[pStage]? = some (selectorGoodBinaryStageBody pFind pMaybeSwap pEliminate))
    (hFind : P[pFind]? = some selectorGoodBinaryPivotBody)
    (hMaybeSwap : P[pMaybeSwap]? = some (selectorGoodBinaryMaybeSwapBody pSwap))
    (hSwap : P[pSwap]? = some (selectorGoodBinarySwapBody pCopy))
    (hCopy : P[pCopy]? = some copyBody)
    (hEliminate : P[pEliminate]? = some (selectorGoodBinaryEliminateBody pAdd))
    (hAdd : P[pAdd]? = some selectorGoodBinaryRowAddBody)
    (h : Exec lim P d (selectorGoodBinaryDeterminantBody pStage) a b t)
    (hMatrix : oracleLightDenseSpan ready (a.loc 0) (a.loc 1*a.loc 1)) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorGoodBinaryDeterminantBody pStage)
      a b t ready final := by
  unfold selectorGoodBinaryDeterminantBody at h ⊢
  cases h with | seq hFirst hRest =>
  cases hFirst with | set hInit =>
  cases hRest with | seq hFor hDone =>
  cases hDone with | set hRet =>
  obtain ⟨final,hTrack⟩ := goodBinaryFor_initialized {3} (by decide) (by decide) hFor
    (ready := ready) (by
      intro work start stop live hLoc hi hj hKeep hRun
      cases hRun with
      | iteFalse hSafe hFail hSkip =>
        cases hSkip
        exact ⟨live,.iteFalse hSafe hFail ⟨trivial,trivial⟩ .skip,rfl,fun _ _ _ => rfl⟩
      | iteTrue hSafe hOn hCall =>
        cases hCall with | call hArgs hCode hDepth hRun =>
        rw [hStage,Option.some.injEq] at hCode
        cases hCode
        have hLoc0 : start.loc 0 = a.loc 0 := by
          simpa [Function.update_of_ne] using hLoc 0 (by decide) (by decide)
        have hLoc1 : start.loc 1 = a.loc 1 := by
          simpa [Function.update_of_ne] using hLoc 1 (by decide) (by decide)
        obtain ⟨next,hStageTrack⟩ := oracleLightGoodBinaryStage_initialized
          hFind hMaybeSwap hSwap hCopy hEliminate hAdd hRun (ready := live)
          (by simpa [Expr.val,frame,hLoc0,hLoc1] using
            (show oracleLightDenseSpan live (a.loc 0) (a.loc 1*a.loc 1) from
              fun i hi hj => hKeep (hMatrix i hi hj)))
          (by simpa [Expr.val,frame] using hi) (by simpa [Expr.val,frame,hLoc1,Function.update_of_ne] using hj)
        refine ⟨next,.iteTrue hSafe hOn ⟨trivial,trivial⟩
          (.call hArgs (by simp [OracleNativeExpressionReads]) hStage hDepth hStageTrack),
          by simp [Function.update_of_ne],?_⟩
        intro i _ h3
        simp [Function.update_of_ne (show i ≠ 3 by simpa using h3)])
  exact ⟨final,.seq (.set hInit trivial) (.seq hTrack (.set hRet trivial))⟩

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- A coefficient vector supported on the assigned prefix cannot express
a nontrivial column dependence. -/
def SelectorLocatorPrefixIndependent {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (ZMod 2)) (count : ℕ) : Prop :=
  ∀ w : Fin n → ZMod 2, (∀ j, count ≤ j.val → w j = 0) →
    (∀ i, ∑ j, A i j*w j = 0) → ∀ j, w j = 0

theorem selectorLocatorPrefixIndependent_swap {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (ZMod 2)) (a b : Fin n) (count : ℕ) :
    SelectorLocatorPrefixIndependent (A.submatrix (Equiv.swap a b) id) count ↔
      SelectorLocatorPrefixIndependent A count := by
  constructor
  · intro h w hs hz
    exact h w hs fun i => hz (Equiv.swap a b i)
  · intro h w hs hz
    apply h w hs
    intro i
    simpa using hz (Equiv.swap a b i)

private theorem selectorLocatorElimination_row {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (ZMod 2)) (p i : Fin n) (seen : ℕ)
    (w : Fin n → ZMod 2) :
    (∑ j, selectorGoodBinaryEliminatePrefix A p seen i j*w j) =
      if i.val < seen ∧ i ≠ p ∧ A i p = 1
      then (∑ j, A i j*w j)+(∑ j, A p j*w j)
      else ∑ j, A i j*w j := by
  split <;> rename_i h <;>
    simp [selectorGoodBinaryEliminatePrefix,h,add_mul,Finset.sum_add_distrib]

theorem selectorLocatorPrefixIndependent_eliminate {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (ZMod 2)) (p : Fin n) (seen count : ℕ) :
    SelectorLocatorPrefixIndependent (selectorGoodBinaryEliminatePrefix A p seen) count ↔
      SelectorLocatorPrefixIndependent A count := by
  constructor
  · intro h w hs hz
    apply h w hs
    intro i
    rw [selectorLocatorElimination_row,hz i,hz p]
    simp
  · intro h w hs hz
    apply h w hs
    have hp := hz p
    rw [selectorLocatorElimination_row] at hp
    simp at hp
    intro i
    have hi := hz i
    rw [selectorLocatorElimination_row,hp,add_zero] at hi
    simpa using hi

theorem selectorLocatorPrefixIndependent_of_reduced {n count : ℕ}
    (A : Matrix (Fin n) (Fin n) (ZMod 2))
    (h : SelectorGoodBinaryReduced A count) :
    SelectorLocatorPrefixIndependent A count := by
  classical
  intro w hw hker i
  by_cases hi : i.val < count
  · have hsum := hker i
    have heq : (∑ j, A i j*w j) = A i i*w i := by
      apply Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)
      by_cases hj' : j.val < count
      · rw [h j hj' i, if_neg hj.symm]
        simp
      · simp [hw j (by omega)]
    rw [heq,h i hi i,if_pos rfl,one_mul] at hsum
    exact hsum
  · exact hw i (by omega)

theorem selectorLocatorPrefixIndependent_missing {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (ZMod 2)) (p : Fin n)
    (h : SelectorGoodBinaryReduced A p.val)
    (hMissing : ∀ i : Fin n, p.val ≤ i.val → A i p = 0) :
    ¬ SelectorLocatorPrefixIndependent A (p.val+1) := by
  classical
  intro hInd
  let w : Fin n → ZMod 2 := fun j =>
    (if j = p then 1 else 0) + (if j < p then -A j p else 0)
  have hSupport : ∀ j : Fin n, p.val+1 ≤ j.val → w j = 0 := by
    intro j hj
    have hNe : j ≠ p := by intro hh; subst j; omega
    have hGe : ¬ j < p := by change ¬ j.val < p.val; omega
    simp [w,hNe,hGe]
  have hKer : ∀ i : Fin n, ∑ j, A i j*w j = 0 := by
    intro i
    simp only [w,mul_add,Finset.sum_add_distrib]
    have hPivot : (∑ j, A i j*(if j = p then 1 else 0)) = A i p := by
      simp
    rw [hPivot]
    by_cases hi : i < p
    · have hSum : (∑ j, A i j*(if j < p then -A j p else 0)) = -A i p := by
        rw [Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)]
        · simp [hi,h i hi i]
        · by_cases hj' : j < p
          · simp [hj',h j hj' i,hj.symm]
          · simp [hj']
      rw [hSum,add_neg_cancel]
    · rw [hMissing i (le_of_not_gt hi),zero_add]
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : j < p
      · have hNe : i ≠ j := by intro he; subst i; exact hi hj
        simp [hj,h j hj i,hNe]
      · simp [hj]
  have hz := hInd w hSupport hKer p
  simp [w] at hz

open APSP.PriceCertificate in
/-- The executable prefix test checks exactly the assigned-column list used
by the conditional expectation score. The unassigned suffix is unrestricted. -/
theorem selectorLocatorPrefixIndependent_list {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (ZMod 2)) (cols : List (Fin n → ZMod 2))
    (hCount : cols.length ≤ n)
    (hCols : ∀ (j : Fin cols.length) i, A i (Fin.castLE hCount j) = cols.get j i) :
    SelectorLocatorPrefixIndependent A cols.length ↔ binaryIndependent cols = true := by
  classical
  rw [binaryIndependent_correct,Fintype.linearIndependent_iff]
  let emb : Fin cols.length ↪ Fin n := ⟨Fin.castLE hCount,fun a b h => Fin.ext (congrArg (fun x : Fin n => x.val) h)⟩
  have hSum (w : Fin n → ZMod 2) (hw : ∀ j, cols.length ≤ j.val → w j = 0) (i : Fin n) :
      (∑ j, A i j*w j) = ∑ j : Fin cols.length, w (emb j)*cols.get j i := by
    let t := Finset.univ.map emb
    calc
      _ = ∑ j ∈ t, A i j*w j := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j _ hj
        have hGe : cols.length ≤ j.val := by
          apply Nat.le_of_not_gt
          intro hl
          apply hj
          exact Finset.mem_map.mpr ⟨⟨j.val,hl⟩,Finset.mem_univ _,Fin.ext rfl⟩
        simp [hw j hGe]
      _ = _ := by
        rw [Finset.sum_map]
        apply Finset.sum_congr rfl
        intro j _
        rw [show A i (emb j) = cols.get j i from hCols j i,mul_comm]
  constructor
  · intro h w hz j
    let ext : Fin n → ZMod 2 := fun i => if hi : i.val < cols.length then w ⟨i.val,hi⟩ else 0
    have hZero : ∀ i, cols.length ≤ i.val → ext i = 0 := by
      intro i hi
      simp [ext,not_lt_of_ge hi]
    have hExt (i : Fin cols.length) : ext (emb i) = w i := by
      have hVal : (emb i).val < cols.length := i.isLt
      rw [show ext (emb i) = w ⟨(emb i).val,hVal⟩ by exact dif_pos hVal]
      rfl
    have hKer : ∀ i, ∑ j, A i j*ext j = 0 := by
      intro i
      rw [hSum ext hZero i]
      have hz' := congrFun hz i
      simpa [hExt,Finset.sum_apply] using hz'
    rw [← hExt j]
    exact h ext hZero hKer (emb j)
  · intro h w hw hz j
    by_cases hj : j.val < cols.length
    · let j' : Fin cols.length := ⟨j.val,hj⟩
      have hh : ∑ j : Fin cols.length, w (emb j) • cols.get j = 0 := by
        funext i
        simpa [Finset.sum_apply] using (hSum w hw i).symm.trans (hz i)
      exact h _ hh j'
    · exact hw j (by omega)

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

theorem selectorLocatorPrefixIndependent_mono {n a b : ℕ}
    {A : Matrix (Fin n) (Fin n) (ZMod 2)}
    (h : SelectorLocatorPrefixIndependent A b) (hab : a ≤ b) :
    SelectorLocatorPrefixIndependent A a :=
  fun w hs hz => h w (fun j hj => hs j (hab.trans hj)) hz

/-- Test independence of the first count loaded columns.
ABI [matrix base, square dimension, swap scratch, assigned column count]. -/
def selectorLocatorPrefixRankBody (pStage : ℕ) : Stmt :=
  .set 4 (k 1) ;;
  .for 5 (v 3)
    (.ite (v 4 =' k 1) (.call pStage [v 0,v 1,v 2,v 5] 4) .skip) ;;
  .set 0 (v 4)

def selectorLocatorPrefixRankTime (n count : ℕ) :=
  count*(selectorGoodBinaryStageTime n+50)+35

set_option maxHeartbeats 1700000 in
theorem selectorLocatorPrefixRank_meets
    {lim : Limits} {P : Program} {d entry pStage pFind pChooseSwap pSwap pCopy pEliminate pAdd
      base scratch n count : ℕ} {μ : ℕ → ℤ}
    (A : Matrix (Fin n) (Fin n) (ZMod 2))
    (he : P[entry]? = some (selectorLocatorPrefixRankBody pStage))
    (hStage : P[pStage]? = some (selectorGoodBinaryStageBody pFind pChooseSwap pEliminate))
    (hFind : P[pFind]? = some selectorGoodBinaryPivotBody)
    (hChooseSwap : P[pChooseSwap]? = some (selectorGoodBinaryMaybeSwapBody pSwap))
    (hSwap : P[pSwap]? = some (selectorGoodBinarySwapBody pCopy))
    (hCopy : P[pCopy]? = some copyBody)
    (hEliminate : P[pEliminate]? = some (selectorGoodBinaryEliminateBody pAdd))
    (hAdd : P[pAdd]? = some selectorGoodBinaryRowAddBody)
    (hCount : count ≤ n) (hDepth : d+3 < lim.depth) (hRoom : base+n*n+n ≤ lim.space)
    (hScratch : scratch+n ≤ lim.space) (hApart : Apart base (n*n) scratch n)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hLoad : SelectorGoodBinaryMatrixLoaded μ base A) :
    Meets lim P entry d [base,n,scratch,count] μ (selectorLocatorPrefixRankTime n count) (fun ret out =>
      ret = (if SelectorLocatorPrefixIndependent A count then 1 else 0) ∧
      ∀ z, Outside base (n*n) z → Outside scratch n z → out z = μ z) := by
  classical
  let state (j : ℕ) (ok : ℤ) (mem : ℕ → ℤ) := State.mk (frame [base,n,scratch,count,ok,j]) mem
  let survivor (j : ℕ) (mem : ℕ → ℤ) := ∃ B : Matrix (Fin n) (Fin n) (ZMod 2),
    SelectorGoodBinaryMatrixLoaded mem base B ∧ (∀ c, SelectorLocatorPrefixIndependent B c ↔ SelectorLocatorPrefixIndependent A c) ∧ SelectorGoodBinaryReduced B j
  let frameMem (mem : ℕ → ℤ) := ∀ z, Outside base (n*n) z → Outside scratch n z → mem z = μ z
  let inv (j : ℕ) (σ : State) := ∃ ok mem, σ = state j ok mem ∧ frameMem mem ∧
    ((ok = 0 ∧ ¬ SelectorLocatorPrefixIndependent A count) ∨ (ok = 1 ∧ survivor j mem))
  have hb : (base : ℤ) ≤ lim.word := by omega
  have hn : (n : ℤ) ≤ lim.word := by omega
  have hs : (scratch : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorLocatorPrefixRankBody selectorLocatorPrefixRankTime
  have hc : (count : ℤ) ≤ lim.word := by omega
  light_set (1 : ℤ)
  refine Ends.next (count*(selectorGoodBinaryStageTime n+50)+15)
    (Ends.for inv count (selectorGoodBinaryStageTime n+40) ?_ ?_ ?_ ?_ hc ?_) ?_
  · refine ⟨1,μ,?_,fun _ _ _ => rfl,Or.inr ⟨rfl,A,hLoad,(fun _ => Iff.rfl),by simp [SelectorGoodBinaryReduced]⟩⟩
    rw [update_frame_setLocal]
    rfl
  · rintro j σ hj _ ⟨ok,mem,rfl,hFrame,hState⟩
    have hfit : |ok| ≤ lim.word := hState.elim (fun h => h.1.symm ▸ by simp; omega)
      (fun h => h.1.symm ▸ by simp; omega)
    have hLow := abs_le.mp hfit
    refine Ends.iteLast ?_ ?_ (by light_side [state]) (by light_time)
    · intro hOn
      have hOk : ok = 1 := by simpa [state,Cond.Holds,Expr.val,frame] using hOn
      subst ok
      have hSurvive : survivor j mem := hState.elim (fun h => by omega) (·.2)
      obtain ⟨B,hB,hDet,hRed⟩ := hSurvive
      let p : Fin n := ⟨j,lt_of_lt_of_le hj hCount⟩
      have hCall := selectorGoodBinaryStage_structural_meets (d := d+1) B p hStage hFind hChooseSwap hSwap hCopy
        hEliminate hAdd (by omega) hRoom hScratch hApart hSpace hOne hB hRed
      refine Ends.callTo hCall ?_ (by light_side [state,p]) (by omega) (by light_time)
      intro ret out hPost
      rcases hPost with ⟨rfl,_,rfl,hMissing⟩ | ⟨rfl,C,hC,_,hCRed,hCFrame,q,rfl⟩
      · refine ⟨by rfl,0,out,?_,hFrame,Or.inl ⟨rfl,fun hGood => selectorLocatorPrefixIndependent_missing B p hRed hMissing
            (selectorLocatorPrefixIndependent_mono ((hDet count).mpr hGood) (by show j+1 ≤ count; omega))⟩⟩
        simp [state,setLocal,update_frame_setLocal,Nat.cast_succ]
      · refine ⟨by rfl,1,out,?_,fun z h1 h2 => (hCFrame z h1 h2).trans (hFrame z h1 h2),
          Or.inr ⟨rfl,_,hC,fun c => (selectorLocatorPrefixIndependent_eliminate _ _ _ _).trans
            ((selectorLocatorPrefixIndependent_swap B p q c).trans (hDet c)),hCRed⟩⟩
        simp [state,setLocal,update_frame_setLocal,Nat.cast_succ]
    · intro hOff
      have hNot : ok ≠ 1 := by simpa [state,Cond.Holds,Expr.val,frame] using hOff
      obtain ⟨rfl,hDet⟩ := hState.elim id (fun h => (hNot h.1).elim)
      refine Ends.skip ⟨by rfl,0,mem,?_,hFrame,Or.inl ⟨rfl,hDet⟩⟩
      simp [state,setLocal,update_frame_setLocal,Nat.cast_succ]
  · rintro _ _ ⟨ok,mem,rfl,hFrame,hState⟩
    have hVal : ok = if SelectorLocatorPrefixIndependent A count then 1 else 0 := by
      rcases hState with ⟨rfl,hZero⟩ | ⟨rfl,B,_,hDet,hRed⟩
      · simp [hZero]
      · exact (if_pos ((hDet count).mp (selectorLocatorPrefixIndependent_of_reduced B hRed))).symm
    have hfit : |ok| ≤ lim.word := by rw [hVal]; split <;> simp <;> omega
    have hLow := abs_le.mp hfit
    exact Ends.setTo ok ⟨hVal,hFrame⟩ (by light_side [state]) (by light_time)
  · rintro _ _ _ _ ⟨ok,mem,rfl,_,_⟩
    light_side [state]
  · light_time
  · light_time


end

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Compare two equally long little-endian nonnegative score vectors.
The last differing limb is the most significant difference. -/
def selectorLocatorScoreCompareBody : Stmt :=
  .for 4 (v 2)
    (.ite (M (v 0 +' v 4) <' M (v 1 +' v 4)) (.set 3 (k 0 -' k 1))
      (.ite (M (v 1 +' v 4) <' M (v 0 +' v 4)) (.set 3 (k 1)) .skip)) ;;
  .set 0 (v 3)

def selectorLocatorScoreCompareTime (limbs : ℕ) : ℕ := 52*limbs+20

def selectorLocatorScorePrefix (radix : ℕ) (digits : ℕ → ℕ) (len : ℕ) : ℕ :=
  ∑ j ∈ Finset.range len, digits j*radix^j

def selectorLocatorScoreComparison (a b : ℕ) : ℤ :=
  if a < b then -1 else if b < a then 1 else 0

theorem selectorLocatorScorePrefix_lt (radix : ℕ) (digits : ℕ → ℕ) (len : ℕ)
    (hDigits : ∀ i < len, digits i < radix) :
    selectorLocatorScorePrefix radix digits len < radix^len := by
  induction len with
  | zero => simp [selectorLocatorScorePrefix]
  | succ i ih =>
    have hPre := ih (fun j hj => hDigits j (Nat.lt_succ_of_lt hj))
    have hDigit := Nat.mul_le_mul_right (radix^i) (hDigits i (by omega))
    rw [Nat.succ_mul] at hDigit
    unfold selectorLocatorScorePrefix at hPre ⊢
    rw [Finset.sum_range_succ,pow_succ,Nat.mul_comm (radix^i) radix]
    omega

private theorem scoreCompare_step (radix : ℕ) (a b : ℕ → ℕ) (j : ℕ)
    (ha : ∀ i < j, a i < radix) (hb : ∀ i < j, b i < radix) :
    selectorLocatorScoreComparison (selectorLocatorScorePrefix radix a (j+1))
      (selectorLocatorScorePrefix radix b (j+1)) =
      if a j < b j then -1 else if b j < a j then 1 else
        selectorLocatorScoreComparison (selectorLocatorScorePrefix radix a j) (selectorLocatorScorePrefix radix b j) := by
  have ha' := selectorLocatorScorePrefix_lt radix a j ha
  have hb' := selectorLocatorScorePrefix_lt radix b j hb
  have step (c : ℕ → ℕ) :
      selectorLocatorScorePrefix radix c (j+1) = selectorLocatorScorePrefix radix c j+c j*radix^j :=
    Finset.sum_range_succ _ _
  rw [step a,step b]
  unfold selectorLocatorScoreComparison
  by_cases hab : a j < b j
  · have hMul := Nat.mul_le_mul_right (radix^j) hab
    rw [Nat.succ_mul] at hMul
    simp [hab,show selectorLocatorScorePrefix radix a j+a j*radix^j <
      selectorLocatorScorePrefix radix b j+b j*radix^j by omega]
  · by_cases hba : b j < a j
    · have hMul := Nat.mul_le_mul_right (radix^j) hba
      rw [Nat.succ_mul] at hMul
      have hlt : selectorLocatorScorePrefix radix b j+b j*radix^j <
          selectorLocatorScorePrefix radix a j+a j*radix^j := by omega
      simp [hab,hba,hlt,not_lt_of_ge hlt.le]
    · have hEq : a j = b j := by omega
      simp [hEq]

set_option maxHeartbeats 1600000 in
theorem selectorLocatorScoreCompare_meets
    {lim : Limits} {P : Program} {d entry left right len radix : ℕ} {μ : ℕ → ℤ}
    (a b : ℕ → ℕ) (he : P[entry]? = some selectorLocatorScoreCompareBody)
    (hLeft : left+len ≤ lim.space) (hRight : right+len ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hRadix : (radix : ℤ) ≤ lim.word)
    (hA : ∀ i < len, a i < radix ∧ μ (left+i) = (a i : ℤ))
    (hB : ∀ i < len, b i < radix ∧ μ (right+i) = (b i : ℤ)) :
    Meets lim P entry d [left,right,len] μ (selectorLocatorScoreCompareTime len) (fun ret out =>
      ret = selectorLocatorScoreComparison (selectorLocatorScorePrefix radix a len)
        (selectorLocatorScorePrefix radix b len) ∧ out = μ) := by
  let cmp (j : ℕ) := selectorLocatorScoreComparison (selectorLocatorScorePrefix radix a j)
    (selectorLocatorScorePrefix radix b j)
  let state (j : ℕ) := State.mk (frame [left,right,len,cmp j,j]) μ
  let inv (j : ℕ) (σ : State) := σ = state j
  have hCmp (j : ℕ) : |cmp j| ≤ lim.word := by
    dsimp [cmp,selectorLocatorScoreComparison]
    split <;> (try split) <;> simp <;> omega
  have hLen : (len : ℤ) ≤ lim.word := by omega
  have hL : (left : ℤ) ≤ lim.word := by omega
  have hR : (right : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorLocatorScoreCompareBody selectorLocatorScoreCompareTime
  refine Ends.next (52*len+10) (Ends.for inv len 42 ?_ ?_ ?_ ?_ hLen ?_) ?_
  · change (⟨Function.update (frame [↑left,↑right,↑len]) 4 0,μ⟩ : State) = state 0
    congr 1
    funext i
    have hh := frame_append_zeros [↑left,↑right,↑len] 2
    rw [Function.update_apply]
    by_cases hi : i = 4
    · subst i
      rfl
    · simpa [state,hi,cmp,selectorLocatorScoreComparison,selectorLocatorScorePrefix] using congrFun hh.symm i
  · rintro j _ hj _ rfl
    obtain ⟨ha,haRead⟩ := hA j hj
    obtain ⟨hb,hbRead⟩ := hB j hj
    have haW : (a j : ℤ) ≤ lim.word := by omega
    have hbW : (b j : ℤ) ≤ lim.word := by omega
    have hAddr (p : ℕ) : ((p : ℤ)+j).toNat = p+j := by omega
    have hStep := scoreCompare_step radix a b j (fun i hi => (hA i (hi.trans hj)).1)
      (fun i hi => (hB i (hi.trans hj)).1)
    change cmp (j+1) = _ at hStep
    refine Ends.iteLast ?_ ?_ (by light_side [state,hAddr,haRead,hbRead]) (by light_time)
    · intro h
      have hab : a j < b j := by simpa [Cond.Holds,Expr.val,Op.eval,frame,state,hAddr,haRead,hbRead] using h
      have hNew : cmp (j+1) = -1 := by simp [hStep,hab]
      refine Ends.setTo (-1) ⟨by rfl,?_⟩ (by light_side [state]) (by light_time)
      simp [inv,state,setLocal,update_frame_setLocal,Nat.cast_succ,hNew]
    · intro h
      have hab : ¬ a j < b j := by simpa [Cond.Holds,Expr.val,Op.eval,frame,state,hAddr,haRead,hbRead] using h
      refine Ends.iteLast ?_ ?_ (by light_side [state,hAddr,haRead,hbRead]) (by light_time)
      · intro h'
        have hba : b j < a j := by simpa [Cond.Holds,Expr.val,Op.eval,frame,state,hAddr,haRead,hbRead] using h'
        have hNew : cmp (j+1) = 1 := by simp [hStep,hab,hba]
        refine Ends.setTo 1 ⟨by rfl,?_⟩ (by light_side [state]) (by light_time)
        simp [inv,state,setLocal,update_frame_setLocal,Nat.cast_succ,hNew]
      · intro h'
        have hba : ¬ b j < a j := by simpa [Cond.Holds,Expr.val,Op.eval,frame,state,hAddr,haRead,hbRead] using h'
        have hNew : cmp (j+1) = cmp j := by simp [hStep,hab,hba,cmp]
        apply Ends.skip
        exact ⟨by rfl,by simp [inv,state,setLocal,update_frame_setLocal,Nat.cast_succ,hNew]⟩
  · rintro _ _ rfl
    have hw := abs_le.mp (hCmp len)
    exact Ends.setTo (cmp len) ⟨rfl,rfl⟩ (by light_side [state]) (by light_time)
  · rintro _ _ _ _ rfl
    light_side [state]
  · light_time
  · light_time

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open scoped BigOperators
open Light.Filter2







end APSPResearch

end
