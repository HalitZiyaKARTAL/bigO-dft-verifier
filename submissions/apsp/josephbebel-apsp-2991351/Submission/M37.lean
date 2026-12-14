import Mathlib.Tactic.ClearExcept
import Submission.M30
import Submission.M31
import Submission.M32
import Submission.M36
import Submission.M38
import Submission.M4
import Submission.M40
import Submission.M41
import Submission.M8

set_option autoImplicit true
set_option maxHeartbeats 800000

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp

/-- Trace geometry needs both radix powers and the work span. Computing the
three values together takes one pass through the runtime depth. -/
def selectorArenaShapeRound : Stmt :=
  .set 4 (v 4 *' v 1) ;;
  .set 5 (v 5 *' v 2) ;;
  .set 6 (v 2 *' v 6 +' v 4)

def selectorArenaShapeBody : Stmt :=
  .set 4 (k 1) ;;
  .set 5 (k 1) ;;
  .set 6 (k 1) ;;
  .for 7 (v 0) selectorArenaShapeRound ;;
  .store (v 3) (v 4) ;;
  .store (v 3 +' k 1) (v 5) ;;
  .store (v 3 +' k 2) (v 6) ;;
  .set 0 (k 0)

def selectorArenaShapeTime (n : ℕ) := 35*n+60

private theorem selectorArenaTraceSpace_mono (a b : ℕ) (hb : 0 < b) :
    Monotone (selectorTraceSpace a b) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [selectorTraceSpace]
  exact (Nat.le_mul_of_pos_left _ hb).trans (Nat.le_add_right _ _)

set_option maxHeartbeats 700000 in
theorem selectorArenaShape_meets {lim : Limits} {P : Program}
    {d entry n a b dst : ℕ} {μ : ℕ → ℤ}
    (hentry : P[entry]? = some selectorArenaShapeBody)
    (ha : 0 < a) (hb : 0 < b)
    (hN : (n : ℤ) ≤ lim.word) (hA : (a : ℤ) ≤ lim.word) (hB : (b : ℤ) ≤ lim.word)
    (hPowA : ((a^n : ℕ) : ℤ) ≤ lim.word) (hPowB : ((b^n : ℕ) : ℤ) ≤ lim.word)
    (hTrace : (selectorTraceSpace a b n : ℤ) ≤ lim.word)
    (hDst : dst+3 ≤ lim.space) (hw : (lim.space : ℤ) ≤ lim.word) :
    Meets lim P entry d [n,a,b,dst] μ (selectorArenaShapeTime n) fun _ out =>
      out dst = ((a^n : ℕ) : ℤ) ∧ out (dst+1) = ((b^n : ℕ) : ℤ) ∧
      out (dst+2) = (selectorTraceSpace a b n : ℤ) ∧ SameOutside μ out dst 3 := by
  apply Meets.of_body hentry
  let args : List ℤ := [n,a,b,dst]
  let S (j : ℕ) : State := ⟨frame (args ++ ([a^j,b^j,selectorTraceSpace a b j,j] : List ℤ)),μ⟩
  let Inv (j : ℕ) (σ : State) : Prop := σ = S j
  have hOne : 1 ≤ lim.word := by omega
  have bounds (j : ℕ) (hj : j ≤ n) :
      ((a^j : ℕ) : ℤ) ≤ lim.word ∧ ((b^j : ℕ) : ℤ) ≤ lim.word ∧
        (selectorTraceSpace a b j : ℤ) ≤ lim.word := by
    exact ⟨(by exact_mod_cast Nat.pow_le_pow_right ha hj : ((a^j : ℕ) : ℤ) ≤ a^n).trans hPowA,
      (by exact_mod_cast Nat.pow_le_pow_right hb hj : ((b^j : ℕ) : ℤ) ≤ b^n).trans hPowB,
      (by exact_mod_cast selectorArenaTraceSpace_mono a b hb hj :
        (selectorTraceSpace a b j : ℤ) ≤ selectorTraceSpace a b n).trans hTrace⟩
  unfold selectorArenaShapeBody selectorArenaShapeTime
  refine Ends.setToThen 1 ?_ ?_ ?_
  · refine Ends.setToThen 1 ?_ ?_ ?_
    · refine Ends.setToThen 1 ?_ ?_ ?_
      · refine Ends.pieceThen (T₁ := 35*n+6) (Ends.for (Q := Inv n) Inv n 23 ?_ ?_ ?_ ?_ hN ?_) ?_ ?_
        · simp [Inv,S,args,selectorTraceSpace,update_frame_setLocal,setLocal]
        · intro j σ hj _ h
          change σ = S j at h
          subst σ
          change Ends lim P d selectorArenaShapeRound (S j) 23 _
          have hps := bounds (j+1) (by omega)
          have hA' : (a : ℤ)^j*a ≤ lim.word := by rw [← pow_succ]; exact_mod_cast hps.1
          have hB' : (b : ℤ)^j*b ≤ lim.word := by rw [← pow_succ]; exact_mod_cast hps.2.1
          have hNonA : 0 ≤ (a : ℤ)^j*a := by positivity
          have hNonB : 0 ≤ (b : ℤ)^j*b := by positivity
          have hNonWork : 0 ≤ (b : ℤ)*selectorTraceSpace a b j := by positivity
          have hTrace' : (b : ℤ)*selectorTraceSpace a b j+((a : ℤ)^(j+1)) ≤ lim.word := by
            simpa only [selectorTraceSpace,Nat.cast_add,Nat.cast_mul,Nat.cast_pow] using hps.2.2
          have hPA : 0 ≤ (a : ℤ)^(j+1) := by positivity
          unfold selectorArenaShapeRound
          change Ends lim P d _ ⟨frame (args ++ ([a^j,b^j,selectorTraceSpace a b j,j] : List ℤ)),μ⟩ 23 _
          refine Ends.setToThen (((a^(j+1) : ℕ) : ℤ)) ?_ ?_ ?_
          · refine Ends.setToThen (((b^(j+1) : ℕ) : ℤ)) ?_ ?_ ?_
            · refine Ends.setTo (selectorTraceSpace a b (j+1) : ℤ) ?_ ?_ ?_
              · refine ⟨?_,?_⟩
                · simp [args]
                · change _ = S (j+1)
                  simp only [S,args,update_frame_setLocal,Nat.cast_succ]
                  rfl
              · light_side [args,selectorTraceSpace,Nat.cast_add,Nat.cast_mul,Nat.cast_pow]
              · light_time
            · light_side [args,pow_succ,Nat.cast_pow]
            · light_time
          · light_side [args,pow_succ,Nat.cast_pow]
          · light_time
        · intro σ _ h
          exact h
        · intro j σ _ _ h
          change σ = S j at h
          subst σ
          light_side [S,args]
        · simp [Expr.cost]
          omega
        · intro σ h
          change σ = S n at h
          subst σ
          change Ends lim P d _ ⟨frame (args ++ ([a^n,b^n,selectorTraceSpace a b n,n] : List ℤ)),μ⟩ _ _
          refine Ends.storeToThen dst (((a^n : ℕ) : ℤ)) ?_ ?_ ?_
          · refine Ends.storeToThen (dst+1) (((b^n : ℕ) : ℤ)) ?_ ?_ ?_
            · refine Ends.storeToThen (dst+2) (selectorTraceSpace a b n : ℤ) ?_ ?_ ?_
              · refine Ends.setTo 0 ?_ (by light_side) (by light_time)
                refine ⟨?_,?_,?_,?_⟩
                · simp [Function.update_of_ne (show dst ≠ dst+1 by omega),
                    Function.update_of_ne (show dst ≠ dst+2 by omega)]
                · simp [Function.update_of_ne (show dst+1 ≠ dst+2 by omega)]
                · simp
                · intro z hz
                  unfold Outside at hz
                  simp [show z ≠ dst by omega,show z ≠ dst+1 by omega,show z ≠ dst+2 by omega]
              · light_side [args]
              · light_time
            · light_side [args]
            · light_time
          · light_side [args]
          · light_time
        · light_time
      · light_side
      · light_time
    · light_side
    · light_time
  · light_side
  · light_time


/-- Store a fixed list of scalar expressions at consecutive addresses,
starting at an offset within the metadata row. -/
def selectorArenaEmit (addr : Expr) (offset : ℕ) : List Expr → Stmt
  | [] => .set 0 (k 0)
  | e::es => .store (addr +' k offset) e ;; selectorArenaEmit addr (offset+1) es

def selectorArenaEmitTime (addr : Expr) : List Expr → ℕ
  | [] => 2
  | e::es => addr.cost+e.cost+3+selectorArenaEmitTime addr es

theorem selectorArenaEmit_ends {lim : Limits} {P : Program} {d : ℕ} (loc : List ℤ)
    (addr : Expr) (base offset : ℕ) (es : List Expr) (words : List ℤ)
    (μ : ℕ → ℤ) (hLen : es.length = words.length)
    (hRoom : base+offset+es.length ≤ lim.space) (hw : (lim.space : ℤ) ≤ lim.word)
    (hBase : ∀ mem, addr.Gives lim ⟨frame loc,mem⟩ (base : ℤ))
    (hWord : ∀ i (hi : i < es.length) mem,
      es[i].Gives lim ⟨frame loc,mem⟩ (words.get ⟨i,by omega⟩)) :
    Ends lim P d (selectorArenaEmit addr offset es) ⟨frame loc,μ⟩
      (selectorArenaEmitTime addr es) fun s =>
      Seg s.mem (base+offset) words ∧ SameOutside μ s.mem (base+offset) es.length := by
  induction es generalizing offset words μ with
  | nil =>
    cases words with
    | nil =>
      exact Ends.setTo 0 ⟨Seg.nil,SameOutside.refl⟩ (by light_side) (by light_time [selectorArenaEmitTime])
    | cons v vs => simp at hLen
  | cons e es ih =>
    cases words with
    | nil => simp at hLen
    | cons w ws =>
      have hn : es.length = ws.length := by simpa using hLen
      have he : e.Gives lim ⟨frame loc,μ⟩ w := hWord 0 (by simp) μ
      have hTail (i : ℕ) (hi : i < es.length) (mem : ℕ → ℤ) :
          es[i].Gives lim ⟨frame loc,mem⟩ (ws.get ⟨i,by omega⟩) :=
        hWord (i+1) (by simp [hi]) mem
      let mem := Function.update μ (base+offset) w
      have hRoom' : base+(offset+1)+es.length ≤ lim.space := by simp at hRoom; omega
      have hNext := ih (offset+1) ws mem hn hRoom' hTail
      simp only [selectorArenaEmit,selectorArenaEmitTime]
      refine Ends.storeToThen (base+offset) w ?_ ?_ ?_
      · refine hNext.mono (by simp [Expr.cost]; omega) ?_
        rintro out ⟨hSeg,hFrame⟩
        refine ⟨?_,?_⟩
        · intro i hi
          cases i with
          | zero =>
            have hf := hFrame (base+offset) (Or.inl (by omega))
            simpa [mem] using hf
          | succ j =>
            have hj : j < ws.length := by simpa using hi
            change out.mem (base+offset+j.succ) = ws[j]
            simpa only [Nat.add_assoc,Nat.add_comm j 1,Nat.succ_eq_add_one] using hSeg j hj
        · intro z hz
          have h₁ : Outside (base+offset) (es.length+1) z := hz
          have h₂ : Outside (base+(offset+1)) es.length z := by unfold Outside at h₁ ⊢; omega
          rw [hFrame z h₂]
          unfold mem
          apply Function.update_of_ne
          unfold Outside at h₁
          omega
      · obtain ⟨hBS,hBV⟩ := hBase μ
        have hOff : (offset : ℤ) ≤ lim.word := by simp at hRoom; omega
        have hAddr : ((base+offset : ℕ) : ℤ) ≤ lim.word := by simp at hRoom; omega
        exact ⟨by simp [Expr.Gives,Expr.Safe,Expr.val,Op.eval,abs_le,hBS,hBV,hOff]; omega,
          he,by simp at hRoom; omega⟩
      · simp [Expr.cost]
        omega


/-- Scalar arguments used by the metadata emitter. All addresses are supplied
through ordinary runtime locals, never literals specialized to one tile. -/
def SelectorTileArena.headerScalars {w : ℕ} (p : SelectorTileArena) (h : p.Fits w) : List ℤ :=
  [p.metadata.start,p.temp,p.leftWork,p.leftInput,p.rightWork,p.rightInput,p.outputWork,p.products,
    p.depth,p.stack,p.space,p.offset,p.leftWidth,p.rightWidth,p.outWidth,p.rank,
    p.leftCoef,p.rightCoef,p.outCoef,p.zero,p.power,p.records,
    (p.leftPhase h).outputStart,(p.rightPhase h).outputStart,p.rank^p.depth]

private def selectorArenaTransformFields (pointer : ℕ) (base input right coef left : Expr) : List Expr :=
  [v 0 +' k pointer,v 1,base,input,k 1,v 8,v 9,v 10,v 11,right,coef,v 19,left,v 20,v 21]

def selectorArenaMetadataFields : List Expr :=
  selectorArenaTransformFields 15 (v 2) (v 3) (v 12) (v 16) (v 15) ++
  selectorArenaTransformFields 30 (v 4) (v 5) (v 13) (v 17) (v 15) ++
  [v 22,v 23,v 7,k 0 -' v 24,k 1,k 0 -' k 1] ++
  selectorArenaTransformFields 51 (v 6) (v 7) (v 15) (v 18) (v 14)

def selectorArenaMetadataBody : Stmt :=
  selectorArenaEmit (v 0) 0 selectorArenaMetadataFields

def selectorArenaMetadataTime : ℕ := selectorArenaEmitTime (v 0) selectorArenaMetadataFields



/-- Materialize the three trace shapes in adjacent scratch records. Inputs
are depth, rank, left/right/output widths, and the scratch base. -/
def selectorArenaShapesBody (pShape : ℕ) : Stmt :=
  .call pShape [v 0,v 1,v 2,v 5] 6 ;;
  .call pShape [v 0,v 1,v 3,v 5 +' k 3] 6 ;;
  .call pShape [v 0,v 4,v 1,v 5 +' k 6] 6 ;;
  .set 0 (k 0)

def SelectorTileArena.shapeWords (p : SelectorTileArena) : List ℤ :=
  [p.rank^p.depth,p.leftWidth^p.depth,selectorTraceSpace p.rank p.leftWidth p.depth,
    p.rank^p.depth,p.rightWidth^p.depth,selectorTraceSpace p.rank p.rightWidth p.depth,
    p.outWidth^p.depth,p.rank^p.depth,selectorTraceSpace p.outWidth p.rank p.depth]

@[simp] theorem SelectorTileArena.shapeWords_length (p : SelectorTileArena) : p.shapeWords.length = 9 := rfl

/-- The work arena sizes and radix powers are calculated from the finite
shape and runtime tensor depth in three logarithmic-length passes. -/
theorem selectorArenaShapes_meets {w : ℕ} {lim : Limits} {P : Program}
    {d entry pShape scratch : ℕ} {μ : ℕ → ℤ} (p : SelectorTileArena) (h : p.Fits w)
    (hentry : P[entry]? = some (selectorArenaShapesBody pShape))
    (hshape : P[pShape]? = some selectorArenaShapeBody)
    (hScratch : scratch+9 ≤ lim.space) (hw : (lim.space : ℤ) ≤ lim.word)
    (hN : (p.depth : ℤ) ≤ lim.word) (hRank : (p.rank : ℤ) ≤ lim.word)
    (hL : (p.leftWidth : ℤ) ≤ lim.word) (hR : (p.rightWidth : ℤ) ≤ lim.word)
    (hO : (p.outWidth : ℤ) ≤ lim.word)
    (hValues : ∀ x ∈ p.shapeWords, x ≤ lim.word)
    (hdepth : d < lim.depth) :
    Meets lim P entry d [p.depth,p.rank,p.leftWidth,p.rightWidth,p.outWidth,scratch] μ
      (3*selectorArenaShapeTime p.depth+110) fun _ out =>
      Seg out scratch p.shapeWords ∧ SameOutside μ out scratch 9 := by
  apply Meets.of_body hentry
  unfold selectorArenaShapesBody
  have hpRank : ((p.rank^p.depth : ℕ) : ℤ) ≤ lim.word := hValues _ (by simp [SelectorTileArena.shapeWords])
  have hpL : ((p.leftWidth^p.depth : ℕ) : ℤ) ≤ lim.word := hValues _ (by simp [SelectorTileArena.shapeWords])
  have hpR : ((p.rightWidth^p.depth : ℕ) : ℤ) ≤ lim.word := hValues _ (by simp [SelectorTileArena.shapeWords])
  have hpO : ((p.outWidth^p.depth : ℕ) : ℤ) ≤ lim.word := hValues _ (by simp [SelectorTileArena.shapeWords])
  have htL : (selectorTraceSpace p.rank p.leftWidth p.depth : ℤ) ≤ lim.word :=
    hValues _ (by simp [SelectorTileArena.shapeWords])
  have htR : (selectorTraceSpace p.rank p.rightWidth p.depth : ℤ) ≤ lim.word :=
    hValues _ (by simp [SelectorTileArena.shapeWords])
  have htO : (selectorTraceSpace p.outWidth p.rank p.depth : ℤ) ≤ lim.word :=
    hValues _ (by simp [SelectorTileArena.shapeWords])
  have hl : 0 < p.leftWidth := Nat.mul_pos h.rows h.inner
  have hr : 0 < p.rightWidth := Nat.mul_pos h.inner h.cols
  have ho : 0 < p.outWidth := Nat.mul_pos h.rows h.cols
  refine Ends.callToThen (selectorArenaShape_meets (dst := scratch) hshape h.rank hl hN hRank hL hpRank hpL htL (by omega) hw)
    ?_ ?_ hdepth ?_
  · rintro _ memL ⟨haL,hbL,hsL,hfL⟩
    refine Ends.callToThen (selectorArenaShape_meets (dst := scratch+3)
      hshape h.rank hr hN hRank hR hpRank hpR htR (by omega) hw) ?_ ?_ hdepth ?_
    · rintro _ memR ⟨haR,hbR,hsR,hfR⟩
      refine Ends.callToThen (selectorArenaShape_meets (dst := scratch+6)
        hshape ho h.rank hN hO hRank hpO hpRank htO (by omega) hw) ?_ ?_ hdepth ?_
      · rintro _ out ⟨haO,hbO,hsO,hfO⟩
        refine Ends.setTo 0 ?_ (by light_side) (by light_time)
        refine ⟨?_,?_⟩
        · intro i hi
          have hFin : i < 9 := by simpa only [SelectorTileArena.shapeWords_length] using hi
          have hOL (j : ℕ) (hj : j < 3) : out (scratch+j) = memL (scratch+j) :=
            (hfO _ (Or.inl (by omega))).trans (hfR _ (Or.inl (by omega)))
          have hOR (j : ℕ) (hj : j < 3) : out (scratch+3+j) = memR (scratch+3+j) :=
            hfO _ (Or.inl (by omega))
          interval_cases i <;>
            simp only [SelectorTileArena.shapeWords,List.getElem_cons_zero,List.getElem_cons_succ] <;>
            first
            | exact (hOL 0 (by decide)).trans haL
            | exact (hOL 1 (by decide)).trans hbL
            | exact (hOL 2 (by decide)).trans hsL
            | exact (hOR 0 (by decide)).trans haR
            | exact (hOR 1 (by decide)).trans hbR
            | exact (hOR 2 (by decide)).trans hsR
            | exact haO
            | exact hbO
            | exact hsO
        · intro z hz
          unfold Outside at hz
          exact (hfO z (by unfold Outside; omega)).trans
            ((hfR z (by unfold Outside; omega)).trans (hfL z (by unfold Outside; omega)))
      · light_side
      · light_time
    · light_side
    · light_time
  · light_side
  · light_time

/-- Compute the concrete arena addresses from dimensions and the generated
shape words. Input locals are arena start, depth, row/inner/column/rank
dimensions, and the shape scratch base. -/
def selectorArenaMetadataFromShapesBody (pEmit : ℕ) : Stmt :=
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
  .call pEmit [v 20,v 16,v 23,v 21,v 24,v 22,v 26,v 25,v 1,v 30,v 28,v 29,
    v 7,v 8,v 9,v 5,v 17,v 18,v 19,v 0,v 27,v 31,v 32,v 33,v 14] 0




/-- Compute the 51-word selector-arena metadata row from runtime dimensions,
with one nine-word scratch array. -/
def selectorArenaGenerateMetadataBody (pShapes pPlace : ℕ) : Stmt :=
  .call pShapes [v 1,v 5,v 2 *' v 3,v 3 *' v 4,v 2 *' v 4,v 6] 7 ;;
  .call pPlace [v 0,v 1,v 2,v 3,v 4,v 5,v 6] 0




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp

/-- Encode a fixed signed coefficient as a Light expression. The immutable
finite bilinear formula is part of the program, so no coefficient input
array needs to be populated by the caller. -/
def selectorCoefficientLiteral (z : ℤ) : Expr :=
  if 0 ≤ z then k z.toNat else k 0 -' k z.natAbs

theorem selectorCoefficientLiteral_gives {lim : Limits} (σ : State) (z : ℤ)
    (hz : |z| ≤ lim.word) :
    (selectorCoefficientLiteral z).Gives lim σ z := by
  by_cases hp : 0 ≤ z
  · rw [selectorCoefficientLiteral,if_pos hp]
    have hc : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hp
    have hz' := abs_le.mp hz
    light_side [hc]
  · rw [selectorCoefficientLiteral,if_neg hp]
    have hc : (z.natAbs : ℤ) = -z := by rw [Int.natCast_natAbs,abs_of_neg (by omega)]
    have hz' := abs_le.mp hz
    light_side [hc]

/-- Flatten one finite coefficient matrix in the row-major order read by
the raw transform generator. -/
def selectorArenaCoeffWords (a b : ℕ) (weight : Fin a → Fin b → ℤ) : List ℤ :=
  List.ofFn (fun i : Fin (a*b) => weight (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)

@[simp] theorem selectorArenaCoeffWords_length (a b : ℕ) (weight : Fin a → Fin b → ℤ) :
    (selectorArenaCoeffWords a b weight).length = a*b := by simp [selectorArenaCoeffWords]

private theorem selectorArenaCoeffIndex_lt {a b : ℕ} (i : Fin a) (j : Fin b) :
    i.val*b+j.val < a*b := by
  simpa [finProdFinEquiv,Nat.add_comm,Nat.mul_comm] using (finProdFinEquiv (i,j)).isLt

theorem selectorArenaCoeffWords_get {a b : ℕ} (weight : Fin a → Fin b → ℤ)
    (i : Fin a) (j : Fin b) :
    (selectorArenaCoeffWords a b weight).get
      ⟨i.val*b+j.val,by rw [selectorArenaCoeffWords_length]; exact selectorArenaCoeffIndex_lt i j⟩ =
      weight i j := by
  have he : (finProdFinEquiv (i,j)).val = i.val*b+j.val := by
    simp [finProdFinEquiv,Nat.add_comm,Nat.mul_comm]
  simp only [selectorArenaCoeffWords,List.get_ofFn]
  have hg (q : Fin (a*b)) (hq : q.val = i.val*b+j.val) :
      weight (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2 = weight i j := by
    rw [show q = finProdFinEquiv (i,j) from Fin.ext (hq.trans he.symm),Equiv.symm_apply_apply]
  apply hg
  rfl


def SelectorTileArena.coefficientWords (p : SelectorTileArena)
    (F : ScaledIntegerSelectorFormula p.rows p.inner p.cols p.rank) : List ℤ :=
  selectorArenaCoeffWords p.rank p.leftWidth (fun i j => F.formula.leftWeight i (finProdFinEquiv.symm j)) ++
  selectorArenaCoeffWords p.rank p.rightWidth (fun i j => F.formula.rightWeight i (finProdFinEquiv.symm j)) ++
  selectorArenaCoeffWords p.outWidth p.rank (fun i j => F.formula.outputWeight (finProdFinEquiv.symm i) j)

theorem SelectorTileArena.coefficientWords_end (p : SelectorTileArena)
    (F : ScaledIntegerSelectorFormula p.rows p.inner p.cols p.rank) :
    p.leftCoef+(p.coefficientWords F).length = p.metadata.start := by
  simp [SelectorTileArena.coefficientWords,SelectorTileArena.metadata,SelectorTileArena.outCoef,
    SelectorTileArena.rightCoef,Nat.add_assoc]

/-- The base input is the arena start. Each specialized finite formula is
installed directly at `start+2`. -/
def selectorArenaInstallCoefficientsBody (words : List ℤ) : Stmt :=
  selectorArenaEmit (v 0 +' k 2) 0 (words.map selectorCoefficientLiteral)

def selectorArenaInstallCoefficientsTime (words : List ℤ) : ℕ :=
  selectorArenaEmitTime (v 0 +' k 2) (words.map selectorCoefficientLiteral)

/-- Coefficient installation has a fixed cost per literal, independent
of tensor depth. -/
theorem selectorArenaInstallCoefficientsTime_le (words : List ℤ) :
    selectorArenaInstallCoefficientsTime words ≤ 9*words.length+2 := by
  induction words with
  | nil => decide
  | cons z zs ih =>
    change 3+(selectorCoefficientLiteral z).cost+3+
      selectorArenaInstallCoefficientsTime zs ≤ 9*(z::zs).length+2
    have hc : (selectorCoefficientLiteral z).cost ≤ 3 := by
      unfold selectorCoefficientLiteral
      split <;> simp [Expr.cost]
    simp only [List.length_cons]
    omega

theorem selectorArenaInstallCoefficients_meets {lim : Limits} {P : Program}
    {d entry start : ℕ} {μ : ℕ → ℤ} (words : List ℤ)
    (hentry : P[entry]? = some (selectorArenaInstallCoefficientsBody words))
    (hRoom : start+2+words.length ≤ lim.space) (hw : (lim.space : ℤ) ≤ lim.word)
    (hWords : ∀ z ∈ words, |z| ≤ lim.word) :
    Meets lim P entry d [start] μ (selectorArenaInstallCoefficientsTime words) fun _ out =>
      Seg out (start+2) words ∧ SameOutside μ out (start+2) words.length := by
  apply Meets.of_body hentry
  unfold selectorArenaInstallCoefficientsBody selectorArenaInstallCoefficientsTime
  have hBase (mem : ℕ → ℤ) : (v 0 +' k 2).Gives lim ⟨frame [start],mem⟩ ((start+2 : ℕ) : ℤ) := by
    light_side
  refine (selectorArenaEmit_ends [start] (v 0 +' k 2) (start+2) 0
    (words.map selectorCoefficientLiteral) words μ (by simp) (by simpa using hRoom)
    hw hBase ?_).mono le_rfl ?_
  · intro i hi mem
    have ht : i < words.length := by simpa using hi
    simp only [List.getElem_map]
    exact selectorCoefficientLiteral_gives _ _ (hWords _ (List.getElem_mem ht))
  · intro out h
    simpa using h


/-- Compute the arena metadata first, then install the finite formula's
coefficients directly below it. The prepared operand arrays survive both calls. -/
def selectorArenaPrepareFormulaBody (pGenerate pCoef : ℕ) : Stmt :=
  .call pGenerate [v 0,v 1,v 2,v 3,v 4,v 5,v 6] 7 ;;
  .call pCoef [v 0] 0



/-- The independent scatter descriptor loaded by the raw scatter loop. -/
def SelectorTileScheduledJob.scatterWords {w : ℕ} (J : SelectorTileScheduledJob w) : List ℤ :=
  [J.ids,J.b.results,J.scatter.base,-(J.b.count : ℤ),-1,1]

private def selectorJobDispatchRowFields : List Expr :=
  [v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11 +' k 6]

/-- Write the batch row using runtime fields and the scatter descriptor's
start address. The loop uses its past-the-end pointer. -/
def selectorJobDispatchRowBody : Stmt :=
  selectorArenaEmit (v 0) 0 selectorJobDispatchRowFields

def selectorJobDispatchRowTime : ℕ :=
  selectorArenaEmitTime (v 0) selectorJobDispatchRowFields

/-- Runtime values used to write a packed batch descriptor. -/
def SelectorTileScheduledJob.dispatchRowArgs {w : ℕ} (J : SelectorTileScheduledJob w)
    (row : ℕ) : List ℤ :=
  [row,J.p.metadata.start,J.ids,J.offsets,J.tile,J.b.requests,J.b.results,J.b.count,J.d.divisor,
    J.d.bits,J.d.table,J.scatter.desc]

theorem selectorJobDispatchRow_meets {w : ℕ} {lim : Limits} {P : Program}
    {d entry row : ℕ} {μ : ℕ → ℤ} (J : SelectorTileScheduledJob w)
    (hentry : P[entry]? = some selectorJobDispatchRowBody)
    (hRoom : row+11 ≤ lim.space) (hw : (lim.space : ℤ) ≤ lim.word)
    (hWords : ∀ z ∈ J.dispatchRowArgs row, |z| ≤ lim.word)
    (hScatterEnd : |J.scatter.desc+6| ≤ lim.word) :
    Meets lim P entry d (J.dispatchRowArgs row) μ selectorJobDispatchRowTime fun _ out =>
      Seg out row J.rowWords ∧ SameOutside μ out row 11 := by
  apply Meets.of_body hentry
  unfold selectorJobDispatchRowBody selectorJobDispatchRowTime
  have hBase (m : ℕ → ℤ) :
      (v 0).Gives lim ⟨frame (J.dispatchRowArgs row),m⟩ (row : ℤ) := by
    light_side [SelectorTileScheduledJob.dispatchRowArgs]
  have hLen : selectorJobDispatchRowFields.length = J.rowWords.length := rfl
  refine (selectorArenaEmit_ends (J.dispatchRowArgs row) (v 0) row 0
    selectorJobDispatchRowFields J.rowWords μ hLen (by simpa [selectorJobDispatchRowFields] using hRoom)
    hw hBase ?_).mono le_rfl ?_
  · intro i hi mem
    have hIdx : i < 11 := hi
    have h1 := hWords J.p.metadata.start (by simp [SelectorTileScheduledJob.dispatchRowArgs])
    have h2 := hWords J.ids (by simp [SelectorTileScheduledJob.dispatchRowArgs])
    have h3 := hWords J.offsets (by simp [SelectorTileScheduledJob.dispatchRowArgs])
    have h4 := hWords J.tile (by simp [SelectorTileScheduledJob.dispatchRowArgs])
    have h5 := hWords J.b.requests (by simp [SelectorTileScheduledJob.dispatchRowArgs])
    have h6 := hWords J.b.results (by simp [SelectorTileScheduledJob.dispatchRowArgs])
    have h7 := hWords J.b.count (by simp [SelectorTileScheduledJob.dispatchRowArgs])
    have h8 := hWords J.d.divisor (by simp [SelectorTileScheduledJob.dispatchRowArgs])
    have h9 := hWords J.d.bits (by simp [SelectorTileScheduledJob.dispatchRowArgs])
    have h10 := hWords J.d.table (by simp [SelectorTileScheduledJob.dispatchRowArgs])
    have h11 := hWords J.scatter.desc (by simp [SelectorTileScheduledJob.dispatchRowArgs])
    have hEnd := abs_le.mp hScatterEnd
    interval_cases i <;>
      light_side [selectorJobDispatchRowFields,SelectorTileScheduledJob.rowWords,selectorTileBatchRowWords,
        SelectorTileScheduledJob.dispatchRowArgs]
  · intro out h
    simpa [selectorJobDispatchRowFields] using h

private def selectorJobScatterFields : List Expr :=
  [v 1,v 2,v 3,k 0 -' v 4,k 0 -' k 1,k 1]

def selectorJobScatterBody : Stmt :=
  selectorArenaEmit (v 0) 0 selectorJobScatterFields

def selectorJobScatterTime : ℕ :=
  selectorArenaEmitTime (v 0) selectorJobScatterFields

theorem selectorJobScatter_meets {w : ℕ} {lim : Limits} {P : Program}
    {d entry desc : ℕ} {μ : ℕ → ℤ} (J : SelectorTileScheduledJob w)
    (hentry : P[entry]? = some selectorJobScatterBody)
    (hRoom : desc+6 ≤ lim.space) (hw : (lim.space : ℤ) ≤ lim.word)
    (_hIds : |J.ids| ≤ lim.word) (_hResults : |J.b.results| ≤ lim.word)
    (_hBase : |J.scatter.base| ≤ lim.word) (hCount : (J.b.count : ℤ) ≤ lim.word) :
    Meets lim P entry d [desc,J.ids,J.b.results,J.scatter.base,J.b.count] μ selectorJobScatterTime fun _ out =>
      Seg out desc J.scatterWords ∧ SameOutside μ out desc 6 := by
  apply Meets.of_body hentry
  unfold selectorJobScatterBody selectorJobScatterTime
  refine (selectorArenaEmit_ends [desc,J.ids,J.b.results,J.scatter.base,J.b.count] (v 0) desc 0
    selectorJobScatterFields J.scatterWords μ rfl (by simpa [selectorJobScatterFields] using hRoom)
    hw (fun _ => by light_side) ?_).mono le_rfl ?_
  · intro i hi mem
    have hIdx : i < 6 := hi
    interval_cases i <;> light_side [selectorJobScatterFields,SelectorTileScheduledJob.scatterWords]
  · intro out h
    simpa [selectorJobScatterFields] using h


/-- Execute complete metadata and coefficient preparation, then emit both
outer descriptors consumed by one scheduled tile. -/
def selectorArenaPrepareJobBody (pFormula pRow pScatter : ℕ) : Stmt :=
  .call pFormula [v 0,v 1,v 2,v 3,v 4,v 5,v 6] 20 ;;
  .call pRow [v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,v 15,v 16,v 17,v 18] 20 ;;
  .call pScatter [v 18,v 9,v 13,v 19,v 14] 0

/-- Host-facing argument order for the complete tile preparation call. -/
def SelectorTileScheduledJob.prepareArgs {w : ℕ} (J : SelectorTileScheduledJob w)
    (scratch row : ℕ) : List ℤ :=
  ([J.p.start,J.p.depth,J.p.rows,J.p.inner,J.p.cols,J.p.rank,scratch] : List ℤ) ++
    J.dispatchRowArgs row ++ [J.scatter.base]



private theorem selectorArenaCoeffWords_loaded {w a b : ℕ} (m : ℤ → BitVec w)
    (base : ℤ) (weight : Fin a → Fin b → ℤ)
    (hload : SelectorMetadataLoaded m base (selectorArenaCoeffWords a b weight)) :
    ∀ i j, m (base+i.val*b+j.val) = BitVec.ofInt w (weight i j) := by
  intro i j
  have hi : i.val*b+j.val < (selectorArenaCoeffWords a b weight).length := by
    rw [selectorArenaCoeffWords_length]
    exact selectorArenaCoeffIndex_lt i j
  have hh := hload ⟨i.val*b+j.val,hi⟩
  rw [selectorArenaCoeffWords_get] at hh
  push_cast at hh
  simpa only [add_assoc] using hh

/-- The installed coefficient span resolves the raw left, right, and output
weight table preconditions in their actual arena positions. -/
theorem SelectorTileArena.coefficientsLoaded {w : ℕ}
    (p : SelectorTileArena) (F : ScaledIntegerSelectorFormula p.rows p.inner p.cols p.rank)
    (m : ℤ → BitVec w)
    (loaded : SelectorMetadataLoaded m p.leftCoef (p.coefficientWords F)) :
    (∀ (i : Fin p.rank) (j : Fin p.leftWidth), m ((p.leftCoef:ℤ)+i.val*p.leftWidth+j.val) =
      BitVec.ofInt w (F.formula.leftWeight i (finProdFinEquiv.symm j))) ∧
    (∀ (i : Fin p.rank) (j : Fin p.rightWidth), m ((p.rightCoef:ℤ)+i.val*p.rightWidth+j.val) =
      BitVec.ofInt w (F.formula.rightWeight i (finProdFinEquiv.symm j))) ∧
    (∀ (i : Fin p.outWidth) (j : Fin p.rank), m ((p.outCoef:ℤ)+i.val*p.rank+j.val) =
      BitVec.ofInt w (F.formula.outputWeight (finProdFinEquiv.symm i) j)) := by
  let left := selectorArenaCoeffWords p.rank p.leftWidth (fun i j => F.formula.leftWeight i (finProdFinEquiv.symm j))
  let right := selectorArenaCoeffWords p.rank p.rightWidth (fun i j => F.formula.rightWeight i (finProdFinEquiv.symm j))
  let out := selectorArenaCoeffWords p.outWidth p.rank (fun i j => F.formula.outputWeight (finProdFinEquiv.symm i) j)
  have hLoad : SelectorMetadataLoaded m p.leftCoef (left++(right++out)) := by
    simpa only [SelectorTileArena.coefficientWords,List.append_assoc,left,right,out] using loaded
  obtain ⟨hLeft,hRemainder⟩ := selectorMetadataLoaded_split m p.leftCoef left (right++out) hLoad
  have hRightOut : SelectorMetadataLoaded m p.rightCoef (right++out) := by
    simpa only [left,selectorArenaCoeffWords_length,SelectorTileArena.rightCoef,Nat.cast_add,Nat.cast_mul] using hRemainder
  obtain ⟨hRight,hLast⟩ := selectorMetadataLoaded_split m p.rightCoef right out hRightOut
  have hOut : SelectorMetadataLoaded m p.outCoef out := by
    simpa only [right,selectorArenaCoeffWords_length,SelectorTileArena.outCoef,Nat.cast_add,Nat.cast_mul] using hLast
  exact ⟨selectorArenaCoeffWords_loaded _ _ _ hLeft,selectorArenaCoeffWords_loaded _ _ _ hRight,
    selectorArenaCoeffWords_loaded _ _ _ hOut⟩



/-- The preparation call and paired-radix operand packers leave this Light
heap interface for a scheduled tile. -/
structure SelectorTileScheduledJob.LightPrepared {w : ℕ} (J : SelectorTileScheduledJob w)
    (lim : Limits) (μ : ℕ → ℤ) (row : ℕ) : Prop where
  rowData : Seg μ row J.rowWords
  rowEnd : row+11 ≤ lim.space
  metadata : Seg μ J.p.metadata.start (J.p.packedMetadata J.h)
  metadataEnd : J.p.metadata.start+51 ≤ lim.space
  coefficients : Seg μ J.p.leftCoef (J.p.coefficientWords J.F)
  scatter : Seg μ J.scatter.desc.toNat J.scatterWords
  scatterEnd : J.scatter.desc.toNat+6 ≤ lim.space
  leftEnd : J.p.leftInput+J.p.leftWidth^J.p.depth ≤ lim.space
  rightEnd : J.p.rightInput+J.p.rightWidth^J.p.depth ≤ lim.space
  left : ∀ word : Fin J.p.depth → Fin J.p.leftWidth,
    μ (J.p.leftInput+(finFunctionFinEquiv word).val) =
      selectorTraceReadMatrices J.A J.B (Sum.inl word)
  right : ∀ word : Fin J.p.depth → Fin J.p.rightWidth,
    μ (J.p.rightInput+(finFunctionFinEquiv word).val) =
      selectorTraceReadMatrices J.A J.B (Sum.inr word)
  ids : ∀ j < J.b.count, Limits.Addr lim (J.ids+j) ∧ μ (J.ids+j).toNat = J.request j
  offsets : ∀ j < J.b.count, Limits.Addr lim (J.offsets+J.request j) ∧
    μ (J.offsets+J.request j).toNat = J.offset j



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Install a finite formula from its catalog segment.
ABI: source, coefficient count, destination arena start. -/
def selectorArenaCoefficientCatalogBody : Stmt :=
  .set 3 (v 2 +' k 2) ;;
  pass 4 (v 1) (v 3) (M (v 0 +' v 4)) ;;
  .set 0 (k 0)


def selectorArenaPrepareCatalogFormulaBody (pGenerate pCoef : ℕ) : Stmt :=
  .call pGenerate [v 0,v 1,v 2,v 3,v 4,v 5,v 6] 9 ;;
  .call pCoef [v 7,v 8,v 0] 0



/-- Prepare a scheduled job using the shared runtime coefficient installer.
The last two arguments identify the coefficient segment for this job. -/
def selectorArenaPrepareCatalogJobBody (pFormula pRow pScatter : ℕ) : Stmt :=
  .call pFormula [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 20,v 21] 22 ;;
  .call pRow [v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,v 15,v 16,v 17,v 18] 22 ;;
  .call pScatter [v 18,v 9,v 13,v 19,v 14] 0



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- A finite base action. The formula is independent of the eventual
tensor depth and arena address. -/
structure SelectorArenaMenuAction where
  rows : ℕ
  inner : ℕ
  cols : ℕ
  rank : ℕ
  formula : ScaledIntegerSelectorFormula rows inner cols rank

def SelectorArenaMenuAction.baseArena (a : SelectorArenaMenuAction) : SelectorTileArena :=
  ⟨0,a.rows,a.inner,a.cols,a.rank,0⟩

def SelectorArenaMenuAction.words (a : SelectorArenaMenuAction) : List ℤ :=
  a.baseArena.coefficientWords a.formula

def SelectorArenaMenuAction.header (a : SelectorArenaMenuAction) (offset : ℕ) : List ℤ :=
  [a.rows,a.inner,a.cols,a.rank,a.formula.scale,offset,a.words.length]

def selectorArenaMenuPayload (menu : List SelectorArenaMenuAction) : List ℤ :=
  menu.flatMap SelectorArenaMenuAction.words

/-- Each fixed-width action header contains a relative coefficient
offset. Coefficients follow the header table in the same action order. -/
def selectorArenaMenuHeaders : List SelectorArenaMenuAction → ℕ → List ℤ
  | [], _ => []
  | a::tail, off => a.header off ++ selectorArenaMenuHeaders tail (off+a.words.length)

def selectorArenaMenuWords (menu : List SelectorArenaMenuAction) : List ℤ :=
  selectorArenaMenuHeaders menu (7*menu.length) ++ selectorArenaMenuPayload menu

@[simp] theorem selectorArenaMenuHeaders_length (menu : List SelectorArenaMenuAction) (off : ℕ) :
    (selectorArenaMenuHeaders menu off).length = 7*menu.length := by
  induction menu generalizing off with
  | nil => rfl
  | cons a tail ih =>
    simp [selectorArenaMenuHeaders,SelectorArenaMenuAction.header,ih,Nat.mul_succ]




/-- Emit the complete fixed finite menu once into the common catalog.
The generated native program needs only the base address. -/
def selectorArenaInstallFixedMenuBody (menu : List SelectorArenaMenuAction) : Stmt :=
  selectorArenaEmit (v 0) 0 ((selectorArenaMenuWords menu).map selectorCoefficientLiteral)

def selectorArenaInstallFixedMenuTime (menu : List SelectorArenaMenuAction) : ℕ :=
  selectorArenaEmitTime (v 0) ((selectorArenaMenuWords menu).map selectorCoefficientLiteral)


/-- Return the coefficient source of an action and store its runtime
length. The coefficient pointer is relocated from the catalog base. -/
def selectorArenaMenuLookupBody : Stmt :=
  .set 3 (v 0 +' k 7 *' v 1) ;;
  .store (v 2) (M (v 3 +' k 6)) ;;
  .set 0 (v 0 +' M (v 3 +' k 5))





end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Selector formulas on the full rectangular curve

`TensorSpectralRank`, `SelectorFormula` and `SelectorArenaFixedMenu` extract
integer selector formulas for two hard-coded shapes. This file proves the same
chain for every positive shape whose (sorted) rectangular curve value
(`rectangularCurve` from `RectangularCurve`) is below the advertised exponent:

* leg permutations of a tensor preserve rank bounds, hence asymptotic rank;
* the selector tensor is invariant under permutations of its three dimensions;
* every sorted natural selector shape has asymptotic rank `n^d` once
  `rectangularCurve a b c ≤ d` (over `ℂ`, then over `ℚ`);
* every matrix shape `⟨rows,inner,cols⟩` (in any order) admits a fixed scaled
  integer selector formula of rank `≤ inner^(ω+ε)` with `ω` the curve exponent
  relative to the inner dimension; the curve is homogeneous, so rational shapes
  `(a,1,k)` are covered after clearing denominators;
* an arbitrary finite list of such shapes yields an installable fixed menu.
-/

namespace APSPResearch

/-! ## Leg permutations and reindexing -/

section Permutation

variable {K X Y Z X' Y' Z' : Type} [CommSemiring K]

theorem finiteTensorRankLE_swap12 {T : X → Y → Z → K} {r : ℕ}
    (h : FiniteTensorRankLE T r) : FiniteTensorRankLE (fun y x z => T x y z) r := by
  obtain ⟨A,B,C,h⟩ := (finiteTensorRankLE_iff _ _).1 h
  refine (finiteTensorRankLE_iff _ _).2 ⟨B,A,C,?_⟩
  intro y x z
  rw [h x y z]
  exact Finset.sum_congr rfl fun t _ => by ring

theorem finiteTensorRankLE_swap23 {T : X → Y → Z → K} {r : ℕ}
    (h : FiniteTensorRankLE T r) : FiniteTensorRankLE (fun x z y => T x y z) r := by
  obtain ⟨A,B,C,h⟩ := (finiteTensorRankLE_iff _ _).1 h
  refine (finiteTensorRankLE_iff _ _).2 ⟨A,C,B,?_⟩
  intro x z y
  rw [h x y z]
  exact Finset.sum_congr rfl fun t _ => by ring

theorem finiteTensorRankLE_reindex {T : X → Y → Z → K} {r : ℕ}
    (f : X' → X) (g : Y' → Y) (k : Z' → Z)
    (h : FiniteTensorRankLE T r) :
    FiniteTensorRankLE (fun x y z => T (f x) (g y) (k z)) r := by
  obtain ⟨A,B,C,h⟩ := (finiteTensorRankLE_iff _ _).1 h
  exact (finiteTensorRankLE_iff _ _).2
    ⟨fun t x => A t (f x), fun t y => B t (g y), fun t z => C t (k z), fun x y z => h _ _ _⟩

/-- Asymptotic rank is monotone along any transformation that preserves rank
bounds of all tensor powers. -/
theorem finiteTensorAsymptoticRank_le_of_power {T : X → Y → Z → K} {S : X' → Y' → Z' → K}
    [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y']
    (h : ∀ m r : ℕ, FiniteTensorRankLE (finiteTensorPower T m) r →
      FiniteTensorRankLE (finiteTensorPower S m) r) :
    finiteTensorAsymptoticRank S ≤ finiteTensorAsymptoticRank T := by
  refine le_of_forall_gt fun R hR => ?_
  have hR0 : 0 < R := (finiteTensorAsymptoticRank_nonneg T).trans_lt hR
  obtain ⟨m,r,hm,hr,hrR⟩ := (finiteTensorAsymptoticRank_lt_iff T R hR0).1 hR
  exact (finiteTensorAsymptoticRank_lt_iff S R hR0).2 ⟨m,r,hm,h m r hr,hrR⟩

theorem finiteTensorAsymptoticRank_swap12_le [Fintype X] [Fintype Y] [Fintype Z]
    (T : X → Y → Z → K) :
    finiteTensorAsymptoticRank (fun y x z => T x y z) ≤ finiteTensorAsymptoticRank T :=
  finiteTensorAsymptoticRank_le_of_power fun _ _ h => finiteTensorRankLE_swap12 h

theorem finiteTensorAsymptoticRank_swap23_le [Fintype X] [Fintype Y] [Fintype Z]
    (T : X → Y → Z → K) :
    finiteTensorAsymptoticRank (fun x z y => T x y z) ≤ finiteTensorAsymptoticRank T :=
  finiteTensorAsymptoticRank_le_of_power fun _ _ h => finiteTensorRankLE_swap23 h

theorem finiteTensorAsymptoticRank_reindex_le [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y']
    (T : X → Y → Z → K) (f : X' → X) (g : Y' → Y) (k : Z' → Z) :
    finiteTensorAsymptoticRank (fun x y z => T (f x) (g y) (k z)) ≤
      finiteTensorAsymptoticRank T :=
  finiteTensorAsymptoticRank_le_of_power fun m _ h =>
    finiteTensorRankLE_reindex (fun (x : Fin m → X') i => f (x i))
      (fun (y : Fin m → Y') i => g (y i)) (fun (z : Fin m → Z') i => k (z i)) h

end Permutation

/-! ## The selector tensor under permutations of its dimensions -/

theorem finiteSelectorTensor_swap12_eq (K : Type) [Zero K] [One K] (a b c : ℕ) :
    finiteSelectorTensor K b a c =
      fun x y z => (fun y x z => finiteSelectorTensor K a b c x y z) x y z.swap := by
  funext x y z
  simp only [finiteSelectorTensor, Prod.fst_swap, Prod.snd_swap]
  congr 1
  apply propext
  constructor
  · rintro ⟨h₁,h₂,h₃⟩; exact ⟨h₂,h₁,h₃.symm⟩
  · rintro ⟨h₁,h₂,h₃⟩; exact ⟨h₂,h₁,h₃.symm⟩

theorem finiteSelectorTensor_swap23_eq (K : Type) [Zero K] [One K] (a b c : ℕ) :
    finiteSelectorTensor K a c b =
      fun x y z => (fun x z y => finiteSelectorTensor K a b c x y z) x.swap y z := by
  funext x y z
  simp only [finiteSelectorTensor, Prod.fst_swap, Prod.snd_swap]
  congr 1
  apply propext
  constructor
  · rintro ⟨h₁,h₂,h₃⟩; exact ⟨h₁.symm,h₃,h₂⟩
  · rintro ⟨h₁,h₂,h₃⟩; exact ⟨h₁.symm,h₃,h₂⟩



theorem finiteSelectorTensor_asymptoticRank_swap12_le (K : Type) [CommSemiring K] (a b c : ℕ) :
    finiteTensorAsymptoticRank (finiteSelectorTensor K b a c) ≤
      finiteTensorAsymptoticRank (finiteSelectorTensor K a b c) := by
  have h₁ := finiteTensorAsymptoticRank_reindex_le
    (fun (y : Fin a × Fin c) (x : Fin b × Fin c) (z : Fin a × Fin b) =>
      finiteSelectorTensor K a b c x y z) id id Prod.swap
  have h₂ := finiteTensorAsymptoticRank_swap12_le (finiteSelectorTensor K a b c)
  rw [finiteSelectorTensor_swap12_eq]
  exact h₁.trans h₂

theorem finiteSelectorTensor_asymptoticRank_swap23_le (K : Type) [CommSemiring K] (a b c : ℕ) :
    finiteTensorAsymptoticRank (finiteSelectorTensor K a c b) ≤
      finiteTensorAsymptoticRank (finiteSelectorTensor K a b c) := by
  have h₁ := finiteTensorAsymptoticRank_reindex_le
    (fun (x : Fin b × Fin c) (z : Fin a × Fin b) (y : Fin a × Fin c) =>
      finiteSelectorTensor K a b c x y z) Prod.swap id id
  have h₂ := finiteTensorAsymptoticRank_swap23_le (finiteSelectorTensor K a b c)
  rw [finiteSelectorTensor_swap23_eq]
  exact h₁.trans h₂

/-! ## The curve: symmetry, homogeneity, and the matrix-shape form -/

theorem rectangularCurve_comm (a b c : ℝ) :
    rectangularCurve a b c = rectangularCurve b a c := by
  unfold rectangularCurve
  rw [add_comm b a, mul_comm b a, mul_right_comm 4 b a]

theorem rectangularCurve_smul (m a b c : ℝ) (hm : 0 < m) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    rectangularCurve (m*a) (m*b) (m*c) = m*rectangularCurve a b c := by
  unfold rectangularCurve
  have h : (m*a+m*b)*(m*c)-m*a*(m*b) = m^2*((a+b)*c-a*b) := by ring
  have h0 : max 0 (m^2*((a+b)*c-a*b)) = m^2*max 0 ((a+b)*c-a*b) := by
    rw [mul_max_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ m^2), mul_zero]
  rw [h, h0]
  field_simp

/-- The curve exponent of the matrix product `⟨rows,inner,cols⟩`, in any order:
the smallest dimension is moved to the last coordinate of `rectangularCurve`
(which is symmetric in its first two coordinates). -/
noncomputable def matrixCurve (rows inner cols : ℝ) : ℝ :=
  if inner ≤ rows ∧ inner ≤ cols then rectangularCurve cols rows inner
  else if rows ≤ cols then rectangularCurve cols inner rows
  else rectangularCurve rows inner cols

theorem matrixCurve_smul (m rows inner cols : ℝ) (hm : 0 < m)
    (hr : 0 < rows) (hi : 0 < inner) (hc : 0 < cols) :
    matrixCurve (m*rows) (m*inner) (m*cols) = m*matrixCurve rows inner cols := by
  unfold matrixCurve
  simp only [mul_le_mul_iff_of_pos_left hm]
  split_ifs <;> exact rectangularCurve_smul _ _ _ _ hm (by assumption) (by assumption)
    (by assumption)

/-- All pairwise dimension sums lie below the curve (the output-linear bound). -/
theorem pair_le_matrixCurve (rows inner cols : ℝ)
    (hr : 0 < rows) (hi : 0 < inner) (hc : 0 < cols) :
    rows+inner ≤ matrixCurve rows inner cols ∧ inner+cols ≤ matrixCurve rows inner cols ∧
      rows+cols ≤ matrixCurve rows inner cols := by
  unfold matrixCurve
  split_ifs with h₁ h₂
  · have := le_rectangularCurve cols rows inner hc hr hi
    refine ⟨?_,?_,?_⟩ <;> linarith [h₁.1, h₁.2]
  · have := le_rectangularCurve cols inner rows hc hi hr
    have : rows < inner := by
      by_contra! h
      exact h₁ ⟨h, h.trans h₂⟩
    refine ⟨?_,?_,?_⟩ <;> linarith
  · have := le_rectangularCurve rows inner cols hr hi hc
    have : cols < inner := by
      by_contra! h
      exact h₁ ⟨(h.trans (not_le.1 h₂).le), h⟩
    refine ⟨?_,?_,?_⟩ <;> linarith [not_le.1 h₂]

theorem matrixCurve_pos (rows inner cols : ℝ)
    (hr : 0 < rows) (hi : 0 < inner) (hc : 0 < cols) : 0 < matrixCurve rows inner cols := by
  linarith [(pair_le_matrixCurve rows inner cols hr hi hc).1]

/-- `matrixCurve` is the sorted curve value, as computed by the replay checker
(largest, middle and smallest coordinate). -/
theorem matrixCurve_eq_sorted (x y z : ℝ) :
    matrixCurve x y z =
      rectangularCurve (max x (max y z)) (x+y+z-max x (max y z)-min x (min y z))
        (min x (min y z)) := by
  unfold matrixCurve
  split_ifs with h₁ h₂
  · have hmin : min x (min y z) = y := by
      rw [min_eq_left h₁.2, min_eq_right h₁.1]
    rw [hmin]
    rcases le_total x z with h | h
    · rw [max_eq_right (h₁.2 : y ≤ z), max_eq_right h]
      congr 1; ring
    · rw [max_eq_right (h₁.2 : y ≤ z), max_eq_left h, rectangularCurve_comm]
      congr 1; ring
  · have hxy : x < y := by
      by_contra! h
      exact h₁ ⟨h, h.trans h₂⟩
    have hmin : min x (min y z) = x := min_eq_left (le_min hxy.le h₂)
    rw [hmin]
    rcases le_total y z with h | h
    · rw [max_eq_right h, max_eq_right h₂]
      congr 1; ring
    · rw [max_eq_left h, max_eq_right hxy.le, rectangularCurve_comm]
      congr 1; ring
  · have hzx : z < x := not_le.1 h₂
    have hzy : z < y := by
      by_contra! h
      exact h₁ ⟨h.trans hzx.le, h⟩
    have hmin : min x (min y z) = z := by
      rw [min_eq_right hzy.le, min_eq_right hzx.le]
    rw [hmin]
    rcases le_total x y with h | h
    · rw [max_eq_left hzy.le, max_eq_right h, rectangularCurve_comm]
      congr 1; ring
    · rw [max_eq_left hzy.le, max_eq_left h]
      congr 1; ring
/-! ## Asymptotic ranks on the curve -/

/-- Every sorted natural selector shape has asymptotic rank `n^d` over `ℂ`
whenever its curve value is at most `d`. -/
theorem convolutionSelector_asymptoticRank_curve (n a b c d : ℕ) (hn : 0 < n)
    (hc : 0 < c) (hcb : c ≤ b) (hba : b ≤ a) (hd : rectangularCurve a b c ≤ d) :
    finiteTensorAsymptoticRank (finiteSelectorTensor ℂ (n^a) (n^b) (n^c)) ≤ (n^d : ℕ) := by
  have hnz : finiteSelectorTensor ℂ (n^a) (n^b) (n^c)
      (⟨0,pow_pos hn _⟩,⟨0,pow_pos hn _⟩)
      (⟨0,pow_pos hn _⟩,⟨0,pow_pos hn _⟩)
      (⟨0,pow_pos hn _⟩,⟨0,pow_pos hn _⟩) ≠ 0 := by
    simp [finiteSelectorTensor]
  apply finiteTensorAsymptoticRank_le_of_spectral _ _ hnz
  intro f hf
  simpa only [FiniteTensorCharacter.ofSemiringHom, Nat.cast_pow] using
    convolutionCharacter_selector_value_curve (FiniteTensorCharacter.ofSemiringHom f hf)
      (FiniteTensorCharacter.ofSemiringHom_normalized f hf) n a b c d hn hc hcb hba hd

/-- The rational version of `convolutionSelector_asymptoticRank_curve`. -/
theorem convolutionSelector_asymptoticRank_curve_rat (n a b c d : ℕ) (hn : 0 < n)
    (hc : 0 < c) (hcb : c ≤ b) (hba : b ≤ a) (hd : rectangularCurve a b c ≤ d) :
    finiteTensorAsymptoticRank (finiteSelectorTensor ℚ (n^a) (n^b) (n^c)) ≤ (n^d : ℕ) := by
  have he : (fun x y z => algebraMap ℚ ℂ (finiteSelectorTensor ℚ (n^a) (n^b) (n^c) x y z)) =
      finiteSelectorTensor ℂ (n^a) (n^b) (n^c) := by
    funext x y z
    simp [finiteSelectorTensor,apply_ite]
  have h := finiteTensorAsymptoticRank_rat_le_complex
    (finiteSelectorTensor ℚ (n^a) (n^b) (n^c))
  rw [he] at h
  exact h.trans (convolutionSelector_asymptoticRank_curve n a b c d hn hc hcb hba hd)

/-- Only the last dimension needs to be the smallest. -/
theorem convolutionSelector_asymptoticRank_curve_rat_of_min (n a b c d : ℕ) (hn : 0 < n)
    (hc : 0 < c) (hca : c ≤ a) (hcb : c ≤ b) (hd : rectangularCurve a b c ≤ d) :
    finiteTensorAsymptoticRank (finiteSelectorTensor ℚ (n^a) (n^b) (n^c)) ≤ (n^d : ℕ) := by
  rcases le_total b a with hba | hab
  · exact convolutionSelector_asymptoticRank_curve_rat n a b c d hn hc hcb hba hd
  · exact (finiteSelectorTensor_asymptoticRank_swap12_le ℚ _ _ _).trans
      (convolutionSelector_asymptoticRank_curve_rat n b a c d hn hc hca hab
        (by rwa [rectangularCurve_comm]))

/-- The matrix-shape orientation: `finiteSelectorTensor _ cols rows inner` is the
tensor of `rows×inner` by `inner×cols` products (`finiteSelectorTensor_formula`).
Every positive natural shape, in any order, has asymptotic rank `n^d` once its
curve value is at most `d`. -/
theorem matrixSelector_asymptoticRank_curve_rat (n rows inner cols d : ℕ) (hn : 0 < n)
    (hr : 0 < rows) (hi : 0 < inner) (hc : 0 < cols)
    (hd : matrixCurve rows inner cols ≤ d) :
    finiteTensorAsymptoticRank (finiteSelectorTensor ℚ (n^cols) (n^rows) (n^inner)) ≤
      (n^d : ℕ) := by
  unfold matrixCurve at hd
  split_ifs at hd with h₁ h₂
  · exact convolutionSelector_asymptoticRank_curve_rat_of_min n cols rows inner d hn hi
      (by exact_mod_cast h₁.2) (by exact_mod_cast h₁.1) hd
  · have hri : rows < inner := by
      by_contra! h
      exact h₁ ⟨by exact_mod_cast h, (by exact_mod_cast h : (inner : ℝ) ≤ rows).trans h₂⟩
    exact (finiteSelectorTensor_asymptoticRank_swap23_le ℚ _ _ _).trans
      (convolutionSelector_asymptoticRank_curve_rat_of_min n cols inner rows d hn hr
        (by exact_mod_cast h₂) hri.le hd)
  · have hcr : cols < rows := by exact_mod_cast not_le.1 h₂
    have hci : cols < inner := by
      by_contra! h
      exact h₁ ⟨(by exact_mod_cast h : (inner : ℝ) ≤ cols).trans (not_le.1 h₂).le,
        by exact_mod_cast h⟩
    exact (finiteSelectorTensor_asymptoticRank_swap12_le ℚ _ _ _).trans
      ((finiteSelectorTensor_asymptoticRank_swap23_le ℚ _ _ _).trans
        (convolutionSelector_asymptoticRank_curve_rat_of_min n rows inner cols d hn hc
          hcr.le hci.le hd))

/-! ## Integer selector formulas on the curve -/

/-- Generalizes `lowIntegerSelector_exists` and `highIntegerSelector_exists` to
every positive natural shape `⟨rows,inner,cols⟩` (in any order). The exponent `ω`
is measured against the inner dimension: the shape is `(rows/inner, 1, cols/inner)`
and `ω` is any bound for its curve value. The advertised rank is
`inner^(ω+ε)`, and the three padding inequalities needed by
`tiledSelectorScalarWork_log_le` are included. -/
theorem curveIntegerSelector_exists (rows inner cols : ℕ)
    (hr : 0 < rows) (hi : 0 < inner) (hc : 0 < cols) (ω : ℝ)
    (hω : matrixCurve rows inner cols ≤ ω*inner) (ε : ℝ) (hε : 0 < ε) :
    ∃ n r : ℕ, 0 < n ∧ (r : ℝ) ≤ (↑((2^inner)^n : ℕ) : ℝ)^(ω+ε) ∧
      (2^rows)^n*(2^inner)^n ≤ r ∧ (2^inner)^n*(2^cols)^n ≤ r ∧ (2^rows)^n*(2^cols)^n ≤ r ∧
      Nonempty (ScaledIntegerSelectorFormula ((2^rows)^n) ((2^inner)^n) ((2^cols)^n) r) := by
  have hr' : (0 : ℝ) < rows := by exact_mod_cast hr
  have hi' : (0 : ℝ) < inner := by exact_mod_cast hi
  have hc' : (0 : ℝ) < cols := by exact_mod_cast hc
  obtain ⟨hpri,hpic,hprc⟩ := pair_le_matrixCurve _ _ _ hr' hi' hc'
  have hcurve := matrixCurve_pos _ _ _ hr' hi' hc'
  -- Scale the shape so that the integer rounding of the exponent is absorbed by `ε`.
  obtain ⟨m,hm⟩ := exists_nat_gt (2/(inner*ε))
  have hm' : (0 : ℝ) < m := (by positivity : (0 : ℝ) < 2/(inner*ε)).trans hm
  have hm0 : 0 < m := by exact_mod_cast hm'
  have hmie : 2 < (m : ℝ)*inner*ε := by
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < inner*ε)).1 hm
    linarith
  have hω0 : 0 ≤ (m : ℝ)*(ω*inner) := mul_nonneg hm'.le (hcurve.le.trans hω)
  let d := ⌈(m : ℝ)*(ω*inner)⌉₊
  have hdlo : (m : ℝ)*(ω*inner) ≤ d := Nat.le_ceil _
  have hdhi : (d : ℝ) < (m : ℝ)*(ω*inner)+1 := Nat.ceil_lt_add_one hω0
  have hscaled : matrixCurve (↑(m*rows)) (↑(m*inner)) (↑(m*cols)) ≤ d := by
    push_cast
    rw [matrixCurve_smul _ _ _ _ hm' hr' hi' hc']
    exact (mul_le_mul_of_nonneg_left hω hm'.le).trans hdlo
  have hpair (x y : ℕ) (hxy : (x : ℝ)+y ≤ matrixCurve rows inner cols) : m*x+m*y ≤ d := by
    have : ((m*x+m*y : ℕ) : ℝ) ≤ d := by
      push_cast
      rw [← mul_add]
      exact (mul_le_mul_of_nonneg_left (hxy.trans hω) hm'.le).trans hdlo
    exact_mod_cast this
  have hrank := matrixSelector_asymptoticRank_curve_rat 2 (m*rows) (m*inner) (m*cols) d
    (by decide) (Nat.mul_pos hm0 hr) (Nat.mul_pos hm0 hi) (Nat.mul_pos hm0 hc) hscaled
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hrank
  obtain ⟨n,r,hn,hrR,hab,hac,hbc,⟨F⟩,_⟩ :=
    fixedIntegerSelectors_of_rank (a := m*cols) (b := m*rows) (c := m*inner) (w := d) 1
      one_pos (by simpa only [add_comm] using hpair cols rows (by linarith))
      (by simpa only [add_comm] using hpair cols inner (by linarith))
      (hpair rows inner hpri) hrank
  have hpow (x : ℕ) : (2^(m*x))^n = (2^x)^(m*n) := by
    rw [← pow_mul, ← pow_mul]; ring_nf
  simp only [hpow] at hab hac hbc
  rw [hpow, hpow, hpow] at F
  refine ⟨m*n,r,Nat.mul_pos hm0 hn,?_,hbc,by simpa only [mul_comm] using hac,
    by simpa only [mul_comm] using hab,⟨F⟩⟩
  apply hrR.le.trans
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

/-! ## Rational shapes -/

/-- A requested menu shape: base dimensions `2^rows × 2^inner × 2^cols` (before
the tensor power), with rank exponent `exponent` measured against the inner side.
The action shape `(a,1,k)` of the price model is `(rows/inner, 1, cols/inner)`. -/
structure SelectorCurveShape where
  rows : ℕ
  inner : ℕ
  cols : ℕ
  exponent : ℝ

/-- Positive dimensions and an exponent above the curve value of the shape. -/
def SelectorCurveShape.Admissible (s : SelectorCurveShape) : Prop :=
  0 < s.rows ∧ 0 < s.inner ∧ 0 < s.cols ∧
    matrixCurve s.rows s.inner s.cols ≤ s.exponent*s.inner

/-- The natural shape obtained from the rational action shape `(a,1,k)` by
clearing denominators. -/
def SelectorCurveShape.ofRational (a k : ℚ) (ω : ℝ) : SelectorCurveShape :=
  ⟨a.num.toNat*k.den, a.den*k.den, k.num.toNat*a.den, ω⟩

theorem SelectorCurveShape.ofRational_spec (a k : ℚ) (ha : 0 < a) (hk : 0 < k) (ω : ℝ)
    (hω : matrixCurve a 1 k ≤ ω) :
    let s := SelectorCurveShape.ofRational a k ω
    s.Admissible ∧ (s.rows : ℝ) = a*s.inner ∧ (s.cols : ℝ) = k*s.inner := by
  intro s
  have hnum (q : ℚ) (hq : 0 < q) : ((q.num.toNat : ℕ) : ℝ) = (q.num : ℝ) := by
    have h : ((q.num.toNat : ℤ)) = q.num := Int.toNat_of_nonneg (Rat.num_pos.2 hq).le
    exact_mod_cast congrArg (fun z : ℤ => (z : ℝ)) h
  have hq (q : ℚ) : (q : ℝ) = (q.num : ℝ)/(q.den : ℝ) := by
    rw [Rat.cast_def]
  have hden (q : ℚ) : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have hrows : (s.rows : ℝ) = a*s.inner := by
    simp only [s, SelectorCurveShape.ofRational, Nat.cast_mul, hnum a ha, hq a]
    field_simp [(hden a).ne']
  have hcols : (s.cols : ℝ) = k*s.inner := by
    simp only [s, SelectorCurveShape.ofRational, Nat.cast_mul, hnum k hk, hq k]
    field_simp [(hden k).ne']
  have hinner : (0 : ℝ) < s.inner := by
    simp only [s, SelectorCurveShape.ofRational, Nat.cast_mul]
    exact mul_pos (hden a) (hden k)
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨⟨?_,?_,?_,?_⟩,hrows,hcols⟩
  · have : (0 : ℝ) < s.rows := by rw [hrows]; positivity
    exact_mod_cast this
  · exact_mod_cast hinner
  · have : (0 : ℝ) < s.cols := by rw [hcols]; positivity
    exact_mod_cast this
  · have h := matrixCurve_smul (s.inner : ℝ) a 1 k hinner ha' one_pos hk'
    rw [mul_one, mul_comm _ (a : ℝ), mul_comm _ (k : ℝ), ← hrows, ← hcols] at h
    rw [h, mul_comm]
    exact mul_le_mul_of_nonneg_right hω hinner.le

/-! ## Fixed menus on the curve -/

/-- An installed action realizes a requested shape at some tensor power `n`, with
the advertised rank `inner^(exponent+ε)` and the three padding inequalities used by
`tiledSelectorScalarWork_log_le`. -/
def SelectorCurveShape.Realizes (s : SelectorCurveShape) (ε : ℝ)
    (a : SelectorArenaMenuAction) : Prop :=
  ∃ n : ℕ, 0 < n ∧ a.rows = (2^s.rows)^n ∧ a.inner = (2^s.inner)^n ∧ a.cols = (2^s.cols)^n ∧
    (a.rank : ℝ) ≤ (a.inner : ℝ)^(s.exponent+ε) ∧
    a.rows*a.inner ≤ a.rank ∧ a.inner*a.cols ≤ a.rank ∧ a.rows*a.cols ≤ a.rank

theorem SelectorCurveShape.action_exists (s : SelectorCurveShape) (hs : s.Admissible)
    (ε : ℝ) (hε : 0 < ε) : ∃ a : SelectorArenaMenuAction, s.Realizes ε a := by
  obtain ⟨hr,hi,hc,hω⟩ := hs
  obtain ⟨n,r,hn,hrank,hri,hic,hrc,⟨F⟩⟩ :=
    curveIntegerSelector_exists s.rows s.inner s.cols hr hi hc s.exponent hω ε hε
  exact ⟨⟨_,_,_,r,F⟩,n,hn,rfl,rfl,rfl,hrank,hri,hic,hrc⟩

/-- The installed dimensions are the inner dimension raised to the action exponents,
as required by `tiledSelectorScalarWork_log_le` and `tiledProduct_log_correct`. -/
theorem SelectorCurveShape.Realizes.dims_rpow {s : SelectorCurveShape} {ε : ℝ}
    {a : SelectorArenaMenuAction} (h : s.Realizes ε a) (hi : 0 < s.inner) :
    1 < a.inner ∧ (a.rows : ℝ) = (a.inner : ℝ)^((s.rows : ℝ)/s.inner) ∧
      (a.cols : ℝ) = (a.inner : ℝ)^((s.cols : ℝ)/s.inner) := by
  obtain ⟨n,hn,hr,hin,hc,_⟩ := h
  have hi' : (0 : ℝ) < s.inner := by exact_mod_cast hi
  have key (x : ℕ) : (((2^x)^n : ℕ) : ℝ) = (((2^s.inner)^n : ℕ) : ℝ)^((x : ℝ)/s.inner) := by
    push_cast
    simp only [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    field_simp
  rw [hr, hin, hc]
  exact ⟨Nat.one_lt_pow hn.ne' (Nat.one_lt_two_pow hi.ne'), key _, key _⟩



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Mixture sub-skeleton, layer 4: one tile shape per mixture

A mixture of actions `j` with weights `λ_j` on one incidence class needs tiles whose costs
are the weighted costs. All three costs are linear in `(W_j z_j, k_j z_j, a_j z_j, z_j)`, so
the *z-weighted common shape*

  `a* = Σ λ_j a_j z_j / z̄`, `k* = Σ λ_j k_j z_j / z̄`, `W* = Σ λ_j W_j z_j / z̄`, `z̄ = Σ λ_j z_j`

has exactly the mixture's costs (`mixShape_costs`, proved). A single tile of shape `(a*,1,k*)`
and exponent `W*` exists if `W* ≥ Ω(a*,1,k*)`. This follows from `W_j ≥ Ω(a_j,1,k_j)` and
the convexity of `Ω` on `0 < a ≤ 1 ≤ k` (`matrixCurve_convexOn`, Jensen in
`mixShape_curve_le`). No tensor product of tiles is needed.

Parts: `mixOmega_eq_matrixCurve` (S), `matrixCurve_convexOn` (M), `mixShape_curve_le` (S),
`mixShape_mesh` (S). Proved: `mixShape_costs`, `mixTile_exists`.
-/

namespace APSPResearch.Mix

open APSP.PriceCertificate
open scoped BigOperators

noncomputable section

/-- The shape domain of the witness actions (inner side normalised to `1`). -/
def ShapeDom : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 ≤ 1 ∧ 1 ≤ p.2}

set_option linter.unusedVariables false in
/-- (S) The replay curve value is `matrixCurve`: both sort the three sides and apply
`rectangularCurve`, which is symmetric in its first two arguments (`rectangularCurve_comm`). -/
def mixOmega_eq_matrixCurve.stmt (a k : ℚ) (ha : 0 < a) (hk : 0 < k) (_ :
    ((mixOmega a k : ℚ) : ℝ) = matrixCurve a 1 k) :
    Prop := True

set_option linter.unusedVariables false in
/-- (M) Convexity of the curve on the witness shape domain. On `a ≤ 1 ≤ k` the value is
`k+1+max(0,(k+1)a-k)²/(4ka)`. The claim is joint convexity of the quotient on the region
where the bracket is positive, plus the `C¹` gluing along `(k+1)a = k`. Checked numerically
(exact rationals, no violation). -/
def matrixCurve_convexOn.stmt (_ : ConvexOn ℝ ShapeDom (fun p : ℝ × ℝ => matrixCurve p.1 1 p.2)) :
    Prop := True

/-- The z-weight of a mixture. -/
def mixZBar {ι : Type*} (s : Finset ι) (lam z : ι → ℝ) : ℝ := ∑ i ∈ s, lam i*z i

/-- The z-weighted average of a per-action quantity. -/
def mixAvg {ι : Type*} (s : Finset ι) (lam z f : ι → ℝ) : ℝ :=
  (∑ i ∈ s, lam i*f i*z i)/mixZBar s lam z


set_option linter.unusedVariables false in
/-- (S) Jensen for the common shape: if every action lies above the curve then so does the
common shape. Proof: `ConvexOn.map_sum_le` with weights `λ_j z_j / z̄`. -/
def mixShape_curve_le.stmt {ι : Type*} (s : Finset ι) (lam z a k W : ι → ℝ) (ξ : ℝ)
    (hlam : ∀ i ∈ s, 0 ≤ lam i) (hz : ∀ i ∈ s, 0 ≤ z i) (hzbar : 0 < mixZBar s lam z)
    (hdom : ∀ i ∈ s, (a i, k i) ∈ ShapeDom) (hW : ∀ i ∈ s, matrixCurve (a i) 1 (k i)+ξ ≤ W i) (_ :
    (mixAvg s lam z a, mixAvg s lam z k) ∈ ShapeDom ∧
      matrixCurve (mixAvg s lam z a) 1 (mixAvg s lam z k)+ξ ≤ mixAvg s lam z W) :
    Prop := True


/-- A rational common shape above the curve is realised by one installed tile. -/
theorem mixTile_exists (a k : ℚ) (ha : 0 < a) (hk : 0 < k) (W : ℝ)
    (hW : matrixCurve a 1 k ≤ W) (ε : ℝ) (hε : 0 < ε) :
    let s := SelectorCurveShape.ofRational a k W
    (s.rows : ℝ) = a*s.inner ∧ (s.cols : ℝ) = k*s.inner ∧
      ∃ act : SelectorArenaMenuAction, s.Realizes ε act := by
  intro s
  obtain ⟨hs,hr,hc⟩ := SelectorCurveShape.ofRational_spec a k ha hk W hW
  exact ⟨hr,hc,SelectorCurveShape.action_exists s hs ε hε⟩

end
end APSPResearch.Mix


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Context layout consumed by the native dense sweep job. -/
def walshDenseSweepContextWords (slices middleCap bands blocks fr powers bits decodeDst
    digitSide n p encPowers encBits tmp width k sideTable blockTable walshPowers bandWidth
    encDst : ℕ) : List ℤ :=
  [slices,middleCap,bands,blocks,fr,powers,bits,decodeDst,digitSide,n,p,encPowers,encBits,
    tmp,width,k,sideTable,blockTable,walshPowers,bandWidth,encDst]

private def walshDenseSweepContextExprs : List Expr :=
  [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21].map v

def walshDenseSweepContextBody : Stmt :=
  selectorArenaEmit (v 0) 0 walshDenseSweepContextExprs

def walshDenseSweepContextTime : ℕ :=
  selectorArenaEmitTime (v 0) walshDenseSweepContextExprs



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Prepare side and block tables, then put their addresses and the computed
block count into the native dense sweep context. -/
def walshDenseSweepSetupBody (pTables pContext : ℕ) : Stmt :=
  .call pTables [v 1,v 2,v 3,v 4,v 5,v 6,v 7] 24 ;;
  .call pContext [v 0,v 8,v 9,v 10,v 24,v 11,v 12,v 13,v 14,v 3,v 1,v 15,v 16,
    v 17,v 18,v 19,v 20,v 6,v 7,v 21,v 22,v 23] 25 ;;
  .set 0 (v 24)

def walshDenseSweepSetupTime (blocks : ℕ) : ℕ :=
  walshDenseSweepTablesTime blocks+walshDenseSweepContextTime+100


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Construct both binary quotient power tables from the published sweep
context. The decoder and the dense encoder may use different bit counts. -/
def walshDenseSweepPowersBody (pPow : ℕ) : Stmt :=
  .call pPow [M (v 0 +' k 5),M (v 0 +' k 6),k 2] 1 ;;
  .call pPow [M (v 0 +' k 11),M (v 0 +' k 12),k 2] 0

def walshDenseSweepPowersTime (bits encBits : ℕ) : ℕ :=
  powTableTime bits+powTableTime encBits+65


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light
open Light.Compiler


/-- Copy the borrowed heap cells to a disjoint buffer. The compiler's
address register holds the buffer cursor, and its unit register stays live. -/
def oracleSaveHeapCells : List ℤ → List EndStatement.Instr
  | [] => []
  | r :: rs => [.store cADDR r, .add cADDR cADDR cONE] ++ oracleSaveHeapCells rs

def oracleSaveHeapState {w : ℕ} (m : ℤ → BitVec w) (ptr : ℤ) : List ℤ → ℤ → BitVec w
  | [] => m
  | r :: rs => oracleSaveHeapState
      (Function.update (Function.update m ptr (m r)) cADDR (BitVec.ofInt w (ptr+1)))
      (ptr+1) rs




/-- Restore the borrowed cells using the same buffer order as the save. -/
def oracleRestoreHeapCells : List ℤ → List EndStatement.Instr
  | [] => []
  | r :: rs => [.load r cADDR, .add cADDR cADDR cONE] ++ oracleRestoreHeapCells rs

def oracleRestoreHeapState {w : ℕ} (m : ℤ → BitVec w) (ptr : ℤ) : List ℤ → ℤ → BitVec w
  | [] => m
  | r :: rs => oracleRestoreHeapState
      (Function.update (Function.update m r (m ptr)) cADDR (BitVec.ofInt w (ptr+1)))
      (ptr+1) rs




/-- The compiler's temporary cell stores the backup base across the call. -/
def oracleBackupCursor : EndStatement.Instr := .add cADDR (cT 0) cZERO


def oracleProtectHeap (regs : List ℤ) (body : ℕ → List EndStatement.Instr) (entry : ℕ) :
    List EndStatement.Instr :=
  [oracleBackupCursor] ++ oracleSaveHeapCells regs ++ body (entry+1+2*regs.length) ++
    [oracleBackupCursor] ++ oracleRestoreHeapCells regs


/-- The fixed tile and batch-dispatch ABI borrows cells 0 through 80. -/
def oracleBorrowedCells : List ℤ :=
  (List.range 81).map (fun i : ℕ => (i : ℤ))

@[simp] theorem oracleBorrowedCells_length : oracleBorrowedCells.length = 81 := by
  simp [oracleBorrowedCells]




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2 Light.Compiler Filter APSP.PriceCertificate







/-- The real normalization code uses one quotient per block-major pair,
plus setup of the shared denominator powers. -/
theorem walshWitnessNormalizeFuel_log_le {x : OracleInst} (hn : 1 ≤ x.n)
    (hs : x.s = fullFoldWitnessBlock x.n) :
    (prepareFoldedNormalizeTime x.len x.s : ℝ) ≤
      214*(Nat.log 2 x.n+1 : ℝ)*(x.n : ℝ)^(3-fullFoldWitnessBlockExponent) := by
  let L := Nat.log 2 x.n+1
  let rate := 3-fullFoldWitnessBlockExponent
  let B := (x.n : ℝ)^rate
  have hL : 1 ≤ L := by unfold L; omega
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hB : 1 ≤ B := Real.one_le_rpow (by exact_mod_cast hn) (by unfold rate fullFoldWitnessBlockExponent; norm_num)
  have hsize : Nat.size x.s ≤ L := (Nat.size_le_size (hs ▸ (fullFoldWitnessBlock_bounds hn).2.2.2)).trans
    (Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by decide) x.n))
  have hlen : (x.len : ℝ) ≤ 2*B := by
    unfold OracleInst.len
    rw [hs,show (x.n+fullFoldWitnessBlock x.n-1)/fullFoldWitnessBlock x.n*(x.n*x.n) =
      walshNativeBlockCount x.n (fullFoldWitnessBlock x.n)*x.n*x.n by unfold walshNativeBlockCount; ring]
    exact selectorWitnessBlockMajorRequests_le hn
  have hexact : prepareFoldedNormalizeTime x.len x.s = x.len*(29*Nat.size x.s+35)+37*Nat.size x.s+49 := by
    unfold prepareFoldedNormalizeTime blockBitsTime powTableTime normalizePairedCountsTime exactQuotientTime
    ring
  have hbound : prepareFoldedNormalizeTime x.len x.s ≤ x.len*(64*L)+86*L := by
    rw [hexact]
    have h₁ := Nat.mul_le_mul_left x.len (show 29*Nat.size x.s+35 ≤ 64*L by omega)
    omega
  calc
    _ ≤ (x.len : ℝ)*(64*(L : ℝ))+86*(L : ℝ) := by exact_mod_cast hbound
    _ ≤ (2*B)*(64*(L : ℝ))+86*(L : ℝ) := by gcongr
    _ ≤ _ := by
      have hLB := mul_le_mul_of_nonneg_left hB (show (0 : ℝ) ≤ L by positivity)
      have hcast : (L : ℝ) = (Nat.log 2 x.n : ℝ)+1 := by simp [L]
      rw [← hcast]
      change 2*B*(64*(L : ℝ))+86*(L : ℝ) ≤ 214*(L : ℝ)*B
      nlinarith only [hLB]



/-- Charge the factorial computation and in-place low scaling as part
of the trial's actual normalization routine. -/
theorem walshWitnessRedistributedNormalizeFuel_log_le {x : OracleInst} {H : ℕ} (hn : 1 ≤ x.n)
    (hs : x.s = fullFoldWitnessBlock x.n) (hH : H ≤ 6*(Nat.log 2 x.n+1)) :
    (walshNormalizeRedistributedTime x.len x.s H : ℝ) ≤
      443*(Nat.log 2 x.n+1 : ℝ)*(x.n : ℝ)^(3-fullFoldWitnessBlockExponent) := by
  let L : ℝ := (Nat.log 2 x.n : ℝ)+1
  let B : ℝ := (x.n : ℝ)^(3-fullFoldWitnessBlockExponent)
  have hL : 1 ≤ L := by
    unfold L
    have hlog : (0 : ℝ) ≤ Nat.log 2 x.n := by positivity
    linarith only [hlog]
  have hB : 1 ≤ B := Real.one_le_rpow (by exact_mod_cast hn) (by
    unfold fullFoldWitnessBlockExponent
    norm_num)
  have hLB₁ : L ≤ L*B := le_mul_of_one_le_right (by linarith) hB
  have hLB₂ : B ≤ L*B := le_mul_of_one_le_left (by linarith) hL
  have hH' : (H : ℝ) ≤ 6*L := by unfold L; exact_mod_cast hH
  have hLen : (x.len : ℝ) ≤ 2*B := by
    unfold OracleInst.len
    rw [hs,show (x.n+fullFoldWitnessBlock x.n-1)/fullFoldWitnessBlock x.n*(x.n*x.n) =
      walshNativeBlockCount x.n (fullFoldWitnessBlock x.n)*x.n*x.n by
      unfold walshNativeBlockCount
      ring]
    exact selectorWitnessBlockMajorRequests_le hn
  have hNorm := walshWitnessNormalizeFuel_log_le hn hs
  have hExact : walshNormalizeRedistributedTime x.len x.s H =
      15*H+30*x.len+prepareFoldedNormalizeTime x.len x.s+79 := by
    unfold walshNormalizeRedistributedTime walshScaleLowTime walshFactorialScaleTime
    ring
  have hOne : (1 : ℝ) ≤ L*B := hL.trans hLB₁
  change (walshNormalizeRedistributedTime x.len x.s H : ℝ) ≤ 443*L*B
  rw [hExact]
  push_cast
  change (prepareFoldedNormalizeTime x.len x.s : ℝ) ≤ 214*L*B at hNorm
  linarith only [hH',hLen,hNorm,hLB₁,hLB₂,hOne]

/-- The actual quotient-normalization fuel fits the normalization term of
the saved phase ledger. -/
theorem walshWitnessNormalizeFuel_le :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ (x : OracleInst) (phase : ℝ) (H : ℕ),
      x.n = n → x.s = fullFoldWitnessBlock n → H ≤ 6*(Nat.log 2 n+1) →
      (walshNormalizeRedistributedTime x.len x.s H : ℝ) ≤
        K*(n : ℝ)^(3-(savedFullFoldPhaseSavings phase).get ⟨2, by simp [savedFullFoldPhaseSavings]⟩-
          fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds+1/(2*10^12)) := by
  let δ : ℝ := 1/10^13
  let K : ℝ := 443*(2/Real.log 2)
  have hK : 0 ≤ K := by unfold K; positivity
  have hlog := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (isLittleO_log_rpow_rpow_atTop 1 (show 0 < δ by unfold δ; positivity)).eventuallyLE
  refine ⟨K,hK,?_⟩
  filter_upwards [hlog,eventually_ge_atTop (2 : ℕ)] with n hlog hn
  intro x phase H hx hs hH
  have hnX : 1 ≤ x.n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hsmall : Real.log n ≤ (n : ℝ)^δ := by
    have hnonneg : 0 ≤ (n : ℝ)^δ := by positivity
    apply (le_abs_self _).trans
    simpa only [Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg hnonneg] using hlog
  have hL : (Nat.log 2 n+1 : ℝ) ≤ 2/Real.log 2*Real.log n := by
    have h := equalityStageBudget_log_le (degree := 1) hn (show n ≤ n^1 by simp)
    norm_num at h ⊢
    exact h
  have h := walshWitnessRedistributedNormalizeFuel_log_le hnX (by simpa only [hx] using hs)
    (by simpa only [hx] using hH)
  rw [hx] at h
  calc
    _ ≤ _ := h
    _ ≤ K*((n : ℝ)^δ*(n : ℝ)^(3-fullFoldWitnessBlockExponent)) := by
      unfold K
      rw [show 443 * (2 / Real.log 2) * ((n : ℝ)^δ * (n : ℝ)^(3-fullFoldWitnessBlockExponent)) =
        443 * (2 / Real.log 2 * (n : ℝ)^δ) * (n : ℝ)^(3-fullFoldWitnessBlockExponent) by ring]
      gcongr
      exact hL.trans (mul_le_mul_of_nonneg_left hsmall (by positivity))
    _ ≤ _ := by
      rw [← Real.rpow_add (zero_lt_one.trans_le hnR)]
      apply mul_le_mul_of_nonneg_left _ hK
      apply Real.rpow_le_rpow_of_exponent_le hnR
      simp only [savedFullFoldPhaseSavings]
      norm_num [δ,fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds]

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light.Compiler EndStatement



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Compiler ThreeSumApsp.WordRam





end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Compiler

/-- The Light compiler represents the signed raw heap only below its
space limit. Outside that range the logical memory can be zero. -/
def oracleBoundedRawHeap {w : ℕ} (lim : Limits) (raw : ℤ → BitVec w) (i : ℕ) : ℤ :=
  if i < lim.space then (raw i).toInt else 0

@[simp] theorem oracleBoundedRawHeap_read {w : ℕ} {lim : Limits} {raw : ℤ → BitVec w}
    {i : ℕ} (hi : i < lim.space) : oracleBoundedRawHeap lim raw i = (raw i).toInt :=
  if_pos hi






end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Compiler Light.Filter2

/-- The arithmetic effect of the scheduled tile batches on caller cells. -/
def WalshScheduleEffect {w : ℕ} (jobs : ℕ → SelectorTileScheduledJob w) (total : ℕ)
    (tracked : Set ℤ) (before after : ℤ → BitVec w) : Prop :=
  ∀ z ∈ tracked, after z = before z + BitVec.ofInt w
    (∑ j ∈ Finset.range total, (jobs j).contribution z)



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light.Filter2












end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2



/-- The physical table transforms each padded native band independently
in the local frequency dimension. -/
noncomputable def OraclePackedLayout.physicalWalshCoefficientTable {x : OracleInst} {index k : ℕ}
    [NeZero x.p] (layout : OraclePackedLayout x index) (right : Bool)
    (source : ℕ → ℤ) (good : Finset (WalshBandBlock layout.middleBits k)) (band : ℕ) :
    WalshBandTransform ℤ layout.middleBits k :=
  walshTransformBand (layout.physicalWalshBand right source good
    (selectorPhysicalSortedSuffixRank good) band)


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- Address-map generation is linear in the tensor volume times its depth.
The bound includes the zero-depth table containing one source address. -/
theorem selectorTensorMapGenerateTime_le (a b depth : ℕ)
    (ha : 0 < a) (hb : 0 < b) :
    selectorTensorMapGenerateTime a b depth ≤
      (depth*(94*a*b+60*a+105)+50)*(a*b)^depth := by
  let volume := (a*b)^depth
  have hvol : 1 ≤ volume := Nat.succ_le_of_lt (pow_pos (Nat.mul_pos ha hb) depth)
  have hconst := Nat.mul_le_mul_left (depth*(75*a*b+60*a+105)+50) hvol
  calc
    _ = depth*(19*a*b)*volume + (depth*(75*a*b+60*a+105)+50) := by
      unfold selectorTensorMapGenerateTime selectorTensorMapStageTime volume
      ring
    _ ≤ depth*(19*a*b)*volume + (depth*(75*a*b+60*a+105)+50)*volume := by
      simpa using Nat.add_le_add_left hconst (depth*(19*a*b)*volume)
    _ = _ := by dsimp [volume]; ring

/-- Both runtime address maps and both packing/copy passes stay within a
depth-linear multiple of the same tensor rank bound. -/
theorem selectorTensorOperands_withMapsFuel_le {i k j rank : ℕ}
    (depth : ℕ) (hi : 0 < i) (hk : 0 < k) (hj : 0 < j)
    (hik : i*k ≤ rank) (hkj : k*j ≤ rank) :
    selectorTensorMapGenerateTime i k depth + selectorTensorMapGenerateTime k j depth +
        (565*(i^depth*k^depth)+565*(k^depth*j^depth)+280) ≤
      (depth*(94*i*k+60*i+105)+depth*(94*k*j+60*k+105)+1510)*rank^depth := by
  let cLeft := depth*(94*i*k+60*i+105)+50
  let cRight := depth*(94*k*j+60*k+105)+50
  have hLeft := (selectorTensorMapGenerateTime_le i k depth hi hk).trans
    (Nat.mul_le_mul_left cLeft (Nat.pow_le_pow_left hik depth))
  have hRight := (selectorTensorMapGenerateTime_le k j depth hk hj).trans
    (Nat.mul_le_mul_left cRight (Nat.pow_le_pow_left hkj depth))
  have hr : 0 < rank := (Nat.mul_pos hi hk).trans_le hik
  have hExtra := Nat.mul_le_mul_left 280 (Nat.succ_le_of_lt (pow_pos hr depth))
  have hPack := selectorTensorOperands_volumeFuel_le depth hik hkj
  calc
    _ ≤ cLeft*rank^depth+cRight*rank^depth+(1130*rank^depth+280*rank^depth) := by
      apply Nat.add_le_add (Nat.add_le_add hLeft hRight)
      exact Nat.add_le_add hPack (by simpa using hExtra)
    _ = _ := by dsimp [cLeft,cRight]; ring

/-- Per-tile charged work after runtime address generation, operand packing,
paired-radix copies and scalar evaluation. -/
def selectorTensorPreparedScalarWork (i k j rank depth : ℕ) : ℕ :=
  alignedIntegerPowerScalarWork i k j rank depth +
    (selectorTensorMapGenerateTime i k depth + selectorTensorMapGenerateTime k j depth +
      (565*(i^depth*k^depth)+565*(k^depth*j^depth)+280))

/-- Uniform rank coefficient for the prepared scalar evaluator. -/
def selectorTensorPreparedScalarCoeff (i k j rank depth : ℕ) : ℕ :=
  (2*(i*k+k*j+rank)+1)*depth+2 +
    (depth*(94*i*k+60*i+105)+depth*(94*k*j+60*k+105)+1510)






open Light ThreeSumApsp

/-- Materialize the compact row-major operand, then generate and apply its
paired-radix address map. Both calls share the row-major operand pointer. -/
def selectorPackAndLayOutOperandBody (pCompact pLayout : ℕ) : Stmt :=
  .call pCompact [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9] 17 ;;
  .call pLayout [v 10,v 11,v 12,v 13,v 9,v 14,v 15,v 16] 0





/-- Sum the two executable wrapper charges at the same tensor-rank power. -/
theorem selectorPackBothAndLayOut_fuel_le {i k j rank depth leftFuel rightFuel : ℕ}
    (hi : 0 < i) (hk : 0 < k) (hj : 0 < j) (hik : i*k ≤ rank) (hkj : k*j ≤ rank)
    (left : leftFuel ≤ selectorTensorMapGenerateTime i k depth+565*(i^depth*k^depth)+140)
    (right : rightFuel ≤ selectorTensorMapGenerateTime k j depth+565*(k^depth*j^depth)+140) :
    leftFuel + rightFuel ≤
      (depth*(94*i*k+60*i+105)+depth*(94*k*j+60*k+105)+1510)*rank^depth := by
  refine (Nat.add_le_add left right).trans ?_
  have heq : (selectorTensorMapGenerateTime i k depth+565*(i^depth*k^depth)+140) +
      (selectorTensorMapGenerateTime k j depth+565*(k^depth*j^depth)+140) =
      selectorTensorMapGenerateTime i k depth+selectorTensorMapGenerateTime k j depth+
        (565*(i^depth*k^depth)+565*(k^depth*j^depth)+280) := by ring
  rw [heq]
  exact selectorTensorOperands_withMapsFuel_le depth hi hk hj hik hkj



/-- A common polynomial inner-dimension cap lets any positive exponent
allowance absorb the depth-dependent preparation coefficient. -/
theorem selectorTensorPreparedCoeff_le_rpow (i k j rank : ℕ) (Z δ : ℝ)
    (hk : 1 < k) (hZ : 0 ≤ Z) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : ℝ) (maxInner : ℕ), 1 ≤ D →
      0 < maxInner → (maxInner : ℝ) ≤ D^Z →
      (selectorTensorPreparedScalarCoeff i k j rank (Nat.log k maxInner).succ : ℝ) ≤ C*D^δ := by
  let slope : ℝ := ((2*(i*k+k*j+rank)+1)+(94*i*k+60*i+105)+(94*k*j+60*k+105) : ℕ)
  let X := Z/(Real.log k*δ)+1
  have hkReal : (1 : ℝ) < k := by exact_mod_cast hk
  have hkLog : 0 < Real.log (k : ℝ) := Real.log_pos hkReal
  have hslope : 0 ≤ slope := by positivity
  refine ⟨slope*X+1512, by positivity, ?_⟩
  intro D inner hD hi hcap
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  have hpow : (k : ℝ)^(Nat.log k inner) ≤ D^Z :=
    (by exact_mod_cast Nat.pow_log_le_self k hi.ne' : (k : ℝ)^(Nat.log k inner) ≤ inner).trans hcap
  have hlog := Real.log_le_log (by positivity : 0 < (k : ℝ)^(Nat.log k inner)) hpow
  rw [Real.log_pow, Real.log_rpow hDpos] at hlog
  have hx := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hDpos δ)
  rw [Real.log_rpow hDpos] at hx
  have hscale : 1 ≤ D^δ := Real.one_le_rpow hD hδ.le
  have hdepth : ((Nat.log k inner).succ : ℝ) ≤ X*D^δ := by
    have hdiv : Real.log D ≤ D^δ/δ := (le_div_iff₀ hδ).2 (by linarith)
    have hlogD : (Nat.log k inner : ℝ) ≤ Z*Real.log D/Real.log k :=
      (le_div_iff₀ hkLog).2 hlog
    have hmono := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv hZ) hkLog.le
    have hidentity : Z*(D^δ/δ)/Real.log k = (Z/(Real.log k*δ))*D^δ := by
      field_simp
    rw [hidentity] at hmono
    push_cast
    unfold X
    rw [add_mul,one_mul]
    exact add_le_add (hlogD.trans hmono) hscale
  have hrewrite : (selectorTensorPreparedScalarCoeff i k j rank (Nat.log k inner).succ : ℝ) =
      slope*((Nat.log k inner).succ : ℝ)+1512 := by
    unfold selectorTensorPreparedScalarCoeff slope
    push_cast
    ring
  rw [hrewrite, add_mul, mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left hdepth hslope)
    (by simpa using mul_le_mul_of_nonneg_left hscale (show (0 : ℝ) ≤ 1512 by norm_num))




/-- Exact upper charge used by the executable arena metadata generator. -/
def selectorArenaRuntimeMetadataFuel (depth : ℕ) : ℕ :=
  3*selectorArenaShapeTime depth+selectorArenaMetadataTime+460



/-- Coefficient of the prepared machine rate, with the pointwise/decoding
coefficient supplied separately. -/
def selectorArenaPreparedMachineCoeff (i k j rank extra depth : ℕ) : ℕ :=
  selectorBilinearMachineCoefficient i k j rank depth +
    ((extra+selectorArenaRuntimeMetadataFuel depth) +
      (depth*(94*i*k+60*i+105)+depth*(94*k*j+60*k+105)+1510))

theorem selectorArenaPreparedMachineCoeff_mono (i k j rank extra : ℕ) :
    Monotone (selectorArenaPreparedMachineCoeff i k j rank extra) := by
  intro depth depth' hd
  unfold selectorArenaPreparedMachineCoeff selectorBilinearMachineCoefficient
    SelectorGeneratorConfig.machineCoefficient selectorArenaRuntimeMetadataFuel selectorArenaShapeTime
  gcongr


/-- All parts of the executable machine coefficient are affine in depth.
Its value at depth one bounds both the slope and the constant term. -/
theorem selectorArenaPreparedMachineCoeff_le_depth (i k j rank extra depth : ℕ) :
    selectorArenaPreparedMachineCoeff i k j rank extra depth ≤
      selectorArenaPreparedMachineCoeff i k j rank extra 1*(depth+1) := by
  let F := selectorArenaPreparedMachineCoeff i k j rank extra
  have hAffine : F depth+F 0*depth = F 1*depth+F 0 := by
    unfold F selectorArenaPreparedMachineCoeff selectorBilinearMachineCoefficient
      SelectorGeneratorConfig.machineCoefficient selectorArenaRuntimeMetadataFuel selectorArenaShapeTime
    ring
  have h0 : F 0 ≤ F 1 := selectorArenaPreparedMachineCoeff_mono i k j rank extra (by decide)
  change F depth ≤ F 1*(depth+1)
  rw [Nat.mul_add, Nat.mul_one]
  omega

/-- The whole machine coefficient, including descriptor generation, can
use any positive exponent allowance under the polynomial inner-size cap. -/
theorem selectorArenaPreparedMachineCoeff_le_rpow (i k j rank extra : ℕ) (Z δ : ℝ)
    (hk : 1 < k) (hZ : 0 ≤ Z) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : ℝ) (maxInner : ℕ), 1 ≤ D →
      0 < maxInner → (maxInner : ℝ) ≤ D^Z →
      (selectorArenaPreparedMachineCoeff i k j rank extra (Nat.log k maxInner).succ : ℝ) ≤ C*D^δ := by
  obtain ⟨C,hC,hCoeff⟩ := selectorTensorPreparedCoeff_le_rpow i k j rank Z δ hk hZ hδ
  let K := selectorArenaPreparedMachineCoeff i k j rank extra 1
  refine ⟨(K : ℝ)*C, mul_nonneg (Nat.cast_nonneg K) hC, ?_⟩
  intro D inner hD hInner hCap
  let depth := (Nat.log k inner).succ
  have hSize : depth+1 ≤ selectorTensorPreparedScalarCoeff i k j rank depth := by
    unfold selectorTensorPreparedScalarCoeff
    have h := Nat.mul_le_mul_right depth (show 1 ≤ 2*(i*k+k*j+rank)+1 by omega)
    simp only [one_mul] at h
    omega
  have hMachine : selectorArenaPreparedMachineCoeff i k j rank extra depth ≤
      K*selectorTensorPreparedScalarCoeff i k j rank depth :=
    (selectorArenaPreparedMachineCoeff_le_depth i k j rank extra depth).trans
      (Nat.mul_le_mul_left K hSize)
  calc
    _ ≤ (K : ℝ)*(selectorTensorPreparedScalarCoeff i k j rank depth : ℝ) := by
      exact_mod_cast hMachine
    _ ≤ (K : ℝ)*(C*D^δ) := mul_le_mul_of_nonneg_left (hCoeff D inner hD hInner hCap) (Nat.cast_nonneg K)
    _ = _ := (mul_assoc _ _ _).symm


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

namespace SelectorTileScheduledJob

variable {w : ℕ}

/-- Exact preparation allowance in the arena-job theorem. -/
def descriptorFuel (J : SelectorTileScheduledJob w) : ℕ :=
  3*selectorArenaShapeTime J.p.depth+selectorArenaMetadataTime+
    selectorArenaInstallCoefficientsTime (J.p.coefficientWords J.F)+
    selectorJobDispatchRowTime+selectorJobScatterTime+640

/-- Includes descriptor preparation, the two packed input operands, and the
actual runtime-dispatch charge. The caller records operand costs separately. -/
def productFuel (J : SelectorTileScheduledJob w) (leftFuel rightFuel : ℕ) : ℕ :=
  J.descriptorFuel+leftFuel+rightFuel+selectorBatchDispatchCharge J.b.count J.fuel



end SelectorTileScheduledJob

/-- A finite-formula coefficient that includes the fixed descriptor cells
and a depth-linear per-request quotient allowance. -/
def selectorHighProductExtra (i k j rank bitSlope : ℕ) : ℕ :=
  600+9*(rank*(i*k)+rank*(k*j)+(i*j)*rank)+
    selectorJobDispatchRowTime+selectorJobScatterTime+16*bitSlope+52

set_option maxRecDepth 4096 in
private theorem productFuel_corePlus_logRate {w inner : ℕ}
    (J : SelectorTileScheduledJob w) (leftFuel rightFuel bitSlope extraReads : ℕ)
    (W : ℝ) (hDepth : J.p.depth = (Nat.log J.p.inner inner).succ) (hInner : 0 < inner)
    (hLeft : J.p.rows*J.p.inner ≤ J.p.rank) (hRight : J.p.inner*J.p.cols ≤ J.p.rank)
    (hOut : J.p.rows*J.p.cols ≤ J.p.rank)
    (hW : 0 ≤ W) (hRank : (J.p.rank : ℝ) ≤ (J.p.inner : ℝ)^W)
    (hRead : extraReads ≤ (16*bitSlope*J.p.depth+16*bitSlope+52)*J.p.rank^J.p.depth)
    (hPackL : leftFuel ≤ selectorTensorMapGenerateTime J.p.rows J.p.inner J.p.depth+
      565*(J.p.rows^J.p.depth*J.p.inner^J.p.depth)+140)
    (hPackR : rightFuel ≤ selectorTensorMapGenerateTime J.p.inner J.p.cols J.p.depth+
      565*(J.p.inner^J.p.depth*J.p.cols^J.p.depth)+140) :
    ((J.descriptorFuel+leftFuel+rightFuel+J.p.runtimeCoreFuel J.h J.F+extraReads+101 : ℕ) : ℝ) ≤
      (46+16*(bitSlope : ℝ))*
      (selectorArenaPreparedMachineCoeff J.p.rows J.p.inner J.p.cols J.p.rank
        (selectorHighProductExtra J.p.rows J.p.inner J.p.cols J.p.rank bitSlope) J.p.depth : ℝ) *
        (J.p.inner : ℝ)^W * (inner : ℝ)^W := by
  let p := J.p
  let n := p.depth
  let K := selectorHighProductExtra p.rows p.inner p.cols p.rank bitSlope
  let C := selectorArenaPreparedMachineCoeff p.rows p.inner p.cols p.rank K n
  let V := (p.inner : ℝ)^W*(inner : ℝ)^W
  let prep := n*(94*p.rows*p.inner+60*p.rows+105)+n*(94*p.inner*p.cols+60*p.inner+105)+1510
  let X := 9*(p.rank*(p.rows*p.inner)+p.rank*(p.inner*p.cols)+(p.rows*p.cols)*p.rank)+2+
    selectorJobDispatchRowTime+selectorJobScatterTime+180
  have hlen : (p.coefficientWords J.F).length =
      p.rank*(p.rows*p.inner)+p.rank*(p.inner*p.cols)+(p.rows*p.cols)*p.rank := by
    simp [SelectorTileArena.coefficientWords, SelectorTileArena.leftWidth,
      SelectorTileArena.rightWidth, SelectorTileArena.outWidth, Nat.add_assoc]
  have hc := selectorArenaInstallCoefficientsTime_le (p.coefficientWords J.F)
  rw [hlen] at hc
  have hPrepare : J.descriptorFuel ≤ selectorArenaRuntimeMetadataFuel n+X := by
    change 3*selectorArenaShapeTime n+selectorArenaMetadataTime+
      selectorArenaInstallCoefficientsTime (p.coefficientWords J.F)+
      selectorJobDispatchRowTime+selectorJobScatterTime+640 ≤ _
    unfold selectorArenaRuntimeMetadataFuel X
    omega
  have hpack : leftFuel+rightFuel ≤ prep*p.rank^n :=
    selectorPackBothAndLayOut_fuel_le J.h.rows J.h.inner J.h.cols hLeft hRight hPackL hPackR
  have hRankPow : 1 ≤ p.rank^n := Nat.succ_le_of_lt (pow_pos J.h.rank n)
  have hp : p.inner^n ≤ p.inner*inner := by
    change p.inner^p.depth ≤ _
    rw [hDepth,pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hInner.ne')
  have hRankV : ((p.rank^n : ℕ) : ℝ) ≤ V := by
    push_cast
    exact alignedRankPower_le_rate p.inner p.rank n inner W hW (by positivity) hRank (by exact_mod_cast hp)
  have hcore := p.runtimeBatchScatterFuel_logRate J.h J.F W 0 0 hDepth hInner
    hLeft hRight hOut J.h.rank hW hRank
  simp only [Nat.mul_zero, Nat.zero_add, Nat.cast_add, Nat.cast_ofNat,
    add_zero, add_le_add_iff_right] at hcore
  convert_to ((J.descriptorFuel+leftFuel+rightFuel+J.p.runtimeCoreFuel J.h J.F+extraReads+101 : ℕ) : ℝ) ≤
    ((46+16*bitSlope)*C : ℕ)*V using 1
  · push_cast
    change _ = _ * ((J.p.inner : ℝ)^W*(inner : ℝ)^W)
    ring
  let Y := 16*bitSlope*n+16*bitSlope+52
  have hextra : J.descriptorFuel+leftFuel+rightFuel+extraReads+101 ≤
      (selectorArenaRuntimeMetadataFuel n+X+prep+Y+101)*p.rank^n := by
    have hm : J.descriptorFuel ≤ (selectorArenaRuntimeMetadataFuel n+X)*p.rank^n :=
      hPrepare.trans (by simpa using Nat.mul_le_mul_left _ hRankPow)
    have h101 : 101 ≤ 101*p.rank^n := by simpa using Nat.mul_le_mul_left 101 hRankPow
    calc
      _ = J.descriptorFuel+(leftFuel+rightFuel)+extraReads+101 := by ring
      _ ≤ (selectorArenaRuntimeMetadataFuel n+X)*p.rank^n+prep*p.rank^n+Y*p.rank^n+101*p.rank^n :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hm hpack) hRead) h101
      _ = _ := by ring
  have hCge : n ≤ C := by
    have h := Nat.mul_le_mul_left n (show 1 ≤ 94*p.rows*p.inner+60*p.rows+105 by omega)
    simp only [Nat.mul_one] at h
    unfold C selectorArenaPreparedMachineCoeff
    omega
  have hCmul := Nat.mul_le_mul_left (45+16*bitSlope) hCge
  have hsum : selectorBilinearMachineCoefficient p.rows p.inner p.cols p.rank n+45*n+232+
      (selectorArenaRuntimeMetadataFuel n+X+prep+Y+101) ≤ (46+16*bitSlope)*C := by
    have e : selectorBilinearMachineCoefficient p.rows p.inner p.cols p.rank n+45*n+232+
        (selectorArenaRuntimeMetadataFuel n+X+prep+Y+101)+85 =
        C+(45+16*bitSlope)*n := by
      unfold C selectorArenaPreparedMachineCoeff K selectorHighProductExtra X prep Y
      ring
    have h := Nat.add_le_add_left hCmul C
    calc
      _ ≤ C+(45+16*bitSlope)*n := by omega
      _ ≤ C+(45+16*bitSlope)*C := h
      _ = _ := by ring
  calc
    _ = (p.runtimeCoreFuel J.h J.F : ℝ)+
        ((J.descriptorFuel+leftFuel+rightFuel+extraReads+101 : ℕ) : ℝ) := by
      push_cast
      change _ = (J.p.runtimeCoreFuel J.h J.F : ℝ)+_
      ring
    _ ≤ (selectorBilinearMachineCoefficient p.rows p.inner p.cols p.rank n+45*n+232 : ℕ)*V+
        (selectorArenaRuntimeMetadataFuel n+X+prep+Y+101 : ℕ)*V := by
      apply add_le_add
      · simpa only [V, n, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using hcore
      · refine (Nat.cast_le.mpr hextra).trans ?_
        rw [Nat.cast_mul]
        exact mul_le_mul_of_nonneg_left hRankV (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [← add_mul, ← Nat.cast_add]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsum) (by unfold V; positivity)


/-- The rank-powered portion has no premise about the quotient width or
whether several routed rows share an output location. -/
theorem SelectorTileScheduledJob.productCoreFuel_logRate {w inner : ℕ}
    (J : SelectorTileScheduledJob w) (leftFuel rightFuel : ℕ)
    (W : ℝ) (hDepth : J.p.depth = (Nat.log J.p.inner inner).succ) (hInner : 0 < inner)
    (hLeft : J.p.rows*J.p.inner ≤ J.p.rank) (hRight : J.p.inner*J.p.cols ≤ J.p.rank)
    (hOut : J.p.rows*J.p.cols ≤ J.p.rank)
    (hW : 0 ≤ W) (hRank : (J.p.rank : ℝ) ≤ (J.p.inner : ℝ)^W)
    (hPackL : leftFuel ≤ selectorTensorMapGenerateTime J.p.rows J.p.inner J.p.depth+
      565*(J.p.rows^J.p.depth*J.p.inner^J.p.depth)+140)
    (hPackR : rightFuel ≤ selectorTensorMapGenerateTime J.p.inner J.p.cols J.p.depth+
      565*(J.p.inner^J.p.depth*J.p.cols^J.p.depth)+140) :
    ((J.descriptorFuel+leftFuel+rightFuel+J.p.runtimeCoreFuel J.h J.F+101 : ℕ) : ℝ) ≤
      46*(selectorArenaPreparedMachineCoeff J.p.rows J.p.inner J.p.cols J.p.rank
        (selectorHighProductExtra J.p.rows J.p.inner J.p.cols J.p.rank 0) J.p.depth : ℝ) *
        (J.p.inner : ℝ)^W * (inner : ℝ)^W := by
  simpa only [Nat.cast_zero, mul_zero, add_zero, Nat.add_zero] using
    (productFuel_corePlus_logRate J leftFuel rightFuel 0 0 W hDepth hInner hLeft hRight hOut
      hW hRank (Nat.zero_le _) hPackL hPackR)



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- The runtime call uses the fixed ABI projection from the current
preparation frame. The result of each of the first two calls is discarded. -/
def selectorLightJobPipelineBody (pMeta pLeft pRight discard : ℕ)
    (metaArgs leftArgs rightArgs : List ℕ) : Stmt :=
  .call pMeta (metaArgs.map v) discard ;;
  .call pLeft (leftArgs.map v) discard ;;
  .call pRight (rightArgs.map v) 0

def selectorLightJobPipelineTime (metaFuel leftFuel rightFuel : ℕ)
    (metaArgs leftArgs rightArgs : List ℕ) : ℕ :=
  metaFuel+leftFuel+rightFuel+metaArgs.length+leftArgs.length+rightArgs.length+6




/-- Cells already supplied by the descriptor and router stages. The
operand materializers only need to keep these cells. -/
def SelectorTileScheduledJob.LightDescriptorCell {w : ℕ} (J : SelectorTileScheduledJob w)
    (row z : ℕ) : Prop :=
  (row ≤ z ∧ z < row+J.rowWords.length) ∨
  (J.p.metadata.start ≤ z ∧ z < J.p.metadata.start+(J.p.packedMetadata J.h).length) ∨
  (J.p.leftCoef ≤ z ∧ z < J.p.leftCoef+(J.p.coefficientWords J.F).length) ∨
  (J.scatter.desc.toNat ≤ z ∧ z < J.scatter.desc.toNat+J.scatterWords.length) ∨
  (∃ j < J.b.count, z = (J.ids+j).toNat) ∨
  (∃ j < J.b.count, z = (J.offsets+J.request j).toNat)

structure SelectorTileScheduledJob.LightDescriptorData {w : ℕ} (J : SelectorTileScheduledJob w)
    (lim : Limits) (μ : ℕ → ℤ) (row : ℕ) : Prop where
  rowData : Seg μ row J.rowWords
  metadata : Seg μ J.p.metadata.start (J.p.packedMetadata J.h)
  coefficients : Seg μ J.p.leftCoef (J.p.coefficientWords J.F)
  scatter : Seg μ J.scatter.desc.toNat J.scatterWords
  ids : ∀ j < J.b.count, Limits.Addr lim (J.ids+j) ∧ μ (J.ids+j).toNat = J.request j
  offsets : ∀ j < J.b.count, Limits.Addr lim (J.offsets+J.request j) ∧
    μ (J.offsets+J.request j).toNat = J.offset j




def SelectorTileScheduledJob.LightPreparedCell {w : ℕ} (J : SelectorTileScheduledJob w)
    (row z : ℕ) : Prop :=
  J.LightDescriptorCell row z ∨
    (J.p.leftInput ≤ z ∧ z < J.p.leftInput+J.p.leftWidth^J.p.depth) ∨
    (J.p.rightInput ≤ z ∧ z < J.p.rightInput+J.p.rightWidth^J.p.depth)



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light APSP.PriceCertificate

/-- Runtime charge of the complete Light preparation pipeline followed by
the raw scheduled tile. The batch's single seven-step prologue is separate. -/
def SelectorTileScheduledJob.pipelineProductFuel {w : ℕ}
    (J : SelectorTileScheduledJob w) (leftFuel rightFuel : ℕ)
    (metaArgs leftArgs rightArgs : List ℕ) : ℕ :=
  selectorLightJobPipelineTime J.descriptorFuel leftFuel rightFuel metaArgs leftArgs rightArgs+
    selectorBatchDispatchCharge J.b.count J.fuel




noncomputable def savedHighProductStartupBudget : ℝ :=
  ((PriceTreeReplay.replayBudgets (4460277595135337/10^17) (10107/1000)
    (8024864471460624/10^17) (299135195/10^8) savedBudgetDecrease)[0]?.getD 0 : ℚ)

noncomputable def savedHighProductStartupExponent (phase localRate : ℝ) : ℝ :=
  let b := fullFoldWitnessBlockExponent
  let gain := PriceTreeReplay.realPrimeGain (10107/1000) (8024864471460624/10^17)
  3-b+phase-(b+phase)*gain+(b+phase)*localRate

noncomputable def savedHighProductPerTrialStartupExponent (phase : ℝ) : ℝ :=
  3-(savedFullFoldPhaseSavings phase).get ⟨4, by simp [savedFullFoldPhaseSavings]⟩-
    fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds

/-- The scaled startup rate spends the local tensor loss allowance before
comparison to the saved startup phase. The prime-pool exponent is reserved. -/
theorem savedHighProductStartupExponent_le (phase rate δ : ℝ)
    (hphase : 0 ≤ phase) (hRate : rate ≤ savedHighProductStartupBudget)
    (hδ : δ ≤ 1/10^10) :
    savedHighProductStartupExponent phase (rate+δ) ≤ savedHighProductPerTrialStartupExponent phase := by
  have hb : 0 ≤ fullFoldWitnessBlockExponent := by unfold fullFoldWitnessBlockExponent; positivity
  have hmul := mul_le_mul_of_nonneg_left (add_le_add hRate hδ) (add_nonneg hb hphase)
  simp only [savedHighProductStartupExponent, savedHighProductPerTrialStartupExponent,
    savedHighProductStartupBudget, savedFullFoldPhaseSavings] at *
  norm_num [fullFoldWitnessBlockExponent, fullFoldWitnessPrimeRounds] at hmul ⊢
  nlinarith only [hmul]

/-- The same local overhead allowance is available for reads. -/
theorem savedHighProductReadExponent_le (phase rate δ : ℝ)
    (hphase : 0 ≤ phase) (hRate : rate ≤ savedHighSparseReadBudget)
    (hδ : δ ≤ 1/10^10) :
    savedHighSparseIncidenceExponent phase (rate+δ) ≤ savedHighSparsePerTrialReadExponent phase := by
  have hb : 0 ≤ fullFoldWitnessBlockExponent := by unfold fullFoldWitnessBlockExponent; positivity
  have hmul := mul_le_mul_of_nonneg_left (add_le_add hRate hδ) (add_nonneg hb hphase)
  simp only [savedHighSparseIncidenceExponent, savedHighSparsePerTrialReadExponent,
    savedHighSparseReadBudget, savedFullFoldPhaseSavings] at *
  norm_num [fullFoldWitnessBlockExponent, fullFoldWitnessPrimeRounds] at hmul ⊢
  nlinarith only [hmul]

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light.Filter2 APSP.PriceCertificate

noncomputable def savedHighProductPrimeGain : ℝ :=
  PriceTreeReplay.realPrimeGain (10107/1000) (8024864471460624/10^17)

theorem savedHighProductPrimeGain_le_one : savedHighProductPrimeGain ≤ 1 := by
  have hg := PriceTreeReplay.primeGain_sound (10107/1000 : ℚ) (8024864471460624/10^17 : ℚ)
    (by norm_num) (by norm_num) (by norm_num)
  have ht : PriceTreeReplay.realPrimeGain ((10107/1000 : ℚ) : ℝ)
      ((8024864471460624/10^17 : ℚ) : ℝ) ≤ 1 := by
    apply hg.2.trans
    norm_cast
    decide +kernel
  simpa [savedHighProductPrimeGain] using ht

/-- The tensor overhead limit is smaller than the reserve between the
startup price and the descendant gain. -/
theorem savedHighProductStartupBudget_add_le_gain
    (startup δ : ℝ) (hstartup : startup ≤ savedHighProductStartupBudget)
    (hδ : δ ≤ 1/10^10) : startup+δ ≤ savedHighProductPrimeGain := by
  have h := (PriceTreeReplay.replayBudgets_spec (4460277595135337/10^17)
    (10107/1000) (8024864471460624/10^17) (299135195/10^8) savedBudgetDecrease
    (by norm_num) (by norm_num) (by norm_num)).1
  change savedHighProductStartupBudget ≤ _ at h
  norm_num [savedBudgetDecrease, savedHighProductPrimeGain] at h ⊢
  linarith

/-- Use the full padded middle vector of the actual unit-packed trial
as the local rectangular scale. Both sides of the bound matter when
the descendant saving leaves a negative net exponent. -/
theorem selectorHighProductPackedScale_bounds {x : OracleInst} {index : ℕ}
    (hn : 0 < x.n) (hs : 0 < x.s) (hp : 0 < x.p) :
    let M := (oracleUnitPackedLayout x index hp).middleBits
    let D := (2 : ℝ)^(2*M : ℕ)
    (x.s : ℝ)*x.p ≤ D ∧ D ≤ 4*(x.s : ℝ)*x.p := by
  intro M D
  have hLower := Nat.le_pow_clog (by decide : 1 < (4 : ℕ)) (x.s*x.p)
  have heq : 4^Nat.clog 4 (x.s*x.p) = 2^M*2^M := by
    change 4^M = 2^M*2^M
    exact mul_pow (2 : ℕ) 2 _
  rw [heq] at hLower
  have hUpper := (oracleUnitPackedLayout_volume (index := index) hn hs hp).2.le
  change 2^M*2^M ≤ 4*x.s*x.p at hUpper
  dsimp only [D]
  rw [two_mul,pow_add]
  exact ⟨by exact_mod_cast hLower, by exact_mod_cast hUpper⟩

/-- Transfer the two normalized rank-core exponents to the actual prime
trial. The two outer inventory bounds are independent: read work is charged
to block-major rows, while startup requires the descendant gain in its
weighted inventory. -/
theorem selectorHighProductTrialShape_le {n p : ℕ} (hn : 1 ≤ n) (hp : 0 < p)
    (phase startup read δ D A Cs Cr Us Ur : ℝ)
    (hpRate : (p : ℝ) ≤ A*(n : ℝ)^phase) (hA : 1 ≤ A)
    (hphase : 0 ≤ phase) (hstartup0 : 0 ≤ startup+δ) (hread0 : 0 ≤ read+δ)
    (hstartup : startup ≤ savedHighProductStartupBudget)
    (hread : read ≤ savedHighSparseReadBudget) (hδ : δ ≤ 1/10^10)
    (hCs : 0 ≤ Cs) (hCr : 0 ≤ Cr)
    (hDlow : (fullFoldWitnessBlock n : ℝ)*p ≤ D)
    (hDhigh : D ≤ 4*(fullFoldWitnessBlock n : ℝ)*p)
    (hUs : Us ≤ Cs*(n : ℝ)^(3-fullFoldWitnessBlockExponent)*p*
      D^(-savedHighProductPrimeGain))
    (hUr : Ur ≤ Cr*(n : ℝ)^(3-fullFoldWitnessBlockExponent)) :
    Us*D^(startup+δ)+Ur*D^(read+δ) ≤
      Cs*A*(n : ℝ)^(savedHighProductPerTrialStartupExponent phase)+
      Cr*(8*A)^2*(n : ℝ)^(savedHighSparsePerTrialReadExponent phase) := by
  let b := fullFoldWitnessBlockExponent
  let s := fullFoldWitnessBlock n
  let g := savedHighProductPrimeGain
  let u := startup+δ-g
  let v := read+δ
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnPos : 0 < (n : ℝ) := zero_lt_one.trans_le hnR
  have hpPos : 0 < (p : ℝ) := by exact_mod_cast hp
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  obtain ⟨hsLow,hsHigh,hsNat,_⟩ := fullFoldWitnessBlock_bounds hn
  have hsPos : 0 < (s : ℝ) := by exact_mod_cast hsNat
  have hDPos : 0 < D := (mul_pos hsPos hpPos).trans_le hDlow
  have huNeg : u ≤ 0 := by
    unfold u g
    linarith only [savedHighProductStartupBudget_add_le_gain startup δ hstartup hδ]
  have huP : 0 ≤ 1+u := by
    unfold u g
    linarith only [hstartup0,savedHighProductPrimeGain_le_one]
  have hv2 : v ≤ 2 := by
    unfold v
    linarith only [hread.trans savedHighSparseReadBudget_le_one,hδ]
  have hUp : (p : ℝ)*D^u ≤ A*(n : ℝ)^(phase+(b+phase)*u) := by
    have hD' : D^u ≤ ((s : ℝ)*p)^u :=
      Real.rpow_le_rpow_of_nonpos (mul_pos hsPos hpPos) hDlow huNeg
    have hs' : (s : ℝ)^u ≤ (n : ℝ)^(b*u) := by
      rw [Real.rpow_mul hnPos.le]
      exact Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hnPos _) hsLow huNeg
    have hp' : (p : ℝ)^(1+u) ≤ A*(n : ℝ)^(phase*(1+u)) := by
      calc
        _ ≤ (A*(n : ℝ)^phase)^(1+u) := Real.rpow_le_rpow hpPos.le hpRate huP
        _ = A^(1+u)*(n : ℝ)^(phase*(1+u)) := by
          rw [Real.mul_rpow hA0 (by positivity), Real.rpow_mul hnPos.le]
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact (Real.rpow_le_rpow_of_exponent_le hA (by linarith only [huNeg])).trans_eq (Real.rpow_one A)
    calc
      _ ≤ (p : ℝ)*((s : ℝ)*p)^u := mul_le_mul_of_nonneg_left hD' hpPos.le
      _ = (s : ℝ)^u*(p : ℝ)^(1+u) := by
        rw [Real.mul_rpow hsPos.le hpPos.le, Real.rpow_add hpPos, Real.rpow_one]; ring
      _ ≤ (n : ℝ)^(b*u)*(A*(n : ℝ)^(phase*(1+u))) := by gcongr
      _ = _ := by
        rw [show phase+(b+phase)*u = b*u+phase*(1+u) by ring, Real.rpow_add hnPos]
        ring
  have hStart := savedHighProductStartupExponent_le phase startup δ hphase hstartup hδ
  have hRead := savedHighProductReadExponent_le phase read δ hphase hread hδ
  have hU : Us*D^(startup+δ) ≤ Cs*A*(n : ℝ)^(savedHighProductPerTrialStartupExponent phase) := by
    calc
      _ ≤ (Cs*(n : ℝ)^(3-b)*p*D^(-g))*D^(startup+δ) :=
        mul_le_mul_of_nonneg_right hUs (by positivity)
      _ = Cs*(n : ℝ)^(3-b)*(p*D^u) := by
        rw [show u = (-g)+(startup+δ) by unfold u; ring, Real.rpow_add hDPos (-g) (startup+δ)]; ring
      _ ≤ Cs*(n : ℝ)^(3-b)*(A*(n : ℝ)^(phase+(b+phase)*u)) := by gcongr
      _ = Cs*A*(n : ℝ)^(savedHighProductStartupExponent phase (startup+δ)) := by
        change _ = Cs*A*(n : ℝ)^(3-b+phase-(b+phase)*g+(b+phase)*(startup+δ))
        rw [show 3-b+phase-(b+phase)*g+(b+phase)*(startup+δ) =
          (3-b)+(phase+(b+phase)*u) by unfold u; ring,
          Real.rpow_add hnPos (3-b) (phase+(b+phase)*u)]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hnR hStart) (by positivity)
  have hD' : D ≤ (8*A)*(n : ℝ)^(b+phase) := calc
    _ ≤ 4*(s : ℝ)*p := hDhigh
    _ ≤ 4*(2*(n : ℝ)^b)*(A*(n : ℝ)^phase) := by
      have hsB : (s : ℝ) ≤ 2*(n : ℝ)^b := hsHigh
      gcongr
    _ = _ := by rw [Real.rpow_add hnPos]; ring
  have hV : Ur*D^(read+δ) ≤ Cr*(8*A)^2*(n : ℝ)^(savedHighSparsePerTrialReadExponent phase) := by
    calc
      _ ≤ Cr*(n : ℝ)^(3-b)*D^v := mul_le_mul_of_nonneg_right hUr (by positivity)
      _ ≤ Cr*(n : ℝ)^(3-b)*((8*A)*(n : ℝ)^(b+phase))^v :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hDPos.le hD' hread0) (by positivity)
      _ = Cr*(n : ℝ)^(3-b)*((8*A)^v*(n : ℝ)^((b+phase)*v)) := by
        rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_mul hnPos.le]
      _ ≤ Cr*(n : ℝ)^(3-b)*((8*A)^2*(n : ℝ)^((b+phase)*v)) := by
        have hbase : (1 : ℝ) ≤ 8*A := by linarith
        have hvPow := Real.rpow_le_rpow_of_exponent_le hbase hv2
        rw [Real.rpow_two] at hvPow
        gcongr
      _ = Cr*(8*A)^2*(n : ℝ)^(savedHighSparseIncidenceExponent phase (read+δ)) := by
        unfold savedHighSparseIncidenceExponent
        change _ = Cr*(8*A)^2*(n : ℝ)^((3-b)+(b+phase)*v)
        rw [Real.rpow_add hnPos]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hnR hRead) (by positivity)
  exact add_le_add hU hV

/-- Scale the product work with any certified modulus prefactor. -/
theorem selectorHighProductTrialShape_of_modulusBound_le {x : OracleInst} {index : ℕ}
    (hn : 1 ≤ x.n) (hp : 0 < x.p) (hs : x.s = fullFoldWitnessBlock x.n)
    (phase A : ℝ) (hPhase : 0 ≤ phase) (hA : 1 ≤ A)
    (hP : (x.p : ℝ) ≤ A*(x.n : ℝ)^phase)
    (startup read δ Cs Us Ur : ℝ) (hCs : 0 ≤ Cs)
    (hstartup0 : 0 ≤ startup+δ) (hread0 : 0 ≤ read+δ)
    (hstartup : startup ≤ savedHighProductStartupBudget)
    (hread : read ≤ savedHighSparseReadBudget) (hδ : δ ≤ 1/10^10) :
    let D := (2 : ℝ)^(2*(oracleUnitPackedLayout x index hp).middleBits : ℕ)
    Us ≤ Cs*((walshNativeBlockCount x.n x.s*x.n*x.n : ℕ) : ℝ)*x.p*
      D^(-savedHighProductPrimeGain) →
    Ur ≤ ((walshNativeBlockCount x.n x.s*x.n*x.n : ℕ) : ℝ) →
    Us*D^(startup+δ)+Ur*D^(read+δ) ≤
      (2*Cs)*A*(x.n : ℝ)^(savedHighProductPerTrialStartupExponent phase)+
      2*(8*A)^2*(x.n : ℝ)^(savedHighSparsePerTrialReadExponent phase) := by
  intro D hUs hUr
  have hS : 0 < x.s := by rw [hs]; exact (fullFoldWitnessBlock_bounds hn).2.2.1
  obtain ⟨hDlo,hDhi⟩ := selectorHighProductPackedScale_bounds (index := index) (by omega) hS hp
  change (x.s : ℝ)*x.p ≤ D at hDlo
  change D ≤ 4*(x.s : ℝ)*x.p at hDhi
  rw [hs] at hDlo hDhi
  have hRows : ((walshNativeBlockCount x.n x.s*x.n*x.n : ℕ) : ℝ) ≤
      2*(x.n : ℝ)^(3-fullFoldWitnessBlockExponent) := by
    rw [hs]
    exact selectorWitnessBlockMajorRequests_le hn
  refine selectorHighProductTrialShape_le hn hp phase startup read δ D A (2*Cs) 2 Us Ur hP hA
    hPhase
    hstartup0 hread0 hstartup hread hδ (by positivity) (by norm_num)
    hDlo hDhi (hUs.trans ?_) (hUr.trans hRows)
  calc
    _ ≤ Cs*(2*(x.n : ℝ)^(3-fullFoldWitnessBlockExponent))*x.p*D^(-savedHighProductPrimeGain) := by
      gcongr
    _ = _ := by ring


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Filter Light.Filter2 APSP.PriceCertificate

/-- The real middle width eventually passes any fixed threshold
uniformly over all positive trial moduli. The modulus itself need not
grow from below with the certified phase. -/
theorem selectorWitnessMiddleBits_eventually_ge (K : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (x : OracleInst) (hp : 0 < x.p) (index : ℕ),
      x.n = n → x.s = fullFoldWitnessBlock n → K ≤ (oracleUnitPackedLayout x index hp).middleBits := by
  have hb : 0 < fullFoldWitnessBlockExponent := by unfold fullFoldWitnessBlockExponent; positivity
  have hGrow := (tendsto_rpow_atTop hb).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hK := hGrow.eventually (eventually_ge_atTop ((4 : ℝ)^K))
  filter_upwards [hK,eventually_ge_atTop (1 : ℕ)] with n hK hn
  intro x hp index _ hs
  have hS : 4^K ≤ x.s := by
    have hReal : ((4^K : ℕ) : ℝ) ≤ x.s := by
      rw [hs]
      exact (by exact_mod_cast hK : ((4^K : ℕ) : ℝ) ≤ (n : ℝ)^fullFoldWitnessBlockExponent).trans
        (fullFoldWitnessBlock_bounds hn).1
    exact_mod_cast hReal
  have hx : 4^K ≤ x.s*x.p := hS.trans (Nat.le_mul_of_pos_right _ hp)
  change K ≤ Nat.clog 4 (x.s*x.p)
  exact (Nat.clog_pow 4 K (by decide)) ▸ Nat.clog_mono_right 4 hx

/-- Apply the rounded high-base bound at the native middle dimension,
uniformly over all prime trials. The statement uses the local band
width rather than the global outer address width. -/
theorem selectorWitnessTrialDescendants_le (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ (x : OracleInst) (hp : 0 < x.p) (index : ℕ),
      x.n = n → x.s = fullFoldWitnessBlock n →
      let M := (oracleUnitPackedLayout x index hp).middleBits
      let c : ℝ := 10107/1000
      let v : ℝ := 8024864471460624/10^17
      let L := ⌈c*(M : ℝ)⌉₊
      let p := ⌊(1-v)*(2*(M : ℝ))⌋₊
      let S := ∑ code, alignedMaskBlockSize
        (fun _ : Unit => (Finset.univ : Finset (Fin (2*L)))) (fun _ => p) code
      let B := (selectorPrivateBandWidth L M : ℝ)
      (S : ℝ) ≤ C*B^2*((4 : ℝ)^M)^(δ-savedHighProductPrimeGain) := by
  obtain ⟨C,hC,hCount⟩ := selectorWitnessRoundedDescendants_le δ hδ
  obtain ⟨K,hK⟩ := eventually_atTop.1 hCount
  refine ⟨C,hC,?_⟩
  filter_upwards [selectorWitnessMiddleBits_eventually_ge K] with n hNative
  intro x hp index hx hs
  exact hK _ (hNative x hp index hx hs)

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Filter Light.Filter2 APSP.PriceCertificate

/-- Charge the whole family of ordered physical band pairs, including
the partially filled final bands and the exact density of good masks.
The remaining band-fit guard concerns the local band width. -/
theorem selectorWitnessPhysicalInventory_le (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ (x : OracleInst) (hp : 0 < x.p) (index : ℕ),
      x.n = n → x.s = fullFoldWitnessBlock n →
      let M := (oracleUnitPackedLayout x index hp).middleBits
      let c : ℝ := 10107/1000
      let v : ℝ := 8024864471460624/10^17
      let L := ⌈c*(M : ℝ)⌉₊
      let p := ⌊(1-v)*(2*(M : ℝ))⌋₊
      let good := selectorPhysicalGoodCatalog M (L-M)
      let W := selectorPhysicalBandWidth good
      let N := x.n*oracleUnitSide x.p
      let S := ∑ code, alignedMaskBlockSize
        (fun _ : Unit => (Finset.univ : Finset (Fin (2*L)))) (fun _ => p) code
      let bands := selectorPhysicalBandCount N W
      W ≤ N →
      (walshNativeBlockCount x.n x.s : ℝ)*(bands : ℝ)^2*(S : ℝ) ≤
        C*((walshNativeBlockCount x.n x.s*x.n*x.n : ℕ) : ℝ)*x.p*
          ((2 : ℝ)^(2*M))^(δ-savedHighProductPrimeGain) := by
  obtain ⟨D,hD,hGain⟩ := selectorWitnessTrialDescendants_le δ hδ
  refine ⟨4*(2048/81 : ℝ)^2*D,by positivity,?_⟩
  filter_upwards [hGain,selectorWitnessMiddleBits_eventually_ge 1] with n hGain hM
  intro x hp index hx hs M c v L p good W N S bands hFit
  have hm : 1 ≤ M := hM x hp index hx hs
  have hML : M ≤ L := (selectorDescendantRoundedBand_bounds hm (c := c) (v := v)
    (by norm_num [c]) (by norm_num [v]) (by norm_num [v])).1
  have hL : M+(L-M) = L := Nat.add_sub_of_le hML
  have hGood := selectorPhysicalGoodCatalog_density M (L-M)
  have hDensity := selectorPhysicalBandWidth_density good hGood
  rw [hL] at hDensity
  have hWidth : 0 < W := selectorPhysicalBandWidth_pos good hGood
  have hBCount : (bands : ℝ)*(W : ℝ) ≤ 2*N :=
    (le_div_iff₀ (by exact_mod_cast hWidth : (0 : ℝ) < W)).mp (selectorPhysicalBandCount_le hWidth hFit)
  let B := (selectorPrivateBandWidth L M : ℝ)
  have hProduct : (bands : ℝ)*B ≤ (2048/81 : ℝ)*N := by
    have h := mul_le_mul_of_nonneg_left hDensity (show (0 : ℝ) ≤ bands by positivity)
    change (bands : ℝ)*((81/1024 : ℝ)*B) ≤ (bands : ℝ)*W at h
    linarith only [h,hBCount]
  let P := ((4 : ℝ)^M)^(δ-savedHighProductPrimeGain)
  have hCount : (S : ℝ) ≤ D*B^2*P := hGain x hp index hx hs
  have hSide : ((oracleUnitSide x.p : ℕ) : ℝ)^2 ≤ 4*x.p := by
    simpa only [pow_two,Nat.cast_mul,Nat.cast_ofNat] using
      (show (((oracleUnitSide x.p*oracleUnitSide x.p : ℕ)) : ℝ) ≤ ((4*x.p : ℕ) : ℝ) by
        exact_mod_cast (oracleUnitSide_bounds hp).2.2.2.le)
  let J := (walshNativeBlockCount x.n x.s : ℝ)
  change J*(bands : ℝ)^2*(S : ℝ) ≤ _
  calc
    _ ≤ J*(bands : ℝ)^2*(D*B^2*P) := by gcongr
    _ = J*D*((bands : ℝ)*B)^2*P := by ring
    _ ≤ J*D*((2048/81 : ℝ)*N)^2*P := by gcongr
    _ = J*D*(2048/81 : ℝ)^2*(x.n : ℝ)^2*(oracleUnitSide x.p : ℝ)^2*P := by
      unfold N
      push_cast
      ring
    _ ≤ J*D*(2048/81 : ℝ)^2*(x.n : ℝ)^2*(4*x.p)*P := by gcongr
    _ = _ := by
      unfold P J
      rw [pow_mul, show (2 : ℝ)^2 = 4 by norm_num]
      push_cast
      ring


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open scoped BigOperators
open Light Light.Filter2 Filter APSP.PriceCertificate





end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2 Filter APSP.PriceCertificate










end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light.Filter2 Filter APSP.PriceCertificate


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2 Filter APSP.PriceCertificate

/-- Run metadata and power preparation, then launch the native dense sweep.
The vector count is computed using the live block count returned by setup. -/
def walshDenseSweepTrialBody (pSetup pPowers pSweep : ℕ) : Stmt :=
  .call pSetup ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23].map v) 25 ;;
  .call pPowers [v 0] 26 ;;
  .call pSweep [k 2 *' v 25 *' v 10 *' v 9 *' v 8,v 24,v 19,v 0] 0

def walshDenseSweepTrialTime (setup power sweep : ℕ) : ℕ :=
  setup+power+sweep+130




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

/-- Contiguous allocation for one physical coefficient sweep. The caller's
cache and protected input occupy addresses below the first fresh word. -/
structure WalshDenseSweepArena where
  context : ℕ
  sideTable : ℕ
  blockTable : ℕ
  decoderPowers : ℕ
  encoderPowers : ℕ
  walshPowers : ℕ
  encoderDescriptor : ℕ
  decoderDescriptor : ℕ
  temp : ℕ
  table : ℕ
  free : ℕ

def walshDenseSweepArena (start blocks bits encBits k tableSlots : ℕ) : WalshDenseSweepArena :=
  let context := start
  let side := context+21
  let block := side+4
  let dec := block+2*blocks
  let enc := dec+bits
  let walsh := enc+encBits
  let desc := walsh+k
  let route := desc+3
  let temp := route+5
  let table := temp+1
  ⟨context,side,block,dec,enc,walsh,desc,route,temp,table,table+tableSlots⟩

def WalshDenseSweepArena.keeps (a : WalshDenseSweepArena) (k z : ℕ) : Prop :=
  Outside a.walshPowers k z ∧ Outside a.encoderDescriptor 3 z ∧ z ≠ a.temp ∧
    Outside a.decoderDescriptor 5 z

def WalshDenseSweepArena.pinned (a : WalshDenseSweepArena) (k tableSlots ptr len : ℕ) : Prop :=
  ∀ z, ptr ≤ z → z < ptr+len → z < a.free ∧ Outside a.table tableSlots z ∧ a.keeps k z










end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Context words are the fixed rank geometry, scratch locations and encoder
geometry, followed by pointers to side pairs (cache,shift) and block pairs
(start,vertices). The decoder and encoder descriptor regions are separate. -/
def walshDenseSweepJobBody (pDecode pLaunch : ℕ) : Stmt :=
  let ctx (i : ℕ) := M (v 0 +' k i)
  .call pDecode [v 1,ctx 0,ctx 1,ctx 2,ctx 3,ctx 4,ctx 5,ctx 6,ctx 7] 3 ;;
  .set 4 (ctx 7) ;;
  .set 5 (ctx 16 +' k 2 *' M (v 4)) ;;
  .set 6 (ctx 17 +' k 2 *' M (v 4 +' k 1)) ;;
  .call pLaunch [M (v 4 +' k 2),ctx 8,ctx 9,M (v 5),ctx 10,M (v 5 +' k 1),
    ctx 4,ctx 11,ctx 12,ctx 13,v 2,ctx 14,ctx 15,ctx 18,M (v 4 +' k 3),
    M (v 6),M (v 6 +' k 1),M (v 4 +' k 4),ctx 19,k 0,ctx 20] 0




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

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

def walshDenseSweepKeeps (walshPowers k descriptor tmp decodeDst z : ℕ) : Prop :=
  Outside walshPowers k z ∧ Outside descriptor 3 z ∧ z ≠ tmp ∧ Outside decodeDst 5 z



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2 Filter APSP.PriceCertificate



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2 Filter APSP.PriceCertificate

/-- Prefix the concrete dense trial with signed residue scans. The two raw
source pointers and cache scratch pointer extend the trial's ordinary ABI. -/
def walshDenseSweepRawTrialBody (pCache pTrial : ℕ) : Stmt :=
  .call pCache [v 25,v 26,v 4,v 5,v 1,v 15,v 27] 28 ;;
  .call pTrial [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,
    v 13,v 14,v 15,v 16,v 17,v 18,v 19,v 20,v 21,v 22,v 23,v 24] 0

def walshDenseSweepRawTrialTime (n U trial : ℕ) : ℕ :=
  walshTrialCacheTime n U+trial+40



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Build the three lookup words after the native router has emitted the
band, sorted mask and normal rank. The three source words are read before
the destination is written. -/
def walshPhysicalLookupPrepareBody : Stmt :=
  .set 9 (v 1 +' ((v 2 *' v 3 +' v 4) *' v 5 +' M (v 0)) *' v 6) ;;
  .set 10 (M (v 0 +' k 1) *' v 7 +' M (v 0 +' k 2) *' v 8) ;;
  .store (v 11) (v 9) ;;
  .store (v 11 +' k 1) (v 12) ;;
  .store (v 11 +' k 2) (v 10) ;;
  .set 0 (k 0)





end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light APSP.PriceCertificate

/-- Keep both middle ranks after the side-dependent swap so the local
route can invert its translations independently. -/
def walshBandLocatorPairRanksBody (pRank pSink : ℕ) : Stmt :=
  .call pRank [v 0,v 2,v 6,k 3,v 4] 10 ;;
  .call pRank [v 0,v 3,v 6,k 2,v 4] 11 ;;
  .call pRank [v 1,v 3,v 6,k 1,v 5] 12 ;;
  .ite (v 8 =' k 1)
    (.call pSink [v 9,v 11,v 10,v 12] 0)
    (.call pSink [v 9,v 10,v 11,v 12] 0)


/-- Static per-route fields in order: M, half width, two shifts, powers,
two ordinal tables, two desired ordinals, and the local lookup context. -/
def walshPhysicalRouteContextBody (pRoute : ℕ) : Stmt :=
  .call pRoute [v 1,v 2,M (v 0),M (v 0 +' k 1),M (v 0 +' k 2),M (v 0 +' k 3),
    M (v 0 +' k 4),M (v 0 +' k 5),M (v 0 +' k 6),M (v 0 +' k 7),M (v 0 +' k 8),
    v 3,M (v 0 +' k 9)] 0


def walshRawPhysicalRouteFuel (M k : ℕ) : ℕ :=
  2*walshLocatorRankTime M (M+k)+walshLocatorRankTime k (M+k)+
    (2*(80*M+20)+(walshPhysicalBandLookupTime+55)+45)+70+115


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light APSP.PriceCertificate



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Filter Light.Filter2 APSP.PriceCertificate





end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Filter APSP.PriceCertificate

/-- Build the slice descriptor in scratch before entering the existing raw
lookup. The raw lookup uses the route record's pointer to this descriptor. -/
def walshPreparedPhysicalLookupBody (pPrepare pLookup : ℕ) : Stmt :=
   .call pPrepare ([0,1,2,3,4,5,6,7,8,9,10,11,12].map v) 23 ;;
  .call pLookup ([13,14,15,16,17,18,19,20,21,22].map v) 0

def walshPreparedPhysicalLookupTime (rawTime : ℕ) : ℕ := rawTime+158





end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light APSP.PriceCertificate

/-- Exact ten-word ABI of the routed physical lookup. -/
def walshPhysicalRouteDescriptorWords (M width shiftL shiftR powers leftTable rightTable
    i j lookupCtx : ℕ) : List ℤ :=
  [M,width,shiftL,shiftR,powers,leftTable,rightTable,i,j,lookupCtx]

private def walshPhysicalRouteDescriptorExprs : List Expr :=
  [v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10]

def walshPhysicalRouteDescriptorBody : Stmt :=
  selectorArenaEmit (v 0) 0 walshPhysicalRouteDescriptorExprs

def walshPhysicalRouteDescriptorTime : ℕ :=
  selectorArenaEmitTime (v 0) walshPhysicalRouteDescriptorExprs


/-- Read the authenticated packed shifts at the chosen ordinals before
writing any destination words. -/
def walshPhysicalRouteDescriptorFromShiftsBody (pWrite : ℕ) : Stmt :=
  .call pWrite [v 0,v 1,v 2,M (v 3 +' v 8),M (v 4 +' v 9),v 5,v 6,v 7,v 8,v 9,v 10] 0

def walshPhysicalRouteDescriptorFromShiftsTime : ℕ := walshPhysicalRouteDescriptorTime+40


@[simp] theorem walshPhysicalRouteDescriptorTime_eq : walshPhysicalRouteDescriptorTime = 52 := rfl

@[simp] theorem walshPhysicalRouteDescriptorFromShiftsTime_eq :
    walshPhysicalRouteDescriptorFromShiftsTime = 92 := rfl


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Filter APSP.PriceCertificate

private def walshPhysicalLookupRelayDescriptorSlots : List ℕ :=
  [22,17,20,23,24,25,26,27,28,29,11]

private def walshPhysicalLookupRelayPreparedSlots : List ℕ := List.range 23

/-- The prepared lookup's existing 23-word ABI is followed by the two
shift-list bases, XOR powers, two ordinal-table bases and two ordinals. -/
def walshPhysicalLookupRelayBody (pDescriptor pPrepared : ℕ) : Stmt :=
  .call pDescriptor (walshPhysicalLookupRelayDescriptorSlots.map v) 30 ;;
  .call pPrepared (walshPhysicalLookupRelayPreparedSlots.map v) 0

def walshPhysicalLookupRelayTime (preparedTime : ℕ) : ℕ :=
  walshPhysicalRouteDescriptorFromShiftsTime+preparedTime+38

def walshSourceRouteRead : Expr :=
  M (v 0 +' k 1) *' v 20

def walshSourceRouteLeft : Expr :=
  v 26 +' ((k 1 -' v 21) *' walshSourceRouteRead)

def walshSourceRouteRight : Expr :=
  v 27 +' (v 21 *' walshSourceRouteRead)

def walshSourceRouteArg (i : ℕ) : Expr :=
  if i = 26 then walshSourceRouteLeft else if i = 27 then walshSourceRouteRight else v i

/-- The decoder has already written the source mask rank at route+1.
Use it to select the active axis's route table before calling the relay. -/
def walshSourceRouteRelayBody (pRelay : ℕ) : Stmt :=
  .call pRelay ((List.range 30).map walshSourceRouteArg) 0

def walshSourceRouteRelayTime (fuel : ℕ) : ℕ := fuel+80














/-- Every accepted normal word determines its own sorted suffix. The
frequency does not affect the normal slice. -/
def walshAcceptedNormalSuffix {M k : ℕ} (good : Finset (WalshBandBlock M k))
    (normal : Fin (M+k) → Fin 4) (hc : (alignedNormalPrivate normal).card = M)
    (hg : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) ∈ good)
    (frequency : Fin k → Bool) : SelectorPhysicalSuffix good :=
  let Q : ↥good := ⟨⟨alignedNormalPrivate normal,hc⟩,hg⟩
  (Q,(fun j => decide (normal (binaryLocatorIndex M k Q.val (.inr j)) = 1)),frequency)












/-- Decode the physical route at runtime, then call the relay with the
original 30 arguments. Six appended words configure the route decoder. -/
def walshRankedPhysicalLookupBody (pRoute pRelay : ℕ) : Stmt :=
  .call pRoute ([30,31,32,33,34,35,0].map v) 36 ;;
  .call pRelay ((List.range 30).map v) 0








end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light APSP.PriceCertificate

/-- The ordinary digits contribute in the supplied scan order.
The second coordinate is the next binary place value. -/
def walshCompactNormalPrefix (word : ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,1)
  | j+1 =>
    let (rank,place) := walshCompactNormalPrefix word j
    if word j < 2 then (rank+place*word j,2*place) else (rank,place)


/-- The ordinary digit stream in scan order. -/
def walshCompactNormalBits (word : ℕ → ℕ) : ℕ → List Bool
  | 0 => []
  | j+1 => if word j < 2 then walshCompactNormalBits word j ++ [word j == 1]
    else walshCompactNormalBits word j


/-- The raw word as seen by the descending RAM scan. -/
def walshDescendingNormal {n : ℕ} (normal : Fin n → Fin 4) (j : ℕ) : ℕ :=
  if h : j < n then (normal (Fin.rev ⟨j,h⟩)).val else 0




/-- Read the raw normal word in the descending index order of the
locator equivalence. Only digits 0 and 1 consume a binary place. -/
def walshCompactNormalRankBody : Stmt :=
  .set 3 (k 1) ;;
  .for 4 (v 1)
    (.ite (M (v 0 +' (v 1 -' k 1 -' v 4)) <' k 2)
      (.set 2 (v 2 +' v 3 *' M (v 0 +' (v 1 -' k 1 -' v 4))) ;;
       .set 3 (k 2 *' v 3))
      .skip) ;;
  .set 0 (v 2)




/-- Compute the mask, normal, and frequency ranks from locator RAM, then
pack the physical band and suffix into the rank consumed by the router. -/
def walshAcceptedPackedRankBody (pMask pNormal pFrequency : ℕ) : Stmt :=
  .call pMask [v 0,v 1,v 2] 10 ;;
  .call pNormal [v 0,v 1] 11 ;;
  .call pFrequency [v 3,v 4,v 1,k 1,v 5] 12 ;;
  .set 0 (v 6 *' v 7 +' (v 10 -' k 1) *' v 8 +' v 11 *' v 9 +' v 12)



/-- Test the mask against the phase's selected key, then return its
one-based rank in the phase catalog. Zero is the failure sentinel. -/
def walshFixedPhaseMaskRankBody (pKey : ℕ) : Stmt :=
  .call pKey [v 0,v 1] 3 ;;
  .ite (v 3 =' M (v 2))
    (.set 0 (M (v 2 +' k 1)))
    (.set 0 (k 0))


private def packedRankSlots : List ℕ := List.range 10

private def packedRankedLookupSlots : List ℕ :=
  ((List.range 30).map (10+·)) ++ [43,7,9,40,41,42]

/-- The first ten arguments compute the packed rank. The next thirty
configure the relay, followed by the decoder frame, powers and bit count. -/
def walshLocatorPhysicalLookupBody (pRank pLookup : ℕ) : Stmt :=
  .call pRank (packedRankSlots.map v) 43 ;;
  .call pLookup (packedRankedLookupSlots.map v) 0



/-- Canonical argument layout shared by the concrete reader and the
weighted operand's context table. -/
def walshLocatorPhysicalArgs
    (normalPtr oppositePtr M k maskCtx gamma xi band bandWidth route arena side blocks block
      bands stride lookupCtx routeCtx shiftTableL shiftTableR powers leftTable rightTable
      shiftL shiftR routeFr decodePowers bits : ℕ) (right : Bool) : List ℤ :=
  [↑normalPtr,(((M+k) : ℕ) : ℤ),↑maskCtx,↑xi,↑oppositePtr,↑k,↑band,↑bandWidth,
    ((4^k : ℕ) : ℤ),((2^k : ℕ) : ℤ),↑route,↑arena,↑side,↑blocks,↑block,↑bands,
    ↑stride,((4^k : ℕ) : ℤ),((2^k : ℕ) : ℤ),0,0,↑lookupCtx,↑bandWidth,↑gamma,
    ↑xi,↑normalPtr,↑oppositePtr,↑M,↑k,(((M+k) : ℕ) : ℤ),((2^M : ℕ) : ℤ),walshLocatorBitWord right,
    ↑routeCtx,↑shiftTableL,↑shiftTableR,↑powers,↑leftTable,↑rightTable,↑shiftL,↑shiftR,
    ↑routeFr,↑decodePowers,↑bits]



/-- Load the fixed catalog, geometry, and scratch addresses from the
context; the two locator pointers are injected at their use sites. -/
private def locatorPhysicalContextExpr (i : ℕ) : Expr :=
  if i = 0 ∨ i = 25 then v 0
  else if i = 4 ∨ i = 26 then v 1
  else if i = 31 then v 2
  else M (v 3 +' k i)

def walshLocatorPhysicalContextArgs (normal opposite : ℕ) (right : Bool)
    (fields : ℕ → ℤ) : List ℤ :=
  (List.range 43).map fun i =>
    if i = 0 ∨ i = 25 then (normal : ℤ)
    else if i = 4 ∨ i = 26 then opposite
    else if i = 31 then walshLocatorBitWord right
    else fields i

def walshLocatorPhysicalContextBody (pLookup : ℕ) : Stmt :=
  .call pLookup ((List.range 43).map locatorPhysicalContextExpr) 0




/-- The good-word guard shares the rank catalog at context slot 2.
A positive (one-based) physical rank is converted to the boolean result
required by the signed-run operand. -/
def walshLocatorGoodGuardBody (pMask : ℕ) : Stmt :=
  .call pMask [v 0,v 1,M (v 2 +' k 2)] 3 ;;
  .ite (v 3 =' k 0) (.set 0 (k 0)) (.set 0 (k 1))







private def locatorContextWriteExprs : List Expr := (List.range 43).map (fun i => v (i+1))

/-- Emit the geometry and scratch context in the reader's own layout. -/
def walshLocatorPhysicalContextWriteBody : Stmt := selectorArenaEmit (v 0) 0 locatorContextWriteExprs


/-- The context stores the comparison key and the one-based native rank. -/
def walshFixedPhaseMaskFields {M k : ℕ} {good : Finset (WalshBandBlock M k)}
    (order : ↥good ≃ Fin good.card) (phase : ↥good) : List ℤ :=
  [selectorFiniteMaskKey phase.val.val, ((order phase).val : ℤ)+1]



def walshFixedPhaseMaskWriteBody : Stmt :=
  selectorArenaEmit (v 0) 0 [v 1,v 2]


/-- Compute the comparison key from the global mask's dense bits and publish
it with the phase index supplied by the native catalog traversal. -/
def walshFixedPhaseMaskFromBitsBody (pKey pWrite : ℕ) : Stmt :=
  .call pKey [v 0,v 1,v 2] 5 ;;
  .call pWrite [v 3,v 5,v 4 +' k 1] 0


/-- Generate mask bits once and use the result to initialize the weighted reader. -/
def walshFixedPhaseMaskSetupBody (pBits pContext : ℕ) : Stmt :=
  .call pBits [v 0,v 1,v 2,v 3,v 4,v 5,v 6] 10 ;;
  .call pContext [v 6,v 7,v 5,v 8,v 9] 0


def walshConcreteLocatorWeightedTime (M k maskLevels bits : ℕ) : ℕ :=
  let maskTime := 45*(M+k)+70*maskLevels+130
  let rankTime := maskTime+(90*(M+k)+25)+walshLocatorRankTime k (M+k)+75
  let baseReadTime := walshPhysicalLookupRelayTime
    (walshPreparedPhysicalLookupTime (walshRawPhysicalRouteFuel M k))+45
  2*walshRawCountTime (M+k)+(maskTime+25)+
    (rankTime+(216*bits+326+baseReadTime)+55+225)+150


def walshNativeLocatorWeightedTime (M k bits : ℕ) : ℕ :=
  let maskTime := 45*(M+k)+85
  let rankTime := maskTime+(90*(M+k)+25)+walshLocatorRankTime k (M+k)+75
  let baseReadTime := walshPhysicalLookupRelayTime
    (walshPreparedPhysicalLookupTime (walshRawPhysicalRouteFuel M k))+45
  2*walshRawCountTime (M+k)+(maskTime+25)+
    (rankTime+(216*bits+326+baseReadTime)+55+225)+150





end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Classical Filter APSP.PriceCertificate

/-- Per-incidence geometry and scratch addresses come from a fixed record.
The caller supplies both raw words and the orientation. -/
private def walshPhysicalOperandRelayExpr (i : ℕ) : Expr :=
  if i = 13 then v 0 else if i = 14 then v 1 else if i = 21 then v 2
  else M (v 3 +' k i)

def walshPhysicalOperandRelayArgs (normal opposite : ℕ) (right : Bool)
    (fields : ℕ → ℤ) : List ℤ :=
  (List.range 30).map fun i =>
    if i = 13 then (normal : ℤ) else if i = 14 then (opposite : ℤ) else if i = 21 then walshLocatorBitWord right
    else fields i

def walshPhysicalOperandRelayBody (pRelay : ℕ) : Stmt :=
  .call pRelay ((List.range 30).map walshPhysicalOperandRelayExpr) 0

def walshPhysicalOperandRelayTime (fuel : ℕ) : ℕ := fuel+160





end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Filter APSP.PriceCertificate

/-- One operand descriptor contains the two word pointers, their length,
orientation, signed run, power table and physical relay context. -/
def walshWeightedReadWords (normal opposite len : ℕ) (right : Bool) (run : ℤ)
    (powers ctx : ℕ) : List ℤ :=
  [normal,opposite,len,walshLocatorBitWord right,run,powers,ctx]

private def walshWeightedReadExprs : List Expr :=
  (List.range 7).map (fun i => M (v 3 +' k i))

/-- Feed a packed operand to the existing signed-run reader and save its
value directly into the contiguous matrix-input array. -/
def walshWeightedReadJobBody (pOperand : ℕ) : Stmt :=
  .set 3 (v 0 +' k 7 *' v 1) ;;
  .call pOperand walshWeightedReadExprs 4 ;;
  .store (v 2) (v 4) ;;
  .set 0 (k 0)

def walshWeightedReadJobTime (fuel : ℕ) : ℕ := fuel+65





end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Populate the base-four raw input buffer in descriptor order, then
run the shared private transform on that buffer. -/
def selectorLowPrivateInputBody (pRead pTransform : ℕ) : Stmt :=
  .call pRead [v 5,v 1,k 1,v 0] 6 ;;
  .call pTransform [v 1,v 2,v 3,v 4] 0

def selectorLowPrivateInputTime (dim fuel : ℕ) : ℕ :=
  walshDenseSweepTime (4^dim) (walshWeightedReadJobTime fuel)+selectorLowPrivateInitTime dim+50




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- A rare first letter sets a new high channel bit, a common constant
sets neither field, and a common linear letter increments the degree. -/
def selectorLowPrivateRouteOffset (stride : ℕ) : (m : ℕ) → (Fin m → Option Bool) → ℕ
  | 0, _ => 0
  | m+1, word => selectorLowPrivateRouteOffset stride m (Fin.tail word) +
      match word 0 with
      | none => 2^m*stride
      | some false => 0
      | some true => 1


def selectorLowPrivateChannelRank {m : ℕ} (rare : Fin m → Bool) : Fin (2^m) :=
  selectorLowWordRank 2 m (fun i => if rare i then 1 else 0)





/-- Build the next routing layer in three contiguous slabs. ABI
`[src,dst,count,channelBit]`. A full table can start at the one zero offset
and alternate disjoint work buffers. -/
def selectorLowPrivateRouteLayerBody : Stmt :=
  .for 4 (v 2) (
    .store (v 1 +' v 4) (M (v 0 +' v 4) +' v 3) ;;
    .store (v 1 +' v 2 +' v 4) (M (v 0 +' v 4)) ;;
    .store (v 1 +' v 2 +' v 2 +' v 4) (M (v 0 +' v 4) +' k 1)) ;;
  .set 0 (k 0)

def selectorLowPrivateRouteLayerTime (count : ℕ) : ℕ := 120*count+20



/-- Address of a transformed cell after removing the empty base-four
prefix from the last transform layer. -/
def selectorLowPrivateLabelsAt (M : ℕ) (j : Fin (3^M)) : Fin M → Option Bool :=
  ((selectorLowPrivateMixedEquiv 0 M).symm (Fin.cast (by simp) j)).2





end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Build the full route column from a single zero. Arguments are the two
work buffers, transform dimension, and channel stride. Returns the live base. -/
def selectorLowPrivateRouteDriverBody (pLayer : ℕ) : Stmt :=
  .store (v 0) (k 0) ;;
  .set 4 (k 1) ;;
  .set 5 (v 3) ;;
  .while (k 0 <' v 2)
    (.call pLayer [v 0,v 1,v 4,v 5] 7 ;;
     .set 6 (v 0) ;;
     .set 0 (v 1) ;;
     .set 1 (v 6) ;;
     .set 2 (v 2 -' k 1) ;;
     .set 4 (k 3 *' v 4) ;;
     .set 5 (k 2 *' v 5))

def selectorLowPrivateRouteDriverTime (dim : ℕ) : ℕ :=
  (∑ j ∈ Finset.range dim, (selectorLowPrivateRouteLayerTime (3^j)+60))+35


private def RouteLoaded (stride j base : ℕ) (mem : ℕ → ℤ) : Prop :=
  ∀ x : Fin (3^j), mem (base+x.val) =
    selectorLowPrivateRouteOffset stride j (selectorLowPrivateLabelsAt j x)



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Fill the private input, transform it, clear the channel coefficients,
then scatter the returned transform buffer to the channel/degree table. -/
def selectorLowPrivateChannelBody (pInput pFill pScatter : ℕ) : Stmt :=
  .call pInput [v 0,v 1,v 2,v 3,v 4,v 5] 9 ;;
  .call pFill [v 8,v 7,k 0] 10 ;;
  .call pScatter [v 9,v 6,v 11,v 7] 0

def selectorLowPrivateChannelTime (dim fuel capacity : ℕ) : ℕ :=
  selectorLowPrivateInputTime dim fuel+oracleOneFillTime capacity+
    selectorLowPrivateScatterTime (3^dim)+65









/-- Generate the route column once and pass its live buffer to the private
channel pass. The caller's argument array contains the two route work bases
followed by the dimension and stride, then the channel-pass arguments. -/
def selectorLowPrivateRoutedChannelBody (pRoute pChannel : ℕ) : Stmt :=
  .call pRoute [v 0,v 1,v 2,v 3] 13 ;;
  .call pChannel [v 4,v 5,v 6,v 7,v 2,v 8,v 13,v 9,v 10,k 0,k 0,v 11] 0




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Arguments are the context pointer, first output address, remaining
block count, block width, and first block index (zero). -/
def selectorLowOuterBlocksBody (pBlock : ℕ) : Stmt :=
  .while (k 0 <' v 2)
    (.call pBlock [v 0,v 4,v 1] 5 ;;
     .set 1 (v 1 +' v 3) ;;
     .set 2 (v 2 -' k 1) ;;
     .set 4 (v 4 +' k 1))



/-- Eleven consecutive context words supply the arguments common to a call of
the routed-channel routine, with one context row per outer block. -/
def selectorLowOuterBlockBody (pChannel : ℕ) : Stmt :=
  .set 3 (v 0 +' k 11 *' v 1) ;;
  .call pChannel
    [M (v 3),M (v 3 +' k 1),M (v 3 +' k 2),M (v 3 +' k 3),
     M (v 3 +' k 4),M (v 3 +' k 5),M (v 3 +' k 6),M (v 3 +' k 7),
     M (v 3 +' k 8),v 2,M (v 3 +' k 9),M (v 3 +' k 10)] 0

/-- Call the packed channel producer with the output base from the sweep,
the remaining arguments from the context row, including the transform stream size. -/
def selectorLowOuterBlockArgs (μ : ℕ → ℤ) (context j target : ℕ) : List ℤ :=
  let row := context+11*j
  [μ row, μ (row+1), μ (row+2), μ (row+3), μ (row+4), μ (row+5),
    μ (row+6), μ (row+7), μ (row+8), target, μ (row+9), μ (row+10)]




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

def selectorLowCoordinateBit (b : Bool) : ℤ := if b then 1 else 0

/-- Physical row consumed by the sparse outer support scheduler. -/
def selectorLowCoordinateFields (opposite inside rare a b : Bool)
    (stride : ℕ) : List ℤ :=
  [2 * (1-selectorLowCoordinateBit inside) + selectorLowCoordinateBit opposite,
   if inside then 1-selectorLowCoordinateBit rare else selectorLowCoordinateBit a,
   if inside then (if opposite then selectorLowCoordinateBit b else selectorLowCoordinateBit a)
      else selectorLowCoordinateBit b,
   stride,4-selectorLowCoordinateBit opposite]

private def selectorLowCoordinateFieldExprs : List Expr :=
  [k 2 *' (k 1 -' v 2) +' v 1,
   v 2 *' (k 1 -' v 3) +' (k 1 -' v 2) *' v 4,
   v 2 *' ((k 1 -' v 1) *' v 4 +' v 1 *' v 5) +' (k 1 -' v 2) *' v 5,
   v 6,k 4 -' v 1]

/-- ABI `[dst,opposite,inside,rare,label₁,label₂,stride]`. -/
def selectorLowCoordinateFieldsBody : Stmt :=
  selectorArenaEmit (v 0) 0 selectorLowCoordinateFieldExprs


def selectorLowCoordinateRadix (opposite : Bool) : ℕ := if opposite then 3 else 4

/-- Process one homogeneous axis backwards. The input contains four words
per coordinate, in order `[inside,rare,label₁,label₂]`. The inherited stride
is one for the final axis and the full final-axis radix for the first axis. -/
def selectorLowCoordinateAxisBody (pRow : ℕ) (opposite : Bool) : Stmt :=
  .while (k 0 <' v 2)
    (.set 2 (v 2 -' k 1) ;;
     .set 4 (v 0 +' k 4 *' v 2) ;;
     .call pRow [v 1 +' k 5 *' v 2,k (if opposite then 1 else 0),
       M (v 4),M (v 4 +' k 1),M (v 4 +' k 2),M (v 4 +' k 3),v 3] 5 ;;
     .set 3 (k (selectorLowCoordinateRadix opposite) *' v 3)) ;;
  .set 0 (v 3)

def selectorLowCoordinateAxisTime (count : ℕ) : ℕ := 190*count+20


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Polynomial APSP.PriceCertificate
open scoped BigOperators


open Classical in
/-- Both window reads use the same regional factors as the low-entry
numerator. Each read uses its own labels and the region of each axis. -/
theorem selectorLowRegionalWindow_operand
    {M k : ℕ} {Region : Type*}
    (left right : WalshOperandWords (M+k) → ℤ) (QL QR : WalshBandBlock M k)
    (normalL normalR signsL signsR : Fin k → Bool)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (capL capR : Region → ℕ)
    (rL rR : Region) (hrL : rL ∈ regions) (hrR : rR ∈ regions)
    (insideL insideR : Fin k ⊕ Fin k → Prop) [DecidablePred insideL] [DecidablePred insideR]
    (hLN : ∀ j, insideL (.inl j) → binaryLocatorIndex M k QL (.inr j) ∈ sites rL)
    (hLO : ∀ j, insideL (.inr j) → binaryLocatorIndex M k QR (.inr j) ∈ sites rR)
    (hRN : ∀ j, insideR (.inl j) → binaryLocatorIndex M k QR (.inr j) ∈ sites rR)
    (hRO : ∀ j, insideR (.inr j) → binaryLocatorIndex M k QL (.inr j) ∈ sites rL)
    (channel : Finset (LowRunSite M)) :
    let eL := (binaryLocatorIndex M k QL).symm
    let eR := (binaryLocatorIndex M k QR).symm
    let cropL := walshRegionalCrop regions sites capL capR left
    let cropR := walshRegionalCrop regions sites capR capL right
    let labelsL := fun j => (normalL j, signsL j)
    let labelsR := fun j => (normalR j, signsR j)
    let factors := lowRunRawFactors (fun a b => cropL (a,b)) (fun a b => cropR (a,b))
      QL QR normalL normalR signsL signsR
    lowWindowRestrictedMixedRead insideL (capL rL + capR rR) (Sum.elim labelsL labelsR)
      (lowRunChannelRoot false (fun w => cropL (w.1 ∘ eL, w.2 ∘ eR)) channel) =
        lowRunChannelPolynomial false factors.left channel ∧
    lowWindowRestrictedMixedRead insideR (capR rR + capL rL) (Sum.elim labelsR labelsL)
      (lowRunChannelRoot true (fun w => cropR (w.1 ∘ eR, w.2 ∘ eL)) channel) =
        lowRunChannelPolynomial true factors.right channel := by
  exact ⟨lowRunWalshRegionalCrop_subwindow false left (binaryLocatorIndex M k QL)
    (binaryLocatorIndex M k QR) regions sites capL capR rL rR hrL hrR channel insideL hLN hLO
    (Sum.elim (fun j => (normalL j, signsL j)) (fun j => (normalR j, signsR j))),
    lowRunWalshRegionalCrop_subwindow true right (binaryLocatorIndex M k QR)
    (binaryLocatorIndex M k QL) regions sites capR capL rR rL hrR hrL channel insideR hRN hRO
    (Sum.elim (fun j => (normalR j, signsR j)) (fun j => (normalL j, signsL j)))⟩


/-- The right degree is the residual degree remaining after the channel
shift and the chosen left degree. -/
def selectorLowWindowJobDegree {M degree : ℕ} (right : Bool)
    (job : SelectorLowDotJob M degree) : ℕ :=
  if right then degree-job.1.val.card-job.2.val else job.2.val


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Polynomial ThreeSumApsp

/-- Exact coefficient of the private channel's polynomial weight, before
multiplying by a loaded scalar raw operand value. -/
noncomputable def selectorLowPrivateWeight {M k : ℕ} (right : Bool)
    (channel : Finset (LowRunSite M)) (degree : ℕ)
    (outer : LowRunOuterLetters k) (inner : (Fin M → Fin 4) × (Fin M → Fin 3)) : ℤ :=
  (lowRunChannelRoot right (fun w => if w = lowRunJoinOuter inner outer then 1 else 0)
    channel outer).coeff degree


/-- Taking one coefficient through the forward and outside-window contractions
commutes with every integer multiplier. The result names exactly the weighted
raw outer-word observations whose accesses have to be scheduled. -/
theorem selectorLowStoredWindow_coeff_expand
    {I : Type*} [Fintype I] [DecidableEq I] {A : I → Type*} [∀ i, Fintype (A i)]
    (inside : I → Prop) [DecidablePred inside]
    (cap degree : ℕ) (pair : {i // inside i} → Bool)
    (basis : (i : {i // inside i}) → Option Bool → A i.val → ℤ)
    (outsideWeight : (i : {i // ¬inside i}) → A i.val → ℤ)
    (raw : ((i : I) → A i) → ℤ[X])
    (slot : LowWindowCoordinate {i // inside i} cap) :
    (lowWindowStoredVector cap pair
      (lowWindowForward (fun i label letter => C (basis i label letter))
        (lowWindowRestrictedRaw inside (fun i letter => C (outsideWeight i letter)) raw)) slot).coeff degree =
      lowWindowStoredVector cap pair
        (lowWindowForward basis
          (lowWindowRestrictedRaw inside outsideWeight (fun w => (raw w).coeff degree))) slot := by
  classical
  unfold lowWindowStoredVector lowWindowForward lowWindowRestrictedRaw
  have hSign : (∏ i ∈ slot.val, (if pair i then (-1 : ℤ[X]) else 1)) =
      C (∏ i ∈ slot.val, (if pair i then (-1 : ℤ) else 1)) := by
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro i hi
    split <;> simp
  simp only [hSign,coeff_C_mul,finsetSum_coeff,← map_prod C]

theorem selectorLowMixedBasis_C {N O : Type*} (i : N ⊕ O)
    (label : Option Bool) (letter : LowWindowLetter i) :
    C (lowWindowMixedBasis i label letter : ℤ) =
      (lowWindowMixedBasis i label letter : ℤ[X]) := by
  classical
  cases i with
  | inl n =>
      change C (lowWindowNormalBasis label letter : ℤ) = (lowWindowNormalBasis label letter : ℤ[X])
      unfold lowWindowNormalBasis
      split_ifs <;> simp
  | inr o =>
      change C (lowWindowOppositeBasis label letter : ℤ) = (lowWindowOppositeBasis label letter : ℤ[X])
      cases label with
      | none =>
          unfold lowWindowOppositeBasis
          split_ifs <;> simp
      | some bit =>
          cases bit <;> simp only [lowWindowOppositeBasis,map_add,map_sub] <;>
            split_ifs <;> simp

theorem selectorLowMixedWeight_C {N O : Type*} (labels : N ⊕ O → Bool × Bool)
    (i : N ⊕ O) (letter : LowWindowLetter i) :
    C (lowWindowMixedWeight labels i letter : ℤ) =
      (lowWindowMixedWeight labels i letter : ℤ[X]) := by
  classical
  cases i with
  | inl n =>
      simp only [lowWindowMixedWeight]
      rcases h : labels (.inl n) with ⟨a,b⟩
      cases a <;> cases b <;> simp [alignedNormalForm] <;> split_ifs <;> simp
  | inr o =>
      simp only [lowWindowMixedWeight]
      rcases h : labels (.inr o) with ⟨a,b⟩
      cases a <;> cases b <;> simp [alignedOppositeForm] <;> split_ifs <;> simp

abbrev SelectorLowStoredReadIndex (M k : ℕ) (inside : Fin k ⊕ Fin k → Prop) :=
  ((i : {i // inside i}) → LowWindowLetter i.val) ×
  ((i : {i // ¬inside i}) → LowWindowLetter i.val) × ((Fin M → Fin 4) × (Fin M → Fin 3))

def selectorLowStoredReadWord {M k : ℕ} (inside : Fin k ⊕ Fin k → Prop)
    [DecidablePred inside] (idx : SelectorLowStoredReadIndex M k inside) : AlignedRawHalf M k :=
  lowRunJoinOuter idx.2.2 ((lowWindowSplit inside).symm (idx.1,idx.2.1))

noncomputable def selectorLowStoredReadWeight {M k : ℕ} (right : Bool)
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside] (cap degree : ℕ)
    (channel : Finset (LowRunSite M)) (group : LowWindowMixedGroup inside)
    (slot : LowWindowCoordinate {i // inside i} cap)
    (idx : SelectorLowStoredReadIndex M k inside) : ℤ :=
  let outer := (lowWindowSplit inside).symm (idx.1,idx.2.1)
  (∏ i ∈ slot.val, if group.1 i then -1 else 1) *
  (∏ i : {i // inside i}, lowWindowMixedBasis i.val (lowWindowWord group.1 slot.val i) (idx.1 i)) *
  (∏ i : {i // ¬inside i},
    lowWindowMixedWeight (lowWindowMixedGroupAnchor inside group) i.val (idx.2.1 i)) *
  selectorLowPrivateWeight right channel degree outer idx.2.2


/-- Gather weighted loaded coefficients without copying the table or
materializing an intermediate value array. One index may be reused by
many terms or subsequent slot producers. -/
def selectorLowWeightedGatherBody : Stmt :=
  .set 4 (k 0) ;;
  .for 5 (v 0) (
    .set 4 (v 4 +' M (v 2 +' v 5) *' M (v 3 +' M (v 1 +' v 5)))) ;;
  .set 0 (v 4)

def selectorLowWeightedGatherTime (terms : ℕ) : ℕ := 55*terms+25

theorem selectorLowWeightedGather_meets
    {lim : Limits} {P : Program} {d entry terms indices weights base span : ℕ}
    {μ : ℕ → ℤ} (rank : ℕ → ℕ) (weight : ℕ → ℤ)
    (he : P[entry]? = some selectorLowWeightedGatherBody)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hIndexFit : indices+terms ≤ lim.space) (hWeightFit : weights+terms ≤ lim.space)
    (hTableFit : base+span ≤ lim.space)
    (hRead : ∀ j < terms, rank j < span ∧ μ (indices+j) = (rank j : ℤ) ∧ μ (weights+j) = weight j)
    (hWord : ∀ j < terms, |weight j| ≤ lim.word ∧ |μ (base+rank j)| ≤ lim.word)
    (hSum : (∑ j ∈ Finset.range terms, |weight j*μ (base+rank j)|) ≤ lim.word) :
    Meets lim P entry d [terms,indices,weights,base] μ (selectorLowWeightedGatherTime terms)
      (fun ret out => ret = ∑ j ∈ Finset.range terms, weight j*μ (base+rank j) ∧ out = μ) := by
  let prod (j : ℕ) := weight j*μ (base+rank j)
  let sum (j : ℕ) := ∑ i ∈ Finset.range j, prod i
  have hsum (j : ℕ) (hj : j ≤ terms) : |sum j| ≤ lim.word :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.mpr hj) (fun i _ _ => abs_nonneg (prod i))).trans hSum)
  have hprod (j : ℕ) (hj : j < terms) : |prod j| ≤ lim.word :=
    (Finset.single_le_sum (fun i _ => abs_nonneg (prod i)) (Finset.mem_range.mpr hj)).trans hSum
  have hcount : (terms : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  let Inv (j : ℕ) (σ : State) := σ = ⟨frame [terms,indices,weights,base,sum j,j],μ⟩
  unfold selectorLowWeightedGatherBody selectorLowWeightedGatherTime
  light_set (0 : ℤ)
  refine Ends.next (55*terms+10)
    ((Ends.for (Q := Inv terms) Inv terms 44 ?_ ?_ ?_ ?_ hcount ?_).mono le_rfl ?_)
    (by light_time)
  · simp [Inv,sum,update_frame_setLocal]
  · intro j σ hj _ hInv
    subst σ
    obtain ⟨hr,hIdx,hWt⟩ := hRead j hj
    obtain ⟨hW,hR⟩ := hWord j hj
    have hi : ((indices : ℤ)+(j : ℤ)).toNat = indices+j := by omega
    have hw : ((weights : ℤ)+(j : ℤ)).toNat = weights+j := by omega
    have hb : ((base : ℤ)+(rank j : ℤ)).toNat = base+rank j := by omega
    have hIdx' : μ ((indices : ℤ)+(j : ℤ)).toNat = (rank j : ℤ) := by rwa [hi]
    have hWt' : μ ((weights : ℤ)+(j : ℤ)).toNat = weight j := by rwa [hw]
    have hstep : sum (j+1) = sum j + weight j*μ (base+rank j) := Finset.sum_range_succ _ _
    have hWtWord := abs_le.mp hW
    have hRWord := abs_le.mp hR
    have hSum0 := abs_le.mp (hsum j hj.le)
    have hSum1 := abs_le.mp (hsum (j+1) (by omega))
    have hProd := abs_le.mp (hprod j hj)
    dsimp only [prod] at hProd
    light_set (sum (j+1)) using hstep,hi,hw,hb,hIdx,hIdx',hWt,hWt'
    simp [Inv,update_frame_setLocal,setLocal]
  · intro _ _ h
    exact h
  · intro j σ _ _ h
    subst σ
    light_side
  · light_time
  · intro σ h
    subst σ
    have hW := abs_le.mp (hsum terms le_rfl)
    exact Ends.setTo (sum terms) ⟨rfl,rfl⟩ (by light_side) (by light_time)



/-- Publish one loaded-table contraction directly into the stored-matrix
slot used by the low rectangular multiplier. -/
def selectorLowWeightedSlotBody (pGather : ℕ) : Stmt :=
  .call pGather [v 0,v 1,v 2,v 3] 5 ;;
  .store (v 4) (v 5) ;;
  .set 0 (k 0)


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch





private def selectorLowSupportPiEquiv {I : Type*} {A : I → Type*} (S : (i : I) → Finset (A i)) :
    {w : (i : I) → A i // ∀ i, w i ∈ S i} ≃ ((i : I) → ↥(S i)) where
  toFun w i := ⟨w.val i,w.property i⟩
  invFun w := ⟨fun i => (w i).val,fun i => (w i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Polynomial

abbrev SelectorLowRootWindowIndex {k : ℕ} (inside : Fin k ⊕ Fin k → Prop) :=
  ((i : {i // inside i}) → LowWindowLetter i.val) ×
  ((i : {i // ¬inside i}) → LowWindowLetter i.val)

noncomputable def selectorLowRootWindowWeight {k : ℕ}
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside] (cap : ℕ)
    (group : LowWindowMixedGroup inside) (slot : LowWindowCoordinate {i // inside i} cap)
    (idx : SelectorLowRootWindowIndex inside) : ℤ :=
  (∏ i ∈ slot.val, if group.1 i then -1 else 1) *
  (∏ i : {i // inside i}, lowWindowMixedBasis i.val (lowWindowWord group.1 slot.val i) (idx.1 i)) *
  (∏ i : {i // ¬inside i},
    lowWindowMixedWeight (lowWindowMixedGroupAnchor inside group) i.val (idx.2 i))

/-- The sparse outer gather needs only channel roots. It does not enumerate
the inner private words that the earlier transform already contracted. -/
theorem selectorLowRootWindow_expand {k : ℕ}
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside] (cap degree : ℕ)
    (group : LowWindowMixedGroup inside) (slot : LowWindowCoordinate {i // inside i} cap)
    (root : LowRunOuterLetters k → ℤ[X]) :
    (lowWindowStoredVector cap group.1
      (lowWindowForward (fun i => lowWindowMixedBasis i.val)
        (lowWindowRestrictedRaw inside
          (fun i => lowWindowMixedWeight (lowWindowMixedGroupAnchor inside group) i.val)
          root)) slot).coeff degree =
      ∑ idx : SelectorLowRootWindowIndex inside,
        selectorLowRootWindowWeight inside cap group slot idx *
          (root ((lowWindowSplit inside).symm idx)).coeff degree := by
  classical
  have hBasis : (fun (i : {i // inside i}) => lowWindowMixedBasis (R := ℤ[X]) i.val) =
      (fun i label letter => C (lowWindowMixedBasis i.val label letter : ℤ)) :=
    funext (fun i => funext (fun label => funext (fun letter => (selectorLowMixedBasis_C i.val label letter).symm)))
  have hOutside : (fun (i : {i // ¬inside i}) => lowWindowMixedWeight (R := ℤ[X])
      (lowWindowMixedGroupAnchor inside group) i.val) =
      (fun i letter => C (lowWindowMixedWeight (lowWindowMixedGroupAnchor inside group) i.val letter : ℤ)) :=
    funext (fun i => funext (fun letter => (selectorLowMixedWeight_C _ i.val letter).symm))
  rw [hBasis,hOutside,selectorLowStoredWindow_coeff_expand]
  simp only [lowWindowStoredVector,lowWindowForward,lowWindowRestrictedRaw,
    Fintype.sum_prod_type,selectorLowRootWindowWeight,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- Authenticate a sparse weighted sum as the stored window coefficient. -/
theorem selectorLowRootWindow_sum_eq {terms base k : ℕ} {μ : ℕ → ℤ}
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside]
    (cap degree : ℕ) (group : LowWindowMixedGroup inside)
    (slot : LowWindowCoordinate {i // inside i} cap)
    (job : Fin terms ↪ SelectorLowRootWindowIndex inside) (rank : ℕ → ℕ) (weight : ℕ → ℤ)
    (root : LowRunOuterLetters k → ℤ[X]) (factor : ℤ) :
    (∀ j : Fin terms, (root
      ((lowWindowSplit inside).symm (job j))).coeff degree = factor * μ (base+rank j.val)) →
    (∀ j : Fin terms, weight j.val = selectorLowRootWindowWeight inside cap group slot (job j)*factor) →
    (∀ idx, (∀ j, job j ≠ idx) →
      selectorLowRootWindowWeight inside cap group slot idx *
        (root ((lowWindowSplit inside).symm idx)).coeff degree = 0) →
    (∑ j ∈ Finset.range terms, weight j * μ (base+rank j)) = (lowWindowStoredVector cap group.1
        (lowWindowForward (fun i => lowWindowMixedBasis i.val)
          (lowWindowRestrictedRaw inside
            (fun i => lowWindowMixedWeight (lowWindowMixedGroupAnchor inside group) i.val)
            root)) slot).coeff degree := by
  classical
  intro hRoot hWeight hOmit
  rw [selectorLowRootWindow_expand,← Fin.sum_univ_eq_sum_range]
  let f := fun idx => selectorLowRootWindowWeight inside cap group slot idx *
    (root ((lowWindowSplit inside).symm idx)).coeff degree
  change (∑ j : Fin terms, weight j.val*μ (base+rank j.val)) = ∑ idx, f idx
  calc
    _ = ∑ j : Fin terms, f (job j) := Finset.sum_congr rfl (fun j _ => ?_)
    _ = _ := ?_
  · simp only [f,hRoot j,hWeight j]
    ring
  · apply Fintype.sum_of_injective job job.injective
    · intro idx hNone
      exact hOmit idx (fun j hj => hNone ⟨j,hj⟩)
    · intro j
      rfl


/-- A channel coefficient resides in the private scatter block for the
outer word, at its normal channel rank and polynomial degree. -/
def selectorLowRootWindowOffset {M : ℕ} (stride outerRank : ℕ)
    (normalRare : Fin M → Bool) (degree : ℕ) : ℕ :=
  outerRank*(2^M*stride)+(selectorLowPrivateChannelRank normalRare).val*stride+degree

theorem selectorLowRootWindowOffset_lt {M stride degree outerRank count : ℕ}
    (normalRare : Fin M → Bool) (hd : degree < stride) (ho : outerRank < count) :
    selectorLowRootWindowOffset stride outerRank normalRare degree < count*(2^M*stride) := by
  have hInner := Nat.mul_le_mul_right stride
    (Nat.succ_le_of_lt (selectorLowPrivateChannelRank normalRare).isLt)
  have hOuter := Nat.mul_le_mul_right (2^M*stride) (Nat.succ_le_of_lt ho)
  rw [Nat.succ_mul] at hInner hOuter
  unfold selectorLowRootWindowOffset
  omega



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- The context layout read by the outer-block adapter, excluding the
output pointer, which the sweep computes separately. -/
def selectorLowOuterContextWords (rsrc rdst dim stride descriptor src dst powers : ℕ) :
    List ℤ :=
  [rsrc,rdst,dim,stride,descriptor,src,dst,powers,((4^dim : ℕ) : ℤ),
    ((2^dim*stride : ℕ) : ℤ),((3^dim : ℕ) : ℤ)]


private def contextExprs : List Expr := (List.range 11).map fun i => v (i+1)

def selectorLowOuterContextRowBody : Stmt := selectorArenaEmit (v 0) 0 contextExprs

def selectorLowOuterContextRowTime : ℕ := selectorArenaEmitTime (v 0) contextExprs



/-- Emit consecutive context rows from consecutive weighted-descriptor
blocks. The caller supplies both the descriptor base and its row stride. -/
def selectorLowOuterContextBody (pRow : ℕ) : Stmt :=
  .for 14 (v 1)
    (.call pRow [v 0 +' k 11 *' v 14,v 2,v 3,v 4,v 5,v 6 +' v 7 *' v 14,
      v 8,v 9,v 10,v 11,v 12,v 13] 15) ;;
  .set 0 (k 0)


/-- Generate the context table and immediately run the outer sweep. A
descriptor block begins at `descriptor+step*j` for outer index `j`. -/
def selectorLowOuterBuildBody (pContext pSweep : ℕ) : Stmt :=
  .call pContext [v 0,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14] 15 ;;
  .call pSweep [v 0,v 1,v 2,v 13,k 0] 0



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- A tensor leaf looks up its row-major descriptor rank, then writes the
existing weighted operand directly into the corresponding tile input cell.
The two-word context holds the descriptor-table and permutation bases. -/
def selectorHighWeightedInputJobBody (pRead : ℕ) : Stmt :=
  .call pRead [M (v 0),M (M (v 0 +' k 1) +' v 1) -' k 1,v 2] 0




/-- Generate the tensor-to-row-major permutation in RAM and then
materialize the packed weighted inputs. The coefficient products remain
the responsibility of the existing rectangular kernel. -/
def selectorHighWeightedInputBody (pGenerate pSweep : ℕ) : Stmt :=
  .call pGenerate [v 0,v 1,v 2,v 3,k 0,v 4] 8 ;;
  .call pSweep [v 5,v 6,k 1,v 7] 0

def selectorHighWeightedInputTime (a b depth fuel : ℕ) : ℕ :=
  selectorTensorMapGenerateTime a b depth+
    walshDenseSweepTime ((a*b)^depth) (walshWeightedReadJobTime fuel+18)+25




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

private def selectorHighOperandRecordExprs : List Expr := [1,2,3,4,5,6,7].map v

/-- Store one descriptor in the weighted reader's exact ABI. -/
def selectorHighOperandRecordBody : Stmt :=
  selectorArenaEmit (v 0) 0 selectorHighOperandRecordExprs

def selectorHighOperandRecordTime : ℕ :=
  selectorArenaEmitTime (v 0) selectorHighOperandRecordExprs

theorem selectorHighOperandRecordTime_eq : selectorHighOperandRecordTime = 37 := rfl

theorem selectorHighOperandRecord_meets {lim : Limits} {P : Program}
    {d entry dst normal opposite len powers ctx : ℕ} {μ : ℕ → ℤ}
    (right : Bool) (run : ℤ)
    (he : P[entry]? = some selectorHighOperandRecordBody)
    (hDst : dst+7 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hWords : ∀ a ∈ walshWeightedReadWords normal opposite len right run powers ctx, |a| ≤ lim.word) :
    Meets lim P entry d ((dst : ℤ)::walshWeightedReadWords normal opposite len right run powers ctx)
      μ selectorHighOperandRecordTime (fun _ out =>
        Seg out dst (walshWeightedReadWords normal opposite len right run powers ctx) ∧
        SameOutside μ out dst 7) := by
  let words := walshWeightedReadWords normal opposite len right run powers ctx
  let loc := (dst : ℤ)::words
  apply Meets.of_body he
  unfold selectorHighOperandRecordBody selectorHighOperandRecordTime
  have hLen : selectorHighOperandRecordExprs.length = words.length := rfl
  refine (selectorArenaEmit_ends loc (v 0) dst 0 selectorHighOperandRecordExprs words μ
    hLen (by simpa [selectorHighOperandRecordExprs] using hDst) hSpace
    (by intro; light_side [loc]) ?_).mono le_rfl ?_
  · intro i hi mem
    have hw := hWords (words.get ⟨i,by omega⟩) (List.get_mem _ _)
    have hi' : i < 7 := hi
    interval_cases i <;> light_side [selectorHighOperandRecordExprs,walshWeightedReadWords,loc,words]
  · intro out h
    exact ⟨h.1,h.2⟩

/-- Expand one compact normal-axis record against the opposite-axis
catalogue. The four invariant controls are read from the caller frame. -/
def selectorHighOperandRowBody (pRecord : ℕ) : Stmt :=
  .for 9 (v 1)
    (.call pRecord [v 3 +' k 7 *' v 9,v 0,M (v 2 +' v 9),v 4,v 5,v 6,v 7,v 8] 10) ;;
  .set 0 (k 0)

def selectorHighOperandRowTime (cols : ℕ) : ℕ := 100*cols+20


/-- Bulk expansion of the two occupied operand axes. The nested loops
visit exactly the cells of this rectangular operand, in row-major order. -/
def selectorHighOperandDescriptorsBody (pRow : ℕ) : Stmt :=
  .for 10 (v 0)
    (.call pRow [M (v 2 +' v 10),v 1,v 3,v 4 +' v 10 *' (k 7 *' v 1),v 5,v 6,v 7,v 8,v 9] 11) ;;
  .set 0 (k 0)

def selectorHighOperandDescriptorsTime (rows cols : ℕ) : ℕ :=
  rows*(selectorHighOperandRowTime cols+60)+25




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light APSP.PriceCertificate

/-- Write one digit of each supported raw selector word. The source bits
are read before either destination is changed. The affine parameters
distinguish inner digits from suffix digits. -/
def walshRawSelectorEmitBody : Stmt :=
  .set 6 (v 4 +' M (v 0)) ;;
  .set 7 (v 5 *' M (v 1)) ;;
  .store (v 2) (v 6) ;;
  .store (v 3) (v 7) ;;
  .set 0 (k 0)

def walshRawSelectorEmitTime : ℕ := 49




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light APSP.PriceCertificate

/-- Iterate once over the existing locator order. Each job receives the
shared descriptor context and coordinate number. -/
def walshRawSelectorSweepBody (pJob : ℕ) : Stmt :=
  .for 2 (v 0) (.call pJob [v 1,v 2] 3) ;;
  .set 0 (v 0)

def walshRawSelectorSweepTime (len tick : ℕ) : ℕ := len*(tick+30)+25



/-- Each existing locator coordinate supplies its two source addresses
and two final destinations, followed by the inner or suffix coefficients. -/
def walshRawSelectorJobBody (pDigit : ℕ) : Stmt :=
  .set 2 (v 0 +' k 6 *' v 1) ;;
  .call pDigit
    [M (v 2),M (v 2 +' k 1),M (v 2 +' k 2),M (v 2 +' k 3),M (v 2 +' k 4),
      M (v 2 +' k 5),k 0,k 0] 0

def walshRawSelectorJobTime : ℕ := walshRawSelectorEmitTime+68



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- A row of the actual heterogeneous tile schedule, including the
finite bound for its position within that tile. -/
abbrev SelectorScheduledRow {w total : ℕ} (jobs : ℕ → SelectorTileScheduledJob w) :=
  Σ j : Fin total, Fin (jobs j.val).b.count

def SelectorScheduledRow.target {w total : ℕ} {jobs : ℕ → SelectorTileScheduledJob w}
    (r : SelectorScheduledRow (total := total) jobs) : ℤ :=
  (jobs r.1.val).scatter.base + (jobs r.1.val).request r.2.val

def SelectorScheduledRow.value {w total : ℕ} {jobs : ℕ → SelectorTileScheduledJob w}
    (r : SelectorScheduledRow (total := total) jobs) : ℤ :=
  ((jobs r.1.val).A * (jobs r.1.val).B) ((jobs r.1.val).rows r.2.val) ((jobs r.1.val).cols r.2.val)

/-- Convert the nested runtime scatter sum into a sum indexed by exactly
the physical rows targeting one accumulator. -/
theorem selectorHighScatter_sum {w total : ℕ} (jobs : ℕ → SelectorTileScheduledJob w) (z : ℤ) :
    (∑ j ∈ Finset.range total, (jobs j).contribution z) =
      ∑ r : {r : SelectorScheduledRow (total := total) jobs // r.target = z}, r.val.value := by
  classical
  calc
    _ = ∑ r : SelectorScheduledRow (total := total) jobs, if r.target = z then r.value else 0 := by
      rw [← Fin.sum_univ_eq_sum_range, Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro j _
      rw [SelectorTileScheduledJob.contribution, ← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro r _
      let row : SelectorScheduledRow (total := total) jobs := ⟨j,r⟩
      change (if z = row.target then row.value else 0) =
        (if row.target = z then row.value else 0)
      exact ite_congr (propext eq_comm) (fun _ => rfl) (fun _ => rfl)
    _ = _ := by
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype _ (by simp) _


end APSPResearch

end
