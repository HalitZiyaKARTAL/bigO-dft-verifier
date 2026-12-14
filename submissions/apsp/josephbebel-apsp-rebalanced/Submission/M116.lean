import Submission.M114
import Submission.M4
import Submission.M6

set_option autoImplicit true
set_option maxHeartbeats 800000

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / C2L glue: one transform phase (`frontierH2_C2L_transform`)

Replays `SelectorTilePhase.run`: the 31-instruction descriptor loader (pointer setup, `one 1`,
fourteen stack pops through cell 20) reads only the 14-word descriptor; then the evaluator is
covered by `H2C2LEval`.
-/

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

private theorem codeAt_mid' (A l B : List EndStatement.Instr) : CodeAt (A ++ l ++ B) A.length l := by
  show l <+: List.drop A.length (A ++ l ++ B)
  rw [List.append_assoc,List.drop_left]
  exact List.prefix_append _ _

/-- Stack pops through the cursor in cell 20 read exactly the popped cells. -/
private theorem popWords_loads {w : ℕ} (hw : 0 < w) (regs : List ℤ)
    (hregs : ∀ r ∈ regs, r ≠ 20 ∧ r ≠ 1) (P : List EndStatement.Instr) (pc : ℕ)
    (m : ℤ → BitVec w) (p : ℤ) (hcode : CodeAt P pc (selectorStackPopWords regs))
    (hp : 21+(regs.length : ℤ) ≤ p) (hend : p < (2 : ℤ)^(w-1))
    (hptr : m 20 = BitVec.ofInt w p) (hone : m 1 = 1) :
    OracleWordLoadsIn P (Set.Ico (p-regs.length) p) (selectorStackPopWords regs).length ⟨pc,m⟩ := by
  induction regs generalizing pc m p with
  | nil => exact OracleWordLoadsIn.zero _
  | cons r rs ih =>
    obtain ⟨⟨hr20,hr1⟩,hrs⟩ := List.forall_mem_cons.1 hregs
    have hcode' : CodeAt P pc ([.sub 20 20 1, .load r 20] ++ selectorStackPopWords rs) := by
      simpa [selectorStackPopWords,selectorStackPop] using hcode
    have hpos : (0 : ℤ) < 2^(w-1) := by positivity
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at hp
    have hdec : m 20 - m 1 = BitVec.ofInt w (p-1) := by
      rw [hptr,hone,BitVec.sub_eq_add_neg,Int.sub_eq_add_neg,BitVec.ofInt_add,BitVec.ofInt_neg]
      rfl
    have hget : (m 20 - m 1).toInt = p-1 := by
      rw [hdec,BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]
    have hPair : OracleWordLoadsIn P (Set.Ico (p-((r::rs).length : ℕ)) p) 2 ⟨pc,m⟩ := by
      have := OracleWordLoadsIn.straight (S := Set.Ico (p-((r::rs).length : ℕ)) p)
        [.sub 20 20 1, .load r 20] pc m hcode'.left
        (by simp [Straight]) (fun k hk i j hij => by
          have hk' : k = 0 ∨ k = 1 := by simp at hk; omega
          rcases hk' with rfl | rfl
          · simp at hij
          · simp at hij
            obtain ⟨-,rfl⟩ := hij
            simp only [List.take,effects,List.foldl,effect,Function.update_self,hget]
            simp only [Set.mem_Ico,List.length_cons,Nat.cast_add,Nat.cast_one]
            omega)
      simpa using this
    set m' := effects [EndStatement.Instr.sub 20 20 1, .load r 20] m with hm'
    have hSteps : Steps P 2 ⟨pc,m⟩ ⟨pc+2,m'⟩ :=
      steps_straight [.sub 20 20 1, .load r 20] pc m hcode'.left (by simp [Straight])
    have h20 : m' 20 = BitVec.ofInt w (p-1) := by
      simp [hm',effects,effect,Function.update_apply,hr20.symm,hdec]
    have h1 : m' 1 = 1 := by
      simp [hm',effects,effect,Function.update_apply,hr1.symm,hone]
    have hRest := ih hrs (pc+2) m' (p-1) (by simpa using hcode'.right) (by omega) (by omega) h20 h1
    have hAll := hPair.trans hSteps (hRest.mono (by
      intro z hz
      simp only [Set.mem_Ico,List.length_cons,Nat.cast_add,Nat.cast_one] at hz ⊢
      omega))
    have hLen : (selectorStackPopWords (r::rs)).length = 2+(selectorStackPopWords rs).length := by
      simp; omega
    rw [hLen]
    exact hAll

/-- The descriptor-loader prefix of `selectorTransformFromDescriptor`. -/
private def loaderPrefix (cell : ℤ) : List EndStatement.Instr :=
  [.sub 20 20 20, .add 20 cell 20] ++ selectorLoadDescriptor

private theorem loaderPrefix_length (cell : ℤ) : (loaderPrefix cell).length = 31 := by
  simp [loaderPrefix,selectorLoadDescriptor_length]

private theorem fromDescriptor_eq (e : ℕ) (cell : ℤ) :
    selectorTransformFromDescriptor e cell = loaderPrefix cell ++ selectorTransformEvaluator (e+31) :=
  rfl

/-- Loads of the 31-instruction prefix lie in the descriptor. -/
private theorem loaderPrefix_loads {w : ℕ} (hw : 0 < w) (P : List EndStatement.Instr) (pc : ℕ)
    (m : ℤ → BitVec w) (cell p : ℤ) (hcode : CodeAt P pc (loaderPrefix cell))
    (hcell : 46 ≤ cell) (hp : 46 ≤ p) (hend : p+14 < (2:ℤ)^(w-1))
    (hptr : m cell = BitVec.ofInt w (p+14)) :
    OracleWordLoadsIn P (Set.Ico p (p+14)) 31 ⟨pc,m⟩ := by
  have hcode' : CodeAt P pc ([.sub 20 20 20, .add 20 cell 20, .one 1] ++
      selectorStackPopWords selectorDescriptorRegisters) := by
    simpa [loaderPrefix,selectorLoadDescriptor] using hcode
  have hHead : OracleWordLoadsIn P (Set.Ico p (p+14)) 3 ⟨pc,m⟩ := by
    have := OracleWordLoadsIn.straight (S := Set.Ico p (p+14))
      [.sub 20 20 20, .add 20 cell 20, .one 1] pc m hcode'.left (by simp [Straight])
      (fun k hk i j hij => by
        have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by simp at hk; omega
        rcases hk' with rfl | rfl | rfl <;> simp at hij)
    simpa using this
  set m' := effects [EndStatement.Instr.sub 20 20 20, .add 20 cell 20, .one 1] m with hm'
  have hSteps : Steps P 3 ⟨pc,m⟩ ⟨pc+3,m'⟩ :=
    steps_straight [.sub 20 20 20, .add 20 cell 20, .one 1] pc m hcode'.left (by simp [Straight])
  have hc20 : cell ≠ 20 := by omega
  have hc1 : cell ≠ 1 := by omega
  have h20 : m' 20 = BitVec.ofInt w (p+14) := by
    simp [hm',effects,effect,hc20,hptr]
  have h1 : m' 1 = 1 := by
    simp [hm',effects,effect,Function.update_apply,wd]
  have hregs : ∀ r ∈ selectorDescriptorRegisters, r ≠ 20 ∧ r ≠ 1 := by
    simp [selectorDescriptorRegisters]
  have hRest := popWords_loads hw selectorDescriptorRegisters hregs P (pc+3) m' (p+14)
    (by simpa using hcode'.right) (by simp [selectorDescriptorRegisters]; omega) hend h20 h1
  have hLen : (selectorStackPopWords selectorDescriptorRegisters).length = 28 := by
    simp [selectorDescriptorRegisters]
  rw [hLen] at hRest
  have hAll := hHead.trans hSteps (hRest.mono (by
    intro z hz
    simp only [Set.mem_Ico,selectorDescriptorRegisters,List.length_cons,List.length_nil] at hz ⊢
    push_cast at hz
    omega))
  simpa using hAll

/-- Copy of the (private) `selectorLoadDescriptorAt_continue` of `SelectorTileRAM`. -/
private theorem loaderPrefix_continue {w a b : ℕ}
    (c : SelectorGeneratorConfig w a b)
    (before after : List EndStatement.Instr) (m : ℤ → BitVec w)
    (cell p : ℤ) (base ib stride t : ℕ)
    (hcell : 46 ≤ cell) (hp : 46 ≤ p) (hend : p+14 < (2:ℤ)^(w-1))
    (hptr : m cell = BitVec.ofInt w (p+14))
    (hdesc : ∀ i : Fin 14, m (p+i.val) = BitVec.ofInt w (c.descriptor base ib stride)[i.val]) :
    ∃ next, EndStatement.exec (before ++ loaderPrefix cell ++ after) (t+31) before.length m =
        EndStatement.exec (before ++ loaderPrefix cell ++ after) t
          (before.length+(loaderPrefix cell).length) next ∧
      (SelectorInitArguments c next base ib stride ∧ ∀ x : ℤ, (x < 0 ∨ 46 ≤ x) → next x = m x) := by
  let setup : List SelectorRegisterOp := [.sub 20 20 20, .add 20 cell 20]
  let middle := setup.foldl SelectorRegisterOp.apply m
  let pre := before ++ setup.map SelectorRegisterOp.instr
  let P := pre ++ selectorLoadDescriptor ++ after
  have hp' : pre.length = before.length+2 := by simp [pre,setup]
  have hM (x : ℤ) (hx : x < 0 ∨ 46 ≤ x) : middle x = m x := by
    have hne : x ≠ 20 := by omega
    simp [middle,setup,SelectorRegisterOp.apply,hne]
  have hMptr : middle 20 = BitVec.ofInt w (p+14) := by
    have hne : cell ≠ 20 := by omega
    simp [middle,setup,SelectorRegisterOp.apply,hne,hptr]
  have hMdesc (i : Fin 14) :
      middle (p+i.val) = BitVec.ofInt w (c.descriptor base ib stride)[i.val] := by
    have hn : 0 ≤ (i.val : ℤ) := Nat.cast_nonneg _
    exact (hM _ (by omega)).trans (hdesc i)
  obtain ⟨next,he,hargs,_,hframe⟩ := selectorLoadDescriptor_continue
    c pre after middle p base ib stride t hp hend hMptr hMdesc
  have hsetup := SelectorRegisterOp.run_continue before (selectorLoadDescriptor ++ after) setup m (t+29)
  have hcode : before ++ setup.map SelectorRegisterOp.instr ++ (selectorLoadDescriptor ++ after) = P := by
    simp [P,pre,List.append_assoc]
  rw [hcode] at hsetup
  have hP : before ++ loaderPrefix cell ++ after = P := by
    simp [P,pre,setup,loaderPrefix,SelectorRegisterOp.instr,List.append_assoc]
  rw [hP,loaderPrefix_length]
  refine ⟨next,?_,hargs,?_⟩
  · have htime : t+29+setup.length = t+31 := by simp [setup]
    rw [htime] at hsetup
    change EndStatement.exec P (t+29) pre.length middle = EndStatement.exec P t (pre.length+29) next at he
    have hlen : before.length+setup.length = pre.length := by simp [pre]
    rw [hlen] at hsetup
    have h := hsetup.trans he
    rw [hp'] at h
    simpa [Nat.add_assoc] using h
  · intro x hx
    have hn : x ∉ selectorDescriptorRegisters := by
      simp only [selectorDescriptorRegisters,List.mem_cons,List.mem_nil_iff,or_false]
      omega
    exact (hframe _ (by omega) (by omega) hn).trans (hM x hx)

theorem frontierH2_C2L_transform_done : stub_pi% @APSPResearch.Frontier.frontierH2_C2L_transform.stmt := by
  intro hE w a b c p weight input before after m hstatic hin
  have hw : 0 < w := by have := c.wordWidth; omega
  have hcell : (46 : ℤ) ≤ p.pointer := by exact_mod_cast p.pointerLower
  have hdlo : (46 : ℤ) ≤ p.descriptor := by exact_mod_cast p.descriptorLower
  obtain ⟨mid,hRun,hargs,hframe⟩ := steps_of_segment (before := before) (seg := loaderPrefix p.pointer)
    (F := 31) (m := m) (fun after' t => loaderPrefix_continue c before after' m p.pointer p.descriptor
      p.base p.inputBase p.stride t hcell hdlo p.descriptorUpper hstatic.pointer hstatic.descriptor)
  set pre := before ++ loaderPrefix p.pointer with hpre
  have hpreLen : pre.length = before.length+31 := by simp [pre,loaderPrefix_length]
  have hP : before ++ selectorTransformFromDescriptor before.length p.pointer ++ after =
      pre ++ selectorTransformEvaluator pre.length ++ after := by
    rw [fromDescriptor_eq,hpreLen]
    simp [pre,List.append_assoc]
  rw [hP]
  have hRun' : Steps (pre ++ selectorTransformEvaluator pre.length ++ after) 31 ⟨before.length,m⟩
      ⟨pre.length,mid⟩ := by
    have := steps_append (selectorTransformEvaluator pre.length ++ after) hRun
    rw [loaderPrefix_length] at this
    rw [hpreLen,← List.append_assoc] at *
    exact this
  have hFirst : OracleWordLoadsIn (pre ++ selectorTransformEvaluator pre.length ++ after)
      (h2Low ∪ h2PhaseRegion p) 31 ⟨before.length,m⟩ := by
    have hcode : CodeAt (pre ++ selectorTransformEvaluator pre.length ++ after) before.length
        (loaderPrefix p.pointer) := by
      have := codeAt_mid' before (loaderPrefix p.pointer) (selectorTransformEvaluator pre.length ++ after)
      simpa [pre,List.append_assoc] using this
    refine (loaderPrefix_loads hw _ _ m p.pointer p.descriptor hcode hcell hdlo p.descriptorUpper
      hstatic.pointer).mono ?_
    intro z hz
    exact Or.inr (Or.inl hz)
  have hinput (i : ℕ) (hi : p.footprint.readable i) : mid i = BitVec.ofInt w (input i) :=
    (hframe i (Or.inr (p.footprint.inputCells i hi).1)).trans (hin i hi)
  have hcoef (i : Fin a) (j : Fin b) :
      mid (c.coefficient+i.val*b+j.val) = BitVec.ofInt w (weight i j) :=
    (hframe _ (Or.inr (p.footprint.coefficientCells i j).1)).trans (hstatic.coefficients i j)
  have hEval := hE c p.table p.footprint weight pre after mid p.base p.inputBase p.stride input hargs
    p.reserve p.zero p.work p.input hinput hcoef
  have hAll := hFirst.trans hRun' (hEval.mono (by
    intro z hz
    rcases hz with hz | hz
    · exact Or.inl hz
    · exact Or.inr (Or.inr hz)))
  exact hAll


end Frontier
end APSPResearch

end
