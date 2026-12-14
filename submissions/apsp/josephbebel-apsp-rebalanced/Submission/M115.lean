import Submission.M114
import Submission.M30
import Submission.M31
import Submission.M4
import Submission.M6
import Submission.M72
import Submission.M75
import Submission.M83

set_option autoImplicit true
set_option maxHeartbeats 800000

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# C2L / scatter: load coverage of `selectorMailboxScatter`

Mailbox reload (one load of cell 64), descriptor pops (loads of `[desc, desc+6)`), and the add
loop (loads at `ids+j`, `base+request j`, `values+j`, plus the two exit tests).
-/

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

theorem scatterMailbox_loads {w : ℕ} {P : List EndStatement.Instr} (pc : ℕ)
    (m : ℤ → BitVec w) (hw : 0 < w) (hfit : (64 : ℤ) < 2^(w-1))
    (hcode : CodeAt P pc selectorScatterMailbox) :
    OracleWordLoadsIn P {z | 0 ≤ z ∧ z < 128} 9 ⟨pc,m⟩ := by
  have hpos : (0 : ℤ) ≤ 2^(w-1) := by positivity
  have hdouble (x : ℤ) : BitVec.ofInt w x + BitVec.ofInt w x = BitVec.ofInt w (x+x) :=
    (BitVec.ofInt_add _ _).symm
  have h7 : effects (selectorScatterMailbox.take 7) m 20 = BitVec.ofInt w 64 := by
    simp only [selectorScatterMailbox, List.cons_append, List.nil_append, List.replicate,
      List.take, effects_cons, effects_nil, effect, Function.update_self, hdouble]
    rfl
  have := (runLoads_straight (S := {z : ℤ | 0 ≤ z ∧ z < 128}) selectorScatterMailbox pc m hcode
    (by simp [selectorScatterMailbox, Straight]) (fun k hk i j hij => ?_)).2
  · simpa using this
  · have hk' : k < 9 := by simpa using hk
    interval_cases k <;> simp [selectorScatterMailbox] at hij
    obtain ⟨rfl,rfl⟩ := hij
    rw [h7, BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]
    simp

theorem popWords_loads {w : ℕ} {P : List EndStatement.Instr} {S : Set ℤ} (regs : List ℤ)
    (pc : ℕ) (m : ℤ → BitVec w) (p : ℤ) (hcode : CodeAt P pc (selectorStackPopWords regs))
    (hw : 0 < w) (hp : 21+regs.length ≤ p) (hend : p < (2 : ℤ)^(w-1))
    (hptr : m 20 = BitVec.ofInt w p) (hone : m 1 = 1)
    (hregs : ∀ r ∈ regs, r ≠ 20 ∧ r ≠ 1)
    (hS : ∀ z : ℤ, p-regs.length ≤ z → z < p → z ∈ S) :
    OracleWordLoadsIn P S (2*regs.length) ⟨pc,m⟩ := by
  induction regs generalizing pc m p with
  | nil => exact OracleWordLoadsIn.zero _
  | cons r rs ih =>
    obtain ⟨⟨hr20,hr1⟩,hrs⟩ := List.forall_mem_cons.1 hregs
    have hcode' : CodeAt P pc ([.sub 20 20 1, .load r 20] ++ selectorStackPopWords rs) := by
      simpa [selectorStackPopWords, selectorStackPop, List.flatMap_cons] using hcode
    have hpos : (0 : ℤ) < 2^(w-1) := by positivity
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hp hS
    have hsub : BitVec.ofInt w p - 1 = BitVec.ofInt w (p-1) := by
      rw [BitVec.sub_eq_add_neg, ← show BitVec.ofInt w 1 = 1 from rfl, ← BitVec.ofInt_neg,
        ← BitVec.ofInt_add]
      congr 1
    have hget : (BitVec.ofInt w p - 1).toInt = p-1 := by
      rw [hsub, BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]
    have hPair := (runLoads_straight (P := P) (S := S) [.sub 20 20 1, .load r 20] pc m hcode'.left
      (by simp [Straight]) (fun k hk i j hij => ?_)).2
    · set m' := effects [EndStatement.Instr.sub 20 20 1, .load r 20] m with hm'
      have hSteps : Steps P 2 ⟨pc,m⟩ ⟨pc+2,m'⟩ :=
        steps_straight [.sub 20 20 1, .load r 20] pc m hcode'.left (by simp [Straight])
      have h20 : m' 20 = BitVec.ofInt w (p-1) := by
        simp [hm',effects,effect,Ne.symm hr20,hptr,hone]
        exact hsub
      have h1' : m' 1 = 1 := by
        simp [hm',effects,effect,Function.update_apply,Ne.symm hr1,hone]
      have hRest := ih (pc+2) m' (p-1) (by simpa using hcode'.right) (by omega) (by omega) h20 h1'
        hrs (fun z h1 h2 => hS z (by omega) (by omega))
      have hAll := (hPair).trans hSteps hRest
      simpa [selectorStackPopWords, selectorStackPop, List.flatMap_cons, Nat.mul_succ,
        Nat.add_comm] using hAll
    · have hk' : k < 2 := by simpa using hk
      interval_cases k <;> simp at hij
      obtain ⟨rfl,rfl⟩ := hij
      simp only [List.take, effects_cons, effects_nil, effect, Function.update_self, hptr, hone]
      rw [hget]
      exact hS _ (by omega) (by omega)

/-- The add loop. -/
theorem scatterLoop_loads {w : ℕ} {P : List EndStatement.Instr} {S : Set ℤ} (pc : ℕ)
    (hcode : CodeAt P pc (selectorScatterAddLoop pc)) (count : ℕ) (m : ℤ → BitVec w)
    (ids values base : ℤ) (request : ℕ → ℤ)
    (hw : 0 < w) (hcountFit : (count : ℤ) ≤ 2^(w-1))
    (hids : 46 ≤ ids) (hvalues : 46 ≤ values)
    (hiEnd : ids+count < 2^(w-1)) (hvEnd : values+count < 2^(w-1))
    (hrow : ∀ j < count, m (ids+j) = BitVec.ofInt w (request j))
    (haddr : ∀ j < count, 46 ≤ base+request j ∧ base+request j < 2^(w-1))
    (hapart : ∀ j < count, (base+request j < ids ∨ ids+count ≤ base+request j) ∧
      (base+request j < values ∨ values+count ≤ base+request j))
    (h10 : m 10 = BitVec.ofInt w ids) (h11 : m 11 = BitVec.ofInt w values)
    (h12 : m 12 = BitVec.ofInt w base) (h14 : m 14 = BitVec.ofInt w (-(count : ℤ)))
    (h15 : (m 15).toInt < 0) (h19 : m 19 = BitVec.ofInt w 1)
    (hS : ∀ j < count, ids+j ∈ S ∧ values+j ∈ S ∧ base+request j ∈ S) :
    OracleWordLoadsIn P S (11*count+2) ⟨pc,m⟩ := by
  have hc : CodeAt P pc ([.bltz 14 (pc+2)] ++ ([.bltz 15 (pc+12)] ++ (selectorScatterAddWord ++
      ([.add 10 10 19, .add 11 11 19, .add 14 14 19] ++ [.bltz 15 pc])))) := by
    simpa [selectorScatterAddLoop] using hcode
  have h0 : P.getD pc .reject = .bltz 14 (pc+2) := (hc.left).head
  have h1 : P.getD (pc+1) .reject = .bltz 15 (pc+12) := by
    simpa using hc.right.head
  have hW : CodeAt P (pc+2) selectorScatterAddWord := by
    simpa using hc.right.right.left
  have hA : CodeAt P (pc+8) [.add 10 10 19, .add 11 11 19, .add 14 14 19] := by
    have := hc.right.right.right.left
    simpa [selectorScatterAddWord, Nat.add_assoc] using this
  have hB : P.getD (pc+11) .reject = .bltz 15 pc := by
    have := (hc.right.right.right.right).head
    simpa [selectorScatterAddWord, Nat.add_assoc] using this
  have hpow : (0 : ℤ) < 2^(w-1) := by positivity
  let inv := fun (j : ℕ) (mem : ℤ → BitVec w) =>
    mem 10 = BitVec.ofInt w (ids+j) ∧ mem 11 = BitVec.ofInt w (values+j) ∧
    mem 12 = BitVec.ofInt w base ∧ mem 14 = BitVec.ofInt w ((j : ℤ)-count) ∧
    mem 15 = m 15 ∧ mem 19 = BitVec.ofInt w 1 ∧
    ∀ k < count, mem (ids+k) = BitVec.ofInt w (request k)
  have hinit : inv 0 m := by
    refine ⟨by simpa using h10, by simpa using h11, h12, by simpa using h14, rfl, h19, hrow⟩
  refine runLoads_iter (P := P) (S := S) (w := w) pc 11 count inv ?_ ?_ m hinit |>.elim
    (fun _ h => h.2) 
  · intro j hj mem hm
    obtain ⟨hm10,hm11,hm12,hm14,hm15,hm19,hmrow⟩ := hm
    obtain ⟨hS1,hS2,hS3⟩ := hS j hj
    obtain ⟨hl,hu⟩ := haddr j hj
    have hjc : (j : ℤ) < count := by exact_mod_cast hj
    have hcnt : (mem 14).toInt < 0 := by
      rw [hm14, BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]; omega
    have hc10 : (mem 10).toInt = ids+j := by
      rw [hm10, BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]
    have hc11 : (mem 11).toInt = values+j := by
      rw [hm11, BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]
    -- first test
    have R1 : RunLoads P S 1 ⟨pc,mem⟩ ⟨pc+2,mem⟩ := by
      refine (RunLoads.single (c := ⟨pc,mem⟩) (d := ⟨pc+2,mem⟩) ?_ ?_)
      · rw [step_bltz' h0]; simp [hcnt]
      · intro i j' h; simp only at h; rw [h0] at h; cases h
    -- the word
    have hreq : mem (ids+j) = BitVec.ofInt w (request j) := hmrow j hj
    have hbr : BitVec.ofInt w base + BitVec.ofInt w (request j) =
        BitVec.ofInt w (base+request j) := (BitVec.ofInt_add _ _).symm
    have R2 : RunLoads P S 6 ⟨pc+2,mem⟩ ⟨pc+2+6,effects selectorScatterAddWord mem⟩ := by
      have := runLoads_straight (P := P) (S := S) selectorScatterAddWord (pc+2) mem hW
        (by simp [selectorScatterAddWord, Straight]) (fun k hk i j' hij => ?_)
      · exact this
      · have hk' : k < 6 := by simpa [selectorScatterAddWord] using hk
        have e2 : effects (selectorScatterAddWord.take 2) mem 18 =
            BitVec.ofInt w (base+request j) := by
          simp [selectorScatterAddWord, effects, effect, hc10, hreq, hm12, hbr]
        have e3 : effects (selectorScatterAddWord.take 3) mem 11 = mem 11 := by
          simp [selectorScatterAddWord, effects, effect]
        interval_cases k <;> simp [selectorScatterAddWord] at hij <;> obtain ⟨rfl,rfl⟩ := hij
        · simp only [List.take, effects_nil, hc10]; exact hS1
        · rw [e2, BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]; exact hS3
        · rw [e3, hc11]; exact hS2
    have hadr : (BitVec.ofInt w (base+request j)).toInt = base+request j :=
      BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)
    have hframe : ∀ z : ℤ, z ≠ 16 → z ≠ 17 → z ≠ 18 → z ≠ base+request j →
        effects selectorScatterAddWord mem z = mem z := by
      intro z h16 h17 h18 hz
      simp [selectorScatterAddWord, effects, effect, Function.update_apply, hc10, hreq, hm12,
        hbr, hadr, h16, h17, h18, hz]
    generalize effects selectorScatterAddWord mem = mem2 at R2 hframe
    have hb46 : (46 : ℤ) ≤ base+request j := hl
    have f10 : mem2 10 = mem 10 := hframe 10 (by decide) (by decide) (by decide) (by omega)
    have f11 : mem2 11 = mem 11 := hframe 11 (by decide) (by decide) (by decide) (by omega)
    have f12 : mem2 12 = mem 12 := hframe 12 (by decide) (by decide) (by decide) (by omega)
    have f14 : mem2 14 = mem 14 := hframe 14 (by decide) (by decide) (by decide) (by omega)
    have f15 : mem2 15 = mem 15 := hframe 15 (by decide) (by decide) (by decide) (by omega)
    have f19 : mem2 19 = mem 19 := hframe 19 (by decide) (by decide) (by decide) (by omega)
    have fk (k : ℕ) (hk : k < count) : mem2 (ids+k) = mem (ids+k) :=
      hframe _ (by omega) (by omega) (by omega) (by
        have := (hapart j hj).1
        omega)
    have R3 : RunLoads P S 3 ⟨pc+8,mem2⟩
        ⟨pc+8+3,effects [.add 10 10 19, .add 11 11 19, .add 14 14 19] mem2⟩ := by
      have := runLoads_straight_noLoad (P := P) (S := S)
        [.add 10 10 19, .add 11 11 19, .add 14 14 19] (pc+8) mem2 hA (by simp [Straight])
        (by simp)
      exact this
    generalize hnext : effects [.add 10 10 19, .add 11 11 19, .add 14 14 19] mem2 = next at R3
    have hn10 : next 10 = mem2 10 + mem2 19 := by
      rw [← hnext]; simp [effects, effect, Function.update_apply]
    have hn11 : next 11 = mem2 11 + mem2 19 := by
      rw [← hnext]; simp [effects, effect, Function.update_apply]
    have hn14 : next 14 = mem2 14 + mem2 19 := by
      rw [← hnext]; simp [effects, effect, Function.update_apply]
    have hnf (z : ℤ) (h10 : z ≠ 10) (h11 : z ≠ 11) (h14 : z ≠ 14) : next z = mem2 z := by
      rw [← hnext]; simp [effects, effect, Function.update_apply, h10, h11, h14]
    have hn15 : (next 15).toInt < 0 := by
      rw [hnf 15 (by decide) (by decide) (by decide), f15, hm15]; exact h15
    have R4 : RunLoads P S 1 ⟨pc+8+3,next⟩ ⟨pc,next⟩ := by
      refine RunLoads.single (c := ⟨pc+8+3,next⟩) (d := ⟨pc,next⟩) ?_ ?_
      · rw [show pc+8+3 = pc+11 by omega, step_bltz' hB]; simp [hn15]
      · intro i j' h; simp only [show pc+8+3 = pc+11 by omega] at h; rw [hB] at h; cases h
    refine ⟨next,?_,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
      · rw [hn10, f10, f19, hm10, hm19, ← BitVec.ofInt_add]; push_cast; congr 1; ring
      · rw [hn11, f11, f19, hm11, hm19, ← BitVec.ofInt_add]; push_cast; congr 1; ring
      · rw [hnf 12 (by decide) (by decide) (by decide), f12, hm12]
      · rw [hn14, f14, f19, hm14, hm19, ← BitVec.ofInt_add]; push_cast; congr 1; ring
      · rw [hnf 15 (by decide) (by decide) (by decide), f15, hm15]
      · rw [hnf 19 (by decide) (by decide) (by decide), f19, hm19]
      · intro k hk
        rw [hnf _ (by omega) (by omega) (by omega), fk k hk, hmrow k hk]
    · have := (R1.trans R2 |>.trans R3 |>.trans R4)
      exact this
  · intro mem hm
    obtain ⟨hm10,hm11,hm12,hm14,hm15,hm19,hmrow⟩ := hm
    have hcnt : (mem 14).toInt = 0 := by
      rw [hm14]; simp
    refine ⟨⟨pc+12,mem⟩,?_⟩
    have R1 : RunLoads P S 1 ⟨pc,mem⟩ ⟨pc+1,mem⟩ := by
      refine RunLoads.single (c := ⟨pc,mem⟩) (d := ⟨pc+1,mem⟩) ?_ ?_
      · rw [step_bltz' h0]; simp [hcnt]
      · intro i j' h; simp only at h; rw [h0] at h; cases h
    have R2 : RunLoads P S 1 ⟨pc+1,mem⟩ ⟨pc+12,mem⟩ := by
      refine RunLoads.single (c := ⟨pc+1,mem⟩) (d := ⟨pc+12,mem⟩) ?_ ?_
      · rw [step_bltz' h1, if_pos (by rw [hm15]; exact h15)]
      · intro i j' h; simp only at h; rw [h1] at h; cases h
    exact R1.trans R2

theorem frontierH2_C2L_scatter_proof : H2C2LScatter := by
  intro w before after count m desc ids values base request value hw hcount hids hvalues hiEnd
    hvEnd hrow hval haddr hapart hdesc hend h64 hmail h0 h1 h2 h3 h4 h5
  set e := before.length with he
  set P := before ++ selectorMailboxScatter e ++ after with hP
  have hpow : (0 : ℤ) < 2^(w-1) := by positivity
  let S : Set ℤ := h2Low ∪ h2ScatterRegion desc ids values base count request
  have hSlow : h2Low ⊆ S := Set.subset_union_left
  have hc : CodeAt P e (selectorScatterMailbox ++ (selectorScatterLoadDescriptor ++
      selectorScatterAddLoop (e+21))) := by
    have hmid := codeAt_mid before (selectorMailboxScatter e) after
    have hE : selectorMailboxScatter e = selectorScatterMailbox ++ (selectorScatterLoadDescriptor ++
        selectorScatterAddLoop (e+21)) := by
      simp only [selectorMailboxScatter, selectorLoadAndScatter, Nat.add_assoc]
    rw [hE] at hmid
    exact hmid
  have hcM : CodeAt P e selectorScatterMailbox := hc.left
  have hcD : CodeAt P (e+9) selectorScatterLoadDescriptor := by
    simpa using hc.right.left
  have hcL : CodeAt P (e+21) (selectorScatterAddLoop (e+21)) := by
    have := hc.right.right
    simpa [selectorScatterLoadDescriptor, selectorStackPopWords, selectorScatterLoadRegisters,
      selectorStackPop, Nat.add_assoc] using this
  -- stage 1: the mailbox
  obtain ⟨mid,hs1,hptr,hone,hframe1⟩ := steps_of_segment (before := before)
    (seg := selectorScatterMailbox) (F := 9) (m := m)
    (Q := fun next => next 20 = BitVec.ofInt w (desc+6) ∧ next 1 = 1 ∧
      ∀ z : ℤ, z ≠ 20 → z ≠ 1 → next z = m z) (fun after' t => by
      obtain ⟨next,he',h1',h2',h3'⟩ :=
        selectorScatterMailbox_continue before after' t m (desc+6) hw h64 hmail
      exact ⟨next,he',h1',h2',h3'⟩)
  have hE : ∀ A : List EndStatement.Instr, ∀ B : List EndStatement.Instr,
      A = before ++ selectorScatterMailbox → B = selectorScatterLoadDescriptor ++
        selectorScatterAddLoop (e+21) ++ after → A ++ B = P := by
    intro A B hA hB
    subst hA hB
    simp [hP, selectorMailboxScatter, selectorLoadAndScatter, List.append_assoc, Nat.add_assoc]
  have hs1' : Steps P 9 ⟨e,m⟩ ⟨e+9,mid⟩ := by
    have := steps_append (selectorScatterLoadDescriptor ++ selectorScatterAddLoop (e+21) ++ after) hs1
    rw [hE _ _ rfl rfl] at this
    exact this
  have hmem1 (z : ℤ) (hz : z < 0 ∨ 46 ≤ z) : mid z = m z :=
    hframe1 z (by omega) (by omega)
  have hlen1 : (before ++ selectorScatterMailbox).length = e+9 := by simp [he]
  -- stage 2: the descriptor pops
  obtain ⟨mid2,hs2,hQ2⟩ := steps_of_segment (before := before ++ selectorScatterMailbox)
    (seg := selectorScatterLoadDescriptor) (F := 12) (m := mid)
    (Q := fun next => next 10 = BitVec.ofInt w ids ∧ next 11 = BitVec.ofInt w values ∧
      next 12 = BitVec.ofInt w base ∧ next 14 = BitVec.ofInt w (-(count : ℤ)) ∧
      next 15 = BitVec.ofInt w (-1) ∧ next 19 = BitVec.ofInt w 1 ∧
      ∀ z : ℤ, (z < 0 ∨ 46 ≤ z) → next z = mid z) (fun after' t => by
      obtain ⟨next,he',hh⟩ := selectorScatterLoadDescriptor_continue (before ++ selectorScatterMailbox)
        after' mid desc ids values base count t hw hdesc hend hptr hone
        ((hmem1 _ (by omega)).trans h0) ((hmem1 _ (by omega)).trans h1)
        ((hmem1 _ (by omega)).trans h2) ((hmem1 _ (by omega)).trans h3)
        ((hmem1 _ (by omega)).trans h4) ((hmem1 _ (by omega)).trans h5)
      exact ⟨next,he',hh⟩)
  obtain ⟨m10,m11,m12,m14,m15,m19,hframe2⟩ := hQ2
  have hs2' : Steps P 12 ⟨e+9,mid⟩ ⟨e+9+12,mid2⟩ := by
    have := steps_append (selectorScatterAddLoop (e+21) ++ after) hs2
    rw [show (before ++ selectorScatterMailbox ++ selectorScatterLoadDescriptor) ++
      (selectorScatterAddLoop (e+21) ++ after) = P by
        rw [← hE (before ++ selectorScatterMailbox) _ rfl rfl]; simp] at this
    simpa [hlen1, show selectorScatterLoadDescriptor.length = 12 from rfl] using this
  have hmem2 (z : ℤ) (hz : z < 0 ∨ 46 ≤ z) : mid2 z = m z := (hframe2 z hz).trans (hmem1 z hz)
  -- loads
  have L1 : OracleWordLoadsIn P S 9 ⟨e,m⟩ :=
    (scatterMailbox_loads e m hw (by omega) hcM).mono hSlow
  have L2 : OracleWordLoadsIn P S 12 ⟨e+9,mid⟩ := by
    have := popWords_loads (P := P) (S := S) selectorScatterLoadRegisters (e+9) mid (desc+6) hcD hw
      (by simp [selectorScatterLoadRegisters]; omega) hend hptr hone
      (by intro r hr; simp [selectorScatterLoadRegisters] at hr; omega)
      (fun z h1' h2' => Or.inr (Or.inl (Or.inl (Or.inl (by
        simp [selectorScatterLoadRegisters] at h1'
        constructor <;> omega)))))
    simpa [selectorScatterLoadRegisters, selectorStackPopWords] using this
  have hjump : (mid2 15).toInt < 0 := by
    rw [m15, BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]
    decide
  have L3 : OracleWordLoadsIn P S (11*count+2) ⟨e+21,mid2⟩ := by
    refine scatterLoop_loads (e+21) hcL count mid2 ids values base request hw hcount hids hvalues
      hiEnd hvEnd (fun j hj => (hmem2 _ (by omega)).trans (hrow j hj)) haddr hapart
      m10 m11 m12 m14 hjump m19 ?_
    intro j hj
    obtain ⟨hl,hu⟩ := haddr j hj
    refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inl (Or.inl (Or.inr (by constructor <;> omega))))
    · exact Or.inr (Or.inl (Or.inr (by constructor <;> omega)))
    · exact Or.inr (Or.inr ⟨j,hj,rfl⟩)
  have hall := (L1.trans hs1' (L2.trans (hs2'.cast_pos (by omega)) L3))
  have hn : 9 + (12 + (11*count+2)) = 11*count+23 := by omega
  rw [hn] at hall
  exact hall

theorem frontierH2_C2L_scatter_done : stub_pi% @frontierH2_C2L_scatter.stmt :=
  frontierH2_C2L_scatter_proof

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit tiles: `l2et_outer0` and `l2et_count`

Exact cover of a good plan: a slot `e` decodes (no junk) to a request `ρ_e` and a start `s_e`
with `D[e.1].grp.start = s_e`. The bank cell `s_e·width+target(ρ_e)` determines `(ρ_e, s_e)`, hence
(by uniqueness of the cover) the slot. Every `(m/width, m%width)` with `m < outer·width` is hit
(every `t < width` is a ragged target, `l2wm_reqOf_self`). So the slots biject with
`Fin (outer·width)`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## outer0 -/

theorem l2et_outer0_done : stub_pi% @l2et_outer0.stmt := by
  intro x _ hp plan hP h0
  have hM : mid x hp = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ ((mid x hp : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
    have h2 : ((2*mid x hp : ℕ) : ℝ) ≤ (⌈(10107/1000 : ℝ)*((mid x hp : ℕ) : ℝ)⌉₊ : ℝ) := by
      calc ((2*mid x hp : ℕ) : ℝ) = 2*((mid x hp : ℕ) : ℝ) := by push_cast; ring
        _ ≤ (10107/1000 : ℝ)*((mid x hp : ℕ) : ℝ) := by nlinarith
        _ ≤ _ := Nat.le_ceil _
    have h3 : 2*mid x hp ≤ ⌈(10107/1000 : ℝ)*((mid x hp : ℕ) : ℝ)⌉₊ := by exact_mod_cast h2
    have h4 : outer x hp = ⌈(10107/1000 : ℝ)*((mid x hp : ℕ) : ℝ)⌉₊-mid x hp := rfl
    omega
  have hs : x.s = 0 := by
    have hc : Nat.clog 4 (x.s*x.p) = 0 := hM
    by_contra hs0
    have : 1 < x.s*x.p := by
      have : 1 ≤ x.s := Nat.one_le_iff_ne_zero.mpr hs0
      nlinarith
    have := (Nat.clog_pos (by norm_num : 1 < 4) this)
    omega
  have hLen : x.len = 0 := by
    change (x.n+x.s-1)/x.s*(x.n*x.n) = 0
    rw [hs]; simp
  have hJobs : l2Jobs x hp plan = 0 := by
    change slabWidth x hp*l2Copies x hp plan = 0
    simp [slabWidth,hLen]
  unfold l2Packed
  rw [hJobs]
  simp [selectorLowRaggedPrefix]

/-! ## count -/

/-- Every position below the ragged prefix is a target. -/
theorem l2et_target_surj (len : ℕ → ℕ) (J : ℕ) :
    ∀ m < selectorLowRaggedPrefix len J, ∃ j < J, ∃ side : Bool, ∃ d < len j,
      selectorLowRaggedTarget len j side d = m := by
  induction J with
  | zero => intro m hm; simp [selectorLowRaggedPrefix] at hm
  | succ J ih =>
    intro m hm
    rw [selectorLowRaggedPrefix_succ] at hm
    by_cases h1 : m < selectorLowRaggedPrefix len J
    · obtain ⟨j,hj,side,d,hd,he⟩ := ih m h1
      exact ⟨j,by omega,side,d,hd,he⟩
    · by_cases h2 : m < selectorLowRaggedPrefix len J+len J
      · exact ⟨J,by omega,false,m-selectorLowRaggedPrefix len J,by omega,by
          simp [selectorLowRaggedTarget]; omega⟩
      · exact ⟨J,by omega,true,m-selectorLowRaggedPrefix len J-len J,by omega,by
          simp [selectorLowRaggedTarget]; omega⟩

theorem l2et_target_lt {len : ℕ → ℕ} {J j : ℕ} (hj : j < J) (side : Bool) {d : ℕ} (hd : d < len j) :
    selectorLowRaggedTarget len j side d < selectorLowRaggedPrefix len J :=
  (selectorLowRaggedTarget_lt_end len j side hd).trans_le (selectorLowRaggedPrefix_mono len (by omega))

section Count

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
  {plan : Plan x hp} [NeZero (outer x hp)] {hW : l2Win x hp ≤ outer x hp}
  {D : List (L2WJob (mid x hp) (outer x hp))}

/-- The target of entry `a·|cols|+b` is that of the slot's request. -/
theorem l2et_tgt_slot (J : L2WJob (mid x hp) (outer x hp)) (a : Fin J.rows.length)
    (b : Fin J.cols.length) :
    l2etTgt x hp plan J (a.val*J.cols.length+b.val) =
      selectorLowRaggedTarget (l2Active x hp plan) (l2wReqOf x hp plan J.grp J.rows[a] J.cols[b]).1
        (l2wReqOf x hp plan J.grp J.rows[a] J.cols[b]).2.1 (l2wReqOf x hp plan J.grp J.rows[a] J.cols[b]).2.2 := by
  have hc : 0 < J.cols.length := Nat.zero_lt_of_lt b.2
  have h1 : (a.val*J.cols.length+b.val)/J.cols.length = a.val := by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ hc,Nat.div_eq_of_lt b.2,Nat.zero_add]
  have h2 : (a.val*J.cols.length+b.val)%J.cols.length = b.val := by
    rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt b.2]
  unfold l2etTgt
  simp only [h1,h2,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem a.2,List.getElem?_eq_getElem b.2,
    Option.getD_some]
  rfl

theorem l2et_divmod_eq {W a b t t' : ℕ} (ht : t < W) (ht' : t' < W) (h : a*W+t = b*W+t') : a = b := by
  rcases lt_trichotomy a b with hab | hab | hab
  · have : (a+1)*W ≤ b*W := Nat.mul_le_mul_right _ hab
    nlinarith
  · exact hab
  · have : (b+1)*W ≤ a*W := Nat.mul_le_mul_right _ hab
    nlinarith

theorem l2et_entry_split (n i : ℕ) : i = (i/n)*n+i%n := (Nat.div_add_mod' i n).symm

variable (hD : L2WPlanGood x hp hn source plan hW D)
include hD

/-- The request of a slot. -/
def l2etRho (e : L2WSlot x hp D) : L2Req x hp plan := Classical.choose (hD.2.1 e)

/-- The start of a slot. -/
def l2etS (e : L2WSlot x hp D) : Fin (outer x hp) := Classical.choose (Classical.choose_spec (hD.2.1 e))

theorem l2et_slot_spec (e : L2WSlot x hp D) :
    (l2etRho hD e).1 = l2wReqOf x hp plan D[e.1].grp D[e.1].rows[e.2.1] D[e.1].cols[e.2.2] ∧
    D[e.1].grp = l2wGroupOf x hp hn source plan hW (l2etRho hD e) (l2etS hD e) ∧
    D[e.1].rows[e.2.1] = (l2etRho hD e).pair ∧ D[e.1].cols[e.2.2] = (l2etRho hD e).col :=
  Classical.choose_spec (Classical.choose_spec (hD.2.1 e))

theorem l2et_slot_start (e : L2WSlot x hp D) : D[e.1].grp.start = (l2etS hD e).val := by
  rw [(l2et_slot_spec hD e).2.1]; rfl

/-- The bank code `start·width+target` of a slot. -/
def l2etCode (e : L2WSlot x hp D) : ℕ :=
  (l2etS hD e).val*l2Packed x hp plan+
    selectorLowRaggedTarget (l2Active x hp plan) (l2etRho hD e).1.1 (l2etRho hD e).1.2.1 (l2etRho hD e).1.2.2

theorem l2et_rho_tgt_lt (e : L2WSlot x hp D) :
    selectorLowRaggedTarget (l2Active x hp plan) (l2etRho hD e).1.1 (l2etRho hD e).1.2.1
      (l2etRho hD e).1.2.2 < l2Packed x hp plan :=
  l2et_target_lt (l2etRho hD e).2.1 _ (l2etRho hD e).2.2

theorem l2et_code_lt (e : L2WSlot x hp D) : l2etCode hD e < outer x hp*l2Packed x hp plan := by
  have h1 := l2et_rho_tgt_lt hD e
  have h2 := (l2etS hD e).2
  unfold l2etCode
  calc _ < (l2etS hD e).val*l2Packed x hp plan+l2Packed x hp plan := by omega
    _ = ((l2etS hD e).val+1)*l2Packed x hp plan := by ring
    _ ≤ outer x hp*l2Packed x hp plan := Nat.mul_le_mul_right _ h2

theorem l2et_code_inj {e e' : L2WSlot x hp D} (h : l2etCode hD e = l2etCode hD e') : e = e' := by
  have h1 := l2et_rho_tgt_lt hD e
  have h1' := l2et_rho_tgt_lt hD e'
  unfold l2etCode at h
  have hs : (l2etS hD e).val = (l2etS hD e').val := by
    exact l2et_divmod_eq h1 h1' h
  have ht : selectorLowRaggedTarget (l2Active x hp plan) (l2etRho hD e).1.1 (l2etRho hD e).1.2.1
      (l2etRho hD e).1.2.2 = selectorLowRaggedTarget (l2Active x hp plan) (l2etRho hD e').1.1
      (l2etRho hD e').1.2.1 (l2etRho hD e').1.2.2 := by
    rw [hs] at h; omega
  obtain ⟨hj,hside,hd⟩ := selectorLowRaggedTarget_inj _ (l2etRho hD e).2.2 (l2etRho hD e').2.2 ht
  have hρ : l2etRho hD e = l2etRho hD e' := Subtype.ext (Prod.ext hj (Prod.ext hside hd))
  have hS : l2etS hD e = l2etS hD e' := Fin.ext hs
  obtain ⟨-,g,r,c⟩ := l2et_slot_spec hD e
  obtain ⟨-,g',r',c'⟩ := l2et_slot_spec hD e'
  rw [hρ,hS] at g
  rw [hρ] at r c
  exact (hD.1 (l2etRho hD e') (l2etS hD e')).unique ⟨g,r,c⟩ ⟨g',r',c'⟩

theorem l2et_code_surj (m : ℕ) (hm : m < outer x hp*l2Packed x hp plan) :
    ∃ e : L2WSlot x hp D, l2etCode hD e = m := by
  have hW0 : 0 < l2Packed x hp plan := by
    rcases Nat.eq_zero_or_pos (l2Packed x hp plan) with h | h
    · rw [h] at hm; simp at hm
    · exact h
  have hs : m/l2Packed x hp plan < outer x hp := by
    rw [Nat.div_lt_iff_lt_mul hW0]; exact hm
  obtain ⟨j,hj,side,d,hd,ht⟩ := l2et_target_surj (l2Active x hp plan) (l2Jobs x hp plan)
    (m%l2Packed x hp plan) (Nat.mod_lt _ hW0)
  let ρ : L2Req x hp plan := ⟨(j,side,d),hj,hd⟩
  let s : Fin (outer x hp) := ⟨m/l2Packed x hp plan,hs⟩
  obtain ⟨e,⟨g,r,c⟩,-⟩ := hD.1 ρ s
  refine ⟨e,?_⟩
  obtain ⟨q,g',-,-⟩ := l2et_slot_spec hD e
  have hq : (l2etRho hD e).1 = ρ.1 := by
    rw [q,g,r,c]; exact l2wm_reqOf_self hW ρ s
  have hS : (l2etS hD e).val = s.val := by
    rw [← l2et_slot_start hD e,g]; rfl
  unfold l2etCode
  rw [hS,hq]
  change m/l2Packed x hp plan*l2Packed x hp plan+selectorLowRaggedTarget _ j side d = m
  rw [ht]
  exact Nat.div_add_mod' m _

end Count

theorem l2et_sum_fin {α : Type*} (D : List α) (f : α → ℕ) :
    (D.map f).sum = ∑ j : Fin D.length, f D[j] := by
  rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]
  rfl

/-- The slot of entry `i` of job `j`. -/
def l2etSlotOf {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : List (L2WJob (mid x hp) (outer x hp))}
    (j : Fin D.length) (i : ℕ) (hi : i < l2weCnt D[j]) : L2WSlot x hp D :=
  ⟨j,⟨i/D[j].cols.length,by
      unfold l2weCnt at hi
      have hc : 0 < D[j].cols.length := Nat.pos_of_ne_zero (by rintro h; rw [h] at hi; simp at hi)
      exact (Nat.div_lt_iff_lt_mul hc).mpr hi⟩,
    ⟨i%D[j].cols.length,Nat.mod_lt _ (Nat.pos_of_ne_zero (by
      unfold l2weCnt at hi; rintro h; rw [h] at hi; simp at hi))⟩⟩

theorem l2et_count_done : stub_pi% @l2et_count.stmt := by
  intro x _ hp hn source plan _ hW D hD
  have hTgtE (j : Fin D.length) (i : ℕ) (hi : i < l2weCnt D[j]) :
      D[j].grp.start*l2Packed x hp plan+l2etTgt x hp plan D[j] i = l2etCode hD (l2etSlotOf j i hi) := by
    have hs := l2et_slot_start hD (l2etSlotOf j i hi)
    have hq := (l2et_slot_spec hD (l2etSlotOf j i hi)).1
    have ht := l2et_tgt_slot (plan := plan) D[j] (l2etSlotOf j i hi).2.1 (l2etSlotOf j i hi).2.2
    have hi' : (l2etSlotOf j i hi).2.1.val*D[j].cols.length+(l2etSlotOf j i hi).2.2.val = i :=
      (l2et_entry_split D[j].cols.length i).symm
    rw [hi'] at ht
    change D[j].grp.start = _ at hs
    unfold l2etCode
    change D[j].grp.start*_+_ = _
    rw [hs,ht]
    change _ = _+selectorLowRaggedTarget _ (l2etRho hD (l2etSlotOf j i hi)).1.1 _ _
    rw [hq]
    rfl
  refine ⟨?_,?_,?_,?_⟩
  · -- the count
    let f : L2WSlot x hp D → Fin (outer x hp*l2Packed x hp plan) := fun e => ⟨l2etCode hD e,l2et_code_lt hD e⟩
    have hbij : Function.Bijective f :=
      ⟨fun e e' h => l2et_code_inj hD (congrArg Fin.val h),
        fun m => by obtain ⟨e,he⟩ := l2et_code_surj hD m.val m.2; exact ⟨e,Fin.ext he⟩⟩
    have hcard := Fintype.card_of_bijective hbij
    rw [Fintype.card_fin] at hcard
    rw [← hcard,l2et_sum_fin]
    simp only [L2WSlot,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin,l2weCnt]
  · intro j
    obtain ⟨-,hr,-,hc,-⟩ := hD.2.2.1 j
    let e : L2WSlot x hp D := ⟨j,⟨0,hr⟩,⟨0,hc⟩⟩
    rw [l2et_slot_start hD e]
    exact (l2etS hD e).2
  · intro j i hi
    have h := hTgtE j i hi
    have h1 := l2et_code_lt hD (l2etSlotOf j i hi)
    have h2 := l2et_rho_tgt_lt hD (l2etSlotOf j i hi)
    unfold l2etCode at h h1
    have hs := l2et_slot_start hD (l2etSlotOf j i hi)
    change D[j].grp.start = _ at hs
    rw [hs] at h
    omega
  · intro j j' i hi i' hi' h
    rw [hTgtE j i hi,hTgtE j' i' hi'] at h
    have he := l2et_code_inj hD h
    have h1 := congrArg (fun e : L2WSlot x hp D => e.1) he
    simp only [l2etSlotOf] at h1
    subst h1
    have h2 := congrArg (fun e : L2WSlot x hp D => e.2.1.val) he
    have h3 := congrArg (fun e : L2WSlot x hp D => e.2.2.val) he
    simp only [l2etSlotOf] at h2 h3
    refine ⟨rfl,?_⟩
    calc i = i/D[j].cols.length*D[j].cols.length+i%D[j].cols.length := l2et_entry_split _ _
      _ = i'/D[j].cols.length*D[j].cols.length+i'%D[j].cols.length := by rw [h2,h3]
      _ = i' := (l2et_entry_split _ _).symm

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit tiles: `l2et_words` and `l2et_realize`

The placed jobs carry their fields explicitly, so the spec words and the request words are `rfl`.
The offset word is the trace address of the output entry: its base-`R·C` digits are
`(a_s·C+b_s)` with `a_s`, `b_s` the digits of `a = t/|cols|`, `b = t%|cols|`
(`l2et_digit`: truncating below `R^d` does not change the low digits).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open scoped Matrix

noncomputable section

theorem l2etTiles_jobs {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {plan : Plan x hp}
    {w width : ℕ} {D : List (L2WJob (mid x hp) (outer x hp))} {Aof Bof : ℕ → ℕ → ℕ → ℤ}
    {junk : SelectorTileScheduledJob w} {spec : ℕ} (j : Fin D.length)
    (h : l2etOk x hp plan w width D j D[j] (Aof j) (Bof j)) :
    (l2etTiles x hp plan w width D Aof Bof junk spec).jobs j = l2etJob h := by
  simp only [l2etTiles]
  rw [dif_pos j.2]
  exact dif_pos h

/-- Truncation below `R^d` keeps the digits below `d`. -/
theorem l2et_digit (a R d s : ℕ) (hs : s < d) : a%R^d/R^s%R = a/R^s%R := by
  obtain ⟨e,rfl⟩ : ∃ e, d = s+1+e := ⟨d-s-1,by omega⟩
  have hp : R^(s+1+e) = R^s*(R*R^e) := by ring
  rw [hp,Nat.mod_mul_right_div_self,Nat.mod_mul_right_mod]

theorem l2et_src_eq (st d nc t : ℕ) :
    l2etSrc st d nc t = (l2weArena st d).outputWork+
      selectorTraceOffset (l2wAction.rows*l2wAction.cols) l2wAction.rank d+
      l2weIdx l2wAction.rows l2wAction.cols d (t/nc) (t%nc) := by
  unfold l2etSrc selectorTraceAddress l2weIdx
  congr 1
  rw [finFunctionFinEquiv_apply,← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [finProdFinEquiv_apply_val]
  unfold l2etRow l2etCol
  rw [finFunctionFinEquiv_symm_apply_val,finFunctionFinEquiv_symm_apply_val]
  simp only
  rw [l2et_digit _ _ _ _ s.2,l2et_digit _ _ _ _ s.2]
  ring

/-- (words) -/
theorem l2et_words_done : stub_pi% @l2et_words.stmt := by
  intro x _ hp plan w D Aof Bof junk spec hOk T j
  have hJ : T.jobs j = l2etJob (hOk j) := l2etTiles_jobs j (hOk j)
  refine ⟨?_,fun i hi => ⟨?_,?_⟩⟩
  · rw [hJ]; rfl
  · rw [hJ]; rfl
  · rw [hJ]
    change ((l2etSrc _ _ _ i : ℕ) : ℤ) = _
    rw [l2et_src_eq]
    rfl

/-- (realize) -/
theorem l2et_realize_done : stub_pi% @l2et_realize.stmt := by
  intro x _ hp hn source plan _ hW D hD junk spec hOk T
  refine ⟨rfl,fun j => ?_⟩
  have hJ : T.jobs j = l2etJob (hOk j) := l2etTiles_jobs j (hOk j)
  obtain ⟨-,-,hR,-,hC⟩ := hD.2.2.1 j
  rw [hJ]
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun a b ha hb => ⟨?_,?_,?_⟩,fun u c => ?_,fun c v => ?_⟩
  · change (finFunctionFinEquiv (finFunctionFinEquiv.symm _)).val = a
    refine (congrArg Fin.val (finFunctionFinEquiv.apply_symm_apply _)).trans ?_
    change (a*D[j].cols.length+b)/D[j].cols.length%l2wAction.rows^D[j].depth = a
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ (by omega),Nat.div_eq_of_lt hb,Nat.zero_add,
      Nat.mod_eq_of_lt (by omega)]
  · change (finFunctionFinEquiv (finFunctionFinEquiv.symm _)).val = b
    refine (congrArg Fin.val (finFunctionFinEquiv.apply_symm_apply _)).trans ?_
    change (a*D[j].cols.length+b)%D[j].cols.length%l2wAction.cols^D[j].depth = b
    rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hb,Nat.mod_eq_of_lt (by omega)]
  · change (l2weStage D : ℤ)+(l2etTgt x hp plan D[j] (a*D[j].cols.length+b) : ℤ) = _
    rw [l2et_tgt_slot (plan := plan) D[j] ⟨a,ha⟩ ⟨b,hb⟩]
    rfl
  · change l2etA x hp hn source plan hW D j _ _ = _
    unfold l2etA
    rw [dif_pos j.2]
    rfl
  · change l2etB x hp hn source plan hW D j _ _ = _
    unfold l2etB
    rw [dif_pos j.2]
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
# L2 writer, B2: the allocation part `L2WBAlloc`

Library `[l2wbAllocBody (base+1) c, fillBody]` with `c = l2wAction.inner*l2wAction.cols`; the run
is `l2wbAlloc_iends`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The panel base `inner·cols`. -/
def l2wbC : ℕ := l2wAction.inner*l2wAction.cols

theorem l2wbC_ge : 2 ≤ l2wbC := by
  obtain ⟨t,ht,-,hi,hc,-⟩ := l2wAction_spec
  unfold l2wbC
  rw [hi,hc,← mul_pow]
  calc 2 ≤ 2^10*2^110 := by norm_num
    _ = (2^10*2^110)^1 := (pow_one _).symm
    _ ≤ (2^10*2^110)^t := Nat.pow_le_pow_right (by norm_num) ht

theorem l2wbPtr_eq {M k : ℕ} (D : List (L2WJob M k)) (bt j : ℕ) :
    l2wbPtr D bt j = l2wbAPtr l2wbC (D.map L2WJob.depth) bt j := by
  have e : (l2wbSize : L2WJob M k → ℕ) = fun J => l2wbC^J.depth := funext fun _ => rfl
  simp [l2wbPtr,l2wbAPtr,List.map_take,e,Function.comp_def]

theorem l2wbEnd_eq {M k : ℕ} (D : List (L2WJob M k)) (bt : ℕ) :
    l2wbEnd D bt = l2wbAPtr l2wbC (D.map L2WJob.depth) bt (D.map L2WJob.depth).length := by
  have e : (l2wbSize : L2WJob M k → ℕ) = fun J => l2wbC^J.depth := funext fun _ => rfl
  simp [l2wbEnd,l2wbAPtr,e,Function.comp_def]
  rw [List.take_of_length_le (by simp)]

theorem l2wb_alloc_time_le {M k : ℕ} (D : List (L2WJob M k)) :
    l2wbAllocTime l2wbC (D.map L2WJob.depth) ≤ 103*((D.map l2wPanelWork).sum+1) := by
  have key : ((D.map L2WJob.depth).map fun t => 48+12*t+13*l2wbC^t).sum ≤
      73*(D.map l2wPanelWork).sum := by
    induction D with
    | nil => simp
    | cons J D ih =>
      simp only [List.map_cons,List.sum_cons] at ih ⊢
      have h1 : J.depth < l2wbC^J.depth := Nat.lt_pow_self (by have := l2wbC_ge; omega)
      have h2 : l2wbC^J.depth ≤ l2wPanelWork J := by
        unfold l2wPanelWork l2wbC; omega
      omega
  unfold l2wbAllocTime
  omega

/-- The library. -/
def l2wbAllocLib (base : ℕ) : Program := [l2wbAllocBody (base+1) l2wbC, fillBody]

set_option maxHeartbeats 4000000 in
theorem frontierL2WB_alloc_done : Nonempty L2WBAlloc := by
  refine ⟨{ lib := l2wbAllocLib, entry := 0, C := 103, depth := 1, word := l2wbC+8, spec := ?_ }⟩
  intro base P hInst lim d M k D mem live lay B r fr bt hPlan hfb hdep hsp hsw hw
  have hb0 : P[base+0]? = some (l2wbAllocBody (base+1) l2wbC) := by
    rw [hInst 0 (by simp [l2wbAllocLib])]; simp [l2wbAllocLib]
  have hb1 : P[base+1]? = some fillBody := by
    rw [hInst 1 (by simp [l2wbAllocLib])]; simp [l2wbAllocLib]
  obtain ⟨tab,hSeg,hSpR,hrt,htf,hSpT,hJ⟩ := hPlan
  have hm1 : mem (r+1) = (tab : ℤ) := by simpa using hSeg 1 (by simp)
  have hm2 : mem (r+2) = ((D.map L2WJob.depth).length : ℤ) := by
    simpa using hSeg 2 (by simp)
  have hl1 : ((r+1 : ℕ) : ℤ) ∈ live := by
    have := hSpR 1 (by norm_num) (by norm_num); push_cast; exact this
  have hl2 : ((r+2 : ℕ) : ℤ) ∈ live := by
    have := hSpR 2 (by norm_num) (by norm_num); push_cast; exact this
  have hds : ∀ j (h : j < (D.map L2WJob.depth).length),
      mem (tab+8*j+4) = ((D.map L2WJob.depth)[j] : ℤ) ∧ ((tab+8*j+4 : ℕ) : ℤ) ∈ live := by
    intro j h
    rw [List.length_map] at h
    obtain ⟨rp,cp,gp,hS,-⟩ := hJ ⟨j,h⟩
    refine ⟨?_,?_⟩
    · have := hS 4 (by simp)
      simpa [Nat.add_assoc] using this
    · have := hSpT (8*j+4) (by omega) (by push_cast; omega)
      push_cast; simpa [add_assoc] using this
  have hc := l2wbC_ge
  have hcw : (l2wbC : ℤ) ≤ lim.word := by
    have : ((l2wbC+8 : ℕ) : ℤ) ≤ lim.word := hw
    push_cast at this; omega
  have h8 : (8 : ℤ) ≤ lim.word := by
    have : ((l2wbC+8 : ℕ) : ℤ) ≤ lim.word := hw
    push_cast at this; omega
  have hspace : bt+(D.map L2WJob.depth).length+((D.map L2WJob.depth).map (l2wbC^·)).sum ≤
      lim.space := by
    have := l2wbEnd_eq D bt
    unfold l2wbAPtr at this
    rw [List.take_length] at this
    omega
  have key := l2wbAlloc_iends (P := P) (d := d) (D.map L2WJob.depth) hb1 (by omega) hsw hc hcw h8
    hm1 hm2 hl1 hl2 hds (by omega) (by simp; omega) hspace
  refine IMeets.of_body hb0 (key.mono (l2wb_alloc_time_le D) ?_)
  rintro σ' live' ⟨h0,hL,hF,hT⟩
  refine ⟨by rw [h0,l2wbEnd_eq],hL,⟨?_,fun j => ?_⟩,fun j i hi => ?_,fun z hz => ?_⟩
  · intro i h1 h2
    have := (hT i.toNat (by simp; omega)).2.1
    rw [show ((bt+i.toNat : ℕ) : ℤ) = (bt : ℤ)+i by omega] at this
    exact this
  · obtain ⟨t1,-,t3,-⟩ := hT j.val (by simp)
    refine ⟨by rw [t1,l2wbPtr_eq],?_⟩
    rw [l2wbPtr_eq]
    simpa [l2wbSize,l2wbC] using t3
  · obtain ⟨-,-,-,t4⟩ := hT j.val (by simp)
    rw [l2wbPtr_eq]
    exact t4 i (by simpa [l2wbSize,l2wbC] using hi)
  · refine hF z ?_
    rw [← l2wbEnd_eq]
    exact hz

end

end Frontier
end APSPResearch

end
