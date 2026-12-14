import Submission.M118
import Submission.M30
import Submission.M31
import Submission.M4
import Submission.M6
import Submission.M70
import Submission.M72
import Submission.M78
import Submission.M83

set_option autoImplicit true
set_option maxHeartbeats 800000

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Tools for the C2L phases: load coverage of straight-line code

* `OracleWordLoadsIn.straight`: a straight-line block covers its loads if each load's pointer,
  evaluated in `effects (l.take k) m`, lies in the region (the "load table" of the block).
* `OracleWordLoadsIn.one`: a single non-load step.
* `OracleWordLoadsIn.relayRegs`: the `[load r 77, add 77 77 80]` row-relay pattern.
-/

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

theorem OracleWordLoadsIn.zero {w : ℕ} {P : List EndStatement.Instr} {S : Set ℤ} (c : Cfg w) :
    OracleWordLoadsIn P S 0 c :=
  fun _ _ hk => absurd hk (Nat.not_lt_zero _)

/-- One step whose instruction is not a load (or whose load is covered). -/
theorem OracleWordLoadsIn.one {w : ℕ} {P : List EndStatement.Instr} {S : Set ℤ} {c : Cfg w}
    (h : ∀ i j, P.getD c.pc .reject = .load i j → (c.mem j).toInt ∈ S) :
    OracleWordLoadsIn P S 1 c := by
  intro k d hk hd
  obtain rfl : k = 0 := by omega
  obtain rfl := hd
  exact h

/-- A straight-line block: its loads, with pointers read in the memory reached so far. -/
theorem OracleWordLoadsIn.straight {w : ℕ} {P : List EndStatement.Instr} {S : Set ℤ}
    (l : List EndStatement.Instr) (pc : ℕ) (m : ℤ → BitVec w) (hcode : CodeAt P pc l)
    (hl : ∀ i ∈ l, Straight i)
    (h : ∀ k < l.length, ∀ i j, l[k]? = some (.load i j) → ((effects (l.take k) m) j).toInt ∈ S) :
    OracleWordLoadsIn P S l.length ⟨pc,m⟩ := by
  induction l generalizing pc m with
  | nil => exact OracleWordLoadsIn.zero _
  | cons ins l ih =>
    obtain ⟨hi,hl'⟩ := List.forall_mem_cons.1 hl
    have hFirst : OracleWordLoadsIn P S 1 ⟨pc,m⟩ := by
      refine OracleWordLoadsIn.one fun i j hij => ?_
      have hh := hcode.head
      simp only at hij
      rw [hij] at hh
      exact h 0 (by simp) i j (by simp [hh])
    have hStep : Steps P 1 ⟨pc,m⟩ ⟨pc+1,effect ins m⟩ := by
      simpa using steps_straight [ins] pc m (hcode.left (l₁ := [ins]) (l₂ := l)) (by simpa using hi)
    have hRest := ih (pc+1) (effect ins m) hcode.tail hl' (fun k hk i j hij => by
      have := h (k+1) (by simp; omega) i j (by simpa using hij)
      simpa using this)
    have := hFirst.trans hStep hRest
    simpa [Nat.add_comm] using this

/-- The row-relay pattern: each pair loads through the cursor in cell 77 and advances it. -/
theorem OracleWordLoadsIn.relayRegs {w : ℕ} {P : List EndStatement.Instr} (R : List ℤ)
    (hR : ∀ r ∈ R, r ≠ 77 ∧ r ≠ 80) (pc : ℕ) (m : ℤ → BitVec w) (p : ℤ)
    (hcode : CodeAt P pc (R.flatMap fun r => [.load r 77, .add 77 77 80]))
    (hw : 0 < w) (hp : 0 ≤ p) (htop : p+R.length < (2 : ℤ)^(w-1))
    (h77 : m 77 = BitVec.ofInt w p) (h80 : m 80 = 1) :
    OracleWordLoadsIn P (Set.Ico p (p+R.length))
      (R.flatMap fun r => [EndStatement.Instr.load r 77, .add 77 77 80]).length ⟨pc,m⟩ := by
  induction R generalizing pc m p with
  | nil => exact OracleWordLoadsIn.zero _
  | cons r rs ih =>
    obtain ⟨⟨hr77,hr80⟩,hrs⟩ := List.forall_mem_cons.1 hR
    have hcode' : CodeAt P pc ([.load r 77, .add 77 77 80] ++
        rs.flatMap fun r => [EndStatement.Instr.load r 77, .add 77 77 80]) := by
      simpa using hcode
    have hpos : (0 : ℤ) < 2^(w-1) := by positivity
    have hget : (m 77).toInt = p := by
      rw [h77,BitVec.toInt_ofInt_eq_self hw (by simp at htop; omega) (by simp at htop; omega)]
    have hPair : OracleWordLoadsIn P (Set.Ico p (p+(r::rs).length)) 2 ⟨pc,m⟩ := by
      have := OracleWordLoadsIn.straight (S := Set.Ico p (p+(r::rs).length))
        [.load r 77, .add 77 77 80] pc m hcode'.left
        (by simp [Straight]) (fun k hk i j hij => by
          have hk' : k = 0 ∨ k = 1 := by simp at hk; omega
          rcases hk' with rfl | rfl
          · simp at hij
            obtain ⟨-,rfl⟩ := hij
            simp only [List.take_zero,effects_nil,hget]
            simp
          · simp at hij)
      simpa using this
    set m' := effects [EndStatement.Instr.load r 77, .add 77 77 80] m with hm'
    have hSteps : Steps P 2 ⟨pc,m⟩ ⟨pc+2,m'⟩ :=
      steps_straight [.load r 77, .add 77 77 80] pc m hcode'.left (by simp [Straight])
    have h77' : m' 77 = BitVec.ofInt w (p+1) := by
      simp [hm',effects,effect,hr77.symm,h77,hr80.symm,h80,BitVec.ofInt_add]
    have h80' : m' 80 = 1 := by
      simp [hm',effects,effect,Function.update_apply,hr80.symm,h80]
    have hRest := ih hrs (pc+2) m' (p+1) (by simpa using hcode'.right) (by omega)
      (by simp at htop ⊢; omega) h77' h80'
    have hAll := hPair.trans hSteps (hRest.mono (by
      intro z hz
      simp only [Set.mem_Ico,List.length_cons,Nat.cast_add,Nat.cast_one] at hz ⊢
      omega))
    have hLen : (List.flatMap (fun r => [EndStatement.Instr.load r 77, .add 77 77 80]) (r::rs)).length =
        2+(List.flatMap (fun r => [EndStatement.Instr.load r 77, .add 77 77 80]) rs).length := by
      simp; omega
    rw [hLen]
    exact hAll

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

theorem relay_explicit : selectorTileDispatchRelay =
    [.one 1, .load 46 20, .add 2 1 1, .add 3 2 1, .add 3 3 3, .add 2 2 2, .add 2 2 2, .add 2 2 2,
     .sub 2 2 1, .add 20 20 2, .load 47 20, .add 20 20 2, .add 20 20 3, .load 48 20,
     .sub 20 20 1, .load 54 20, .sub 20 20 1, .load 53 20, .sub 20 20 1, .load 52 20,
     .sub 20 20 1, .load 51 20, .sub 20 20 1, .load 50 20, .sub 20 20 1, .load 49 20] := rfl

theorem relay_straight : ∀ i ∈ selectorTileDispatchRelay, Straight i := by
  rw [relay_explicit]
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial

theorem frontierH2_C2L_relay_done : stub_pi% @APSPResearch.Frontier.frontierH2_C2L_relay.stmt := by
  intro w before after m p hw hp hend hptr
  have hcode : CodeAt (before ++ selectorTileDispatchRelay ++ after) before.length
      selectorTileDispatchRelay := by
    refine ⟨after, ?_⟩
    simp
  have hone : (1#w) = BitVec.ofInt w 1 := by simp
  have h15 : (1#w + 1#w + (1#w + 1#w) + (1#w + 1#w + (1#w + 1#w)) +
      (1#w + 1#w + (1#w + 1#w) + (1#w + 1#w + (1#w + 1#w))) - 1#w) = BitVec.ofInt w 15 := by
    rw [hone]
    simp only [BitVec.sub_eq_add_neg,← BitVec.ofInt_neg,← BitVec.ofInt_add]
    rfl
  have h6 : (1#w + 1#w + 1#w + (1#w + 1#w + 1#w)) = BitVec.ofInt w 6 := by
    rw [hone]
    simp only [← BitVec.ofInt_add]
    rfl
  have hdec (q : ℤ) (h1 : p ≤ q) (h2 : q ≤ p+36) : (BitVec.ofInt w q).toInt = q :=
    BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)
  have key := OracleWordLoadsIn.straight (S := h2Low ∪ Set.Icc p (p+36))
    selectorTileDispatchRelay before.length m hcode relay_straight (by
      intro k hk i j hij
      have fin (k : ℕ) (c : ℤ) (hc0 : 0 ≤ c) (hc : c ≤ 36)
          (e : effects (List.take k selectorTileDispatchRelay) m 20 = BitVec.ofInt w (p+c)) :
          (effects (List.take k selectorTileDispatchRelay) m 20).toInt ∈ h2Low ∪ Set.Icc p (p+36) := by
        rw [e, hdec _ (by omega) (by omega)]
        right; constructor <;> omega
      have hk' : k < 26 := by simpa using hk
      rw [relay_explicit] at hij
      interval_cases k <;> simp at hij <;> obtain ⟨-, rfl⟩ := hij
      · refine fin _ 0 (by omega) (by omega) ?_
        simp [relay_explicit, effects, effect, Function.update_apply, hptr]
        try simp only [h15, h6]
        try simp only [hone, BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add]
        try (congr 1; omega)
      · refine fin _ 15 (by omega) (by omega) ?_
        simp [relay_explicit, effects, effect, Function.update_apply, hptr]
        try simp only [h15, h6]
        try simp only [hone, BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add]
        try (congr 1; omega)
      · refine fin _ 36 (by omega) (by omega) ?_
        simp [relay_explicit, effects, effect, Function.update_apply, hptr]
        try simp only [h15, h6]
        try simp only [hone, BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add]
        try (congr 1; omega)
      · refine fin _ 35 (by omega) (by omega) ?_
        simp [relay_explicit, effects, effect, Function.update_apply, hptr]
        try simp only [h15, h6]
        try simp only [hone, BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add]
        try (congr 1; omega)
      · refine fin _ 34 (by omega) (by omega) ?_
        simp [relay_explicit, effects, effect, Function.update_apply, hptr]
        try simp only [h15, h6]
        try simp only [hone, BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add]
        try (congr 1; omega)
      · refine fin _ 33 (by omega) (by omega) ?_
        simp [relay_explicit, effects, effect, Function.update_apply, hptr]
        try simp only [h15, h6]
        try simp only [hone, BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add]
        try (congr 1; omega)
      · refine fin _ 32 (by omega) (by omega) ?_
        simp [relay_explicit, effects, effect, Function.update_apply, hptr]
        try simp only [h15, h6]
        try simp only [hone, BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add]
        try (congr 1; omega)
      · refine fin _ 31 (by omega) (by omega) ?_
        simp [relay_explicit, effects, effect, Function.update_apply, hptr]
        try simp only [h15, h6]
        try simp only [hone, BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add]
        try (congr 1; omega)
      · refine fin _ 30 (by omega) (by omega) ?_
        simp [relay_explicit, effects, effect, Function.update_apply, hptr]
        try simp only [h15, h6]
        try simp only [hone, BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add]
        try (congr 1; omega))
  simpa using key


end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Load-coverage tools for the C2L leaf phases

`RunLoads P S n c d`: an exact run of `n` steps from `c` to `d` in which every executed load
reads a cell of `S`. Straight-line blocks and single steps compose with `RunLoads.trans`.
-/

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam


theorem step_bltz' {w : ℕ} {P : List EndStatement.Instr} {pc : ℕ} {m : ℤ → BitVec w}
    {i : ℤ} {l : ℕ} (h : P.getD pc .reject = .bltz i l) :
    step P ⟨pc,m⟩ = .inl ⟨if (m i).toInt < 0 then l else pc+1,m⟩ := by
  simp only [step,List.getD_eq_getElem?_getD] at h ⊢
  rw [h]

/-- An exact run, every load of which reads a cell of `S`. -/
def RunLoads {w : ℕ} (P : List EndStatement.Instr) (S : Set ℤ) (n : ℕ) (c d : Cfg w) : Prop :=
  Steps P n c d ∧ OracleWordLoadsIn P S n c


theorem RunLoads.trans {w : ℕ} {P : List EndStatement.Instr} {S : Set ℤ} {n k : ℕ}
    {c d e : Cfg w} (h₁ : RunLoads P S n c d) (h₂ : RunLoads P S k d e) :
    RunLoads P S (n+k) c e :=
  ⟨h₁.1.trans h₂.1,h₁.2.trans h₁.1 h₂.2⟩

theorem RunLoads.single {w : ℕ} {P : List EndStatement.Instr} {S : Set ℤ} {c d : Cfg w}
    (hs : step P c = .inl d)
    (hl : ∀ i j, P.getD c.pc .reject = .load i j → (c.mem j).toInt ∈ S) :
    RunLoads P S 1 c d := by
  refine ⟨⟨d,hs,rfl⟩,?_⟩
  intro k d' hk hd i j hij
  obtain rfl : k = 0 := by omega
  obtain rfl : c = d' := hd
  exact hl i j hij


theorem RunLoads.cast_count {w : ℕ} {P : List EndStatement.Instr} {S : Set ℤ} {n n' : ℕ}
    {c d : Cfg w} (h : RunLoads P S n c d) (hn : n = n') : RunLoads P S n' c d := hn ▸ h


theorem codeAt_mid (before seg after : List EndStatement.Instr) :
    CodeAt (before ++ seg ++ after) before.length seg := by
  refine ⟨after,?_⟩
  simp [List.drop_append]

/-- A straight-line block: the run, and the loads it makes, in terms of the memory before each
load. -/
theorem runLoads_straight {w : ℕ} {P : List EndStatement.Instr} {S : Set ℤ}
    (l : List EndStatement.Instr) (pc : ℕ) (m : ℤ → BitVec w) (hcode : CodeAt P pc l)
    (hl : ∀ i ∈ l, Straight i)
    (hS : ∀ (k : ℕ) (hk : k < l.length) (i j : ℤ), l[k] = .load i j →
      ((effects (l.take k) m) j).toInt ∈ S) :
    RunLoads P S l.length ⟨pc,m⟩ ⟨pc+l.length,effects l m⟩ :=
  ⟨steps_straight l pc m hcode hl,
    OracleWordLoadsIn.straight l pc m hcode hl (fun k hk i j hij =>
      hS k hk i j (by simpa [List.getElem?_eq_getElem hk] using hij))⟩

/-- Loads of a straight-line block that contains none. -/
theorem runLoads_straight_noLoad {w : ℕ} {P : List EndStatement.Instr} {S : Set ℤ}
    (l : List EndStatement.Instr) (pc : ℕ) (m : ℤ → BitVec w) (hcode : CodeAt P pc l)
    (hl : ∀ i ∈ l, Straight i) (hn : ∀ i j, EndStatement.Instr.load i j ∉ l) :
    RunLoads P S l.length ⟨pc,m⟩ ⟨pc+l.length,effects l m⟩ :=
  runLoads_straight l pc m hcode hl (fun k hk i j h => absurd (h ▸ List.getElem_mem hk) (hn i j))

/-- Iterating a body that returns to its entry; two final exit tests that make no load. -/
theorem runLoads_iter {w : ℕ} {P : List EndStatement.Instr} {S : Set ℤ} (pc len count : ℕ)
    (inv : ℕ → (ℤ → BitVec w) → Prop)
    (hstep : ∀ j < count, ∀ mem, inv j mem → ∃ next, inv (j+1) next ∧
      RunLoads P S len ⟨pc,mem⟩ ⟨pc,next⟩)
    (hexit : ∀ mem, inv count mem → ∃ next, RunLoads P S 2 ⟨pc,mem⟩ next) :
    ∀ mem, inv 0 mem → ∃ next, RunLoads P S (len*count+2) ⟨pc,mem⟩ next := by
  have key : ∀ (remaining j : ℕ), j+remaining = count → ∀ mem, inv j mem →
      ∃ next, RunLoads P S (len*remaining+2) ⟨pc,mem⟩ next := by
    intro remaining
    induction remaining with
    | zero =>
      intro j hj mem hm
      obtain rfl : j = count := by omega
      exact hexit mem hm
    | succ r ih =>
      intro j hj mem hm
      obtain ⟨next,hn,hrun⟩ := hstep j (by omega) mem hm
      obtain ⟨res,hres⟩ := ih (j+1) (by omega) next hn
      refine ⟨res,(hrun.trans hres).cast_count ?_⟩
      rw [Nat.mul_succ]; omega
  exact fun mem hm => key count 0 (by omega) mem hm

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# C2L / gather: load coverage of `selectorTilePrepareAndGather`

The 20 setup instructions make no load. The gather loop loads `ids+j` and `offsets+request j`
(plus the two exit tests).
-/

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

/-- The gather loop. -/
theorem gatherLoop_loads {w : ℕ} {P : List EndStatement.Instr} {S : Set ℤ} (pc : ℕ)
    (hcode : CodeAt P pc (selectorGatherReadLoop pc)) (count : ℕ) (m : ℤ → BitVec w)
    (ids offsets dst : ℤ) (request : ℕ → ℤ)
    (hw : 0 < w) (hcountFit : (count : ℤ) ≤ 2^(w-1))
    (hids : 20 ≤ ids) (hdst : 20 ≤ dst)
    (hiEnd : ids+count < 2^(w-1)) (hdEnd : dst+count < 2^(w-1))
    (hiApart : ids+count ≤ dst ∨ dst+count ≤ ids)
    (hrow : ∀ j < count, m (ids+j) = BitVec.ofInt w (request j))
    (hoffAddr : ∀ j < count, 20 ≤ offsets+request j ∧ offsets+request j < 2^(w-1))
    (h10 : m 10 = BitVec.ofInt w ids) (h11 : m 11 = BitVec.ofInt w offsets)
    (h13 : m 13 = BitVec.ofInt w dst) (h14 : m 14 = BitVec.ofInt w (-(count : ℤ)))
    (h15 : (m 15).toInt < 0) (h19 : m 19 = BitVec.ofInt w 1)
    (hS : ∀ j < count, ids+j ∈ S ∧ offsets+request j ∈ S) :
    OracleWordLoadsIn P S (10*count+2) ⟨pc,m⟩ := by
  have hc : CodeAt P pc ([.bltz 14 (pc+2)] ++ ([.bltz 15 (pc+11)] ++ (selectorGatherReadWord ++
      ([.add 10 10 19, .add 13 13 19, .add 14 14 19] ++ [.bltz 15 pc])))) := by
    simpa [selectorGatherReadLoop] using hcode
  have h0 : P.getD pc .reject = .bltz 14 (pc+2) := (hc.left).head
  have h1 : P.getD (pc+1) .reject = .bltz 15 (pc+11) := by
    simpa using hc.right.head
  have hW : CodeAt P (pc+2) selectorGatherReadWord := by
    simpa using hc.right.right.left
  have hA : CodeAt P (pc+7) [.add 10 10 19, .add 13 13 19, .add 14 14 19] := by
    have := hc.right.right.right.left
    simpa [selectorGatherReadWord, Nat.add_assoc] using this
  have hB : P.getD (pc+10) .reject = .bltz 15 pc := by
    have := (hc.right.right.right.right).head
    simpa [selectorGatherReadWord, Nat.add_assoc] using this
  have hpow : (0 : ℤ) < 2^(w-1) := by positivity
  let inv := fun (j : ℕ) (mem : ℤ → BitVec w) =>
    mem 10 = BitVec.ofInt w (ids+j) ∧ mem 11 = BitVec.ofInt w offsets ∧
    mem 13 = BitVec.ofInt w (dst+j) ∧ mem 14 = BitVec.ofInt w ((j : ℤ)-count) ∧
    mem 15 = m 15 ∧ mem 19 = BitVec.ofInt w 1 ∧
    ∀ k < count, mem (ids+k) = BitVec.ofInt w (request k)
  have hinit : inv 0 m := by
    refine ⟨by simpa using h10, h11, by simpa using h13, by simpa using h14, rfl, h19, hrow⟩
  refine (runLoads_iter (P := P) (S := S) (w := w) pc 10 count inv ?_ ?_ m hinit).elim
    (fun _ h => h.2)
  · intro j hj mem hm
    obtain ⟨hm10,hm11,hm13,hm14,hm15,hm19,hmrow⟩ := hm
    obtain ⟨hS1,hS2⟩ := hS j hj
    obtain ⟨hl,hu⟩ := hoffAddr j hj
    have hjc : (j : ℤ) < count := by exact_mod_cast hj
    have hcnt : (mem 14).toInt < 0 := by
      rw [hm14, BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]; omega
    have hc10 : (mem 10).toInt = ids+j := by
      rw [hm10, BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]
    have R1 : RunLoads P S 1 ⟨pc,mem⟩ ⟨pc+2,mem⟩ := by
      refine (RunLoads.single (c := ⟨pc,mem⟩) (d := ⟨pc+2,mem⟩) ?_ ?_)
      · rw [step_bltz' h0]; simp [hcnt]
      · intro i j' h; simp only at h; rw [h0] at h; cases h
    have hreq : mem (ids+j) = BitVec.ofInt w (request j) := hmrow j hj
    have hbr : BitVec.ofInt w offsets + BitVec.ofInt w (request j) =
        BitVec.ofInt w (offsets+request j) := (BitVec.ofInt_add _ _).symm
    have R2 : RunLoads P S 5 ⟨pc+2,mem⟩ ⟨pc+2+5,effects selectorGatherReadWord mem⟩ := by
      have := runLoads_straight (P := P) (S := S) selectorGatherReadWord (pc+2) mem hW
        (by simp [selectorGatherReadWord, Straight]) (fun k hk i j' hij => ?_)
      · exact this
      · have hk' : k < 5 := by simpa [selectorGatherReadWord] using hk
        have e2 : effects (selectorGatherReadWord.take 2) mem 18 =
            BitVec.ofInt w (offsets+request j) := by
          simp [selectorGatherReadWord, effects, effect, hc10, hreq, hm11, hbr]
        interval_cases k <;> simp [selectorGatherReadWord] at hij <;> obtain ⟨rfl,rfl⟩ := hij
        · simp only [List.take, effects_nil, hc10]; exact hS1
        · rw [e2, BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]; exact hS2
    have hadr : (BitVec.ofInt w (dst+j)).toInt = dst+j :=
      BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)
    have hframe : ∀ z : ℤ, z ≠ 18 → z ≠ dst+j →
        effects selectorGatherReadWord mem z = mem z := by
      intro z h18 hz
      simp [selectorGatherReadWord, effects, effect, Function.update_apply, hc10, hreq, hm11,
        hm13, hbr, hadr, h18, hz]
    generalize effects selectorGatherReadWord mem = mem2 at R2 hframe
    have f10 : mem2 10 = mem 10 := hframe 10 (by decide) (by omega)
    have f11 : mem2 11 = mem 11 := hframe 11 (by decide) (by omega)
    have f13 : mem2 13 = mem 13 := hframe 13 (by decide) (by omega)
    have f14 : mem2 14 = mem 14 := hframe 14 (by decide) (by omega)
    have f15 : mem2 15 = mem 15 := hframe 15 (by decide) (by omega)
    have f19 : mem2 19 = mem 19 := hframe 19 (by decide) (by omega)
    have fk (k : ℕ) (hk : k < count) : mem2 (ids+k) = mem (ids+k) :=
      hframe _ (by omega) (by omega)
    have R3 : RunLoads P S 3 ⟨pc+7,mem2⟩
        ⟨pc+7+3,effects [.add 10 10 19, .add 13 13 19, .add 14 14 19] mem2⟩ := by
      have := runLoads_straight_noLoad (P := P) (S := S)
        [.add 10 10 19, .add 13 13 19, .add 14 14 19] (pc+7) mem2 hA (by simp [Straight])
        (by simp)
      exact this
    generalize hnext : effects [.add 10 10 19, .add 13 13 19, .add 14 14 19] mem2 = next at R3
    have hn10 : next 10 = mem2 10 + mem2 19 := by
      rw [← hnext]; simp [effects, effect, Function.update_apply]
    have hn13 : next 13 = mem2 13 + mem2 19 := by
      rw [← hnext]; simp [effects, effect, Function.update_apply]
    have hn14 : next 14 = mem2 14 + mem2 19 := by
      rw [← hnext]; simp [effects, effect, Function.update_apply]
    have hnf (z : ℤ) (h10 : z ≠ 10) (h13 : z ≠ 13) (h14 : z ≠ 14) : next z = mem2 z := by
      rw [← hnext]; simp [effects, effect, Function.update_apply, h10, h13, h14]
    have hn15 : (next 15).toInt < 0 := by
      rw [hnf 15 (by decide) (by decide) (by decide), f15, hm15]; exact h15
    have R4 : RunLoads P S 1 ⟨pc+7+3,next⟩ ⟨pc,next⟩ := by
      refine RunLoads.single (c := ⟨pc+7+3,next⟩) (d := ⟨pc,next⟩) ?_ ?_
      · rw [show pc+7+3 = pc+10 by omega, step_bltz' hB]; simp [hn15]
      · intro i j' h; simp only [show pc+7+3 = pc+10 by omega] at h; rw [hB] at h; cases h
    refine ⟨next,?_,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
      · rw [hn10, f10, f19, hm10, hm19, ← BitVec.ofInt_add]; push_cast; congr 1; ring
      · rw [hnf 11 (by decide) (by decide) (by decide), f11, hm11]
      · rw [hn13, f13, f19, hm13, hm19, ← BitVec.ofInt_add]; push_cast; congr 1; ring
      · rw [hn14, f14, f19, hm14, hm19, ← BitVec.ofInt_add]; push_cast; congr 1; ring
      · rw [hnf 15 (by decide) (by decide) (by decide), f15, hm15]
      · rw [hnf 19 (by decide) (by decide) (by decide), f19, hm19]
      · intro k hk
        rw [hnf _ (by omega) (by omega) (by omega), fk k hk, hmrow k hk]
    · exact (R1.trans R2 |>.trans R3 |>.trans R4)
  · intro mem hm
    obtain ⟨hm10,hm11,hm13,hm14,hm15,hm19,hmrow⟩ := hm
    have hcnt : (mem 14).toInt = 0 := by
      rw [hm14]; simp
    refine ⟨⟨pc+11,mem⟩,?_⟩
    have R1 : RunLoads P S 1 ⟨pc,mem⟩ ⟨pc+1,mem⟩ := by
      refine RunLoads.single (c := ⟨pc,mem⟩) (d := ⟨pc+1,mem⟩) ?_ ?_
      · rw [step_bltz' h0]; simp [hcnt]
      · intro i j' h; simp only at h; rw [h0] at h; cases h
    have R2 : RunLoads P S 1 ⟨pc+1,mem⟩ ⟨pc+11,mem⟩ := by
      refine RunLoads.single (c := ⟨pc+1,mem⟩) (d := ⟨pc+11,mem⟩) ?_ ?_
      · rw [step_bltz' h1, if_pos (by rw [hm15]; exact h15)]
      · intro i j' h; simp only at h; rw [h1] at h; cases h
    exact R1.trans R2


private def straightNoLoad : EndStatement.Instr → Bool
  | .one _ | .add _ _ _ | .sub _ _ _ | .mul _ _ _ | .store _ _ => true
  | _ => false

private theorem prepareBatch_straight :
    ∀ i ∈ selectorTilePrepareBatch, Straight i ∧ ∀ a b, i ≠ .load a b := by
  have hCheck : (selectorTilePrepareBatch.all straightNoLoad) = true := by decide +kernel
  intro i hi
  have := List.all_eq_true.mp hCheck i hi
  cases i <;> simp [straightNoLoad] at this <;> simp [Straight]

theorem frontierH2_C2L_gather_proof : H2C2LGather := by
  intro w d b before after m ids offsets tile request offset state mail hids hiEnd hiApart hrow
    hoff hoffAddr hrowApart hoffApart hsource
  set e := before.length with he
  set P := before ++ selectorTilePrepareAndGather e ++ after with hP
  have hpow : (0 : ℤ) < 2^(w-1) := by positivity
  have hw : 0 < w := d.word
  let S : Set ℤ := h2Low ∪ {z | ∃ j < b.count, z = ids+j ∨ z = offsets+request j}
  have hc : CodeAt P e (selectorTilePrepareBatch ++ selectorGatherReadLoop (e+20)) :=
    codeAt_mid before (selectorTilePrepareAndGather e) after
  have hcB : CodeAt P e selectorTilePrepareBatch := hc.left
  have hcL : CodeAt P (e+20) (selectorGatherReadLoop (e+20)) := by
    simpa using hc.right
  -- stage 1
  obtain ⟨mid,hs1,hb,hg,hframe⟩ := steps_of_segment (before := before)
    (seg := selectorTilePrepareBatch) (F := 20) (m := m)
    (Q := fun next => SelectorTileBatchHeader b next ∧ SelectorTileGatherHeader b ids offsets tile next ∧
      ∀ x : ℤ, (x < 10 ∨ 16 ≤ x) → x ≠ 19 → (x < 65 ∨ 77 ≤ x) → next x = m x)
    (fun after' t => by
      obtain ⟨next,he',hh⟩ := selectorTilePrepareBatch_continue b before after' m t ids offsets tile
        state mail
      exact ⟨next,he',hh⟩)
  have hs1' : Steps P 20 ⟨e,m⟩ ⟨e+20,mid⟩ := by
    have := steps_append (selectorGatherReadLoop (e+20) ++ after) hs1
    rw [show before ++ selectorTilePrepareBatch ++ (selectorGatherReadLoop (e+20) ++ after) = P by
      simp [hP, selectorTilePrepareAndGather, List.append_assoc]] at this
    simpa using this
  have L1 : OracleWordLoadsIn P S 20 ⟨e,m⟩ := by
    have := (runLoads_straight_noLoad (P := P) (S := S) selectorTilePrepareBatch e m hcB
      (fun i hi => (prepareBatch_straight i hi).1)
      (fun a b' h => (prepareBatch_straight _ h).2 a b' rfl)).2
    simpa using this
  have hreqLow := b.requestLower
  have hrange := b.resultLower
  have hword := b.addressUpper
  have hstateLow := b.stateLower
  have preserve (x : ℤ) (hx : 20 ≤ x) (ha : x < 65 ∨ 77 ≤ x) : mid x = m x :=
    hframe x (Or.inr (by omega)) (by omega) ha
  have L2 : OracleWordLoadsIn P S (10*b.count+2) ⟨e+20,mid⟩ := by
    refine gatherLoop_loads (e+20) hcL b.count mid ids offsets b.requests request hw
      (by omega) hids (by omega) hiEnd (by omega) hiApart
      (fun j hj => (preserve _ (by omega) (hrowApart j hj)).trans (hrow j hj))
      (fun j hj => ⟨(hoffAddr j hj).1,(hoffAddr j hj).2.1⟩)
      hg.ids hg.offsets hg.requests hg.count hg.jump hg.unit ?_
    intro j hj
    exact ⟨Or.inr ⟨j,hj,Or.inl rfl⟩,Or.inr ⟨j,hj,Or.inr rfl⟩⟩
  have hall := L1.trans hs1' L2
  have hn : 20 + (10*b.count+2) = (10*b.count+2)+20 := by omega
  rw [hn] at hall
  exact hall

theorem frontierH2_C2L_gather_done : stub_pi% @frontierH2_C2L_gather.stmt :=
  frontierH2_C2L_gather_proof

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

theorem pointwiseRAM_explicit (e : ℕ) : selectorPointwiseRAM e =
    [.bltz 3 (e+2), .bltz 7 (e+11),
     .load 5 0, .load 6 1, .mul 5 5 6, .store 2 5,
     .add 0 0 4, .add 1 1 4, .add 2 2 4, .add 3 3 4, .bltz 7 e] := rfl

theorem pointwiseBlock_straight : ∀ i ∈ ([.load 5 0, .load 6 1, .mul 5 5 6, .store 2 5,
     .add 0 0 4, .add 1 1 4, .add 2 2 4, .add 3 3 4] : List EndStatement.Instr), Straight i := by
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial

theorem pointwise_loop {w : ℕ} (hw : 0 < w) (P : List EndStatement.Instr) (e : ℕ)
    (hcode : CodeAt P e (selectorPointwiseRAM e)) :
    ∀ (n : ℕ) (m : ℤ → BitVec w) (l r out : ℤ),
      m 0 = BitVec.ofInt w l → m 1 = BitVec.ofInt w r → m 2 = BitVec.ofInt w out →
      m 3 = BitVec.ofInt w (-(n : ℤ)) → m 4 = 1 → (m 7).toInt < 0 →
      8 ≤ l → 8 ≤ r → 8 ≤ out →
      l+n < (2 : ℤ)^(w-1) → r+n < (2 : ℤ)^(w-1) → out+n < (2 : ℤ)^(w-1) →
      OracleWordLoadsIn P (Set.Ico l (l+n) ∪ Set.Ico r (r+n)) (10*n+2) ⟨e,m⟩ := by
  intro n
  have hpos : (0 : ℤ) < 2^(w-1) := by positivity
  rw [pointwiseRAM_explicit] at hcode
  have c0 : P.getD e .reject = .bltz 3 (e+2) := hcode.head
  have c1 : CodeAt P (e+1) [.bltz 7 (e+11)] := by
    have := hcode.tail
    exact this.left (l₂ := _)
  have cB : CodeAt P (e+2) [.load 5 0, .load 6 1, .mul 5 5 6, .store 2 5,
     .add 0 0 4, .add 1 1 4, .add 2 2 4, .add 3 3 4] := by
    have := hcode.tail.tail
    exact this.left (l₂ := _)
  have c10 : P.getD (e+10) .reject = .bltz 7 e := by
    have h' : CodeAt P e ([.bltz 3 (e+2), .bltz 7 (e+11),
     .load 5 0, .load 6 1, .mul 5 5 6, .store 2 5,
     .add 0 0 4, .add 1 1 4, .add 2 2 4, .add 3 3 4] ++ [.bltz 7 e]) := by simpa using hcode
    exact (h'.right).head
  have c1h : P.getD (e+1) .reject = .bltz 7 (e+11) := c1.head
  have stepB : ∀ (pc t : ℕ) (mm : ℤ → BitVec w) (i : ℤ), P.getD pc .reject = .bltz i t →
      step P ⟨pc,mm⟩ = .inl ⟨if (mm i).toInt < 0 then t else pc+1, mm⟩ := by
    intro pc t mm i h
    simp only [step, h]
  induction n with
  | zero =>
    intro m l r out h0 h1 h2 h3 h4 h7 hl hr ho hel her heo
    have hn : ¬ (m 3).toInt < 0 := by simp [h3]
    have s0 : step P ⟨e,m⟩ = .inl ⟨e+1,m⟩ := by rw [stepB _ _ _ _ c0]; simp [hn]
    have a0 : OracleWordLoadsIn P (Set.Ico l (l+((0:ℕ):ℤ)) ∪ Set.Ico r (r+((0:ℕ):ℤ))) 1 ⟨e,m⟩ :=
      OracleWordLoadsIn.one (fun i j h => by simp only at h; rw [c0] at h; cases h)
    have a1 : OracleWordLoadsIn P (Set.Ico l (l+((0:ℕ):ℤ)) ∪ Set.Ico r (r+((0:ℕ):ℤ))) 1 ⟨e+1,m⟩ :=
      OracleWordLoadsIn.one (fun i j h => by simp only at h; rw [c1h] at h; cases h)
    simpa using a0.trans ⟨_,s0,rfl⟩ a1
  | succ n ih =>
    intro m l r out h0 h1 h2 h3 h4 h7 hl hr ho hel her heo
    have hdec (q : ℤ) (h1 : -2^(w-1) ≤ q) (h2 : q < 2^(w-1)) : (BitVec.ofInt w q).toInt = q :=
      BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)
    have hc : (m 3).toInt < 0 := by
      rw [h3, hdec (-((n+1:ℕ):ℤ)) (by push_cast; omega) (by push_cast; omega)]
      omega
    have hn : (1 : ℤ) ≤ (n+1 : ℕ) := by omega
    have s0 : step P ⟨e,m⟩ = .inl ⟨e+2,m⟩ := by rw [stepB _ _ _ _ c0]; simp [hc]
    have a0 : OracleWordLoadsIn P (Set.Ico l (l+((n+1:ℕ):ℤ)) ∪ Set.Ico r (r+((n+1:ℕ):ℤ))) 1 ⟨e,m⟩ :=
      OracleWordLoadsIn.one (fun i j h => by simp only at h; rw [c0] at h; cases h)
    have aB : OracleWordLoadsIn P (Set.Ico l (l+((n+1:ℕ):ℤ)) ∪ Set.Ico r (r+((n+1:ℕ):ℤ))) 8 ⟨e+2,m⟩ := by
      refine OracleWordLoadsIn.straight (l := [.load 5 0, .load 6 1, .mul 5 5 6, .store 2 5,
        .add 0 0 4, .add 1 1 4, .add 2 2 4, .add 3 3 4]) (e+2) m cB pointwiseBlock_straight ?_
      intro k hk i j hij
      simp only [List.length_cons, List.length_nil] at hk
      interval_cases k <;> simp at hij <;> obtain ⟨-, rfl⟩ := hij
      · simp [effects, h0, hdec l (by omega) (by omega)]
      · simp [effects, effect, Function.update_apply, h1, hdec r (by omega) (by omega)]
    set m' := effects [EndStatement.Instr.load 5 0, .load 6 1, .mul 5 5 6, .store 2 5,
        .add 0 0 4, .add 1 1 4, .add 2 2 4, .add 3 3 4] m with hm'
    have hSteps : Steps P 8 ⟨e+2,m⟩ ⟨e+2+8,m'⟩ :=
      steps_straight (P := P) _ (e+2) m cB pointwiseBlock_straight
    have ho2 : (m 2).toInt = out := by rw [h2]; exact hdec out (by omega) (by omega)
    have hone : (1#w) = BitVec.ofInt w 1 := by simp
    have dl := hdec l (by omega) (by omega)
    have dr := hdec r (by omega) (by omega)
    have dout := hdec out (by omega) (by omega)
    have hne : ∀ k : ℤ, k < 8 → ¬ (k = out) := fun k hk => by omega
    have n0 := hne 0 (by decide)
    have n1 := hne 1 (by decide)
    have n2 := hne 2 (by decide)
    have n3 := hne 3 (by decide)
    have n4 := hne 4 (by decide)
    have n5 := hne 5 (by decide)
    have n6 := hne 6 (by decide)
    have n7 := hne 7 (by decide)
    have lr5 : ¬ (r = 5) := by omega
    have ll5 : ¬ (l = 5) := by omega
    have m0 : m' 0 = BitVec.ofInt w (l+1) := by
      simp [hm', effects, effect, Function.update_apply, h0, h1, h2, h4, -BitVec.toInt_ofInt,
        dl, dr, dout, n0, n1, n2, n3, n4, n5, n6, n7, lr5, ll5]
      rw [hone, ← BitVec.ofInt_add]
    have m1 : m' 1 = BitVec.ofInt w (r+1) := by
      simp [hm', effects, effect, Function.update_apply, h0, h1, h2, h4, -BitVec.toInt_ofInt,
        dl, dr, dout, n0, n1, n2, n3, n4, n5, n6, n7, lr5, ll5]
      rw [hone, ← BitVec.ofInt_add]
    have m2 : m' 2 = BitVec.ofInt w (out+1) := by
      simp [hm', effects, effect, Function.update_apply, h0, h1, h2, h4, -BitVec.toInt_ofInt,
        dl, dr, dout, n0, n1, n2, n3, n4, n5, n6, n7, lr5, ll5]
      rw [hone, ← BitVec.ofInt_add]
    have m3 : m' 3 = BitVec.ofInt w (-(n : ℤ)) := by
      simp [hm', effects, effect, Function.update_apply, h0, h1, h2, h3, h4, -BitVec.toInt_ofInt,
        dl, dr, dout, n0, n1, n2, n3, n4, n5, n6, n7, lr5, ll5]
      rw [hone, ← BitVec.ofInt_add]
      congr 1; push_cast; omega
    have m4 : m' 4 = 1 := by
      simp [hm', effects, effect, Function.update_apply, h0, h1, h2, h4, -BitVec.toInt_ofInt,
        dl, dr, dout, n0, n1, n2, n3, n4, n5, n6, n7, lr5, ll5]
    have m7 : (m' 7).toInt < 0 := by
      simpa [hm', effects, effect, Function.update_apply, h0, h1, h2, h4, -BitVec.toInt_ofInt,
        dl, dr, dout, n0, n1, n2, n3, n4, n5, n6, n7, lr5, ll5] using h7
    have s2 : step P ⟨e+2+8,m'⟩ = .inl ⟨e,m'⟩ := by
      rw [stepB _ _ _ _ c10]; simp [m7]
    have aE : OracleWordLoadsIn P (Set.Ico l (l+((n+1:ℕ):ℤ)) ∪ Set.Ico r (r+((n+1:ℕ):ℤ))) 1
        ⟨e+2+8,m'⟩ :=
      OracleWordLoadsIn.one (fun i j h => by simp only at h; rw [show e+2+8 = e+10 from rfl, c10] at h; cases h)
    have aR := (ih m' (l+1) (r+1) (out+1) m0 m1 m2 m3 m4 m7 (by omega) (by omega) (by omega)
      (by push_cast at hel ⊢; omega) (by push_cast at her ⊢; omega) (by push_cast at heo ⊢; omega)).mono
      (S' := Set.Ico l (l+((n+1:ℕ):ℤ)) ∪ Set.Ico r (r+((n+1:ℕ):ℤ))) (by
        intro z hz
        simp only [Set.mem_union, Set.mem_Ico] at hz ⊢
        push_cast
        omega)
    have := a0.trans ⟨_,s0,rfl⟩ (aB.trans hSteps (aE.trans ⟨_,s2,rfl⟩ aR))
    have hlen : 1 + (8 + (1 + (10 * n + 2))) = 10 * (n + 1) + 2 := by omega
    rwa [hlen] at this

theorem pointwiseFromDescriptor_explicit (entry : ℕ) (d : ℤ) :
    selectorPointwiseFromDescriptor entry d =
    [.sub 6 1 1, .add 0 d 6, .add 1 (d+1) 6, .add 2 (d+2) 6, .add 3 (d+3) 6, .add 4 (d+4) 6,
     .add 7 (d+5) 6] ++ selectorPointwiseRAM (entry+7) := rfl

theorem frontierH2_C2L_pointwise_done : stub_pi% @APSPResearch.Frontier.frontierH2_C2L_pointwise.stmt := by
  intro w before after m descriptor l r out n hw hd hl hr ho hc hu hj hL hR hO heL heR heO hsL hsR
  rw [pointwiseFromDescriptor_explicit]
  set P := before ++ ([.sub 6 1 1, .add 0 descriptor 6, .add 1 (descriptor+1) 6,
      .add 2 (descriptor+2) 6, .add 3 (descriptor+3) 6, .add 4 (descriptor+4) 6,
      .add 7 (descriptor+5) 6] ++ selectorPointwiseRAM (before.length+7)) ++ after with hP
  have hall : CodeAt P before.length ([.sub 6 1 1, .add 0 descriptor 6, .add 1 (descriptor+1) 6,
      .add 2 (descriptor+2) 6, .add 3 (descriptor+3) 6, .add 4 (descriptor+4) 6,
      .add 7 (descriptor+5) 6] ++ selectorPointwiseRAM (before.length+7)) := ⟨after, by simp [hP]⟩
  have cS := hall.left (l₂ := selectorPointwiseRAM (before.length+7))
  have cR := hall.right
  simp only [List.length_cons, List.length_nil] at cR
  have hstr : ∀ i ∈ ([.sub 6 1 1, .add 0 descriptor 6, .add 1 (descriptor+1) 6, .add 2 (descriptor+2) 6,
      .add 3 (descriptor+3) 6, .add 4 (descriptor+4) 6, .add 7 (descriptor+5) 6] :
      List EndStatement.Instr), Straight i := by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial
  set mid := effects ([.sub 6 1 1, .add 0 descriptor 6, .add 1 (descriptor+1) 6,
      .add 2 (descriptor+2) 6, .add 3 (descriptor+3) 6, .add 4 (descriptor+4) 6,
      .add 7 (descriptor+5) 6] : List EndStatement.Instr) m with hmid
  have hsteps : Steps P 7 ⟨before.length,m⟩ ⟨before.length+7,mid⟩ := steps_straight (P := P)
    _ before.length m cS hstr
  have hr₁ : ∀ k : ℤ, 0 ≤ k → ∀ q : ℤ, q < 8 → descriptor+k ≠ q := by
    intro k hk q hq; omega
  have hr₁' : ∀ q : ℤ, q < 8 → descriptor ≠ q := by intro q hq; omega
  have hz : (BitVec.ofInt w 0 : BitVec w) = 0 := rfl
  have hm₀ : mid 0 = BitVec.ofInt w l := by
    simp [hmid, effects, effect, Function.update_apply, hr₁, hr₁', hl]
  have hm₁ : mid 1 = BitVec.ofInt w r := by
    simp [hmid, effects, effect, Function.update_apply, hr₁, hr₁', hr]
  have hm₂ : mid 2 = BitVec.ofInt w out := by
    simp [hmid, effects, effect, Function.update_apply, hr₁, hr₁', ho]
  have hm₃ : mid 3 = BitVec.ofInt w (-(n : ℤ)) := by
    simp [hmid, effects, effect, Function.update_apply, hr₁, hr₁', hc]
  have hm₄ : mid 4 = 1 := by
    simp [hmid, effects, effect, Function.update_apply, hr₁, hr₁', hu]
  have hm₇ : (mid 7).toInt < 0 := by
    simpa [hmid, effects, effect, Function.update_apply, hr₁, hr₁'] using hj
  have hloop := pointwise_loop hw P (before.length+7) (by simpa using cR) n mid l r out
    hm₀ hm₁ hm₂ hm₃ hm₄ hm₇ hL hR hO heL heR heO
  have hset : OracleWordLoadsIn P
      (h2Low ∪ h2PointwiseRegion descriptor l r out n) 7 ⟨before.length,m⟩ := by
    have := OracleWordLoadsIn.straight (S := h2Low ∪ h2PointwiseRegion descriptor l r out n)
      _ before.length m cS hstr (by
        intro k hk i j hij
        simp only [List.length_cons, List.length_nil] at hk
        interval_cases k <;> simp at hij)
    simpa using this
  have := hset.trans hsteps (hloop.mono (by
    intro z hz
    right
    simp only [h2PointwiseRegion, Set.mem_union, Set.mem_Ico] at hz ⊢
    omega))
  rwa [show 7 + (10*n+2) = 10*n+9 by omega] at this


end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

theorem br_step_bltz' {w : ℕ} {P : List EndStatement.Instr} {pc t : ℕ} {mm : ℤ → BitVec w} {i : ℤ}
    (h : P.getD pc .reject = .bltz i t) :
    step P ⟨pc,mm⟩ = .inl ⟨if (mm i).toInt < 0 then t else pc+1, mm⟩ := by
  simp only [step, h]

/-- pc stays at or after `e` when all jump targets do. -/
theorem steps_pc_ge {w : ℕ} {P : List EndStatement.Instr} {e : ℕ}
    (hjump : ∀ pc i t, e ≤ pc → P.getD pc .reject = .bltz i t → e ≤ t) {n : ℕ} {c c' : Cfg w}
    (hc : e ≤ c.pc) (h : Steps P n c c') : e ≤ c'.pc := by
  induction n generalizing c with
  | zero => obtain rfl := h; exact hc
  | succ n ih =>
    obtain ⟨c₁,hs,hr⟩ := h
    refine ih ?_ hr
    unfold step at hs
    cases he : P.getD c.pc .reject with
    | bltz i l =>
      rw [he] at hs
      obtain rfl := Sum.inl.inj hs
      dsimp only
      split
      · exact hjump _ _ _ hc he
      · omega
    | accept | reject => rw [he] at hs; cases hs
    | one | add | sub | mul | load | store =>
      rw [he] at hs
      obtain rfl := Sum.inl.inj hs
      dsimp only
      omega

theorem getD_mem_seg {before seg : List EndStatement.Instr} {pc : ℕ} (h1 : before.length ≤ pc)
    (h2 : pc < (before ++ seg).length) :
    (before ++ seg).getD pc .reject ∈ seg := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_append_right h1]
  have : pc - before.length < seg.length := by simp at h2; omega
  rw [List.getElem?_eq_getElem this,Option.getD_some]
  exact List.getElem_mem _

/-- A run through a block without loads has no loads to cover. -/
theorem loadsIn_noLoad {w : ℕ} (before seg : List EndStatement.Instr) (S : Set ℤ)
    (hjump : ∀ i t, EndStatement.Instr.bltz i t ∈ seg → before.length ≤ t)
    (hnl : ∀ i j, EndStatement.Instr.load i j ∉ seg) {F : ℕ} {m : ℤ → BitVec w} {c' : Cfg w}
    (h : Steps (before ++ seg) F ⟨before.length,m⟩ c') :
    OracleWordLoadsIn (before ++ seg) S F ⟨before.length,m⟩ := by
  intro k d hk hd i j hij
  exfalso
  have hge : before.length ≤ d.pc := by
    refine steps_pc_ge (e := before.length) ?_ (le_refl _) hd
    intro pc i t hpc hh
    by_cases hlt : pc < (before ++ seg).length
    · refine hjump i t ?_
      have := getD_mem_seg hpc hlt
      rwa [hh] at this
    · have hNone := List.getElem?_eq_none (l := before ++ seg) (i := pc) (by omega)
      rw [List.getD_eq_getElem?_getD,hNone,Option.getD_none] at hh
      cases hh
  have hlt : d.pc < (before ++ seg).length := by
    obtain ⟨d',hd',hRest⟩ := steps_split (k := F-k) (show Steps (before ++ seg) (k+(F-k)) _ c' by
      rw [show k+(F-k) = F by omega]; exact h)
    obtain rfl : d' = d := steps_unique hd' hd
    rw [show F-k = (F-k-1)+1 by omega] at hRest
    obtain ⟨d₁,hs,-⟩ := hRest
    by_contra! hn
    have hNone := List.getElem?_eq_none (l := before ++ seg) (i := d'.pc) hn
    simp [step,List.getD_eq_getElem?_getD,hNone] at hs
  have := getD_mem_seg hge hlt
  rw [hij] at this
  exact hnl i j this

/-- An exact segment run (from a continuation lemma) located by `CodeAt`. -/
theorem steps_of_codeAt_segment {w : ℕ} {P seg : List EndStatement.Instr} {e F : ℕ}
    {m : ℤ → BitVec w} {Q : (ℤ → BitVec w) → Prop} (hcode : CodeAt P e seg) (hne : seg ≠ [])
    (h : ∀ (before after : List EndStatement.Instr), before.length = e → ∀ t : ℕ, ∃ next,
      EndStatement.exec (before ++ seg ++ after) (t+F) before.length m =
        EndStatement.exec (before ++ seg ++ after) t (before.length+seg.length) next ∧ Q next) :
    ∃ next, Steps P F ⟨e,m⟩ ⟨e+seg.length,next⟩ ∧ Q next := by
  obtain ⟨r,hr⟩ := hcode
  have hlen : e < P.length := by
    by_contra! hn
    rw [List.drop_of_length_le hn] at hr
    exact hne (List.append_eq_nil_iff.mp hr).1
  have hP : P = P.take e ++ seg ++ r := by
    rw [List.append_assoc,hr,List.take_append_drop]
  have hbl : (P.take e).length = e := by simp; omega
  obtain ⟨next,hS,hQ⟩ := steps_of_segment (before := P.take e) (seg := seg) (F := F) (m := m) (Q := Q)
    (fun after t => by
      obtain ⟨next,h1,h2⟩ := h (P.take e) after hbl t
      exact ⟨next,h1,h2⟩)
  rw [hbl] at hS
  refine ⟨next,?_,hQ⟩
  rw [hP]
  exact steps_append r hS

theorem steps_one' {w : ℕ} {P : List EndStatement.Instr} {c c' : Cfg w} (h : step P c = .inl c') :
    Steps P 1 c c' := ⟨c',h,rfl⟩

theorem steps_comp {w : ℕ} {P : List EndStatement.Instr} {a b : ℕ} {c d f : Cfg w}
    (h₁ : Steps P a c d) (h₂ : Steps P b d f) : Steps P (a+b) c f := by
  induction a generalizing c with
  | zero => obtain rfl := h₁; simpa using h₂
  | succ a ih =>
    obtain ⟨c₁,hs,hr⟩ := h₁
    rw [Nat.add_right_comm]
    exact ⟨c₁,hs,ih hr⟩

theorem codeAt_slice {P L : List EndStatement.Instr} {e : ℕ} (h : CodeAt P e L) (i k : ℕ)
    (hi : i ≤ L.length) : CodeAt P (e+i) ((L.drop i).take k) := by
  obtain ⟨r,hr⟩ := h
  refine ⟨(L.drop i).drop k ++ r,?_⟩
  rw [← List.drop_drop,← hr,List.drop_append_of_le_length hi,← List.append_assoc,
    List.take_append_drop]

theorem loadsIn_straight_noLoad {w : ℕ} {P : List EndStatement.Instr} {S : Set ℤ}
    (l : List EndStatement.Instr) (pc : ℕ) (m : ℤ → BitVec w) (hcode : CodeAt P pc l)
    (hl : ∀ i ∈ l, Straight i) (hnl : ∀ i j, EndStatement.Instr.load i j ∉ l) :
    OracleWordLoadsIn P S l.length ⟨pc,m⟩ :=
  OracleWordLoadsIn.straight l pc m hcode hl (fun k hk i j hij => by
    exfalso
    exact hnl i j (List.mem_of_getElem? hij))

theorem loopBlock_explicit (e : ℕ) : wordDivisionLoopBlock e =
    [.bltz 6 (e+2), .bltz 8 (e+13), .load 2 7, .add 0 0 0, .sub 3 1 2,
    .bltz 3 (e+11), .add 0 0 4, .add 1 3 5, .add 7 7 4, .add 6 6 4,
    .bltz 8 e, .bltz 8 (e+12), .bltz 8 (e+8)] := rfl

theorem loop_iter {w : ℕ} {P : List EndStatement.Instr} {e : ℕ}
    (hcode : CodeAt P e (wordDivisionLoopBlock e)) (S : Set ℤ) (s : ℤ → BitVec w)
    (hc : (s 6).toInt < 0) (hj : (s 8).toInt < 0) (hp : (s 7).toInt ∈ S) :
    ∃ s', Steps P 10 ⟨e,s⟩ ⟨e,s'⟩ ∧ OracleWordLoadsIn P S 10 ⟨e,s⟩ ∧ s' 4 = s 4 ∧ s' 5 = s 5 ∧
      s' 6 = s 6 + s 4 ∧ s' 7 = s 7 + s 4 ∧ s' 8 = s 8 := by
  rw [loopBlock_explicit] at hcode
  have g0 : P.getD e .reject = .bltz 6 (e+2) := hcode.head
  have step0 : step P ⟨e,s⟩ = .inl ⟨e+2,s⟩ := by rw [br_step_bltz' g0]; simp [hc]
  have cA : CodeAt P (e+2) [.load 2 7, .add 0 0 0, .sub 3 1 2] := by
    simpa using codeAt_slice hcode 2 3 (by simp)
  have gB : P.getD (e+5) .reject = .bltz 3 (e+11) := by
    have := codeAt_slice hcode 5 1 (by simp)
    exact (by simpa using this : CodeAt P (e+5) [.bltz 3 (e+11)]).head
  have gE : P.getD (e+10) .reject = .bltz 8 e := by
    have := codeAt_slice hcode 10 1 (by simp)
    exact (by simpa using this : CodeAt P (e+10) [.bltz 8 e]).head
  have g11 : P.getD (e+11) .reject = .bltz 8 (e+12) := by
    have := codeAt_slice hcode 11 1 (by simp)
    exact (by simpa using this : CodeAt P (e+11) [.bltz 8 (e+12)]).head
  have g12 : P.getD (e+12) .reject = .bltz 8 (e+8) := by
    have := codeAt_slice hcode 12 1 (by simp)
    exact (by simpa using this : CodeAt P (e+12) [.bltz 8 (e+8)]).head
  have strA : ∀ i ∈ ([.load 2 7, .add 0 0 0, .sub 3 1 2] : List EndStatement.Instr), Straight i := by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl|rfl|rfl <;> trivial
  set sA := effects ([.load 2 7, .add 0 0 0, .sub 3 1 2] : List EndStatement.Instr) s with hsA
  have stA : Steps P 3 ⟨e+2,s⟩ ⟨e+5,sA⟩ := steps_straight _ (e+2) s cA strA
  have ldA : OracleWordLoadsIn P S 3 ⟨e+2,s⟩ := by
    have := OracleWordLoadsIn.straight (S := S) _ (e+2) s cA strA (by
      intro k hk i j hij
      simp only [List.length_cons, List.length_nil] at hk
      interval_cases k <;> simp at hij
      obtain ⟨-, rfl⟩ := hij
      simpa using hp)
    simpa using this
  have a4 : sA 4 = s 4 := by simp [hsA, effects, effect, Function.update_apply]
  have a5 : sA 5 = s 5 := by simp [hsA, effects, effect, Function.update_apply]
  have a6 : sA 6 = s 6 := by simp [hsA, effects, effect, Function.update_apply]
  have a7 : sA 7 = s 7 := by simp [hsA, effects, effect, Function.update_apply]
  have a8 : sA 8 = s 8 := by simp [hsA, effects, effect, Function.update_apply]
  have ld1 (pc : ℕ) (mm : ℤ → BitVec w) (hh : ∀ i j, P.getD pc .reject ≠ .load i j) :
      OracleWordLoadsIn P S 1 ⟨pc,mm⟩ := OracleWordLoadsIn.one (fun i j h => absurd h (hh i j))
  have l0 : OracleWordLoadsIn P S 1 ⟨e,s⟩ := ld1 _ _ (by simp only [g0]; intro i j h; cases h)
  have lB : OracleWordLoadsIn P S 1 ⟨e+5,sA⟩ := ld1 _ _ (by simp only [gB]; intro i j h; cases h)
  have lE : ∀ mm : ℤ → BitVec w, OracleWordLoadsIn P S 1 ⟨e+10,mm⟩ :=
    fun mm => ld1 _ _ (by simp only [gE]; intro i j h; cases h)
  have l11 : ∀ mm : ℤ → BitVec w, OracleWordLoadsIn P S 1 ⟨e+11,mm⟩ :=
    fun mm => ld1 _ _ (by simp only [g11]; intro i j h; cases h)
  have l12 : ∀ mm : ℤ → BitVec w, OracleWordLoadsIn P S 1 ⟨e+12,mm⟩ :=
    fun mm => ld1 _ _ (by simp only [g12]; intro i j h; cases h)
  have hsj : (sA 8).toInt < 0 := by rw [a8]; exact hj
  by_cases hsk : (sA 3).toInt < 0
  · -- skipped digit
    have sB : step P ⟨e+5,sA⟩ = .inl ⟨e+11,sA⟩ := by rw [br_step_bltz' gB]; simp [hsk]
    have s11 : step P ⟨e+11,sA⟩ = .inl ⟨e+12,sA⟩ := by rw [br_step_bltz' g11]; simp [hsj]
    have s12 : step P ⟨e+12,sA⟩ = .inl ⟨e+8,sA⟩ := by rw [br_step_bltz' g12]; simp [hsj]
    have cC : CodeAt P (e+8) [.add 7 7 4, .add 6 6 4] := by
      simpa using codeAt_slice hcode 8 2 (by simp)
    have strC : ∀ i ∈ ([.add 7 7 4, .add 6 6 4] : List EndStatement.Instr), Straight i := by
      intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl|rfl <;> trivial
    set sC := effects ([.add 7 7 4, .add 6 6 4] : List EndStatement.Instr) sA with hsC
    have stC : Steps P 2 ⟨e+8,sA⟩ ⟨e+10,sC⟩ := steps_straight _ (e+8) sA cC strC
    have ldC : OracleWordLoadsIn P S 2 ⟨e+8,sA⟩ :=
      loadsIn_straight_noLoad (S := S) _ (e+8) sA cC strC (by simp)
    have c8 : sC 8 = sA 8 := by simp [hsC, effects, effect, Function.update_apply]
    have sE : step P ⟨e+10,sC⟩ = .inl ⟨e,sC⟩ := by
      rw [br_step_bltz' gE]; simp [c8, hsj]
    refine ⟨sC,?_,?_,?_,?_,?_,?_,?_⟩
    · have := steps_comp (steps_one' step0) (steps_comp stA (steps_comp (steps_one' sB)
        (steps_comp (steps_one' s11) (steps_comp (steps_one' s12) (steps_comp stC (steps_one' sE)))))) 
      simpa using this
    · have := (l0.trans (steps_one' step0) (ldA.trans stA (lB.trans (steps_one' sB) ((l11 _).trans (steps_one' s11)
        ((l12 _).trans (steps_one' s12) (ldC.trans stC (lE _)))))))
      simpa using this
    · simp [hsC, effects, effect, Function.update_apply, a4]
    · simp [hsC, effects, effect, Function.update_apply, a5]
    · simp [hsC, effects, effect, Function.update_apply, a6, a4]
    · simp [hsC, effects, effect, Function.update_apply, a7, a4]
    · simp [hsC, effects, effect, Function.update_apply, a8]
  · have sB : step P ⟨e+5,sA⟩ = .inl ⟨e+6,sA⟩ := by rw [br_step_bltz' gB]; simp [hsk]
    have cD : CodeAt P (e+6) [.add 0 0 4, .add 1 3 5, .add 7 7 4, .add 6 6 4] := by
      simpa using codeAt_slice hcode 6 4 (by simp)
    have strD : ∀ i ∈ ([.add 0 0 4, .add 1 3 5, .add 7 7 4, .add 6 6 4] : List EndStatement.Instr),
        Straight i := by
      intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl|rfl|rfl|rfl <;> trivial
    set sD := effects ([.add 0 0 4, .add 1 3 5, .add 7 7 4, .add 6 6 4] : List EndStatement.Instr) sA
      with hsD
    have stD : Steps P 4 ⟨e+6,sA⟩ ⟨e+10,sD⟩ := steps_straight _ (e+6) sA cD strD
    have ldD : OracleWordLoadsIn P S 4 ⟨e+6,sA⟩ :=
      loadsIn_straight_noLoad (S := S) _ (e+6) sA cD strD (by simp)
    have d8 : sD 8 = sA 8 := by simp [hsD, effects, effect, Function.update_apply]
    have sE : step P ⟨e+10,sD⟩ = .inl ⟨e,sD⟩ := by
      rw [br_step_bltz' gE]; simp [d8, hsj]
    refine ⟨sD,?_,?_,?_,?_,?_,?_,?_⟩
    · have := steps_comp (steps_one' step0) (steps_comp stA (steps_comp (steps_one' sB)
        (steps_comp stD (steps_one' sE))))
      simpa using this
    · have := (l0.trans (steps_one' step0) (ldA.trans stA (lB.trans (steps_one' sB)
        (ldD.trans stD (lE _)))))
      simpa using this
    · simp [hsD, effects, effect, Function.update_apply, a4]
    · simp [hsD, effects, effect, Function.update_apply, a5]
    · simp [hsD, effects, effect, Function.update_apply, a6, a4]
    · simp [hsD, effects, effect, Function.update_apply, a7, a4]
    · simp [hsD, effects, effect, Function.update_apply, a8]

theorem loopBlock_loadsIn {w : ℕ} (hw : 0 < w) {P : List EndStatement.Instr} {e : ℕ}
    (hcode : CodeAt P e (wordDivisionLoopBlock e)) (S : Set ℤ) (R : ℕ)
    (hcont : ∀ s' : ℤ → BitVec w, (s' 8).toInt < 0 → OracleWordLoadsIn P S R ⟨e+13,s'⟩) :
    ∀ (k : ℕ) (s : ℤ → BitVec w) (T : ℤ), s 4 = BitVec.ofInt w 1 → s 6 = BitVec.ofInt w (-(k : ℤ)) →
      s 7 = BitVec.ofInt w T → (s 8).toInt < 0 → 0 ≤ T → T+k < (2 : ℤ)^(w-1) →
      (∀ i : ℕ, i < k → T+i ∈ S) → OracleWordLoadsIn P S (10*k+2+R) ⟨e,s⟩ := by
  intro k
  have hpos : (0 : ℤ) < 2^(w-1) := by positivity
  induction k with
  | zero =>
    intro s T h4 h6 h7 h8 hT hTk hS
    rw [loopBlock_explicit] at hcode
    have g0 : P.getD e .reject = .bltz 6 (e+2) := hcode.head
    have g1 : P.getD (e+1) .reject = .bltz 8 (e+13) := by
      have := codeAt_slice hcode 1 1 (by simp)
      exact (by simpa using this : CodeAt P (e+1) [.bltz 8 (e+13)]).head
    have h6' : ¬ (s 6).toInt < 0 := by
      rw [h6]; simp
    have s0 : step P ⟨e,s⟩ = .inl ⟨e+1,s⟩ := by rw [br_step_bltz' g0]; simp [h6']
    have s1 : step P ⟨e+1,s⟩ = .inl ⟨e+13,s⟩ := by rw [br_step_bltz' g1]; simp [h8]
    have l0 : OracleWordLoadsIn P S 1 ⟨e,s⟩ :=
      OracleWordLoadsIn.one (fun i j h => by simp only [g0] at h; cases h)
    have l1 : OracleWordLoadsIn P S 1 ⟨e+1,s⟩ :=
      OracleWordLoadsIn.one (fun i j h => by simp only [g1] at h; cases h)
    have := l0.trans (steps_one' s0) (l1.trans (steps_one' s1) (hcont s h8))
    rwa [show 1 + (1 + R) = 10*0+2+R by omega] at this
  | succ k ih =>
    intro s T h4 h6 h7 h8 hT hTk hS
    have hc : (s 6).toInt < 0 := by
      rw [h6, BitVec.toInt_ofInt_eq_self hw (by push_cast; omega) (by push_cast; omega)]
      push_cast; omega
    have hp : (s 7).toInt = T := by
      rw [h7, BitVec.toInt_ofInt_eq_self hw (by omega) (by push_cast at hTk; omega)]
    obtain ⟨s',hst,hld,e4,-,e6,e7,e8⟩ := loop_iter hcode S s hc h8 (by
      rw [hp]; simpa using hS 0 (by omega))
    have := hld.trans hst (ih s' (T+1) (by rw [e4]; exact h4)
      (by rw [e6,h6,h4,← BitVec.ofInt_add]; congr 1; push_cast; omega)
      (by rw [e7,h7,h4,← BitVec.ofInt_add])
      (by rw [e8]; exact h8) (by omega) (by push_cast at hTk ⊢; omega)
      (fun i hi => by
        have := hS (i+1) (by omega)
        rwa [show T+((i+1 : ℕ) : ℤ) = T+1+i by push_cast; ring] at this))
    rwa [show 10 + (10*k+2+R) = 10*(k+1)+2+R by omega] at this

theorem br_codeAt_getD {P L : List EndStatement.Instr} {e i : ℕ} (h : CodeAt P e L)
    (hi : i < L.length) : P.getD (e+i) .reject = L.getD i .reject := by
  obtain ⟨r,hr⟩ := h
  rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD]
  have : P[e+i]? = (P.drop e)[i]? := by rw [List.getElem?_drop]
  rw [this,← hr,List.getElem?_append_left hi]

theorem restore_loadsIn {w : ℕ} {P : List EndStatement.Instr} {e : ℕ} (S : Set ℤ)
    (hcode : CodeAt P e (wordDivisionRestoreBlock e)) (s : ℤ → BitVec w) (h8 : (s 8).toInt < 0) :
    OracleWordLoadsIn P S 3 ⟨e,s⟩ := by
  have hb : wordDivisionRestoreBlock e = [.bltz 9 (e+3), .bltz 8 (e+2), .bltz 8 (e+5), .sub 0 5 0,
    .bltz 8 (e+5)] := rfl
  rw [hb] at hcode
  have g0 : P.getD e .reject = .bltz 9 (e+3) := hcode.head
  have g1 : P.getD (e+1) .reject = .bltz 8 (e+2) := br_codeAt_getD hcode (i := 1) (by simp)
  have g2 : P.getD (e+2) .reject = .bltz 8 (e+5) := br_codeAt_getD hcode (i := 2) (by simp)
  have g3 : P.getD (e+3) .reject = .sub 0 5 0 := br_codeAt_getD hcode (i := 3) (by simp)
  have g4 : P.getD (e+4) .reject = .bltz 8 (e+5) := br_codeAt_getD hcode (i := 4) (by simp)
  have nl (pc : ℕ) (mm : ℤ → BitVec w) (hh : ∀ i j, P.getD pc .reject ≠ .load i j) :
      OracleWordLoadsIn P S 1 ⟨pc,mm⟩ := OracleWordLoadsIn.one (fun i j h => absurd h (hh i j))
  have n0 := nl e s (by simp only [g0]; intro i j h; cases h)
  by_cases h9 : (s 9).toInt < 0
  · have s0 : step P ⟨e,s⟩ = .inl ⟨e+3,s⟩ := by rw [br_step_bltz' g0]; simp [h9]
    have c3 : CodeAt P (e+3) [.sub 0 5 0] := by
      have := codeAt_slice hcode 3 1 (by simp)
      simpa using this
    have st3 : Steps P 1 ⟨e+3,s⟩ ⟨e+3+1,effects [.sub 0 5 0] s⟩ := by
      simpa using steps_straight (P := P) [.sub 0 5 0] (e+3) s c3 (by simp [Straight])
    have n3 := nl (e+3) s (by simp only [g3]; intro i j h; cases h)
    set s3 := effects [EndStatement.Instr.sub 0 5 0] s with hs3
    have h83 : (s3 8).toInt < 0 := by simpa [hs3, effects, effect, Function.update_apply] using h8
    have s4 : step P ⟨e+3+1,s3⟩ = .inl ⟨e+5,s3⟩ := by rw [br_step_bltz' g4]; simp [h83]
    have n4 := nl (e+3+1) s3 (by simp only [g4]; intro i j h; cases h)
    exact n0.trans (steps_one' s0) (n3.trans st3 n4)
  · have s0 : step P ⟨e,s⟩ = .inl ⟨e+1,s⟩ := by rw [br_step_bltz' g0]; simp [h9]
    have s1 : step P ⟨e+1,s⟩ = .inl ⟨e+2,s⟩ := by rw [br_step_bltz' g1]; simp [h8]
    have n1 := nl (e+1) s (by simp only [g1]; intro i j h; cases h)
    have n2 := nl (e+2) s (by simp only [g2]; intro i j h; cases h)
    exact n0.trans (steps_one' s0) (n1.trans (steps_one' s1) n2)

/-- A load-free segment, run exactly, with no loads to cover. -/
theorem noLoad_segment {w : ℕ} {P seg : List EndStatement.Instr} {e F : ℕ}
    {m : ℤ → BitVec w} {Q : (ℤ → BitVec w) → Prop} (hcode : CodeAt P e seg) (hne : seg ≠ [])
    (hjump : ∀ i t, EndStatement.Instr.bltz i t ∈ seg → e ≤ t)
    (hnl : ∀ i j, EndStatement.Instr.load i j ∉ seg)
    (h : ∀ (before after : List EndStatement.Instr), before.length = e → ∀ t : ℕ, ∃ next,
      EndStatement.exec (before ++ seg ++ after) (t+F) before.length m =
        EndStatement.exec (before ++ seg ++ after) t (before.length+seg.length) next ∧ Q next) :
    ∃ next, Steps P F ⟨e,m⟩ ⟨e+seg.length,next⟩ ∧ Q next ∧
      ∀ S : Set ℤ, OracleWordLoadsIn P S F ⟨e,m⟩ := by
  obtain ⟨r,hr⟩ := hcode
  have hlen : e < P.length := by
    by_contra! hn
    rw [List.drop_of_length_le hn] at hr
    exact hne (List.append_eq_nil_iff.mp hr).1
  have hP : P = P.take e ++ seg ++ r := by
    rw [List.append_assoc,hr,List.take_append_drop]
  have hbl : (P.take e).length = e := by simp; omega
  obtain ⟨next,hS,hQ⟩ := steps_of_segment (before := P.take e) (seg := seg) (F := F) (m := m) (Q := Q)
    (fun after t => by
      obtain ⟨next,h1,h2⟩ := h (P.take e) after hbl t
      exact ⟨next,h1,h2⟩)
  rw [hbl] at hS
  refine ⟨next,?_,hQ,fun S => ?_⟩
  · rw [hP]
    exact steps_append r hS
  · have hS' : Steps (P.take e ++ seg) F ⟨(P.take e).length,m⟩ ⟨(P.take e).length+seg.length,next⟩ := by
      rw [hbl]; exact hS
    have := loadsIn_noLoad (P.take e) seg S (by rw [hbl]; exact hjump) hnl hS'
    rw [hbl] at this
    rw [hP]
    exact OracleWordLoadsIn.append r hS this

theorem decode_explicit (E : ℕ) (desc : ℤ) : selectorTileDecode E desc =
    [.sub 9 9 9, .add 0 9 9, .add 1 desc 9, .add 2 (desc+1) 9, .add 3 (desc+2) 9, .add 4 (desc+3) 9,
     .add 5 9 9, .add 6 (desc+2) 9, .add 7 (desc+4) 9, .add 8 (desc+5) 9] ++
    ([.load 1 1] ++ (wordDivisionMagnitudeBlock (E+11) ++ (wordDivisionBuildBlock (E+17) ++
      (wordDivisionRewind ++ (wordDivisionLoopBlock (E+26) ++ wordDivisionRestoreBlock (E+39)))))) := by
  simp only [selectorTileDecode, wordDivisionSigned, wordDivisionUnsigned, List.append_assoc]
  rfl

theorem decode_loadsIn {w : ℕ} (hw : 0 < w) {P : List EndStatement.Instr} {E : ℕ}
    (desc source table : ℤ) (d bits : ℕ) (m : ℤ → BitVec w)
    (hcode : CodeAt P E (selectorTileDecode E desc)) (hdesc : 10 ≤ desc)
    (hSrc : m desc = BitVec.ofInt w source) (hsource : 10 ≤ source)
    (hsourceWord : source < (2 : ℤ)^(w-1))
    (hD : m (desc+1) = BitVec.ofInt w d) (hN : m (desc+2) = BitVec.ofInt w (-(bits : ℤ)))
    (hOne : m (desc+3) = 1) (hT : m (desc+4) = BitVec.ofInt w (table+bits-1))
    (hJump : (m (desc+5)).toInt < 0) (hn : (bits : ℤ) ≤ (2 : ℤ)^(w-1))
    (ha : 10 ≤ table) (ha' : table+bits < (2 : ℤ)^(w-1)) :
    OracleWordLoadsIn P ({source} ∪ Set.Ico table (table+bits)) (16*bits+24) ⟨E,m⟩ := by
  have hpos : (0 : ℤ) < 2^(w-1) := by positivity
  rw [decode_explicit] at hcode
  set S : Set ℤ := {source} ∪ Set.Ico table (table+bits) with hS
  have cS := hcode.left
  have hr1 := hcode.right
  simp only [List.length_cons, List.length_nil] at hr1
  have cL : CodeAt P (E+10) [EndStatement.Instr.load 1 1] := (hr1.left (l₂ := _)).cast_pos (by omega)
  have hr2 : CodeAt P (E+11) (wordDivisionMagnitudeBlock (E+11) ++
      (wordDivisionBuildBlock (E+17) ++
        (wordDivisionRewind ++ (wordDivisionLoopBlock (E+26) ++ wordDivisionRestoreBlock (E+39))))) :=
    hr1.right.cast_pos (by simp)
  have cM : CodeAt P (E+11) (wordDivisionMagnitudeBlock (E+11)) := hr2.left
  have hr3 : CodeAt P (E+17) (wordDivisionBuildBlock (E+17) ++
        (wordDivisionRewind ++ (wordDivisionLoopBlock (E+26) ++ wordDivisionRestoreBlock (E+39)))) :=
    hr2.right.cast_pos (by simp [wordDivisionMagnitudeBlock])
  have cB : CodeAt P (E+17) (wordDivisionBuildBlock (E+17)) := hr3.left
  have hr4 : CodeAt P (E+24) (wordDivisionRewind ++
        (wordDivisionLoopBlock (E+26) ++ wordDivisionRestoreBlock (E+39))) :=
    hr3.right.cast_pos (by simp [wordDivisionBuildBlock])
  have cW : CodeAt P (E+24) wordDivisionRewind := hr4.left
  have hr5 : CodeAt P (E+26) (wordDivisionLoopBlock (E+26) ++ wordDivisionRestoreBlock (E+39)) :=
    hr4.right.cast_pos (by simp [wordDivisionRewind])
  have cP : CodeAt P (E+26) (wordDivisionLoopBlock (E+26)) := hr5.left
  have cR : CodeAt P (E+39) (wordDivisionRestoreBlock (E+39)) :=
    hr5.right.cast_pos (by simp [wordDivisionLoopBlock])
  -- setup
  have strS : ∀ i ∈ ([.sub 9 9 9, .add 0 9 9, .add 1 desc 9, .add 2 (desc+1) 9, .add 3 (desc+2) 9,
      .add 4 (desc+3) 9, .add 5 9 9, .add 6 (desc+2) 9, .add 7 (desc+4) 9, .add 8 (desc+5) 9] :
      List EndStatement.Instr), Straight i := by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial
  set mid := effects ([.sub 9 9 9, .add 0 9 9, .add 1 desc 9, .add 2 (desc+1) 9, .add 3 (desc+2) 9,
      .add 4 (desc+3) 9, .add 5 9 9, .add 6 (desc+2) 9, .add 7 (desc+4) 9, .add 8 (desc+5) 9] :
      List EndStatement.Instr) m with hmid
  have stS : Steps P 10 ⟨E,m⟩ ⟨E+10,mid⟩ := steps_straight _ E m cS strS
  have ldS : OracleWordLoadsIn P S 10 ⟨E,m⟩ :=
    loadsIn_straight_noLoad (S := S) _ E m cS strS (by simp)
  have hr₁ : ∀ k : ℤ, 0 ≤ k → ∀ q : ℤ, q < 10 → desc+k ≠ q := by intro k hk q hq; omega
  have hr₀ : ∀ q : ℤ, q < 10 → desc ≠ q := by intro q hq; omega
  have m9 : mid 9 = 0 := by simp [hmid, effects, effect, Function.update_apply]
  have m0 : mid 0 = 0 := by simp [hmid, effects, effect, Function.update_apply]
  have m5 : mid 5 = 0 := by simp [hmid, effects, effect, Function.update_apply]
  have m1 : mid 1 = BitVec.ofInt w source := by
    simp [hmid, effects, effect, Function.update_apply, hr₁, hr₀, hSrc]
  have m2 : mid 2 = BitVec.ofInt w d := by
    simp [hmid, effects, effect, Function.update_apply, hr₁, hr₀, hD]
  have m3 : mid 3 = BitVec.ofInt w (-(bits : ℤ)) := by
    simp [hmid, effects, effect, Function.update_apply, hr₁, hr₀, hN]
  have m4 : mid 4 = BitVec.ofInt w 1 := by
    simp [hmid, effects, effect, Function.update_apply, hr₁, hr₀, hOne]
  have m6 : mid 6 = BitVec.ofInt w (-(bits : ℤ)) := by
    simp [hmid, effects, effect, Function.update_apply, hr₁, hr₀, hN]
  have m7 : mid 7 = BitVec.ofInt w (table+bits-1) := by
    simp [hmid, effects, effect, Function.update_apply, hr₁, hr₀, hT]
  have m8 : (mid 8).toInt < 0 := by
    simpa [hmid, effects, effect, Function.update_apply, hr₁, hr₀] using hJump
  have mout (z : ℤ) (hz : 10 ≤ z) : mid z = m z := by
    simp [hmid, effects, effect, Function.update_apply, show z ≠ 0 by omega, show z ≠ 1 by omega,
      show z ≠ 2 by omega, show z ≠ 3 by omega, show z ≠ 4 by omega, show z ≠ 5 by omega,
      show z ≠ 6 by omega, show z ≠ 7 by omega, show z ≠ 8 by omega, show z ≠ 9 by omega]
  -- the load
  have hsrc : (mid 1).toInt = source := by
    rw [m1, BitVec.toInt_ofInt_eq_self hw (by omega) hsourceWord]
  have ldL : OracleWordLoadsIn P S 1 ⟨E+10,mid⟩ := by
    refine OracleWordLoadsIn.one (fun i j h => ?_)
    have g : P.getD (E+10) .reject = .load 1 1 := cL.head
    simp only at h
    rw [g] at h
    obtain ⟨-,rfl⟩ := by simpa using h
    rw [hsrc]; exact Or.inl rfl
  set ready := effects [EndStatement.Instr.load 1 1] mid with hready
  have stL : Steps P 1 ⟨E+10,mid⟩ ⟨E+10+1,ready⟩ :=
    steps_straight (P := P) [.load 1 1] (E+10) mid cL (by simp [Straight])
  have r1 : ready 1 = m source := by
    simp [hready, effects, effect, hsrc, mout source hsource]
  have rr (z : ℤ) (hz : z ≠ 1) : ready z = mid z := by
    simp [hready, effects, effect, Function.update_apply, hz]
  -- magnitude block
  have hx1 : ready 1 = BitVec.ofInt w (m source).toInt := by rw [r1]; exact (BitVec.ofInt_toInt).symm
  have hr5 : ready 5 = 0 := by rw [rr 5 (by decide), m5]
  have hr8 : (ready 8).toInt < 0 := by rw [rr 8 (by decide)]; exact m8
  obtain ⟨magS,stM,hmagS,ldM⟩ := noLoad_segment (P := P) (e := E+11) (F := 4) (m := ready)
    (Q := fun next => next = fun a => if a = 1 then BitVec.ofInt w (m source).toInt.natAbs
      else if a = 9 then ready 1 else ready a) cM (by simp [wordDivisionMagnitudeBlock])
    (by
      intro i t h
      simp [wordDivisionMagnitudeBlock] at h
      omega)
    (by intro i j h; simp [wordDivisionMagnitudeBlock] at h)
    (by
      intro before after hbl t
      rw [← hbl]
      refine ⟨_, ?_, rfl⟩
      have := wordDivisionMagnitudeBlock_continue before after ready (m source).toInt t hw hr5 hr8 hx1
        (BitVec.le_toInt _) (BitVec.toInt_lt)
      simpa [wordDivisionMagnitudeBlock] using this)
  subst hmagS
  set magS : ℤ → BitVec w := fun a => if a = 1 then BitVec.ofInt w (m source).toInt.natAbs
      else if a = 9 then ready 1 else ready a with hmagdef
  have g2 : magS 2 = BitVec.ofInt w d := by simp [hmagdef, rr 2 (by decide), m2]
  have g3 : magS 3 = BitVec.ofInt w (-(bits : ℤ)) := by simp [hmagdef, rr 3 (by decide), m3]
  have g4 : magS 4 = BitVec.ofInt w 1 := by simp [hmagdef, rr 4 (by decide), m4]
  have g5 : magS 5 = 0 := by simp [hmagdef, rr 5 (by decide), m5]
  have g6 : magS 6 = BitVec.ofInt w (-(bits : ℤ)) := by simp [hmagdef, rr 6 (by decide), m6]
  have g7 : magS 7 = BitVec.ofInt w (table+bits-1) := by simp [hmagdef, rr 7 (by decide), m7]
  have g8 : (magS 8).toInt < 0 := by simpa [hmagdef, rr 8 (by decide)] using m8
  -- build block
  have hlast : table+bits-1 < (2 : ℤ)^(w-1) := by omega
  have hbs : ∀ i < bits, let s := (wordDivisionBuildNext^[i]) magS
      (s 6).toInt < 0 ∧ (s 8).toInt < 0 ∧ 9 ≤ (s 7).toInt := by
    intro i hi
    obtain ⟨-,-,h6,h7,h8,-⟩ := wordDivisionBuild_prefix magS (table+bits-1) d bits i hw g2 g4 g6 g7
      (by omega) hlast hi.le
    dsimp only
    have hi' : (i : ℤ) < bits := by exact_mod_cast hi
    rw [h6, h7, h8, BitVec.toInt_ofInt_eq_self hw (by omega) (by omega),
      BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]
    exact ⟨by omega, g8, by omega⟩
  have hbstop : let s := (wordDivisionBuildNext^[bits]) magS
      0 ≤ (s 6).toInt ∧ (s 8).toInt < 0 := by
    obtain ⟨-,-,h6,-,h8,-⟩ := wordDivisionBuild_prefix magS (table+bits-1) d bits bits hw g2 g4 g6 g7
      (by omega) hlast le_rfl
    dsimp only
    rw [h6, h8, sub_self, BitVec.toInt_ofInt_eq_self hw (by omega) hpos]
    exact ⟨le_rfl, g8⟩
  obtain ⟨built,stB,hbuilt,ldB⟩ := noLoad_segment (P := P) (e := E+17) (F := 6*bits+2) (m := magS)
    (Q := fun next => next = (wordDivisionBuildNext^[bits]) magS) cB
    (by simp [wordDivisionBuildBlock])
    (by
      intro i t h
      simp [wordDivisionBuildBlock] at h
      omega)
    (by intro i j h; simp [wordDivisionBuildBlock] at h)
    (by
      intro before after hbl t
      rw [← hbl]
      refine ⟨_, ?_, rfl⟩
      have := wordDivisionBuildBlock_continue before after magS bits t hbs hbstop
      simpa [wordDivisionBuildBlock] using this)
  subst hbuilt
  set bd : ℤ → BitVec w := (wordDivisionBuildNext^[bits]) magS with hbd
  have hold (z : ℤ) (hz : z ≤ 9) (h2 : z ≠ 2) (h6 : z ≠ 6) (h7 : z ≠ 7) : bd z = magS z :=
    wordDivisionBuild_preserve_register magS (table+bits-1) z d bits bits hw g2 g4 g6 g7
      (by omega) hlast le_rfl (Or.inl (by omega)) h2 h6 h7
  obtain ⟨-,-,-,hb7,hb8,-⟩ := wordDivisionBuild_prefix magS (table+bits-1) d bits bits hw g2 g4 g6 g7
    (by omega) hlast le_rfl
  rw [show table+(bits : ℤ)-1-bits = table-1 by ring] at hb7
  have b3 : bd 3 = BitVec.ofInt w (-(bits : ℤ)) := (hold 3 (by decide) (by decide) (by decide) (by decide)).trans g3
  have b4 : bd 4 = BitVec.ofInt w 1 := (hold 4 (by decide) (by decide) (by decide) (by decide)).trans g4
  have b5 : bd 5 = 0 := (hold 5 (by decide) (by decide) (by decide) (by decide)).trans g5
  have b8 : (bd 8).toInt < 0 := by
    show ((wordDivisionBuildNext^[bits]) magS 8).toInt < 0
    rw [hb8]; exact g8
  -- rewind
  have strW : ∀ i ∈ ([.add 6 3 5, .add 7 7 4] : List EndStatement.Instr), Straight i := by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl|rfl <;> trivial
  have cW' : CodeAt P (E+24) [.add 6 3 5, .add 7 7 4] := cW
  set rw' := effects ([.add 6 3 5, .add 7 7 4] : List EndStatement.Instr) bd with hrw
  have stW : Steps P 2 ⟨E+24,bd⟩ ⟨E+24+2,rw'⟩ := steps_straight _ (E+24) bd cW' strW
  have ldW : OracleWordLoadsIn P S 2 ⟨E+24,bd⟩ :=
    loadsIn_straight_noLoad (S := S) _ (E+24) bd cW' strW (by simp)
  have w4 : rw' 4 = BitVec.ofInt w 1 := by simp [hrw, effects, effect, Function.update_apply, b4]
  have w6 : rw' 6 = BitVec.ofInt w (-(bits : ℤ)) := by
    simp [hrw, effects, effect, Function.update_apply, b3, b5]
  have w7 : rw' 7 = BitVec.ofInt w table := by
    have hb7' : bd 7 = BitVec.ofInt w (table-1) := hb7
    simp [hrw, effects, effect, Function.update_apply, hb7', b4]
    rw [show (1#w) = BitVec.ofInt w 1 by simp, ← BitVec.ofInt_add]
    congr 1; omega
  have w8 : (rw' 8).toInt < 0 := by simpa [hrw, effects, effect, Function.update_apply] using b8
  -- loop and restore
  have ldP := loopBlock_loadsIn hw cP S 3 (fun s' h8 => restore_loadsIn S cR s' h8) bits rw' table
    w4 w6 w7 w8 (by omega) (by omega) (fun i hi => Or.inr ⟨by omega, by omega⟩)
  have := ldS.trans stS (ldL.trans stL ((ldM S).trans stM ((ldB S).trans stB (ldW.trans stW ldP))))
  rwa [show 10 + (1 + (4 + (6*bits+2 + (2 + (10*bits+2+3))))) = 16*bits+24 by omega] at this

theorem batchRead_explicit (e : ℕ) (state : ℤ) : selectorTileBatchRead e state =
    [.bltz (state+2) (e+2), .bltz (state+4) (e+52), .load (state+6) state] ++
    (selectorTileDecode (e+3) (state+6) ++
    [.store (state+1) 0, .add state state (state+3),
     .add (state+1) (state+1) (state+3), .add (state+2) (state+2) (state+3),
     .bltz (state+4) e]) := by
  simp only [selectorTileBatchRead, List.append_assoc]

theorem batch_iter {w : ℕ} {d : SelectorTileBatchReadDivisor w} (b : SelectorTileBatch d)
    {P : List EndStatement.Instr} {e : ℕ}
    (hcode : CodeAt P e (selectorTileBatchRead e b.state)) (m : ℤ → BitVec w) (j : ℕ)
    (hj : j < b.count) (h : b.Ready m j) :
    ∃ next, Steps P (16*d.bits+31) ⟨e,m⟩ ⟨e,next⟩ ∧ b.Ready next (j+1) ∧
      OracleWordLoadsIn P (h2Low ∪ h2BatchRegion b) (16*d.bits+31) ⟨e,m⟩ := by
  have hpow : 0 < (2 : ℤ)^(w-1) := by positivity
  have hreq : (m b.state).toInt = b.requests+j := by
    rw [h.reqPtr,BitVec.toInt_ofInt_eq_self d.word] <;>
      have := b.addressUpper <;> have := b.resultLower <;>
      have := b.requestLower <;> have := b.stateLower <;> omega
  have hout : (m (b.state+1)).toInt = b.results+j := by
    rw [h.outPtr,BitVec.toInt_ofInt_eq_self d.word] <;>
      have := b.addressUpper <;> have := b.resultLower <;>
      have := b.requestLower <;> have := b.stateLower <;> omega
  have hcount : (m (b.state+2)).toInt < 0 := by
    rw [h.counter,BitVec.toInt_ofInt_eq_self d.word] <;>
      have := b.addressUpper <;> have := b.resultLower <;>
      have := b.requestLower <;> have := b.stateLower <;> omega
  have hsrcS := b.sourceOutsideState j hj
  have hsrcR := b.sourceOutsideResults j hj
  have ho := b.resultLower
  have hr := b.requestLower
  have hsl := b.stateLower
  rw [batchRead_explicit] at hcode
  have g0 : P.getD e .reject = .bltz (b.state+2) (e+2) := hcode.head
  have g1 : P.getD (e+1) .reject = .bltz (b.state+4) (e+52) :=
    br_codeAt_getD hcode (i := 1) (by simp)
  have g2 : P.getD (e+2) .reject = .load (b.state+6) b.state :=
    br_codeAt_getD hcode (i := 2) (by simp)
  have hr1 : CodeAt P (e+3) (selectorTileDecode (e+3) (b.state+6) ++
    [.store (b.state+1) 0, .add b.state b.state (b.state+3),
     .add (b.state+1) (b.state+1) (b.state+3), .add (b.state+2) (b.state+2) (b.state+3),
     .bltz (b.state+4) e]) := hcode.right.cast_pos (by simp)
  have cD : CodeAt P (e+3) (selectorTileDecode (e+3) (b.state+6)) := hr1.left
  have cT : CodeAt P (e+47) [.store (b.state+1) 0, .add b.state b.state (b.state+3),
     .add (b.state+1) (b.state+1) (b.state+3), .add (b.state+2) (b.state+2) (b.state+3),
     .bltz (b.state+4) e] := hr1.right.cast_pos (by simp [selectorTileDecode_length])
  have c3 : CodeAt P e [.bltz (b.state+2) (e+2), .bltz (b.state+4) (e+52), .load (b.state+6) b.state] :=
    hcode.left
  have cLd : CodeAt P (e+2) [.load (b.state+6) b.state] := by
    simpa using codeAt_slice c3 2 1 (by simp)
  -- first two steps
  have s0 : step P ⟨e,m⟩ = .inl ⟨e+2,m⟩ := by rw [br_step_bltz' g0, if_pos hcount]
  have ldB0 : OracleWordLoadsIn P (h2Low ∪ h2BatchRegion b) 1 ⟨e,m⟩ :=
    OracleWordLoadsIn.one (fun i j h => by simp only [g0] at h; cases h)
  -- the load
  set m' : ℤ → BitVec w := Function.update m (b.state+6) (m (b.requests+j)) with hm'
  have stLd : Steps P 1 ⟨e+2,m⟩ ⟨e+2+1,m'⟩ := by
    have := steps_straight (P := P) [.load (b.state+6) b.state] (e+2) m cLd (by simp [Straight])
    simp only [effects, effect, List.foldl_cons, List.foldl_nil] at this
    rw [hreq] at this
    exact this
  have ldLd : OracleWordLoadsIn P (h2Low ∪ h2BatchRegion b) 1 ⟨e+2,m⟩ := by
    refine OracleWordLoadsIn.one (fun i j' h' => ?_)
    simp only at h'
    rw [g2] at h'
    obtain ⟨-,rfl⟩ := by simpa using h'
    rw [hreq]
    simp only [h2BatchRegion, Set.mem_union, Set.mem_Ico]
    right; left; left; left; right
    constructor <;> omega
  -- decode
  have hread (z : ℤ) (hz : z ≠ b.state+6) : m' z = m z := Function.update_of_ne hz ..
  have hdec : OracleWordLoadsIn P (h2Low ∪ h2BatchRegion b) (16*d.bits+24) ⟨e+3,m'⟩ := by
    have := decode_loadsIn d.word (P := P) (E := e+3) (b.state+6) (b.source j) d.table
      d.divisor d.bits m' cD (by omega) (by simp [hm', h.request j hj]) (b.sourceFrame j hj).1
      (b.sourceWord j hj)
      (by simpa [hm',show b.state+6+1 = b.state+7 by omega,show b.state+7 ≠ b.state+6 by omega] using
        h.division.divisor)
      (by simpa [hm',show b.state+6+2 = b.state+8 by omega,show b.state+8 ≠ b.state+6 by omega] using
        h.division.bits)
      (by simpa [hm',show b.state+6+3 = b.state+9 by omega,show b.state+9 ≠ b.state+6 by omega] using
        h.division.unit)
      (by simpa [hm',show b.state+6+4 = b.state+10 by omega,show b.state+10 ≠ b.state+6 by omega] using
        h.division.table)
      (by simpa [hm',show b.state+6+5 = b.state+11 by omega,show b.state+11 ≠ b.state+6 by omega] using
        h.division.jump)
      d.bitsFit d.tableLower d.tableUpper
    refine this.mono ?_
    intro z hz
    simp only [h2BatchRegion, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ico] at hz ⊢
    rcases hz with rfl | hz
    · right; left; right; exact ⟨j, hj, rfl⟩
    · right; right; exact hz
  have hsrcNe : b.source j ≠ b.state+6 := by omega
  obtain ⟨mid,stD,hval,hframe2⟩ := steps_of_codeAt_segment (P := P) (e := e+3) (F := 16*d.bits+24)
    (m := m') (Q := fun next => (next 0).toInt = b.value j ∧
      ∀ z, (z < 0 ∨ 10 ≤ z) → (z < d.table ∨ d.table+d.bits ≤ z) → next z = m' z)
    cD (by simp [selectorTileDecode_length, selectorTileDecode]) (by
      intro before after hbl t
      rw [← hbl]
      obtain ⟨next,he,hv,hf⟩ := selectorTileDecode_continue_frame before after m' (b.state+6)
        (b.source j) d.table ((d.divisor : ℤ)*b.value j) (b.value j) d.divisor d.bits t d.word
        (by omega) (by simp [hm', h.request j hj]) (b.sourceFrame j hj).1 (b.sourceWord j hj)
        ((hread _ hsrcNe).trans (h.scaled j hj))
        (by simpa [hm',show b.state+6+1 = b.state+7 by omega,show b.state+7 ≠ b.state+6 by omega] using
          h.division.divisor)
        (by simpa [hm',show b.state+6+2 = b.state+8 by omega,show b.state+8 ≠ b.state+6 by omega] using
          h.division.bits)
        (by simpa [hm',show b.state+6+3 = b.state+9 by omega,show b.state+9 ≠ b.state+6 by omega] using
          h.division.unit)
        (by simpa [hm',show b.state+6+4 = b.state+10 by omega,show b.state+10 ≠ b.state+6 by omega] using
          h.division.table)
        (by simpa [hm',show b.state+6+5 = b.state+11 by omega,show b.state+11 ≠ b.state+6 by omega] using
          h.division.jump)
        rfl d.divisorPos (b.valueBits j hj) d.bitsFit d.tableLower d.tableUpper (b.scaledWord j hj)
        d.tableFit
      exact ⟨next,by simpa [selectorTileDecode_length] using he,hv,hf⟩)
  have hsame (z : ℤ) (hz : z < 0 ∨ d.Protected z) (hne : z ≠ b.state+6) : mid z = m z := by
    have hbound : z < 0 ∨ 10 ≤ z := hz.imp id And.left
    have htable : z < d.table ∨ d.table+d.bits ≤ z := by
      rcases hz with hneg | hp
      · exact Or.inl (by have := d.tableLower; omega)
      · exact hp.2
    exact (hframe2 z hbound htable).trans (hread z hne)
  have hregs (k : ℤ) (hk0 : 0 ≤ k) (hk5 : k ≤ 4) : mid (b.state+k) = m (b.state+k) :=
    hsame _ (Or.inr (b.stateFrame _ (by omega) (by omega))) (by omega)
  have hptr : (mid (b.state+1)).toInt = b.results+j := by
    rw [hregs 1 (by decide) (by decide), hout]
  have hu : mid (b.state+3) = 1 := by rw [hregs 3 (by decide) (by decide), h.unit]
  have hjm : (mid (b.state+4)).toInt < 0 := by
    rw [hregs 4 (by decide) (by decide)]; exact h.jump
  have hm0 : mid b.state = m b.state := by simpa using hregs 0 (by decide) (by decide)
  -- the tail
  have cT4 : CodeAt P (e+47) [.store (b.state+1) 0, .add b.state b.state (b.state+3),
     .add (b.state+1) (b.state+1) (b.state+3), .add (b.state+2) (b.state+2) (b.state+3)] :=
    cT.left (l₂ := [.bltz (b.state+4) e])
  have strT : ∀ i ∈ ([.store (b.state+1) 0, .add b.state b.state (b.state+3),
     .add (b.state+1) (b.state+1) (b.state+3), .add (b.state+2) (b.state+2) (b.state+3)] :
     List EndStatement.Instr), Straight i := by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl <;> trivial
  set nxt := effects ([.store (b.state+1) 0, .add b.state b.state (b.state+3),
     .add (b.state+1) (b.state+1) (b.state+3), .add (b.state+2) (b.state+2) (b.state+3)] :
     List EndStatement.Instr) mid with hnxt
  have stT : Steps P 4 ⟨e+47,mid⟩ ⟨e+47+4,nxt⟩ := steps_straight _ (e+47) mid cT4 strT
  have ldT : OracleWordLoadsIn P (h2Low ∪ h2BatchRegion b) 4 ⟨e+47,mid⟩ :=
    loadsIn_straight_noLoad _ (e+47) mid cT4 strT (by simp)
  have gE : P.getD (e+47+4) .reject = .bltz (b.state+4) e := by
    have := br_codeAt_getD cT (i := 4) (by simp)
    simpa using this
  have n1 : (b.state+1 : ℤ) ≠ b.state := by omega
  have o0 : (b.results+j : ℤ) ≠ b.state := by omega
  have o1 : (b.results+j : ℤ) ≠ b.state+1 := by omega
  have o2 : (b.results+j : ℤ) ≠ b.state+2 := by omega
  have o3 : (b.results+j : ℤ) ≠ b.state+3 := by omega
  have o4 : (b.results+j : ℤ) ≠ b.state+4 := by omega
  have nJump : (nxt (b.state+4)).toInt < 0 := by
    simpa [hnxt, effects, effect, Function.update_apply, hptr, hu, hm0,
      show b.state+4 ≠ b.state by omega, show b.state+4 ≠ b.state+1 by omega,
      show b.state+4 ≠ b.state+2 by omega, Ne.symm o4] using hjm
  have sEnd : step P ⟨e+47+4,nxt⟩ = .inl ⟨e,nxt⟩ := by
    rw [br_step_bltz' gE, if_pos nJump]
  have ldEnd : OracleWordLoadsIn P (h2Low ∪ h2BatchRegion b) 1 ⟨e+47+4,nxt⟩ :=
    OracleWordLoadsIn.one (fun i j h => by simp only [gE] at h; cases h)
  have hval' : (nxt (b.results+j)).toInt = b.value j := by
    simpa [hnxt, effects, effect, Function.update_apply, hptr, hu, hm0, o0, o1, o2] using hval
  have hst : nxt b.state = m b.state + 1 := by
    simp [hnxt, effects, effect, Function.update_apply, hptr, hu, hm0, o0.symm, o3.symm, hout, n1,
      show b.state ≠ b.state+2 by omega]
  have h1 : nxt (b.state+1) = m (b.state+1) + 1 := by
    simp [hnxt, effects, effect, Function.update_apply, hptr, hu, hm0, o1.symm, o3.symm, hout, n1, 
      show b.state+1 ≠ b.state+2 by omega, hregs 1 (by decide) (by decide)]
  have h2' : nxt (b.state+2) = m (b.state+2) + 1 := by
    simp [hnxt, effects, effect, Function.update_apply, hptr, hu, hm0, o2.symm, o3.symm, hout,
      show b.state+2 ≠ b.state by omega, show b.state+2 ≠ b.state+1 by omega,
      hregs 2 (by decide) (by decide)]
  have hfr (z : ℤ) (hz : z < 0 ∨ d.Protected z) (h0 : z ≠ b.results+j) (h1' : z ≠ b.state)
      (h2'' : z ≠ b.state+1) (h3 : z ≠ b.state+2) (h6 : z ≠ b.state+6) : nxt z = m z := by
    simpa [hnxt, effects, effect, Function.update_apply, hptr, hu, hm0, h0, h1', h2'', h3] using
      hsame z hz h6
  have stD' : Steps P (16*d.bits+24) ⟨e+3,m'⟩ ⟨e+47,mid⟩ := by
    have h44 := selectorTileDecode_length (e+3) (b.state+6)
    rw [h44] at stD
    exact stD
  have hreg (a : ℤ) (h₀ : 3 ≤ a) (h₁₁ : a ≤ 11) (hne : a ≠ 6) :
      nxt (b.state+a) = m (b.state+a) :=
    hfr _ (Or.inr (b.stateFrame _ (by omega) (by omega))) (by omega) (by omega) (by omega) (by omega)
      (by omega)
  have hstep (z : ℤ) :
      BitVec.ofInt w z + 1 = BitVec.ofInt w (z+1) :=
    (BitVec.ofInt_add z 1).symm
  refine ⟨nxt,?_,⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · have := steps_comp (steps_one' s0) (steps_comp stLd (steps_comp stD' (steps_comp stT
      (steps_one' sEnd))))
    rwa [show 1 + (1 + (16*d.bits+24 + (4 + 1))) = 16*d.bits+31 by omega] at this
  · rw [hst,h.reqPtr,hstep]
    congr 1
    omega
  · rw [h1,h.outPtr,hstep]
    congr 1
    omega
  · rw [h2',h.counter,hstep]
    congr 1
    omega
  · rw [hreg 3 (by decide) (by decide) (by decide),h.unit]
  · rw [hreg 4 (by decide) (by decide) (by decide)]
    exact h.jump
  · exact ⟨(hreg 7 (by decide) (by decide) (by decide)).trans h.division.divisor,
      (hreg 8 (by decide) (by decide) (by decide)).trans h.division.bits,
      (hreg 9 (by decide) (by decide) (by decide)).trans h.division.unit,
      (hreg 10 (by decide) (by decide) (by decide)).trans h.division.table,
      by rw [hreg 11 (by decide) (by decide) (by decide)]; exact h.division.jump⟩
  · intro k hk
    rw [hfr _ (Or.inr (b.requestFrame k hk)) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact h.request k hk
  · intro k hk
    have hs := b.sourceOutsideState k hk
    have ht := b.sourceOutsideResults k hk
    rw [hfr _ (Or.inr (b.sourceFrame k hk)) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact h.scaled k hk
  · intro k hk
    by_cases heq : k = j
    · subst k
      exact hval'
    · rw [hfr _ (Or.inr (b.resultFrame k (by omega))) (by omega) (by omega) (by omega) (by omega)
        (by omega)]
      exact h.output k (by omega)
  · have := ldB0.trans (steps_one' s0) (ldLd.trans stLd (hdec.trans stD' (ldT.trans stT ldEnd)))
    rwa [show 1 + (1 + (16*d.bits+24 + (4 + 1))) = 16*d.bits+31 by omega] at this

theorem batch_run {w : ℕ} {d : SelectorTileBatchReadDivisor w} (b : SelectorTileBatch d)
    {P : List EndStatement.Instr} {e : ℕ}
    (hcode : CodeAt P e (selectorTileBatchRead e b.state)) :
    ∀ (r j : ℕ), j + r = b.count → ∀ m : ℤ → BitVec w, b.Ready m j →
      OracleWordLoadsIn P (h2Low ∪ h2BatchRegion b) ((16*d.bits+31)*r+2) ⟨e,m⟩ := by
  intro r
  induction r with
  | zero =>
    intro j hj m h
    have hjc : j = b.count := by omega
    subst hjc
    have g0 : P.getD e .reject = .bltz (b.state+2) (e+2) := by
      have := hcode
      rw [batchRead_explicit] at this
      exact this.head
    have g1 : P.getD (e+1) .reject = .bltz (b.state+4) (e+52) := by
      have := hcode
      rw [batchRead_explicit] at this
      exact br_codeAt_getD this (i := 1) (by simp)
    have hc : ¬ (m (b.state+2)).toInt < 0 := by
      rw [h.counter]; simp
    have s0 : step P ⟨e,m⟩ = .inl ⟨e+1,m⟩ := by rw [br_step_bltz' g0, if_neg hc]
    have s1 : step P ⟨e+1,m⟩ = .inl ⟨e+52,m⟩ := by rw [br_step_bltz' g1, if_pos h.jump]
    have l0 : OracleWordLoadsIn P (h2Low ∪ h2BatchRegion b) 1 ⟨e,m⟩ :=
      OracleWordLoadsIn.one (fun i j h => by simp only [g0] at h; cases h)
    have l1 : OracleWordLoadsIn P (h2Low ∪ h2BatchRegion b) 1 ⟨e+1,m⟩ :=
      OracleWordLoadsIn.one (fun i j h => by simp only [g1] at h; cases h)
    simpa using l0.trans (steps_one' s0) l1
  | succ r ih =>
    intro j hj m h
    obtain ⟨next,hst,hnext,hld⟩ := batch_iter b hcode m j (by omega) h
    have := hld.trans hst (ih (j+1) (by omega) next hnext)
    rwa [show 16*d.bits+31 + ((16*d.bits+31)*r+2) = (16*d.bits+31)*(r+1)+2 by ring] at this

theorem frontierH2_C2L_batchRead_done : stub_pi% @APSPResearch.Frontier.frontierH2_C2L_batchRead.stmt := by
  intro w d b before after m h
  have hcode : CodeAt (before ++ selectorTileBatchRead before.length b.state ++ after) before.length
      (selectorTileBatchRead before.length b.state) := ⟨after, by simp⟩
  exact batch_run b hcode b.count 0 (by omega) m h


end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / C2L glue: the rectangular tile core (`frontierH2_C2L_core`)

Replays `selectorRectangularTileCore_continue` on exact runs: left transform, right transform,
pointwise pass, output transform. Each segment is covered by `H2C2LTransform` or
`H2C2LPointwise`; the runs come from `SelectorTilePhase.run` and
`selectorPointwiseFromDescriptor_continue` through `steps_of_segment`.
-/

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

/-- Exact run of one transform phase, with the postconditions used by the core. -/
private theorem phase_steps {w a b : ℕ} {c : SelectorGeneratorConfig w a b} (p : SelectorTilePhase c)
    (weight : Fin a → Fin b → ℤ) (input : ℕ → ℤ) (before : List EndStatement.Instr)
    (m : ℤ → BitVec w) (hs : p.StaticReady weight m) (hi : p.InputReady input m) :
    ∃ next, Steps (before ++ selectorTransformFromDescriptor before.length p.pointer) (p.fuel weight)
        ⟨before.length,m⟩ ⟨before.length+296,next⟩ ∧
      p.OutputReady weight input next ∧ (∀ x, p.Protected x → next x = m x) := by
  obtain ⟨next,hSteps,hQ⟩ := steps_of_segment (before := before)
    (seg := selectorTransformFromDescriptor before.length p.pointer) (F := p.fuel weight) (m := m)
    (Q := fun next => p.OutputReady weight input next ∧ (∀ x, p.Protected x → next x = m x))
    (fun after t => by
      obtain ⟨next,he,ho,hp,-,-⟩ := p.run weight input before after m t hs hi
      exact ⟨next,by simpa using he,ho,hp⟩)
  exact ⟨next,by simpa using hSteps,hQ⟩

theorem frontierH2_C2L_core_done : stub_pi% @APSPResearch.Frontier.frontierH2_C2L_core.stmt := by
  intro hT hP w i k j r cL cR cO pL pR pO f inputL inputR inputO before after m prodDesc
    leftOut rightOut prodOut prodLen hLeft hInputL hRightSetup hProducts hOutputSetup
  let left := fun t p => f.leftWeight t (finProdFinEquiv.symm p)
  let right := fun t p => f.rightWeight t (finProdFinEquiv.symm p)
  let output := fun p t => f.outputWeight (finProdFinEquiv.symm p) t
  have hw : 0 < w := by have := cL.wordWidth; omega
  let e := before.length
  let leftCode := selectorTransformFromDescriptor e pL.pointer
  let rightCode := selectorTransformFromDescriptor (e+296) pR.pointer
  let prodCode := selectorPointwiseFromDescriptor (e+592) prodDesc
  let outCode := selectorTransformFromDescriptor (e+610) pO.pointer
  let b₁ := before ++ leftCode
  let b₂ := b₁ ++ rightCode
  let b₃ := b₂ ++ prodCode
  let P := before ++ selectorRectangularTileCore e ⟨pL.pointer,pR.pointer,prodDesc,pO.pointer⟩ ++ after
  have hb₁ : b₁.length = e+296 := by simp [b₁,leftCode,e]
  have hb₂ : b₂.length = e+592 := by simp [b₂,hb₁,rightCode]
  have hb₃ : b₃.length = e+610 := by simp [b₃,hb₂,prodCode]
  have hP₀ : before ++ leftCode ++ (rightCode ++ prodCode ++ outCode ++ after) = P := by
    simp only [P,selectorRectangularTileCore,List.append_assoc,leftCode,rightCode,prodCode,outCode,e]
  have hP₁ : b₁ ++ selectorTransformFromDescriptor b₁.length pR.pointer ++
      (prodCode ++ outCode ++ after) = P := by
    rw [hb₁]
    simp only [P,b₁,selectorRectangularTileCore,List.append_assoc,leftCode,prodCode,
      outCode,e]
  have hP₂ : b₂ ++ selectorPointwiseFromDescriptor b₂.length prodDesc ++ (outCode ++ after) = P := by
    rw [hb₂]
    simp only [P,b₁,b₂,selectorRectangularTileCore,List.append_assoc,leftCode,rightCode,
      outCode,e]
  have hP₃ : b₃ ++ selectorTransformFromDescriptor b₃.length pO.pointer ++ after = P := by
    rw [hb₃]
    simp only [P,b₁,b₂,b₃,selectorRectangularTileCore,List.append_assoc,leftCode,rightCode,prodCode,
      e]
  -- left transform
  obtain ⟨mL,sL,hvalsL,hframeL⟩ := phase_steps pL left inputL before m hLeft hInputL
  have sL' : Steps P (pL.fuel left) ⟨e,m⟩ ⟨b₁.length,mL⟩ := by
    have := steps_append (rightCode ++ prodCode ++ outCode ++ after) sL
    rw [hP₀] at this
    rw [hb₁]
    exact this
  have cL' : OracleWordLoadsIn P (h2Low ∪ h2PhaseRegion pL) (pL.fuel left) ⟨e,m⟩ := by
    have := hT pL left inputL before (rightCode ++ prodCode ++ outCode ++ after) m hLeft hInputL
    rw [hP₀] at this
    exact this
  -- right transform
  obtain ⟨hstaticR,hinputR⟩ := hRightSetup mL hframeL
  obtain ⟨mR,sR,hvalsR,hframeR⟩ := phase_steps pR right inputR b₁ mL hstaticR hinputR
  have sR' : Steps P (pR.fuel right) ⟨b₁.length,mL⟩ ⟨b₂.length,mR⟩ := by
    have := steps_append (prodCode ++ outCode ++ after) sR
    rw [hP₁] at this
    rw [show b₂.length = b₁.length+296 by rw [hb₂,hb₁]]
    exact this
  have cR' : OracleWordLoadsIn P (h2Low ∪ h2PhaseRegion pR) (pR.fuel right) ⟨b₁.length,mL⟩ := by
    have := hT pR right inputR b₁ (prodCode ++ outCode ++ after) mL hstaticR hinputR
    rw [hP₁] at this
    exact this
  -- pointwise
  obtain ⟨hprod,hmul,hstaticO⟩ := hProducts mL mR hvalsL hframeL hvalsR hframeR
  have hlL : (8 : ℤ) ≤ leftOut := by exact_mod_cast hprod.leftLower
  have hlR : (8 : ℤ) ≤ rightOut := by exact_mod_cast hprod.rightLower
  have hlO : (8 : ℤ) ≤ prodOut := by exact_mod_cast hprod.outputLower
  have haL : (leftOut : ℤ)+prodLen ≤ prodOut ∨ (prodOut : ℤ)+prodLen ≤ leftOut :=
    hprod.leftApart.imp (by exact_mod_cast ·) (by exact_mod_cast ·)
  have haR : (rightOut : ℤ)+prodLen ≤ prodOut ∨ (prodOut : ℤ)+prodLen ≤ rightOut :=
    hprod.rightApart.imp (by exact_mod_cast ·) (by exact_mod_cast ·)
  obtain ⟨mP,sP,hvalsP,hframeP⟩ := steps_of_segment (before := b₂)
    (seg := selectorPointwiseFromDescriptor b₂.length prodDesc) (F := 10*prodLen+9) (m := mR)
    (Q := fun next => (∀ i : ℕ, i < prodLen →
        next ((prodOut : ℤ)+i) = mR ((leftOut : ℤ)+i)*mR ((rightOut : ℤ)+i)) ∧
      ∀ x : ℤ, (x < 0 ∨ 8 ≤ x) → (x < prodOut ∨ (prodOut : ℤ)+prodLen ≤ x) → next x = mR x)
    (fun after' t => by
      obtain ⟨next,he,hv,hf⟩ := selectorPointwiseFromDescriptor_continue b₂ after' mR prodDesc
        leftOut rightOut prodOut prodLen t hw hprod.descLower hprod.leftPtr hprod.rightPtr
        hprod.outputPtr hprod.count hprod.unit hprod.jump hlL hlR hlO hprod.leftWord hprod.rightWord
        hprod.outputWord haL haR
      exact ⟨next,by simpa using he,hv,hf⟩)
  have sP' : Steps P (10*prodLen+9) ⟨b₂.length,mR⟩ ⟨b₃.length,mP⟩ := by
    have := steps_append (outCode ++ after) sP
    rw [hP₂] at this
    rw [show b₃.length = b₂.length+(selectorPointwiseFromDescriptor b₂.length prodDesc).length by
      simp [hb₃,hb₂]]
    exact this
  have cP' : OracleWordLoadsIn P (h2Low ∪ h2PointwiseRegion prodDesc leftOut rightOut prodOut prodLen)
      (10*prodLen+9) ⟨b₂.length,mR⟩ := by
    have := hP b₂ (outCode ++ after) mR prodDesc leftOut rightOut prodOut prodLen hw
      (by exact_mod_cast hprod.descLower) hprod.leftPtr hprod.rightPtr hprod.outputPtr hprod.count
      hprod.unit hprod.jump hlL hlR hlO hprod.leftWord hprod.rightWord hprod.outputWord haL haR
    rw [hP₂] at this
    exact this
  -- output transform
  obtain ⟨hstaticO',hinO⟩ := hOutputSetup mR mP hstaticO
    (fun i hi => (hvalsP i hi).trans (hmul i hi)) (fun x hx => hframeP x (Or.inr hx))
  have cO' : OracleWordLoadsIn P (h2Low ∪ h2PhaseRegion pO) (pO.fuel output) ⟨b₃.length,mP⟩ := by
    have := hT pO output inputO b₃ after mP hstaticO' hinO
    rw [hP₃] at this
    exact this
  -- assemble
  let S := h2Low ∪ h2PhaseRegion pL ∪ h2PhaseRegion pR ∪ h2PhaseRegion pO ∪
    h2PointwiseRegion prodDesc leftOut rightOut prodOut prodLen
  have hAll : OracleWordLoadsIn P S
      (pL.fuel left + (pR.fuel right + ((10*prodLen+9) + pO.fuel output))) ⟨e,m⟩ :=
    (cL'.mono ?_).trans sL' ((cR'.mono ?_).trans sR' ((cP'.mono ?_).trans sP' (cO'.mono ?_)))
  · change OracleWordLoadsIn P S _ ⟨e,m⟩
    rw [show pL.fuel left + pR.fuel right + (10*prodLen+9) + pO.fuel output =
      pL.fuel left + (pR.fuel right + ((10*prodLen+9) + pO.fuel output)) by omega]
    exact hAll
  · rintro z (hz|hz)
    · exact Or.inl (Or.inl (Or.inl (Or.inl hz)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr hz)))
  · rintro z (hz|hz)
    · exact Or.inl (Or.inl (Or.inl (Or.inl hz)))
    · exact Or.inl (Or.inl (Or.inr hz))
  · rintro z (hz|hz)
    · exact Or.inl (Or.inl (Or.inl (Or.inl hz)))
    · exact Or.inr hz
  · rintro z (hz|hz)
    · exact Or.inl (Or.inl (Or.inl (Or.inl hz)))
    · exact Or.inl (Or.inr hz)


end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# C2L phase 10 (dispatch glue): `frontierH2_C2L_dispatch_done : H2C2LKernel → H2C2LDispatch`

Replays `selectorTileScheduledDispatch_fromCells` at the level of exact runs:
* prologue (5 instructions, no loads), exact via `steps_of_segment` on
  `selectorTileBatchDispatchInit_continue`;
* each row: head branch, the 22-instruction row relay (loads through the cursor, inside the
  descriptor table; `OracleWordLoadsIn.relayRegs`), the count test, the branch, then the kernel
  (`H2C2LKernel`, exact via `steps_of_segment` on `runRelayed`) or the skip, and the tail;
* the exit (two branches).
The loop invariant `H2Inv` is the `Prepared`/cursor part of the invariant of
`selectorTileScheduledDispatch_continue`.
-/

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

def h2RelayRegs : List ℤ := [20,55,56,57,58,59,60,61,62,63,64]

def h2RelayCode : List EndStatement.Instr :=
  h2RelayRegs.flatMap fun r => [.load r 77, .add 77 77 80]

def h2Pre : List EndStatement.Instr :=
  selectorTileBatchDispatchInit h2BaseCell h2CountCell ++ [.bltz 78 7,.bltz 79 1083]

def h2RawMid : List EndStatement.Instr := [.sub 31 31 31,.sub 31 31 60,.bltz 31 33,.bltz 79 1081]

def h2Post : List EndStatement.Instr := [.add 78 78 80,.bltz 79 5]

theorem h2Raw_split :
    h2Raw = h2Pre ++ h2RelayCode ++ h2RawMid ++ selectorTileRuntimeBatchScatter 33 ++ h2Post := by
  rfl

theorem h2RelayCode_eq : selectorBatchRowRelay = h2RelayCode := rfl

theorem codeAt_middle (A l B : List EndStatement.Instr) : CodeAt (A ++ l ++ B) A.length l :=
  ⟨B,by simp⟩

theorem h2Pre_length : h2Pre.length = 7 := rfl
theorem h2RelayCode_length : h2RelayCode.length = 22 := rfl
theorem h2Mid_length : h2RawMid.length = 4 := rfl

theorem h2Raw_codeInit : CodeAt h2Raw 0 (selectorTileBatchDispatchInit h2BaseCell h2CountCell) := by
  have h := codeAt_middle [] (selectorTileBatchDispatchInit h2BaseCell h2CountCell)
    ([.bltz 78 7,.bltz 79 1083] ++ h2RelayCode ++ h2RawMid ++ selectorTileRuntimeBatchScatter 33 ++ h2Post)
  rw [h2Raw_split]; simpa only [h2Pre,List.append_assoc,List.nil_append,List.length_nil] using h

theorem h2Raw_codeHead : CodeAt h2Raw 5 [.bltz 78 7,.bltz 79 1083] := by
  have h := codeAt_middle (selectorTileBatchDispatchInit h2BaseCell h2CountCell) [.bltz 78 7,.bltz 79 1083]
    (h2RelayCode ++ h2RawMid ++ selectorTileRuntimeBatchScatter 33 ++ h2Post)
  rw [h2Raw_split]
  simpa only [h2Pre,List.append_assoc] using h.cast_pos (show _ = 5 from rfl)

theorem h2Raw_codeRelay : CodeAt h2Raw 7 h2RelayCode := by
  have h := codeAt_middle h2Pre h2RelayCode (h2RawMid ++ selectorTileRuntimeBatchScatter 33 ++ h2Post)
  rw [h2Raw_split]
  exact (by simpa only [List.append_assoc] using h : CodeAt _ _ _).cast_pos h2Pre_length

theorem h2Raw_codeMid : CodeAt h2Raw 29 h2RawMid := by
  have h := codeAt_middle (h2Pre ++ h2RelayCode) h2RawMid (selectorTileRuntimeBatchScatter 33 ++ h2Post)
  rw [h2Raw_split]
  exact (by simpa only [List.append_assoc] using h : CodeAt _ _ _).cast_pos
    (by rw [List.length_append,h2Pre_length,h2RelayCode_length])

theorem h2Raw_codePost : CodeAt h2Raw 1081 h2Post := by
  have h := codeAt_middle (h2Pre ++ h2RelayCode ++ h2RawMid ++ selectorTileRuntimeBatchScatter 33) h2Post []
  rw [h2Raw_split]
  exact (by simpa only [List.append_nil] using h : CodeAt _ _ _).cast_pos
    (by simp only [List.length_append,h2Pre_length,h2RelayCode_length,h2Mid_length,
      selectorTileRuntimeBatchScatter_length])

theorem steps_bltz_any {w : ℕ} {P rest : List EndStatement.Instr} {pc l : ℕ} {c : ℤ} (m : ℤ → BitVec w)
    (hcode : CodeAt P pc (.bltz c l :: rest)) :
    Steps P 1 ⟨pc,m⟩ ⟨if (m c).toInt < 0 then l else pc+1,m⟩ :=
  ⟨_,by unfold step; rw [hcode.head],rfl⟩

/-- An exact run with covered loads. -/
def H2Seg {w : ℕ} (P : List EndStatement.Instr) (S : Set ℤ) (n : ℕ) (c c' : Cfg w) : Prop :=
  Steps P n c c' ∧ OracleWordLoadsIn P S n c

theorem H2Seg.trans {w : ℕ} {P : List EndStatement.Instr} {S : Set ℤ} {n n' : ℕ} {c c' c'' : Cfg w}
    (h : H2Seg P S n c c') (h' : H2Seg P S n' c' c'') : H2Seg P S (n+n') c c'' :=
  ⟨h.1.trans h'.1,h.2.trans h.1 h'.2⟩

theorem H2Seg.cast {w : ℕ} {P : List EndStatement.Instr} {S : Set ℤ} {n n' : ℕ} {c c' : Cfg w}
    (h : H2Seg P S n c c') (hn : n = n') : H2Seg P S n' c c' := hn ▸ h

/-- A branch step. -/
theorem H2Seg.bltz {w : ℕ} {P rest : List EndStatement.Instr} {S : Set ℤ} {pc l : ℕ} {c : ℤ}
    (m : ℤ → BitVec w) (hcode : CodeAt P pc (.bltz c l :: rest)) :
    H2Seg P S 1 ⟨pc,m⟩ ⟨if (m c).toInt < 0 then l else pc+1,m⟩ :=
  ⟨steps_bltz_any m hcode,OracleWordLoadsIn.one fun i j h => by
    rw [hcode.head] at h; cases h⟩

/-- A straight-line block without loads. -/
theorem H2Seg.noLoads {w : ℕ} {P : List EndStatement.Instr} {S : Set ℤ} (l : List EndStatement.Instr)
    (pc : ℕ) (m : ℤ → BitVec w) (hcode : CodeAt P pc l) (hl : ∀ i ∈ l, Straight i)
    (hno : ∀ i ∈ l, ∀ a b, i ≠ .load a b) :
    H2Seg P S l.length ⟨pc,m⟩ ⟨pc+l.length,effects l m⟩ :=
  ⟨steps_straight l pc m hcode hl,OracleWordLoadsIn.straight l pc m hcode hl
    (fun _k _ i j hk => absurd rfl (hno _ (List.mem_of_getElem? hk) i j))⟩

/-! ## Pieces of one round -/

theorem h2_relaySeg {w : ℕ} (hw : 0 < w) (S : Set ℤ) (M : ℤ → BitVec w) (row : ℤ)
    (hrow : 81 ≤ row) (htop : row+11 < (2 : ℤ)^(w-1))
    (h77 : M 77 = BitVec.ofInt w row) (h80 : M 80 = 1) (hS : Set.Ico row (row+11) ⊆ S) :
    ∃ relayed, H2Seg h2Raw S 22 ⟨7,M⟩ ⟨29,relayed⟩ ∧
      relayed 77 = BitVec.ofInt w (row+11) ∧ relayed 20 = M row ∧
      (∀ k : Fin 10, relayed (55+k.val) = M (row+k.val+1)) ∧
      (∀ z : ℤ, z ≠ 77 → z ≠ 20 → (z < 55 ∨ 65 ≤ z) → relayed z = M z) := by
  obtain ⟨relayed,hSteps,h1,h2,h3,h4⟩ := steps_of_segment (before := h2Pre) (seg := h2RelayCode)
    (F := 22) (m := M) (Q := fun next => next 77 = BitVec.ofInt w (row+11) ∧ next 20 = M row ∧
      (∀ k : Fin 10, next (55+k.val) = M (row+k.val+1)) ∧
      (∀ z : ℤ, z ≠ 77 → z ≠ 20 → (z < 55 ∨ 65 ≤ z) → next z = M z)) (fun after t => by
      obtain ⟨next,he,q⟩ := selectorBatchRowRelay_continue h2Pre after M row t hw hrow htop h77 h80
      rw [h2RelayCode_eq] at he
      exact ⟨next,by rw [h2RelayCode_length]; exact he,q⟩)
  have hSteps' := steps_append (h2RawMid ++ selectorTileRuntimeBatchScatter 33 ++ h2Post) hSteps
  rw [h2Pre_length,h2RelayCode_length] at hSteps'
  have hProg : h2Pre ++ h2RelayCode ++ (h2RawMid ++ selectorTileRuntimeBatchScatter 33 ++ h2Post) = h2Raw := by
    rw [h2Raw_split]; simp only [List.append_assoc]
  rw [hProg] at hSteps'
  have hLoads := OracleWordLoadsIn.relayRegs h2RelayRegs (by decide) 7 M row h2Raw_codeRelay hw
    (by omega) (by simpa [h2RelayRegs] using htop) h77 h80
  refine ⟨relayed,⟨hSteps',?_⟩,h1,h2,h3,h4⟩
  exact (hLoads.mono (fun z hz => hS (by simpa [h2RelayRegs] using hz)) :)

theorem h2_kernelSeg {w : ℕ} (hK : H2C2LKernel) (S : Set ℤ) (J : SelectorTileScheduledJob w)
    (M ready : ℤ → BitVec w) (row : ℤ) (hP : J.Prepared M row)
    (hR : SelectorTileBatchRowReady M ready row) (hS : h2JobRegion J row ⊆ S) :
    ∃ out, H2Seg h2Raw S J.fuel ⟨33,ready⟩ ⟨1081,out⟩ ∧ SelectorTileBatchControlFrame ready out ∧
      (∀ z : ℤ, 81 ≤ z → J.b.RuntimeCallerCell J.p.start z →
        out z = M z + BitVec.ofInt w (J.contribution z)) := by
  have hb : (h2Pre ++ h2RelayCode ++ h2RawMid).length = 33 := by
    simp only [List.length_append,h2Pre_length,h2RelayCode_length,h2Mid_length]
  obtain ⟨out,hSteps,hctl,hout⟩ := steps_of_segment (before := h2Pre ++ h2RelayCode ++ h2RawMid)
    (seg := selectorTileRuntimeBatchScatter 33) (F := J.fuel) (m := ready)
    (Q := fun out => SelectorTileBatchControlFrame ready out ∧
      (∀ z : ℤ, 81 ≤ z → J.b.RuntimeCallerCell J.p.start z →
        out z = M z + BitVec.ofInt w (J.contribution z))) (fun after t => by
      obtain ⟨next,he,hc,ho,-⟩ := J.runRelayed (h2Pre ++ h2RelayCode ++ h2RawMid) after M ready row t hP hR
      rw [hb] at he
      rw [hb,selectorTileRuntimeBatchScatter_length]
      exact ⟨next,he,hc,ho⟩)
  have hSteps' := steps_append h2Post hSteps
  rw [hb,selectorTileRuntimeBatchScatter_length,← h2Raw_split] at hSteps'
  have hLoads := hK J (h2Pre ++ h2RelayCode ++ h2RawMid) h2Post M ready row hP hR
  rw [hb,← h2Raw_split] at hLoads
  exact ⟨out,⟨hSteps',hLoads.mono hS⟩,hctl,hout⟩

theorem h2_tailSeg {w : ℕ} (S : Set ℤ) (out : ℤ → BitVec w) (hjump : (out 79).toInt < 0) :
    H2Seg h2Raw S 2 ⟨1081,out⟩ ⟨5,selectorBatchAdvance out⟩ := by
  have h1 := H2Seg.noLoads (S := S) [.add 78 78 80] 1081 out
    (h2Raw_codePost.left (l₁ := [.add 78 78 80]) (l₂ := [.bltz 79 5])) (by simp [Straight])
    (by simp)
  have hAdv : effects [EndStatement.Instr.add 78 78 80] out = selectorBatchAdvance out := rfl
  rw [hAdv] at h1
  have h79 : (selectorBatchAdvance out 79).toInt < 0 := by
    rw [selectorBatchAdvance,Function.update_of_ne (by decide : (79 : ℤ) ≠ 78)]; exact hjump
  have h2 := H2Seg.bltz (S := S) (selectorBatchAdvance out)
    (h2Raw_codePost.right (l₁ := [.add 78 78 80]) (l₂ := [.bltz 79 5]))
  simp only [h79,ite_true] at h2
  exact h1.trans h2

/-! ## One round -/

/-- Loop invariant at the head (pc 5) before row `j`. -/
def H2Inv {w : ℕ} (jobs : ℕ → SelectorTileScheduledJob w) (base : ℤ) (total j : ℕ)
    (M : ℤ → BitVec w) : Prop :=
  (∀ k, j ≤ k → k < total → (jobs k).Prepared M (base+11*(k : ℤ))) ∧
    SelectorTileBatchDispatchCursor M base total j

theorem h2_inv_step {w : ℕ} {jobs : ℕ → SelectorTileScheduledJob w} {base : ℤ} {total j : ℕ}
    {M out : ℤ → BitVec w} (hInv : H2Inv jobs base total j M)
    (hkeep : ∀ k, j < k → k < total → ∀ z, (jobs k).ReadCell (base+11*(k : ℤ)) z → out z = M z)
    (h77 : out 77 = BitVec.ofInt w (base+11*(j : ℤ)+11))
    (h78 : out 78 = M 78) (h79 : out 79 = M 79) (h80 : out 80 = M 80)
    (hHigh : ∀ k, j < k → k < total → ∀ z, (jobs k).ReadCell (base+11*(k : ℤ)) z → 81 ≤ z) :
    H2Inv jobs base total (j+1) (selectorBatchAdvance out) := by
  have hc := hInv.2
  refine ⟨fun k hk hk' => (hInv.1 k (by omega) hk').transport fun z hz => ?_,⟨?_,?_,?_,?_⟩⟩
  · have := hHigh k (by omega) hk' z hz
    rw [selectorBatchAdvance,Function.update_of_ne (by omega)]
    exact hkeep k (by omega) hk' z hz
  · rw [selectorBatchAdvance,Function.update_of_ne (by decide : (77 : ℤ) ≠ 78),h77]
    congr 1
    push_cast
    ring
  · rw [selectorBatchAdvance,Function.update_self,h78,h80,hc.remaining,hc.unit,
      ← show BitVec.ofInt w 1 = 1 from rfl,← BitVec.ofInt_add]
    congr 1
    push_cast
    ring
  · rw [selectorBatchAdvance,Function.update_of_ne (by decide : (79 : ℤ) ≠ 78),h79]
    exact hc.jump
  · rw [selectorBatchAdvance,Function.update_of_ne (by decide : (80 : ℤ) ≠ 78),h80]
    exact hc.unit

theorem h2_round {w : ℕ} (hK : H2C2LKernel) (hw : 0 < w) (jobs : ℕ → SelectorTileScheduledJob w)
    (base : ℤ) (total : ℕ) (tracked : Set ℤ) (layout : SelectorTileScheduledLayout jobs base total tracked)
    (j : ℕ) (hj : j < total) (M : ℤ → BitVec w) (hInv : H2Inv jobs base total j M) :
    ∃ M', H2Seg h2Raw (h2Footprint jobs total base tracked)
        (selectorBatchDispatchCharge (jobs j).b.count (jobs j).fuel) ⟨5,M⟩ ⟨5,M'⟩ ∧
      H2Inv jobs base total (j+1) M' := by
  set S := h2Footprint jobs total base tracked with hSdef
  set row := base+11*(j : ℤ) with hrowDef
  set J := jobs j with hJ
  have hP : J.Prepared M row := hInv.1 j le_rfl hj
  have hc := hInv.2
  have hBase := layout.baseLower
  have hTop := layout.tableTop
  have hpos : (0 : ℤ) < 2^(w-1) := by positivity
  have hTotal : (total : ℤ) < 2^(w-1) := by omega
  have h78neg : (M 78).toInt < 0 := by
    rw [hc.remaining,BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]
    omega
  -- head
  have hHead := H2Seg.bltz (S := S) M h2Raw_codeHead
  simp only [h78neg,ite_true] at hHead
  -- relay
  obtain ⟨relayed,hRelay,r77,r20,rmail,rframe⟩ := h2_relaySeg hw S M row (by omega) (by omega)
    hc.cursor hc.unit (fun z hz => by
      simp only [Set.mem_Ico] at hz
      exact Or.inl (Or.inl (Or.inr ⟨by omega,by omega⟩)))
  -- test
  have hTest := H2Seg.noLoads (S := S) [.sub 31 31 31,.sub 31 31 60] 29 relayed
    (h2Raw_codeMid.left (l₁ := [.sub 31 31 31,.sub 31 31 60]) (l₂ := [.bltz 31 33,.bltz 79 1081]))
    (by simp [Straight]) (by simp)
  set ready := effects [EndStatement.Instr.sub 31 31 31,.sub 31 31 60] relayed with hready
  have hready31 : ready 31 = -relayed 60 := by
    simp [hready,effects,effect]
  have hreadyOther (z : ℤ) (hz : z ≠ 31) : ready z = relayed z := by
    simp [hready,effects,effect,hz]
  have hRR : SelectorTileBatchRowReady M ready row := by
    refine ⟨(hreadyOther 77 (by decide)).trans r77,(hreadyOther 20 (by decide)).trans r20,
      fun k => (hreadyOther _ (by omega)).trans (rmail k),fun z h77 h20 h31 hz => ?_⟩
    exact (hreadyOther z h31).trans (rframe z h77 h20 hz)
  have hctl (x : ℤ) (hl : 78 ≤ x) (hh : x ≤ 80) : ready x = M x :=
    hRR.frame x (by omega) (by omega) (by omega) (Or.inr (by omega))
  have hcount : (ready 31).toInt = -(J.b.count : ℤ) := by
    have h60 : relayed 60 = M (row+6) := by
      have := rmail ⟨5,by decide⟩
      simpa [show row+5+1 = row+6 by ring] using this
    have hle := J.batchCount_le_word
    rw [hready31,h60,selectorTileBatchRowWords_count hP.descriptor,← BitVec.ofInt_neg,
      BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]
  have hBranchCode := h2Raw_codeMid.right (l₁ := [.sub 31 31 31,.sub 31 31 60])
    (l₂ := [.bltz 31 33,.bltz 79 1081])
  have hBranch := H2Seg.bltz (S := S) ready hBranchCode
  have hj79 : (M 79).toInt < 0 := hc.jump
  -- keep facts for later rows
  have hHigh : ∀ k, j < k → k < total → ∀ z, (jobs k).ReadCell (base+11*(k : ℤ)) z → 81 ≤ z :=
    fun k _ hk' z hz => layout.futureHigh k hk' z hz
  have hPre : H2Seg h2Raw S (1+22+2) ⟨5,M⟩ ⟨31,ready⟩ := (hHead.trans hRelay).trans hTest
  by_cases hn : J.b.count = 0
  · -- empty row
    have hnot : ¬ (ready 31).toInt < 0 := by rw [hcount,hn]; simp
    simp only [hnot,ite_false] at hBranch
    have hSkip := H2Seg.bltz (S := S) ready hBranchCode.tail
    have hr79 : (ready 79).toInt < 0 := by rw [hctl 79 (by decide) (by decide)]; exact hj79
    simp only [hr79,ite_true] at hSkip
    have hTail := h2_tailSeg S ready hr79
    refine ⟨_,((((hPre.trans hBranch).trans hSkip).trans hTail).cast ?_),?_⟩
    · simp [selectorBatchDispatchCharge,hn]
    · refine h2_inv_step hInv (fun k hjk hk z hz => ?_) ((hreadyOther 77 (by decide)).trans
        (by rw [r77])) (hctl 78 (by decide) (by decide)) (hctl 79 (by decide) (by decide))
        (hctl 80 (by decide) (by decide)) hHigh
      have := hHigh k hjk hk z hz
      exact hRR.frame z (by omega) (by omega) (by omega) (Or.inr (by omega))
  · -- nonempty row
    have hneg : (ready 31).toInt < 0 := by rw [hcount]; omega
    simp only [hneg,ite_true] at hBranch
    have hJS : h2JobRegion J row ⊆ S := by
      rintro z (hz | hz)
      · exact Or.inl (Or.inl (Or.inl hz))
      · exact Or.inr ⟨j,hj,hz⟩
    obtain ⟨out,hKer,hframe,hout⟩ := h2_kernelSeg hK S J M ready row hP hRR hJS
    have ho (x : ℤ) (hl : 78 ≤ x) (hh : x ≤ 80) : out x = M x :=
      (hframe x (by omega) hh).trans (hctl x hl hh)
    have ho79 : (out 79).toInt < 0 := by rw [ho 79 (by decide) (by decide)]; exact hj79
    have hTail := h2_tailSeg S out ho79
    refine ⟨_,((((hPre.trans hBranch).trans hKer).trans hTail).cast ?_),?_⟩
    · simp [selectorBatchDispatchCharge,hn]; omega
    · refine h2_inv_step hInv (fun k hjk hk z hz => ?_)
        ((hframe 77 (by decide) (by decide)).trans ((hreadyOther 77 (by decide)).trans
          (by rw [r77])))
        (ho 78 (by decide) (by decide)) (ho 79 (by decide) (by decide))
        (ho 80 (by decide) (by decide)) hHigh
      have hzHigh := hHigh k hjk hk z hz
      obtain ⟨hcell,htarget⟩ := layout.futureProtected j k hjk hk hn z hz
      rw [hout z hzHigh hcell,J.contribution_eq_zero z htarget]
      simp

/-! ## The whole run -/

theorem h2_rounds {w : ℕ} (hK : H2C2LKernel) (hw : 0 < w) (jobs : ℕ → SelectorTileScheduledJob w)
    (base : ℤ) (total : ℕ) (tracked : Set ℤ) (layout : SelectorTileScheduledLayout jobs base total tracked) :
    ∀ r j (M : ℤ → BitVec w), j+r = total → H2Inv jobs base total j M →
      ∃ M', H2Seg h2Raw (h2Footprint jobs total base tracked)
        ((∑ k ∈ Finset.Ico j total, selectorBatchDispatchCharge (jobs k).b.count (jobs k).fuel)+2)
        ⟨5,M⟩ ⟨1083,M'⟩ := by
  intro r
  induction r with
  | zero =>
    intro j M hj hInv
    obtain rfl : j = total := by omega
    have hc := hInv.2
    have hpos : (0 : ℤ) < 2^(w-1) := by positivity
    have h78 : ¬ (M 78).toInt < 0 := by
      rw [hc.remaining,BitVec.toInt_ofInt_eq_self hw (by simp) (by simp)]
      simp
    have h1 := H2Seg.bltz (S := h2Footprint jobs j base tracked) M h2Raw_codeHead
    simp only [h78,ite_false] at h1
    have h2 := H2Seg.bltz (S := h2Footprint jobs j base tracked) M h2Raw_codeHead.tail
    simp only [hc.jump,ite_true] at h2
    exact ⟨M,(h1.trans h2).cast (by simp)⟩
  | succ r ih =>
    intro j M hj hInv
    have hlt : j < total := by omega
    obtain ⟨M',hRound,hInv'⟩ := h2_round hK hw jobs base total tracked layout j hlt M hInv
    obtain ⟨M'',hRest⟩ := ih (j+1) M' (by omega) hInv'
    refine ⟨M'',(hRound.trans hRest).cast ?_⟩
    rw [Finset.sum_eq_sum_Ico_succ_bot hlt]
    ring

/-- (C2L-dispatch) -/
theorem frontierH2_C2L_dispatch_done (hK : H2C2LKernel) : H2C2LDispatch := by
  intro w hw jobs base total tracked layout m hb hc hPrep
  set S := h2Footprint jobs total base tracked
  have hBase : h2BaseCell < 77 ∨ 80 < h2BaseCell := Or.inr (by simp [h2BaseCell])
  have hCount : h2CountCell < 77 ∨ 80 < h2CountCell := Or.inr (by simp [h2CountCell])
  obtain ⟨ready,hSteps,hcur,hframe⟩ := steps_of_segment (before := [])
    (seg := selectorTileBatchDispatchInit h2BaseCell h2CountCell) (F := 5) (m := m)
    (Q := fun next => SelectorTileBatchDispatchCursor next base total 0 ∧
      (∀ z : ℤ, z < 77 ∨ 80 < z → next z = m z)) (fun after t => by
      obtain ⟨next,he,q⟩ := selectorTileBatchDispatchInit_continue [] after m h2BaseCell h2CountCell
        base total t hw hBase hCount hb hc
      exact ⟨next,by simpa using he,q⟩)
  have hSteps' := steps_append
    ([.bltz 78 7,.bltz 79 1083] ++ h2RelayCode ++ h2RawMid ++ selectorTileRuntimeBatchScatter 33 ++ h2Post) hSteps
  have hProg : [] ++ selectorTileBatchDispatchInit h2BaseCell h2CountCell ++
      ([.bltz 78 7,.bltz 79 1083] ++ h2RelayCode ++ h2RawMid ++ selectorTileRuntimeBatchScatter 33 ++ h2Post) =
      h2Raw := by
    rw [h2Raw_split]; simp only [h2Pre,List.append_assoc,List.nil_append]
  rw [hProg] at hSteps'
  have hInitCode : selectorTileBatchDispatchInit h2BaseCell h2CountCell =
      [.one 80,.sub 79 79 79,.sub 78 79 101,.add 77 100 79,.sub 79 79 80] := rfl
  have hInitLoads := (H2Seg.noLoads (S := S) (selectorTileBatchDispatchInit h2BaseCell h2CountCell) 0 m
    h2Raw_codeInit (by rw [hInitCode]; simp [Straight]) (by rw [hInitCode]; simp)).2
  have hPro : H2Seg h2Raw S 5 ⟨0,m⟩ ⟨5,ready⟩ := ⟨by simpa using hSteps',hInitLoads⟩
  have hInv0 : H2Inv jobs base total 0 ready := by
    refine ⟨fun k _ hk => (hPrep k hk).transport fun z hz => ?_,hcur⟩
    have := layout.futureHigh k hk z hz
    exact hframe z (Or.inr (by omega))
  obtain ⟨M',hAll⟩ := h2_rounds hK hw jobs base total tracked layout total 0 ready (by omega) hInv0
  have := (hPro.trans hAll).2
  rw [Nat.Ico_zero_eq_range,show ∀ x : ℕ, 5+(x+2) = 7+x from fun x => by omega] at this
  exact this

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# C2L phase 9 (kernel glue): `frontierH2_C2L_kernel_done`

Replays `SelectorTileScheduledJob.runRelayed` (→ `runBatchScatterRuntime` → `runBatchRuntime`)
on exact runs. The kernel `selectorTileRuntimeBatchScatter e` is split into
relay (26) · prepare-and-gather (31) · tile core (906) · batch read (52) · mailbox scatter (33).
The first three runs are exact through `steps_of_segment` on `relay_packed`,
`selectorTilePrepareAndGather_continue` and `selectorRectangularTileCore_layout_continue`; the run up
to the scatter is exact through `runBatchRuntime`. Each segment's loads come from the leaf/glue
coverage statements and are placed in `h2JobRegion`.
-/

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

/-- A coverage statement plus a continuation lemma give an exact covered run of a segment. -/
theorem h2k_seg {w : ℕ} {P B seg A : List EndStatement.Instr} (hP : B ++ seg ++ A = P)
    {S : Set ℤ} {F : ℕ} {m : ℤ → BitVec w} {Q : (ℤ → BitVec w) → Prop}
    (hcont : ∀ after t, ∃ next, EndStatement.exec (B ++ seg ++ after) (t+F) B.length m =
      EndStatement.exec (B ++ seg ++ after) t (B.length+seg.length) next ∧ Q next)
    (hload : OracleWordLoadsIn (B ++ seg ++ A) S F ⟨B.length,m⟩) :
    ∃ next, H2Seg P S F ⟨B.length,m⟩ ⟨B.length+seg.length,next⟩ ∧ Q next := by
  obtain ⟨next,hs,hq⟩ := steps_of_segment hcont
  subst hP
  exact ⟨next,⟨steps_append A hs,hload⟩,hq⟩

/-! ## Regions -/

/-- The arena cells of one job (the arena clause of `h2JobRegion`). -/
def h2ArenaCells (p : SelectorTileArena) : Set ℤ := {z | (p.start : ℤ) ≤ z ∧ z ≤ p.endAddress}

private theorem h2k_pairs_lt {a b : ℕ} (i : Fin a) (j : Fin b) : i.val*b+j.val < a*b := by
  have hi : i.val+1 ≤ a := i.isLt
  have hh := Nat.mul_le_mul_right b hi
  rw [Nat.add_mul,one_mul] at hh
  have hj := j.isLt
  omega

theorem h2EvalRegion_sub {w a b : ℕ} (c : SelectorGeneratorConfig w a b)
    (fp : SelectorTransformFootprint c) (lo hi : ℤ)
    (hIn : lo ≤ fp.inputLo ∧ (fp.inputHi : ℤ) ≤ hi)
    (hCoef : lo ≤ c.coefficient ∧ c.coefficient+((a*b : ℕ) : ℤ) ≤ hi)
    (hWork : lo ≤ fp.workLo ∧ (fp.workHi : ℤ) ≤ hi)
    (hTab : lo ≤ c.power ∧ c.offset+c.depth ≤ hi)
    (hStack : lo ≤ c.stack ∧ c.records+6*(1+2*(b : ℤ))*(SelectorBuildTask.visitFuel a b c.depth) ≤ hi)
    (hZero : lo ≤ c.zero ∧ c.zero ≤ hi) (hTemp : lo ≤ c.temp ∧ c.temp ≤ hi) :
    h2EvalRegion c fp ⊆ Set.Icc lo hi := by
  intro z hz
  simp only [h2EvalRegion,Set.mem_union,Set.mem_Ico,Set.mem_ofPred_eq,Set.mem_insert_iff,
    Set.mem_singleton_iff] at hz
  rcases hz with ((((hz|⟨i,j,rfl⟩)|hz)|hz)|hz)|hz|hz
  · exact ⟨by omega,by omega⟩
  · have := h2k_pairs_lt i j
    have h' : ((i.val*b+j.val : ℕ) : ℤ) < ((a*b : ℕ) : ℤ) := by exact_mod_cast this
    push_cast at h' hCoef
    have h0 : (0 : ℤ) ≤ (i.val : ℤ)*b := by positivity
    constructor <;> omega
  · exact ⟨by omega,by omega⟩
  · exact ⟨by omega,by omega⟩
  · exact ⟨by omega,by omega⟩
  · exact ⟨by omega,by omega⟩
  · exact ⟨by omega,by omega⟩

/-- The arena's address chain, unfolded to its definition. -/
macro "h2k_arena" : tactic => `(tactic| ((try simp only [SelectorTileArena.endAddress,SelectorTileArena.records,
  SelectorTileArena.stack,SelectorTileArena.offset,SelectorTileArena.space,SelectorTileArena.power,
  SelectorTileArena.outputWork,SelectorTileArena.products,SelectorTileArena.rightWork,
  SelectorTileArena.leftWork,SelectorTileArena.rightInput,SelectorTileArena.leftInput,
  SelectorTileMetadataLayout.limit,SelectorTileArena.metadata,SelectorTileArena.outCoef,
  SelectorTileArena.rightCoef,SelectorTileArena.leftCoef,SelectorTileArena.zero,SelectorTileArena.temp,
  SelectorTileArena.reserve]) <;> omega))

private theorem h2k_traceEnd (a b n base : ℕ) :
    base+selectorTraceOffset a b n+a^n = base+selectorTraceSpace a b n := by
  cases n <;> simp [selectorTraceSpace,selectorTraceOffset,Nat.add_assoc]

theorem h2_leftPhaseRegion {w : ℕ} (p : SelectorTileArena) (h : p.Fits w) :
    h2PhaseRegion (p.leftPhase h) ⊆ h2ArenaCells p := by
  rintro z (hz|hz)
  · have hd : (p.leftPhase h).descriptor = p.metadata.start+1 := rfl
    simp only [Set.mem_Ico,hd] at hz
    have h1 : p.start ≤ p.metadata.start := by h2k_arena
    have h2 : p.metadata.start+15 ≤ p.endAddress := by h2k_arena
    exact ⟨by push_cast at hz; omega,by push_cast at hz; omega⟩
  · have e1 : (p.leftConfig h).coefficient = ((p.leftCoef : ℕ) : ℤ) := rfl
    have e2 : (p.leftConfig h).power = ((p.power : ℕ) : ℤ) := rfl
    have e3 : (p.leftConfig h).offset = ((p.offset : ℕ) : ℤ) := rfl
    have e4 : (p.leftConfig h).depth = p.depth := rfl
    have e5 : (p.leftConfig h).stack = ((p.stack : ℕ) : ℤ) := rfl
    have e6 : (p.leftConfig h).records = ((p.records : ℕ) : ℤ) := rfl
    have e7 : (p.leftConfig h).zero = ((p.start : ℕ) : ℤ) := rfl
    have e8 : (p.leftConfig h).temp = ((p.start+1 : ℕ) : ℤ) := rfl
    have f1 : (p.leftPhase h).footprint.inputLo = p.leftInput := rfl
    have f2 : (p.leftPhase h).footprint.inputHi = p.leftInput+p.leftWidth^p.depth := rfl
    have f3 : (p.leftPhase h).footprint.workLo = p.leftWork := rfl
    have f4 : (p.leftPhase h).footprint.workHi = p.leftWork+selectorTraceSpace p.rank p.leftWidth p.depth := rfl
    refine h2EvalRegion_sub _ _ p.start p.endAddress ?_ ?_ ?_ ?_ ?_ ?_ ?_ hz <;>
      (try simp only [e1,e2,e3,e4,e5,e6,e7,e8,f1,f2,f3,f4]) <;> constructor <;> norm_cast <;> h2k_arena

theorem h2_rightPhaseRegion {w : ℕ} (p : SelectorTileArena) (h : p.Fits w) :
    h2PhaseRegion (p.rightPhase h) ⊆ h2ArenaCells p := by
  rintro z (hz|hz)
  · have hd : (p.rightPhase h).descriptor = p.metadata.start+16 := rfl
    simp only [Set.mem_Ico,hd] at hz
    have h1 : p.start ≤ p.metadata.start := by h2k_arena
    have h2 : p.metadata.start+30 ≤ p.endAddress := by h2k_arena
    exact ⟨by push_cast at hz; omega,by push_cast at hz; omega⟩
  · have e1 : (p.rightConfig h).coefficient = ((p.rightCoef : ℕ) : ℤ) := rfl
    have e2 : (p.rightConfig h).power = ((p.power : ℕ) : ℤ) := rfl
    have e3 : (p.rightConfig h).offset = ((p.offset : ℕ) : ℤ) := rfl
    have e4 : (p.rightConfig h).depth = p.depth := rfl
    have e5 : (p.rightConfig h).stack = ((p.stack : ℕ) : ℤ) := rfl
    have e6 : (p.rightConfig h).records = ((p.records : ℕ) : ℤ) := rfl
    have e7 : (p.rightConfig h).zero = ((p.start : ℕ) : ℤ) := rfl
    have e8 : (p.rightConfig h).temp = ((p.start+1 : ℕ) : ℤ) := rfl
    have f1 : (p.rightPhase h).footprint.inputLo = p.rightInput := rfl
    have f2 : (p.rightPhase h).footprint.inputHi = p.rightInput+p.rightWidth^p.depth := rfl
    have f3 : (p.rightPhase h).footprint.workLo = p.rightWork := rfl
    have f4 : (p.rightPhase h).footprint.workHi = p.rightWork+selectorTraceSpace p.rank p.rightWidth p.depth := rfl
    refine h2EvalRegion_sub _ _ p.start p.endAddress ?_ ?_ ?_ ?_ ?_ ?_ ?_ hz <;>
      (try simp only [e1,e2,e3,e4,e5,e6,e7,e8,f1,f2,f3,f4]) <;> constructor <;> norm_cast <;> h2k_arena

theorem h2_outputPhaseRegion {w : ℕ} (p : SelectorTileArena) (h : p.Fits w) :
    h2PhaseRegion (p.outputPhase h) ⊆ h2ArenaCells p := by
  rintro z (hz|hz)
  · have hd : (p.outputPhase h).descriptor = p.metadata.start+37 := rfl
    simp only [Set.mem_Ico,hd] at hz
    have h1 : p.start ≤ p.metadata.start := by h2k_arena
    have h2 : p.metadata.start+51 ≤ p.endAddress := by h2k_arena
    exact ⟨by push_cast at hz; omega,by push_cast at hz; omega⟩
  · have e1 : (p.outputConfig h).coefficient = ((p.outCoef : ℕ) : ℤ) := rfl
    have e2 : (p.outputConfig h).power = ((p.power : ℕ) : ℤ) := rfl
    have e3 : (p.outputConfig h).offset = ((p.offset : ℕ) : ℤ) := rfl
    have e4 : (p.outputConfig h).depth = p.depth := rfl
    have e5 : (p.outputConfig h).stack = ((p.stack : ℕ) : ℤ) := rfl
    have e6 : (p.outputConfig h).records = ((p.records : ℕ) : ℤ) := rfl
    have e7 : (p.outputConfig h).zero = ((p.start : ℕ) : ℤ) := rfl
    have e8 : (p.outputConfig h).temp = ((p.start+1 : ℕ) : ℤ) := rfl
    have f1 : (p.outputPhase h).footprint.inputLo = p.products := rfl
    have f2 : (p.outputPhase h).footprint.inputHi = p.products+p.rank^p.depth := rfl
    have f3 : (p.outputPhase h).footprint.workLo = p.outputWork := rfl
    have f4 : (p.outputPhase h).footprint.workHi = p.outputWork+selectorTraceSpace p.outWidth p.rank p.depth := rfl
    refine h2EvalRegion_sub _ _ p.start p.endAddress ?_ ?_ ?_ ?_ ?_ ?_ ?_ hz <;>
      (try simp only [e1,e2,e3,e4,e5,e6,e7,e8,f1,f2,f3,f4]) <;> constructor <;> norm_cast <;> h2k_arena

theorem h2_pointwiseRegion {w : ℕ} (p : SelectorTileArena) (h : p.Fits w) :
    h2PointwiseRegion 49 (p.leftPhase h).outputStart (p.rightPhase h).outputStart p.products
      (p.rank^(p.leftConfig h).depth) ⊆ h2Low ∪ h2ArenaCells p := by
  have e4 : (p.leftConfig h).depth = p.depth := rfl
  have eL : (p.leftPhase h).outputStart+p.rank^p.depth = p.rightWork := by
    change p.leftWork+selectorTraceOffset p.rank p.leftWidth p.depth+p.rank^p.depth = _
    rw [h2k_traceEnd]; rfl
  have eR : (p.rightPhase h).outputStart+p.rank^p.depth = p.products := by
    change p.rightWork+selectorTraceOffset p.rank p.rightWidth p.depth+p.rank^p.depth = _
    rw [h2k_traceEnd]; rfl
  have lL : p.leftWork ≤ (p.leftPhase h).outputStart := Nat.le_add_right _ _
  have lR : p.rightWork ≤ (p.rightPhase h).outputStart := Nat.le_add_right _ _
  have c1 : p.start ≤ p.leftWork := by h2k_arena
  have c2 : p.products ≤ p.endAddress := by h2k_arena
  have c3 : p.products+p.rank^p.depth ≤ p.endAddress := by h2k_arena
  have c4 : p.rightWork ≤ p.products := by h2k_arena
  rw [e4]
  rintro z (((hz|hz)|hz)|hz) <;> simp only [Set.mem_Ico] at hz
  · exact Or.inl ⟨by omega,by omega⟩
  all_goals right; constructor <;> omega

/-! ## The tile core under a layout -/

/-- `H2C2LCore` under the hypotheses of `selectorRectangularTileCore_layout_continue` (its proof,
with the coverage statement in place of the continuation). -/
theorem h2k_coreLayout (hC : H2C2LCore) {w i k j r : ℕ}
    {cL : SelectorGeneratorConfig w r (i*k)} {cR : SelectorGeneratorConfig w r (k*j)}
    {cO : SelectorGeneratorConfig w (i*j) r}
    (pL : SelectorTilePhase cL) (pR : SelectorTilePhase cR) (pO : SelectorTilePhase cO)
    (layout : SelectorRectangularTileLayout pL pR pO)
    (f : RectangularBilinearFormula ℤ (Fin i) (Fin k) (Fin j) (Fin r))
    (inputL inputR : ℕ → ℤ)
    (before after : List EndStatement.Instr) (m : ℤ → BitVec w)
    (hLeft : pL.StaticReady (fun t p => f.leftWeight t (finProdFinEquiv.symm p)) m)
    (hInputL : pL.InputReady inputL m)
    (hRight : pR.StaticReady (fun t p => f.rightWeight t (finProdFinEquiv.symm p)) m)
    (hInputR : pR.InputReady inputR m)
    (hOutput : pO.StaticReady (fun p t => f.outputWeight (finProdFinEquiv.symm p) t) m)
    (hProductDesc : SelectorMetadataLoaded m layout.productDesc
      (selectorProductDescriptorWords pL.outputStart pR.outputStart layout.productArray (r^cL.depth))) :
    OracleWordLoadsIn
      (before ++ selectorRectangularTileCore before.length
        ⟨pL.pointer,pR.pointer,layout.productDesc,pO.pointer⟩ ++ after)
      (h2Low ∪ h2PhaseRegion pL ∪ h2PhaseRegion pR ∪ h2PhaseRegion pO ∪
        h2PointwiseRegion layout.productDesc pL.outputStart pR.outputStart layout.productArray (r^cL.depth))
      (pL.fuel (fun t p => f.leftWeight t (finProdFinEquiv.symm p)) +
        pR.fuel (fun t p => f.rightWeight t (finProdFinEquiv.symm p)) + (10*r^cL.depth+9) +
        pO.fuel (fun p t => f.outputWeight (finProdFinEquiv.symm p) t))
      ⟨before.length,m⟩ := by
  let weightL := fun t p => f.leftWeight t (finProdFinEquiv.symm p)
  let weightR := fun t p => f.rightWeight t (finProdFinEquiv.symm p)
  let inputO := selectorTileProductInput pL pR weightL weightR inputL inputR layout.sameDepth layout.productArray
  refine hC pL pR pO f inputL inputR inputO before after m
    layout.productDesc pL.outputStart pR.outputStart layout.productArray (r^cL.depth) hLeft hInputL ?_ ?_ ?_
  · intro mL frame
    have preserve (x : ℕ) (hl : layout.staticLow ≤ x) (hh : x < layout.staticHigh) : mL x = m x :=
      frame x (layout.leftProtects.protect hl hh)
    exact ⟨hRight.transportTables layout.rightStatic (frame _ layout.rightPointer) preserve,
      fun x hx => (preserve x (layout.rightInput x hx).1 (layout.rightInput x hx).2).trans (hInputR x hx)⟩
  · intro mL mR hL frameL hR frameR
    have preserve (x : ℕ) (hl : layout.staticLow ≤ x) (hh : x < layout.staticHigh) : mR x = m x :=
      (frameR x (layout.rightProtects.protect hl hh)).trans (frameL x (layout.leftProtects.protect hl hh))
    have hdesc : SelectorMetadataLoaded mR layout.productDesc
        (selectorProductDescriptorWords pL.outputStart pR.outputStart layout.productArray (r^cL.depth)) := by
      intro j
      have hj : j.val < 6 := by simpa only [selectorProductDescriptorWords_length] using j.isLt
      have hf : mR ((layout.productDesc:ℤ)+j.val) = m ((layout.productDesc:ℤ)+j.val) := by
        rw [← Nat.cast_add]
        exact (frameR _ (layout.productDescRight j.val hj)).trans
          (frameL _ (layout.productDescLeft j.val hj))
      exact hf.trans (hProductDesc j)
    refine ⟨layout.productGeometry.ready (by have h := cL.wordWidth; omega) hdesc,?_,
      hOutput.transportTables layout.outputStatic
        ((frameR _ layout.outputPointerRight).trans (frameL _ layout.outputPointerLeft)) preserve⟩
    intro i hi
    let index : Fin (r^cL.depth) := ⟨i,hi⟩
    have hLeftLane (j : Fin (r^cL.depth)) : pR.Protected (pL.outputStart+j.val) :=
      layout.leftRankProtected.protect (by omega) (by have h := j.isLt; omega)
    have he := selectorTileProductValues pL pR weightL weightR inputL inputR mL mR
      layout.sameDepth hL hR frameR hLeftLane index
    rw [show inputO (layout.productArray+i) =
      pL.valueAt weightL inputL index *
        pR.valueAt weightR inputR (Fin.cast (congrArg (fun n : ℕ => r^n) layout.sameDepth.symm) index)
      from selectorTileProductInput_at pL pR weightL weightR inputL inputR layout.sameDepth layout.productArray index]
    exact he
  · intro mR mP hstatic hproducts hframe
    have preserve (x : ℕ) (hl : layout.staticLow ≤ x) (hh : x < layout.staticHigh) : mP x = mR x := by
      have hlo := layout.leftProtects.lower
      have hp : (8:ℤ) ≤ x := by exact_mod_cast (show 8 ≤ x by omega)
      have h := layout.productApartStatic
      have hx : x < layout.productArray ∨ layout.productArray+r^cL.depth ≤ x := by omega
      exact hframe x hp (hx.imp (by exact_mod_cast ·) (by push_cast; exact_mod_cast ·))
    have hptr : mP pO.pointer = mR pO.pointer :=
      hframe _ (by have h := pO.pointerLower; omega)
        (layout.outputPointerAway.imp (by exact_mod_cast ·) (by push_cast; exact_mod_cast ·))
    refine ⟨hstatic.transportTables layout.outputStatic hptr preserve,?_⟩
    intro x hx
    change pO.footprint.inputLo ≤ x ∧ x < pO.footprint.inputHi at hx
    rw [layout.outputInputLow,layout.outputInputHigh] at hx
    let i := x-layout.productArray
    have hi : i < r^cL.depth := by dsimp [i]; omega
    have he : layout.productArray+i = x := by dsimp [i]; omega
    have he' := hproducts i hi
    rwa [← Nat.cast_add,he] at he'

/-! ## Membership in a job region -/

section JobRegion
variable {w : ℕ} (J : SelectorTileScheduledJob w) (row : ℤ)

theorem h2Job_low {z : ℤ} (h : z ∈ h2Low) : z ∈ h2JobRegion J row := Or.inl h
theorem h2Job_read {z : ℤ} (h : J.ReadCell row z) : z ∈ h2JobRegion J row := Or.inr (Or.inl h)
theorem h2Job_arena {z : ℤ} (h : z ∈ h2ArenaCells J.p) : z ∈ h2JobRegion J row :=
  Or.inr (Or.inr (Or.inl h))
theorem h2Job_batch {z : ℤ} (h1 : J.b.state ≤ z) (h2 : z < J.b.results+J.b.count) :
    z ∈ h2JobRegion J row := Or.inr (Or.inr (Or.inr (Or.inl ⟨h1,h2⟩)))
theorem h2Job_table {z : ℤ} (h1 : J.d.table ≤ z) (h2 : z < J.d.table+J.d.bits) :
    z ∈ h2JobRegion J row := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1,h2⟩))))
theorem h2Job_source {i : ℕ} (hi : i < J.b.count) : J.b.source i ∈ h2JobRegion J row :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i,hi,Or.inl rfl⟩))))
theorem h2Job_target {i : ℕ} (hi : i < J.b.count) :
    J.scatter.base+J.request i ∈ h2JobRegion J row :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i,hi,Or.inr rfl⟩))))

theorem h2Job_batchRegion : h2Low ∪ h2BatchRegion J.b ⊆ h2JobRegion J row := by
  have h1 := J.b.requestLower
  have h2 := J.b.resultLower
  rintro z (hz|(((((hz|hz)|hz)|⟨i,hi,rfl⟩)|hz)))
  · exact h2Job_low J row hz
  · simp only [Set.mem_Ico] at hz; exact h2Job_batch J row (by omega) (by omega)
  · simp only [Set.mem_Ico] at hz; exact h2Job_batch J row (by omega) (by omega)
  · simp only [Set.mem_Ico] at hz; exact h2Job_batch J row (by omega) (by omega)
  · exact h2Job_source J row hi
  · simp only [Set.mem_Ico] at hz; exact h2Job_table J row hz.1 hz.2

theorem h2Job_scatterRegion :
    h2Low ∪ h2ScatterRegion J.scatter.desc J.ids J.b.results J.scatter.base J.b.count J.request ⊆
      h2JobRegion J row := by
  have h1 := J.b.requestLower
  have h2 := J.b.resultLower
  have h3 := J.b.stateLower
  rintro z (hz|((((hz|hz)|hz)|⟨i,hi,rfl⟩)))
  · exact h2Job_low J row hz
  · simp only [Set.mem_Ico] at hz
    have := h2Job_read J row (SelectorTileScheduledJob.ReadCell.scatter (J := J) (row := row)
      ⟨(z-J.scatter.desc).toNat,by omega⟩)
    simpa [Int.toNat_of_nonneg (show 0 ≤ z-J.scatter.desc by omega)] using this
  · simp only [Set.mem_Ico] at hz
    have := h2Job_read J row (SelectorTileScheduledJob.ReadCell.ids (J := J) (row := row)
      (z-J.ids).toNat (by omega))
    simpa [Int.toNat_of_nonneg (show 0 ≤ z-J.ids by omega)] using this
  · simp only [Set.mem_Ico] at hz
    exact h2Job_batch J row (by omega) (by omega)
  · exact h2Job_target J row hi

theorem h2Job_gatherRegion :
    h2Low ∪ {z | ∃ j < J.b.count, z = J.ids+j ∨ z = J.offsets+J.request j} ⊆ h2JobRegion J row := by
  rintro z (hz|⟨j,hj,rfl|rfl⟩)
  · exact h2Job_low J row hz
  · exact h2Job_read J row (.ids j hj)
  · exact h2Job_read J row (.offsets j hj)

end JobRegion

/-- Copy of the private `SelectorTileBatch.Prepared.transport` (SelectorTileBatchLayout). -/
theorem h2k_preparedTransport {w : ℕ} {d : SelectorTileBatchReadDivisor w}
    (b : SelectorTileBatch d) {m next : ℤ → BitVec w} (hp : b.Prepared m)
    (hstate : ∀ k : ℕ, k < 12 → next (b.state+k) = m (b.state+k))
    (hrequests : ∀ k : ℕ, k < b.count → next (b.requests+k) = m (b.requests+k))
    (hscaled : ∀ k : ℕ, k < b.count → next (b.source k) =
      BitVec.ofInt w ((d.divisor : ℤ)*b.value k)) :
    b.Ready next 0 := by
  have hcell (k : ℤ) (hk : 0 ≤ k) (hlt : k < 12) : next (b.state+k) = m (b.state+k) := by
    have hk' : k.toNat < 12 := by omega
    simpa only [Int.toNat_of_nonneg hk] using hstate k.toNat hk'
  refine ⟨?_,?_,?_,?_,?_,?_,?_,hscaled,by omega⟩
  · simpa using (hcell 0 (by decide) (by decide)).trans (by simpa using hp.reqPtr)
  · simpa using (hcell 1 (by decide) (by decide)).trans hp.outPtr
  · simpa using (hcell 2 (by decide) (by decide)).trans hp.counter
  · exact (hcell 3 (by decide) (by decide)).trans hp.unit
  · rw [hcell 4 (by decide) (by decide)]
    exact hp.jump
  · exact ⟨(hcell 7 (by decide) (by decide)).trans hp.division.divisor,
      (hcell 8 (by decide) (by decide)).trans hp.division.bits,
      (hcell 9 (by decide) (by decide)).trans hp.division.unit,
      (hcell 10 (by decide) (by decide)).trans hp.division.table,
      by rw [hcell 11 (by decide) (by decide)]; exact hp.division.jump⟩
  · intro j hj
    exact (hrequests j hj).trans (hp.request j hj)

/-! ## The kernel -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- (C2L-kernel) -/
theorem frontierH2_C2L_kernel_done (hR : H2C2LRelay) (hG : H2C2LGather) (hC : H2C2LCore)
    (hB : H2C2LBatchRead) (hS : H2C2LScatter) : H2C2LKernel := by
  intro w J before after m ready row hp hr
  have relayHigh (x : ℤ) (hx : 81 ≤ x) : ready x = m x :=
    hr.frame x (by omega) (by omega) (by omega) (Or.inr (by omega))
  -- the preamble of `runRelayed`
  obtain ⟨hmeta,mail,hptr⟩ := hr.unpack hp.descriptor
  have hpstart := J.arenaLower
  have hw3 := J.h.width
  have hw : 0 < w := by omega
  have htop := J.h.top
  have hstartEnd := J.p.start_le_endAddress
  have hleft : (81 : ℤ) ≤ J.p.leftCoef := by
    change (81 : ℤ) ≤ (J.p.start+2 : ℕ)
    omega
  have hright : (81 : ℤ) ≤ J.p.rightCoef := by
    have h : J.p.leftCoef ≤ J.p.rightCoef := Nat.le_add_right _ _
    omega
  have hout : (81 : ℤ) ≤ J.p.outCoef := by
    have h : J.p.rightCoef ≤ J.p.outCoef := Nat.le_add_right _ _
    omega
  have hmetadata : (81 : ℤ) ≤ J.p.metadata.start := by
    have h : J.p.outCoef ≤ J.p.metadata.start := Nat.le_add_right _ _
    omega
  have hrelayedMeta : SelectorMetadataLoaded ready J.p.metadata.start (J.p.packedMetadata J.h) :=
    fun i => (relayHigh _ (by omega)).trans (hp.metadata i)
  have hinputL (x : ℕ) (hx : (J.p.leftPhase J.h).footprint.readable x) :
      ready x = BitVec.ofInt w (J.inputL x) := by
    have hl : (81 : ℤ) ≤ J.p.leftInput := by
      have h : J.p.metadata.start ≤ J.p.leftInput := by
        simp [SelectorTileArena.leftInput,SelectorTileMetadataLayout.limit]
      omega
    have hx' : J.p.leftInput ≤ x := hx.1
    exact (relayHigh _ (by omega)).trans (hp.inputL x hx)
  have hinputR (x : ℕ) (hx : (J.p.rightPhase J.h).footprint.readable x) :
      ready x = BitVec.ofInt w (J.inputR x) := by
    have h : J.p.metadata.start ≤ J.p.leftInput := by
      simp [SelectorTileArena.leftInput,SelectorTileMetadataLayout.limit]
    have h' : J.p.leftInput ≤ J.p.rightInput := Nat.le_add_right _ _
    have hx' : J.p.rightInput ≤ x := hx.1
    exact (relayHigh _ (by omega)).trans (hp.inputR x hx)
  have hid := J.idsLower
  have hdesc := J.scatterLower
  have hs : J.scatter.Loaded ready :=
    ⟨hptr,(relayHigh _ hdesc).trans hp.scatterIds,
      (relayHigh _ (by omega)).trans hp.scatterResults,
      (relayHigh _ (by omega)).trans hp.scatterBase,
      (relayHigh _ (by omega)).trans hp.scatterCount,
      (relayHigh _ (by omega)).trans hp.scatterJump,
      (relayHigh _ (by omega)).trans hp.scatterUnit⟩
  have hCoef (x a b c : ℕ) (hx : (81 : ℤ) ≤ x) :
      (81 : ℤ) ≤ (x : ℤ)+a*b+c := by
    have h₀ : (0 : ℤ) ≤ (a : ℤ)*b := by positivity
    omega
  have hcoefL := fun i j => (relayHigh _ (hCoef _ _ _ _ hleft)).trans (hp.coefL i j)
  have hcoefR := fun i j => (relayHigh _ (hCoef _ _ _ _ hright)).trans (hp.coefR i j)
  have hcoefO := fun i j => (relayHigh _ (hCoef _ _ _ _ hout)).trans (hp.coefO i j)
  have hrowR (j : ℕ) (hj : j < J.b.count) : ready (J.ids+j) = BitVec.ofInt w (J.request j) :=
    (relayHigh _ (by omega)).trans (hp.ids j hj)
  have hoffR (j : ℕ) (hj : j < J.b.count) :
      ready (J.offsets+J.request j) = BitVec.ofInt w (J.offset j) :=
    (relayHigh _ (J.offsetsAddr j hj).1).trans (hp.offsets j hj)
  have hstate := J.state
  have hReqLow := J.b.requestLower
  have hResLow := J.b.resultLower
  have hReqEnd := J.reqEnd
  have hStart : 55 ≤ J.p.start := by omega
  -- the program
  set S := h2JobRegion J row with hSdef
  set e := before.length with he
  let c1 := selectorTileDispatchRelay
  let c2 := selectorTilePrepareAndGather (e+26)
  let c3 := selectorRectangularTileCore (e+57) selectorRuntimeTileDispatch
  let c4 := selectorTileBatchRead (e+963) 65
  let c5 := selectorMailboxScatter (e+1015)
  set P := before ++ selectorTileRuntimeBatchScatter e ++ after with hPdef
  have hK : selectorTileRuntimeBatchScatter e = c1 ++ c2 ++ c3 ++ c4 ++ c5 := by
    simp only [selectorTileRuntimeBatchScatter,selectorTileRuntimeBatch,selectorRectangularTileBatchRead,
      List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc,c1,c2,c3,c4,c5]
  have hB2 : (before ++ c1).length = e+26 := by simp [c1,e]
  have hB3 : (before ++ c1 ++ c2).length = e+57 := by rw [List.length_append,hB2]; simp [c2]
  have hB4 : (before ++ c1 ++ c2 ++ c3).length = e+963 := by rw [List.length_append,hB3]; simp [c3]
  have hB5 : (before ++ c1 ++ c2 ++ c3 ++ c4).length = e+1015 := by
    rw [List.length_append,hB4]; simp [c4]
  have hc1len : c1.length = 26 := by simp [c1]
  -- segment 1: the metadata relay
  have hq36 : (J.p.metadata.start : ℤ)+36 < 2^(w-1) := by
    have : J.p.metadata.start+36 ≤ J.p.endAddress := by h2k_arena
    omega
  have hS1 : h2Low ∪ Set.Icc (J.p.metadata.start : ℤ) (J.p.metadata.start+36) ⊆ S := by
    have h1 : J.p.start ≤ J.p.metadata.start := by h2k_arena
    have h2 : J.p.metadata.start+36 ≤ J.p.endAddress := by h2k_arena
    rintro z (hz|hz)
    · exact h2Job_low J row hz
    · exact h2Job_arena J row ⟨by have := hz.1; omega,by have := hz.2; omega⟩
  obtain ⟨mid,H1,hL1,hR1,hO1,hProd1,hfR,-⟩ := h2k_seg (P := P) (B := before) (seg := c1)
    (A := c2 ++ c3 ++ c4 ++ c5 ++ after) (S := S) (F := 26) (m := ready)
    (by rw [hPdef,hK]; simp only [List.append_assoc])
    (fun after' t => by
      obtain ⟨next,hex,q⟩ := J.p.relay_packed J.h before after' ready t hStart hmeta hrelayedMeta
      refine ⟨next,?_,q⟩
      rw [hc1len]; exact hex)
    ((hR before _ ready J.p.metadata.start hw (by omega) hq36 hmeta).mono hS1)
  rw [hc1len] at H1
  -- segment 2: batch setup and gather
  have mailMid : SelectorTileBatchMailbox J.b J.ids J.offsets J.tile mid :=
    ⟨(hfR 55 (by decide)).trans mail.ids,(hfR 56 (by decide)).trans mail.offsets,
      (hfR 57 (by decide)).trans mail.tile,(hfR 58 (by decide)).trans mail.requests,
      (hfR 59 (by decide)).trans mail.results,(hfR 60 (by decide)).trans mail.count,
      (hfR 61 (by decide)).trans mail.divisor,(hfR 62 (by decide)).trans mail.bits,
      (hfR 63 (by decide)).trans mail.table⟩
  have hrowM (j : ℕ) (hj : j < J.b.count) : mid (J.ids+j) = BitVec.ofInt w (J.request j) :=
    (hfR _ (by omega)).trans (hrowR j hj)
  have hoffM (j : ℕ) (hj : j < J.b.count) :
      mid (J.offsets+J.request j) = BitVec.ofInt w (J.offset j) :=
    (hfR _ (by have := (J.offsetsAddr j hj).1; omega)).trans (hoffR j hj)
  have hoffA (j : ℕ) (hj : j < J.b.count) : 20 ≤ J.offsets+J.request j ∧
      J.offsets+J.request j < (2 : ℤ)^(w-1) ∧
      (J.offsets+J.request j < J.b.requests ∨ J.b.requests+J.b.count ≤ J.offsets+J.request j) :=
    ⟨by have h := (J.offsetsAddr j hj).1; omega,(J.offsetsAddr j hj).2⟩
  have hrowA (j : ℕ) (_ : j < J.b.count) : J.ids+j < 65 ∨ (77 : ℤ) ≤ J.ids+j := Or.inr (by omega)
  have hoffApart (j : ℕ) (hj : j < J.b.count) :
      J.offsets+J.request j < 65 ∨ (77 : ℤ) ≤ J.offsets+J.request j :=
    Or.inr (by have h := (J.offsetsAddr j hj).1; omega)
  obtain ⟨gathered,H2,hPrepared,hfG,-⟩ := h2k_seg (P := P) (B := before ++ c1)
    (seg := selectorTilePrepareAndGather (before ++ c1).length) (A := c3 ++ c4 ++ c5 ++ after)
    (S := S) (F := (10*J.b.count+2)+20) (m := mid)
    (by rw [hB2,hPdef,hK]; simp only [List.append_assoc,c2])
    (fun after' t => by
      obtain ⟨next,hex,q⟩ := selectorTilePrepareAndGather_continue J.b (before ++ c1) after' mid t
        J.ids J.offsets J.tile J.request J.offset J.state mailMid (by omega) J.idsEnd J.idsApart
        hrowM hoffM hoffA hrowA hoffApart J.gatherSource
      refine ⟨next,?_,q⟩
      rw [selectorTilePrepareAndGather_length,← Nat.add_assoc]; exact hex)
    ((hG J.b (before ++ c1) _ mid J.ids J.offsets J.tile J.request J.offset J.state mailMid
      (by omega) J.idsEnd J.idsApart hrowM hoffM hoffA hrowA hoffApart J.gatherSource).mono
      (h2Job_gatherRegion J row))
  rw [hB2,selectorTilePrepareAndGather_length] at H2
  -- segment 3: the tile core
  have hCtl (x : ℤ) (hx : 46 ≤ x) (hx' : x < 55) : gathered x = mid x :=
    hfG x (by omega) (Or.inl (by omega)) (Or.inl (by omega))
  have hgL := (hCtl 46 (by decide) (by decide)).trans hL1
  have hgR := (hCtl 47 (by decide) (by decide)).trans hR1
  have hgO := (hCtl 48 (by decide) (by decide)).trans hO1
  have hgProd : SelectorMetadataLoaded gathered 49
      (selectorProductDescriptorWords (J.p.leftPhase J.h).outputStart
        (J.p.rightPhase J.h).outputStart J.p.products (J.p.rank^J.p.depth)) := by
    intro i
    have hi : (i.val:ℤ) < 6 := by
      have h : i.val < 6 := by simpa only [selectorProductDescriptorWords_length] using i.isLt
      exact_mod_cast h
    exact (hCtl _ (by omega) (by omega)).trans (hProd1 i)
  have hFrame (z : ℤ) (hz : (J.p.start:ℤ) ≤ z) : gathered z = ready z :=
    (hfG z (by omega) (Or.inr (by omega)) (Or.inr (by omega))).trans (hfR z (by omega))
  obtain ⟨hLs,hRs,hOs,_,hInL,hInR⟩ := J.p.launchInputs_transport J.h _ _ _ J.inputL J.inputR
    hrelayedMeta hcoefL hcoefR hcoefO hinputL hinputR hFrame
  let pL' := (J.p.leftPhase J.h).withPointer 46 (by decide)
  let pR' := (J.p.rightPhase J.h).withPointer 47 (by decide)
  let pO' := (J.p.outputPhase J.h).withPointer 48 (by decide)
  let lay := J.p.fixedDispatchLayout J.h hStart
  have hL' : pL'.StaticReady _ gathered := hLs.withPointer 46 (by decide) hgL
  have hR' : pR'.StaticReady _ gathered := hRs.withPointer 47 (by decide) hgR
  have hO' : pO'.StaticReady _ gathered := hOs.withPointer 48 (by decide) hgO
  have hS3 : h2Low ∪ h2PhaseRegion pL' ∪ h2PhaseRegion pR' ∪ h2PhaseRegion pO' ∪
      h2PointwiseRegion lay.productDesc pL'.outputStart pR'.outputStart lay.productArray
        (J.p.rank^(J.p.leftConfig J.h).depth) ⊆ S := by
    rintro z ((((hz|hz)|hz)|hz)|hz)
    · exact h2Job_low J row hz
    · exact h2Job_arena J row (h2_leftPhaseRegion J.p J.h hz)
    · exact h2Job_arena J row (h2_rightPhaseRegion J.p J.h hz)
    · exact h2Job_arena J row (h2_outputPhaseRegion J.p J.h hz)
    · rcases h2_pointwiseRegion J.p J.h hz with hz|hz
      · exact h2Job_low J row hz
      · exact h2Job_arena J row hz
  obtain ⟨out,H3,hOutReady,hframeCore,-,-⟩ := h2k_seg (P := P) (B := before ++ c1 ++ c2)
    (seg := selectorRectangularTileCore (before ++ c1 ++ c2).length
      ⟨pL'.pointer,pR'.pointer,lay.productDesc,pO'.pointer⟩) (A := c4 ++ c5 ++ after)
    (S := S) (m := gathered)
    (by rw [hB3,hPdef,hK]; simp only [List.append_assoc]; rfl)
    (fun after' t => by
      obtain ⟨next,hex,q⟩ := selectorRectangularTileCore_layout_continue pL' pR' pO' lay J.F.formula
        J.inputL J.inputR (before ++ c1 ++ c2) after' gathered t hL' hInL hR' hInR hO' hgProd
      refine ⟨next,?_,q⟩
      rw [selectorRectangularTileCore_length]; exact hex)
    ((h2k_coreLayout hC pL' pR' pO' lay J.F.formula J.inputL J.inputR (before ++ c1 ++ c2) _ gathered
      hL' hInL hR' hInR hO' hgProd).mono hS3)
  rw [hB3,selectorRectangularTileCore_length] at H3
  -- segment 4: the batch reader (its start state)
  obtain ⟨hpL,hpR,hpO,hpProd⟩ := J.p.protects_prefix J.h (lo := 46) le_rfl
  have hPres (x : ℤ) (hlo : 46 ≤ x) (hhi : x < J.p.start) : out x = gathered x := by
    have hx0 : 0 ≤ x := by omega
    have hx : ((x.toNat : ℕ) : ℤ) = x := Int.toNat_of_nonneg hx0
    have hl : 46 ≤ x.toNat := by omega
    have hh : x.toNat < J.p.start := by omega
    have := hframeCore x.toNat (hpL.protect hl hh) (hpR.protect hl hh) (hpO.protect hl hh)
      (Or.inl (by change x.toNat < J.p.products; omega))
    rwa [hx] at this
  have hReady : J.b.Ready out 0 := h2k_preparedTransport J.b hPrepared
    (fun k hk => hPres _ (by omega) (by omega)) (fun k hk => hPres _ (by omega) (by omega))
    (fun a ha => by
      rw [J.source a ha,J.scale,J.value a ha]
      exact J.F.tileOutput_exact _ pO' _ out J.A J.B hOutReady
        (J.p.productInput_aligned J.h J.F J.inputL J.inputR J.A J.B J.packL J.packR) (J.rows a) (J.cols a))
  have L4 := (hB J.b (before ++ c1 ++ c2 ++ c3) (c5 ++ after) out hReady).mono (h2Job_batchRegion J row)
  rw [hB4,hstate] at L4
  have hP4 : before ++ c1 ++ c2 ++ c3 ++ selectorTileBatchRead (e+963) 65 ++ (c5 ++ after) = P := by
    rw [hPdef,hK]; simp only [List.append_assoc,c4]
  rw [hP4] at L4
  -- segments 1–4 as one exact run (`runBatchRuntime`)
  let F4 := 26+((10*J.b.count+2)+20)+J.p.runtimeCoreFuel J.h J.F+((16*J.d.bits+31)*J.b.count+2)
  obtain ⟨nx,hRun,hvals,hkeep⟩ := steps_of_segment (before := before) (seg := selectorTileRuntimeBatch e)
    (F := F4) (m := ready)
    (Q := fun next => (∀ a : ℕ, a < J.b.count → (next (J.b.results+a)).toInt = (J.A*J.B) (J.rows a) (J.cols a)) ∧
      (∀ z : ℤ, 55 ≤ z → z < J.p.start → J.d.Protected z → (z < 65 ∨ 77 ≤ z) →
        (z < J.b.requests ∨ J.b.requests+J.b.count ≤ z) →
        (z < J.b.results ∨ J.b.results+J.b.count ≤ z) → next z = ready z))
    (fun after' t => by
      obtain ⟨next,hex,hv,hf,-,-,-⟩ := J.p.runBatchRuntime J.h J.F J.b J.inputL J.inputR
        J.A J.B J.rows J.cols before after' ready t J.ids J.offsets J.tile J.request J.offset
        hrelayedMeta hmeta hcoefL hcoefR hcoefO hinputL hinputR J.state J.reqEnd mail (by omega)
        J.idsEnd J.idsApart hrowR hoffR
        (fun j hj => ⟨by have h := (J.offsetsAddr j hj).1; omega,(J.offsetsAddr j hj).2⟩)
        (fun j hj => Or.inr (by omega))
        (fun j hj => Or.inr (by have h := (J.offsetsAddr j hj).1; omega))
        J.gatherSource J.scale J.source J.value J.packL J.packR
      refine ⟨next,?_,hv,hf⟩
      rw [selectorTileRuntimeBatch_length,show t+F4 = t+((16*J.d.bits+31)*J.b.count+2+
        J.p.runtimeCoreFuel J.h J.F)+((10*J.b.count+2)+20)+26 by simp only [F4]; ring]
      exact hex)
  have hP5 : before ++ selectorTileRuntimeBatch e ++ (c5 ++ after) = P := by
    rw [hPdef]; simp only [selectorTileRuntimeBatchScatter,List.append_assoc,c5]
  have hRunP := steps_append (c5 ++ after) hRun
  rw [hP5,selectorTileRuntimeBatch_length] at hRunP
  -- segment 5: the mailbox scatter
  have keep (z : ℤ) (hz : J.b.RuntimeCallerCell J.p.start z) : nx z = ready z :=
    hkeep z hz.1 hz.2.1 hz.2.2.1 hz.2.2.2.1 hz.2.2.2.2.1 hz.2.2.2.2.2
  have lower (z : ℤ) (hz : J.b.RuntimeCallerCell J.p.start z) : 46 ≤ z := by
    have hl := hz.1
    omega
  have upper (z : ℤ) (hz : J.b.RuntimeCallerCell J.p.start z) : z < 2^(w-1) := by
    have hh := hz.2.1
    omega
  have hDescEnd : J.scatter.desc+6 < (2 : ℤ)^(w-1) := by
    have hlast := (J.scatter.descriptor 5 (by decide)).2.1
    norm_num at hlast
    omega
  have L5 := (hS (before ++ selectorTileRuntimeBatch e) after J.b.count nx J.scatter.desc J.ids
    J.b.results J.scatter.base J.request (fun j => (J.A*J.B) (J.rows j) (J.cols j)) hw
    J.batchCount_le_word (by omega) (by omega) J.idsEnd J.b.addressUpper
    (fun j hj => (keep _ (J.scatter.idsProtected j hj)).trans (hrowR j hj))
    (fun j hj => by rw [← hvals j hj,BitVec.ofInt_toInt])
    (fun j hj => ⟨lower _ (J.scatter.targetProtected j hj),upper _ (J.scatter.targetProtected j hj)⟩)
    (fun j hj => ⟨J.scatter.apartIds j hj,(J.scatter.targetProtected j hj).2.2.2.2.2⟩)
    (by omega) hDescEnd (upper _ J.scatter.mailbox) ((keep _ J.scatter.mailbox).trans hs.mailbox)
    ((show nx J.scatter.desc = ready J.scatter.desc by
      simpa using keep _ (J.scatter.descriptor 0 (by decide))).trans hs.ids)
    ((keep _ (J.scatter.descriptor 1 (by decide))).trans hs.results)
    ((keep _ (J.scatter.descriptor 2 (by decide))).trans hs.base)
    ((keep _ (J.scatter.descriptor 3 (by decide))).trans hs.count)
    ((keep _ (J.scatter.descriptor 4 (by decide))).trans hs.jump)
    ((keep _ (J.scatter.descriptor 5 (by decide))).trans hs.unit)).mono (h2Job_scatterRegion J row)
  have hlen5 : (before ++ selectorTileRuntimeBatch e).length = e+1015 := by
    simp [selectorTileRuntimeBatch_length,e]
  rw [hlen5] at L5
  have hP5' : before ++ selectorTileRuntimeBatch e ++ selectorMailboxScatter (e+1015) ++ after = P := by
    rw [hPdef]; simp only [selectorTileRuntimeBatchScatter,List.append_assoc]
  rw [hP5'] at L5
  -- composition
  have H3' := H3.cast (show _ = J.p.runtimeCoreFuel J.h J.F from rfl)
  have H123 := (H1.trans H2).trans H3'
  have L1234 := H123.2.trans H123.1 L4
  have hAll := L1234.trans hRunP L5
  have hfuel : 26+((10*J.b.count+2)+20)+J.p.runtimeCoreFuel J.h J.F+((16*J.d.bits+31)*J.b.count+2)+
      (11*J.b.count+23) = J.fuel := by
    simp only [SelectorTileScheduledJob.fuel]; ring
  rw [hfuel] at hAll
  exact hAll

end Frontier
end APSPResearch
end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Generic lifting for the C2L evaluator phase

* `RunLoads.ofSegment`: an existing continuation lemma for a code segment `X` (stated for every
  `before` of the right length and every `after`) gives an exact run of `X` *inside any program
  that holds `X` at that position*. The run never leaves `X`, so if `X` has no `load` its loads
  are covered by every region. The proof runs the lemma with `before` made of `reject`s: a run
  can then never be at a position before `X`.
* `RunLoads.bltz_taken`, `RunLoads.bltz_next`: one branch.
* `RunLoads.regOps`: straight register operations (`SelectorRegisterOp`), with their loads.
-/

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

/-! ## Reading code -/

theorem codeAt_getD {P X : List EndStatement.Instr} {e pc : ℕ} (h : CodeAt P e X)
    (h₁ : e ≤ pc) (h₂ : pc < e+X.length) :
    P.getD pc .reject = X.getD (pc-e) .reject := by
  obtain ⟨R,hR⟩ := h
  have hx : (P.drop e)[pc-e]? = X[pc-e]? := by
    rw [← hR,List.getElem?_append_left (by omega)]
  rw [List.getElem?_drop,show e+(pc-e) = pc by omega] at hx
  simp only [List.getD_eq_getElem?_getD,hx]

theorem codeAt_sub {P A X B : List EndStatement.Instr} {pc : ℕ} (h : CodeAt P pc (A ++ X ++ B)) :
    CodeAt P (pc+A.length) X :=
  (CodeAt.right (l₁ := A) (l₂ := X ++ B) (by simpa [List.append_assoc] using h)).left


private theorem rejects_getD_lt (e pc : ℕ) (X : List EndStatement.Instr) (h : pc < e) :
    (List.replicate e EndStatement.Instr.reject ++ X).getD pc .reject = .reject := by
  have hl : pc < (List.replicate e EndStatement.Instr.reject).length := by simpa using h
  rw [List.getD_eq_getElem?_getD,List.getElem?_append_left hl]
  simp [h]

private theorem rejects_getD_ge (e pc : ℕ) (X : List EndStatement.Instr) (h : e ≤ pc) :
    (List.replicate e EndStatement.Instr.reject ++ X).getD pc .reject = X.getD (pc-e) .reject := by
  have hl : (List.replicate e EndStatement.Instr.reject).length ≤ pc := by simpa using h
  rw [List.getD_eq_getElem?_getD,List.getElem?_append_right hl]
  simp [List.getD_eq_getElem?_getD]

/-- A step of `rejects ++ X` is at a position of `X`. -/
private theorem rejects_step_pos {w : ℕ} {e : ℕ} {X : List EndStatement.Instr} {c c₁ : Cfg w}
    (hs : step (List.replicate e EndStatement.Instr.reject ++ X) c = .inl c₁) :
    e ≤ c.pc ∧ c.pc < e+X.length := by
  constructor
  · by_contra hlt
    have h := rejects_getD_lt e c.pc X (by omega)
    rw [step_reject h] at hs
    cases hs
  · by_contra hge
    have hNone : (List.replicate e EndStatement.Instr.reject ++ X)[c.pc]? = none :=
      List.getElem?_eq_none (by simp; omega)
    have h : (List.replicate e EndStatement.Instr.reject ++ X).getD c.pc .reject = .reject := by
      simp [List.getD_eq_getElem?_getD,hNone]
    rw [step_reject h] at hs
    cases hs

private theorem rejects_step_eq {w : ℕ} {P X : List EndStatement.Instr} {e : ℕ} (hcode : CodeAt P e X)
    {c c₁ : Cfg w} (hs : step (List.replicate e EndStatement.Instr.reject ++ X) c = .inl c₁) :
    step P c = .inl c₁ := by
  obtain ⟨h₁,h₂⟩ := rejects_step_pos hs
  have hg : P.getD c.pc .reject =
      (List.replicate e EndStatement.Instr.reject ++ X).getD c.pc .reject := by
    rw [codeAt_getD hcode h₁ h₂,rejects_getD_ge e c.pc X h₁]
  unfold step at hs ⊢
  rw [hg]
  exact hs

private theorem rejects_steps {w : ℕ} {P X : List EndStatement.Instr} {e : ℕ} (hcode : CodeAt P e X)
    {n : ℕ} {c d : Cfg w} (h : Steps (List.replicate e EndStatement.Instr.reject ++ X) n c d) :
    Steps P n c d := by
  induction n generalizing c with
  | zero => exact h
  | succ n ih =>
    obtain ⟨c₁,hs,hr⟩ := h
    exact ⟨c₁,rejects_step_eq hcode hs,ih hr⟩

/-- Every configuration of a run of `rejects ++ X` that takes a further step is in `X`. -/
private theorem rejects_loads {w : ℕ} {P X : List EndStatement.Instr} {e : ℕ} (hcode : CodeAt P e X)
    (hX : ∀ i j, EndStatement.Instr.load i j ∉ X) (S : Set ℤ)
    {n : ℕ} {c d : Cfg w} (h : Steps (List.replicate e EndStatement.Instr.reject ++ X) n c d) :
    OracleWordLoadsIn P S n c := by
  intro k d' hk hd i j hij
  obtain ⟨d₁,hd₁,hRest⟩ := steps_split (k := n-k) (show Steps _ (k+(n-k)) c d by
    rw [show k+(n-k) = n by omega]; exact h)
  obtain rfl : d₁ = d' := steps_unique (rejects_steps hcode hd₁) hd
  rw [show n-k = (n-k-1)+1 by omega] at hRest
  obtain ⟨d₂,hs,-⟩ := hRest
  obtain ⟨h₁,h₂⟩ := rejects_step_pos hs
  rw [codeAt_getD hcode h₁ h₂] at hij
  have hmem : X.getD (d₁.pc-e) .reject ∈ X := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by omega),Option.getD_some]
    exact List.getElem_mem _
  rw [hij] at hmem
  exact absurd hmem (hX i j)

/-- **Segment lifting.** A continuation lemma for the segment `X` at position `e` (for every
`before` of length `e` and every `after`) gives an exact run of `X` in any program holding `X`
at `e`; the lemma's postcondition holds of its final memory. -/
theorem steps_ofSegment {w : ℕ} {P X : List EndStatement.Instr} {e F : ℕ}
    {m : ℤ → BitVec w} {Q : (ℤ → BitVec w) → Prop} (hcode : CodeAt P e X)
    (h : ∀ before after : List EndStatement.Instr, before.length = e → ∀ t, ∃ next,
      EndStatement.exec (before ++ X ++ after) (t+F) e m =
        EndStatement.exec (before ++ X ++ after) t (e+X.length) next ∧ Q next) :
    ∃ next, Steps P F ⟨e,m⟩ ⟨e+X.length,next⟩ ∧ Q next ∧
      ∀ S, (∀ i j, EndStatement.Instr.load i j ∉ X) → OracleWordLoadsIn P S F ⟨e,m⟩ := by
  have hlen : (List.replicate e EndStatement.Instr.reject).length = e := by simp
  obtain ⟨next,hs,hq⟩ := steps_of_segment (before := List.replicate e EndStatement.Instr.reject)
    (seg := X) (F := F) (m := m) (Q := Q) (by
      intro after t
      rw [hlen]
      exact h _ after hlen t)
  rw [hlen] at hs
  exact ⟨next,rejects_steps hcode hs,hq,fun S hX => rejects_loads hcode hX S hs⟩

/-- Segment lifting for a segment without loads. -/
theorem RunLoads.ofSegment {w : ℕ} {P X : List EndStatement.Instr} (S : Set ℤ) {e F : ℕ}
    {m : ℤ → BitVec w} {Q : (ℤ → BitVec w) → Prop} (hcode : CodeAt P e X)
    (hX : ∀ i j, EndStatement.Instr.load i j ∉ X)
    (h : ∀ before after : List EndStatement.Instr, before.length = e → ∀ t, ∃ next,
      EndStatement.exec (before ++ X ++ after) (t+F) e m =
        EndStatement.exec (before ++ X ++ after) t (e+X.length) next ∧ Q next) :
    ∃ next, RunLoads P S F ⟨e,m⟩ ⟨e+X.length,next⟩ ∧ Q next := by
  obtain ⟨next,hs,hq,hl⟩ := steps_ofSegment hcode h
  exact ⟨next,⟨hs,hl S hX⟩,hq⟩

/-- Load-freedom of a code segment, checked by evaluation (`by rfl`, also for symbolic jump
targets). -/
def instrIsLoad : EndStatement.Instr → Bool
  | .load _ _ => true
  | _ => false

theorem noLoad_of_all {X : List EndStatement.Instr} (h : X.all (fun x => !instrIsLoad x) = true) :
    ∀ i j, EndStatement.Instr.load i j ∉ X := by
  intro i j hm
  have := List.all_eq_true.mp h _ hm
  simp [instrIsLoad] at this

/-! ## Branches -/

theorem RunLoads.bltz_taken {w : ℕ} {P : List EndStatement.Instr} (S : Set ℤ) {pc l : ℕ} {i : ℤ}
    {m : ℤ → BitVec w} (hcode : CodeAt P pc [.bltz i l]) (h : (m i).toInt < 0) :
    RunLoads P S 1 ⟨pc,m⟩ ⟨l,m⟩ := by
  refine RunLoads.single ?_ (fun a b hab => by rw [hcode.head] at hab; cases hab)
  rw [step_bltz' hcode.head]; simp [h]

theorem RunLoads.bltz_next {w : ℕ} {P : List EndStatement.Instr} (S : Set ℤ) {pc l : ℕ} {i : ℤ}
    {m : ℤ → BitVec w} (hcode : CodeAt P pc [.bltz i l]) (h : ¬(m i).toInt < 0) :
    RunLoads P S 1 ⟨pc,m⟩ ⟨pc+1,m⟩ := by
  refine RunLoads.single ?_ (fun a b hab => by rw [hcode.head] at hab; cases hab)
  rw [step_bltz' hcode.head]; simp [h]

/-! ## Register operations -/

theorem SelectorRegisterOp.straight (op : SelectorRegisterOp) : Straight op.instr := by
  cases op <;> trivial

theorem SelectorRegisterOp.effect_instr {w : ℕ} (op : SelectorRegisterOp) (m : ℤ → BitVec w) :
    effect op.instr m = op.apply m := by
  cases op <;> rfl

theorem SelectorRegisterOp.effects_map {w : ℕ} (ops : List SelectorRegisterOp) (m : ℤ → BitVec w) :
    effects (ops.map SelectorRegisterOp.instr) m = ops.foldl SelectorRegisterOp.apply m := by
  induction ops generalizing m with
  | nil => rfl
  | cons op ops ih => simp [SelectorRegisterOp.effect_instr,ih]

/-- Straight register operations, with a load table in terms of the memory reached so far. -/
theorem RunLoads.regOps {w : ℕ} {P : List EndStatement.Instr} {S : Set ℤ}
    (ops : List SelectorRegisterOp) (pc : ℕ) (m : ℤ → BitVec w)
    (hcode : CodeAt P pc (ops.map SelectorRegisterOp.instr))
    (hS : ∀ (k : ℕ) (hk : k < ops.length) (d r : ℤ), ops[k] = .load d r →
      (((ops.take k).foldl SelectorRegisterOp.apply m) r).toInt ∈ S) :
    RunLoads P S ops.length ⟨pc,m⟩ ⟨pc+ops.length,ops.foldl SelectorRegisterOp.apply m⟩ := by
  have h := runLoads_straight (S := S) (ops.map SelectorRegisterOp.instr) pc m hcode
    (by simp only [List.mem_map]; rintro _ ⟨op,-,rfl⟩; exact SelectorRegisterOp.straight op)
    (fun k hk i j hij => by
      have hk' : k < ops.length := by simpa using hk
      have hop : ops[k] = .load i j := by
        simp only [List.getElem_map] at hij
        cases hc : ops[k] <;> rw [hc] at hij <;> simp [SelectorRegisterOp.instr] at hij
        obtain ⟨rfl,rfl⟩ := hij
        rfl
      have := hS k hk' i j hop
      rwa [← List.map_take,SelectorRegisterOp.effects_map])
  simpa [SelectorRegisterOp.effects_map] using h

/-- Register operations without loads. -/
theorem RunLoads.regOps_noLoad {w : ℕ} {P : List EndStatement.Instr} (S : Set ℤ)
    (ops : List SelectorRegisterOp) (pc : ℕ) (m : ℤ → BitVec w)
    (hcode : CodeAt P pc (ops.map SelectorRegisterOp.instr))
    (hn : ∀ op ∈ ops, ∀ d r, op ≠ .load d r) :
    RunLoads P S ops.length ⟨pc,m⟩ ⟨pc+ops.length,ops.foldl SelectorRegisterOp.apply m⟩ :=
  RunLoads.regOps ops pc m hcode (fun k hk d r h =>
    absurd h (hn _ (List.getElem_mem hk) d r))

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# C2L-eval: the generator's handlers as exact runs with covered loads

The facts about the final memory are those of the original lemma.
Loads: the stack pops (`fetch`), the power-table read (`outputGate`) and the space/offset-table
reads (`child`, `outputLive`).
-/

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

set_option linter.unusedSimpArgs false

/-! ## Driver layout -/

def drvPowerOps : List SelectorRegisterOp := [.add 28 42 23, .load 43 28]
def drvEnterRegs : List ℤ := [41,23,24,2,2,2,1,23,24,25,26,2]
def drvEnterOps : List SelectorRegisterOp := [.sub 23 23 1]
def drvChildRegs : List ℤ := [22,23,24,25,26,27,2,23,36,37,38,2]
def drvChildOps : List SelectorRegisterOp :=
  selectorPrepareDepth ++ selectorPrepareChild ++ [.add 27 27 1]

def drvBlocks (e : ℕ) : List (List EndStatement.Instr) :=
  [selectorTaskGuard 21 20 (e+3), [.bltz 4 (e+189)],
   selectorStackPopWords selectorStackTaskRegs.reverse, selectorStackDispatch (e+107) (e+151),
   drvPowerOps.map SelectorRegisterOp.instr, selectorTaskGuard 25 43 (e+24), [.bltz 4 e],
   selectorPrepareDepth.map SelectorRegisterOp.instr, selectorOutputHandler (e+28),
   selectorOutputAdvance (e+79), selectorStackPushWords selectorStackTaskRegs, [.bltz 4 e],
   selectorTaskGuard 23 1 (e+135), drvEnterOps.map SelectorRegisterOp.instr,
   selectorStackPushWords drvEnterRegs, [.bltz 4 e], selectorVisitLeafHandler, [.bltz 4 e],
   selectorTaskGuard 27 33 (e+154), [.bltz 4 e], drvChildOps.map SelectorRegisterOp.instr,
   selectorStackPushWords drvChildRegs, [.bltz 4 e]]

set_option maxRecDepth 100000 in
theorem drv_flatten (e : ℕ) : selectorTraversalDriver e = (drvBlocks e).flatten := rfl

theorem codeAt_flatten_get {P : List EndStatement.Instr} {e : ℕ} {L : List (List EndStatement.Instr)}
    (h : CodeAt P e L.flatten) (i : ℕ) (hi : i < L.length) :
    CodeAt P (e+(L.take i).flatten.length) L[i] := by
  have hL : L.flatten = (L.take i).flatten ++ L[i] ++ (L.drop (i+1)).flatten := by
    conv_lhs => rw [← List.take_append_drop i L]
    rw [List.flatten_append,List.drop_eq_getElem_cons hi,List.flatten_cons,List.append_assoc]
  rw [hL] at h
  exact codeAt_sub h

/-- Positions of the driver's blocks. -/
structure DrvCode (P : List EndStatement.Instr) (e : ℕ) : Prop where
  guard : CodeAt P e (selectorTaskGuard 21 20 (e+3))
  exit : CodeAt P (e+2) [.bltz 4 (e+189)]
  pop : CodeAt P (e+3) (selectorStackPopWords selectorStackTaskRegs.reverse)
  dispatch : CodeAt P (e+15) (selectorStackDispatch (e+107) (e+151))
  power : CodeAt P (e+19) (drvPowerOps.map SelectorRegisterOp.instr)
  outGuard : CodeAt P (e+21) (selectorTaskGuard 25 43 (e+24))
  outEnd : CodeAt P (e+23) [.bltz 4 e]
  outDepth : CodeAt P (e+24) (selectorPrepareDepth.map SelectorRegisterOp.instr)
  outHandler : CodeAt P (e+28) (selectorOutputHandler (e+28))
  outAdvance : CodeAt P (e+79) (selectorOutputAdvance (e+79))
  outPush : CodeAt P (e+94) (selectorStackPushWords selectorStackTaskRegs)
  outJump : CodeAt P (e+106) [.bltz 4 e]
  visitGuard : CodeAt P (e+107) (selectorTaskGuard 23 1 (e+135))
  enterOps : CodeAt P (e+109) (drvEnterOps.map SelectorRegisterOp.instr)
  enterPush : CodeAt P (e+110) (selectorStackPushWords drvEnterRegs)
  enterJump : CodeAt P (e+134) [.bltz 4 e]
  leaf : CodeAt P (e+135) selectorVisitLeafHandler
  leafJump : CodeAt P (e+150) [.bltz 4 e]
  childGuard : CodeAt P (e+151) (selectorTaskGuard 27 33 (e+154))
  childEnd : CodeAt P (e+153) [.bltz 4 e]
  childOps : CodeAt P (e+154) (drvChildOps.map SelectorRegisterOp.instr)
  childPush : CodeAt P (e+164) (selectorStackPushWords drvChildRegs)
  childJump : CodeAt P (e+188) [.bltz 4 e]

set_option maxHeartbeats 1000000 in
theorem DrvCode.of {P : List EndStatement.Instr} {e : ℕ}
    (h : CodeAt P e (selectorTraversalDriver e)) : DrvCode P e := by
  rw [drv_flatten] at h
  have g := fun i hi => codeAt_flatten_get h i hi
  have hlen : (drvBlocks e).length = 23 := rfl
  have off (i : ℕ) (k : ℕ) (hi : i < 23) (hk : ((drvBlocks e).take i).flatten.length = k) :
      CodeAt P (e+k) (drvBlocks e)[i] := by
    have := g i (by rw [hlen]; exact hi)
    rwa [hk] at this
  exact ⟨off 0 0 (by decide) (by simp [drvBlocks,selectorTaskGuard,selectorStackTaskRegs,selectorStackDispatch,drvPowerOps,selectorPrepareDepth,selectorOutputHandler,selectorPrepareOutput,selectorEmitDotProgram_length,selectorOutputAdvance,selectorPrepareCarry,selectorRankCarry,selectorCommitCarry,drvEnterOps,drvEnterRegs,selectorVisitLeafHandler,selectorPrepareLeaf,selectorEmitLeaf_length,drvChildOps,selectorPrepareChild,drvChildRegs]),
    off 1 2 (by decide) (by simp [drvBlocks,selectorTaskGuard,selectorStackTaskRegs,selectorStackDispatch,drvPowerOps,selectorPrepareDepth,selectorOutputHandler,selectorPrepareOutput,selectorEmitDotProgram_length,selectorOutputAdvance,selectorPrepareCarry,selectorRankCarry,selectorCommitCarry,drvEnterOps,drvEnterRegs,selectorVisitLeafHandler,selectorPrepareLeaf,selectorEmitLeaf_length,drvChildOps,selectorPrepareChild,drvChildRegs]),
    off 2 3 (by decide) (by simp [drvBlocks,selectorTaskGuard,selectorStackTaskRegs,selectorStackDispatch,drvPowerOps,selectorPrepareDepth,selectorOutputHandler,selectorPrepareOutput,selectorEmitDotProgram_length,selectorOutputAdvance,selectorPrepareCarry,selectorRankCarry,selectorCommitCarry,drvEnterOps,drvEnterRegs,selectorVisitLeafHandler,selectorPrepareLeaf,selectorEmitLeaf_length,drvChildOps,selectorPrepareChild,drvChildRegs]),
    off 3 15 (by decide) (by simp [drvBlocks,selectorTaskGuard,selectorStackTaskRegs,selectorStackDispatch,drvPowerOps,selectorPrepareDepth,selectorOutputHandler,selectorPrepareOutput,selectorEmitDotProgram_length,selectorOutputAdvance,selectorPrepareCarry,selectorRankCarry,selectorCommitCarry,drvEnterOps,drvEnterRegs,selectorVisitLeafHandler,selectorPrepareLeaf,selectorEmitLeaf_length,drvChildOps,selectorPrepareChild,drvChildRegs]),
    off 4 19 (by decide) (by simp [drvBlocks,selectorTaskGuard,selectorStackTaskRegs,selectorStackDispatch,drvPowerOps,selectorPrepareDepth,selectorOutputHandler,selectorPrepareOutput,selectorEmitDotProgram_length,selectorOutputAdvance,selectorPrepareCarry,selectorRankCarry,selectorCommitCarry,drvEnterOps,drvEnterRegs,selectorVisitLeafHandler,selectorPrepareLeaf,selectorEmitLeaf_length,drvChildOps,selectorPrepareChild,drvChildRegs]),
    off 5 21 (by decide) (by simp [drvBlocks,selectorTaskGuard,selectorStackTaskRegs,selectorStackDispatch,drvPowerOps,selectorPrepareDepth,selectorOutputHandler,selectorPrepareOutput,selectorEmitDotProgram_length,selectorOutputAdvance,selectorPrepareCarry,selectorRankCarry,selectorCommitCarry,drvEnterOps,drvEnterRegs,selectorVisitLeafHandler,selectorPrepareLeaf,selectorEmitLeaf_length,drvChildOps,selectorPrepareChild,drvChildRegs]),
    off 6 23 (by decide) (by simp [drvBlocks,selectorTaskGuard,selectorStackTaskRegs,selectorStackDispatch,drvPowerOps,selectorPrepareDepth,selectorOutputHandler,selectorPrepareOutput,selectorEmitDotProgram_length,selectorOutputAdvance,selectorPrepareCarry,selectorRankCarry,selectorCommitCarry,drvEnterOps,drvEnterRegs,selectorVisitLeafHandler,selectorPrepareLeaf,selectorEmitLeaf_length,drvChildOps,selectorPrepareChild,drvChildRegs]),
    off 7 24 (by decide) (by simp [drvBlocks,selectorTaskGuard,selectorStackTaskRegs,selectorStackDispatch,drvPowerOps,selectorPrepareDepth,selectorOutputHandler,selectorPrepareOutput,selectorEmitDotProgram_length,selectorOutputAdvance,selectorPrepareCarry,selectorRankCarry,selectorCommitCarry,drvEnterOps,drvEnterRegs,selectorVisitLeafHandler,selectorPrepareLeaf,selectorEmitLeaf_length,drvChildOps,selectorPrepareChild,drvChildRegs]),
    off 8 28 (by decide) (by simp [drvBlocks,selectorTaskGuard,selectorStackTaskRegs,selectorStackDispatch,drvPowerOps,selectorPrepareDepth,selectorOutputHandler,selectorPrepareOutput,selectorEmitDotProgram_length,selectorOutputAdvance,selectorPrepareCarry,selectorRankCarry,selectorCommitCarry,drvEnterOps,drvEnterRegs,selectorVisitLeafHandler,selectorPrepareLeaf,selectorEmitLeaf_length,drvChildOps,selectorPrepareChild,drvChildRegs]),
    off 9 79 (by decide) (by simp [drvBlocks,selectorTaskGuard,selectorStackTaskRegs,selectorStackDispatch,drvPowerOps,selectorPrepareDepth,selectorOutputHandler,selectorPrepareOutput,selectorEmitDotProgram_length,selectorOutputAdvance,selectorPrepareCarry,selectorRankCarry,selectorCommitCarry,drvEnterOps,drvEnterRegs,selectorVisitLeafHandler,selectorPrepareLeaf,selectorEmitLeaf_length,drvChildOps,selectorPrepareChild,drvChildRegs]),
    off 10 94 (by decide) (by simp [drvBlocks,selectorTaskGuard,selectorStackTaskRegs,selectorStackDispatch,drvPowerOps,selectorPrepareDepth,selectorOutputHandler,selectorPrepareOutput,selectorEmitDotProgram_length,selectorOutputAdvance,selectorPrepareCarry,selectorRankCarry,selectorCommitCarry,drvEnterOps,drvEnterRegs,selectorVisitLeafHandler,selectorPrepareLeaf,selectorEmitLeaf_length,drvChildOps,selectorPrepareChild,drvChildRegs]),
    off 11 106 (by decide) (by simp [drvBlocks,selectorTaskGuard,selectorStackTaskRegs,selectorStackDispatch,drvPowerOps,selectorPrepareDepth,selectorOutputHandler,selectorPrepareOutput,selectorEmitDotProgram_length,selectorOutputAdvance,selectorPrepareCarry,selectorRankCarry,selectorCommitCarry,drvEnterOps,drvEnterRegs,selectorVisitLeafHandler,selectorPrepareLeaf,selectorEmitLeaf_length,drvChildOps,selectorPrepareChild,drvChildRegs]),
    off 12 107 (by decide) (by simp [drvBlocks,selectorTaskGuard,selectorStackTaskRegs,selectorStackDispatch,drvPowerOps,selectorPrepareDepth,selectorOutputHandler,selectorPrepareOutput,selectorEmitDotProgram_length,selectorOutputAdvance,selectorPrepareCarry,selectorRankCarry,selectorCommitCarry,drvEnterOps,drvEnterRegs,selectorVisitLeafHandler,selectorPrepareLeaf,selectorEmitLeaf_length,drvChildOps,selectorPrepareChild,drvChildRegs]),
    off 13 109 (by decide) (by simp [drvBlocks,selectorTaskGuard,selectorStackTaskRegs,selectorStackDispatch,drvPowerOps,selectorPrepareDepth,selectorOutputHandler,selectorPrepareOutput,selectorEmitDotProgram_length,selectorOutputAdvance,selectorPrepareCarry,selectorRankCarry,selectorCommitCarry,drvEnterOps,drvEnterRegs,selectorVisitLeafHandler,selectorPrepareLeaf,selectorEmitLeaf_length,drvChildOps,selectorPrepareChild,drvChildRegs]),
    off 14 110 (by decide) (by simp [drvBlocks,selectorTaskGuard,selectorStackTaskRegs,selectorStackDispatch,drvPowerOps,selectorPrepareDepth,selectorOutputHandler,selectorPrepareOutput,selectorEmitDotProgram_length,selectorOutputAdvance,selectorPrepareCarry,selectorRankCarry,selectorCommitCarry,drvEnterOps,drvEnterRegs,selectorVisitLeafHandler,selectorPrepareLeaf,selectorEmitLeaf_length,drvChildOps,selectorPrepareChild,drvChildRegs]),
    off 15 134 (by decide) (by simp [drvBlocks,selectorTaskGuard,selectorStackTaskRegs,selectorStackDispatch,drvPowerOps,selectorPrepareDepth,selectorOutputHandler,selectorPrepareOutput,selectorEmitDotProgram_length,selectorOutputAdvance,selectorPrepareCarry,selectorRankCarry,selectorCommitCarry,drvEnterOps,drvEnterRegs,selectorVisitLeafHandler,selectorPrepareLeaf,selectorEmitLeaf_length,drvChildOps,selectorPrepareChild,drvChildRegs]),
    off 16 135 (by decide) (by simp [drvBlocks,selectorTaskGuard,selectorStackTaskRegs,selectorStackDispatch,drvPowerOps,selectorPrepareDepth,selectorOutputHandler,selectorPrepareOutput,selectorEmitDotProgram_length,selectorOutputAdvance,selectorPrepareCarry,selectorRankCarry,selectorCommitCarry,drvEnterOps,drvEnterRegs,selectorVisitLeafHandler,selectorPrepareLeaf,selectorEmitLeaf_length,drvChildOps,selectorPrepareChild,drvChildRegs]),
    off 17 150 (by decide) (by simp [drvBlocks,selectorTaskGuard,selectorStackTaskRegs,selectorStackDispatch,drvPowerOps,selectorPrepareDepth,selectorOutputHandler,selectorPrepareOutput,selectorEmitDotProgram_length,selectorOutputAdvance,selectorPrepareCarry,selectorRankCarry,selectorCommitCarry,drvEnterOps,drvEnterRegs,selectorVisitLeafHandler,selectorPrepareLeaf,selectorEmitLeaf_length,drvChildOps,selectorPrepareChild,drvChildRegs]),
    off 18 151 (by decide) (by simp [drvBlocks,selectorTaskGuard,selectorStackTaskRegs,selectorStackDispatch,drvPowerOps,selectorPrepareDepth,selectorOutputHandler,selectorPrepareOutput,selectorEmitDotProgram_length,selectorOutputAdvance,selectorPrepareCarry,selectorRankCarry,selectorCommitCarry,drvEnterOps,drvEnterRegs,selectorVisitLeafHandler,selectorPrepareLeaf,selectorEmitLeaf_length,drvChildOps,selectorPrepareChild,drvChildRegs]),
    off 19 153 (by decide) (by simp [drvBlocks,selectorTaskGuard,selectorStackTaskRegs,selectorStackDispatch,drvPowerOps,selectorPrepareDepth,selectorOutputHandler,selectorPrepareOutput,selectorEmitDotProgram_length,selectorOutputAdvance,selectorPrepareCarry,selectorRankCarry,selectorCommitCarry,drvEnterOps,drvEnterRegs,selectorVisitLeafHandler,selectorPrepareLeaf,selectorEmitLeaf_length,drvChildOps,selectorPrepareChild,drvChildRegs]),
    off 20 154 (by decide) (by simp [drvBlocks,selectorTaskGuard,selectorStackTaskRegs,selectorStackDispatch,drvPowerOps,selectorPrepareDepth,selectorOutputHandler,selectorPrepareOutput,selectorEmitDotProgram_length,selectorOutputAdvance,selectorPrepareCarry,selectorRankCarry,selectorCommitCarry,drvEnterOps,drvEnterRegs,selectorVisitLeafHandler,selectorPrepareLeaf,selectorEmitLeaf_length,drvChildOps,selectorPrepareChild,drvChildRegs]),
    off 21 164 (by decide) (by simp [drvBlocks,selectorTaskGuard,selectorStackTaskRegs,selectorStackDispatch,drvPowerOps,selectorPrepareDepth,selectorOutputHandler,selectorPrepareOutput,selectorEmitDotProgram_length,selectorOutputAdvance,selectorPrepareCarry,selectorRankCarry,selectorCommitCarry,drvEnterOps,drvEnterRegs,selectorVisitLeafHandler,selectorPrepareLeaf,selectorEmitLeaf_length,drvChildOps,selectorPrepareChild,drvChildRegs]),
    off 22 188 (by decide) (by simp [drvBlocks,selectorTaskGuard,selectorStackTaskRegs,selectorStackDispatch,drvPowerOps,selectorPrepareDepth,selectorOutputHandler,selectorPrepareOutput,selectorEmitDotProgram_length,selectorOutputAdvance,selectorPrepareCarry,selectorRankCarry,selectorCommitCarry,drvEnterOps,drvEnterRegs,selectorVisitLeafHandler,selectorPrepareLeaf,selectorEmitLeaf_length,drvChildOps,selectorPrepareChild,drvChildRegs])⟩


/-! ## Generic pieces -/

/-- The signed test `[sub 28 left right, bltz 28 yes]`. -/
theorem RunLoads.guard {w : ℕ} {P : List EndStatement.Instr} (S : Set ℤ) {pc yes : ℕ}
    {left right l r : ℤ} {m : ℤ → BitVec w} (hcode : CodeAt P pc (selectorTaskGuard left right yes))
    (hw : 0 < w) (hlo : -((2:ℤ)^(w-1)) ≤ l-r) (hhi : l-r < (2:ℤ)^(w-1))
    (hl : m left = BitVec.ofInt w l) (hr : m right = BitVec.ofInt w r) :
    RunLoads P S 2 ⟨pc,m⟩
      ⟨if l < r then yes else pc+2,Function.update m 28 (BitVec.ofInt w (l-r))⟩ := by
  have hc : CodeAt P pc ([.sub 28 left right] ++ [.bltz 28 yes]) := hcode
  have hv : m left-m right = BitVec.ofInt w (l-r) := by
    rw [hl,hr,BitVec.sub_eq_add_neg,Int.sub_eq_add_neg,BitVec.ofInt_add,BitVec.ofInt_neg]
  have h1 : RunLoads P S 1 ⟨pc,m⟩ ⟨pc+1,Function.update m 28 (BitVec.ofInt w (l-r))⟩ := by
    have := runLoads_straight_noLoad (S := S) [.sub 28 left right] pc m hc.left
      (by simp [Straight]) (by simp)
    simpa [effects,effect,hv] using this
  have hd : (Function.update m 28 (BitVec.ofInt w (l-r)) 28).toInt = l-r := by
    rw [Function.update_self,BitVec.toInt_ofInt_eq_self hw hlo hhi]
  have hb : CodeAt P (pc+1) [.bltz 28 yes] := by simpa using hc.right
  by_cases hlr : l < r
  · have h2 := RunLoads.bltz_taken S hb (by rw [hd]; omega)
    simpa [hlr] using h1.trans h2
  · have h2 := RunLoads.bltz_next S hb (by rw [hd]; omega)
    simpa [hlr,Nat.add_assoc] using h1.trans h2

/-- Push the registers `regs` and jump with the negative constant in cell 4. -/
theorem RunLoads.pushJump {w : ℕ} {P : List EndStatement.Instr} (S : Set ℤ) {pc target : ℕ}
    (regs : List ℤ) (mid : ℤ → BitVec w) (p : ℤ) (payload : List ℕ)
    (hpush : CodeAt P pc (selectorStackPushWords regs))
    (hjmp : CodeAt P (pc+2*regs.length) [.bltz 4 target])
    (hw : 0 < w) (hp : 44 ≤ p) (hend : p+regs.length < (2:ℤ)^(w-1))
    (hregs : ∀ r ∈ regs, r < 44 ∧ r ≠ 20)
    (hdata : regs.map mid = payload.map (fun x : ℕ => BitVec.ofInt w (x:ℤ)))
    (hptr : mid 20 = BitVec.ofInt w p) (hone : mid 1 = 1) (hjump : (mid 4).toInt < 0) :
    RunLoads P S (2*regs.length+1) ⟨pc,mid⟩ ⟨target,selectorPushWordsState mid p regs⟩ ∧
    selectorPushWordsState mid p regs 20 = BitVec.ofInt w (p+regs.length) ∧
    SelectorStackData (selectorPushWordsState mid p regs) p payload ∧
    ∀ x : ℤ, x ≠ 20 → (x < p ∨ p+regs.length ≤ x) → selectorPushWordsState mid p regs x = mid x := by
  obtain ⟨-,hptr',hframe⟩ := selectorStackPushWords_continue [] [] mid regs p 0 hw (by omega) hend hptr hone
  obtain ⟨res,hrun,rfl⟩ := RunLoads.ofSegment (Q := fun n => n = selectorPushWordsState mid p regs)
    S hpush (by intro i j; simp [selectorStackPushWords,selectorStackPush]) (fun B A hB t => by
      obtain ⟨h1,-,-⟩ := selectorStackPushWords_continue B A mid regs p t hw (by omega) hend hptr hone
      refine ⟨_,?_,rfl⟩
      rw [hB] at h1
      simpa using h1)
  have hj' : (selectorPushWordsState mid p regs 4).toInt < 0 := by
    rw [hframe 4 (by decide) (Or.inl (by omega))]; exact hjump
  have hlen : (selectorStackPushWords regs).length = 2*regs.length := by simp
  refine ⟨?_,hptr',?_,hframe⟩
  · have := hrun.trans (RunLoads.bltz_taken S (hlen ▸ hjmp) hj')
    simpa using this
  · intro j
    have hh := congrArg List.length hdata
    simp only [List.length_map] at hh
    have hk : j.val < regs.length := by rw [hh]; exact j.isLt
    let k : Fin regs.length := ⟨j.val, hk⟩
    have hslot := selectorPushWordsState_data mid p regs k hregs hp
    have hval := congrArg (fun l : List (BitVec w) => l[j.val]?) hdata
    have hj := j.isLt
    simp only [List.getElem?_map,List.getElem?_eq_getElem hj,List.getElem?_eq_getElem hk,
      Option.map_some,Option.some.injEq] at hval
    exact hslot.trans hval

/-- Stack pops through the cursor in cell 20 read exactly the popped cells. -/
theorem popWords_loadsIn {w : ℕ} (hw : 0 < w) (regs : List ℤ)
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

/-! ## Handlers -/

variable {w : ℕ} {P : List EndStatement.Instr} {e : ℕ}

theorem drv_empty_run (S : Set ℤ) (hD : DrvCode P e) (m : ℤ → BitVec w) (p : ℤ)
    (hw : 0 < w) (hbase : m 21 = BitVec.ofInt w p) (hptr : m 20 = BitVec.ofInt w p)
    (hjump : (m 4).toInt < 0) :
    RunLoads P S 3 ⟨e,m⟩ ⟨e+189,Function.update m 28 0⟩ := by
  have hpos : (0 : ℤ) < 2^(w-1) := by positivity
  have h1 := RunLoads.guard S hD.guard hw (by rw [sub_self]; omega) (by rwa [sub_self]) hbase hptr
  have hz : BitVec.ofInt w (p-p) = 0 := by simp
  simp only [lt_irrefl,ite_false,hz] at h1
  have h2 := RunLoads.bltz_taken S hD.exit (m := Function.update m 28 0)
    (by rwa [Function.update_of_ne (by decide : (4:ℤ) ≠ 28)])
  exact h1.trans h2

theorem drv_fetch_run (S : Set ℤ) (hD : DrvCode P e)
    (m : ℤ → BitVec w) (s p : ℤ) (tag : Fin 3)
    (hw : 3 ≤ w) (hbase : 44 ≤ s) (hdepth : s+6 ≤ p)
    (hfit : p < (2:ℤ)^(w-1)) (h₁ : m 1 = 1)
    (hs : m 21 = BitVec.ofInt w s) (hp : m 20 = BitVec.ofInt w p)
    (htag : m (p-6) = BitVec.ofInt w tag.val) (hS : Set.Ico (p-6) p ⊆ S) :
    ∃ next, RunLoads P S (if tag.val = 0 then 16 else 18) ⟨e,m⟩
        ⟨if tag.val = 0 then e+107 else if tag.val = 1 then e+151 else e+19,next⟩ ∧
      next 20 = BitVec.ofInt w (p-6) ∧
      (∀ j : Fin 6, next (22+j.val) = m (p-6+j.val)) ∧
      (∀ x : ℤ, x ≠ 20 → x ≠ 28 → (x < 22 ∨ 28 ≤ x) → next x = m x) := by
  have hpos : (0 : ℤ) < 2^(w-1) := by positivity
  let regs := selectorStackTaskRegs.reverse
  let mid := Function.update m 28 (BitVec.ofInt w (s-p))
  have hlen : regs.length = 6 := rfl
  have hregs (r : ℤ) (hr : r ∈ regs) : 22 ≤ r ∧ r < 28 := by
    simp [regs,selectorStackTaskRegs] at hr
    rcases hr with h|h|h|h|h|h <;> omega
  -- the stack test
  have hg := RunLoads.guard S hD.guard (by omega) (by omega) (by omega) hs hp
  have hsp : s < p := by omega
  simp only [hsp,ite_true] at hg
  -- the pops
  have hmid20 : mid 20 = BitVec.ofInt w p := by simpa [mid] using hp
  have hmid1 : mid 1 = 1 := by simpa [mid] using h₁
  obtain ⟨-,hptr,hframe⟩ := selectorStackPopWords_continue [] [] mid regs p 0 (by omega)
    (by rw [hlen]; omega) hfit hmid20 hmid1
    (fun r hr => ⟨by have h := hregs r hr; omega,by have h := hregs r hr; omega⟩)
  obtain ⟨popped,hpopSteps,rfl,-⟩ := steps_ofSegment (Q := fun n => n = selectorPopWordsState mid p regs)
    hD.pop (fun B A hB t => by
      obtain ⟨h1,-,-⟩ := selectorStackPopWords_continue B A mid regs p t (by omega)
        (by rw [hlen]; omega) hfit hmid20 hmid1
        (fun r hr => ⟨by have h := hregs r hr; omega,by have h := hregs r hr; omega⟩)
      refine ⟨_,?_,rfl⟩
      rw [hB] at h1
      simpa [regs] using h1)
  have hpopLoads := popWords_loadsIn (by omega) regs
    (fun r hr => ⟨by have h := hregs r hr; omega,by have h := hregs r hr; omega⟩) P (e+3) mid p
    hD.pop (by rw [hlen]; omega) hfit hmid20 hmid1
  have hpop : RunLoads P S 12 ⟨e+3,mid⟩ ⟨e+15,selectorPopWordsState mid p regs⟩ :=
    ⟨by simpa [regs,selectorStackTaskRegs] using hpopSteps,
     by simpa [regs,selectorStackTaskRegs] using hpopLoads.mono (by
      intro z hz; apply hS; simp only [Set.mem_Ico,hlen] at hz ⊢; push_cast at hz; omega)⟩
  let popped := selectorPopWordsState mid p regs
  have hdata (j : Fin 6) : popped (22+j.val) = m (p-6+j.val) := by
    have hnodup : regs.Nodup := by decide
    have hreg (r : ℤ) (hr : r ∈ regs) : r < 44 ∧ r ≠ 20 := by
      have h := hregs r hr
      omega
    have hh : 44+(regs.length:ℤ) ≤ p := by rw [hlen]; omega
    let k : Fin regs.length := ⟨5-j.val, by rw [hlen]; omega⟩
    have hr : regs.get k = (22:ℤ)+j.val := by fin_cases j <;> rfl
    have hk : (k.val:ℤ) = 5-j.val := by
      have hle : j.val ≤ 5 := by omega
      dsimp [k]
      exact Int.ofNat_sub hle
    have hi : p-1-(k.val:ℤ) = p-6+j.val := by rw [hk]; omega
    have hx : p-6+(j.val:ℤ) ≠ 28 := by omega
    simpa only [popped,hr,hi,mid,Function.update_of_ne hx] using
      selectorPopWordsState_data mid p regs k hnodup hreg hh
  have htag' : popped 22 = BitVec.ofInt w tag.val := by
    have h : popped 22 = m (p-6) := by simpa using hdata ⟨0,by decide⟩
    exact h.trans htag
  have h₁' : popped 1 = 1 := (hframe 1 (by decide) (fun hr => by have h := hregs 1 hr; omega)).trans hmid1
  have hp20 : popped 20 = BitVec.ofInt w (p-6) := by simpa [hlen] using hptr
  have hpf (x : ℤ) (hx₁ : x ≠ 20) (hx₂ : x ≠ 28) (hx₃ : x < 22 ∨ 28 ≤ x) : popped x = m x :=
    (hframe x hx₁ (fun h => by have hh := hregs x h; omega)).trans (Function.update_of_ne hx₂ _ _)
  -- the dispatch
  have hdisp : CodeAt P (e+15) (selectorTaskGuard 22 1 (e+107) ++ selectorTaskGuard 28 1 (e+151)) :=
    hD.dispatch
  have hg1 := RunLoads.guard S hdisp.left (l := tag.val) (r := 1) (by omega) (by omega)
    (by have := tag.isLt; omega) htag' (by rw [h₁']; rfl)
  have hfinal (next : ℤ → BitVec w) (hn : ∀ x : ℤ, x ≠ 28 → next x = popped x) :
      next 20 = BitVec.ofInt w (p-6) ∧ (∀ j : Fin 6, next (22+j.val) = m (p-6+j.val)) ∧
      (∀ x : ℤ, x ≠ 20 → x ≠ 28 → (x < 22 ∨ 28 ≤ x) → next x = m x) := by
    refine ⟨(hn 20 (by decide)).trans hp20,fun j => ?_,fun x h1 h2 h3 => (hn x h2).trans (hpf x h1 h2 h3)⟩
    have hj : (j.val : ℤ) < 6 := by exact_mod_cast j.isLt
    exact (hn _ (by omega)).trans (hdata j)
  have hpre := hg.trans hpop
  by_cases h0 : tag.val = 0
  · have hlt : ((tag.val:ℕ):ℤ) < 1 := by omega
    simp only [hlt,ite_true] at hg1
    refine ⟨Function.update popped 28 (BitVec.ofInt w ((tag.val:ℤ)-1)),?_,
      hfinal _ (fun x hx => Function.update_of_ne hx _ _)⟩
    simpa [h0] using hpre.trans hg1
  · have hlt : ¬((tag.val:ℕ):ℤ) < 1 := by omega
    simp only [hlt,ite_false] at hg1
    let m₁ := Function.update popped 28 (BitVec.ofInt w ((tag.val:ℤ)-1))
    have hg2 := RunLoads.guard S (m := m₁) (by simpa using hdisp.right) (l := (tag.val:ℤ)-1) (r := 1)
      (by omega) (by omega) (by have := tag.isLt; omega) (by simp [m₁]) (by
        simp only [m₁,Function.update_of_ne (by decide : (1:ℤ) ≠ 28),h₁']; rfl)
    have hn (x : ℤ) (hx : x ≠ 28) :
        Function.update m₁ 28 (BitVec.ofInt w ((tag.val:ℤ)-1-1)) x = popped x := by
      simp [m₁,Function.update_of_ne hx]
    by_cases h1 : tag.val = 1
    · have hlt' : (tag.val:ℤ)-1 < 1 := by omega
      simp only [hlt',ite_true] at hg2
      refine ⟨_,?_,hfinal _ hn⟩
      simpa [h0,h1,Nat.add_assoc,selectorTaskGuard] using hpre.trans (hg1.trans hg2)
    · have hlt' : ¬((tag.val:ℤ)-1 < 1) := by omega
      simp only [hlt',ite_false] at hg2
      refine ⟨_,?_,hfinal _ hn⟩
      simpa [h0,h1,Nat.add_assoc,selectorTaskGuard] using hpre.trans (hg1.trans hg2)


theorem drv_enter_run (S : Set ℤ) (hD : DrvCode P e)
    (m : ℤ → BitVec w) (n base ib stride : ℕ) (p : ℤ)
    (hw : 0 < w) (hp : 44 ≤ p) (hend : p+12 < (2:ℤ)^(w-1))
    (hnfit : (n:ℤ) < (2:ℤ)^(w-1))
    (hptr : m 20 = BitVec.ofInt w p) (h₁ : m 1 = 1) (h₂ : m 2 = 0)
    (hjump : (m 4).toInt < 0) (htag : m 41 = 2)
    (hn : m 23 = BitVec.ofInt w (n+1:ℕ)) (hbase : m 24 = BitVec.ofInt w base)
    (hib : m 25 = BitVec.ofInt w ib) (hstride : m 26 = BitVec.ofInt w stride) :
    ∃ result, RunLoads P S 28 ⟨e+107,m⟩ ⟨e,result⟩ ∧
      result 20 = BitVec.ofInt w (p+12) ∧
      SelectorStackData result p ((SelectorBuildTask.outputs n base 0 0 0).words ++
        (SelectorBuildTask.children n base ib stride 0).words) ∧
      ∀ x : ℤ, x ≠ 20 → x ≠ 23 → x ≠ 28 → (x < p ∨ p+12 ≤ x) → result x = m x := by
  have hpos : (0:ℤ) < 2^(w-1) := by positivity
  have hn' : m 23 = BitVec.ofInt w ((n:ℤ)+1) := by exact_mod_cast hn
  have hg := RunLoads.guard S hD.visitGuard (l := (n:ℤ)+1) (r := 1) hw (by omega) (by omega) hn' h₁
  have hne : ¬((n:ℤ)+1 < 1) := by omega
  simp only [hne,ite_false] at hg
  set g := Function.update m 28 (BitVec.ofInt w ((n:ℤ)+1-1)) with hgdef
  have hkeep (x : ℤ) (hx : x ≠ 28) : g x = m x := Function.update_of_ne hx _ _
  have hops := RunLoads.regOps_noLoad S drvEnterOps (e+109) g hD.enterOps (by
    intro op hop d r; simp [drvEnterOps] at hop; subst hop; simp)
  let mid := drvEnterOps.foldl SelectorRegisterOp.apply g
  have hmid (x : ℤ) (hx : x ≠ 23) (hx' : x ≠ 28) : mid x = m x := by
    simp [mid,drvEnterOps,SelectorRegisterOp.apply,hx,hkeep x hx']
  have hn'' : mid 23 = BitVec.ofInt w n := by
    change g 23 - g 1 = _
    rw [hkeep 23 (by decide),hkeep 1 (by decide),hn,h₁,Nat.cast_add,Nat.cast_one,BitVec.ofInt_add]
    change BitVec.ofInt w n + 1 - 1 = _
    rw [BitVec.add_sub_cancel]
  let payload := (SelectorBuildTask.outputs n base 0 0 0).words ++
      (SelectorBuildTask.children n base ib stride 0).words
  have hdata : drvEnterRegs.map mid = payload.map (fun x : ℕ => BitVec.ofInt w (x:ℤ)) := by
    have h41 := hmid 41 (by decide) (by decide)
    have h24 := hmid 24 (by decide) (by decide)
    have h25 := hmid 25 (by decide) (by decide)
    have h26 := hmid 26 (by decide) (by decide)
    have h1 := hmid 1 (by decide) (by decide)
    have h2 := hmid 2 (by decide) (by decide)
    simp [drvEnterRegs,payload,SelectorBuildTask.words,hn'',h41,h24,h25,h26,h1,h2,h₁,h₂,hbase,hib,
      hstride,htag]
  have hregs (r : ℤ) (hr : r ∈ drvEnterRegs) : r < 44 ∧ r ≠ 20 := by
    simp [drvEnterRegs] at hr
    rcases hr with h|h|h|h|h|h|h <;> omega
  obtain ⟨hpush,hptr',hfields,hf⟩ := RunLoads.pushJump S drvEnterRegs mid p payload hD.enterPush
    (by simpa [drvEnterRegs] using hD.enterJump) hw hp (by simpa [drvEnterRegs] using hend) hregs hdata
    ((hmid 20 (by decide) (by decide)).trans hptr) ((hmid 1 (by decide) (by decide)).trans h₁)
    (by rw [hmid 4 (by decide) (by decide)]; exact hjump)
  refine ⟨_,?_,by simpa [drvEnterRegs] using hptr',hfields,?_⟩
  · have := hg.trans (hops.trans hpush)
    simpa [drvEnterOps,drvEnterRegs] using this
  · intro x h20 h23 h28 hout
    exact (hf x h20 (by simpa [drvEnterRegs] using hout)).trans (hmid x h23 h28)

theorem drv_child_run (S : Set ℤ) (hD : DrvCode P e)
    (m : ℤ → BitVec w) (a b n base ib stride d : ℕ) (p spaceTable offsetTable : ℤ)
    (hw : 0 < w) (hp : 44 ≤ p) (hend : p+12 < (2:ℤ)^(w-1)) (hd : d < b)
    (hbfit : (b:ℤ) ≤ (2:ℤ)^(w-1))
    (hsp : 30 < spaceTable+n ∧ spaceTable+n < (2:ℤ)^(w-1))
    (hof : 30 < offsetTable+n ∧ offsetTable+n < (2:ℤ)^(w-1))
    (hst : m 31 = BitVec.ofInt w spaceTable) (hot : m 32 = BitVec.ofInt w offsetTable)
    (hspace : m (spaceTable+n) = BitVec.ofInt w (selectorTraceSpace a b n))
    (hoffset : m (offsetTable+n) = BitVec.ofInt w (selectorTraceOffset a b n))
    (hptr : m 20 = BitVec.ofInt w p) (h₁ : m 1 = 1) (h₂ : m 2 = 0)
    (hjump : (m 4).toInt < 0) (htag : m 22 = 1) (hb : m 33 = BitVec.ofInt w b)
    (hn : m 23 = BitVec.ofInt w n) (hbase : m 24 = BitVec.ofInt w base)
    (hib : m 25 = BitVec.ofInt w ib) (hstride : m 26 = BitVec.ofInt w stride)
    (hdigit : m 27 = BitVec.ofInt w d) (hS : spaceTable+n ∈ S ∧ offsetTable+n ∈ S) :
    ∃ result, RunLoads P S 37 ⟨e+151,m⟩ ⟨e,result⟩ ∧
      result 20 = BitVec.ofInt w (p+12) ∧
      SelectorStackData result p ((SelectorBuildTask.children n base ib stride (d+1)).words ++
        (SelectorBuildTask.visit n (selectorTraceChildBase a b n base ⟨d,hd⟩) (ib+stride*d)
          (stride*b)).words) ∧
      ∀ x : ℤ, x ≠ 20 → x ≠ 27 → x ≠ 28 → x ≠ 29 → x ≠ 30 → x ≠ 36 → x ≠ 37 → x ≠ 38 →
        (x < p ∨ p+12 ≤ x) → result x = m x := by
  have hpos : (0:ℤ) < 2^(w-1) := by positivity
  have hlt : (d:ℤ) < b := by exact_mod_cast hd
  have hg := RunLoads.guard S hD.childGuard (l := (d:ℤ)) (r := (b:ℤ)) hw (by omega) (by omega)
    hdigit hb
  simp only [hlt,ite_true] at hg
  set g := Function.update m 28 (BitVec.ofInt w ((d:ℤ)-b)) with hgdef
  have hkeep (x : ℤ) (hx : x ≠ 28) : g x = m x := Function.update_of_ne hx _ _
  have eSpace : (g 31 + g 23).toInt = spaceTable+n := by
    rw [hkeep 31 (by decide),hkeep 23 (by decide),hst,hn,← BitVec.ofInt_add,
      BitVec.toInt_ofInt_eq_self hw (by omega) hsp.2]
  have eOffset : (g 32 + g 23).toInt = offsetTable+n := by
    rw [hkeep 32 (by decide),hkeep 23 (by decide),hot,hn,← BitVec.ofInt_add,
      BitVec.toInt_ofInt_eq_self hw (by omega) hof.2]
  have hops := RunLoads.regOps (S := S) drvChildOps (e+154) g hD.childOps (by
    intro k hk dd r hop
    simp only [drvChildOps,selectorPrepareDepth,selectorPrepareChild,List.cons_append,
      List.nil_append,List.length_cons,List.length_nil] at hk hop
    interval_cases k <;> simp at hop
    · obtain ⟨rfl,rfl⟩ := hop
      simpa [drvChildOps,selectorPrepareDepth,SelectorRegisterOp.apply,eSpace] using hS.1
    · obtain ⟨rfl,rfl⟩ := hop
      simpa [drvChildOps,selectorPrepareDepth,SelectorRegisterOp.apply,Function.update_apply,eOffset] using hS.2)
  let depth := selectorPrepareDepth.foldl SelectorRegisterOp.apply g
  let child := selectorPrepareChild.foldl SelectorRegisterOp.apply depth
  let mid := drvChildOps.foldl SelectorRegisterOp.apply g
  obtain ⟨hs',_,hf⟩ := selectorPrepareDepth_regs a b n spaceTable offsetTable g hw hsp hof
    ((hkeep 23 (by decide)).trans hn) ((hkeep 31 (by decide)).trans hst)
    ((hkeep 32 (by decide)).trans hot) ((hkeep _ (by omega)).trans hspace)
    ((hkeep _ (by omega)).trans hoffset)
  have hdepth (x : ℤ) (h28 : x ≠ 28) (h29 : x ≠ 29) (h30 : x ≠ 30) : depth x = m x :=
    (hf x h28 h29 h30).trans (hkeep x h28)
  obtain ⟨hcb,hci,hcs,hcf⟩ := selectorPrepareChild_regs depth a b n base ib stride d hd
    ((hdepth 24 (by decide) (by decide) (by decide)).trans hbase)
    ((hdepth 25 (by decide) (by decide) (by decide)).trans hib)
    ((hdepth 26 (by decide) (by decide) (by decide)).trans hstride)
    ((hdepth 27 (by decide) (by decide) (by decide)).trans hdigit) hs'
    ((hdepth 33 (by decide) (by decide) (by decide)).trans hb)
  have hchild (x : ℤ) (h28 : x ≠ 28) (h29 : x ≠ 29) (h30 : x ≠ 30)
      (h36 : x ≠ 36) (h37 : x ≠ 37) (h38 : x ≠ 38) : child x = m x :=
    (hcf x h36 h37 h38).trans (hdepth x h28 h29 h30)
  have hmid : mid = Function.update child 27 (child 27+child 1) := by
    simp [mid,child,depth,drvChildOps,List.foldl_append,SelectorRegisterOp.apply]
  have hkeep' (x : ℤ) (h27 : x ≠ 27) (h28 : x ≠ 28) (h29 : x ≠ 29) (h30 : x ≠ 30)
      (h36 : x ≠ 36) (h37 : x ≠ 37) (h38 : x ≠ 38) : mid x = m x := by
    rw [hmid,Function.update_of_ne h27,hchild x h28 h29 h30 h36 h37 h38]
  have hd' : mid 27 = BitVec.ofInt w (d+1:ℕ) := by
    rw [hmid,Function.update_self,hchild 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hchild 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hdigit,h₁,Nat.cast_add,BitVec.ofInt_add]
    rfl
  let payload := (SelectorBuildTask.children n base ib stride (d+1)).words ++
      (SelectorBuildTask.visit n (selectorTraceChildBase a b n base ⟨d,hd⟩) (ib+stride*d) (stride*b)).words
  have hdata : drvChildRegs.map mid = payload.map (fun x : ℕ => BitVec.ofInt w (x:ℤ)) := by
    have hw₃₆ : mid 36 = BitVec.ofInt w (selectorTraceChildBase a b n base ⟨d,hd⟩) := by
      rw [hmid,Function.update_of_ne (by decide : (36:ℤ) ≠ 27)]; exact hcb
    have hw₃₇ : mid 37 = BitVec.ofInt w (ib+stride*d:ℕ) := by
      rw [hmid,Function.update_of_ne (by decide : (37:ℤ) ≠ 27)]; exact hci
    have hw₃₈ : mid 38 = BitVec.ofInt w (stride*b:ℕ) := by
      rw [hmid,Function.update_of_ne (by decide : (38:ℤ) ≠ 27)]; exact hcs
    have k22 := hkeep' 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have k23 := hkeep' 23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have k24 := hkeep' 24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have k25 := hkeep' 25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have k26 := hkeep' 26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have k2 := hkeep' 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp [drvChildRegs,payload,SelectorBuildTask.words,hd',hw₃₆,hw₃₇,hw₃₈,k22,k23,k24,k25,k26,k2,
      htag,hn,hbase,hib,hstride,h₂]
    norm_cast
  have hregs (r : ℤ) (hr : r ∈ drvChildRegs) : r < 44 ∧ r ≠ 20 := by
    simp [drvChildRegs] at hr
    rcases hr with h|h|h|h|h|h|h|h|h|h <;> omega
  obtain ⟨hpush,hptr',hfields,hf'⟩ := RunLoads.pushJump S drvChildRegs mid p payload hD.childPush
    (by simpa [drvChildRegs] using hD.childJump) hw hp (by simpa [drvChildRegs] using hend) hregs hdata
    ((hkeep' 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hptr)
    ((hkeep' 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h₁)
    (by rw [hkeep' 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact hjump)
  refine ⟨_,?_,by simpa [drvChildRegs] using hptr',hfields,?_⟩
  · have := hg.trans (hops.trans hpush)
    simpa [drvChildOps,drvChildRegs,selectorPrepareDepth,selectorPrepareChild] using this
  · intro x h20 h27 h28 h29 h30 h36 h37 h38 hout
    exact (hf' x h20 (by simpa [drvChildRegs] using hout)).trans (hkeep' x h27 h28 h29 h30 h36 h37 h38)

set_option maxRecDepth 100000 in
theorem selectorVisitLeafHandler_noLoad :
    ∀ i j, EndStatement.Instr.load i j ∉ selectorVisitLeafHandler := noLoad_of_all (by rfl)

set_option maxRecDepth 100000 in
theorem selectorOutputHandler_noLoad (e : ℕ) :
    ∀ i j, EndStatement.Instr.load i j ∉ selectorOutputHandler e := noLoad_of_all (by rfl)

set_option maxRecDepth 100000 in
theorem selectorOutputAdvance_noLoad (e : ℕ) :
    ∀ i j, EndStatement.Instr.load i j ∉ selectorOutputAdvance e := noLoad_of_all (by rfl)

theorem drv_leaf_run (S : Set ℤ) (hD : DrvCode P e)
    (m : ℤ → BitVec w) (p dst src zero : ℤ)
    (hw : 0 < w) (hp : 12 ≤ p) (hend : p+6 < (2:ℤ)^(w-1))
    (hptr : m 0 = BitVec.ofInt w p) (h₁ : m 1 = 1) (h₂ : m 2 = 0)
    (hjump : (m 4).toInt < 0) (hn : m 23 = 0)
    (hdst : m 24 = BitVec.ofInt w dst) (hsrc : m 25 = BitVec.ofInt w src)
    (hz : m 35 = BitVec.ofInt w zero) :
    ∃ result, RunLoads P S 18 ⟨e+107,m⟩ ⟨e,result⟩ ∧
      result 0 = BitVec.ofInt w (p+6) ∧ (selectorLeafRecord dst src zero).Loaded result p ∧
      ∀ x : ℤ, x ≠ 0 → x ≠ 7 → x ≠ 8 → x ≠ 10 → x ≠ 28 →
        (x < p ∨ p+6 ≤ x) → result x = m x := by
  have hpos : (0:ℤ) < 2^(w-1) := by positivity
  have hg := RunLoads.guard S hD.visitGuard (l := 0) (r := 1) hw (by omega) (by omega) hn h₁
  simp only [show (0:ℤ) < 1 by decide,ite_true] at hg
  set mid := Function.update m 28 (BitVec.ofInt w (0-1)) with hmid
  have hkeep (x : ℤ) (hx : x ≠ 28) : mid x = m x := Function.update_of_ne hx _ _
  obtain ⟨result,hrun,hptr',hdata,hf⟩ := RunLoads.ofSegment (Q := fun result =>
      result 0 = BitVec.ofInt w (p+6) ∧ (selectorLeafRecord dst src zero).Loaded result p ∧
      ∀ x : ℤ, x ≠ 0 → x ≠ 7 → x ≠ 8 → x ≠ 10 → (x < p ∨ p+6 ≤ x) → result x = mid x)
    S hD.leaf selectorVisitLeafHandler_noLoad (fun B A hB t => by
      obtain ⟨r,h1,h2⟩ := selectorVisitLeafHandler_continue B A mid p dst src zero t hw hp hend
        ((hkeep 0 (by decide)).trans hptr) ((hkeep 1 (by decide)).trans h₁)
        ((hkeep 2 (by decide)).trans h₂) ((hkeep 24 (by decide)).trans hdst)
        ((hkeep 25 (by decide)).trans hsrc) ((hkeep 35 (by decide)).trans hz)
      refine ⟨r,?_,h2⟩
      rw [hB] at h1
      simpa [selectorVisitLeafHandler,selectorPrepareLeaf,selectorEmitLeaf_length] using h1)
  have hj' : (result 4).toInt < 0 := by
    rw [hf 4 (by decide) (by decide) (by decide) (by decide) (Or.inl (by omega)),hkeep 4 (by decide)]
    exact hjump
  have hlen : selectorVisitLeafHandler.length = 15 := by
    simp [selectorVisitLeafHandler,selectorPrepareLeaf,selectorEmitLeaf_length]
  have hb := RunLoads.bltz_taken S (by simpa [hlen] using hD.leafJump) hj'
  refine ⟨result,?_,hptr',hdata,?_⟩
  · have := hg.trans (hrun.trans hb)
    simpa [hlen] using this
  · intro x hx₁ hx₂ hx₃ hx₄ hx₅ hout
    exact (hf x hx₁ hx₂ hx₃ hx₄ hout).trans (hkeep x hx₅)

theorem drv_endChildren_run (S : Set ℤ) (hD : DrvCode P e)
    (m : ℤ → BitVec w) (b d : ℕ) (hw : 0 < w)
    (hd : b ≤ d) (hfit : (d:ℤ)-b < (2:ℤ)^(w-1))
    (hjump : (m 4).toInt < 0) (hb : m 33 = BitVec.ofInt w b)
    (hdigit : m 27 = BitVec.ofInt w d) :
    RunLoads P S 3 ⟨e+151,m⟩ ⟨e,Function.update m 28 (BitVec.ofInt w ((d:ℤ)-b))⟩ := by
  have hpos : (0:ℤ) < 2^(w-1) := by positivity
  have hg := RunLoads.guard S hD.childGuard (l := (d:ℤ)) (r := (b:ℤ)) hw (by omega) hfit hdigit hb
  have hlt : ¬((d:ℤ) < b) := by omega
  simp only [hlt,ite_false] at hg
  have hb' := RunLoads.bltz_taken S hD.childEnd (m := Function.update m 28 (BitVec.ofInt w ((d:ℤ)-b)))
    (by rwa [Function.update_of_ne (by decide : (4:ℤ) ≠ 28)])
  simpa using hg.trans hb'

theorem drv_outputGate_run (S : Set ℤ) (hD : DrvCode P e)
    (m : ℤ → BitVec w) (a n index : ℕ) (powTable : ℤ)
    (hw : 0 < w) (hpf : 43 < powTable+n ∧ powTable+n < (2:ℤ)^(w-1))
    (hlo : -((2:ℤ)^(w-1)) ≤ (index:ℤ)-(a^(n+1):ℕ))
    (hhi : (index:ℤ)-(a^(n+1):ℕ) < (2:ℤ)^(w-1))
    (hjump : (m 4).toInt < 0) (hn : m 23 = BitVec.ofInt w n)
    (hindex : m 25 = BitVec.ofInt w index) (hpt : m 42 = BitVec.ofInt w powTable)
    (hpow : m (powTable+n) = BitVec.ofInt w (a^(n+1):ℕ)) (hS : powTable+n ∈ S) :
    RunLoads P S (if index < a^(n+1) then 4 else 5) ⟨e+19,m⟩
      ⟨if index < a^(n+1) then e+24 else e,
       Function.update (Function.update m 43 (BitVec.ofInt w (a^(n+1):ℕ)))
        28 (BitVec.ofInt w ((index:ℤ)-(a^(n+1):ℕ)))⟩ := by
  have hpos : (0:ℤ) ≤ 2^(w-1) := by positivity
  have hd : (m 42 + m 23).toInt = powTable+n := by
    rw [hpt,hn,← BitVec.ofInt_add,BitVec.toInt_ofInt_eq_self hw (by omega) hpf.2]
  have hops := RunLoads.regOps (S := S) drvPowerOps (e+19) m hD.power (by
    intro k hk dd r hop
    simp only [drvPowerOps,List.length_cons,List.length_nil] at hk hop
    interval_cases k <;> simp at hop
    obtain ⟨rfl,rfl⟩ := hop
    simpa [drvPowerOps,SelectorRegisterOp.apply,hd] using hS)
  let mid := drvPowerOps.foldl SelectorRegisterOp.apply m
  have hm : mid = Function.update (Function.update m 28 (m 42+m 23)) 43
      (BitVec.ofInt w (a^(n+1):ℕ)) := by
    have hm' : mid = Function.update (Function.update m 28 (m 42+m 23)) 43
        ((Function.update m 28 (m 42+m 23)) ((m 42+m 23).toInt)) := rfl
    rw [hm',hd,Function.update_of_ne (by omega : powTable+n ≠ 28),hpow]
  have h43 : mid 43 = BitVec.ofInt w (a^(n+1):ℕ) := by rw [hm,Function.update_self]
  have hmid (x : ℤ) (hx : x ≠ 28) (hy : x ≠ 43) : mid x = m x := by
    rw [hm,Function.update_of_ne hy,Function.update_of_ne hx]
  have hg := RunLoads.guard S hD.outGuard (m := mid) (l := (index:ℤ)) (r := ((a^(n+1):ℕ):ℤ)) hw hlo hhi
    ((hmid 25 (by decide) (by decide)).trans hindex) h43
  have hnxt : Function.update mid 28 (BitVec.ofInt w ((index:ℤ)-(a^(n+1):ℕ))) =
      Function.update (Function.update m 43 (BitVec.ofInt w (a^(n+1):ℕ)))
        28 (BitVec.ofInt w ((index:ℤ)-(a^(n+1):ℕ))) := by
    rw [hm]
    funext x
    by_cases hx : x = 28 <;> by_cases hx' : x = 43 <;> simp [hx,hx']
  rw [hnxt] at hg
  have hcast : ((index:ℤ) < ((a^(n+1):ℕ):ℤ)) ↔ index < a^(n+1) := by exact_mod_cast Iff.rfl
  by_cases h : index < a^(n+1)
  · have h' : (index:ℤ) < ((a^(n+1):ℕ):ℤ) := hcast.mpr h
    simp only [h',ite_true] at hg
    simpa [h,drvPowerOps] using hops.trans hg
  · have h' : ¬((index:ℤ) < ((a^(n+1):ℕ):ℤ)) := fun hh => h (hcast.mp hh)
    simp only [h',ite_false] at hg
    have hj : ((Function.update (Function.update m 43 (BitVec.ofInt w (a^(n+1):ℕ)))
        28 (BitVec.ofInt w ((index:ℤ)-(a^(n+1):ℕ)))) 4).toInt < 0 := by
      rwa [Function.update_of_ne (by decide : (4:ℤ) ≠ 28),Function.update_of_ne (by decide : (4:ℤ) ≠ 43)]
    have hb := RunLoads.bltz_taken S hD.outEnd hj
    simpa [h,drvPowerOps] using hops.trans (hg.trans hb)


private theorem loaded_transfer {r : SelectorRecord} {p : ℤ} {m m' : ℤ → BitVec w}
    (h : r.Loaded m p) (hf : ∀ x : ℤ, p ≤ x → x < p+6 → m' x = m x) : r.Loaded m' p := by
  unfold SelectorRecord.Loaded at h ⊢
  rw [hf p (by omega) (by omega),hf (p+1) (by omega) (by omega),
    hf (p+2) (by omega) (by omega),hf (p+3) (by omega) (by omega),
    hf (p+4) (by omega) (by omega),hf (p+5) (by omega) (by omega)]
  exact h

theorem drv_outputLive_run (S : Set ℤ) (hD : DrvCode P e)
    (m : ℤ → BitVec w) (a b n base index head tail : ℕ)
    (p stack temp coeff spaceTable offsetTable : ℤ)
    (hi : index < a^(n+1)) (hh : head < a) (hw : 0 < w) (ha' : (a:ℤ) ≤ (2:ℤ)^(w-1))
    (hstack : 44 ≤ stack) (hsep : stack+6 ≤ p) (hend : p+6+12*(b:ℤ) < (2:ℤ)^(w-1))
    (hsp : 30 < spaceTable+n ∧ spaceTable+n < (2:ℤ)^(w-1))
    (hof : 30 < offsetTable+n ∧ offsetTable+n < (2:ℤ)^(w-1))
    (hst : m 31 = BitVec.ofInt w spaceTable) (hot : m 32 = BitVec.ofInt w offsetTable)
    (hspace : m (spaceTable+n) = BitVec.ofInt w (selectorTraceSpace a b n))
    (hoffset : m (offsetTable+n) = BitVec.ofInt w (selectorTraceOffset a b n))
    (hrp : m 0 = BitVec.ofInt w p) (hsptr : m 20 = BitVec.ofInt w stack)
    (h₁ : m 1 = 1) (h₂ : m 2 = 0) (hjump : (m 4).toInt < 0) (htemp : m 5 = BitVec.ofInt w temp)
    (htag : m 22 = 2) (hn : m 23 = BitVec.ofInt w n) (hbase : m 24 = BitVec.ofInt w base)
    (hindex : m 25 = BitVec.ofInt w index) (hhead : m 26 = BitVec.ofInt w head)
    (htail : m 27 = BitVec.ofInt w tail) (hb : m 33 = BitVec.ofInt w b)
    (hcoeff : m 34 = BitVec.ofInt w coeff) (ha : m 39 = BitVec.ofInt w a)
    (hS : spaceTable+n ∈ S ∧ offsetTable+n ∈ S) :
    let dst : ℤ := selectorTraceAddress a b (n+1) base ⟨index,hi⟩
    let src : ℤ := (base+selectorTraceOffset a b n+tail : ℕ)
    let rank := selectorNextRank a head tail
    let advance := if head+1 < a then 12 else 15
    ∃ result, RunLoads P S (29*b+40+advance) ⟨e+24,m⟩ ⟨e,result⟩ ∧
      result 0 = BitVec.ofInt w (p+6+12*(b:ℤ)) ∧ result 20 = BitVec.ofInt w (stack+6) ∧
      SelectorStackData result stack (SelectorBuildTask.outputs n base (index+1) rank.1 rank.2).words ∧
      (selectorClearRecord dst).Loaded result p ∧
      (∀ i : Fin b, selectorRecordsLoaded result (p+6+12*(i.val:ℤ))
        (selectorMaddRecords temp (coeff+head*b+i.val) (src+i.val*selectorTraceSpace a b n) dst)) ∧
      (∀ x : ℤ, ((x < 0 ∨ 44 ≤ x) ∨ x ∈ [1,2,4,5,21,31,32,33,34,35,39,41,42]) → (x < stack ∨ stack+6 ≤ x) →
        (x < p ∨ p+6+12*(b:ℤ) ≤ x) → result x = m x) := by
  intro dst src rank advance
  have hpos : (0:ℤ) ≤ 2^(w-1) := by positivity
  have hp : 44 ≤ p := by omega
  have eSpace : (m 31 + m 23).toInt = spaceTable+n := by
    rw [hst,hn,← BitVec.ofInt_add,BitVec.toInt_ofInt_eq_self hw (by omega) hsp.2]
  have eOffset : (m 32 + m 23).toInt = offsetTable+n := by
    rw [hot,hn,← BitVec.ofInt_add,BitVec.toInt_ofInt_eq_self hw (by omega) hof.2]
  have hprep := RunLoads.regOps (S := S) selectorPrepareDepth (e+24) m hD.outDepth (by
    intro k hk dd r hop
    simp only [selectorPrepareDepth,List.length_cons,List.length_nil] at hk hop
    interval_cases k <;> simp at hop
    · obtain ⟨rfl,rfl⟩ := hop
      simpa [selectorPrepareDepth,SelectorRegisterOp.apply,eSpace] using hS.1
    · obtain ⟨rfl,rfl⟩ := hop
      simpa [selectorPrepareDepth,SelectorRegisterOp.apply,Function.update_apply,eOffset] using hS.2)
  let setup := selectorPrepareDepth.foldl SelectorRegisterOp.apply m
  obtain ⟨hs,ho,hf⟩ := selectorPrepareDepth_regs a b n spaceTable offsetTable m hw hsp hof
    hn hst hot hspace hoffset
  have hsetup (x : ℤ) (hx : x ≠ 28) (hy : x ≠ 29) (hz : x ≠ 30) : setup x = m x := hf x hx hy hz
  have hohlen : (selectorOutputHandler (e+28)).length = 51 := by
    simp [selectorOutputHandler,selectorPrepareOutput,selectorEmitDotProgram_length]
  obtain ⟨dot,hdotRun,hrp',hc,hm,hdframe⟩ := RunLoads.ofSegment (Q := fun result =>
      result 0 = BitVec.ofInt w (p+6+12*(b:ℤ)) ∧
      (selectorClearRecord dst).Loaded result p ∧
      (∀ i : Fin b, selectorRecordsLoaded result (p+6+12*(i.val:ℤ))
        (selectorMaddRecords temp (coeff+head*b+i.val)
          (src+i.val*selectorTraceSpace a b n) dst)) ∧
      ∀ x : ℤ, x ≠ 0 → x ≠ 3 → x ≠ 6 → x ≠ 7 → x ≠ 8 → x ≠ 9 →
        (x < p ∨ p+6+12*(b:ℤ) ≤ x) → result x = setup x)
    S hD.outHandler (selectorOutputHandler_noLoad (e+28)) (fun B A hB t => by
      obtain ⟨r,h1,h2⟩ := selectorOutputHandler_continue B A setup a b n base index head tail p temp coeff
        t hi hw (by omega) hend
        ((hsetup 0 (by decide) (by decide) (by decide)).trans hrp)
        ((hsetup 1 (by decide) (by decide) (by decide)).trans h₁)
        ((hsetup 2 (by decide) (by decide) (by decide)).trans h₂)
        (by rwa [hsetup 4 (by decide) (by decide) (by decide)])
        ((hsetup 5 (by decide) (by decide) (by decide)).trans htemp)
        ((hsetup 24 (by decide) (by decide) (by decide)).trans hbase)
        ((hsetup 25 (by decide) (by decide) (by decide)).trans hindex)
        ((hsetup 26 (by decide) (by decide) (by decide)).trans hhead)
        ((hsetup 27 (by decide) (by decide) (by decide)).trans htail) hs ho
        ((hsetup 33 (by decide) (by decide) (by decide)).trans hb)
        ((hsetup 34 (by decide) (by decide) (by decide)).trans hcoeff)
      refine ⟨r,?_,h2⟩
      rw [hB] at h1
      rw [hohlen]
      exact h1)
  have hsmall (x : ℤ) (hx : x < 44) (h0 : x ≠ 0) (h3 : x ≠ 3) (h6 : x ≠ 6) (h7 : x ≠ 7)
      (h8 : x ≠ 8) (h9 : x ≠ 9) (h28 : x ≠ 28) (h29 : x ≠ 29) (h30 : x ≠ 30) : dot x = m x :=
    (hdframe x h0 h3 h6 h7 h8 h9 (Or.inl (by omega))).trans (hsetup x h28 h29 h30)
  have m1 : dot 1 = 1 := (hsmall 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)).trans h₁
  have m2 : dot 2 = 0 := (hsmall 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)).trans h₂
  have m4 : (dot 4).toInt < 0 := by
    rw [hsmall 4 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact hjump
  have m39 : dot 39 = BitVec.ofInt w a := (hsmall 39 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)).trans ha
  have m25 := (hsmall 25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)).trans hindex
  have m26 := (hsmall 26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)).trans hhead
  have m27 := (hsmall 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)).trans htail
  have hoalen : (selectorOutputAdvance (e+79)).length = 15 := by
    simp [selectorOutputAdvance,selectorPrepareCarry,selectorRankCarry,selectorCommitCarry]
  obtain ⟨carried,hcaRun,hidx,hhead',htail',hcframe⟩ := RunLoads.ofSegment (Q := fun result =>
      result 25 = BitVec.ofInt w ((index:ℤ)+1) ∧ result 26 = BitVec.ofInt w rank.1 ∧
      result 27 = BitVec.ofInt w rank.2 ∧
      ∀ x : ℤ, x ≠ 10 → x ≠ 11 → x ≠ 12 → x ≠ 13 → x ≠ 14 →
        x ≠ 25 → x ≠ 26 → x ≠ 27 → result x = dot x)
    (F := 8+(if head+1 < a then 4 else 7))
    S hD.outAdvance (selectorOutputAdvance_noLoad (e+79)) (fun B A hB t => by
      obtain ⟨r,h1,h2⟩ := selectorOutputAdvance_continue B A dot a index head tail t hw ha' hh m1 m2 m39
        m25 m26 m27
      refine ⟨r,?_,h2⟩
      rw [hB] at h1
      rw [hoalen]
      exact h1)
  have hcarried (x : ℤ) (hx₁ : x ≠ 10) (hx₂ : x ≠ 11) (hx₃ : x ≠ 12)
      (hx₄ : x ≠ 13) (hx₅ : x ≠ 14) (hx₆ : x ≠ 25) (hx₇ : x ≠ 26) (hx₈ : x ≠ 27) :
      carried x = dot x := hcframe x hx₁ hx₂ hx₃ hx₄ hx₅ hx₆ hx₇ hx₈
  have hfixed (x : ℤ) (hx : x = 20 ∨ x = 22 ∨ x = 23 ∨ x = 24) : carried x = m x := by
    rcases hx with h|h|h|h <;> subst x <;>
      (rw [hcarried _ (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)]; exact hsmall _ (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))
  let payload := (SelectorBuildTask.outputs n base (index+1) rank.1 rank.2).words
  have hfields : selectorStackTaskRegs.map carried = payload.map (fun x : ℕ => BitVec.ofInt w (x:ℤ)) := by
    simp [selectorStackTaskRegs,payload,SelectorBuildTask.words,hidx,hhead',htail',rank,
      hfixed 22 (by decide),hfixed 23 (by decide),hfixed 24 (by decide),htag,hn,hbase]
    norm_cast
  have hregs (r : ℤ) (hr : r ∈ selectorStackTaskRegs) : r < 44 ∧ r ≠ 20 := by
    simp [selectorStackTaskRegs] at hr
    rcases hr with h|h|h|h|h|h <;> omega
  have hc1 : carried 1 = 1 := (hcarried 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).trans m1
  have hc4 : (carried 4).toInt < 0 := by
    rw [hcarried 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact m4
  have hcsp : carried 20 = BitVec.ofInt w stack := (hfixed 20 (by decide)).trans hsptr
  obtain ⟨hpush,hps,hpayload,hpframe⟩ := RunLoads.pushJump S selectorStackTaskRegs carried stack
    payload hD.outPush (by simpa [selectorStackTaskRegs] using hD.outJump) hw hstack
    (by simp [selectorStackTaskRegs]; omega) hregs hfields hcsp hc1 hc4
  let result := selectorPushWordsState carried stack selectorStackTaskRegs
  have hrecord (x : ℤ) (hx : p ≤ x) : result x = dot x := by
    exact (hpframe x (by omega) (Or.inr (by simp [selectorStackTaskRegs]; omega))).trans
      (hcarried x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  have hrp'' : result 0 = BitVec.ofInt w (p+6+12*(b:ℤ)) := by
    change selectorPushWordsState carried stack selectorStackTaskRegs 0 = _
    rw [hpframe 0 (by decide) (Or.inl (by omega)),hcarried 0 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact hrp'
  refine ⟨result,?_,hrp'',by simpa [selectorStackTaskRegs,result] using hps,hpayload,?_,?_,?_⟩
  · have := hprep.trans (hdotRun.trans (hcaRun.trans hpush))
    have hcost : selectorPrepareDepth.length+(29*b+23+(8+(if head+1 < a then 4 else 7)+
        (2*selectorStackTaskRegs.length+1))) = 29*b+40+advance := by
      simp only [advance,selectorPrepareDepth,selectorStackTaskRegs,List.length_cons,List.length_nil]
      split <;> omega
    rw [hcost] at this
    simpa [selectorPrepareDepth,hohlen,hoalen] using this
  · exact loaded_transfer hc (fun x hx _ => hrecord x hx)
  · intro i j
    exact loaded_transfer (hm i j) (fun x hx _ => hrecord x (by
      have hi : (0:ℤ) ≤ i.val := by positivity
      have hj : (0:ℤ) ≤ j.val := by positivity
      omega))
  · intro x hx hs' hr
    have hx' : x ≠ 0 ∧ x ≠ 3 ∧ x ≠ 6 ∧ x ≠ 7 ∧ x ≠ 8 ∧ x ≠ 9 ∧
        x ≠ 10 ∧ x ≠ 11 ∧ x ≠ 12 ∧ x ≠ 13 ∧ x ≠ 14 ∧ x ≠ 20 ∧
        x ≠ 25 ∧ x ≠ 26 ∧ x ≠ 27 ∧ x ≠ 28 ∧ x ≠ 29 ∧ x ≠ 30 := by
      simp at hx
      rcases hx with h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> omega
    exact (hpframe x (by omega) (by simpa [selectorStackTaskRegs] using hs')).trans
      ((hcarried x (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)).trans
        ((hdframe x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hr).trans
          (hsetup x (by omega) (by omega) (by omega))))

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# C2L-eval sub-skeleton: loads of the transform evaluator

`selectorTransformEvaluator e` (265 instructions) is

* `selectorTransformInit e` (46 instructions, no load): depth tables, registers, first frame;
* `selectorTraversalDriver (e+46)` (189 instructions): the record generator. Its loads are the
  stack pops (`[c.stack, c.records)`) and the depth-table reads (`c.power+n`, `c.space+n`,
  `c.offset+n`, `n < c.depth`);
* three register operations (no load);
* `selectorInterpreter (e+238)` (27 instructions): reads the record stream
  (`[c.records, c.records+6*len)`) and the two sources of each record.
-/

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

/-- Generator: every load of the record generator reads a stack cell or a depth-table cell. -/
def H2C2LEvalGen : Prop :=
  ∀ {w a b : ℕ} (c : SelectorGeneratorConfig w a b) (weight : Fin a → Fin b → ℤ)
    (P : List EndStatement.Instr) (e : ℕ) (m : ℤ → BitVec w) (base inputBase inputStride : ℕ)
    (S : Set ℤ), CodeAt P e (selectorTraversalDriver e) →
    SelectorStackLoaded m c.stack (c.initialTasks base inputBase inputStride) →
    c.Registers m → c.Tables m → m 0 = BitVec.ofInt w c.records →
    c.records+6*(1+2*(b:ℤ))*(SelectorBuildTask.visitFuel a b c.depth) < (2:ℤ)^(w-1) →
    Set.Ico c.stack c.records ⊆ S →
    (∀ n : ℕ, n < c.depth → c.power+n ∈ S ∧ c.space+n ∈ S ∧ c.offset+n ∈ S) →
    OracleWordLoadsIn P S (c.generatorFuel weight base inputBase inputStride) ⟨e,m⟩

/-- Interpreter: every load reads a record word or a record source. -/
def H2C2LEvalInterp : Prop :=
  ∀ {w : ℕ} (P : List EndStatement.Instr) (pc : ℕ) (records : List SelectorRecord)
    (m : ℤ → BitVec w) (p : ℤ) (S : Set ℤ), CodeAt P pc (selectorInterpreter pc) →
    0 < w → 12 ≤ p → p+6*(records.length : ℤ) < (2 : ℤ)^(w-1) →
    m 0 = BitVec.ofInt w p → m 1 = 1 → m 2 = BitVec.ofInt w (-(records.length : ℤ)) →
    (m 3).toInt < 0 → (∀ r ∈ records, r.Fits w) → selectorRecordsLoaded m p records →
    (∀ r ∈ records, ¬(p ≤ r.dst ∧ r.dst < p+6*(records.length : ℤ))) →
    Set.Ico p (p+6*(records.length : ℤ)) ⊆ S → (∀ r ∈ records, r.left ∈ S ∧ r.right ∈ S) →
    OracleWordLoadsIn P S (26*records.length+2) ⟨pc,m⟩

/-- Sources: both sources of every generated record lie in the evaluator region. -/
def H2C2LEvalSources : Prop :=
  ∀ {w a b : ℕ} (c : SelectorGeneratorConfig w a b) (fp : SelectorTransformFootprint c)
    (weight : Fin a → Fin b → ℤ) (base inputBase inputStride : ℕ),
    (fp.workLo ≤ base ∧ base+selectorTraceSpace a b c.depth ≤ fp.workHi) →
    (fp.inputLo ≤ inputBase ∧ selectorInputLimit b c.depth inputBase inputStride < fp.inputHi) →
    ∀ r ∈ c.generatedRecords weight base inputBase inputStride,
      r.left ∈ h2EvalRegion c fp ∧ r.right ∈ h2EvalRegion c fp

/-! ## Static facts -/

set_option maxRecDepth 100000 in
theorem selectorTransformInit_noLoad (e : ℕ) :
    ∀ i j, EndStatement.Instr.load i j ∉ selectorTransformInit e :=
  noLoad_of_all (by rfl)

/-- The emission makes at most `1+2b` records per visited task. -/
theorem selectorTraversalEmission_length_le {a b : ℕ} {O : Type} (weight : Fin a → Fin b → ℤ)
    (emit : SelectorBuildTask → List O) (K : ℕ) (hK : ∀ task, (emit task).length ≤ K) :
    ∀ (budget : ℕ) (tasks : List SelectorBuildTask),
      (selectorTraversalEmission weight emit budget tasks).length ≤ K*budget := by
  intro budget
  induction budget with
  | zero => intro tasks; simp [selectorTraversalEmission]
  | succ n ih =>
    intro tasks
    cases tasks with
    | nil => simp [selectorTraversalEmission]
    | cons task rest =>
      simp only [selectorTraversalEmission,List.length_append]
      have h₁ := hK task
      have h₂ := ih ((task.step weight).2++rest)
      rw [Nat.mul_succ]
      omega

theorem generatedRecords_length_le {w a b : ℕ} (c : SelectorGeneratorConfig w a b)
    (weight : Fin a → Fin b → ℤ) (base inputBase inputStride : ℕ) :
    (c.generatedRecords weight base inputBase inputStride).length ≤
      (1+2*b)*SelectorBuildTask.visitFuel a b c.depth :=
  selectorTraversalEmission_length_le weight c.emit (1+2*b) c.emit_length_le _ _

/-! ## Assembly -/

private def evalRegs : List SelectorRegisterOp := [.add 0 44 2, .add 3 4 2, .add 2 45 2]

private theorem selectorTransformEvaluator_split (e : ℕ) :
    selectorTransformEvaluator e = selectorTransformInit e ++ selectorTraversalDriver (e+46) ++
      evalRegs.map SelectorRegisterOp.instr ++ selectorInterpreter (e+46+192) := by
  simp only [selectorTransformEvaluator,List.append_assoc]
  rfl

theorem frontierH2_C2L_eval_of_parts (hG : H2C2LEvalGen) (hI : H2C2LEvalInterp)
    (hSrc : H2C2LEvalSources) : H2C2LEval := by
  intro w a b c layout fp weight before after m base inputBase inputStride input args hreserve
    hzero hwork hinput _hin _hcoeff
  set e := before.length with he
  set P := before ++ selectorTransformEvaluator e ++ after with hP
  set S := h2Low ∪ h2EvalRegion c fp with hS
  have hw := c.wordWidth
  have hlow := c.stackLow
  have hhigh := c.stackHigh
  have hPower := layout.powerLow
  have hSpace := layout.spaceStart
  have hOffset := layout.offsetStart
  have hStackStart := layout.stackStart
  have hnonneg : 0 ≤ 6*(1+2*(b:ℤ))*(SelectorBuildTask.visitFuel a b c.depth) := by positivity
  have hrec : c.records < (2:ℤ)^(w-1) := by omega
  -- code positions
  have hEv : CodeAt P e (selectorTransformInit e ++ selectorTraversalDriver (e+46) ++
      evalRegs.map SelectorRegisterOp.instr ++ selectorInterpreter (e+46+192)) := by
    rw [← selectorTransformEvaluator_split]
    exact codeAt_mid before _ after
  have hInitCode : CodeAt P e (selectorTransformInit e) := hEv.left.left.left
  have hDrvCode : CodeAt P (e+46) (selectorTraversalDriver (e+46)) := by
    simpa [selectorTransformInit_length] using hEv.left.left.right
  have hRegCode : CodeAt P (e+46+189) (evalRegs.map SelectorRegisterOp.instr) := by
    simpa [selectorTransformInit_length,selectorTraversalDriver_length,Nat.add_assoc] using
      hEv.left.right
  have hIntCode : CodeAt P (e+46+192) (selectorInterpreter (e+46+192)) := by
    simpa [selectorTransformInit_length,selectorTraversalDriver_length,evalRegs,Nat.add_assoc]
      using hEv.right
  -- initialization
  have hstk : c.stack+6 < (2:ℤ)^(w-1) := by omega
  obtain ⟨mid,hRunInit,hStack',hRegs,hTables,hCursor,hBase,hCount⟩ :=
    RunLoads.ofSegment (Q := fun next =>
      SelectorStackLoaded next c.stack (c.initialTasks base inputBase inputStride) ∧
      c.Registers next ∧ c.Tables next ∧ next 0 = BitVec.ofInt w c.records ∧
      next 44 = BitVec.ofInt w c.records ∧
      next 45 = BitVec.ofInt w (-(SelectorGeneratorConfig.recordCount a b c.depth:ℤ)))
      S hInitCode (selectorTransformInit_noLoad e) (fun B A hB t => by
        obtain ⟨next,h1,h2,h3,h4,h5,h6,h7,-⟩ :=
          selectorTransformInit_continue c layout B A m base inputBase inputStride t args hstk hzero
        refine ⟨next,?_,h2,h3,h4,h5,h6,h7⟩
        rw [hB] at h1
        simpa [selectorTransformInit_length] using h1)
  -- generator
  have hStackS : Set.Ico c.stack c.records ⊆ S := by
    intro z hz
    refine Or.inr (Or.inl (Or.inr ?_))
    simp only [Set.mem_Ico] at hz ⊢
    omega
  have hTableS : ∀ n : ℕ, n < c.depth → c.power+n ∈ S ∧ c.space+n ∈ S ∧ c.offset+n ∈ S := by
    intro n hn
    have hn' : (n:ℤ) < c.depth := by exact_mod_cast hn
    refine ⟨Or.inr (Or.inl (Or.inl (Or.inr ?_))),Or.inr (Or.inl (Or.inl (Or.inr ?_))),
      Or.inr (Or.inl (Or.inl (Or.inr ?_)))⟩ <;> simp only [Set.mem_Ico] <;> omega
  have hGenLoads := hG c weight P (e+46) mid base inputBase inputStride S hDrvCode hStack' hRegs
    hTables hCursor hreserve hStackS hTableS
  set rs := c.generatedRecords weight base inputBase inputStride with hrs
  obtain ⟨generated,hGenSteps,⟨hState,hGenFrame⟩,-⟩ := steps_ofSegment (Q := fun next =>
      c.State [] rs next ∧ (∀ x : ℤ, (x < 0 ∨ 44 ≤ x) → (x < c.stack ∨
        c.records+6*(1+2*(b:ℤ))*(SelectorBuildTask.visitFuel a b c.depth) ≤ x) → next x = mid x))
    hDrvCode (fun B A hB t => by
      obtain ⟨next,h1,h2,h3⟩ := SelectorGeneratorConfig.generate c weight B A mid base inputBase
        inputStride t hStack' hRegs hTables hCursor hreserve
      refine ⟨next,?_,h2,h3⟩
      rw [hB] at h1
      simpa [selectorTraversalDriver_length] using h1)
  -- register preparation
  have hRegRun := RunLoads.regOps_noLoad S evalRegs (e+46+189) generated hRegCode (by
    intro op hop d r
    simp [evalRegs] at hop
    rcases hop with rfl|rfl|rfl <;> simp)
  set ready := evalRegs.foldl SelectorRegisterOp.apply generated with hready
  have hz : generated 2 = 0 := hState.registers 2 0 (by simp [SelectorGeneratorConfig.fixed])
  have hReady (x : ℤ) (h0 : x ≠ 0) (h2 : x ≠ 2) (h3 : x ≠ 3) : ready x = generated x := by
    simp [hready,evalRegs,SelectorRegisterOp.apply,h0,h2,h3]
  have hm44 : generated 44 = BitVec.ofInt w c.records :=
    (hGenFrame 44 (Or.inr le_rfl) (Or.inl (by omega))).trans hBase
  have hm45 : generated 45 = BitVec.ofInt w (-(rs.length:ℤ)) := by
    rw [hrs,c.generatedRecords_length]
    exact (hGenFrame 45 (Or.inr (by omega)) (Or.inl (by omega))).trans hCount
  have hr0 : ready 0 = BitVec.ofInt w c.records := by
    simp [hready,evalRegs,SelectorRegisterOp.apply,hz,hm44]
  have hr2 : ready 2 = BitVec.ofInt w (-(rs.length:ℤ)) := by
    simp [hready,evalRegs,SelectorRegisterOp.apply,hz,hm45]
  have hr1 : ready 1 = 1 := (hReady 1 (by decide) (by decide) (by decide)).trans
    (hState.registers 1 1 (by simp [SelectorGeneratorConfig.fixed]))
  have hr3 : (ready 3).toInt < 0 := by
    have hpos : (0:ℤ) < 2^(w-1) := by positivity
    have h4 := hState.registers 4 (-1) (by simp [SelectorGeneratorConfig.fixed])
    have : ready 3 = generated 4 := by simp [hready,evalRegs,SelectorRegisterOp.apply,hz]
    rw [this,h4,BitVec.toInt_ofInt_eq_self (by omega) (by omega) (by omega)]
    decide
  have hzs : c.zero < c.stack := by omega
  obtain ⟨-,hrecord,-⟩ := fp.initial_admissible weight base inputBase inputStride hzero.1 hzs hrec
    hwork hinput
  have hend : c.records+6*(rs.length:ℤ) < (2:ℤ)^(w-1) := by
    simpa [SelectorGeneratorConfig.cursor,SelectorGeneratorConfig.pending] using hState.reserve
  have hstream : selectorRecordsLoaded ready c.records rs := by
    intro i
    have h := hState.loaded i
    unfold SelectorRecord.Loaded at h ⊢
    have hi : (0:ℤ) ≤ i.val := by positivity
    rw [hReady _ (by omega) (by omega) (by omega),hReady (c.records+6*i.val+1) (by omega) (by omega)
      (by omega),hReady (c.records+6*i.val+2) (by omega) (by omega) (by omega),
      hReady (c.records+6*i.val+3) (by omega) (by omega) (by omega),
      hReady (c.records+6*i.val+4) (by omega) (by omega) (by omega),
      hReady (c.records+6*i.val+5) (by omega) (by omega) (by omega)]
    exact h
  have hcount := generatedRecords_length_le c weight base inputBase inputStride
  have hRecS : Set.Ico c.records (c.records+6*(rs.length:ℤ)) ⊆ S := by
    intro z hz
    have hc : (rs.length:ℤ) ≤ (1+2*(b:ℤ))*(SelectorBuildTask.visitFuel a b c.depth) := by
      exact_mod_cast hcount
    refine Or.inr (Or.inl (Or.inr ?_))
    simp only [Set.mem_Ico] at hz ⊢
    constructor
    · omega
    · nlinarith
  have hIntLoads := hI P (e+46+192) rs ready c.records S hIntCode (by omega) (by omega) hend hr0 hr1
    hr2 hr3 (fun r hr => (hrecord r hr).1)
    hstream (fun r hr h => (not_le.mpr (hrecord r hr).2) h.1) hRecS
    (fun r hr => ⟨Or.inr (hSrc c fp weight base inputBase inputStride hwork hinput r hr).1,
      Or.inr (hSrc c fp weight base inputBase inputStride hwork hinput r hr).2⟩)
  -- composition
  have h₁ := hRunInit.2.trans hRunInit.1 (hGenLoads.trans hGenSteps
    (hRegRun.2.trans hRegRun.1 (by simpa [evalRegs,Nat.add_assoc] using hIntLoads)))
  have hFuel : 15*c.depth+32+(c.generatorFuel weight base inputBase inputStride+
      (evalRegs.length+(26*rs.length+2))) = selectorTransformFuel c weight base inputBase inputStride := by
    simp only [selectorTransformFuel,evalRegs,List.length_cons,List.length_nil,hrs,
      c.generatedRecords_length]
    omega
  rw [← hFuel]
  simpa [selectorTransformInit_length,selectorTraversalDriver_length,Nat.add_assoc] using h₁

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# C2L-eval part `H2C2LEvalGen`: loads of the record generator

Exact-run (`RunLoads`) replay of `SelectorTraversalLoop` (`*_loaded`) and of
`SelectorGeneratorConfig.step/finish/generate`, with the load sites of every step:
stack pops in `[c.stack, c.records)` and depth-table reads at `c.power+n`, `c.space+n`,
`c.offset+n` (`n < c.depth`).
-/

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

set_option linter.unusedSimpArgs false

variable {w : ℕ} {P : List EndStatement.Instr} {e : ℕ}

theorem drv_fetch_loaded (S : Set ℤ) (hD : DrvCode P e)
    (m : ℤ → BitVec w) (stack : ℤ) (task : SelectorBuildTask) (rest : List SelectorBuildTask)
    (hw : 3 ≤ w) (hbase : 44 ≤ stack)
    (hfit : stack+6*(rest.length:ℤ)+6 < (2:ℤ)^(w-1))
    (h₁ : m 1 = 1) (hs : m 21 = BitVec.ofInt w stack)
    (hstack : SelectorStackLoaded m stack (task::rest))
    (hS : Set.Ico (stack+6*(rest.length:ℤ)) (stack+6*(rest.length:ℤ)+6) ⊆ S) :
    ∃ next, RunLoads P S task.fetchCost ⟨e,m⟩ ⟨task.handler e,next⟩ ∧
      SelectorStackLoaded next stack rest ∧
      SelectorStackData (fun x => next (22+x)) 0 task.words ∧
      (∀ x : ℤ, x ≠ 20 → x ≠ 28 → (x < 22 ∨ 28 ≤ x) → next x = m x) := by
  obtain ⟨hp,hr,ht⟩ := selectorStackLoaded_split m stack task rest hstack
  let addr := stack+6*(rest.length:ℤ)
  have htag : m (addr+6-6) = BitVec.ofInt w task.tag.val := by
    have h := ht ⟨0, by rw [SelectorBuildTask.words_length]; decide⟩
    have he : task.words.get ⟨0, by rw [SelectorBuildTask.words_length]; decide⟩ = task.tag.val := by
      cases task <;> rfl
    rw [he] at h
    simpa [addr] using h
  obtain ⟨next,he,hp',hdata,hframe⟩ := drv_fetch_run S hD m stack
    (addr+6) task.tag hw hbase (by dsimp [addr]; omega) hfit h₁ hs hp htag
    (by intro z hz; apply hS; simp only [Set.mem_Ico] at hz ⊢; dsimp [addr] at hz; omega)
  refine ⟨next,?_,⟨?_,?_⟩,?_,hframe⟩
  · cases task <;> simpa [SelectorBuildTask.tag,SelectorBuildTask.fetchCost,SelectorBuildTask.handler] using he
  · simpa [addr] using hp'
  · intro i
    have hx : 44 ≤ stack+(i.val:ℤ) := by omega
    exact (hframe _ (by omega) (by omega) (Or.inr (by omega))).trans (hr i)
  · intro i
    let j : Fin 6 := i.cast task.words_length
    have hv := hdata j
    have hw' := ht i
    have haddr : addr+6-6+(j.val:ℤ) = stack+6*(rest.length:ℤ)+i.val := by simp [addr,j]
    rw [haddr] at hv
    simpa [j] using hv.trans hw'

theorem drv_enter_loaded {a b : ℕ} (weight : Fin a → Fin b → ℤ) (S : Set ℤ) (hD : DrvCode P e)
    (m : ℤ → BitVec w)
    (stack : ℤ) (n base ib stride : ℕ) (rest : List SelectorBuildTask)
    (hw : 3 ≤ w) (hbase : 44 ≤ stack)
    (hfit : stack+6*(rest.length:ℤ)+12 < (2:ℤ)^(w-1))
    (hnfit : (n:ℤ) < (2:ℤ)^(w-1))
    (h₁ : m 1 = 1) (h₂ : m 2 = 0) (hs : m 21 = BitVec.ofInt w stack)
    (hjump : (m 4).toInt < 0) (htag : m 41 = 2)
    (hstack : SelectorStackLoaded m stack (.visit (n+1) base ib stride::rest))
    (hS : Set.Ico (stack+6*(rest.length:ℤ)) (stack+6*(rest.length:ℤ)+6) ⊆ S) :
    let fresh := ((SelectorBuildTask.visit (n+1) base ib stride).step weight).2
    ∃ next, RunLoads P S 44 ⟨e,m⟩ ⟨e,next⟩ ∧
      SelectorStackLoaded next stack (fresh++rest) ∧
      (∀ x : ℤ, ((x < 0 ∨ 44 ≤ x) ∨ x ∈ [0,1,2,4,5,21,31,32,33,34,35,39,41,42]) →
        (x < stack ∨ stack+6*(rest.length:ℤ)+12 ≤ x) → next x = m x) := by
  let task := SelectorBuildTask.visit (n+1) base ib stride
  let p := stack+6*(rest.length:ℤ)
  obtain ⟨mid,hf,hm,hd,hframe⟩ := drv_fetch_loaded S hD m stack
    task rest hw hbase (by omega) h₁ hs hstack hS
  have hm1 : mid 1 = 1 := (hframe 1 (by decide) (by decide) (Or.inl (by decide))).trans h₁
  have hm2 : mid 2 = 0 := (hframe 2 (by decide) (by decide) (Or.inl (by decide))).trans h₂
  have hj : (mid 4).toInt < 0 := by
    rw [hframe 4 (by decide) (by decide) (Or.inl (by decide))]
    exact hjump
  have ht : mid 41 = 2 := (hframe 41 (by decide) (by decide) (Or.inr (by decide))).trans htag
  have hd23 : mid 23 = BitVec.ofInt w (n+1:ℕ) := hd ⟨1,by rw [task.words_length]; decide⟩
  have hd24 : mid 24 = BitVec.ofInt w base := hd ⟨2,by rw [task.words_length]; decide⟩
  have hd25 : mid 25 = BitVec.ofInt w ib := hd ⟨3,by rw [task.words_length]; decide⟩
  have hd26 : mid 26 = BitVec.ofInt w stride := hd ⟨4,by rw [task.words_length]; decide⟩
  obtain ⟨next,he,hptr,hpayload,hend⟩ := drv_enter_run S hD mid
    n base ib stride p (by omega) (by dsimp [p]; omega) hfit hnfit
    hm.1 hm1 hm2 hj ht hd23 hd24 hd25 hd26
  let fresh := ((SelectorBuildTask.visit (n+1) base ib stride).step weight).2
  have hpush : SelectorStackData next p (selectorStackWords fresh) := by
    change SelectorStackData next p ((SelectorBuildTask.outputs n base 0 0 0).words ++
      (SelectorBuildTask.children n base ib stride 0).words)
    exact hpayload
  refine ⟨next,?_,?_,?_⟩
  · exact (hf.trans he).cast_count rfl
  · apply selectorStackLoaded_replace next stack fresh rest
    · exact hptr
    · apply selectorStackData_transport stack _ hm.2
      intro x hxl hxh
      rw [selectorStackWords_length] at hxh
      exact hend x (by omega) (by omega) (by omega) (Or.inl (by dsimp [p]; push_cast at hxh; omega))
    · exact hpush
  · intro x hx ho
    have h : x ≠ 20 ∧ x ≠ 23 ∧ x ≠ 28 ∧ (x < 22 ∨ 28 ≤ x) := by
      simp at hx
      rcases hx with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> omega
    exact (hend x (by omega) (by omega) (by omega) (by dsimp [p]; omega)).trans
      (hframe x (by omega) (by omega) h.2.2.2)

theorem drv_child_loaded {a b : ℕ} (weight : Fin a → Fin b → ℤ) (S : Set ℤ) (hD : DrvCode P e)
    (m : ℤ → BitVec w)
    (stack spaceTable offsetTable : ℤ) (n base ib stride digit : ℕ) (rest : List SelectorBuildTask)
    (hw : 3 ≤ w) (hbase : 44 ≤ stack)
    (hfit : stack+6*(rest.length:ℤ)+12 < (2:ℤ)^(w-1))
    (hdigit : digit < b) (hbfit : (b:ℤ) ≤ (2:ℤ)^(w-1))
    (hsp : 44 ≤ spaceTable+n ∧ spaceTable+n < (2:ℤ)^(w-1))
    (hof : 44 ≤ offsetTable+n ∧ offsetTable+n < (2:ℤ)^(w-1))
    (hst : m 31 = BitVec.ofInt w spaceTable) (hot : m 32 = BitVec.ofInt w offsetTable)
    (hspace : m (spaceTable+n) = BitVec.ofInt w (selectorTraceSpace a b n))
    (hoffset : m (offsetTable+n) = BitVec.ofInt w (selectorTraceOffset a b n))
    (h₁ : m 1 = 1) (h₂ : m 2 = 0) (hs : m 21 = BitVec.ofInt w stack)
    (hjump : (m 4).toInt < 0) (hb : m 33 = BitVec.ofInt w b)
    (hstack : SelectorStackLoaded m stack (.children n base ib stride digit::rest))
    (hS : Set.Ico (stack+6*(rest.length:ℤ)) (stack+6*(rest.length:ℤ)+6) ⊆ S)
    (hT : spaceTable+n ∈ S ∧ offsetTable+n ∈ S) :
    let fresh := ((SelectorBuildTask.children n base ib stride digit).step weight).2
    ∃ next, RunLoads P S 55 ⟨e,m⟩ ⟨e,next⟩ ∧
      SelectorStackLoaded next stack (fresh++rest) ∧
      (∀ x : ℤ, ((x < 0 ∨ 44 ≤ x) ∨ x ∈ [0,1,2,4,5,21,31,32,33,34,35,39,41,42]) →
        (x < stack ∨ stack+6*(rest.length:ℤ)+12 ≤ x) → next x = m x) := by
  let task := SelectorBuildTask.children n base ib stride digit
  let p := stack+6*(rest.length:ℤ)
  obtain ⟨mid,hf,hm,hd,hframe⟩ := drv_fetch_loaded S hD m stack
    task rest hw hbase (by omega) h₁ hs hstack hS
  have hm1 : mid 1 = 1 := (hframe 1 (by decide) (by decide) (Or.inl (by decide))).trans h₁
  have hm2 : mid 2 = 0 := (hframe 2 (by decide) (by decide) (Or.inl (by decide))).trans h₂
  have hj : (mid 4).toInt < 0 := by
    rw [hframe 4 (by decide) (by decide) (Or.inl (by decide))]
    exact hjump
  have hm31 : mid 31 = BitVec.ofInt w spaceTable :=
    (hframe 31 (by decide) (by decide) (Or.inr (by decide))).trans hst
  have hm32 : mid 32 = BitVec.ofInt w offsetTable :=
    (hframe 32 (by decide) (by decide) (Or.inr (by decide))).trans hot
  have hm33 : mid 33 = BitVec.ofInt w b := (hframe 33 (by decide) (by decide) (Or.inr (by decide))).trans hb
  have hd22 : mid 22 = 1 := hd ⟨0,by rw [task.words_length]; decide⟩
  have hd23 : mid 23 = BitVec.ofInt w n := hd ⟨1,by rw [task.words_length]; decide⟩
  have hd24 : mid 24 = BitVec.ofInt w base := hd ⟨2,by rw [task.words_length]; decide⟩
  have hd25 : mid 25 = BitVec.ofInt w ib := hd ⟨3,by rw [task.words_length]; decide⟩
  have hd26 : mid 26 = BitVec.ofInt w stride := hd ⟨4,by rw [task.words_length]; decide⟩
  have hd27 : mid 27 = BitVec.ofInt w digit := hd ⟨5,by rw [task.words_length]; decide⟩
  obtain ⟨next,he,hptr,hpayload,hend⟩ := drv_child_run S hD mid
    a b n base ib stride digit p spaceTable offsetTable (by omega) (by dsimp [p]; omega)
    hfit hdigit hbfit ⟨by omega,hsp.2⟩ ⟨by omega,hof.2⟩ hm31 hm32
    ((hframe _ (by omega) (by omega) (Or.inr (by omega))).trans hspace)
    ((hframe _ (by omega) (by omega) (Or.inr (by omega))).trans hoffset)
    hm.1 hm1 hm2 hj hd22 hm33 hd23 hd24 hd25 hd26 hd27 hT
  let fresh := ((SelectorBuildTask.children n base ib stride digit).step weight).2
  have hfresh : fresh = [.visit n (selectorTraceChildBase a b n base ⟨digit,hdigit⟩)
        (ib+stride*digit) (stride*b), .children n base ib stride (digit+1)] := by
    simp [fresh,SelectorBuildTask.step,hdigit]
  have hpush : SelectorStackData next p (selectorStackWords fresh) := by
    rw [hfresh]
    exact hpayload
  refine ⟨next,(hf.trans he).cast_count rfl,?_,?_⟩
  · apply selectorStackLoaded_replace next stack fresh rest
    · rwa [hfresh]
    · apply selectorStackData_transport stack _ hm.2
      intro x hxl hxh
      rw [selectorStackWords_length] at hxh
      exact hend x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (Or.inl (by dsimp [p]; push_cast at hxh; omega))
    · exact hpush
  · intro x hx ho
    have h : x ≠ 20 ∧ x ≠ 27 ∧ x ≠ 28 ∧ x ≠ 29 ∧ x ≠ 30 ∧ x ≠ 36 ∧ x ≠ 37 ∧ x ≠ 38 ∧
        (x < 22 ∨ 28 ≤ x) := by
      simp at hx
      rcases hx with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> omega
    exact (hend x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by dsimp [p]; omega)).trans (hframe x (by omega) (by omega) h.2.2.2.2.2.2.2.2)

theorem drv_leaf_loaded (S : Set ℤ) (hD : DrvCode P e)
    (m : ℤ → BitVec w) (stack p zero : ℤ) (base ib stride : ℕ) (rest : List SelectorBuildTask)
    (hw : 3 ≤ w) (hbase : 44 ≤ stack)
    (hfit : stack+6*(rest.length:ℤ)+6 ≤ p) (hend : p+6 < (2:ℤ)^(w-1))
    (h₁ : m 1 = 1) (h₂ : m 2 = 0) (hs : m 21 = BitVec.ofInt w stack)
    (hjump : (m 4).toInt < 0) (hp : m 0 = BitVec.ofInt w p) (hz : m 35 = BitVec.ofInt w zero)
    (hstack : SelectorStackLoaded m stack (.visit 0 base ib stride::rest))
    (hS : Set.Ico (stack+6*(rest.length:ℤ)) (stack+6*(rest.length:ℤ)+6) ⊆ S) :
    ∃ next, RunLoads P S 34 ⟨e,m⟩ ⟨e,next⟩ ∧
      SelectorStackLoaded next stack rest ∧
      next 0 = BitVec.ofInt w (p+6) ∧
      (selectorLeafRecord base ib zero).Loaded next p ∧
      (∀ x : ℤ, ((x < 0 ∨ 44 ≤ x) ∨ x ∈ [1,2,4,5,21,31,32,33,34,35,39,41,42]) →
        (x < p ∨ p+6 ≤ x) → next x = m x) := by
  let task := SelectorBuildTask.visit 0 base ib stride
  obtain ⟨mid,hf,hm,hd,hframe⟩ := drv_fetch_loaded S hD m stack
    task rest hw hbase (by omega) h₁ hs hstack hS
  have hm1 : mid 1 = 1 := (hframe 1 (by decide) (by decide) (Or.inl (by decide))).trans h₁
  have hm2 : mid 2 = 0 := (hframe 2 (by decide) (by decide) (Or.inl (by decide))).trans h₂
  have hj : (mid 4).toInt < 0 := by
    rw [hframe 4 (by decide) (by decide) (Or.inl (by decide))]
    exact hjump
  have hm0 : mid 0 = BitVec.ofInt w p := (hframe 0 (by decide) (by decide) (Or.inl (by decide))).trans hp
  have hm35 : mid 35 = BitVec.ofInt w zero := (hframe 35 (by decide) (by decide) (Or.inr (by decide))).trans hz
  have hd23 : mid 23 = 0 := hd ⟨1,by rw [task.words_length]; decide⟩
  have hd24 : mid 24 = BitVec.ofInt w base := hd ⟨2,by rw [task.words_length]; decide⟩
  have hd25 : mid 25 = BitVec.ofInt w ib := hd ⟨3,by rw [task.words_length]; decide⟩
  obtain ⟨next,he,hptr,hrec,hend'⟩ := drv_leaf_run S hD mid p base ib zero
    (by omega) (by omega) hend hm0 hm1 hm2 hj hd23 hd24 hd25 hm35
  refine ⟨next,(hf.trans he).cast_count rfl,⟨?_,?_⟩,hptr,hrec,?_⟩
  · rw [hend' 20 (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inl (by omega))]
    exact hm.1
  · apply selectorStackData_transport stack _ hm.2
    intro x hxl hxh
    rw [selectorStackWords_length] at hxh
    have hxp : x < p := by push_cast at hxh; omega
    exact hend' x (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl hxp)
  · intro x hx ho
    have h : x ≠ 0 ∧ x ≠ 7 ∧ x ≠ 8 ∧ x ≠ 10 ∧ x ≠ 20 ∧ x ≠ 28 ∧ (x < 22 ∨ 28 ≤ x) := by
      simp at hx
      rcases hx with h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> omega
    exact (hend' x (by omega) (by omega) (by omega) (by omega) (by omega) ho).trans
      (hframe x (by omega) (by omega) h.2.2.2.2.2.2)

theorem drv_endChildren_loaded {a b : ℕ} (weight : Fin a → Fin b → ℤ) (S : Set ℤ) (hD : DrvCode P e)
    (m : ℤ → BitVec w) (stack : ℤ) (n base ib stride digit : ℕ) (rest : List SelectorBuildTask)
    (hw : 3 ≤ w) (hbase : 44 ≤ stack)
    (hfit : stack+6*(rest.length:ℤ)+6 < (2:ℤ)^(w-1))
    (hdigit : b ≤ digit) (hdfit : (digit:ℤ)-b < (2:ℤ)^(w-1))
    (h₁ : m 1 = 1) (hs : m 21 = BitVec.ofInt w stack)
    (hjump : (m 4).toInt < 0) (hb : m 33 = BitVec.ofInt w b)
    (hstack : SelectorStackLoaded m stack (.children n base ib stride digit::rest))
    (hS : Set.Ico (stack+6*(rest.length:ℤ)) (stack+6*(rest.length:ℤ)+6) ⊆ S) :
    ∃ next, RunLoads P S 21 ⟨e,m⟩ ⟨e,next⟩ ∧
      SelectorStackLoaded next stack (((SelectorBuildTask.children n base ib stride digit).step weight).2++rest) ∧
      (∀ x : ℤ, ((x < 0 ∨ 44 ≤ x) ∨ x ∈ [0,1,2,4,5,21,31,32,33,34,35,39,41,42]) → next x = m x) := by
  let task := SelectorBuildTask.children n base ib stride digit
  obtain ⟨mid,hf,hm,hd,hframe⟩ := drv_fetch_loaded S hD m stack
    task rest hw hbase hfit h₁ hs hstack hS
  have hj : (mid 4).toInt < 0 := by
    rw [hframe 4 (by decide) (by decide) (Or.inl (by decide))]
    exact hjump
  have hm33 : mid 33 = BitVec.ofInt w b := (hframe 33 (by decide) (by decide) (Or.inr (by decide))).trans hb
  have hd27 : mid 27 = BitVec.ofInt w digit := hd ⟨5,by rw [task.words_length]; decide⟩
  have he := drv_endChildren_run S hD mid b digit (by omega) hdigit hdfit hj hm33 hd27
  let next := Function.update mid 28 (BitVec.ofInt w ((digit:ℤ)-b))
  have hn : ¬digit < b := by omega
  refine ⟨next,(hf.trans he).cast_count rfl,?_,?_⟩
  · simp only [SelectorBuildTask.step,hn]
    refine ⟨hm.1,?_⟩
    apply selectorStackData_transport stack _ hm.2
    intro x hxl _
    exact Function.update_of_ne (by omega) _ _
  · intro x hx
    have hx' : x ≠ 20 ∧ x ≠ 28 ∧ (x < 22 ∨ 28 ≤ x) := by
      simp at hx
      rcases hx with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> omega
    exact (Function.update_of_ne hx'.2.1 _ _).trans (hframe x hx'.1 hx'.2.1 hx'.2.2)

theorem drv_outputGate_loaded {a : ℕ} (S : Set ℤ) (hD : DrvCode P e)
    (m : ℤ → BitVec w)
    (stack powTable : ℤ) (n base index head tail : ℕ) (rest : List SelectorBuildTask)
    (hw : 3 ≤ w) (hbase : 44 ≤ stack)
    (hfit : stack+6*(rest.length:ℤ)+6 < (2:ℤ)^(w-1))
    (hpf : 44 ≤ powTable+n ∧ powTable+n < (2:ℤ)^(w-1))
    (hlo : -((2:ℤ)^(w-1)) ≤ (index:ℤ)-(a^(n+1):ℕ))
    (hhi : (index:ℤ)-(a^(n+1):ℕ) < (2:ℤ)^(w-1))
    (h₁ : m 1 = 1) (hs : m 21 = BitVec.ofInt w stack)
    (hjump : (m 4).toInt < 0) (hpt : m 42 = BitVec.ofInt w powTable)
    (hpow : m (powTable+n) = BitVec.ofInt w (a^(n+1):ℕ))
    (hstack : SelectorStackLoaded m stack (.outputs n base index head tail::rest))
    (hS : Set.Ico (stack+6*(rest.length:ℤ)) (stack+6*(rest.length:ℤ)+6) ⊆ S)
    (hT : powTable+n ∈ S) :
    let target := if index < a^(n+1) then e+24 else e
    let cost := if index < a^(n+1) then 22 else 23
    ∃ next, RunLoads P S cost ⟨e,m⟩ ⟨target,next⟩ ∧
      SelectorStackLoaded next stack rest ∧
      SelectorStackData (fun x => next (22+x)) 0 (SelectorBuildTask.outputs n base index head tail).words ∧
      (∀ x : ℤ, ((x < 0 ∨ 44 ≤ x) ∨ x ∈ [0,1,2,4,5,21,31,32,33,34,35,39,41,42]) → next x = m x) := by
  let task := SelectorBuildTask.outputs n base index head tail
  obtain ⟨mid,hf,hm,hd,hframe⟩ := drv_fetch_loaded S hD m stack
    task rest hw hbase hfit h₁ hs hstack hS
  have hj : (mid 4).toInt < 0 := by
    rw [hframe 4 (by decide) (by decide) (Or.inl (by decide))]
    exact hjump
  have hm42 : mid 42 = BitVec.ofInt w powTable :=
    (hframe 42 (by decide) (by decide) (Or.inr (by decide))).trans hpt
  have hd23 : mid 23 = BitVec.ofInt w n := hd ⟨1,by rw [task.words_length]; decide⟩
  have hd25 : mid 25 = BitVec.ofInt w index := hd ⟨3,by rw [task.words_length]; decide⟩
  have he := drv_outputGate_run S hD mid a n index powTable
    (by omega) ⟨by omega,hpf.2⟩ hlo hhi hj hd23 hd25 hm42
    ((hframe _ (by omega) (by omega) (Or.inr (by omega))).trans hpow) hT
  let next := Function.update (Function.update mid 43 (BitVec.ofInt w (a^(n+1):ℕ)))
    28 (BitVec.ofInt w ((index:ℤ)-(a^(n+1):ℕ)))
  have hn (x : ℤ) (h28 : x ≠ 28) (h43 : x ≠ 43) : next x = mid x := by
    simp [next,h28,h43]
  refine ⟨next,?_,⟨?_,?_⟩,?_,?_⟩
  · have := hf.trans he
    by_cases hi : index < a^(n+1)
    · simp only [hi,ite_true] at this ⊢
      exact this.cast_count rfl
    · simp only [hi,ite_false] at this ⊢
      exact this.cast_count rfl
  · rw [hn 20 (by decide) (by decide)]
    exact hm.1
  · apply selectorStackData_transport stack _ hm.2
    intro x hxl _
    exact hn x (by omega) (by omega)
  · intro i
    have hi : (i.val:ℤ) < 6 := by
      have hh : i.val < 6 := by simpa only [SelectorBuildTask.words_length] using i.isLt
      exact_mod_cast hh
    exact (hn _ (by omega) (by omega)).trans (hd i)
  · intro x hx
    have hx' : x ≠ 20 ∧ x ≠ 28 ∧ x ≠ 43 ∧ (x < 22 ∨ 28 ≤ x) := by
      simp at hx
      rcases hx with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> omega
    exact (hn x hx'.2.1 hx'.2.2.1).trans (hframe x hx'.1 hx'.2.1 hx'.2.2.2)

theorem drv_outputLive_loaded {a b : ℕ} (weight : Fin a → Fin b → ℤ) (S : Set ℤ) (hD : DrvCode P e)
    (m : ℤ → BitVec w)
    (stack p temp coeff powTable spaceTable offsetTable : ℤ)
    (n base index head tail : ℕ) (rest : List SelectorBuildTask)
    (hw : 3 ≤ w) (hbase : 44 ≤ stack)
    (hfit : stack+6*(rest.length:ℤ)+6 ≤ p)
    (hend : p+6+12*(b:ℤ) < (2:ℤ)^(w-1))
    (hi : index < a^(n+1)) (hh : head < a)
    (ha' : (a:ℤ) ≤ (2:ℤ)^(w-1)) (hpowfit : (a^(n+1):ℕ) ≤ (2:ℤ)^(w-1))
    (hpf : 44 ≤ powTable+n ∧ powTable+n < (2:ℤ)^(w-1))
    (hsp : 44 ≤ spaceTable+n ∧ spaceTable+n < (2:ℤ)^(w-1))
    (hof : 44 ≤ offsetTable+n ∧ offsetTable+n < (2:ℤ)^(w-1))
    (hpt : m 42 = BitVec.ofInt w powTable) (hst : m 31 = BitVec.ofInt w spaceTable)
    (hot : m 32 = BitVec.ofInt w offsetTable)
    (hpow : m (powTable+n) = BitVec.ofInt w (a^(n+1):ℕ))
    (hspace : m (spaceTable+n) = BitVec.ofInt w (selectorTraceSpace a b n))
    (hoffset : m (offsetTable+n) = BitVec.ofInt w (selectorTraceOffset a b n))
    (h₁ : m 1 = 1) (h₂ : m 2 = 0) (hs : m 21 = BitVec.ofInt w stack)
    (hjump : (m 4).toInt < 0) (hrp : m 0 = BitVec.ofInt w p) (htemp : m 5 = BitVec.ofInt w temp)
    (hc : m 34 = BitVec.ofInt w coeff) (hb : m 33 = BitVec.ofInt w b) (ha : m 39 = BitVec.ofInt w a)
    (hstack : SelectorStackLoaded m stack (.outputs n base index head tail::rest))
    (hS : Set.Ico (stack+6*(rest.length:ℤ)) (stack+6*(rest.length:ℤ)+6) ⊆ S)
    (hT : powTable+n ∈ S ∧ spaceTable+n ∈ S ∧ offsetTable+n ∈ S) :
    let task := SelectorBuildTask.outputs n base index head tail
    let dst : ℤ := selectorTraceAddress a b (n+1) base ⟨index,hi⟩
    let src : ℤ := (base+selectorTraceOffset a b n+tail : ℕ)
    ∃ next, RunLoads P S (selectorTraversalStepCost a b task) ⟨e,m⟩ ⟨e,next⟩ ∧
      SelectorStackLoaded next stack ((task.step weight).2++rest) ∧
      next 0 = BitVec.ofInt w (p+6+12*(b:ℤ)) ∧
      (selectorClearRecord dst).Loaded next p ∧
      (∀ i : Fin b, selectorRecordsLoaded next (p+6+12*(i.val:ℤ))
        (selectorMaddRecords temp (coeff+head*b+i.val) (src+i.val*selectorTraceSpace a b n) dst)) ∧
      (∀ x : ℤ, ((x < 0 ∨ 44 ≤ x) ∨ x ∈ [1,2,4,5,21,31,32,33,34,35,39,41,42]) →
        (x < stack ∨ stack+6*(rest.length:ℤ)+6 ≤ x) →
        (x < p ∨ p+6+12*(b:ℤ) ≤ x) → next x = m x) := by
  let task := SelectorBuildTask.outputs n base index head tail
  let advance := if head+1 < a then 12 else 15
  let pStack := stack+6*(rest.length:ℤ)
  have hlt : (index:ℤ) < (a^(n+1):ℕ) := by exact_mod_cast hi
  have hpos : (0:ℤ) < 2^(w-1) := by positivity
  obtain ⟨mid,hf,hm,hd,hframe⟩ := drv_outputGate_loaded S hD m
    stack powTable n base index head tail rest hw hbase (by omega) hpf
    (by omega) (by omega) h₁ hs hjump hpt hpow hstack hS hT.1
  have hj : (mid 4).toInt < 0 := by rw [hframe 4 (Or.inr (by decide))]; exact hjump
  have hd22 : mid 22 = 2 := hd ⟨0,by rw [task.words_length]; decide⟩
  have hd23 : mid 23 = BitVec.ofInt w n := hd ⟨1,by rw [task.words_length]; decide⟩
  have hd24 : mid 24 = BitVec.ofInt w base := hd ⟨2,by rw [task.words_length]; decide⟩
  have hd25 : mid 25 = BitVec.ofInt w index := hd ⟨3,by rw [task.words_length]; decide⟩
  have hd26 : mid 26 = BitVec.ofInt w head := hd ⟨4,by rw [task.words_length]; decide⟩
  have hd27 : mid 27 = BitVec.ofInt w tail := hd ⟨5,by rw [task.words_length]; decide⟩
  obtain ⟨next,he,hpr,hs',hdata,hclear,hterms,hfr⟩ :=
    drv_outputLive_run S hD mid a b n base index head tail p pStack temp
      coeff spaceTable offsetTable hi hh (by omega) ha' (by dsimp [pStack]; omega) hfit hend
      ⟨by omega,hsp.2⟩ ⟨by omega,hof.2⟩
      ((hframe 31 (Or.inr (by decide))).trans hst) ((hframe 32 (Or.inr (by decide))).trans hot)
      ((hframe _ (Or.inl (Or.inr hsp.1))).trans hspace) ((hframe _ (Or.inl (Or.inr hof.1))).trans hoffset)
      ((hframe 0 (Or.inr (by decide))).trans hrp) hm.1
      ((hframe 1 (Or.inr (by decide))).trans h₁) ((hframe 2 (Or.inr (by decide))).trans h₂) hj
      ((hframe 5 (Or.inr (by decide))).trans htemp) hd22 hd23 hd24 hd25 hd26 hd27
      ((hframe 33 (Or.inr (by decide))).trans hb) ((hframe 34 (Or.inr (by decide))).trans hc)
      ((hframe 39 (Or.inr (by decide))).trans ha) hT.2
  let fresh := (task.step weight).2
  have hfresh : fresh = [.outputs n base (index+1)
      (selectorNextRank a head tail).1 (selectorNextRank a head tail).2] := by
    simp [fresh,task,SelectorBuildTask.step,hi,hh]
  refine ⟨next,?_,?_,hpr,hclear,hterms,?_⟩
  · have hf' : RunLoads P S 22 ⟨e,m⟩ ⟨e+24,mid⟩ := by simpa [hi] using hf
    refine (hf'.trans he).cast_count ?_
    simp [task,selectorTraversalStepCost,hi]
    split <;> omega
  · apply selectorStackLoaded_replace next stack fresh rest
    · rwa [hfresh]
    · apply selectorStackData_transport stack _ hm.2
      intro x hxl hxh
      rw [selectorStackWords_length] at hxh
      have hxp : x < pStack := by dsimp [pStack]; push_cast at hxh; omega
      exact hfr x (Or.inl (by omega)) (Or.inl hxp) (Or.inl (by dsimp [pStack] at hxp; omega))
    · rw [hfresh]
      exact hdata
  · intro x hx hstack' hp'
    have hx' : (x < 0 ∨ 44 ≤ x) ∨ x ∈ [0,1,2,4,5,21,31,32,33,34,35,39,41,42] := by
      rcases hx with h|h
      · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
    exact (hfr x hx (by dsimp [pStack]; omega) hp').trans (hframe x hx')

theorem drv_endOutputs_loaded {a b : ℕ} (weight : Fin a → Fin b → ℤ) (S : Set ℤ) (hD : DrvCode P e)
    (m : ℤ → BitVec w)
    (stack powTable : ℤ) (n base index head tail : ℕ) (rest : List SelectorBuildTask)
    (hw : 3 ≤ w) (hbase : 44 ≤ stack)
    (hfit : stack+6*(rest.length:ℤ)+6 < (2:ℤ)^(w-1))
    (hpf : 44 ≤ powTable+n ∧ powTable+n < (2:ℤ)^(w-1))
    (hindex : a^(n+1) ≤ index) (hhi : (index:ℤ)-(a^(n+1):ℕ) < (2:ℤ)^(w-1))
    (h₁ : m 1 = 1) (hs : m 21 = BitVec.ofInt w stack)
    (hjump : (m 4).toInt < 0) (hpt : m 42 = BitVec.ofInt w powTable)
    (hpow : m (powTable+n) = BitVec.ofInt w (a^(n+1):ℕ))
    (hstack : SelectorStackLoaded m stack (.outputs n base index head tail::rest))
    (hS : Set.Ico (stack+6*(rest.length:ℤ)) (stack+6*(rest.length:ℤ)+6) ⊆ S)
    (hT : powTable+n ∈ S) :
    ∃ next, RunLoads P S 23 ⟨e,m⟩ ⟨e,next⟩ ∧
      SelectorStackLoaded next stack (((SelectorBuildTask.outputs n base index head tail).step weight).2++rest) ∧
      (∀ x : ℤ, ((x < 0 ∨ 44 ≤ x) ∨ x ∈ [0,1,2,4,5,21,31,32,33,34,35,39,41,42]) → next x = m x) := by
  have hpos : (0:ℤ) ≤ 2^(w-1) := by positivity
  have hini : ((a^(n+1):ℕ):ℤ) ≤ index := by exact_mod_cast hindex
  obtain ⟨next,he,hs',_,hf⟩ := drv_outputGate_loaded S hD m
    stack powTable n base index head tail rest hw hbase hfit hpf (by omega) hhi h₁ hs hjump hpt hpow hstack
    hS hT
  have hn : ¬index < a^(n+1) := by omega
  refine ⟨next,by simpa [hn] using he,?_,hf⟩
  simpa [SelectorBuildTask.step,hn] using hs'


/-! ## Generator steps -/

namespace GenRun

open SelectorGeneratorConfig

open private SelectorGeneratorConfig.State.next stable_register loaded_frame wordLimit_pos leftFit liveFit
  from Submission.M30

variable {a b : ℕ}

theorem step_run {c : SelectorGeneratorConfig w a b} {task : SelectorBuildTask}
    {rest : List SelectorBuildTask} {records : List SelectorRecord} {m : ℤ → BitVec w}
    (weight : Fin a → Fin b → ℤ) (S : Set ℤ) (hD : DrvCode P e)
    (hSS : Set.Ico c.stack c.records ⊆ S)
    (hST : ∀ n : ℕ, n < c.depth → c.power+n ∈ S ∧ c.space+n ∈ S ∧ c.offset+n ∈ S)
    (h : c.State (task::rest) records m) :
    ∃ next, c.State ((task.step weight).2++rest) (records++c.emit task) next ∧
      RunLoads P S (selectorTraversalStepCost a b task) ⟨e,m⟩ ⟨e,next⟩ := by
  let p := c.cursor records
  let Q := (2:ℤ)^(w-1)
  have hpos : 0 < Q := wordLimit_pos w
  have hp : c.records ≤ p := le_add_of_nonneg_right (by positivity)
  have hl := c.stackLow
  have hh := c.stackHigh
  have hw := c.wordWidth
  have hvalid := h.valid task List.mem_cons_self
  have hbounded := h.bounded task List.mem_cons_self
  have hr := h.registers
  have h1 : m 1 = 1 := hr 1 1 (by simp [fixed])
  have h2 : m 2 = 0 := hr 2 0 (by simp [fixed])
  have hj : (m 4).toInt < 0 := by
    rw [hr 4 (-1) (by simp [fixed]),BitVec.toInt_ofInt_eq_self (by omega)
      (show -Q ≤ -1 by omega) (show -1 < Q by omega)]
    decide
  have hs : m 21 = BitVec.ofInt w c.stack := hr 21 _ (by simp [fixed])
  have hb : m 33 = BitVec.ofInt w b := hr 33 _ (by simp [fixed])
  have hpow : m 42 = BitVec.ofInt w c.power := hr 42 _ (by simp [fixed])
  have hspace : m 31 = BitVec.ofInt w c.space := hr 31 _ (by simp [fixed])
  have hoffset : m 32 = BitVec.ofInt w c.offset := hr 32 _ (by simp [fixed])
  have hc : m 34 = BitVec.ofInt w c.coefficient := hr 34 _ (by simp [fixed])
  have ha : m 39 = BitVec.ofInt w a := hr 39 _ (by simp [fixed])
  have htemp : m 5 = BitVec.ofInt w c.temp := hr 5 _ (by simp [fixed])
  have hzero : m 35 = BitVec.ofInt w c.zero := hr 35 _ (by simp [fixed])
  have htag : m 41 = 2 := hr 41 2 (by simp [fixed])
  have hcharge : p+6+12*(b:ℤ) < Q := by
    have hr := h.reserve
    have he := selectorTraversalRemainingFuel_cons weight task rest hvalid
    have hn : 1 ≤ pending a b (task::rest) := by rw [pending,← he]; omega
    have hn' : 1 ≤ (pending a b (task::rest):ℤ) := by exact_mod_cast hn
    have hm := mul_le_mul_of_nonneg_left hn' (by positivity : 0 ≤ 6*(1+2*(b:ℤ)))
    simp only [mul_one] at hm
    change p+6*(1+2*(b:ℤ))*(pending a b (task::rest):ℤ) < Q at hr
    omega
  have hstackEnd : c.stack+6*(rest.length:ℤ)+6 ≤ c.records := by
    have hs' := selectorStackBudget_length h.stackBudget
    have hlen : ((task::rest).length:ℤ) ≤ 2*(c.depth:ℤ)+1 := by exact_mod_cast hs'
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at hlen
    omega
  have hSf : Set.Ico (c.stack+6*(rest.length:ℤ)) (c.stack+6*(rest.length:ℤ)+6) ⊆ S := by
    intro z hz
    apply hSS
    simp only [Set.mem_Ico] at hz ⊢
    have h0 : (0:ℤ) ≤ 6*(rest.length:ℤ) := by positivity
    omega
  have htop : c.stack+6*(rest.length:ℤ)+6 < Q := by omega
  have hnextEnd : c.stack+6*(rest.length:ℤ)+6*((task.step weight).2.length:ℤ) ≤ c.records := by
    have hs' := selectorStackBudget_length (selectorStackBudget_step weight task rest h.stackBudget)
    have hlen : (((task.step weight).2++rest).length:ℤ) ≤ 2*(c.depth:ℤ)+1 := by exact_mod_cast hs'
    simp only [List.length_append,Nat.cast_add] at hlen
    omega
  have hf (x : ℤ)
      (hx : x ∈ ([1,2,4,5,21,31,32,33,34,35,39,41,42] : List ℤ) ∨
        44 ≤ x ∧ (x < c.stack ∨ c.records ≤ x)) :
      ((x < 0 ∨ 44 ≤ x) ∨ x ∈ ([1,2,4,5,21,31,32,33,34,35,39,41,42] : List ℤ)) ∧
      (x < c.stack ∨ c.records ≤ x) := by
    rcases hx with hx|⟨hx,hx'⟩
    · refine ⟨Or.inr hx,Or.inl ?_⟩
      simp at hx
      rcases hx with he|he|he|he|he|he|he|he|he|he|he|he|he <;> omega
    · exact ⟨Or.inl (Or.inr hx),hx'⟩
  have hfn (x : ℤ)
      (hx : (x < 0 ∨ 44 ≤ x) ∨ x ∈ ([1,2,4,5,21,31,32,33,34,35,39,41,42] : List ℤ)) :
      (x < 0 ∨ 44 ≤ x) ∨ x ∈ ([0,1,2,4,5,21,31,32,33,34,35,39,41,42] : List ℤ) :=
    hx.imp id (List.mem_cons_of_mem _)
  have hno (next : ℤ → BitVec w) (hemit : c.emit task = [])
      (hstack' : SelectorStackLoaded next c.stack ((task.step weight).2++rest))
      (hfr : ∀ x, ((x < 0 ∨ 44 ≤ x) ∨ x ∈ ([0,1,2,4,5,21,31,32,33,34,35,39,41,42] : List ℤ)) →
        (x < c.stack ∨ c.records ≤ x) → next x = m x) :
      c.State ((task.step weight).2++rest) (records++c.emit task) next := by
    apply SelectorGeneratorConfig.State.next weight h hstack'
    · rw [hemit]
      have hh0 := hfr 0 (Or.inr (by decide)) (Or.inl (by omega))
      simpa [hh0] using h.cursor
    · rw [hemit]
      intro i
      exact i.elim0
    · intro x hx _
      exact hfr x (hfn x (hf x hx).1) (hf x hx).2
  cases task with
  | visit n base ib stride =>
    cases n with
    | zero =>
      obtain ⟨next,he,hstack',hptr',hrec,hfr⟩ := drv_leaf_loaded S hD m
        c.stack p c.zero base ib stride rest hw hl (by omega) (by omega) h1 h2 hs hj h.cursor hzero h.stack hSf
      refine ⟨next,?_,he⟩
      apply SelectorGeneratorConfig.State.next weight h hstack'
      · exact hptr'
      · intro j
        fin_cases j
        change (selectorLeafRecord (base:ℤ) (ib:ℤ) c.zero).Loaded next (p+6*(0:ℤ))
        simpa only [mul_zero,add_zero] using hrec
      · intro x hx hxp
        exact hfr x (hf x hx).1 (Or.inl hxp)
    | succ n =>
      have hn : (n:ℤ) < Q := by
        have hnd : n < c.depth := hbounded
        have hnd' : (n:ℤ) < c.depth := by exact_mod_cast hnd
        exact hnd'.trans c.depthFit
      have hend : c.stack+6*(rest.length:ℤ)+12 ≤ c.records := hnextEnd
      obtain ⟨next,he,hstack',hfr⟩ := drv_enter_loaded weight S hD m
        c.stack n base ib stride rest hw hl (by omega) hn h1 h2 hs hj htag h.stack hSf
      refine ⟨next,hno next rfl hstack' ?_,he⟩
      intro x hx hx'
      exact hfr x hx (by omega)
  | children n base ib stride digit =>
    obtain ⟨hn,hd⟩ := hbounded
    by_cases hlt : digit < b
    · obtain ⟨_,hst,hot⟩ := h.tables n hn
      have hsa := c.spaceAddress n hn
      have hoa := c.offsetAddress n hn
      have hend : c.stack+6*(rest.length:ℤ)+12 ≤ c.records := by
        simpa [SelectorBuildTask.step,hlt] using hnextEnd
      obtain ⟨next,he,hstack',hfr⟩ := drv_child_loaded weight S hD m
        c.stack c.space c.offset n base ib stride digit rest hw hl (by omega) hlt c.baseFit
        ⟨hsa.1,by omega⟩ ⟨hoa.1,by omega⟩ hspace hoffset hst hot h1 h2 hs hj hb h.stack hSf
        ⟨(hST n hn).2.1,(hST n hn).2.2⟩
      refine ⟨next,hno next rfl hstack' ?_,?_⟩
      · intro x hx hx'
        exact hfr x hx (by omega)
      · exact he.cast_count (by simp [selectorTraversalStepCost,hlt])
    · have heq : digit = b := by omega
      obtain ⟨next,he,hstack',hfr⟩ := drv_endChildren_loaded weight S hD m
        c.stack n base ib stride digit rest hw hl htop (by omega) (by rw [heq]; omega) h1 hs hj hb h.stack hSf
      refine ⟨next,hno next rfl hstack' (fun x hx _ => hfr x hx),?_⟩
      exact he.cast_count (by simp [selectorTraversalStepCost,hlt])
  | outputs n base index head tail =>
    obtain ⟨hn,hi⟩ := hbounded
    obtain ⟨hpt,hst,hot⟩ := h.tables n hn
    have hpa := c.powerAddress n hn
    have hsa := c.spaceAddress n hn
    have hoa := c.offsetAddress n hn
    by_cases hlt : index < a^(n+1)
    · have hhead : head < a := hvalid.1
      have hafit : (a:ℤ) ≤ Q := (leftFit c).resolve_right (by omega)
      obtain ⟨next,he,hstack',hptr',hreset,hterms,hfr⟩ :=
        drv_outputLive_loaded weight S hD m c.stack p c.temp c.coefficient
          c.power c.space c.offset n base index head tail rest hw hl (by omega) hcharge
          hlt hhead hafit (liveFit c n hn) ⟨hpa.1,by omega⟩ ⟨hsa.1,by omega⟩ ⟨hoa.1,by omega⟩
          hpow hspace hoffset hpt hst hot h1 h2 hs hj h.cursor htemp hc hb ha h.stack hSf (hST n hn)
      refine ⟨next,?_,he⟩
      apply SelectorGeneratorConfig.State.next weight h hstack'
      · have hemit : (c.emit (.outputs n base index head tail)).length = 1+2*b := by
          simp [emit,hlt]
        rw [hemit]
        push_cast
        (convert hptr' using 2; ring)
      · simp only [emit,dif_pos hlt,dot]
        apply selectorPositionalDotRecords_loaded _ _ _ _ _ _ hreset
        intro j
        have hsrc : ((base+selectorTraceOffset a b n+tail+j.val*selectorTraceSpace a b n:ℕ):ℤ) =
            ((base+selectorTraceOffset a b n+tail:ℕ):ℤ)+j.val*selectorTraceSpace a b n := by
          push_cast
          ring
        simpa only [hsrc] using hterms j
      · intro x hx hxp
        exact hfr x (hf x hx).1 (by have h := (hf x hx).2; omega) (Or.inl hxp)
    · have heq : index = a^(n+1) := by omega
      obtain ⟨next,he,hstack',hfr⟩ := drv_endOutputs_loaded weight S hD m
        c.stack c.power n base index head tail rest hw hl htop ⟨hpa.1,by omega⟩
        (by omega) (by rw [heq]; omega) h1 hs hj hpow hpt h.stack hSf (hST n hn).1
      refine ⟨next,hno next (by simp [emit,hlt]) hstack' (fun x hx _ => hfr x hx),?_⟩
      exact he.cast_count (by simp [selectorTraversalStepCost,hlt])

theorem finish_run {c : SelectorGeneratorConfig w a b} (S : Set ℤ) (hD : DrvCode P e)
    (records : List SelectorRecord) (m : ℤ → BitVec w) (h : c.State [] records m) :
    ∃ next, c.State [] records next ∧ RunLoads P S 3 ⟨e,m⟩ ⟨e+189,next⟩ := by
  let next := Function.update m 28 (0:BitVec w)
  have hw := c.wordWidth
  have hs : m 21 = BitVec.ofInt w c.stack := h.registers 21 _ (by simp [fixed])
  have hp : m 20 = BitVec.ofInt w c.stack := by simpa using h.stack.1
  have hj : (m 4).toInt < 0 := by
    have hpos : (0:ℤ) < 2^(w-1) := wordLimit_pos w
    rw [h.registers 4 (-1) (by simp [fixed]),
      BitVec.toInt_ofInt_eq_self (by omega) (by omega) (by omega)]
    decide
  have he := drv_empty_run S hD m c.stack (by omega) hs hp hj
  refine ⟨next,⟨⟨by simpa [next] using hp,fun i => i.elim0⟩,h.stackBudget,h.valid,h.bounded,?_,?_,?_,?_,
    h.reserve⟩,he⟩
  · intro x v hx
    have hh := stable_register hx
    have hn : x ≠ 28 := by
      simp at hh
      rcases hh with ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht <;> omega
    exact (Function.update_of_ne hn _ _).trans (h.registers x v hx)
  · intro n hn
    obtain ⟨hp,hsp,ho⟩ := h.tables n hn
    have hpa := (c.powerAddress n hn).1
    have hsa := (c.spaceAddress n hn).1
    have hoa := (c.offsetAddress n hn).1
    exact ⟨(Function.update_of_ne (by omega) _ _).trans hp,
      (Function.update_of_ne (by omega) _ _).trans hsp,
      (Function.update_of_ne (by omega) _ _).trans ho⟩
  · exact (Function.update_of_ne (by decide : (0:ℤ) ≠ 28) _ _).trans h.cursor
  · apply loaded_frame c.records records h.loaded
    intro x hx _
    have hr := c.stackHigh
    have hl := c.stackLow
    exact Function.update_of_ne (by omega) _ _

end GenRun

theorem genLoop_run {a b : ℕ} {O : Type} (weight : Fin a → Fin b → ℤ) (S : Set ℤ)
    (State : List SelectorBuildTask → List O → (ℤ → BitVec w) → Prop)
    (emit : SelectorBuildTask → List O) (stepCost : SelectorBuildTask → ℕ)
    (hstep : ∀ task rest emitted m, State (task::rest) emitted m →
      ∃ next, State ((task.step weight).2++rest) (emitted++emit task) next ∧
        RunLoads P S (stepCost task) ⟨e,m⟩ ⟨e,next⟩)
    (hexit : ∀ emitted m, State [] emitted m →
      ∃ next, State [] emitted next ∧ RunLoads P S 3 ⟨e,m⟩ ⟨e+189,next⟩)
    (budget : ℕ) (tasks : List SelectorBuildTask) (emitted : List O)
    (m : ℤ → BitVec w) (hstart : State tasks emitted m)
    (hfin : (SelectorBuildTask.run weight budget tasks).2 = []) :
    ∃ next, State [] (emitted++selectorTraversalEmission weight emit budget tasks) next ∧
      RunLoads P S (selectorTraversalRunCost weight stepCost budget tasks) ⟨e,m⟩ ⟨e+189,next⟩ := by
  induction budget generalizing tasks emitted m with
  | zero =>
    have hnil : tasks = [] := hfin
    subst tasks
    obtain ⟨next,hs,he⟩ := hexit emitted m hstart
    exact ⟨next,by simpa [selectorTraversalEmission] using hs,he⟩
  | succ budget ih =>
    cases tasks with
    | nil =>
      obtain ⟨next,hs,he⟩ := hexit emitted m hstart
      exact ⟨next,by simpa [selectorTraversalEmission] using hs,he⟩
    | cons task rest =>
      obtain ⟨mid,hmid,he⟩ := hstep task rest emitted m hstart
      obtain ⟨next,hstate,hend⟩ := ih _ _ _ hmid hfin
      refine ⟨next,?_,?_⟩
      · simpa [selectorTraversalEmission,List.append_assoc] using hstate
      · exact (he.trans hend).cast_count (by simp [selectorTraversalRunCost])

theorem frontierH2_C2L_eval_gen_proof : H2C2LEvalGen := by
  intro w a b c weight P e m base inputBase inputStride S hcode hstack hregs htab hcursor hreserve hSS hST
  have hD := DrvCode.of hcode
  let tasks := c.initialTasks base inputBase inputStride
  let fuel := SelectorBuildTask.visitFuel a b c.depth
  have hvalid : ∀ task ∈ tasks, task.Valid a := by
    simp [tasks,SelectorGeneratorConfig.initialTasks,SelectorBuildTask.Valid]
  have hbound : ∀ task ∈ tasks, task.bounded a b c.depth := by
    simp [tasks,SelectorGeneratorConfig.initialTasks,SelectorBuildTask.bounded]
  have hm : c.State tasks [] m := by
    refine ⟨hstack,selectorStackBudget_start c.depth base inputBase inputStride,hvalid,hbound,hregs,htab,?_,?_,?_⟩
    · simpa [SelectorGeneratorConfig.cursor] using hcursor
    · intro i
      exact i.elim0
    · simpa [tasks,SelectorGeneratorConfig.initialTasks,SelectorGeneratorConfig.pending,
        SelectorGeneratorConfig.cursor,SelectorBuildTask.fuel] using hreserve
  have hp : SelectorGeneratorConfig.pending a b tasks ≤ fuel := by
    simp [tasks,SelectorGeneratorConfig.initialTasks,SelectorGeneratorConfig.pending,fuel,SelectorBuildTask.fuel]
  have hr := SelectorBuildTask.run_eq_reference weight c.positive tasks fuel hvalid hp
  have hf : (SelectorBuildTask.run weight fuel tasks).2 = [] := by
    rw [hr]
  obtain ⟨next,-,he⟩ := genLoop_run weight S c.State c.emit (selectorTraversalStepCost a b)
    (fun task rest rs st h => GenRun.step_run weight S hD hSS hST h)
    (fun rs st h => GenRun.finish_run S hD rs st h) fuel tasks [] m hm hf
  exact he.2

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# C2L-eval part `H2C2LEvalInterp`: loads of the record interpreter

Exact-run replay of `selectorInterpreter_continue`. Each iteration reads the six record words
through the cursor in cell 0 (`[p, p+6)`) and the two sources (`load 5 5`, `load 6 6`).
-/

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

open private selectorStraightStep selectorRecordFields selectorRecordALU selectorRecordFields_fold
  selectorRecordReadState selectorInterpreterStep from Submission.M30

/-- Field reads `[load r 0, add 0 0 1]` through the cursor in cell 0 (unit in cell 1). -/
theorem OracleWordLoadsIn.relayCursor {w : ℕ} {P : List EndStatement.Instr} (R : List ℤ)
    (hR : ∀ r ∈ R, r ≠ 0 ∧ r ≠ 1) (pc : ℕ) (m : ℤ → BitVec w) (p : ℤ)
    (hcode : CodeAt P pc (R.flatMap fun r => [.load r 0, .add 0 0 1]))
    (hw : 0 < w) (hp : 0 ≤ p) (htop : p+R.length < (2 : ℤ)^(w-1))
    (h0 : m 0 = BitVec.ofInt w p) (h1 : m 1 = 1) :
    OracleWordLoadsIn P (Set.Ico p (p+R.length))
      (R.flatMap fun r => [EndStatement.Instr.load r 0, .add 0 0 1]).length ⟨pc,m⟩ := by
  induction R generalizing pc m p with
  | nil => exact OracleWordLoadsIn.zero _
  | cons r rs ih =>
    obtain ⟨⟨hr0,hr1⟩,hrs⟩ := List.forall_mem_cons.1 hR
    have hcode' : CodeAt P pc ([.load r 0, .add 0 0 1] ++
        rs.flatMap fun r => [EndStatement.Instr.load r 0, .add 0 0 1]) := by
      simpa using hcode
    have hpos : (0 : ℤ) < 2^(w-1) := by positivity
    have hget : (m 0).toInt = p := by
      rw [h0,BitVec.toInt_ofInt_eq_self hw (by simp at htop; omega) (by simp at htop; omega)]
    have hPair : OracleWordLoadsIn P (Set.Ico p (p+(r::rs).length)) 2 ⟨pc,m⟩ := by
      have := OracleWordLoadsIn.straight (S := Set.Ico p (p+(r::rs).length))
        [.load r 0, .add 0 0 1] pc m hcode'.left
        (by simp [Straight]) (fun k hk i j hij => by
          have hk' : k = 0 ∨ k = 1 := by simp at hk; omega
          rcases hk' with rfl | rfl
          · simp at hij
            obtain ⟨-,rfl⟩ := hij
            simp only [List.take_zero,effects_nil,hget]
            simp
          · simp at hij)
      simpa using this
    set m' := effects [EndStatement.Instr.load r 0, .add 0 0 1] m with hm'
    have hSteps : Steps P 2 ⟨pc,m⟩ ⟨pc+2,m'⟩ :=
      steps_straight [.load r 0, .add 0 0 1] pc m hcode'.left (by simp [Straight])
    have h0' : m' 0 = BitVec.ofInt w (p+1) := by
      simp [hm',effects,effect,hr0.symm,h0,hr1.symm,h1,BitVec.ofInt_add]
    have h1' : m' 1 = 1 := by
      simp [hm',effects,effect,Function.update_apply,hr1.symm,h1]
    have hRest := ih hrs (pc+2) m' (p+1) (by simpa using hcode'.right) (by omega)
      (by simp at htop ⊢; omega) h0' h1'
    have hAll := hPair.trans hSteps (hRest.mono (by
      intro z hz
      simp only [Set.mem_Ico,List.length_cons,Nat.cast_add,Nat.cast_one] at hz ⊢
      omega))
    have hLen : (List.flatMap (fun r => [EndStatement.Instr.load r 0, .add 0 0 1]) (r::rs)).length =
        2+(List.flatMap (fun r => [EndStatement.Instr.load r 0, .add 0 0 1]) rs).length := by
      simp; omega
    rw [hLen]
    exact hAll

private theorem fields_eq : selectorRecordFields =
    ([4,5,6,7,8,9] : List ℤ).flatMap (fun r => [EndStatement.Instr.load r 0, .add 0 0 1]) := rfl

private theorem effects_fields {w : ℕ} (m : ℤ → BitVec w) :
    effects selectorRecordFields m = selectorRecordFields.foldl selectorStraightStep m := rfl

private theorem effects_alu {w : ℕ} (m : ℤ → BitVec w) :
    effects selectorRecordALU m = selectorRecordALU.foldl selectorStraightStep m := rfl

private theorem body_eq : selectorInterpreterBody = selectorRecordFields ++ selectorRecordALU := rfl

private theorem step_eq {w : ℕ} (m : ℤ → BitVec w) :
    selectorInterpreterStep m =
      selectorRecordALU.foldl selectorStraightStep (selectorRecordFields.foldl selectorStraightStep m) := by
  show selectorInterpreterBody.foldl selectorStraightStep m = _
  rw [body_eq,List.foldl_append]

/-- One interpreter iteration (26 steps): branch, body, count, jump back. -/
theorem interp_iter_run {w : ℕ} {P : List EndStatement.Instr} (S : Set ℤ) {pc : ℕ}
    (hcode : CodeAt P pc (selectorInterpreter pc)) (r : SelectorRecord) (p : ℤ)
    (m : ℤ → BitVec w) (hw : 0 < w) (hf : r.Fits w)
    (hp : 12 ≤ p) (hp' : p+6 < (2 : ℤ)^(w-1))
    (hptr : m 0 = BitVec.ofInt w p) (hone : m 1 = 1) (hload : r.Loaded m p)
    (hc : (m 2).toInt < 0) (hj : ((selectorInterpreterStep m) 3).toInt < 0)
    (hS : Set.Ico p (p+6) ⊆ S) (hlr : r.left ∈ S ∧ r.right ∈ S) :
    RunLoads P S 26 ⟨pc,m⟩ ⟨pc,selectorInterpreterTick m⟩ := by
  have hpos : (0 : ℤ) < 2^(w-1) := by positivity
  have hcode' : CodeAt P pc ([.bltz 2 (pc+2), .bltz 3 (pc+27)] ++ selectorRecordFields ++
      (selectorRecordALU ++ [.add 2 2 1, .bltz 3 pc])) := by
    simpa [selectorInterpreter,body_eq,List.append_assoc] using hcode
  have hb0 : CodeAt P pc [.bltz 2 (pc+2)] := by
    have := hcode'.left.left
    exact this.left (l₂ := [.bltz 3 (pc+27)])
  have h1 := RunLoads.bltz_taken S hb0 hc
  -- fields
  have hF : CodeAt P (pc+2) selectorRecordFields := by simpa using codeAt_sub hcode'
  have hlenF : selectorRecordFields.length = 12 := by rw [fields_eq]; rfl
  have hFsteps := steps_straight selectorRecordFields (pc+2) m hF (by
    rw [fields_eq]; simp [Straight])
  have hFloads := OracleWordLoadsIn.relayCursor [4,5,6,7,8,9] (by simp) (pc+2) m p
    (by rw [← fields_eq]; exact hF) hw (by omega) (by simp; omega) hptr hone
  have hFrun : RunLoads P S 12 ⟨pc+2,m⟩ ⟨pc+2+12,selectorRecordReadState r p m⟩ := by
    have hmem : effects selectorRecordFields m = selectorRecordReadState r p m := by
      rw [effects_fields]
      exact selectorRecordFields_fold r p m hw hp hp' hptr hone hload
    rw [hmem,hlenF] at hFsteps
    refine ⟨hFsteps,?_⟩
    have := hFloads.mono (S' := S) (by
      intro z hz; apply hS; simp only [Set.mem_Ico] at hz ⊢; simp at hz; omega)
    simpa [fields_eq] using this
  -- ALU
  let rs := selectorRecordReadState r p m
  have hA : CodeAt P (pc+2+12) selectorRecordALU := by
    have := (codeAt_sub (A := [.bltz 2 (pc+2), .bltz 3 (pc+27)] ++ selectorRecordFields)
      (X := selectorRecordALU) (B := [.add 2 2 1, .bltz 3 pc])
      (by simpa [List.append_assoc] using hcode'))
    simpa [hlenF,Nat.add_assoc] using this
  have hdec (a : ℤ) (ha : 12 ≤ a) (ha' : a < (2 : ℤ)^(w-1)) : (BitVec.ofInt w a).toInt = a :=
    BitVec.toInt_ofInt_eq_self hw (by omega) ha'
  have h5 : rs 5 = BitVec.ofInt w r.left := by simp [rs,selectorRecordReadState]
  have h6 : rs 6 = BitVec.ofInt w r.right := by simp [rs,selectorRecordReadState]
  have hArun := runLoads_straight (S := S) selectorRecordALU (pc+2+12) rs hA
    (by simp [selectorRecordALU,Straight]) (by
      intro k hk i j hop
      simp only [selectorRecordALU,List.length_cons,List.length_nil] at hk
      interval_cases k <;> simp [selectorRecordALU] at hop
      · obtain ⟨rfl,rfl⟩ := hop
        simpa [effects,h5,hdec r.left hf.2.2.1 hf.2.2.2.1] using hlr.1
      · obtain ⟨rfl,rfl⟩ := hop
        simpa [selectorRecordALU,effects,effect,Function.update_apply,h6,hdec r.right hf.2.2.2.2.1 hf.2.2.2.2.2] using hlr.2)
  have hstep : effects selectorRecordALU rs = selectorInterpreterStep m := by
    rw [effects_alu,step_eq]
    congr 1
    exact (selectorRecordFields_fold r p m hw hp hp' hptr hone hload).symm
  rw [hstep] at hArun
  -- count and jump
  let s := selectorInterpreterStep m
  have hT : CodeAt P (pc+25) [.add 2 2 1, .bltz 3 pc] := by
    have := (codeAt_sub (A := [.bltz 2 (pc+2), .bltz 3 (pc+27)] ++ selectorRecordFields ++ selectorRecordALU)
      (X := [.add 2 2 1, .bltz 3 pc]) (B := []) (by simpa [List.append_assoc] using hcode'))
    simpa [hlenF,selectorRecordALU] using this
  have hT2 : CodeAt P (pc+25) ([.add 2 2 1] ++ [.bltz 3 pc]) := hT
  have hadd := runLoads_straight_noLoad (S := S) [.add 2 2 1] (pc+25) s hT2.left
    (by simp [Straight]) (by simp)
  have htick : effects [EndStatement.Instr.add 2 2 1] s = selectorInterpreterTick m := rfl
  rw [htick] at hadd
  have hj' : (selectorInterpreterTick m 3).toInt < 0 := by
    simpa [selectorInterpreterTick,Function.update_of_ne (by decide : (3:ℤ) ≠ 2)] using hj
  have hjmp := RunLoads.bltz_taken S (m := selectorInterpreterTick m) (by simpa using hT2.right) hj'
  have := h1.trans (hFrun.trans (hArun.trans (hadd.trans hjmp)))
  simpa [selectorRecordALU,Nat.add_assoc] using this

theorem interp_stop_run {w : ℕ} {P : List EndStatement.Instr} (S : Set ℤ) {pc : ℕ}
    (hcode : CodeAt P pc (selectorInterpreter pc)) (m : ℤ → BitVec w)
    (hc : 0 ≤ (m 2).toInt) (hj : (m 3).toInt < 0) :
    RunLoads P S 2 ⟨pc,m⟩ ⟨pc+27,m⟩ := by
  have hb : CodeAt P pc ([.bltz 2 (pc+2)] ++ [.bltz 3 (pc+27)]) := by
    have h' : CodeAt P pc ([.bltz 2 (pc+2), .bltz 3 (pc+27)] ++
        (selectorInterpreterBody ++ [.add 2 2 1, .bltz 3 pc])) := by
      simpa [selectorInterpreter,List.append_assoc] using hcode
    exact h'.left
  have h1 := RunLoads.bltz_next S hb.left (m := m) (by omega)
  have h2 := RunLoads.bltz_taken S (by simpa using hb.right) hj
  exact h1.trans h2

theorem frontierH2_C2L_eval_interp_proof : H2C2LEvalInterp := by
  intro w P pc records m p S hcode hw hp hend hptr hone hcount hjump hfit hloaded hdisjoint hS hsrc
  suffices h : ∃ next, RunLoads P S (26*records.length+2) ⟨pc,m⟩ ⟨pc+27,next⟩ by
    obtain ⟨_,h⟩ := h
    exact h.2
  induction records generalizing p m with
  | nil =>
    have hc : m 2 = 0 := by simpa using hcount
    have hcs : 0 ≤ (m 2).toInt := by simp [hc]
    exact ⟨m,by simpa using interp_stop_run S hcode m hcs hjump⟩
  | cons r rs ih =>
    let n := rs.length
    have hEnd : p+6*((n : ℤ)+1) < (2 : ℤ)^(w-1) := by
      simpa only [n,List.length_cons,Nat.cast_succ] using hend
    have hcnt : m 2 = BitVec.ofInt w (-((n : ℤ)+1)) := by
      simpa only [n,List.length_cons,Nat.cast_succ] using hcount
    have hcs : (m 2).toInt < 0 := by
      rw [hcnt, BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]
      omega
    have hf := hfit r List.mem_cons_self
    have hload : r.Loaded m p := by
      simpa [selectorRecordsLoaded] using hloaded ⟨0,Nat.succ_pos _⟩
    let next := selectorInterpreterTick m
    obtain ⟨hnext₀,hnext₁,hnext₂,hnext₃,hdata⟩ :=
      selectorInterpreterStep_spec r p m hw hf hp (by omega) hptr hone hload
    have hn (x : ℤ) (hx : x < 0 ∨ 12 ≤ x) : next x = r.apply m x := by
      simpa (disch := omega) only [next,selectorInterpreterTick,Function.update_of_ne] using hdata x hx
    have hptr' : next 0 = BitVec.ofInt w (p+6) := by
      simpa only [next,selectorInterpreterTick,Function.update_of_ne (by decide : (0 : ℤ) ≠ 2)] using hnext₀
    have hone' : next 1 = 1 := by
      simpa only [next,selectorInterpreterTick,Function.update_of_ne (by decide : (1 : ℤ) ≠ 2)] using hnext₁
    have hcount' : next 2 = BitVec.ofInt w (-(rs.length : ℤ)) := by
      simp only [next,selectorInterpreterTick,Function.update_self,hnext₂,hnext₁,hcnt]
      change BitVec.ofInt w (-((n : ℤ)+1)) + BitVec.ofInt w 1 = _
      rw [← BitVec.ofInt_add]
      congr 1
      simp only [n]
      omega
    have hjs : ((selectorInterpreterStep m) 3).toInt < 0 := by
      have h3 : selectorInterpreterStep m 3 = m 3 := hnext₃
      rwa [h3]
    have hjump' : (next 3).toInt < 0 := by
      simpa only [next,selectorInterpreterTick,Function.update_of_ne (by decide : (3 : ℤ) ≠ 2)] using hjs
    have hloaded' : selectorRecordsLoaded next (p+6) rs := by
      intro i
      let q := p+6+6*(i.val : ℤ)
      have hh : (rs.get i).Loaded m q := by
        have hi := hloaded i.succ
        change (rs.get i).Loaded m (p+6*((i.succ).val : ℤ)) at hi
        have he : p+6*((i.succ).val : ℤ) = q := by simp [q]; omega
        rwa [he] at hi
      have hframe (x : ℤ) (hx₁ : q ≤ x) (hx₂ : x < q+6) : next x = m x := by
        have hi := i.isLt
        have hi' : (i.val : ℤ) < n := by exact_mod_cast hi
        rw [hn x (by dsimp [q] at hx₁; omega)]
        apply Function.update_of_ne
        intro he
        have hm := hdisjoint r List.mem_cons_self
        simp only [List.length_cons,Nat.cast_succ] at hm
        dsimp [q,n] at *
        omega
      simpa (disch := omega) only [SelectorRecord.Loaded, hframe] using hh
    have hf' (r' : SelectorRecord) (hr' : r' ∈ rs) : r'.Fits w := hfit r' (by simp [hr'])
    have hdisjoint' (r' : SelectorRecord) (hr' : r' ∈ rs) :
        ¬(p+6 ≤ r'.dst ∧ r'.dst < (p+6)+6*(rs.length : ℤ)) := by
      have h := hdisjoint r' (by simp [hr'])
      simp only [List.length_cons,Nat.cast_succ] at h
      omega
    have hS' : Set.Ico (p+6) (p+6+6*(rs.length : ℤ)) ⊆ S := by
      intro z hz; apply hS; simp only [Set.mem_Ico,List.length_cons,Nat.cast_succ] at hz ⊢; omega
    have hS₀ : Set.Ico p (p+6) ⊆ S := by
      intro z hz; apply hS; simp only [Set.mem_Ico,List.length_cons,Nat.cast_succ] at hz ⊢
      have : (0:ℤ) ≤ n := by positivity
      omega
    have hsrc' : ∀ r' ∈ rs, r'.left ∈ S ∧ r'.right ∈ S := fun r' hr' => hsrc r' (by simp [hr'])
    have hiter := interp_iter_run S hcode r p m hw hf hp (by omega) hptr hone hload hcs hjs hS₀
      (hsrc r List.mem_cons_self)
    obtain ⟨fin,hrest⟩ := ih next (p+6) (by omega) (by dsimp [n] at hEnd; omega)
        hptr' hone' hcount' hjump' hf' hloaded' hdisjoint' hS' hsrc'
    exact ⟨fin,(hiter.trans hrest).cast_count (by simp; ring)⟩

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# C2L-eval part `H2C2LEvalSources`: record sources lie in `h2EvalRegion`

Membership version of `SelectorTransformFootprint.task_record_fits`: a leaf reads an input
cell and the zero cell; a node reset reads its destination (work area); a multiply-add reads a
coefficient, a work cell, its destination and the temporary cell.
-/

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

open private SelectorWorkWithin selectorOutputSourceWithin selectorOutputDestWithin
  from Submission.M30

variable {w a b : ℕ}

private theorem task_record_sources {c : SelectorGeneratorConfig w a b}
    (fp : SelectorTransformFootprint c)
    (task : SelectorBuildTask) (hv : task.Valid a)
    (hw : SelectorTaskFootprint a b fp.workLo fp.workHi fp.inputLo fp.inputHi task)
    (r : SelectorRecord) (hr : r ∈ c.emit task) :
    r.left ∈ h2EvalRegion c fp ∧ r.right ∈ h2EvalRegion c fp := by
  have hWork (x : ℕ) (hl : fp.workLo ≤ x) (hh : x < fp.workHi) : (x:ℤ) ∈ h2EvalRegion c fp := by
    unfold h2EvalRegion
    refine Or.inl (Or.inl (Or.inl (Or.inr ⟨by exact_mod_cast hl,by exact_mod_cast hh⟩)))
  have hTemp : c.temp ∈ h2EvalRegion c fp := by
    unfold h2EvalRegion; exact Or.inr (by simp)
  have hZero : c.zero ∈ h2EvalRegion c fp := by
    unfold h2EvalRegion; exact Or.inr (by simp)
  cases task with
  | visit n base ib stride =>
    cases n with
    | zero =>
      have hr' : r = selectorLeafRecord base ib c.zero := by simpa [SelectorGeneratorConfig.emit] using hr
      subst r
      have hin : (ib:ℤ) ∈ h2EvalRegion c fp := by
        have h1 := hw.2.1
        have h2 : ib < fp.inputHi := by simpa [selectorInputLimit] using hw.2.2
        unfold h2EvalRegion
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨by exact_mod_cast h1,by exact_mod_cast h2⟩))))
      exact ⟨hin,hZero⟩
    | succ => simp [SelectorGeneratorConfig.emit] at hr
  | children => simp [SelectorGeneratorConfig.emit] at hr
  | outputs n base index head tail =>
    by_cases hi : index < a^(n+1)
    · let dest := selectorTraceAddress a b (n+1) base ⟨index,hi⟩
      have hDest := selectorOutputDestWithin (b := b) hi hw
      have hd := hWork dest hDest.1 hDest.2
      simp only [SelectorGeneratorConfig.emit,dif_pos hi,SelectorGeneratorConfig.dot,
        selectorPositionalDotRecords,List.mem_cons] at hr
      rcases hr with hr|hr
      · subst r
        exact ⟨hd,hd⟩
      · simp only [selectorPositionalMaddRecords,List.mem_flatten,List.mem_ofFn] at hr
        obtain ⟨_,⟨j,rfl⟩,hr⟩ := hr
        have hh : head < a := hv.1
        have hSrc := selectorOutputSourceWithin hi hh hv.2 hw j
        have hs := hWork _ hSrc.1 hSrc.2
        have hc : c.coefficient+(head:ℤ)*b+j.val ∈ h2EvalRegion c fp := by
          unfold h2EvalRegion
          exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨head,hh⟩,j,rfl⟩))))
        simp only [selectorMaddRecords,List.mem_cons,List.mem_nil_iff,or_false] at hr
        rcases hr with hr|hr
        · subst r
          exact ⟨hc,by simpa using hs⟩
        · subst r
          exact ⟨hd,hTemp⟩
    · simp [SelectorGeneratorConfig.emit,hi] at hr

private theorem emission_sources {c : SelectorGeneratorConfig w a b}
    (fp : SelectorTransformFootprint c)
    (weight : Fin a → Fin b → ℤ) (budget : ℕ) (tasks : List SelectorBuildTask)
    (hv : ∀ task ∈ tasks, task.Valid a)
    (hw : ∀ task ∈ tasks, SelectorTaskFootprint a b fp.workLo fp.workHi fp.inputLo fp.inputHi task) :
    ∀ r ∈ selectorTraversalEmission weight c.emit budget tasks,
      r.left ∈ h2EvalRegion c fp ∧ r.right ∈ h2EvalRegion c fp := by
  induction budget generalizing tasks with
  | zero => simp [selectorTraversalEmission]
  | succ n ih =>
    cases tasks with
    | nil => simp [selectorTraversalEmission]
    | cons task rest =>
      intro r hr
      have hv' := hv task List.mem_cons_self
      have hw' := hw task List.mem_cons_self
      simp only [selectorTraversalEmission,List.mem_append] at hr
      rcases hr with hr|hr
      · exact task_record_sources fp task hv' hw' r hr
      · apply ih _ ?_ ?_ r hr
        · intro q hq
          rcases List.mem_append.mp hq with hq|hq
          · exact SelectorBuildTask.step_preserves_valid weight c.positive task hv' q hq
          · exact hv q (List.mem_cons_of_mem _ hq)
        · intro q hq
          rcases List.mem_append.mp hq with hq|hq
          · exact selectorTaskFootprint_step weight task hw' q hq
          · exact hw q (List.mem_cons_of_mem _ hq)

theorem frontierH2_C2L_eval_sources_proof : H2C2LEvalSources := by
  intro w a b c fp weight base inputBase inputStride hwork hinput
  apply emission_sources fp weight
  · simp [SelectorGeneratorConfig.initialTasks,SelectorBuildTask.Valid]
  · simp only [SelectorGeneratorConfig.initialTasks,List.mem_cons,List.mem_nil_iff,or_false,forall_eq]
    exact ⟨hwork,hinput⟩

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# C2L-eval: the transform evaluator reads only `h2Low ∪ h2EvalRegion`
-/

namespace APSPResearch
namespace Frontier

theorem frontierH2_C2L_eval_done : stub_pi% @APSPResearch.Frontier.frontierH2_C2L_eval.stmt :=
  frontierH2_C2L_eval_of_parts frontierH2_C2L_eval_gen_proof frontierH2_C2L_eval_interp_proof
    frontierH2_C2L_eval_sources_proof

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / C3f: sub-skeleton of the fold loop `frontierH2_C3_fold`

The loop `h2FoldBody` (arguments `[hi, stage, width, zp]`, local 4 the counter `c`, local 5 the run
sum) adds staging cell `stage+c` to slab cell `hi+zl c`. A run is a maximal block of equal table
entries; since the table is nondecreasing, each slab cell gets exactly one flush (the last cell of
its run, where `c+1 = width` or `zl (c+1) ≠ zl c`).

The invariant before counter `c` (`h2c3fMem`, `h2c3fPend`): every slab cell `hi+z`, `z < slab`,
other than the current run's `hi+zl c`, holds `mem (hi+z)` plus its staging cells `c' < c`; the
current run's cell is untouched and the run sum holds the run's cells `c' < c`. At `c = width`
there is no current run.

| part | content | size |
|---|---|---|
| `h2c3f_step` (native) | one round of the loop body, from the invariant at `c` to the one at `c+1`, within `60` steps | S–M |
| `h2c3f_noFlush` (math) | `c+1 < width`, `zl (c+1) = zl c`: the run sum grows by `stage+c`, the memory is unchanged | S |
| `h2c3f_flush` (math) | otherwise: the run sum restarts at `0`, cell `hi+zl c` gains the whole run | S |
| `h2c3f_runBound` (math) | `|run sum + stage c| ≤ width·B` and the full-run identity | S |
| `h2c3f_init`, `h2c3f_final` (math) | the invariant at `0` is `mem`; at `width` it is the postcondition | S |

All parts are proved.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## The loop and its invariant -/

/-- The body of the fold loop. -/
def h2c3fBody : Stmt :=
  .set 5 (v 5 +' M (v 1 +' v 4)) ;;
  .ite (v 4 +' k 1 <' v 2)
    (.ite (M (v 3 +' v 4 +' k 1) =' M (v 3 +' v 4)) .skip h2FoldFlush)
    h2FoldFlush ;;
  .set 4 (v 4 +' k 1)

theorem h2FoldBody_eq :
    h2FoldBody = (.set 4 (k 0) ;; .set 5 (k 0) ;; .while (v 4 <' v 2) h2c3fBody ;; .set 0 (k 0)) :=
  rfl

/-- The run sum before counter `c`: the staging cells `c' < c` of the current run. -/
def h2c3fPend (mem : ℕ → ℤ) (stage width : ℕ) (zl : ℕ → ℕ) (c : ℕ) : ℤ :=
  if c < width then ∑ c' ∈ (Finset.range c).filter (fun c' => zl c' = zl c), mem (stage+c') else 0

/-- The memory before counter `c`: every slab cell `hi+z` (`z < slab`) other than the current
run's has gained its staging cells `c' < c`. -/
def h2c3fMem (mem : ℕ → ℤ) (hi stage width slab : ℕ) (zl : ℕ → ℕ) (c : ℕ) : ℕ → ℤ := fun a =>
  if hi ≤ a ∧ a < hi+slab ∧ ¬ (c < width ∧ zl c = a-hi) then
    mem a+∑ c' ∈ (Finset.range c).filter (fun c' => zl c' = a-hi), mem (stage+c')
  else mem a

/-- The locals before counter `c` with run sum `pend`. -/
def h2c3fLoc (hi stage width zp c : ℕ) (pend : ℤ) : ℕ → ℤ :=
  Function.update (Function.update (frame [(hi : ℤ),stage,width,zp]) 4 (c : ℤ)) 5 pend

/-- The state before counter `c`. -/
def h2c3fState (mem : ℕ → ℤ) (hi stage width zp slab : ℕ) (zl : ℕ → ℕ) (c : ℕ) : State :=
  ⟨h2c3fLoc hi stage width zp c (h2c3fPend mem stage width zl c),
    h2c3fMem mem hi stage width slab zl c⟩

/-- The hypotheses of `frontierH2_C3_fold`, bundled. -/
structure H2C3FOk (lim : Limits) (mem : ℕ → ℤ) (live : Set ℤ) (hi stage width zp slab B : ℕ)
    (zl : ℕ → ℕ) : Prop where
  apart : hi+slab ≤ zp
  tab : zp+width ≤ stage
  fit : stage+width ≤ lim.space
  space : (lim.space : ℤ) ≤ lim.word
  hiLive : oracleLightDenseSpan live hi slab
  stageLive : oracleLightDenseSpan live stage width
  tabLive : oracleLightDenseSpan live zp width
  zlv : ∀ c < width, mem (zp+c) = zl c ∧ zl c < slab
  mono : ∀ c c', c ≤ c' → c' < width → zl c ≤ zl c'
  cell : ∀ c < width, |mem (stage+c)| ≤ (B : ℤ)
  bound : ((width*B : ℕ) : ℤ) ≤ lim.word
  word : ∀ z < slab, |mem (hi+z)+∑ c ∈ (Finset.range width).filter (fun c => zl c = z),
    mem (stage+c)| ≤ lim.word

/-! ## Math parts -/

/-- The run sum with the current cell. -/
private theorem h2c3f_pendSucc {mem : ℕ → ℤ} {stage width : ℕ} {zl : ℕ → ℕ} {c : ℕ} (hc : c < width) :
    h2c3fPend mem stage width zl c+mem (stage+c) =
      ∑ c' ∈ (Finset.range (c+1)).filter (fun c' => zl c' = zl c), mem (stage+c') := by
  rw [Finset.range_add_one, Finset.filter_insert, if_pos rfl,
    Finset.sum_insert (by simp), h2c3fPend, if_pos hc]
  ring

private theorem h2c3f_sumSucc (f : ℕ → ℤ) (zl : ℕ → ℕ) (c z : ℕ) (h : zl c ≠ z) :
    ∑ c' ∈ (Finset.range (c+1)).filter (fun c' => zl c' = z), f c' =
      ∑ c' ∈ (Finset.range c).filter (fun c' => zl c' = z), f c' := by
  rw [Finset.range_add_one, Finset.filter_insert, if_neg h]

private theorem h2c3f_sumEmpty (f : ℕ → ℤ) (zl : ℕ → ℕ) (n z : ℕ) (h : ∀ c' < n, zl c' < z) :
    ∑ c' ∈ (Finset.range n).filter (fun c' => zl c' = z), f c' = 0 := by
  apply Finset.sum_eq_zero
  intro c' hc'
  simp only [Finset.mem_filter, Finset.mem_range] at hc'
  have := h c' hc'.1
  omega


/-- (math) The invariant at `0`. -/
theorem h2c3f_init (mem : ℕ → ℤ) (hi stage width slab : ℕ) (zl : ℕ → ℕ) :
    h2c3fMem mem hi stage width slab zl 0 = mem ∧ h2c3fPend mem stage width zl 0 = 0 := by
  refine ⟨funext fun a => ?_, ?_⟩
  · simp [h2c3fMem]
  · simp [h2c3fPend]

/-- (math) The invariant at `width` is the postcondition. -/
theorem h2c3f_final (mem : ℕ → ℤ) (hi stage width slab : ℕ) (zl : ℕ → ℕ) :
    (∀ z < slab, h2c3fMem mem hi stage width slab zl width (hi+z) =
      mem (hi+z)+∑ c ∈ (Finset.range width).filter (fun c => zl c = z), mem (stage+c)) ∧
    (∀ a, (a < hi ∨ hi+slab ≤ a) → h2c3fMem mem hi stage width slab zl width a = mem a) := by
  refine ⟨fun z hz => ?_, fun a ha => ?_⟩
  · simp only [h2c3fMem]
    rw [if_pos (by refine ⟨by omega, by omega, by omega⟩), Nat.add_sub_cancel_left]
  · simp only [h2c3fMem]
    rw [if_neg (by omega)]

/-- (math) Inside a run (`zl (c+1) = zl c`): the run sum grows by `stage+c` and the memory is
unchanged. -/
theorem h2c3f_noFlush {mem : ℕ → ℤ} {hi stage width slab : ℕ} {zl : ℕ → ℕ} {c : ℕ}
    (hc : c+1 < width) (hz : zl (c+1) = zl c) :
    h2c3fPend mem stage width zl (c+1) = h2c3fPend mem stage width zl c+mem (stage+c) ∧
    h2c3fMem mem hi stage width slab zl (c+1) = h2c3fMem mem hi stage width slab zl c := by
  refine ⟨?_, funext fun a => ?_⟩
  · rw [h2c3f_pendSucc (by omega), h2c3fPend, if_pos hc, hz]
  · simp only [h2c3fMem, hz]
    by_cases hA : hi ≤ a ∧ a < hi+slab ∧ ¬ (c+1 < width ∧ zl c = a-hi)
    · have hB : hi ≤ a ∧ a < hi+slab ∧ ¬ (c < width ∧ zl c = a-hi) := by
        refine ⟨hA.1, hA.2.1, fun h => hA.2.2 ⟨hc, h.2⟩⟩
      rw [if_pos hA, if_pos hB, h2c3f_sumSucc _ _ _ _ (fun h => hA.2.2 ⟨hc, h⟩)]
    · have hB : ¬ (hi ≤ a ∧ a < hi+slab ∧ ¬ (c < width ∧ zl c = a-hi)) := by
        rintro ⟨h1, h2, h3⟩
        exact hA ⟨h1, h2, fun h => h3 ⟨by omega, h.2⟩⟩
      rw [if_neg hA, if_neg hB]

/-- (math) At the end of a run (`c+1 = width` or `zl (c+1) ≠ zl c`): the run sum restarts, the
run's slab cell was untouched and gains the run sum. -/
theorem h2c3f_flush {mem : ℕ → ℤ} {hi stage width slab : ℕ} {zl : ℕ → ℕ} {c : ℕ}
    (hc : c < width) (hs : zl c < slab) (hmono : ∀ c c', c ≤ c' → c' < width → zl c ≤ zl c')
    (hend : ¬ (c+1 < width ∧ zl (c+1) = zl c)) :
    h2c3fPend mem stage width zl (c+1) = 0 ∧
    h2c3fMem mem hi stage width slab zl c (hi+zl c) = mem (hi+zl c) ∧
    h2c3fMem mem hi stage width slab zl (c+1) =
      Function.update (h2c3fMem mem hi stage width slab zl c) (hi+zl c)
        (mem (hi+zl c)+(h2c3fPend mem stage width zl c+mem (stage+c))) := by
  -- after the run, every earlier cell is below the next key
  have hlt : c+1 < width → ∀ c' < c+1, zl c' < zl (c+1) := by
    intro h c' hc'
    have h1 := hmono c' c (by omega) hc
    have h2 := hmono c (c+1) (by omega) h
    have h3 : zl (c+1) ≠ zl c := fun e => hend ⟨h, e⟩
    omega
  refine ⟨?_, ?_, funext fun a => ?_⟩
  · unfold h2c3fPend
    split_ifs with h
    · exact h2c3f_sumEmpty _ _ _ _ (hlt h)
    · rfl
  · simp only [h2c3fMem]
    rw [if_neg (by simp; omega)]
  · by_cases ha : a = hi+zl c
    · subst ha
      rw [Function.update_self]
      simp only [h2c3fMem]
      rw [if_pos ⟨by omega, by omega, by rw [Nat.add_sub_cancel_left]; exact hend⟩,
        Nat.add_sub_cancel_left, h2c3f_pendSucc hc]
    · rw [Function.update_of_ne ha]
      simp only [h2c3fMem]
      by_cases hK : c+1 < width ∧ zl (c+1) = a-hi
      · -- `a` is the next run's cell: untouched before and after
        by_cases hA : hi ≤ a ∧ a < hi+slab
        · rw [if_neg (by tauto), if_pos ⟨hA.1, hA.2, fun h => ha (by omega)⟩,
            h2c3f_sumEmpty _ _ _ _ (fun c' hc' => by have := hlt hK.1 c' (by omega); omega)]
          ring
        · rw [if_neg (by tauto), if_neg (by tauto)]
      · by_cases hA : hi ≤ a ∧ a < hi+slab
        · rw [if_pos ⟨hA.1, hA.2, hK⟩, if_pos ⟨hA.1, hA.2, fun h => ha (by omega)⟩,
            h2c3f_sumSucc _ _ _ _ (fun h => ha (by omega))]
        · rw [if_neg (by tauto), if_neg (by tauto)]

/-- (math) The run sum with the current cell is a partial sum of at most `width` cells, and at
the end of a run it is the whole run. -/
theorem h2c3f_runBound {mem : ℕ → ℤ} {stage width B : ℕ} {zl : ℕ → ℕ} {c : ℕ} (hc : c < width)
    (hcell : ∀ c < width, |mem (stage+c)| ≤ (B : ℤ))
    (hmono : ∀ c c', c ≤ c' → c' < width → zl c ≤ zl c') :
    |h2c3fPend mem stage width zl c+mem (stage+c)| ≤ ((width*B : ℕ) : ℤ) ∧
    (¬ (c+1 < width ∧ zl (c+1) = zl c) →
      h2c3fPend mem stage width zl c+mem (stage+c) =
        ∑ c' ∈ (Finset.range width).filter (fun c' => zl c' = zl c), mem (stage+c')) := by
  rw [h2c3f_pendSucc hc]
  refine ⟨?_, fun hend => ?_⟩
  · calc _ ≤ ∑ c' ∈ (Finset.range (c+1)).filter (fun c' => zl c' = zl c), |mem (stage+c')| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ c' ∈ (Finset.range (c+1)).filter (fun c' => zl c' = zl c), (B : ℤ) := by
          apply Finset.sum_le_sum
          intro c' hc'
          simp only [Finset.mem_filter, Finset.mem_range] at hc'
          exact hcell c' (by omega)
      _ = (((Finset.range (c+1)).filter (fun c' => zl c' = zl c)).card : ℤ)*B := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((c+1 : ℕ) : ℤ)*B := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
      _ ≤ _ := by
          push_cast
          have : ((c : ℤ)+1) ≤ width := by exact_mod_cast hc
          nlinarith [show (0 : ℤ) ≤ B by positivity]
  · have hsplit : (Finset.range width).filter (fun c' => zl c' = zl c) =
        (Finset.range (c+1)).filter (fun c' => zl c' = zl c) := by
      ext c'
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h2⟩
        by_contra hc'
        have hc1 : c+1 < width := by omega
        have e1 := hmono (c+1) c' (by omega) h1
        have e2 := hmono c (c+1) (by omega) hc1
        have e3 : zl (c+1) ≠ zl c := fun e => hend ⟨hc1, e⟩
        omega
      · rintro ⟨h1, h2⟩
        exact ⟨by omega, h2⟩
    rw [hsplit]

/-! ## Native part -/

private theorem h2c3f_cast {lim : Limits} {P : Program} {d : ℕ} {s : Stmt} {σ σ' τ : State}
    {t t' : ℕ} {r r' : Set ℤ} (h : OracleNativeInitializedExec lim P d s σ σ' t r r')
    (hσ : σ' = τ) (ht : t = t') : OracleNativeInitializedExec lim P d s σ τ t' r r' :=
  hσ ▸ ht ▸ h

private theorem h2c3f_cast' {lim : Limits} {P : Program} {d : ℕ} {s : Stmt} {σ σ' τ : State}
    {t t' : ℕ} {r r' r'' : Set ℤ} (h : OracleNativeInitializedExec lim P d s σ σ' t r r')
    (hσ : σ' = τ) (ht : t = t') (hr : r' = r'') : OracleNativeInitializedExec lim P d s σ τ t' r r'' :=
  hσ ▸ ht ▸ hr ▸ h


/-- (native, proved) One round of the loop body, from the invariant at `c < width` to the one at
`c+1`, within `60` steps. Reads: the run's staging cell, the table at `c` and `c+1`, the slab cell
`hi+zl c`; writes at most the slab cell `hi+zl c`. -/
theorem h2c3f_step {lim : Limits} {P : Program} {d : ℕ} {mem : ℕ → ℤ} {live : Set ℤ}
    {hi stage width zp slab B : ℕ} {zl : ℕ → ℕ}
    (h : H2C3FOk lim mem live hi stage width zp slab B zl) {c : ℕ} (hc : c < width)
    (r : Set ℤ) (hr : live ⊆ r) :
    ∃ (t : ℕ) (r' : Set ℤ), t ≤ 60 ∧
      OracleNativeInitializedExec lim P d h2c3fBody (h2c3fState mem hi stage width zp slab zl c)
        (h2c3fState mem hi stage width zp slab zl (c+1)) t r r' := by
  obtain ⟨hApart, hTab, hFit, hSpace, hHiL, hStL, hTabL, hzlv, hmono, hcell, hbound, hword⟩ := h
  obtain ⟨hzm, hzc⟩ := hzlv c hc
  obtain ⟨hpx, hrun⟩ := h2c3f_runBound (B := B) hc hcell hmono
  set p := h2c3fPend mem stage width zl c with hp
  set x := mem (stage+c) with hx
  set m0 := h2c3fMem mem hi stage width slab zl c with hm0
  set L0 := h2c3fLoc hi stage width zp c p with hL0
  have hsw : (stage+width : ℤ) ≤ lim.word := by
    have : ((stage+width : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hFit
    push_cast at this; omega
  have hsp : ((stage+width : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hFit
  have mOut : ∀ a, (a < hi ∨ hi+slab ≤ a) → m0 a = mem a := by
    intro a ha; simp only [hm0, h2c3fMem]; rw [if_neg (by omega)]
  have mSt : m0 (stage+c) = x := mOut _ (by omega)
  have mZ : m0 (zp+c) = zl c := by rw [mOut _ (by omega)]; exact hzm
  have l0 : L0 0 = hi := by simp [hL0, h2c3fLoc, frame, Function.update]
  have l1 : L0 1 = stage := by simp [hL0, h2c3fLoc, frame, Function.update]
  have l2 : L0 2 = width := by simp [hL0, h2c3fLoc, frame, Function.update]
  have l3 : L0 3 = zp := by simp [hL0, h2c3fLoc, frame, Function.update]
  have l4 : L0 4 = c := by simp [hL0, h2c3fLoc, frame, Function.update]
  have l5 : L0 5 = p := by simp [hL0, h2c3fLoc, frame, Function.update]
  have rSt : ((stage+c : ℕ) : ℤ) ∈ r := hr (by have := hStL c (by omega) (by omega); push_cast; exact this)
  have rZ : ((zp+c : ℕ) : ℤ) ∈ r := hr (by have := hTabL c (by omega) (by omega); push_cast; exact this)
  have rHi : ((hi+zl c : ℕ) : ℤ) ∈ r := hr (by have := hHiL (zl c) (by omega) (by omega); push_cast; exact this)
  -- the first set
  have hS1 : OracleNativeInitializedExec lim P d (.set 5 (v 5 +' M (v 1 +' v 4))) ⟨L0, m0⟩
      ⟨Function.update L0 5 (p+x), m0⟩ 7 r r := by
    refine h2c3f_cast (OracleNativeInitializedExec.set ?_ ?_) ?_ rfl
    · refine ⟨trivial, ⟨⟨trivial, trivial, ?_⟩, ?_⟩, ?_⟩
      · simp only [Expr.val, Op.eval, l1, l4]; rw [abs_of_nonneg (by omega)]; omega
      · simp only [Expr.val, Op.eval, l1, l4]; constructor <;> push_cast <;> omega
      · simp only [Expr.val, Op.eval, l1, l4, l5]
        rw [show ((stage : ℤ)+c).toNat = stage+c by omega, mSt]
        push_cast at hpx; omega
    · refine ⟨trivial, ⟨trivial, trivial⟩, ?_⟩
      simp only [Expr.val, Op.eval, l1, l4]; push_cast at rSt; exact rSt
    · simp only [Expr.val, Op.eval, l1, l4, l5]
      rw [show ((stage : ℤ)+c).toNat = stage+c by omega, mSt]
  set L1 := Function.update L0 5 (p+x) with hL1
  have k0 : L1 0 = hi := by simp [hL1, Function.update_apply, l0]
  have k1 : L1 1 = stage := by simp [hL1, Function.update_apply, l1]
  have k2 : L1 2 = width := by simp [hL1, Function.update_apply, l2]
  have k3 : L1 3 = zp := by simp [hL1, Function.update_apply, l3]
  have k4 : L1 4 = c := by simp [hL1, Function.update_apply, l4]
  have k5 : L1 5 = p+x := by simp [hL1]
  have hW1 : (1 : ℤ) ≤ lim.word := by omega
  -- the table read at `c`
  have vZ : (M (v 3 +' v 4)).val ⟨L1, m0⟩ = zl c := by
    simp only [Expr.val, Op.eval, k3, k4]
    rw [show ((zp : ℤ)+c).toNat = zp+c by omega, mZ]
  have sZ : (M (v 3 +' v 4)).Safe lim ⟨L1, m0⟩ := by
    refine ⟨⟨trivial, trivial, ?_⟩, ?_⟩
    · simp only [Expr.val, Op.eval, k3, k4]; rw [abs_of_nonneg (by omega)]; omega
    · simp only [Expr.val, Op.eval, k3, k4]; constructor <;> push_cast at hsp ⊢ <;> omega
  have dZ : OracleNativeExpressionReads ⟨L1, m0⟩ r (M (v 3 +' v 4)) := by
    refine ⟨⟨trivial, trivial⟩, ?_⟩
    simp only [Expr.val, Op.eval, k3, k4]; push_cast at rZ; exact rZ
  -- the flush at the end of a run
  have hFl : ¬ (c+1 < width ∧ zl (c+1) = zl c) →
      OracleNativeInitializedExec lim P d h2FoldFlush ⟨L1, m0⟩
        ⟨Function.update L1 5 (h2c3fPend mem stage width zl (c+1)),
          h2c3fMem mem hi stage width slab zl (c+1)⟩ 18 r (insert ((hi+zl c : ℕ) : ℤ) r) := by
    intro hend
    obtain ⟨hP, hMc, hM⟩ := h2c3f_flush (mem := mem) (hi := hi) (stage := stage) (slab := slab)
      hc hzc hmono hend
    have vA : (v 0 +' M (v 3 +' v 4)).val ⟨L1, m0⟩ = ((hi+zl c : ℕ) : ℤ) := by
      simp only [Expr.val, Op.eval] at vZ ⊢; rw [vZ, k0]; push_cast; ring
    have tA : (((hi+zl c : ℕ) : ℤ)).toNat = hi+zl c := by simp
    have hWd := hword (zl c) hzc
    rw [← hrun hend] at hWd
    have vE : (M (v 0 +' M (v 3 +' v 4)) +' v 5).val ⟨L1, m0⟩ = mem (hi+zl c)+(p+x) := by
      simp only [Expr.val, Op.eval] at vA ⊢; rw [vA, tA, k5, hm0, hMc]
    have sA : (v 0 +' M (v 3 +' v 4)).Safe lim ⟨L1, m0⟩ := by
      refine ⟨trivial, sZ, ?_⟩
      rw [← Expr.val, vA]; rw [abs_of_nonneg (by omega)]; push_cast; omega
    have aA : lim.Addr ((v 0 +' M (v 3 +' v 4)).val ⟨L1, m0⟩) := by
      rw [vA]; constructor <;> push_cast <;> omega
    have hSt := OracleNativeInitializedExec.store (P := P) (d := d) (r := r) sA
      (e := M (v 0 +' M (v 3 +' v 4)) +' v 5)
      ⟨⟨sA, aA⟩, trivial, by rw [← Expr.val, vE]; exact hWd⟩ aA ⟨trivial, dZ⟩
      ⟨⟨⟨trivial, dZ⟩, by rw [vA]; exact rHi⟩, trivial⟩
    have hK := OracleNativeInitializedExec.set (lim := lim) (P := P) (d := d)
      (σ := ⟨L1, Function.update m0 (hi+zl c) (mem (hi+zl c)+(p+x))⟩) (x := 5) (e := k 0)
      (r := insert ((hi+zl c : ℕ) : ℤ) r) (by show ((0 : ℕ) : ℤ) ≤ lim.word; omega) trivial
    refine h2c3f_cast (OracleNativeInitializedExec.seq (h2c3f_cast' hSt ?_ rfl (by rw [vA])) hK) ?_ ?_
    · rw [vA, vE, tA]
    · simp only [Expr.val, hP, Nat.cast_zero]; rw [hM]
    · simp [Expr.cost]
  -- the branch
  have hIte : ∃ t r', t ≤ 36 ∧ OracleNativeInitializedExec lim P d
      (.ite (v 4 +' k 1 <' v 2) (.ite (M (v 3 +' v 4 +' k 1) =' M (v 3 +' v 4)) .skip h2FoldFlush)
        h2FoldFlush) ⟨L1, m0⟩
      ⟨Function.update L1 5 (h2c3fPend mem stage width zl (c+1)),
        h2c3fMem mem hi stage width slab zl (c+1)⟩ t r r' := by
    have sC : (v 4 +' k 1 <' v 2).Safe lim ⟨L1, m0⟩ := by
      refine ⟨⟨trivial, by show ((1 : ℕ) : ℤ) ≤ lim.word; exact_mod_cast hW1, ?_⟩, trivial⟩
      simp only [Expr.val, Op.eval, k4]; rw [abs_of_nonneg (by omega)]; omega
    have dC : OracleNativeConditionReads ⟨L1, m0⟩ r (v 4 +' k 1 <' v 2) :=
      ⟨⟨trivial, trivial⟩, trivial⟩
    by_cases hlt : c+1 < width
    · have hC : (v 4 +' k 1 <' v 2).Holds ⟨L1, m0⟩ := by
        simp only [Cond.Holds, Expr.val, Op.eval, k4, k2]; push_cast; omega
      have vZ1 : (M (v 3 +' v 4 +' k 1)).val ⟨L1, m0⟩ = zl (c+1) := by
        simp only [Expr.val, Op.eval, k3, k4]
        rw [show ((zp : ℤ)+c+((1 : ℕ) : ℤ)).toNat = zp+(c+1) by push_cast; omega,
          mOut _ (by omega)]
        exact (hzlv (c+1) hlt).1
      have sE : (M (v 3 +' v 4 +' k 1) =' M (v 3 +' v 4)).Safe lim ⟨L1, m0⟩ := by
        refine ⟨⟨⟨⟨trivial, trivial, ?_⟩, by show ((1 : ℕ) : ℤ) ≤ lim.word; exact_mod_cast hW1, ?_⟩,
          ?_⟩, sZ⟩
        · simp only [Expr.val, Op.eval, k3, k4]; rw [abs_of_nonneg (by omega)]; omega
        · simp only [Expr.val, Op.eval, k3, k4]; rw [abs_of_nonneg (by push_cast; omega)]
          push_cast; omega
        · simp only [Expr.val, Op.eval, k3, k4]; constructor <;> push_cast at hsp ⊢ <;> omega
      have rZ1 : ((zp+(c+1) : ℕ) : ℤ) ∈ r :=
        hr (by have := hTabL (c+1) (by omega) (by push_cast; omega); push_cast at this ⊢; exact this)
      have dE : OracleNativeConditionReads ⟨L1, m0⟩ r (M (v 3 +' v 4 +' k 1) =' M (v 3 +' v 4)) := by
        refine ⟨⟨⟨⟨trivial, trivial⟩, trivial⟩, ?_⟩, dZ⟩
        simp only [Expr.val, Op.eval, k3, k4]; push_cast at rZ1; rw [← add_assoc] at rZ1; exact rZ1
      by_cases hz : zl (c+1) = zl c
      · obtain ⟨hP, hM⟩ := h2c3f_noFlush (mem := mem) (hi := hi) (stage := stage) (slab := slab)
          hlt hz
        refine ⟨_, r, ?_, OracleNativeInitializedExec.iteTrue sC hC dC
          (OracleNativeInitializedExec.iteTrue sE ?_ dE (h2c3f_cast OracleNativeInitializedExec.skip ?_ rfl))⟩
        · simp [Cond.cost, Expr.cost]
        · simp only [Cond.Holds]; rw [vZ1, vZ, hz]
        · rw [hP, hM, hL1, Function.update_idem]
      · refine ⟨_, _, ?_, OracleNativeInitializedExec.iteTrue sC hC dC
          (OracleNativeInitializedExec.iteFalse sE ?_ dE (hFl (fun h => hz h.2)))⟩
        · simp [Cond.cost, Expr.cost]
        · simp only [Cond.Holds]; rw [vZ1, vZ]; exact_mod_cast hz
    · have hC : ¬ (v 4 +' k 1 <' v 2).Holds ⟨L1, m0⟩ := by
        simp only [Cond.Holds, Expr.val, Op.eval, k4, k2]; push_cast; omega
      exact ⟨_, _, by simp [Cond.cost, Expr.cost],
        OracleNativeInitializedExec.iteFalse sC hC dC (hFl (fun h => hlt h.1))⟩
  obtain ⟨t2, r2, ht2, hE2⟩ := hIte
  set P' := h2c3fPend mem stage width zl (c+1)
  have hS4 := OracleNativeInitializedExec.set (lim := lim) (P := P) (d := d)
    (σ := ⟨Function.update L1 5 P', h2c3fMem mem hi stage width slab zl (c+1)⟩) (x := 4)
    (e := v 4 +' k 1) (r := r2)
    ⟨trivial, by show ((1 : ℕ) : ℤ) ≤ lim.word; exact_mod_cast hW1, by
      simp only [Expr.val, Op.eval, Function.update_apply, k4]; simp
      rw [abs_of_nonneg (by omega)]; omega⟩ ⟨trivial, trivial⟩
  refine ⟨7+(t2+4), r2, by omega, ?_⟩
  refine OracleNativeInitializedExec.seq hS1 (OracleNativeInitializedExec.seq hE2
    (h2c3f_cast hS4 ?_ (by simp [Expr.cost])))
  simp only [h2c3fState, State.mk.injEq, and_true]
  funext i
  simp only [Expr.val, Op.eval, Function.update_apply, k4, hL1, hL0, h2c3fLoc]
  split_ifs <;> first | rfl | (subst_vars; simp_all) | omega

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / C3f: the fold loop from its parts
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem h2c3f_loop {lim : Limits} {P : Program} {d : ℕ} {mem : ℕ → ℤ} {live : Set ℤ}
    {hi stage width zp slab B : ℕ} {zl : ℕ → ℕ}
    (h : H2C3FOk lim mem live hi stage width zp slab B zl) :
    ∀ n c : ℕ, c+n = width → ∀ r : Set ℤ, live ⊆ r →
      ∃ (t : ℕ) (r' : Set ℤ), t ≤ 64*n+4 ∧
        OracleNativeInitializedExec lim P d (.while (v 4 <' v 2) h2c3fBody)
          (h2c3fState mem hi stage width zp slab zl c)
          (h2c3fState mem hi stage width zp slab zl width) t r r' := by
  intro n
  induction n with
  | zero =>
    intro c hc r _
    have hcw : c = width := by omega
    subst hcw
    refine ⟨_,r,le_refl _,?_⟩
    have h0 := OracleNativeInitializedExec.whileFalse (lim := lim) (P := P) (d := d)
      (σ := h2c3fState mem hi stage c zp slab zl c) (c := v 4 <' v 2) (s := h2c3fBody) (r := r)
      (by simp [Cond.Safe,Expr.Safe])
      (by simp [Cond.Holds,Expr.val,h2c3fState,h2c3fLoc,frame,Function.update])
      (by simp [OracleNativeConditionReads,OracleNativeExpressionReads])
    simpa [Cond.cost,Expr.cost] using h0
  | succ n ih =>
    intro c hc r hr
    have hcw : c < width := by omega
    obtain ⟨t₁,r₁,ht₁,hE₁⟩ := h2c3f_step (P := P) (d := d) h hcw r hr
    obtain ⟨t₂,r₂,ht₂,hE₂⟩ := ih (c+1) (by omega) r₁ (hr.trans hE₁.keeps)
    have hS : (v 4 <' v 2).Safe lim (h2c3fState mem hi stage width zp slab zl c) := by
      simp [Cond.Safe,Expr.Safe]
    have hH : (v 4 <' v 2).Holds (h2c3fState mem hi stage width zp slab zl c) := by
      simp [Cond.Holds,Expr.val,h2c3fState,h2c3fLoc,frame,Function.update]
      exact_mod_cast hcw
    have hW := OracleNativeInitializedExec.whileTrue hS hH
      (by simp [OracleNativeConditionReads,OracleNativeExpressionReads]) hE₁ hE₂
    refine ⟨_,r₂,?_,hW⟩
    simp only [Cond.cost,Expr.cost]
    omega

/-- (composition) The fold loop from its parts. -/
theorem frontierH2_C3_fold_of_parts : stub_pi% @frontierH2_C3_fold.stmt := by
  intro lim P d mem live hi stage width zp slab B zl hApart hTab hFit hSpace hHiLive hStageLive
    hTabLive hZl hMono hCell hB hWord
  have h : H2C3FOk lim mem live hi stage width zp slab B zl :=
    ⟨hApart,hTab,hFit,hSpace,hHiLive,hStageLive,hTabLive,hZl,hMono,hCell,hB,hWord⟩
  have hw0 : (0 : ℤ) ≤ lim.word := by
    have : (0 : ℤ) ≤ lim.space := by positivity
    omega
  obtain ⟨hInitM,hInitP⟩ := h2c3f_init mem hi stage width slab zl
  obtain ⟨hFinIn,hFinOut⟩ := h2c3f_final mem hi stage width slab zl
  let σ₀ : State := ⟨frame [(hi : ℤ),stage,width,zp],mem⟩
  have hs0 : ∀ σ : State, (Expr.const 0).Safe lim σ := fun σ => by
    show ((0 : ℕ) : ℤ) ≤ lim.word
    simpa using hw0
  have hE1 := OracleNativeInitializedExec.set (lim := lim) (P := P) (d := d) (x := 4)
    (σ := σ₀) (e := Expr.const 0) (r := live) (hs0 _) trivial
  have hE2 := OracleNativeInitializedExec.set (lim := lim) (P := P) (d := d) (x := 5)
    (σ := { σ₀ with loc := Function.update σ₀.loc 4 ((Expr.const 0).val σ₀) })
    (e := Expr.const 0) (r := live) (hs0 _) trivial
  have hEq : ({ ({ σ₀ with loc := Function.update σ₀.loc 4 ((Expr.const 0).val σ₀) } : State) with
      loc := Function.update (Function.update σ₀.loc 4 ((Expr.const 0).val σ₀)) 5
        ((Expr.const 0).val ({ σ₀ with loc := Function.update σ₀.loc 4 ((Expr.const 0).val σ₀) } : State)) } : State) =
      h2c3fState mem hi stage width zp slab zl 0 := by
    simp only [h2c3fState,h2c3fLoc,hInitM,hInitP,Expr.val]
    rfl
  rw [hEq] at hE2
  obtain ⟨tL,rL,htL,hL⟩ := h2c3f_loop (P := P) (d := d) h width 0 (by omega) live le_rfl
  have hE4 := OracleNativeInitializedExec.set (lim := lim) (P := P) (d := d) (x := 0)
    (σ := h2c3fState mem hi stage width zp slab zl width) (e := Expr.const 0) (r := rL) (hs0 _) trivial
  have hExec := OracleNativeInitializedExec.seq hE1 (OracleNativeInitializedExec.seq hE2
    (OracleNativeInitializedExec.seq hL hE4))
  rw [← h2FoldBody_eq] at hExec
  refine ⟨_,_,rL,?_,hExec,?_,?_⟩
  · simp only [h2FoldTime,Expr.cost]
    omega
  · intro z hz
    exact hFinIn z hz
  · intro z hz
    exact hFinOut z hz

theorem frontierH2_C3_fold_done : stub_pi% @frontierH2_C3_fold.stmt := frontierH2_C3_fold_of_parts

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs` tiles: the cells and words of one placed job

A job `J` whose fields are those of the raw layout (`h2q3ctuOk`: ids `P`, scatter descriptor
`P+c`, division table `P+c+6`, arena at `P+c+6+bits`, requests `Rq`, results `Rq+c`, offsets bank
`bank`, tile `0`, scatter base `stage`, requests the compact cells `cell i`). Every read, prepared,
descriptor, data and job cell is in the descriptor row, in `[P, P+c+6)`, a bank cell
`bank+cell i`, the batch arrays or the arena; the descriptor and spec words are signed.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem h2q3ctu_chain (p : SelectorTileArena) :
    p.start ≤ p.leftCoef ∧ p.leftCoef ≤ p.rightCoef ∧ p.rightCoef ≤ p.outCoef ∧
    p.outCoef ≤ p.metadata.start ∧ p.metadata.start ≤ p.leftInput ∧
    p.leftInput ≤ p.rightInput ∧ p.rightInput ≤ p.leftWork ∧ p.leftWork ≤ p.rightWork ∧
    p.rightWork ≤ p.products ∧ p.products ≤ p.outputWork ∧ p.outputWork ≤ p.power ∧
    p.power ≤ p.space ∧ p.space ≤ p.offset ∧ p.offset ≤ p.stack ∧ p.stack ≤ p.records ∧
    p.records ≤ p.endAddress := by
  simp only [SelectorTileArena.leftCoef,SelectorTileArena.rightCoef,SelectorTileArena.outCoef,
    SelectorTileArena.metadata,SelectorTileArena.leftInput,SelectorTileMetadataLayout.limit,
    SelectorTileArena.rightInput,SelectorTileArena.leftWork,SelectorTileArena.rightWork,
    SelectorTileArena.products,SelectorTileArena.outputWork,SelectorTileArena.power,
    SelectorTileArena.space,SelectorTileArena.offset,SelectorTileArena.stack,
    SelectorTileArena.records,SelectorTileArena.endAddress]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega

theorem h2q3ctu_traceOffset_le (a b n : ℕ) : selectorTraceOffset a b n ≤ selectorTraceSpace a b n := by
  cases n with
  | zero => simp [selectorTraceOffset]
  | succ n => simp only [selectorTraceOffset,selectorTraceSpace]; omega

set_option maxHeartbeats 2000000 in
/-- Every packed metadata word lies in `[-end, end]` (as `l2et_meta_bound`). -/
theorem h2q3ctu_meta_bound {w : ℕ} (p : SelectorTileArena) (h : p.Fits w) :
    ∀ z ∈ p.packedMetadata h, -(p.endAddress : ℤ) ≤ z ∧ z ≤ p.endAddress := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩ := h2q3ctu_chain p
  have eL : (p.leftPhase h).outputStart ≤ p.rightWork := by
    change p.leftWork+selectorTraceOffset p.rank p.leftWidth p.depth ≤
      p.leftWork+selectorTraceSpace p.rank p.leftWidth p.depth
    have := h2q3ctu_traceOffset_le p.rank p.leftWidth p.depth; omega
  have eR : (p.rightPhase h).outputStart ≤ p.products := by
    change p.rightWork+selectorTraceOffset p.rank p.rightWidth p.depth ≤
      p.rightWork+selectorTraceSpace p.rank p.rightWidth p.depth
    have := h2q3ctu_traceOffset_le p.rank p.rightWidth p.depth; omega
  have hPow : p.products+p.rank^p.depth = p.outputWork := rfl
  have hWid : p.leftWidth+p.rightWidth+p.outWidth+p.rank ≤ p.endAddress := by
    unfold SelectorTileArena.endAddress; omega
  have hDep : p.depth ≤ p.space := by unfold SelectorTileArena.space; omega
  have hRec : p.stack+6 ≤ p.records := by unfold SelectorTileArena.records; omega
  have hZ : p.zero = p.start := rfl
  have hT : p.temp = p.start+1 := rfl
  have hLC : p.leftCoef = p.start+2 := rfl
  have hMS : p.leftInput = p.metadata.start+51 := rfl
  have cL : (p.leftConfig h).temp = (p.temp : ℤ) ∧ (p.leftConfig h).depth = p.depth ∧
      (p.leftConfig h).stack = (p.stack : ℤ) ∧ (p.leftConfig h).space = (p.space : ℤ) ∧
      (p.leftConfig h).offset = (p.offset : ℤ) ∧ (p.leftConfig h).coefficient = (p.leftCoef : ℤ) ∧
      (p.leftConfig h).zero = (p.zero : ℤ) ∧ (p.leftConfig h).power = (p.power : ℤ) ∧
      (p.leftConfig h).records = (p.records : ℤ) :=
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have cR : (p.rightConfig h).temp = (p.temp : ℤ) ∧ (p.rightConfig h).depth = p.depth ∧
      (p.rightConfig h).stack = (p.stack : ℤ) ∧ (p.rightConfig h).space = (p.space : ℤ) ∧
      (p.rightConfig h).offset = (p.offset : ℤ) ∧ (p.rightConfig h).coefficient = (p.rightCoef : ℤ) ∧
      (p.rightConfig h).zero = (p.zero : ℤ) ∧ (p.rightConfig h).power = (p.power : ℤ) ∧
      (p.rightConfig h).records = (p.records : ℤ) :=
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have cO : (p.outputConfig h).temp = (p.temp : ℤ) ∧ (p.outputConfig h).depth = p.depth ∧
      (p.outputConfig h).stack = (p.stack : ℤ) ∧ (p.outputConfig h).space = (p.space : ℤ) ∧
      (p.outputConfig h).offset = (p.offset : ℤ) ∧ (p.outputConfig h).coefficient = (p.outCoef : ℤ) ∧
      (p.outputConfig h).zero = (p.zero : ℤ) ∧ (p.outputConfig h).power = (p.power : ℤ) ∧
      (p.outputConfig h).records = (p.records : ℤ) :=
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have hJ : (p.rank : ℤ)^p.depth ≤ p.endAddress := by exact_mod_cast (show p.rank^p.depth ≤ p.endAddress by omega)
  have hJ0 : (0 : ℤ) ≤ (p.rank : ℤ)^p.depth := by positivity
  obtain ⟨l1,l2,l3,l4,l5,l6,l7,l8,l9⟩ := cL
  obtain ⟨r1,r2,r3,r4,r5,r6,r7,r8,r9⟩ := cR
  obtain ⟨o1,o2,o3,o4,o5,o6,o7,o8,o9⟩ := cO
  simp only [SelectorTileArena.packedMetadata,SelectorTileArena.leftHeader,SelectorTileArena.rightHeader,
    SelectorTileArena.productsHeader,SelectorTileArena.outputHeader,
    SelectorGeneratorConfig.descriptorWithPointer,SelectorGeneratorConfig.descriptor,
    selectorProductDescriptorWords,List.forall_mem_append,List.forall_mem_cons,
    l1,l2,l3,l4,l5,l6,l7,l8,l9,r1,r2,r3,r4,r5,r6,r7,r8,r9,o1,o2,o3,o4,o5,o6,o7,o8,o9,
    SelectorTileMetadataLayout.leftPointer,SelectorTileMetadataLayout.rightPointer,
    SelectorTileMetadataLayout.outputPointer,and_true]
  repeat' apply And.intro
  all_goals (try rw [o1]); all_goals (try rw [o2]); all_goals (try rw [o3]); all_goals (try rw [o4])
  all_goals (try rw [o5]); all_goals (try rw [o6]); all_goals (try rw [o7]); all_goals (try rw [o8])
  all_goals (try rw [o9]); all_goals (try rw [r6]); all_goals (try rw [l6])
  all_goals (try intro x hx; simp at hx)
  all_goals push_cast
  all_goals omega

/-- The shape scalars of a fitting arena are below its end. -/
theorem h2q3ctu_shape_le {w : ℕ} (p : SelectorTileArena) (h : p.Fits w) :
    p.depth ≤ p.endAddress ∧ p.rows ≤ p.endAddress ∧ p.inner ≤ p.endAddress ∧
      p.cols ≤ p.endAddress ∧ p.rank ≤ p.endAddress ∧ p.start ≤ p.endAddress := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩ := h2q3ctu_chain p
  have hWid : p.leftWidth+p.rightWidth+p.outWidth+p.rank ≤ p.endAddress := by
    unfold SelectorTileArena.endAddress; omega
  have hDep : p.depth ≤ p.space := by unfold SelectorTileArena.space; omega
  have e1 : p.rows ≤ p.leftWidth := Nat.le_mul_of_pos_right _ h.inner
  have e2 : p.inner ≤ p.rightWidth := Nat.le_mul_of_pos_right _ h.cols
  have e3 : p.cols ≤ p.rightWidth := Nat.le_mul_of_pos_left _ h.inner
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩

/-- The fields of a job placed by the raw layout. -/
structure h2q3ctuOk {w : ℕ} (J : SelectorTileScheduledJob w) (P c bits Rq bank stage : ℕ)
    (cell : ℕ → ℕ) : Prop where
  st : J.p.start = P+c+6+bits
  tab : J.d.table = ((P+c+6 : ℕ) : ℤ)
  bits : J.d.bits = bits
  req : J.b.requests = (Rq : ℤ)
  res : J.b.results = ((Rq+c : ℕ) : ℤ)
  cnt : J.b.count = c
  ids : J.ids = (P : ℤ)
  ofs : J.offsets = (bank : ℤ)
  tile : J.tile = 0
  desc : J.scatter.desc = ((P+c : ℕ) : ℤ)
  sbase : J.scatter.base = (stage : ℤ)
  rq : ∀ i < c, J.request i = (cell i : ℤ)

section Cells

variable {w : ℕ} {J : SelectorTileScheduledJob w} {P c bits Rq bank stage : ℕ} {cell : ℕ → ℕ}

theorem h2q3ctu_rowWords_length : J.rowWords.length = 11 := by
  simp [SelectorTileScheduledJob.rowWords]

theorem h2q3ctu_scatterWords_length : J.scatterWords.length = 6 := by
  simp [SelectorTileScheduledJob.scatterWords]

/-- The gather source of a row is in the output trace of the arena. -/
theorem h2q3ctu_source (i : ℕ) (hi : i < J.b.count) :
    J.p.outputWork ≤ J.b.source i ∧ J.b.source i < J.p.endAddress := by
  have hs := J.source i hi
  have hm := selectorTraceAddress_mem (J.p.rows*J.p.cols) J.p.rank J.p.depth J.p.outputWork
    (finFunctionFinEquiv (fun s => finProdFinEquiv (J.rows i s,J.cols i s)))
  have hE : J.p.outputWork+selectorTraceSpace (J.p.rows*J.p.cols) J.p.rank J.p.depth ≤
      J.p.endAddress := by
    obtain ⟨-,-,-,-,-,-,-,-,-,-,h10,h11,h12,h13,h14,h15⟩ := h2q3ctu_chain J.p
    have : J.p.power = J.p.outputWork+selectorTraceSpace (J.p.rows*J.p.cols) J.p.rank J.p.depth := rfl
    omega
  rw [hs]
  exact ⟨by exact_mod_cast hm.1,by exact_mod_cast (show _ < J.p.endAddress by omega)⟩

theorem h2q3ctu_offset (H : h2q3ctuOk J P c bits Rq bank stage cell) (i : ℕ) (hi : i < c) :
    J.offset i = J.b.source i := by
  have := J.gatherSource i (by rw [H.cnt]; exact hi)
  rw [this, H.tile, zero_add]

/-- Read cells of the placed job. -/
theorem h2q3ctu_readCell (H : h2q3ctuOk J P c bits Rq bank stage cell) (row z : ℤ)
    (hz : J.ReadCell row z) :
    (row ≤ z ∧ z < row+11) ∨ ((P : ℤ) ≤ z ∧ z < (P : ℤ)+c+6) ∨
      (∃ i < c, z = (bank : ℤ)+(cell i : ℤ)) ∨ ((J.p.start : ℤ) ≤ z ∧ z < J.p.leftWork) := by
  obtain ⟨hMeta,hL,hR,hO,hIL,hIR⟩ := J.p.prepared_input_ranges J.h
  have hA (x : ℕ) (hx : J.p.start ≤ x ∧ x < J.p.leftWork) :
      (J.p.start : ℤ) ≤ (x : ℤ) ∧ (x : ℤ) < (J.p.leftWork : ℤ) :=
    ⟨by exact_mod_cast hx.1,by exact_mod_cast hx.2⟩
  cases hz with
  | descriptor i =>
    have hi : i.val < 11 := i.isLt.trans_le h2q3ctu_rowWords_length.le
    left; omega
  | metadata i => right; right; right; have := hA _ (hMeta i); push_cast at this ⊢; exact this
  | coefL i j => right; right; right; have := hA _ (hL i j); push_cast at this ⊢; exact this
  | coefR i j => right; right; right; have := hA _ (hR i j); push_cast at this ⊢; exact this
  | coefO i j => right; right; right; have := hA _ (hO i j); push_cast at this ⊢; exact this
  | inputL x hx => right; right; right; exact hA x (hIL x hx)
  | inputR x hx => right; right; right; exact hA x (hIR x hx)
  | ids j hj =>
    rw [H.cnt] at hj
    right; left; rw [H.ids]; omega
  | offsets j hj =>
    rw [H.cnt] at hj
    right; right; left; exact ⟨j,hj,by rw [H.ofs,H.rq j hj]⟩
  | scatter k =>
    have := k.isLt
    right; left; rw [H.desc]; push_cast; omega

/-- Prepared cells of the placed job. -/
theorem h2q3ctu_prepCell (H : h2q3ctuOk J P c bits Rq bank stage cell) (row z : ℕ)
    (hz : z ∈ h2PreparedCells J row) :
    (row ≤ z ∧ z < row+11) ∨ (P ≤ z ∧ z < P+c+6) ∨ (∃ i < c, z = bank+cell i) ∨
      (J.p.start ≤ z ∧ z < J.p.leftWork) := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,-⟩ := h2q3ctu_chain J.p
  have hML := J.p.packedMetadata_length J.h
  have hCE := J.p.coefficientWords_end J.F
  have hMS : J.p.leftInput = J.p.metadata.start+51 := rfl
  have hRI : J.p.rightInput = J.p.leftInput+J.p.leftWidth^J.p.depth := rfl
  have hLW : J.p.leftWork = J.p.rightInput+J.p.rightWidth^J.p.depth := rfl
  have hdesc : J.scatter.desc.toNat = P+c := by rw [H.desc]; simp
  simp only [h2PreparedCells,Set.mem_union,Set.mem_ofPred_eq,hML,h2q3ctu_rowWords_length,hdesc,
    h2q3ctu_scatterWords_length] at hz
  rcases hz with ((((((hz|hz)|hz)|hz)|hz)|hz)|hz)
  · left; omega
  · right; right; right; omega
  · right; right; right; omega
  · right; left; omega
  · right; right; right; omega
  · right; right; right; omega
  · obtain ⟨j,hj,hj'|hj'⟩ := hz
    · rw [H.cnt] at hj; rw [H.ids] at hj'
      right; left; omega
    · rw [H.cnt] at hj; rw [H.ofs,H.rq j hj] at hj'
      right; right; left; exact ⟨j,hj,by omega⟩

/-- Descriptor cells of the placed job. -/
theorem h2q3ctu_descCell (H : h2q3ctuOk J P c bits Rq bank stage cell) (row z : ℕ)
    (hz : z ∈ h2QDescCells J row) :
    (row ≤ z ∧ z < row+11) ∨ (P+c ≤ z ∧ z < P+c+6) ∨ (J.p.start ≤ z ∧ z < J.p.leftInput) := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,-⟩ := h2q3ctu_chain J.p
  have hML := J.p.packedMetadata_length J.h
  have hCE := J.p.coefficientWords_end J.F
  have hMS : J.p.leftInput = J.p.metadata.start+51 := rfl
  have hdesc : J.scatter.desc.toNat = P+c := by rw [H.desc]; simp
  simp only [h2QDescCells,Set.mem_union,Set.mem_ofPred_eq,hML,h2q3ctu_rowWords_length,hdesc,
    h2q3ctu_scatterWords_length] at hz
  rcases hz with (((hz|hz)|hz)|hz)
  · left; omega
  · right; right; omega
  · right; right; omega
  · right; left; omega

/-- Data cells of the placed job. -/
theorem h2q3ctu_dataCell (H : h2q3ctuOk J P c bits Rq bank stage cell) (z : ℕ)
    (hz : z ∈ h2QDataCells J) :
    (J.p.leftInput ≤ z ∧ z < J.p.leftWork) ∨ (P ≤ z ∧ z < P+c) ∨ (∃ i < c, z = bank+cell i) := by
  have hRI : J.p.rightInput = J.p.leftInput+J.p.leftWidth^J.p.depth := rfl
  have hLW : J.p.leftWork = J.p.rightInput+J.p.rightWidth^J.p.depth := rfl
  simp only [h2QDataCells,Set.mem_union,Set.mem_ofPred_eq] at hz
  rcases hz with ((hz|hz)|hz)
  · left; omega
  · left; omega
  · obtain ⟨j,hj,hj'|hj'⟩ := hz
    · rw [H.cnt] at hj; rw [H.ids] at hj'
      right; left; omega
    · rw [H.cnt] at hj; rw [H.ofs,H.rq j hj] at hj'
      right; right; exact ⟨j,hj,by omega⟩

/-- The job cells (`h2JobCells` clause) of the placed job. -/
theorem h2q3ctu_jobCell (H : h2q3ctuOk J P c bits Rq bank stage cell) (row z : ℤ)
    (hz : J.ReadCell row z ∨ ((J.p.start : ℤ) ≤ z ∧ z ≤ J.p.endAddress) ∨
      (J.b.state ≤ z ∧ 128 ≤ z ∧ z < J.b.results+J.b.count) ∨
      (J.d.table ≤ z ∧ z < J.d.table+J.d.bits) ∨ (∃ i < J.b.count, z = J.b.source i)) :
    (row ≤ z ∧ z < row+11) ∨ ((128 : ℤ) ≤ z ∧ z < (Rq : ℤ)+2*c) ∨
      (∃ i < c, z = (bank : ℤ)+(cell i : ℤ)) ∨ ((P : ℤ) ≤ z ∧ z ≤ (J.p.endAddress : ℤ)) := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩ := h2q3ctu_chain J.p
  have hst := H.st
  have r5 : (J.p.leftWork : ℤ) ≤ J.p.endAddress := by exact_mod_cast (show J.p.leftWork ≤ J.p.endAddress by omega)
  have r0 : (J.p.start : ℤ) ≤ J.p.endAddress := by exact_mod_cast (show J.p.start ≤ J.p.endAddress by omega)
  have hs' : (J.p.start : ℤ) = (P : ℤ)+c+6+bits := by rw [hst]; push_cast; ring
  rcases hz with hz|hz|hz|hz|hz
  · rcases h2q3ctu_readCell H row z hz with hz|hz|hz|hz
    · left; exact hz
    · right; right; right; omega
    · right; right; left; exact hz
    · right; right; right; omega
  · right; right; right; omega
  · right; left
    rw [J.state,H.res,H.cnt] at hz
    push_cast at hz; omega
  · right; right; right
    rw [H.tab,H.bits] at hz
    push_cast at hz; omega
  · right; right; right
    obtain ⟨i,hi,rfl⟩ := hz
    obtain ⟨s1,s2⟩ := h2q3ctu_source i hi
    have : (J.p.outputWork : ℤ) ≥ J.p.start := by exact_mod_cast (show J.p.start ≤ J.p.outputWork by omega)
    omega

/-- A cell outside the job's batch arrays, below its division table and from `55` on is a caller
cell of the job. -/
theorem h2q3ctu_caller (H : h2q3ctuOk J P c bits Rq bank stage cell) (h128 : 128 ≤ Rq)
    (hRs : Rq+2*c ≤ stage) (hsP : stage ≤ P) (z : ℤ)
    (hz : z = 64 ∨ (77 ≤ z ∧ z < 128) ∨ ((stage : ℤ) ≤ z ∧ z < ((P+c+6 : ℕ) : ℤ))) :
    J.b.RuntimeCallerCell J.p.start z := by
  have hst : (J.p.start : ℤ) = ((P+c+6 : ℕ) : ℤ)+bits := by rw [H.st]; push_cast; ring
  have hS : (128 : ℤ) ≤ (Rq : ℤ) := by exact_mod_cast h128
  have hS2 : (Rq : ℤ)+2*c ≤ (stage : ℤ) := by exact_mod_cast hRs
  have hS3 : (stage : ℤ) ≤ (P : ℤ) := by exact_mod_cast hsP
  have hb0 : (0 : ℤ) ≤ (bits : ℤ) := by positivity
  refine ⟨by omega,by omega,⟨by omega,?_⟩,by omega,?_,?_⟩
  · rw [H.tab]; left; omega
  · rw [H.req,H.cnt]; omega
  · rw [H.res,H.cnt]; push_cast; omega

/-- The descriptor words of the placed job are signed. -/
theorem h2q3ctu_descWords (H : h2q3ctuOk J P c bits Rq bank stage cell)
    (hDiv : (J.d.divisor : ℤ) < (2 : ℤ)^(w-1))
    (hR : Rq+2*c ≤ stage) (hS : stage ≤ bank) (hBk : bank ≤ P) (hCoef : ∀ z ∈ J.p.coefficientWords J.F, h2QSigned w z) :
    ∀ z ∈ h2QDescWords J, h2QSigned w z := by
  have hE : (J.p.endAddress : ℤ) < (2 : ℤ)^(w-1) := J.h.top
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩ := h2q3ctu_chain J.p
  have hms : (J.p.metadata.start : ℤ) ≤ J.p.endAddress := by
    exact_mod_cast (show J.p.metadata.start ≤ J.p.endAddress by omega)
  have hst := H.st
  have hP0 : (0 : ℤ) < (2 : ℤ)^(w-1) := by positivity
  have hEP : ((P : ℕ) : ℤ)+c+6+bits ≤ J.p.endAddress := by
    have := (h2q3ctu_shape_le J.p J.h).2.2.2.2.2
    rw [hst] at this; exact_mod_cast this
  have hDp : (0 : ℤ) < J.d.divisor := by exact_mod_cast J.d.divisorPos
  intro z hz
  simp only [h2QDescWords,List.mem_append] at hz
  rcases hz with ((hz|hz)|hz)|hz
  · simp only [SelectorTileScheduledJob.rowWords,selectorTileBatchRowWords,List.mem_cons,
      List.not_mem_nil,or_false,H.ids,H.ofs,H.tile,H.req,H.res,H.cnt,H.bits,H.tab,H.desc] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      refine ⟨?_,?_⟩ <;> push_cast <;> omega
  · have := h2q3ctu_meta_bound J.p J.h z hz
    exact ⟨by omega,by omega⟩
  · exact hCoef z hz
  · simp only [SelectorTileScheduledJob.scatterWords,List.mem_cons,List.not_mem_nil,or_false,
      H.ids,H.res,H.cnt,H.sbase] at hz
    have hsP : (stage : ℤ) ≤ P := by exact_mod_cast (show stage ≤ P by omega)
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl <;> refine ⟨?_,?_⟩ <;> push_cast <;> omega

end Cells

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `rows`, stage A: the program and its run

Frame `[b, r, fr]`, `r` the owner record `[fr_r, rd, ng, grp, rOff, aOff]`.
```
v3 := M(r+1)  (rd) ; v4 := M(v3+1) (ra) ; v5 := M(v3+2) (dsc) ; v6 := M(v4+1) (ctx)
v7 := M(v6+10)-M(v6+9)  (reqs) ; v8 := M(v5) (sites) ; v9 := M(v5+7) (qwTab)
v10 := fr+3 (perm) ; v11 := v10+2·v7 (cnt) ; v12 := v11+6
M(fr) := v12 ; M(fr+1) := r ; M(fr+2) := v10
radix(v7, v9, v8, v11, 5, v10, 0, 0, v8)      -- sorts the requests by their letter vectors
v0 := fr
```
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

def h2q3crOrderBody (pR : ℕ) : Stmt :=
  .set 3 (M (v 1 +' k 1)) ;; .set 4 (M (v 3 +' k 1)) ;; .set 5 (M (v 3 +' k 2)) ;;
  .set 6 (M (v 4 +' k 1)) ;; .set 7 (M (v 6 +' k 10) -' M (v 6 +' k 9)) ;;
  .set 8 (M (v 5)) ;; .set 9 (M (v 5 +' k 7)) ;; .set 10 (v 2 +' k 3) ;;
  .set 11 (v 10 +' k 2 *' v 7) ;; .set 12 (v 11 +' k 6) ;;
  .store (v 2) (v 12) ;; .store (v 2 +' k 1) (v 1) ;; .store (v 2 +' k 2) (v 10) ;;
  .call pR [v 7, v 9, v 8, v 11, k 5, v 10, k 0, k 0, v 8] 13 ;;
  .set 0 (v 2)

/-- The library `[body, radix, countSort, copy]`. -/
def h2q3crOrderLib (base : ℕ) : Program :=
  [h2q3crOrderBody (base+1), h2q3crRadixBody (base+2) (base+3), countSortBody, copyBody]

/-- The time of the body. -/
def h2q3crOrderTime (n np : ℕ) : ℕ := h2q3crRadixTime n np 5+400

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem ESR.h2crLoadAdd {σ : State} {r : Set ℤ} {x c a : ℕ} {w : ℤ} (hx : σ.loc x = a)
    (hc : (c : ℤ) ≤ lim.word) (hW : ((a+c : ℕ) : ℤ) ≤ lim.word) (hz : a+c < lim.space)
    (hm : σ.mem (a+c) = w) (hl : ((a+c : ℕ) : ℤ) ∈ r) : ESR lim σ r (M (v x +' k c)) w :=
  ESR.load (ESR.addN (ESR.var hx) (ESR.const hc) hW) hz hm hl

theorem ESR.h2crLoadVar {σ : State} {r : Set ℤ} {x a : ℕ} {w : ℤ} (hx : σ.loc x = a)
    (hz : a < lim.space) (hm : σ.mem a = w) (hl : (a : ℤ) ∈ r) : ESR lim σ r (M (v x)) w :=
  ESR.load (ESR.var hx) hz hm hl

/-- The radix call's postcondition. -/
def H2crRadixPost (n np cnt nb perm : ℕ) (dig : ℕ → ℕ → ℕ) (μ : ℕ → ℤ) (r : Set ℤ) :
    ℤ → (ℕ → ℤ) → Set ℤ → Prop := fun ret μ' r' => ret = 0 ∧
        (∃ π : List ℕ, π.Perm (List.range n) ∧ SegN μ' perm π ∧
          (π.map (l2bkCode (fun i t => if t < np then dig i t else 0) nb np)).Pairwise (· ≤ ·)) ∧
        (∀ z < perm, μ' z = μ z) ∧ (∀ z, cnt+nb+1 ≤ z → μ' z = μ z) ∧ r ⊆ r' ∧
        OracleWalshInitializedRange r' perm n

theorem h2q3crRadix_imeets' {lim : Limits} {P : Program} {d p pCount pCopy np n key stride cnt nb perm : ℕ}
    {μ : ℕ → ℤ} {r : Set ℤ} (dig : ℕ → ℕ → ℕ)
    (he : P[p]? = some (h2q3crRadixBody pCount pCopy))
    (hc : P[pCount]? = some countSortBody) (hp : P[pCopy]? = some copyBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hNp : (np : ℤ) ≤ lim.word) (hStride : np ≤ stride) (hStrideW : (stride : ℤ) ≤ lim.word)
    (hKey : key+n*stride ≤ perm) (hCnt : perm+2*n ≤ cnt) (hRoom : cnt+nb+1 ≤ lim.space)
    (hData : ∀ i < n, ∀ t < np, μ (key+i*stride+t) = (dig i t : ℤ))
    (hDig : ∀ i < n, ∀ t < np, dig i t < nb)
    (hLive : ∀ i < n, ∀ t < np, ((key+i*stride+t : ℕ) : ℤ) ∈ r) :
    IMeets lim P p d [(n : ℤ),(key : ℤ),(stride : ℤ),(cnt : ℤ),(nb : ℤ),(perm : ℤ),0,0,(np : ℤ)] μ r
      (h2q3crRadixTime n np nb) (H2crRadixPost n np cnt nb perm dig μ r) :=
  h2q3crRadix_imeets dig he hc hp hDepth hSpace hNp hStride hStrideW hKey hCnt hRoom hData hDig hLive

theorem IEnds.h2crSetE {σ : State} {r : Set ℤ} {T x : ℕ} {e : Expr} {s : Stmt}
    {Q : State → Set ℤ → Prop} {z : ℤ} (he : ESR lim σ r e z) (hT : e.cost+1 ≤ T)
    (h : IEnds lim P d s { σ with loc := Function.update σ.loc x z } r (T-(e.cost+1)) Q) :
    IEnds lim P d (.set x e ;; s) σ r T Q :=
  IEnds.setThen z he.1 he.2.1 he.2.2 hT h

theorem ESR.h2crTo {σ : State} {r : Set ℤ} {e : Expr} {z z' : ℤ} (h : ESR lim σ r e z)
    (hz : z = z') : ESR lim σ r e z' := hz ▸ h

theorem IEnds.h2crStore {σ : State} {r : Set ℤ} {T : ℕ} {a e : Expr} {s : Stmt}
    {Q : State → Set ℤ → Prop} {b : ℕ} {z : ℤ} (ha : ESR lim σ r a (b : ℤ)) (he : ESR lim σ r e z)
    (hb : b < lim.space) (hT : a.cost+e.cost+1 ≤ T)
    (h : IEnds lim P d s { σ with mem := Function.update σ.mem b z } (insert (b : ℤ) r)
      (T-(a.cost+e.cost+1)) Q) :
    IEnds lim P d (.store a e ;; s) σ r T Q :=
  IEnds.storeThen b z ha.1 ha.2.1 he.1 he.2.1 hb ha.2.2 he.2.2 hT h

theorem h2q3crOrder_iends {pR pC pCp : ℕ} (hR : P[pR]? = some (h2q3crRadixBody pC pCp))
    (hC : P[pC]? = some countSortBody) (hCp : P[pCp]? = some copyBody)
    (hd : d+2 ≤ lim.depth) (hsw : (lim.space : ℤ) ≤ lim.word)
    {mem : ℕ → ℤ} {live : Set ℤ} {b r fr rd ra dsc ctx qw n np : ℕ} {dig : ℕ → ℕ → ℕ}
    (hnpW : (np : ℤ) ≤ lim.word) (hroom : fr+3+2*n+6 ≤ lim.space) (hrf : r+1 < fr)
    (hrd : rd+2 < fr) (hra : ra+1 < fr) (hctx : ctx+10 < fr)
    (hdsc : dsc+7 < fr) (hkey : qw+n*np ≤ fr)
    (m1 : mem (r+1) = rd) (l1 : ((r+1 : ℕ) : ℤ) ∈ live)
    (m2 : mem (rd+1) = ra) (l2 : ((rd+1 : ℕ) : ℤ) ∈ live)
    (m3 : mem (rd+2) = dsc) (l3 : ((rd+2 : ℕ) : ℤ) ∈ live)
    (m4 : mem (ra+1) = ctx) (l4 : ((ra+1 : ℕ) : ℤ) ∈ live)
    (m5 : mem (ctx+10)-mem (ctx+9) = n) (l5 : ((ctx+9 : ℕ) : ℤ) ∈ live)
    (l6 : ((ctx+10 : ℕ) : ℤ) ∈ live)
    (m7 : mem dsc = np) (l7 : (dsc : ℤ) ∈ live) (m8 : mem (dsc+7) = qw)
    (l8 : ((dsc+7 : ℕ) : ℤ) ∈ live)
    (hdig : ∀ i < n, ∀ t < np, ((qw+i*np+t : ℕ) : ℤ) ∈ live ∧ mem (qw+i*np+t) = (dig i t : ℤ) ∧
      dig i t < 5) :
    IEnds lim P d (h2q3crOrderBody pR) ⟨frame [(b : ℤ),(r : ℤ),(fr : ℤ)], mem⟩ live
      (h2q3crOrderTime n np) fun σ' r' =>
      σ'.loc 0 = fr ∧ live ⊆ r' ∧ (∀ z < fr, σ'.mem z = mem z) ∧
      σ'.mem fr = ((fr+3+2*n+6 : ℕ) : ℤ) ∧ σ'.mem (fr+1) = r ∧ σ'.mem (fr+2) = ((fr+3 : ℕ) : ℤ) ∧
      ((fr : ℕ) : ℤ) ∈ r' ∧ ((fr+1 : ℕ) : ℤ) ∈ r' ∧ ((fr+2 : ℕ) : ℤ) ∈ r' ∧
      (∃ π : List ℕ, π.Perm (List.range n) ∧ SegN σ'.mem (fr+3) π ∧
        (π.map (l2bkCode (fun i t => if t < np then dig i t else 0) 5 np)).Pairwise (· ≤ ·)) ∧
      OracleWalshInitializedRange r' ((fr+3 : ℕ) : ℤ) n := by
  have hW : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz =>
    le_trans (by exact_mod_cast hz) hsw
  have hnS : n ≤ lim.space := by omega
  have hTT : h2q3crOrderTime n np = h2q3crRadixTime n np 5+400 := rfl
  generalize hTR : h2q3crRadixTime n np 5 = TR at hTT
  rw [hTT]
  unfold h2q3crOrderBody
  have ld : ∀ (x z : ℕ) (w : ℤ) (a : Expr) (σ : State) (s : Stmt) (Q : State → Set ℤ → Prop)
      (r' : Set ℤ) (T : ℕ), a.val σ = (z : ℤ) → a.Safe lim σ → z < lim.space → σ.mem z = w →
      oracleNativeRegisterExpr a = true → ((z : ℕ) : ℤ) ∈ r' → a.cost+1+1 ≤ T →
      IEnds lim P d s { σ with loc := Function.update σ.loc x w } r' (T-(a.cost+1+1)) Q →
      IEnds lim P d (.set x (M a) ;; s) σ r' T Q :=
    fun x z w a σ s Q r' T h1 h2 h3 h4 h5 h6 h7 h8 =>
      IEnds.l2wbvLoadThen z w h1 h2 h3 h4 h5 h6 h7 h8
  refine ld 3 (r+1) rd _ _ _ _ _ _ (by simp [Expr.val, Op.eval, frame, Function.update_apply])
    (by lp_side []) (by omega) m1 (by decide) l1 (by simp only [Expr.cost]; omega) ?_
  refine ld 4 (rd+1) ra _ _ _ _ _ _ (by simp [Expr.val, Op.eval, frame, Function.update_apply]; try (push_cast; ring))
    (by lp_side []) (by omega) (by simpa [Function.update_apply] using m2) (by decide) l2 (by simp only [Expr.cost]; omega) ?_
  refine ld 5 (rd+2) dsc _ _ _ _ _ _ (by simp [Expr.val, Op.eval, frame, Function.update_apply]; try (push_cast; ring))
    (by lp_side []) (by omega) (by simpa [Function.update_apply] using m3) (by decide) l3 (by simp only [Expr.cost]; omega) ?_
  refine ld 6 (ra+1) ctx _ _ _ _ _ _ (by simp [Expr.val, Op.eval, frame, Function.update_apply]; try (push_cast; ring))
    (by lp_side []) (by omega) (by simpa [Function.update_apply] using m4) (by decide) l4 (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crSetE (z := (n : ℤ)) (ESR.h2crTo (ESR.sub
    (ESR.h2crLoadAdd (a := ctx) (by simp [frame, Function.update_apply]) (by omega) (hW _ (by omega)) (by omega)
      (by simp [Function.update_apply]) l6)
    (ESR.h2crLoadAdd (a := ctx) (by simp [frame, Function.update_apply]) (by omega) (hW _ (by omega)) (by omega)
      (by simp [Function.update_apply]) l5)
    (by rw [m5]; rw [abs_of_nonneg (by positivity)]; exact hW _ hnS)) m5)
    (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crSetE (z := (np : ℤ)) (ESR.h2crLoadVar (a := dsc) (by simp [frame, Function.update_apply]) (by omega)
    (by simp [Function.update_apply]; exact m7) l7) (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crSetE (z := (qw : ℤ)) (ESR.h2crLoadAdd (a := dsc) (by simp [frame, Function.update_apply]) (by omega)
    (hW _ (by omega)) (by omega) (by simp [Function.update_apply]; exact m8) l8)
    (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crSetE (z := ((fr+3 : ℕ) : ℤ)) (ESR.addN (a := v 2) (b := k 3) (za := fr) (zb := 3)
    (ESR.var (by simp [frame, Function.update_apply])) (ESR.const (by omega)) (hW _ (by omega)))
    (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crSetE (z := ((fr+3+2*n : ℕ) : ℤ)) (ESR.addN (a := v 10) (b := k 2 *' v 7)
    (za := fr+3) (zb := 2*n) (ESR.var (by simp [frame, Function.update_apply])) (ESR.mulN (a := k 2) (b := v 7) (za := 2) (zb := n)
      (ESR.const (by omega)) (ESR.var (by simp [frame, Function.update_apply])) (hW _ (by omega))) (hW _ (by omega)))
    (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crSetE (z := ((fr+3+2*n+6 : ℕ) : ℤ)) (ESR.addN (a := v 11) (b := k 6)
    (za := fr+3+2*n) (zb := 6) (ESR.var (by simp [frame, Function.update_apply])) (ESR.const (by omega)) (hW _ (by omega)))
    (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crStore (b := fr) (z := ((fr+3+2*n+6 : ℕ) : ℤ)) (ESR.var (by simp [frame, Function.update_apply])) (ESR.var (by simp [frame, Function.update_apply]))
    (by omega) (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crStore (b := fr+1) (z := (r : ℤ)) (ESR.addN (a := v 2) (b := k 1) (za := fr) (zb := 1)
    (ESR.var (by simp [frame, Function.update_apply])) (ESR.const (by omega)) (hW _ (by omega))) (ESR.var (by simp [frame, Function.update_apply]))
    (by omega) (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crStore (b := fr+2) (z := ((fr+3 : ℕ) : ℤ)) (ESR.addN (a := v 2) (b := k 2) (za := fr)
    (zb := 2) (ESR.var (by simp [frame, Function.update_apply])) (ESR.const (by omega)) (hW _ (by omega))) (ESR.var (by simp [frame, Function.update_apply]))
    (by omega) (by simp only [Expr.cost]; omega) ?_
  have hSame : ∀ z, z < fr → (Function.update (Function.update (Function.update mem fr
      ((fr+3+2*n+6 : ℕ) : ℤ)) (fr+1) (r : ℤ)) (fr+2) ((fr+3 : ℕ) : ℤ)) z = mem z := by
    intro z hz
    simp only [Function.update_apply]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  refine IEnds.callG (vals := [(n : ℤ),(qw : ℤ),(np : ℤ),((fr+3+2*n : ℕ) : ℤ),((5 : ℕ) : ℤ),
    ((fr+3 : ℕ) : ℤ),((0 : ℕ) : ℤ),((0 : ℕ) : ℤ),(np : ℤ)]) (T' := h2q3crRadixTime n np 5)
    (R := H2crRadixPost n np (fr+3+2*n) 5 (fr+3) dig
      (Function.update (Function.update (Function.update mem fr ((fr+3+2*n+6 : ℕ) : ℤ)) (fr+1) (r : ℤ))
        (fr+2) ((fr+3 : ℕ) : ℤ))
      (insert ((fr+2 : ℕ) : ℤ) (insert ((fr+1 : ℕ) : ℤ) (insert ((fr : ℕ) : ℤ) live)))) ?_ ?_
    (by omega) ?_ ?_
  · refine h2q3crRadix_imeets' (d := d+1) (p := pR) (pCount := pC) (pCopy := pCp) (np := np) (n := n)
      (key := qw) (stride := np) (cnt := fr+3+2*n) (nb := 5) (perm := fr+3) dig hR hC hCp (by omega)
      hsw hnpW le_rfl hnpW (by omega) (by omega) (by omega) ?_ ?_ ?_
    · intro i hi t ht
      obtain ⟨-, h1, -⟩ := hdig i hi t ht
      have hlt : qw+i*np+t < fr := by
        have := Nat.mul_le_mul_right np (Nat.succ_le_of_lt hi)
        rw [Nat.succ_mul] at this
        omega
      show (Function.update (Function.update (Function.update mem fr _) (fr+1) _) (fr+2) _) _ = _
      rw [hSame _ hlt]; exact h1
    · intro i hi t ht
      exact (hdig i hi t ht).2.2
    · intro i hi t ht
      have hlt : qw+i*np+t < fr := by
        have := Nat.mul_le_mul_right np (Nat.succ_le_of_lt hi)
        rw [Nat.succ_mul] at this
        omega
      obtain ⟨h0, -, -⟩ := hdig i hi t ht
      simp only [Set.mem_insert_iff]
      right; right; right; exact h0
  · simp only [List.forall₂_cons, List.Forall₂.nil, and_true]
    refine ⟨ESR.var (by simp [frame, Function.update_apply]), ESR.var (by simp [frame, Function.update_apply]), ESR.var (by simp [frame, Function.update_apply]), ESR.var (by simp [frame, Function.update_apply]), ESR.const (by omega),
      ESR.var (by simp [frame, Function.update_apply]), ESR.const (by omega), ESR.const (by omega), ESR.var (by simp [frame, Function.update_apply])⟩
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]
    omega
  · intro ret μ' r' hRet σ' hl hy hm
    obtain ⟨-, hπ, y1, y2, y3, y4⟩ := hRet
    have e2 : σ'.loc 2 = fr := by rw [hy 2 (by norm_num)]; simp [frame, Function.update_apply]
    have hlive : live ⊆ r' := fun z hz => y3 (by
      simp only [Set.mem_insert_iff]; right; right; right; exact hz)
    have hpre : ∀ z < fr+3, μ' z = (Function.update (Function.update (Function.update mem fr
        ((fr+3+2*n+6 : ℕ) : ℤ)) (fr+1) (r : ℤ)) (fr+2) ((fr+3 : ℕ) : ℤ)) z := fun z hz => y1 z hz
    refine IEnds.set trivial (reads_reg (by decide)) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) ?_
    refine ⟨by simp [Expr.val, e2], hlive, fun z hz => ?_, ?_, ?_, ?_, y3 (by simp), y3 (by simp),
      y3 (by simp), ?_, ?_⟩
    · show σ'.mem z = mem z
      rw [hm, hpre z (by omega), hSame z hz]
    · show σ'.mem fr = _
      rw [hm, hpre fr (by omega)]; simp [Function.update_apply]
    · show σ'.mem (fr+1) = _
      rw [hm, hpre (fr+1) (by omega)]; simp [Function.update_apply]
    · show σ'.mem (fr+2) = _
      rw [hm, hpre (fr+2) (by omega)]; simp [Function.update_apply]
    · rw [hm] at *
      exact hπ
    · exact y4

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
# H2 / Q3, c1' `rows`: the intermediate format between stages A and B
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- After stage A: record `[fr,ro,ordT]` with the owner record at `ro`, and a table `ordT` listing
every request once with equal queries adjacent. -/
def H2Q3CRA (M : H2MMenu) (ps : PlanStage) : H2QPred :=
  fun lim x _ hp hn source plan b hb mem live r fr =>
  ∃ (ro fro rd frd ng grp rOff aOff ordT : ℕ) (D : H2ADict x hp) (hc : D.AnchorsCapped) (F Tp : ℕ)
    (G : H2MGeom D hc F Tp) (O : H2MOwner D) (gs : Fin ng → Fin O.groups)
    (slot : ∀ g, O.K g ≃ Fin (O.keys g)) (valPtr : Fin ng → ℕ)
    (rl : Fin (h2QReqs x hp) → List (Fin ng)) (sk : Fin (h2QReqs x hp) → Fin ng → List ℕ)
    (rPtr aPtr : Fin (h2QReqs x hp) → ℕ) (L : List (Fin (h2QReqs x hp))),
    Seg mem r [(fr : ℤ),(ro : ℤ),(ordT : ℤ)] ∧ oracleLightDenseSpan live r 3 ∧ fro ≤ r ∧
    r+3 ≤ fr ∧
    H2MOwnedAt' M ps D hc G O gs slot valPtr rl sk rPtr aPtr lim hn source plan b hb mem live
      rd frd grp rOff aOff ro fro ∧
    Seg mem ordT (L.map fun z => (z.val : ℤ)) ∧ ordT+L.length ≤ fr ∧
    oracleLightDenseSpan live ordT L.length ∧ L.Nodup ∧ (∀ z, z ∈ L) ∧
    (∀ (i j k : ℕ) (a c d : Fin (h2QReqs x hp)), i ≤ j → j ≤ k → L[i]? = some a → L[j]? = some c → L[k]? = some d →
      D.query a = D.query d → D.query c = D.query a)

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `rows`: sub-skeleton of stage B (`frontierH2Q3CR_invert`)

The route lists are inverted in three native stages, so that the work reduces to a pure lemma:
* `B1` (`frontierH2Q3CR_flat`): write the flattened incidence list `F = L.flatMap (z, s ∈ rl z)`
  as the tables `zT` (the request of entry `j`) and `kT` (digits `[j, s_j]`).
* `B2` (`frontierH2Q3CR_sortInc`): the generic radix sort (`h2q3crRadix_imeets'`, `np = 2`,
  `nb = N+ng+1`) sorts the entries by `(s_j, j)` into `permT`.
* `B3` (`frontierH2Q3CR_scan`): one scan over `permT` writes the group records (every group is
  routed, so the groups appear in order), the row representatives and the incidence lists.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The flattened incidences of the order list `L`. -/
def h2q3crFlat {n ng : ℕ} (rl : Fin n → List (Fin ng)) (L : List (Fin n)) :
    List (Fin n × Fin ng) :=
  L.flatMap fun z => (rl z).map fun s => (z, s)

/-- The entry table of a flattened list: `[z, j, s]` per entry. -/
def h2q3crTab {n ng : ℕ} (F : List (Fin n × Fin ng)) : List ℤ :=
  (F.mapIdx fun j p => [(p.1.val : ℤ),(j : ℤ),(p.2.val : ℤ)]).flatten

/-- After B1: record `[fr,ro,N,zT,kT]`. -/
def H2Q3CRB (M : H2MMenu) (ps : PlanStage) : H2QPred :=
  fun lim x _ hp hn source plan b hb mem live r fr =>
  ∃ (ro fro rd frd ng grp rOff aOff N T3 : ℕ) (D : H2ADict x hp) (hc : D.AnchorsCapped)
    (F Tp : ℕ) (G : H2MGeom D hc F Tp) (O : H2MOwner D) (gs : Fin ng → Fin O.groups)
    (slot : ∀ g, O.K g ≃ Fin (O.keys g)) (valPtr : Fin ng → ℕ)
    (rl : Fin (h2QReqs x hp) → List (Fin ng)) (sk : Fin (h2QReqs x hp) → Fin ng → List ℕ)
    (rPtr aPtr : Fin (h2QReqs x hp) → ℕ) (L : List (Fin (h2QReqs x hp))),
    Seg mem r [(fr : ℤ),(ro : ℤ),(N : ℤ),(T3 : ℤ)] ∧ oracleLightDenseSpan live r 4 ∧
    fro ≤ r ∧ r+4 ≤ fr ∧
    H2MOwnedAt' M ps D hc G O gs slot valPtr rl sk rPtr aPtr lim hn source plan b hb mem live
      rd frd grp rOff aOff ro fro ∧
    L.Nodup ∧ (∀ z, z ∈ L) ∧
    (∀ (i j k : ℕ) (a c d : Fin (h2QReqs x hp)), i ≤ j → j ≤ k → L[i]? = some a → L[j]? = some c →
      L[k]? = some d → D.query a = D.query d → D.query c = D.query a) ∧
    (∀ s : Fin ng, ∃ z, s ∈ rl z) ∧ (∀ z, (rl z).Nodup) ∧
    N = (h2q3crFlat rl L).length ∧
    Seg mem T3 (h2q3crTab (h2q3crFlat rl L)) ∧ T3+3*N ≤ fr ∧
    oracleLightDenseSpan live T3 (3*N)

/-- After B2: record `[fr,ro,N,zT,kT,permT]`, with the entries sorted by `(s_j, j)`. -/
def H2Q3CRC (M : H2MMenu) (ps : PlanStage) : H2QPred :=
  fun lim x _ hp hn source plan b hb mem live r fr =>
  ∃ (ro fro rd frd ng grp rOff aOff N T3 permT : ℕ) (D : H2ADict x hp) (hc : D.AnchorsCapped)
    (F Tp : ℕ) (G : H2MGeom D hc F Tp) (O : H2MOwner D) (gs : Fin ng → Fin O.groups)
    (slot : ∀ g, O.K g ≃ Fin (O.keys g)) (valPtr : Fin ng → ℕ)
    (rl : Fin (h2QReqs x hp) → List (Fin ng)) (sk : Fin (h2QReqs x hp) → Fin ng → List ℕ)
    (rPtr aPtr : Fin (h2QReqs x hp) → ℕ) (L : List (Fin (h2QReqs x hp))) (π : List ℕ),
    Seg mem r [(fr : ℤ),(ro : ℤ),(N : ℤ),(T3 : ℤ),(permT : ℤ)] ∧
    oracleLightDenseSpan live r 5 ∧ fro ≤ r ∧ r+5 ≤ fr ∧
    H2MOwnedAt' M ps D hc G O gs slot valPtr rl sk rPtr aPtr lim hn source plan b hb mem live
      rd frd grp rOff aOff ro fro ∧
    L.Nodup ∧ (∀ z, z ∈ L) ∧
    (∀ (i j k : ℕ) (a c d : Fin (h2QReqs x hp)), i ≤ j → j ≤ k → L[i]? = some a → L[j]? = some c →
      L[k]? = some d → D.query a = D.query d → D.query c = D.query a) ∧
    (∀ s : Fin ng, ∃ z, s ∈ rl z) ∧ (∀ z, (rl z).Nodup) ∧
    N = (h2q3crFlat rl L).length ∧
    Seg mem T3 (h2q3crTab (h2q3crFlat rl L)) ∧ T3+3*N ≤ fr ∧
    oracleLightDenseSpan live T3 (3*N) ∧
    π.Perm (List.range N) ∧ SegN mem permT π ∧ permT+N ≤ fr ∧ oracleLightDenseSpan live permT N ∧
    (π.map fun j => (((h2q3crFlat rl L)[j]?.map fun p => p.2.val).getD 0, j)).Pairwise
      (fun a b => a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2))


end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `rows`, B1: the pure facts of the flattened incidence table

`tabList F` is the table of entries `[z, j, s]` of `F = [(z_0,s_0),…]`.
-/

namespace APSPResearch
namespace Frontier

open Light

noncomputable section


theorem h2q3crTab_snoc {n ng : ℕ} (F : List (Fin n × Fin ng)) (p : Fin n × Fin ng) :
    h2q3crTab (F ++ [p]) = h2q3crTab F ++ [(p.1.val : ℤ),(F.length : ℤ),(p.2.val : ℤ)] := by
  unfold h2q3crTab
  simp [List.mapIdx_append]

theorem h2q3crTab_length {n ng : ℕ} (F : List (Fin n × Fin ng)) :
    (h2q3crTab F).length = 3*F.length := by
  induction F using List.reverseRecOn with
  | nil => rfl
  | append_singleton F p ih =>
    rw [h2q3crTab_snoc]; simp [ih]; ring

theorem h2q3cr_seg_append {μ μ' : ℕ → ℤ} {a : ℕ} {l xs : List ℤ} (h : Seg μ a l)
    (hs : ∀ i < l.length, μ' (a+i) = μ (a+i))
    (hx : ∀ i (hi : i < xs.length), μ' (a+l.length+i) = xs[i]) : Seg μ' a (l ++ xs) := by
  intro i hi
  rw [List.length_append] at hi
  by_cases hl : i < l.length
  · rw [List.getElem_append_left hl, hs i hl]; exact h i hl
  · have h2 : i - l.length < xs.length := by omega
    rw [List.getElem_append_right (by omega)]
    have := hx (i - l.length) h2
    rw [show a+l.length+(i-l.length) = a+i by omega] at this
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
# H2 / Q3, c1' `rows`, B1: the program and its loops

Frame `[b, r, fr]`, `r` the stage-A record `[fr_r, ro, ordT]`.
```
v3 := M(r+1) (ro) ; v4 := M(r+2) (ordT) ; v5 := M(v3+1) ; v6 := M(v5+1) ; v7 := M(v6+1) (ctx)
v8 := M(v7+10)-M(v7+9) (reqs) ; v9 := M(v3+4) (rOff) ; v10 := fr+4 (T) ; v11 := 0
for v12 < v8:  v13 := M(v4+v12) ; v14 := M(v9+2·v13) ; v15 := M(v9+2·v13+1)
  for v16 < v15:  v17 := M(v14+v16) ; M(v10+3·v11) := v13 ; M(v10+3·v11+1) := v11 ;
                  M(v10+3·v11+2) := v17 ; v11 := v11+1
v18 := v10+3·v11 ; M(fr) := v18 ; M(fr+1) := v3 ; M(fr+2) := v11 ; M(fr+3) := v10 ; v0 := fr
```
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- The entry table of a flattened list of naturals. -/
def h2q3crTabN (F : List (ℕ × ℕ)) : List ℤ :=
  (F.mapIdx fun j p => [(p.1 : ℤ),(j : ℤ),(p.2 : ℤ)]).flatten


theorem h2q3crTabN_snoc (F : List (ℕ × ℕ)) (p : ℕ × ℕ) :
    h2q3crTabN (F ++ [p]) = h2q3crTabN F ++ [(p.1 : ℤ),(F.length : ℤ),(p.2 : ℤ)] := by
  unfold h2q3crTabN
  simp [List.mapIdx_append]

theorem h2q3crTabN_length (F : List (ℕ × ℕ)) : (h2q3crTabN F).length = 3*F.length := by
  induction F using List.reverseRecOn with
  | nil => rfl
  | append_singleton F p ih => rw [h2q3crTabN_snoc]; simp [ih]; ring

/-- The flattened incidences of the requests `Z` with route lists `S`. -/
def h2q3crAF (S : ℕ → List ℕ) (Z : List ℕ) : List (ℕ × ℕ) :=
  Z.flatMap fun z => (S z).map fun s => (z, s)

theorem h2q3crAF_take_succ (S : ℕ → List ℕ) (Z : List ℕ) (i z : ℕ) (hz : Z[i]? = some z) :
    h2q3crAF S (Z.take (i+1)) = h2q3crAF S (Z.take i) ++ (S z).map fun s => (z, s) := by
  unfold h2q3crAF
  have : Z.take (i+1) = Z.take i ++ [z] := by rw [List.take_succ, hz]; rfl
  rw [this]; simp

theorem h2q3crAF_len (S : ℕ → List ℕ) (Z : List ℕ) :
    (h2q3crAF S Z).length = (Z.map fun z => (S z).length).sum := by
  unfold h2q3crAF
  simp [List.length_flatMap, Function.comp_def]

def h2q3crFlatBody : Stmt :=
  .set 13 (M (v 4 +' v 12)) ;; .set 14 (M (v 9 +' k 2 *' v 13)) ;;
  .set 15 (M (v 9 +' k 2 *' v 13 +' k 1)) ;;
  Stmt.for 16 (v 15) (
    .set 17 (M (v 14 +' v 16)) ;; .store (v 10 +' k 3 *' v 11) (v 13) ;;
    .store (v 10 +' k 3 *' v 11 +' k 1) (v 11) ;; .store (v 10 +' k 3 *' v 11 +' k 2) (v 17) ;;
    .set 11 (v 11 +' k 1))

def h2q3crFlatProg : Stmt :=
  .set 3 (M (v 1 +' k 1)) ;; .set 4 (M (v 1 +' k 2)) ;; .set 5 (M (v 3 +' k 1)) ;;
  .set 6 (M (v 5 +' k 1)) ;; .set 7 (M (v 6 +' k 1)) ;;
  .set 8 (M (v 7 +' k 10) -' M (v 7 +' k 9)) ;; .set 9 (M (v 3 +' k 4)) ;;
  .set 10 (v 2 +' k 4) ;; .set 11 (k 0) ;;
  Stmt.for 12 (v 8) h2q3crFlatBody ;;
  .set 18 (v 10 +' k 3 *' v 11) ;; .store (v 2) (v 18) ;; .store (v 2 +' k 1) (v 3) ;;
  .store (v 2 +' k 2) (v 11) ;; .store (v 2 +' k 3) (v 10) ;; .set 0 (v 2)


section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem IEnds.h2crLd {σ : State} {r' : Set ℤ} {T x z : ℕ} {w : ℤ} {a : Expr} {s : Stmt}
    {Q : State → Set ℤ → Prop} (h1 : a.val σ = (z : ℤ)) (h2 : a.Safe lim σ) (h3 : z < lim.space)
    (h4 : σ.mem z = w) (h5 : oracleNativeRegisterExpr a = true) (h6 : ((z : ℕ) : ℤ) ∈ r')
    (h7 : a.cost+1+1 ≤ T)
    (h8 : IEnds lim P d s { σ with loc := Function.update σ.loc x w } r' (T-(a.cost+1+1)) Q) :
    IEnds lim P d (.set x (M a) ;; s) σ r' T Q :=
  IEnds.l2wbvLoadThen z w h1 h2 h3 h4 h5 h6 h7 h8

theorem IEnds.h2crSetLast {σ : State} {r' : Set ℤ} {T x : ℕ} {e : Expr} {z : ℤ}
    {Q : State → Set ℤ → Prop} (he : ESR lim σ r' e z) (hT : e.cost+1 ≤ T)
    (hQ : Q { σ with loc := Function.update σ.loc x z } r') :
    IEnds lim P d (.set x e) σ r' T Q := by
  refine IEnds.set he.1 he.2.2 (by omega) ?_
  rw [he.2.1]; exact hQ

/-- The inner invariant, before round `kk` of the route list `Sz` of request `z`. -/
def H2FInInv (mem : ℕ → ℤ) (live : Set ℤ) (T fr z ptr len : ℕ) (base : List (ℕ × ℕ))
    (Sz : List ℕ) (c : ℕ → ℤ) (kk : ℕ) (σ : State) (rr : Set ℤ) : Prop :=
  σ.loc 10 = T ∧ σ.loc 13 = z ∧ σ.loc 14 = ptr ∧ σ.loc 15 = len ∧
  σ.loc 11 = ((base.length+kk : ℕ) : ℤ) ∧ live ⊆ rr ∧ (∀ x < fr, σ.mem x = mem x) ∧
  Seg σ.mem T (h2q3crTabN (base ++ (Sz.take kk).map fun s => (z, s))) ∧
  (∀ c' < 3*(base.length+kk), ((T+c' : ℕ) : ℤ) ∈ rr) ∧
  (∀ x, x ≠ 11 → x ≠ 16 → x ≠ 17 → σ.loc x = c x)

set_option maxHeartbeats 8000000 in
theorem h2q3crFlatInner_round {mem : ℕ → ℤ} {live : Set ℤ} {T fr z ptr len kk : ℕ} {c : ℕ → ℤ}
    {base : List (ℕ × ℕ)} {Sz : List ℕ} (hsw : (lim.space : ℤ) ≤ lim.word)
    (hS : ∀ kk < len, mem (ptr+kk) = (Sz[kk]? ).getD 0 ∧ ptr+kk < fr ∧ ((ptr+kk : ℕ) : ℤ) ∈ live)
    (hSl : Sz.length = len) (hk : kk < len) (hfr : fr+4 ≤ T)
    (hroom : T+3*(base.length+len) ≤ lim.space)
    (σ : State) (rr : Set ℤ) (hk16 : σ.loc 16 = kk)
    (hI : H2FInInv mem live T fr z ptr len base Sz c kk σ rr) :
    IEnds lim P d (.set 17 (M (v 14 +' v 16)) ;; .store (v 10 +' k 3 *' v 11) (v 13) ;;
      .store (v 10 +' k 3 *' v 11 +' k 1) (v 11) ;; .store (v 10 +' k 3 *' v 11 +' k 2) (v 17) ;;
      .set 11 (v 11 +' k 1)) σ rr 40 fun σ' r' =>
      σ'.loc 16 = kk ∧ H2FInInv mem live T fr z ptr len base Sz c (kk+1) σ' r' := by
  obtain ⟨i10, i13, i14, i15, i11, iL, iM, iSeg, iR, iK⟩ := hI
  obtain ⟨hm, hlt, hl⟩ := hS kk hk
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  have hSk : Sz[kk]? = some (Sz[kk]'(by omega)) := by simp [hSl, hk]
  refine IEnds.h2crLd (z := ptr+kk) (w := ((Sz[kk]?.getD 0 : ℕ) : ℤ)) (a := v 14 +' v 16) ?_ (by lp_side [])
    (by omega) (by rw [iM _ hlt]; exact hm) (by decide) (iL hl) (by simp only [Expr.cost]; omega) ?_
  · simp [Expr.val, Op.eval, i14, hk16]
  have a0 : T+3*(base.length+kk) + 2 < lim.space := by omega
  have e10 : ({ σ with loc := Function.update σ.loc 17 ((Sz[kk]?.getD 0 : ℕ) : ℤ) } : State).loc 10 = T := by
    simp [Function.update_apply, i10]
  have e11 : ({ σ with loc := Function.update σ.loc 17 ((Sz[kk]?.getD 0 : ℕ) : ℤ) } : State).loc 11 =
      ((base.length+kk : ℕ) : ℤ) := by simp [Function.update_apply, i11]
  have e13 : ({ σ with loc := Function.update σ.loc 17 ((Sz[kk]?.getD 0 : ℕ) : ℤ) } : State).loc 13 = z := by
    simp [Function.update_apply, i13]
  have e17 : ({ σ with loc := Function.update σ.loc 17 ((Sz[kk]?.getD 0 : ℕ) : ℤ) } : State).loc 17 =
      ((Sz[kk]?.getD 0 : ℕ) : ℤ) := by simp [Function.update_apply]
  have base0 : ∀ (σ1 : State), σ1.loc 10 = T → σ1.loc 11 = ((base.length+kk : ℕ) : ℤ) →
      ESR lim σ1 rr (v 10 +' k 3 *' v 11) ((T+3*(base.length+kk) : ℕ) : ℤ) := fun σ1 h10 h11 =>
    ESR.addN (ESR.var h10) (ESR.mulN (ESR.const (by omega)) (ESR.var h11)
      (hW _ (by omega))) (hW _ (by omega))
  refine IEnds.h2crStore (b := T+3*(base.length+kk)) (z := (z : ℤ)) (base0 _ e10 e11)
    (ESR.var e13) (by omega) (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crStore (b := T+3*(base.length+kk)+1) (z := ((base.length+kk : ℕ) : ℤ))
    (ESR.addN (a := v 10 +' k 3 *' v 11) (b := k 1) (za := T+3*(base.length+kk)) (zb := 1)
      (base0 _ (by simpa using e10) (by simpa using e11)) (ESR.const (by omega)) (hW _ (by omega)))
    (ESR.var (by simpa using e11)) (by omega) (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crStore (b := T+3*(base.length+kk)+2) (z := ((Sz[kk]?.getD 0 : ℕ) : ℤ))
    (ESR.addN (a := v 10 +' k 3 *' v 11) (b := k 2) (za := T+3*(base.length+kk)) (zb := 2)
      (base0 _ (by simpa using e10) (by simpa using e11)) (ESR.const (by omega)) (hW _ (by omega)))
    (ESR.var (by simpa using e17)) (by omega) (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crSetLast (z := ((base.length+kk+1 : ℕ) : ℤ)) (ESR.addN (a := v 11) (b := k 1)
    (za := base.length+kk) (zb := 1) (ESR.var (by simpa using e11)) (ESR.const (by omega))
    (hW _ (by omega))) (by simp only [Expr.cost]; omega) ?_
  dsimp only
  have hA0 : T+3*(base.length+kk) = fr+4+(T-(fr+4))+3*(base.length+kk) := by omega
  have hup : ∀ x, x < T+3*(base.length+kk) →
      (Function.update (Function.update (Function.update σ.mem (T+3*(base.length+kk)) (z : ℤ))
        (T+3*(base.length+kk)+1) ((base.length+kk : ℕ) : ℤ)) (T+3*(base.length+kk)+2)
        ((Sz[kk]?.getD 0 : ℕ) : ℤ)) x = σ.mem x := by
    intro x hx
    simp only [Function.update_apply]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  refine ⟨by simp [Function.update_apply, hk16], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Function.update_apply, i10]
  · simp [Function.update_apply, i13]
  · simp [Function.update_apply, i14]
  · simp [Function.update_apply, i15]
  · simp [Function.update_apply, i11]; omega
  · intro q hq
    simp only [Set.mem_insert_iff]
    right; right; right; exact iL hq
  · intro x hx
    exact (hup x (by omega)).trans (iM x hx)
  · have hl3 : (h2q3crTabN (base ++ (Sz.take kk).map fun s => (z, s))).length =
        3*(base.length+kk) := by
      rw [h2q3crTabN_length]; simp [List.length_take, hSl]; omega
    have hnew : h2q3crTabN (base ++ (Sz.take (kk+1)).map fun s => (z, s)) =
        h2q3crTabN (base ++ (Sz.take kk).map fun s => (z, s)) ++
          [(z : ℤ),((base.length+kk : ℕ) : ℤ),((Sz[kk]?.getD 0 : ℕ) : ℤ)] := by
      have : Sz.take (kk+1) = Sz.take kk ++ [Sz[kk]?.getD 0] := by
        rw [List.take_succ]; simp [hSk]
      have h2 : base ++ (Sz.take kk ++ [Sz[kk]?.getD 0]).map (fun s => (z, s)) =
          (base ++ (Sz.take kk).map fun s => (z, s)) ++ [(z, Sz[kk]?.getD 0)] := by simp
      rw [this, h2, h2q3crTabN_snoc]
      simp [List.length_take, hSl]; omega
    rw [hnew]
    refine h2q3cr_seg_append iSeg ?_ ?_
    · intro i hi
      rw [hl3] at hi
      simp only [Function.update_apply]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    · intro i hi
      rw [hl3]
      simp only [List.length_cons, List.length_nil] at hi
      have : T+3*(base.length+kk)+i = T+3*(base.length+kk)+i := rfl
      interval_cases i <;> simp [Function.update_apply]
  · intro c' hc
    simp only [Set.mem_insert_iff]
    by_cases hc' : c' < 3*(base.length+kk)
    · right; right; right; exact iR c' hc'
    · have : c' = 3*(base.length+kk) ∨ c' = 3*(base.length+kk)+1 ∨ c' = 3*(base.length+kk)+2 := by omega
      rcases this with rfl | rfl | rfl
      · right; right; left; push_cast; ring
      · right; left; push_cast; ring
      · left; push_cast; ring
  · intro x h11 h16 h17
    simp only [Function.update_apply]
    rw [if_neg h11]
    simpa [h17] using iK x h11 h16 h17


theorem H2FInInv.upd16 {mem : ℕ → ℤ} {live : Set ℤ} {T fr z ptr len : ℕ} {c : ℕ → ℤ} {base : List (ℕ × ℕ)}
    {Sz : List ℕ} {kk : ℕ} {σ : State} {rr : Set ℤ} (v : ℤ)
    (h : H2FInInv mem live T fr z ptr len base Sz c kk σ rr) :
    H2FInInv mem live T fr z ptr len base Sz c kk { σ with loc := Function.update σ.loc 16 v } rr := by
  obtain ⟨i10, i13, i14, i15, i11, iL, iM, iSeg, iR, iK⟩ := h
  exact ⟨by simpa [Function.update_apply] using i10, by simpa [Function.update_apply] using i13,
    by simpa [Function.update_apply] using i14, by simpa [Function.update_apply] using i15,
    by simpa [Function.update_apply] using i11, iL, iM, iSeg, iR,
    fun x h11 h16 h17 => by simpa [Function.update_apply, h16] using iK x h11 h16 h17⟩

set_option maxHeartbeats 8000000 in
theorem h2q3crFlatInner_iends {mem : ℕ → ℤ} {live : Set ℤ} {T fr z ptr len : ℕ} {c : ℕ → ℤ}
    {base : List (ℕ × ℕ)} {Sz : List ℕ} (hsw : (lim.space : ℤ) ≤ lim.word)
    (hS : ∀ kk < len, mem (ptr+kk) = (Sz[kk]? ).getD 0 ∧ ptr+kk < fr ∧ ((ptr+kk : ℕ) : ℤ) ∈ live)
    (hSl : Sz.length = len) (hfr : fr+4 ≤ T)
    (hroom : T+3*(base.length+len) ≤ lim.space)
    (σ : State) (rr : Set ℤ)
    (hI : H2FInInv mem live T fr z ptr len base Sz c 0 σ rr) :
    IEnds lim P d (Stmt.for 16 (v 15) (
      .set 17 (M (v 14 +' v 16)) ;; .store (v 10 +' k 3 *' v 11) (v 13) ;;
      .store (v 10 +' k 3 *' v 11 +' k 1) (v 11) ;; .store (v 10 +' k 3 *' v 11 +' k 2) (v 17) ;;
      .set 11 (v 11 +' k 1))) σ rr (len*(1+40+7)+1+5) fun σ' r' =>
      H2FInInv mem live T fr z ptr len base Sz c len σ' r' ∧ σ'.loc 16 = len := by
  have hi15 := hI.2.2.2.1
  refine IEnds.for (H2FInInv mem live T fr z ptr len base Sz c) len 40 ?_ ?_ ?_ ?_
    (le_trans (by exact_mod_cast (show len ≤ lim.space by omega)) hsw) (by simp only [Expr.cost]; omega)
  · exact H2FInInv.upd16 _ hI
  · intro kk σ1 r1 hk hk16 hI1
    refine (h2q3crFlatInner_round hsw hS hSl hk hfr hroom σ1 r1 hk16 hI1).mono le_rfl ?_
    rintro σ' r' ⟨h1, h2⟩
    exact ⟨h1, H2FInInv.upd16 _ h2⟩
  · intro σ1 r1 h16 hI1
    exact ⟨hI1, h16⟩
  · intro kk σ1 r1 hk hk16 hI1
    have : σ1.loc 15 = len := hI1.2.2.2.1
    exact ⟨trivial, by simpa [Expr.val] using this, reads_reg (by decide)⟩


theorem IEnds.h2crLdE {σ : State} {r' : Set ℤ} {T x z : ℕ} {w : ℤ} {a : Expr} {s : Stmt}
    {Q : State → Set ℤ → Prop} (he : ESR lim σ r' a (z : ℤ)) (h3 : z < lim.space)
    (h4 : σ.mem z = w) (h5 : oracleNativeRegisterExpr a = true) (h6 : ((z : ℕ) : ℤ) ∈ r')
    (h7 : a.cost+1+1 ≤ T)
    (h8 : IEnds lim P d s { σ with loc := Function.update σ.loc x w } r' (T-(a.cost+1+1)) Q) :
    IEnds lim P d (.set x (M a) ;; s) σ r' T Q :=
  IEnds.l2wbvLoadThen z w he.2.1 he.1 h3 h4 h5 h6 h7 h8

/-- The outer invariant: after the first `i` requests. -/
def H2FOutInv (mem : ℕ → ℤ) (live : Set ℤ) (T fr ordT rOff n : ℕ) (Z : List ℕ)
    (S : ℕ → List ℕ) (c : ℕ → ℤ) (i : ℕ) (σ : State) (rr : Set ℤ) : Prop :=
  σ.loc 4 = ordT ∧ σ.loc 8 = n ∧ σ.loc 9 = rOff ∧ σ.loc 10 = T ∧
  σ.loc 11 = ((h2q3crAF S (Z.take i)).length : ℕ) ∧ live ⊆ rr ∧ (∀ x < fr, σ.mem x = mem x) ∧
  Seg σ.mem T (h2q3crTabN (h2q3crAF S (Z.take i))) ∧
  (∀ c' < 3*(h2q3crAF S (Z.take i)).length, ((T+c' : ℕ) : ℤ) ∈ rr) ∧
  (∀ x, x ≠ 11 → x ≠ 12 → x ≠ 13 → x ≠ 14 → x ≠ 15 → x ≠ 16 → x ≠ 17 → σ.loc x = c x)

set_option maxHeartbeats 16000000 in
theorem h2q3crFlatOuter_round {mem : ℕ → ℤ} {live : Set ℤ} {T fr ordT rOff n : ℕ} {Z : List ℕ}
    {S : ℕ → List ℕ} {ptr : ℕ → ℕ} {c : ℕ → ℤ} (hsw : (lim.space : ℤ) ≤ lim.word)
    (hZl : Z.length = n)
    (hZ : ∀ i < n, mem (ordT+i) = (Z[i]?.getD 0 : ℕ) ∧ ordT+i < fr ∧ ((ordT+i : ℕ) : ℤ) ∈ live)
    (hRt : ∀ z ∈ Z, mem (rOff+2*z) = ptr z ∧ rOff+2*z+1 < fr ∧ ((rOff+2*z : ℕ) : ℤ) ∈ live ∧
      ((rOff+2*z+1 : ℕ) : ℤ) ∈ live ∧ mem (rOff+2*z+1) = ((S z).length : ℕ))
    (hSv : ∀ z ∈ Z, ∀ kk < (S z).length, mem (ptr z+kk) = (S z)[kk]?.getD 0 ∧ ptr z+kk < fr ∧
      ((ptr z+kk : ℕ) : ℤ) ∈ live)
    (hfr : fr+4 ≤ T) (hroom : T+3*(h2q3crAF S Z).length ≤ lim.space)
    (i : ℕ) (hi : i < n) (σ : State) (rr : Set ℤ) (hi12 : σ.loc 12 = i)
    (hI : H2FOutInv mem live T fr ordT rOff n Z S c i σ rr) :
    IEnds lim P d h2q3crFlatBody σ rr
      (40+((S (Z[i]?.getD 0)).length*(1+40+7)+1+5)) fun σ' r' =>
      σ'.loc 12 = i ∧ H2FOutInv mem live T fr ordT rOff n Z S c (i+1)
        { σ' with loc := Function.update σ'.loc 12 ((i : ℤ)+1) } r' := by
  obtain ⟨o4, o8, o9, o10, o11, oL, oM, oSeg, oR, oK⟩ := hI
  obtain ⟨hz, hzf, hzl⟩ := hZ i hi
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  set zi : ℕ := Z[i]?.getD 0 with hzi
  have hZi : zi ∈ Z := by
    have : Z[i]? = some (Z[i]'(by omega)) := by simp [hZl, hi]
    rw [hzi, this]; exact List.getElem_mem _
  obtain ⟨hp, hf1, hl0, hl1, hlen⟩ := hRt zi hZi
  have hlenAF : ∀ j, (h2q3crAF S (Z.take j)).length ≤ (h2q3crAF S Z).length := by
    intro j
    have := congrArg List.length (congrArg (h2q3crAF S) (List.take_append_drop j Z))
    rw [h2q3crAF, h2q3crAF, List.flatMap_append, List.length_append] at this
    unfold h2q3crAF
    omega
  have hAFs : h2q3crAF S (Z.take (i+1)) = h2q3crAF S (Z.take i) ++ (S zi).map fun s => (zi, s) :=
    h2q3crAF_take_succ S Z i zi (by simp [hzi, hZl, hi])
  have hAFl : (h2q3crAF S (Z.take (i+1))).length = (h2q3crAF S (Z.take i)).length + (S zi).length := by
    rw [hAFs]; simp
  have hle1 := hlenAF (i+1)
  have hspace : fr + 4 ≤ lim.space := by omega
  refine IEnds.h2crLdE (z := ordT+i) (w := (zi : ℤ)) (a := v 4 +' v 12)
    (ESR.addN (ESR.var o4) (ESR.var hi12) (hW _ (by omega))) (by omega)
    ((oM _ hzf).trans hz) (by decide) (oL hzl) (by simp only [Expr.cost]; omega) ?_
  set σ1 : State := { σ with loc := Function.update σ.loc 13 (zi : ℤ) } with hσ1
  have a4 : σ1.loc 4 = ordT := by simp [hσ1, Function.update_apply, o4]
  have a9 : σ1.loc 9 = rOff := by simp [hσ1, Function.update_apply, o9]
  have a13 : σ1.loc 13 = zi := by simp [hσ1]
  have hrz : rOff+2*zi+1 < lim.space := by omega
  have e2 : ESR lim σ1 rr (v 9 +' k 2 *' v 13) ((rOff+2*zi : ℕ) : ℤ) :=
    ESR.addN (ESR.var a9) (ESR.mulN (ESR.const (by omega)) (ESR.var a13) (hW _ (by omega)))
      (hW _ (by omega))
  refine IEnds.h2crLdE (z := rOff+2*zi) (w := (ptr zi : ℤ)) e2 (by omega)
    (by simp [hσ1]; exact (oM _ (by omega)).trans hp) (by decide) (oL hl0)
    (by simp only [Expr.cost]; omega) ?_
  set σ2 : State := { σ1 with loc := Function.update σ1.loc 14 (ptr zi : ℤ) } with hσ2
  have b9 : σ2.loc 9 = rOff := by simp [hσ2, Function.update_apply, a9]
  have b13 : σ2.loc 13 = zi := by simp [hσ2, Function.update_apply, a13]
  have e3 : ESR lim σ2 rr (v 9 +' k 2 *' v 13 +' k 1) ((rOff+2*zi+1 : ℕ) : ℤ) :=
    ESR.addN (a := v 9 +' k 2 *' v 13) (b := k 1) (za := rOff+2*zi) (zb := 1)
      (ESR.addN (ESR.var b9) (ESR.mulN (ESR.const (by omega)) (ESR.var b13) (hW _ (by omega)))
        (hW _ (by omega))) (ESR.const (by omega)) (hW _ (by omega))
  refine IEnds.h2crLdE (z := rOff+2*zi+1) (w := ((S zi).length : ℤ)) e3 (by omega)
    (by simp [hσ2, hσ1]; exact (oM _ hf1).trans hlen) (by decide) (oL hl1)
    (by simp only [Expr.cost]; omega) ?_
  set σ3 : State := { σ2 with loc := Function.update σ2.loc 15 ((S zi).length : ℤ) } with hσ3
  have hin := h2q3crFlatInner_iends (lim := lim) (P := P) (d := d) (mem := mem) (live := live)
    (T := T) (fr := fr) (z := zi) (ptr := ptr zi) (len := (S zi).length)
    (base := h2q3crAF S (Z.take i)) (Sz := S zi) (c := σ3.loc) hsw
    (hSv zi hZi) rfl (by omega) (by omega) σ3 rr
    ⟨by simp [hσ3, hσ2, hσ1, Function.update_apply, o10],
     by simp [hσ3, hσ2, hσ1, Function.update_apply],
     by simp [hσ3, hσ2, hσ1, Function.update_apply],
     by simp [hσ3, hσ2, hσ1, Function.update_apply],
     by simp [hσ3, hσ2, hσ1, Function.update_apply, o11],
     oL,
     fun x hx => by simp [hσ3, hσ2, hσ1]; exact oM x hx,
     by simpa [hσ3, hσ2, hσ1] using oSeg,
     oR, fun x _ _ _ => rfl⟩
  refine hin.mono (by simp only [Expr.cost]; omega) ?_
  rintro σ' r' ⟨⟨j10, j13, j14, j15, j11, jL, jM, jSeg, jR, jK⟩, j16⟩
  have k12 : σ'.loc 12 = i := by
    rw [jK 12 (by omega) (by omega) (by omega)]
    simp [hσ3, hσ2, hσ1, Function.update_apply, hi12]
  have kx : ∀ x, x ≠ 11 → x ≠ 16 → x ≠ 17 → x ≠ 12 → x ≠ 13 → x ≠ 14 → x ≠ 15 →
      σ'.loc x = σ.loc x := by
    intro x h11 h16 h17 h12 h13 h14 h15
    rw [jK x h11 h16 h17]
    simp [hσ3, hσ2, hσ1, Function.update_apply, h13, h14, h15]
  refine ⟨k12, ?_⟩
  have hs : (h2q3crAF S (Z.take i)).length + (S zi).length =
      (h2q3crAF S (Z.take (i+1))).length := hAFl.symm
  refine ⟨by simp [Function.update_apply, kx 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), o4],
    by simp [Function.update_apply, kx 8 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), o8],
    by simp [Function.update_apply, kx 9 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), o9],
    by simp [Function.update_apply, j10],
    by simp [Function.update_apply, j11, hs],
    jL, jM, ?_, ?_, ?_⟩
  · simpa [hAFs] using jSeg
  · intro c' hc'
    exact jR c' (by rw [hs]; exact hc')
  · intro x h11 h12 h13 h14 h15 h16 h17
    simp only [Function.update_apply]
    rw [if_neg h12]
    exact (kx x h11 h16 h17 h12 h13 h14 h15).trans (oK x h11 h12 h13 h14 h15 h16 h17)

theorem h2q3cr_sum_range {f : ℕ → ℕ} (Z : List ℕ) :
    ∑ j ∈ Finset.range Z.length, f (Z[j]?.getD 0) = (Z.map f).sum := by
  induction Z with
  | nil => simp
  | cons a t ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp [ih]; ring

theorem H2FOutInv.upd12 {mem : ℕ → ℤ} {live : Set ℤ} {T fr ordT rOff n : ℕ} {Z : List ℕ}
    {S : ℕ → List ℕ} {c : ℕ → ℤ} {i : ℕ} {σ : State} {rr : Set ℤ} (v : ℤ)
    (h : H2FOutInv mem live T fr ordT rOff n Z S c i σ rr) :
    H2FOutInv mem live T fr ordT rOff n Z S c i { σ with loc := Function.update σ.loc 12 v } rr := by
  obtain ⟨o4, o8, o9, o10, o11, oL, oM, oSeg, oR, oK⟩ := h
  exact ⟨by simpa [Function.update_apply] using o4, by simpa [Function.update_apply] using o8,
    by simpa [Function.update_apply] using o9, by simpa [Function.update_apply] using o10,
    by simpa [Function.update_apply] using o11, oL, oM, oSeg, oR,
    fun x h11 h12 h13 h14 h15 h16 h17 => by
      simpa [Function.update_apply, h12] using oK x h11 h12 h13 h14 h15 h16 h17⟩

set_option maxHeartbeats 16000000 in
theorem h2q3crFlatLoop_iends {mem : ℕ → ℤ} {live : Set ℤ} {T fr ordT rOff n : ℕ} {Z : List ℕ}
    {S : ℕ → List ℕ} {ptr : ℕ → ℕ} {c : ℕ → ℤ} (hsw : (lim.space : ℤ) ≤ lim.word)
    (hZl : Z.length = n)
    (hZ : ∀ i < n, mem (ordT+i) = (Z[i]?.getD 0 : ℕ) ∧ ordT+i < fr ∧ ((ordT+i : ℕ) : ℤ) ∈ live)
    (hRt : ∀ z ∈ Z, mem (rOff+2*z) = ptr z ∧ rOff+2*z+1 < fr ∧ ((rOff+2*z : ℕ) : ℤ) ∈ live ∧
      ((rOff+2*z+1 : ℕ) : ℤ) ∈ live ∧ mem (rOff+2*z+1) = ((S z).length : ℕ))
    (hSv : ∀ z ∈ Z, ∀ kk < (S z).length, mem (ptr z+kk) = (S z)[kk]?.getD 0 ∧ ptr z+kk < fr ∧
      ((ptr z+kk : ℕ) : ℤ) ∈ live)
    (hfr : fr+4 ≤ T) (hroom : T+3*(h2q3crAF S Z).length ≤ lim.space) (hnS : n ≤ lim.space)
    (σ : State) (rr : Set ℤ) (hI : H2FOutInv mem live T fr ordT rOff n Z S c 0 σ rr) :
    IEnds lim P d (Stmt.for 12 (v 8) h2q3crFlatBody) σ rr (54*n+48*(h2q3crAF S Z).length+6)
      fun σ' r' => σ'.loc 12 = n ∧ H2FOutInv mem live T fr ordT rOff n Z S c n σ' r' := by
  have hn8 : σ.loc 8 = n := hI.2.1
  refine IEnds.forVar (H2FOutInv mem live T fr ordT rOff n Z S c) n
    (fun j => 40+((S (Z[j]?.getD 0)).length*(1+40+7)+1+5)) ?_ ?_ ?_ ?_ ?_ ?_
  · exact H2FOutInv.upd12 _ hI
  · intro j σ1 r1 hj h12 hI1
    refine (h2q3crFlatOuter_round hsw hZl hZ hRt hSv hfr hroom j hj σ1 r1 h12 hI1).mono le_rfl ?_
    rintro σ' r' ⟨h1, h2⟩
    exact ⟨h1, h2⟩
  · intro σ1 r1 h12 hI1
    exact ⟨h12, hI1⟩
  · intro j σ1 r1 hj h12 hI1
    have : σ1.loc 8 = n := hI1.2.1
    exact ⟨trivial, by simpa [Expr.val] using this, reads_reg (by decide)⟩
  · exact le_trans (by exact_mod_cast hnS) hsw
  · have h1 := h2q3cr_sum_range (f := fun z => (S z).length) Z
    rw [hZl] at h1
    have h2 := h2q3crAF_len S Z
    simp only [Expr.cost]
    have h3 : ∑ j ∈ Finset.range n, (1 + (40+((S (Z[j]?.getD 0)).length*(1+40+7)+1+5)) + 7) =
        ∑ j ∈ Finset.range n, (54 + 48*(S (Z[j]?.getD 0)).length) :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [h3, Finset.sum_add_distrib, ← Finset.mul_sum, h1, ← h2]
    simp; omega

def h2q3crFlatEpi : Stmt :=
  .set 18 (v 10 +' k 3 *' v 11) ;; .store (v 2) (v 18) ;; .store (v 2 +' k 1) (v 3) ;;
  .store (v 2 +' k 2) (v 11) ;; .store (v 2 +' k 3) (v 10) ;; .set 0 (v 2)

theorem h2q3crFlatEpi_iends {fr ro N : ℕ} (hsw : (lim.space : ℤ) ≤ lim.word)
    (hroom : fr+4+3*N ≤ lim.space) (σ : State) (rr : Set ℤ) (h2 : σ.loc 2 = fr)
    (h3 : σ.loc 3 = ro) (h10 : σ.loc 10 = ((fr+4 : ℕ) : ℤ)) (h11 : σ.loc 11 = N) :
    IEnds lim P d h2q3crFlatEpi σ rr 60 fun σ' r' =>
      σ'.loc 0 = fr ∧ (∀ z, z < fr → σ'.mem z = σ.mem z) ∧ (∀ z, fr+4 ≤ z → σ'.mem z = σ.mem z) ∧
      σ'.mem fr = ((fr+4+3*N : ℕ) : ℤ) ∧ σ'.mem (fr+1) = ro ∧ σ'.mem (fr+2) = N ∧
      σ'.mem (fr+3) = ((fr+4 : ℕ) : ℤ) ∧ rr ⊆ r' ∧ ((fr : ℕ) : ℤ) ∈ r' ∧
      ((fr+1 : ℕ) : ℤ) ∈ r' ∧ ((fr+2 : ℕ) : ℤ) ∈ r' ∧ ((fr+3 : ℕ) : ℤ) ∈ r' := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  unfold h2q3crFlatEpi
  refine IEnds.h2crSetE (z := ((fr+4+3*N : ℕ) : ℤ)) (ESR.addN (a := v 10) (b := k 3 *' v 11)
    (za := fr+4) (zb := 3*N) (ESR.var h10) (ESR.mulN (a := k 3) (b := v 11) (za := 3) (zb := N)
      (ESR.const (by omega)) (ESR.var h11) (hW _ (by omega))) (hW _ (by omega)))
    (by simp only [Expr.cost]; omega) ?_
  set σ1 : State := { σ with loc := Function.update σ.loc 18 ((fr+4+3*N : ℕ) : ℤ) } with hσ1
  have g2 : σ1.loc 2 = fr := by simp [hσ1, Function.update_apply, h2]
  have g3 : σ1.loc 3 = ro := by simp [hσ1, Function.update_apply, h3]
  have g10 : σ1.loc 10 = ((fr+4 : ℕ) : ℤ) := by simp [hσ1, Function.update_apply, h10]
  have g11 : σ1.loc 11 = N := by simp [hσ1, Function.update_apply, h11]
  have g18 : σ1.loc 18 = ((fr+4+3*N : ℕ) : ℤ) := by simp [hσ1]
  refine IEnds.h2crStore (b := fr) (z := ((fr+4+3*N : ℕ) : ℤ)) (ESR.var g2) (ESR.var g18)
    (by omega) (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crStore (b := fr+1) (z := (ro : ℤ)) (ESR.addN (a := v 2) (b := k 1) (za := fr)
    (zb := 1) (ESR.var g2) (ESR.const (by omega)) (hW _ (by omega))) (ESR.var g3)
    (by omega) (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crStore (b := fr+2) (z := (N : ℤ)) (ESR.addN (a := v 2) (b := k 2) (za := fr)
    (zb := 2) (ESR.var g2) (ESR.const (by omega)) (hW _ (by omega))) (ESR.var g11)
    (by omega) (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crStore (b := fr+3) (z := ((fr+4 : ℕ) : ℤ)) (ESR.addN (a := v 2) (b := k 3)
    (za := fr) (zb := 3) (ESR.var g2) (ESR.const (by omega)) (hW _ (by omega))) (ESR.var g10)
    (by omega) (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crSetLast (z := (fr : ℤ)) (ESR.var (z := (fr : ℤ)) g2) (by simp only [Expr.cost]; omega) ?_
  simp only [Function.update_apply]
  refine ⟨by simp, ?_, ?_, by simp, by simp, by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    simp [hσ1, Function.update_apply]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · intro z hz
    simp [hσ1, Function.update_apply]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · intro q hq; simp [hq]
  all_goals simp

/-- The postcondition of the whole flatten stage. -/
def H2FPost (mem : ℕ → ℤ) (live : Set ℤ) (fr ro : ℕ) (F : List (ℕ × ℕ)) :
    State → Set ℤ → Prop := fun σ' r' =>
  σ'.loc 0 = fr ∧ live ⊆ r' ∧ (∀ z < fr, σ'.mem z = mem z) ∧
  σ'.mem fr = ((fr+4+3*F.length : ℕ) : ℤ) ∧ σ'.mem (fr+1) = ro ∧ σ'.mem (fr+2) = F.length ∧
  σ'.mem (fr+3) = ((fr+4 : ℕ) : ℤ) ∧ ((fr : ℕ) : ℤ) ∈ r' ∧ ((fr+1 : ℕ) : ℤ) ∈ r' ∧
  ((fr+2 : ℕ) : ℤ) ∈ r' ∧ ((fr+3 : ℕ) : ℤ) ∈ r' ∧
  Seg σ'.mem (fr+4) (h2q3crTabN F) ∧ ∀ c' < 3*F.length, ((fr+4+c' : ℕ) : ℤ) ∈ r'

set_option maxHeartbeats 16000000 in
theorem h2q3crFlatMain_iends {mem : ℕ → ℤ} {live : Set ℤ} {fr ro ordT rOff n : ℕ} {Z : List ℕ}
    {S : ℕ → List ℕ} {ptr : ℕ → ℕ} (hsw : (lim.space : ℤ) ≤ lim.word)
    (hZl : Z.length = n)
    (hZ : ∀ i < n, mem (ordT+i) = (Z[i]?.getD 0 : ℕ) ∧ ordT+i < fr ∧ ((ordT+i : ℕ) : ℤ) ∈ live)
    (hRt : ∀ z ∈ Z, mem (rOff+2*z) = ptr z ∧ rOff+2*z+1 < fr ∧ ((rOff+2*z : ℕ) : ℤ) ∈ live ∧
      ((rOff+2*z+1 : ℕ) : ℤ) ∈ live ∧ mem (rOff+2*z+1) = ((S z).length : ℕ))
    (hSv : ∀ z ∈ Z, ∀ kk < (S z).length, mem (ptr z+kk) = (S z)[kk]?.getD 0 ∧ ptr z+kk < fr ∧
      ((ptr z+kk : ℕ) : ℤ) ∈ live)
    (hroom : fr+4+3*(h2q3crAF S Z).length ≤ lim.space) (hnS : n ≤ lim.space)
    (σ : State) (hm : σ.mem = mem) (h2 : σ.loc 2 = fr) (h3 : σ.loc 3 = ro) (h4 : σ.loc 4 = ordT)
    (h8 : σ.loc 8 = n) (h9 : σ.loc 9 = rOff) (h10 : σ.loc 10 = ((fr+4 : ℕ) : ℤ))
    (h11 : σ.loc 11 = 0) :
    IEnds lim P d (Stmt.for 12 (v 8) h2q3crFlatBody ;; h2q3crFlatEpi) σ live
      (54*n+48*(h2q3crAF S Z).length+66) (H2FPost mem live fr ro (h2q3crAF S Z)) := by
  have hloop := h2q3crFlatLoop_iends (P := P) (d := d) (c := σ.loc) (T := fr+4) hsw hZl hZ hRt hSv
    le_rfl (by omega) hnS σ live
    ⟨h4, h8, h9, h10, by simp [h11, h2q3crAF], subset_rfl, fun x hx => by rw [hm],
     fun i hi => by simp [h2q3crTabN, h2q3crAF] at hi,
     fun c' hc' => by simp [h2q3crAF] at hc', fun x _ _ _ _ _ _ _ => rfl⟩
  refine IEnds.seq _ hloop ?_ (by omega)
  rintro σ1 r1 ⟨h12, o4, o8, o9, o10, o11, oL, oM, oSeg, oR, oK⟩
  have hT : Z.take n = Z := by rw [← hZl, List.take_length]
  rw [hT] at o11 oSeg oR
  have e2 : σ1.loc 2 = fr := (oK 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans h2
  have e3 : σ1.loc 3 = ro := (oK 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans h3
  have hE := h2q3crFlatEpi_iends (P := P) (d := d) (fr := fr) (ro := ro) (N := (h2q3crAF S Z).length)
    hsw hroom σ1 r1 e2 e3 o10 o11
  refine hE.mono (by omega) ?_
  rintro σ' r' ⟨q0, qA, qB, q1, q2, q3, q4, q5, q6, q7, q8, q9⟩
  refine ⟨q0, oL.trans q5, fun z hz => (qA z hz).trans (oM z hz), q1, q2, q3, q4, q6, q7, q8, q9, ?_, ?_⟩
  · intro i hi
    rw [qB _ (by omega)]
    exact oSeg i hi
  · intro c' hc'
    exact q5 (oR c' hc')

def h2q3crFlatTime (n N : ℕ) : ℕ := 54*n+48*N+300

set_option maxHeartbeats 16000000 in
theorem h2q3crFlat_iends {mem : ℕ → ℤ} {live : Set ℤ} {b r fr ro rd ra ctx ordT rOff n : ℕ}
    {Z : List ℕ} {S : ℕ → List ℕ} {ptr : ℕ → ℕ} (hsw : (lim.space : ℤ) ≤ lim.word)
    (hZl : Z.length = n)
    (hZ : ∀ i < n, mem (ordT+i) = (Z[i]?.getD 0 : ℕ) ∧ ordT+i < fr ∧ ((ordT+i : ℕ) : ℤ) ∈ live)
    (hRt : ∀ z ∈ Z, mem (rOff+2*z) = ptr z ∧ rOff+2*z+1 < fr ∧ ((rOff+2*z : ℕ) : ℤ) ∈ live ∧
      ((rOff+2*z+1 : ℕ) : ℤ) ∈ live ∧ mem (rOff+2*z+1) = ((S z).length : ℕ))
    (hSv : ∀ z ∈ Z, ∀ kk < (S z).length, mem (ptr z+kk) = (S z)[kk]?.getD 0 ∧ ptr z+kk < fr ∧
      ((ptr z+kk : ℕ) : ℤ) ∈ live)
    (hroom : fr+4+3*(h2q3crAF S Z).length ≤ lim.space) (hnS : n ≤ lim.space)
    (hr2 : r+2 < fr) (hro : ro+4 < fr) (hrd : rd+1 < fr) (hra : ra+1 < fr) (hctx : ctx+10 < fr)
    (m1 : mem (r+1) = ro) (l1 : ((r+1 : ℕ) : ℤ) ∈ live)
    (m2 : mem (r+2) = ordT) (l2 : ((r+2 : ℕ) : ℤ) ∈ live)
    (m3 : mem (ro+1) = rd) (l3 : ((ro+1 : ℕ) : ℤ) ∈ live)
    (m4 : mem (rd+1) = ra) (l4 : ((rd+1 : ℕ) : ℤ) ∈ live)
    (m5 : mem (ra+1) = ctx) (l5 : ((ra+1 : ℕ) : ℤ) ∈ live)
    (m6 : mem (ctx+10)-mem (ctx+9) = n) (l6 : ((ctx+9 : ℕ) : ℤ) ∈ live)
    (l6' : ((ctx+10 : ℕ) : ℤ) ∈ live)
    (m7 : mem (ro+4) = rOff) (l7 : ((ro+4 : ℕ) : ℤ) ∈ live) :
    IEnds lim P d h2q3crFlatProg ⟨frame [(b : ℤ),(r : ℤ),(fr : ℤ)], mem⟩ live
      (h2q3crFlatTime n (h2q3crAF S Z).length) (H2FPost mem live fr ro (h2q3crAF S Z)) := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  have hnS' := hnS
  unfold h2q3crFlatProg h2q3crFlatTime
  refine IEnds.h2crLd (x := 3) (z := r+1) (w := (ro : ℤ)) (by simp [Expr.val, Op.eval, frame, Function.update_apply])
    (by lp_side []) (by omega) m1 (by decide) l1 (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crLd (x := 4) (z := r+2) (w := (ordT : ℤ)) (by simp [Expr.val, Op.eval, frame, Function.update_apply]; try (push_cast; ring))
    (by lp_side []) (by omega) (by simpa [Function.update_apply] using m2) (by decide) l2 (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crLd (x := 5) (z := ro+1) (w := (rd : ℤ)) (by simp [Expr.val, Op.eval, frame, Function.update_apply]; try (push_cast; ring))
    (by lp_side []) (by omega) (by simpa [Function.update_apply] using m3) (by decide) l3 (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crLd (x := 6) (z := rd+1) (w := (ra : ℤ)) (by simp [Expr.val, Op.eval, frame, Function.update_apply]; try (push_cast; ring))
    (by lp_side []) (by omega) (by simpa [Function.update_apply] using m4) (by decide) l4 (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crLd (x := 7) (z := ra+1) (w := (ctx : ℤ)) (by simp [Expr.val, Op.eval, frame, Function.update_apply]; try (push_cast; ring))
    (by lp_side []) (by omega) (by simpa [Function.update_apply] using m5) (by decide) l5 (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crSetE (z := (n : ℤ)) (ESR.h2crTo (ESR.sub
    (ESR.h2crLoadAdd (a := ctx) (by simp [frame, Function.update_apply]) (by omega) (hW _ (by omega)) (by omega)
      (by simp [Function.update_apply]) l6')
    (ESR.h2crLoadAdd (a := ctx) (by simp [frame, Function.update_apply]) (by omega) (hW _ (by omega)) (by omega)
      (by simp [Function.update_apply]) l6)
    (by rw [m6]; rw [abs_of_nonneg (by positivity)]; exact hW _ hnS)) m6)
    (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crLd (x := 9) (z := ro+4) (w := (rOff : ℤ)) (by simp [Expr.val, Op.eval, frame, Function.update_apply]; try (push_cast; ring))
    (by lp_side []) (by omega) (by simpa [Function.update_apply] using m7) (by decide) l7 (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crSetE (z := ((fr+4 : ℕ) : ℤ)) (ESR.addN (a := v 2) (b := k 4) (za := fr) (zb := 4)
    (ESR.var (by simp [frame, Function.update_apply])) (ESR.const (by omega)) (hW _ (by omega)))
    (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crSetE (z := 0) (ESR.const (by omega)) (by simp only [Expr.cost]; omega) ?_
  refine (h2q3crFlatMain_iends (P := P) (d := d) hsw hZl hZ hRt hSv hroom hnS _ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_).mono
    (by simp only [Expr.cost]; omega) (fun _ _ h => h)
  all_goals simp [frame, Function.update_apply]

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
# H2 / Q3, c1' `jobs`, JA (`plan_of`): the leaf procedures

* `ceil(a, b) = (a+b-1)/b` (`0` for `b = 0`) by counting.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- `shape(tb, len, e0, keys, out)`: frame `[tb, len, e0, keys, out, e, rows, inner, cols, p, d, R, C]`.
Writes `[e, d, R, C]` at `out`. -/
def h2q3cjpShapeBody : Stmt :=
  .ite (v 2 <' v 1) (.set 5 (v 2)) (.set 5 (k 0)) ;;
  .set 6 (M (v 0 +' k 3 *' v 5)) ;; .set 7 (M (v 0 +' k 3 *' v 5 +' k 1)) ;;
  .set 8 (M (v 0 +' k 3 *' v 5 +' k 2)) ;;
  .set 9 (v 7) ;; .set 10 (k 1) ;; .set 11 (v 6) ;; .set 12 (v 8) ;;
  .ite (k 1 <' v 7)
    (.while (v 9 <' v 3 +' k 1)
      (.set 9 (v 9 *' v 7) ;; .set 10 (v 10 +' k 1) ;; .set 11 (v 11 *' v 6) ;;
        .set 12 (v 12 *' v 8))) .skip ;;
  .store (v 4) (v 5) ;; .store (v 4 +' k 1) (v 10) ;; .store (v 4 +' k 2) (v 11) ;;
  .store (v 4 +' k 3) (v 12)

/-- `ceil(a, b)`: frame `[a, b, acc, q]`. -/
def h2q3cjpCeilBody : Stmt :=
  .set 2 (k 0) ;; .set 3 (k 0) ;;
  .ite (k 0 <' v 1) (.while (v 2 <' v 0) (.set 2 (v 2 +' v 1) ;; .set 3 (v 3 +' k 1))) .skip ;;
  .set 0 (v 3)

theorem h2q3cjp_nchunk {L C j : ℕ} (hC : 0 < C) : j < (L+C-1)/C ↔ j*C < L := by
  rw [← Nat.succ_le_iff,Nat.le_div_iff_mul_le hC,Nat.succ_mul]
  omega

theorem h2q3cjp_nchunk_mul {L C : ℕ} (hC : 0 < C) : L ≤ (L+C-1)/C*C := by
  have := Nat.div_add_mod (L+C-1) C
  have := Nat.mod_lt (L+C-1) hC
  have e : (L+C-1)/C*C = C*((L+C-1)/C) := Nat.mul_comm _ _
  omega


section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3cjp_ltC {σ : State} {r : Set ℤ} {a b : Expr} {za zb : ℤ} (ha : ESR lim σ r a za)
    (hb : ESR lim σ r b zb) :
    Cond.Safe lim σ (a <' b) ∧ (Cond.Holds σ (a <' b) ↔ za < zb) ∧
      OracleNativeConditionReads σ r (a <' b) :=
  ⟨⟨ha.1,hb.1⟩,by simp only [Cond.Holds,ha.2.1,hb.2.1],⟨ha.2.2,hb.2.2⟩⟩

/-- The counting loop of `ceil`. -/
theorem h2q3cjp_ceilLoop_iends {σ : State} {r : Set ℤ} {a b : ℕ} (hb : 0 < b)
    (h100 : (100 : ℤ) ≤ lim.word) (hw : ((a+b : ℕ) : ℤ) ≤ lim.word)
    (l0 : σ.loc 0 = a) (l1 : σ.loc 1 = b) (l2 : σ.loc 2 = 0) (l3 : σ.loc 3 = 0) :
    IEnds lim P d (.while (v 2 <' v 0) (.set 2 (v 2 +' v 1) ;; .set 3 (v 3 +' k 1))) σ r
      (12*((a+b-1)/b)+4) fun σ' r' =>
      σ'.loc 0 = a ∧ σ'.loc 3 = (((a+b-1)/b : ℕ) : ℤ) ∧ σ'.mem = σ.mem ∧ r' = r := by
  refine IEnds.mono (T := ((a+b-1)/b)*(Cond.cost (v 2 <' v 0)+1+8)+(Cond.cost (v 2 <' v 0)+1))
    (IEnds.while (lim := lim) (P := P) (d := d) (c := v 2 <' v 0)
      (s := .set 2 (v 2 +' v 1) ;; .set 3 (v 3 +' k 1))
      (fun i σ' r' => σ'.loc 0 = a ∧ σ'.loc 1 = b ∧ σ'.loc 2 = ((i*b : ℕ) : ℤ) ∧
        σ'.loc 3 = (i : ℤ) ∧ σ'.mem = σ.mem ∧ r' = r) ((a+b-1)/b) 8
      ⟨l0, l1, by simp [l2], by simp [l3], rfl, rfl⟩ ?_ ?_) (by simp [Cond.cost, Expr.cost]; omega)
    (fun _ _ h => h)
  · rintro i σ1 r1 hi ⟨e0, e1, e2, e3, em, hr⟩
    have hlt : i*b < a := (h2q3cjp_nchunk hb).1 hi
    have hnb := h2q3cjp_nchunk_mul (L := a) hb
    have hib : (i+1)*b ≤ a+b-1 := by
      have := (Nat.le_div_iff_mul_le hb).1 (Nat.succ_le_of_lt hi); simpa using this
    have hw1 : (((i+1)*b : ℕ) : ℤ) ≤ lim.word :=
      le_trans (by exact_mod_cast (by omega : (i+1)*b ≤ a+b)) hw
    have hw2 : ((i+1 : ℕ) : ℤ) ≤ lim.word := by
      have : i+1 ≤ (i+1)*b := Nat.le_mul_of_pos_right _ hb
      exact le_trans (by exact_mod_cast this) hw1
    have hc := h2q3cjp_ltC (lim := lim) (r := r1) (ESR.var e2) (ESR.var e0)
    refine ⟨hc.1, hc.2.1.2 (by exact_mod_cast hlt), hc.2.2, ?_⟩
    have hs1 : ESR lim σ1 r1 (v 2 +' v 1) (((i+1)*b : ℕ) : ℤ) := by
      have := ESR.addN (lim := lim) (σ := σ1) (r := r1) (ESR.var e2 : ESR lim σ1 r1 (v 2) ((i*b : ℕ) : ℤ))
        (ESR.var e1 : ESR lim σ1 r1 (v 1) (b : ℤ)) (by
          have : i*b+b = (i+1)*b := by ring
          rw [this]; exact hw1)
      rw [show i*b+b = (i+1)*b by ring] at this; exact this
    refine IEnds.setG hs1 (by simp [Expr.cost]) ?_
    intro σ2 f2 fo fm
    have hs2 : ESR lim σ2 r1 (v 3 +' k 1) ((i+1 : ℕ) : ℤ) := by
      have := ESR.addN (lim := lim) (σ := σ2) (r := r1) (ESR.var (by rw [fo 3 (by norm_num), e3]) :
        ESR lim σ2 r1 (v 3) (i : ℤ)) (ESR.const (n := 1) (by omega) : ESR lim σ2 r1 (k 1) ((1 : ℕ) : ℤ))
        hw2
      exact this
    refine IEnds.set hs2.1 hs2.2.2 (by simp [Expr.cost]) ?_
    rw [hs2.2.1]
    refine ⟨?_, ?_, ?_, ?_, ?_, hr⟩ <;> simp [Function.update_apply, fo, f2, fm, e0, e1, e3, em]
  · rintro σ1 r1 ⟨e0, e1, e2, e3, em, hr⟩
    have hnb := h2q3cjp_nchunk_mul (L := a) hb
    have hc := h2q3cjp_ltC (lim := lim) (r := r1) (ESR.var e2) (ESR.var e0)
    refine ⟨hc.1, ?_, hc.2.2, e0, by simpa using e3, em, hr⟩
    rw [hc.2.1]
    have : ¬ (((a+b-1)/b*b : ℕ) : ℤ) < a := by
      have : a ≤ (a+b-1)/b*b := hnb
      exact not_lt.2 (by exact_mod_cast this)
    exact this

theorem h2q3cjp_ceil_imeets {p a b : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    (hp : P[p]? = some h2q3cjpCeilBody) (h100 : (100 : ℤ) ≤ lim.word)
    (hw : ((a+b : ℕ) : ℤ) ≤ lim.word) :
    IMeets lim P p d [(a : ℤ),(b : ℤ)] μ r (12*((a+b-1)/b)+40)
      (fun ret μ' r' => ret = (((a+b-1)/b : ℕ) : ℤ) ∧ μ' = μ ∧ r' = r) := by
  refine IMeets.of_body hp ?_
  unfold h2q3cjpCeilBody
  have c0 : ((0 : ℕ) : ℤ) ≤ lim.word := by omega
  refine IEnds.setG (ESR.const (n := 0) (by omega)) (by simp [Expr.cost]) ?_
  intro σ1 f1 fo1 fm1
  refine IEnds.setG (ESR.const (n := 0) (by omega)) (by simp [Expr.cost]) ?_
  intro σ2 f2 fo2 fm2
  have g0 : σ2.loc 0 = a := by rw [fo2 0 (by norm_num), fo1 0 (by norm_num)]; simp [frame]
  have g1 : σ2.loc 1 = b := by rw [fo2 1 (by norm_num), fo1 1 (by norm_num)]; simp [frame]
  have g2 : σ2.loc 2 = 0 := by rw [fo2 2 (by norm_num)]; simp [f1]
  have g3 : σ2.loc 3 = 0 := by simp [f2]
  have gm : σ2.mem = μ := by rw [fm2, fm1]
  refine IEnds.seq (Q₁ := fun σ' r' => σ'.loc 3 = (((a+b-1)/b : ℕ) : ℤ) ∧ σ'.mem = μ ∧ r' = r)
    (12*((a+b-1)/b)+8) ?_ ?_ (by simp only [Expr.cost]; omega)
  · have hc : Cond.Safe lim σ2 (k 0 <' v 1) ∧ (Cond.Holds σ2 (k 0 <' v 1) ↔ ((0 : ℕ) : ℤ) < b) ∧
        OracleNativeConditionReads σ2 r (k 0 <' v 1) :=
      h2q3cjp_ltC (ESR.const (n := 0) (by omega)) (ESR.var g1)
    refine IEnds.ite hc.1 hc.2.2 (fun h => ?_) (fun h => ?_) (by simp [Cond.cost, Expr.cost])
    · have hb : 0 < b := by
        have := hc.2.1.1 h; exact_mod_cast this
      refine (h2q3cjp_ceilLoop_iends (P := P) (d := d) hb h100 hw g0 g1 g2 g3).mono ?_ ?_
      · simp [Cond.cost, Expr.cost]
      · rintro σ' r' ⟨a0, a3, am, ar⟩
        exact ⟨a3, am.trans gm, ar⟩
    · have hb : b = 0 := by
        have : ¬ ((0 : ℕ) : ℤ) < b := fun h' => h (hc.2.1.2 h')
        have : b ≤ 0 := by exact_mod_cast not_lt.1 this
        omega
      subst hb
      refine IEnds.skip ?_
      refine ⟨?_, gm, rfl⟩
      simp [g3]
  · rintro σ3 r3 ⟨a3, am, ar⟩
    have e3 : ESR lim σ3 r3 (v 3) _ := ESR.var a3
    refine IEnds.set e3.1 e3.2.2 (by simp only [Expr.cost]; omega) ?_
    refine ⟨by simp [Expr.val, a3], ?_, ?_⟩
    · simp [am, gm]
    · exact ar

theorem h2q3cjp_loc {σ σ' : State} {x y : ℕ} {z : ℤ} (fo : ∀ y, y ≠ x → σ'.loc y = σ.loc y)
    (h : σ.loc y = z) (hy : y ≠ x) : σ'.loc y = z := by rw [fo y hy, h]

/-- The depth loop of `shape`: registers `3 keys, 6 rows, 7 inner, 8 cols`, `9 p, 10 d, 11 R, 12 C`. -/
theorem h2q3cjp_shapeLoop_iends {σ : State} {r : Set ℤ} {keys rows inner cols : ℕ}
    (hin : 2 ≤ inner) (h100 : (100 : ℤ) ≤ lim.word)
    (hP : ((inner*(keys+1) : ℕ) : ℤ) ≤ lim.word)
    (hR : ∀ j ≤ Nat.log inner keys, ((rows^(j+1) : ℕ) : ℤ) ≤ lim.word)
    (hC : ∀ j ≤ Nat.log inner keys, ((cols^(j+1) : ℕ) : ℤ) ≤ lim.word)
    (l3 : σ.loc 3 = keys) (l6 : σ.loc 6 = rows) (l7 : σ.loc 7 = inner) (l8 : σ.loc 8 = cols)
    (l9 : σ.loc 9 = inner) (l10 : σ.loc 10 = 1) (l11 : σ.loc 11 = rows) (l12 : σ.loc 12 = cols) :
    IEnds lim P d (.while (v 9 <' v 3 +' k 1)
      (.set 9 (v 9 *' v 7) ;; .set 10 (v 10 +' k 1) ;; .set 11 (v 11 *' v 6) ;;
        .set 12 (v 12 *' v 8))) σ r (22*(Nat.log inner keys)+6) fun σ' r' =>
      (∀ y, y ≠ 9 → y ≠ 10 → y ≠ 11 → y ≠ 12 → σ'.loc y = σ.loc y) ∧
      σ'.loc 10 = ((Nat.log inner keys+1 : ℕ) : ℤ) ∧
      σ'.loc 11 = ((rows^(Nat.log inner keys+1) : ℕ) : ℤ) ∧
      σ'.loc 12 = ((cols^(Nat.log inner keys+1) : ℕ) : ℤ) ∧ σ'.mem = σ.mem ∧ r' = r := by
  set n := Nat.log inner keys with hn
  have hin1 : 1 < inner := by omega
  refine IEnds.mono (T := n*(Cond.cost (v 9 <' v 3 +' k 1)+1+16)+(Cond.cost (v 9 <' v 3 +' k 1)+1))
    (IEnds.while (lim := lim) (P := P) (d := d) (c := v 9 <' v 3 +' k 1)
      (s := .set 9 (v 9 *' v 7) ;; .set 10 (v 10 +' k 1) ;; .set 11 (v 11 *' v 6) ;;
        .set 12 (v 12 *' v 8))
      (fun i σ' r' => (∀ y, y ≠ 9 → y ≠ 10 → y ≠ 11 → y ≠ 12 → σ'.loc y = σ.loc y) ∧
        σ'.loc 9 = ((inner^(i+1) : ℕ) : ℤ) ∧ σ'.loc 10 = ((i+1 : ℕ) : ℤ) ∧
        σ'.loc 11 = ((rows^(i+1) : ℕ) : ℤ) ∧ σ'.loc 12 = ((cols^(i+1) : ℕ) : ℤ) ∧
        σ'.mem = σ.mem ∧ r' = r) n 16
      ⟨fun _ _ _ _ _ => rfl, by simp [l9], by simp [l10], by simp [l11], by simp [l12], rfl, rfl⟩ ?_ ?_)
    (by simp [Cond.cost, Expr.cost]; omega) (fun _ _ h => h)
  · rintro i σ1 r1 hi ⟨hF, e9, e10, e11, e12, em, hr⟩
    have e3 : σ1.loc 3 = keys := by rw [hF 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact l3
    have e6 : σ1.loc 6 = rows := by rw [hF 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact l6
    have e7 : σ1.loc 7 = inner := by rw [hF 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact l7
    have e8 : σ1.loc 8 = cols := by rw [hF 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact l8
    have hi' : i+1 ≤ n := hi
    have hkey : inner^(i+1) ≤ keys := Nat.pow_le_of_le_log (by
      intro h0; rw [h0] at hn; simp at hn; omega) hi'
    have hkw : (keys : ℤ) + 1 ≤ lim.word := by
      have : keys+1 ≤ inner*(keys+1) := Nat.le_mul_of_pos_left _ (by omega)
      exact le_trans (by exact_mod_cast this) hP
    have hpw : ((inner^(i+1)*inner : ℕ) : ℤ) ≤ lim.word := by
      have : inner^(i+1)*inner ≤ inner*(keys+1) := by nlinarith
      exact le_trans (by exact_mod_cast this) hP
    have hK : ESR lim σ1 r1 (v 3 +' k 1) ((keys+1 : ℕ) : ℤ) :=
      ESR.addN (ESR.var e3 : ESR lim σ1 r1 (v 3) (keys : ℤ)) (ESR.const (n := 1) (by omega) :
        ESR lim σ1 r1 (k 1) ((1 : ℕ) : ℤ)) (by exact_mod_cast hkw)
    have hc := h2q3cjp_ltC (lim := lim) (r := r1) (ESR.var e9) hK
    refine ⟨hc.1, hc.2.1.2 (by exact_mod_cast Nat.lt_succ_of_le hkey), hc.2.2, ?_⟩
    have hs9 : ESR lim σ1 r1 (v 9 *' v 7) ((inner^(i+1)*inner : ℕ) : ℤ) :=
      ESR.mulN (ESR.var e9 : ESR lim σ1 r1 (v 9) ((inner^(i+1) : ℕ) : ℤ))
        (ESR.var e7 : ESR lim σ1 r1 (v 7) (inner : ℤ)) hpw
    refine IEnds.setG hs9 (by simp [Expr.cost]) ?_
    intro σ2 f2 fo2 fm2
    have hs10 : ESR lim σ2 r1 (v 10 +' k 1) ((i+1+1 : ℕ) : ℤ) :=
      ESR.addN (ESR.var (by rw [fo2 10 (by norm_num), e10]) : ESR lim σ2 r1 (v 10) ((i+1 : ℕ) : ℤ))
        (ESR.const (n := 1) (by omega) : ESR lim σ2 r1 (k 1) ((1 : ℕ) : ℤ)) (by
          have : i+1+1 ≤ inner*(keys+1) := by
            have h1 : i+1 < inner^(i+1) := Nat.lt_pow_self hin1
            nlinarith
          exact le_trans (by exact_mod_cast this) hP)
    refine IEnds.setG hs10 (by simp [Expr.cost]) ?_
    intro σ3 f3 fo3 fm3
    have hs11 : ESR lim σ3 r1 (v 11 *' v 6) ((rows^(i+1)*rows : ℕ) : ℤ) :=
      ESR.mulN (ESR.var (by rw [fo3 11 (by norm_num), fo2 11 (by norm_num), e11]) :
        ESR lim σ3 r1 (v 11) ((rows^(i+1) : ℕ) : ℤ))
        (ESR.var (by rw [fo3 6 (by norm_num), fo2 6 (by norm_num), e6]) : ESR lim σ3 r1 (v 6) (rows : ℤ))
        (by rw [← pow_succ]; exact hR (i+1) hi')
    refine IEnds.setG hs11 (by simp [Expr.cost]) ?_
    intro σ4 f4 fo4 fm4
    have hs12 : ESR lim σ4 r1 (v 12 *' v 8) ((cols^(i+1)*cols : ℕ) : ℤ) :=
      ESR.mulN (ESR.var (by rw [fo4 12 (by norm_num), fo3 12 (by norm_num), fo2 12 (by norm_num), e12]) :
        ESR lim σ4 r1 (v 12) ((cols^(i+1) : ℕ) : ℤ))
        (ESR.var (by rw [fo4 8 (by norm_num), fo3 8 (by norm_num), fo2 8 (by norm_num), e8]) :
          ESR lim σ4 r1 (v 8) (cols : ℤ))
        (by rw [← pow_succ]; exact hC (i+1) hi')
    refine IEnds.set hs12.1 hs12.2.2 (by simp [Expr.cost]) ?_
    rw [hs12.2.1]
    have g : ∀ y, y ≠ 9 → y ≠ 10 → y ≠ 11 → σ4.loc y = σ1.loc y := fun y h9 h10 h11 => by
      rw [fo4 y h11, fo3 y h10, fo2 y h9]
    have g9 : σ4.loc 9 = ((inner^(i+1)*inner : ℕ) : ℤ) := by
      rw [fo4 9 (by norm_num), fo3 9 (by norm_num), f2]
    have g10 : σ4.loc 10 = ((i+1+1 : ℕ) : ℤ) := by
      rw [fo4 10 (by norm_num), f3]
    have g11 : σ4.loc 11 = ((rows^(i+1)*rows : ℕ) : ℤ) := f4
    have gm : σ4.mem = σ.mem := by rw [fm4, fm3, fm2, em]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hr⟩
    · intro y h9 h10 h11 h12
      simp [Function.update_apply, h12, g y h9 h10 h11, hF y h9 h10 h11 h12]
    · simp [Function.update_apply, g9, pow_succ]
    · simp [Function.update_apply, g10]
    · simp [Function.update_apply, g11, pow_succ]
    · simp [Function.update_apply, pow_succ]
    · simpa using gm
  · rintro σ1 r1 ⟨hF, e9, e10, e11, e12, em, hr⟩
    have e3 : σ1.loc 3 = keys := by rw [hF 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact l3
    have hkey : keys < inner^(n+1) := Nat.lt_pow_succ_log_self hin1 keys
    have hkw : (keys : ℤ) + 1 ≤ lim.word := by
      have : keys+1 ≤ inner*(keys+1) := Nat.le_mul_of_pos_left _ (by omega)
      exact le_trans (by exact_mod_cast this) hP
    have hK : ESR lim σ1 r1 (v 3 +' k 1) ((keys+1 : ℕ) : ℤ) :=
      ESR.addN (ESR.var e3 : ESR lim σ1 r1 (v 3) (keys : ℤ)) (ESR.const (n := 1) (by omega) :
        ESR lim σ1 r1 (k 1) ((1 : ℕ) : ℤ)) (by exact_mod_cast hkw)
    have hc := h2q3cjp_ltC (lim := lim) (r := r1) (ESR.var e9) hK
    refine ⟨hc.1, ?_, hc.2.2, hF, e10, e11, e12, em, hr⟩
    rw [hc.2.1]
    exact not_lt.2 (by exact_mod_cast hkey)

/-- The numbers of `shape`: depth exponent `log_inner keys` (or `0`), `d`, `R`, `C`. -/
def h2q3cjpDep (inner keys : ℕ) : ℕ := if 1 < inner then Nat.log inner keys else 0

theorem h2q3cjp_shape_iends {σ : State} {r : Set ℤ} {tb len e0 keys out e rows inner cols : ℕ}
    (h100 : (100 : ℤ) ≤ lim.word) (hsw : (lim.space : ℤ) ≤ lim.word)
    (l0 : σ.loc 0 = tb) (l1 : σ.loc 1 = len) (l2 : σ.loc 2 = e0) (l3 : σ.loc 3 = keys)
    (l4 : σ.loc 4 = out)
    (he : (e0 < len ∧ e = e0) ∨ (¬ e0 < len ∧ e = 0))
    (hz : tb+3*e+2 < lim.space) (hout : out+3 < lim.space)
    (hlen' : len ≤ lim.space) (hkeys : keys+1 ≤ lim.space)
    (m0 : σ.mem (tb+3*e) = rows) (m1 : σ.mem (tb+3*e+1) = inner) (m2 : σ.mem (tb+3*e+2) = cols)
    (v0 : ((tb+3*e : ℕ) : ℤ) ∈ r) (v1 : ((tb+3*e+1 : ℕ) : ℤ) ∈ r) (v2 : ((tb+3*e+2 : ℕ) : ℤ) ∈ r)
    (hP : ((inner*(keys+1) : ℕ) : ℤ) ≤ lim.word)
    (hR : ∀ j ≤ Nat.log inner keys, ((rows^(j+1) : ℕ) : ℤ) ≤ lim.word)
    (hC : ∀ j ≤ Nat.log inner keys, ((cols^(j+1) : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d h2q3cjpShapeBody σ r (22*(h2q3cjpDep inner keys)+100) fun σ' r' =>
      σ'.mem = Function.update (Function.update (Function.update (Function.update σ.mem out (e : ℤ))
        (out+1) ((h2q3cjpDep inner keys+1 : ℕ) : ℤ)) (out+2)
        ((rows^(h2q3cjpDep inner keys+1) : ℕ) : ℤ)) (out+3)
        ((cols^(h2q3cjpDep inner keys+1) : ℕ) : ℤ) ∧
      r' = insert ((out+3 : ℕ) : ℤ) (insert ((out+2 : ℕ) : ℤ) (insert ((out+1 : ℕ) : ℤ)
        (insert (out : ℤ) r))) := by
  unfold h2q3cjpShapeBody
  have hW : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz =>
    le_trans (by exact_mod_cast hz) hsw
  have hcs : Cond.Safe lim σ (v 2 <' v 1) ∧ (Cond.Holds σ (v 2 <' v 1) ↔ (e0 : ℤ) < len) ∧
      OracleNativeConditionReads σ r (v 2 <' v 1) :=
    h2q3cjp_ltC (ESR.var l2) (ESR.var l1)
  refine IEnds.seq (Q₁ := fun σ' r' => σ'.loc 5 = (e : ℤ) ∧ (∀ y, y ≠ 5 → σ'.loc y = σ.loc y) ∧
    σ'.mem = σ.mem ∧ r' = r) 12 ?_ ?_ (by omega)
  · refine IEnds.ite hcs.1 hcs.2.2 (fun h => ?_) (fun h => ?_) (by simp [Cond.cost, Expr.cost])
    · have h' : e0 < len := by have := hcs.2.1.1 h; exact_mod_cast this
      have he' : e = e0 := by rcases he with ⟨_, h2⟩ | ⟨h2, _⟩ <;> omega
      have el2 : ESR lim σ r (v 2) (e0 : ℤ) := ESR.var l2
      refine IEnds.set el2.1 el2.2.2 (by simp [Expr.cost]) ?_
      refine ⟨by simp [Expr.val, l2, he'], fun y hy => by simp [Function.update_apply, hy], rfl, rfl⟩
    · have h' : ¬ e0 < len := fun h2 => h (hcs.2.1.2 (by exact_mod_cast h2))
      have he' : e = 0 := by rcases he with ⟨h2, _⟩ | ⟨_, h2⟩ <;> omega
      refine IEnds.set (ESR.const (n := 0) (by omega) : ESR lim σ r (k 0) ((0 : ℕ) : ℤ)).1 trivial
        (by simp [Expr.cost]) ?_
      refine ⟨by simp [Expr.val, he'], fun y hy => by simp [Function.update_apply, hy], rfl, rfl⟩
  rintro σ1 r1 ⟨a5, ao, am, rfl⟩
  have a0 : σ1.loc 0 = tb := by rw [ao 0 (by norm_num)]; exact l0
  have a3 : σ1.loc 3 = keys := by rw [ao 3 (by norm_num)]; exact l3
  have a4 : σ1.loc 4 = out := by rw [ao 4 (by norm_num)]; exact l4
  have e1 : ESR lim σ1 r1 (v 0 +' k 3 *' v 5) ((tb+3*e : ℕ) : ℤ) :=
    ESR.addN (ESR.var a0 : ESR lim σ1 r1 (v 0) (tb : ℤ))
      (ESR.mulN (ESR.const (n := 3) (by omega) : ESR lim σ1 r1 (k 3) ((3 : ℕ) : ℤ))
        (ESR.var a5 : ESR lim σ1 r1 (v 5) (e : ℤ)) (hW _ (by omega))) (hW _ (by omega))
  have E1 : ∀ σ' : State, σ'.loc 0 = tb → σ'.loc 5 = e → ESR lim σ' r1 (v 0 +' k 3 *' v 5) ((tb+3*e : ℕ) : ℤ) :=
    fun σ' h0 h5 => ESR.addN (ESR.var h0 : ESR lim σ' r1 (v 0) (tb : ℤ))
      (ESR.mulN (ESR.const (n := 3) (by omega) : ESR lim σ' r1 (k 3) ((3 : ℕ) : ℤ))
        (ESR.var h5 : ESR lim σ' r1 (v 5) (e : ℤ)) (hW _ (by omega))) (hW _ (by omega))
  have E2 : ∀ (σ' : State) (c : ℕ), c ≤ 2 → σ'.loc 0 = tb → σ'.loc 5 = e →
      ESR lim σ' r1 (v 0 +' k 3 *' v 5 +' k c) ((tb+3*e+c : ℕ) : ℤ) :=
    fun σ' c hc h0 h5 => ESR.addN (E1 σ' h0 h5) (ESR.const (n := c) (by omega) : ESR lim σ' r1 (k c) ((c : ℕ) : ℤ))
      (hW _ (by omega))
  refine IEnds.setG (ESR.load (w := (rows : ℤ)) (E1 σ1 a0 a5) (by omega) (by rw [am]; exact m0) v0)
    (by simp [Expr.cost]) ?_
  intro σ2 f2 fo2 fm2
  have b0 := h2q3cjp_loc fo2 a0 (by norm_num)
  have b3 := h2q3cjp_loc fo2 a3 (by norm_num)
  have b4 := h2q3cjp_loc fo2 a4 (by norm_num)
  have b5 := h2q3cjp_loc fo2 a5 (by norm_num)
  have hm2 : σ2.mem = σ.mem := by rw [fm2, am]
  refine IEnds.setG (ESR.load (w := (inner : ℤ)) (E2 σ2 1 (by norm_num) b0 b5) (by omega) (by rw [hm2]; exact m1) v1)
    (by simp [Expr.cost]) ?_
  intro σ3 f3 fo3 fm3
  have c0 := h2q3cjp_loc fo3 b0 (by norm_num)
  have c3 := h2q3cjp_loc fo3 b3 (by norm_num)
  have c4 := h2q3cjp_loc fo3 b4 (by norm_num)
  have c5 := h2q3cjp_loc fo3 b5 (by norm_num)
  have c6 := h2q3cjp_loc fo3 f2 (by norm_num)
  have hm3 : σ3.mem = σ.mem := by rw [fm3, hm2]
  refine IEnds.setG (ESR.load (w := (cols : ℤ)) (E2 σ3 2 (by norm_num) c0 c5) (by omega) (by rw [hm3]; exact m2) v2)
    (by simp [Expr.cost]) ?_
  intro σ4 f4 fo4 fm4
  have d0 := h2q3cjp_loc fo4 c0 (by norm_num)
  have d3 := h2q3cjp_loc fo4 c3 (by norm_num)
  have d4 := h2q3cjp_loc fo4 c4 (by norm_num)
  have d5 := h2q3cjp_loc fo4 c5 (by norm_num)
  have d6 := h2q3cjp_loc fo4 c6 (by norm_num)
  have d7 := h2q3cjp_loc fo4 f3 (by norm_num)
  have hm4 : σ4.mem = σ.mem := by rw [fm4, hm3]
  have d8 : σ4.loc 8 = cols := f4
  have d6' : σ4.loc 6 = rows := d6
  have d7' : σ4.loc 7 = inner := d7
  refine IEnds.setG (ESR.var d7' : ESR lim σ4 r1 (v 7) (inner : ℤ)) (by simp [Expr.cost]) ?_
  intro σ5 f5 fo5 fm5
  refine IEnds.setG (ESR.const (n := 1) (by omega) : ESR lim σ5 r1 (k 1) ((1 : ℕ) : ℤ)) (by simp [Expr.cost]) ?_
  intro σ6 f6 fo6 fm6
  have h6 : σ6.loc 6 = rows := by rw [fo6 6 (by norm_num), fo5 6 (by norm_num), d6']
  refine IEnds.setG (ESR.var h6 : ESR lim σ6 r1 (v 6) (rows : ℤ)) (by simp [Expr.cost]) ?_
  intro σ7 f7 fo7 fm7
  have h8 : σ7.loc 8 = cols := by rw [fo7 8 (by norm_num), fo6 8 (by norm_num), fo5 8 (by norm_num), d8]
  refine IEnds.setG (ESR.var h8 : ESR lim σ7 r1 (v 8) (cols : ℤ)) (by simp [Expr.cost]) ?_
  intro σ8 f8 fo8 fm8
  have hm8 : σ8.mem = σ.mem := by rw [fm8, fm7, fm6, fm5, hm4]
  have k3 : σ8.loc 3 = keys := by
    rw [fo8 3 (by norm_num), fo7 3 (by norm_num), fo6 3 (by norm_num), fo5 3 (by norm_num), d3]
  have k4 : σ8.loc 4 = out := by
    rw [fo8 4 (by norm_num), fo7 4 (by norm_num), fo6 4 (by norm_num), fo5 4 (by norm_num), d4]
  have k5 : σ8.loc 5 = e := by
    rw [fo8 5 (by norm_num), fo7 5 (by norm_num), fo6 5 (by norm_num), fo5 5 (by norm_num), d5]
  have k6 : σ8.loc 6 = rows := by rw [fo8 6 (by norm_num), fo7 6 (by norm_num), h6]
  have k7 : σ8.loc 7 = inner := by
    rw [fo8 7 (by norm_num), fo7 7 (by norm_num), fo6 7 (by norm_num), fo5 7 (by norm_num), d7']
  have k8 : σ8.loc 8 = cols := by rw [fo8 8 (by norm_num), h8]
  have k9 : σ8.loc 9 = inner := by
    rw [fo8 9 (by norm_num), fo7 9 (by norm_num), fo6 9 (by norm_num), f5]
  have k10 : σ8.loc 10 = 1 := by rw [fo8 10 (by norm_num), fo7 10 (by norm_num), f6]; simp
  have k11 : σ8.loc 11 = rows := by rw [fo8 11 (by norm_num), f7]
  have k12 : σ8.loc 12 = cols := f8
  have hmain : ∀ D : ℕ, D = h2q3cjpDep inner keys → IEnds lim P d
      (.ite (k 1 <' v 7)
        (.while (v 9 <' v 3 +' k 1)
          (.set 9 (v 9 *' v 7) ;; .set 10 (v 10 +' k 1) ;; .set 11 (v 11 *' v 6) ;;
            .set 12 (v 12 *' v 8))) .skip) σ8 r1 (22*D+20) fun σ' r' =>
      σ'.loc 4 = out ∧ σ'.loc 5 = e ∧ σ'.loc 10 = ((D+1 : ℕ) : ℤ) ∧
      σ'.loc 11 = ((rows^(D+1) : ℕ) : ℤ) ∧ σ'.loc 12 = ((cols^(D+1) : ℕ) : ℤ) ∧
      σ'.mem = σ.mem ∧ r' = r1 := by
    intro D hD
    have hc := h2q3cjp_ltC (lim := lim) (r := r1) (σ := σ8) (ESR.const (n := 1) (by omega)) (ESR.var k7)
    refine IEnds.ite hc.1 hc.2.2 (fun h => ?_) (fun h => ?_) (by simp [Cond.cost, Expr.cost])
    · have h2 : 2 ≤ inner := by
        have := hc.2.1.1 h; simp at this; omega
      have hD' : D = Nat.log inner keys := by simp [h2q3cjpDep, hD]; omega
      subst hD'
      refine (h2q3cjp_shapeLoop_iends (P := P) (d := d) (σ := σ8) (r := r1) h2 h100 hP hR hC k3 k6 k7 k8
        k9 k10 k11 k12).mono ?_ ?_
      · simp [Cond.cost, Expr.cost]
      · rintro σ' r' ⟨hF, a10, a11, a12, am, ar⟩
        refine ⟨?_, ?_, a10, a11, a12, am.trans hm8, ar⟩
        · rw [hF 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num), k4]
        · rw [hF 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num), k5]
    · have h2 : ¬ 1 < inner := fun h' => h (hc.2.1.2 (by simpa using h'))
      have hD' : D = 0 := by simp [h2q3cjpDep, hD, h2]
      subst hD'
      refine IEnds.skip ⟨k4, k5, by simp [k10], by simp [k11], by simp [k12], hm8, rfl⟩
  refine IEnds.seq (Q₁ := fun σ' r' => σ'.loc 4 = out ∧ σ'.loc 5 = e ∧
      σ'.loc 10 = ((h2q3cjpDep inner keys+1 : ℕ) : ℤ) ∧
      σ'.loc 11 = ((rows^(h2q3cjpDep inner keys+1) : ℕ) : ℤ) ∧
      σ'.loc 12 = ((cols^(h2q3cjpDep inner keys+1) : ℕ) : ℤ) ∧ σ'.mem = σ.mem ∧ r' = r1)
    (22*(h2q3cjpDep inner keys)+20) ?_ ?_ (by simp [Expr.cost])
  · exact (hmain _ rfl)
  rintro σ9 r9 ⟨q4, q5, q10, q11, q12, qm, rfl⟩
  have hAG : ∀ (σ' : State) (r' : Set ℤ), σ'.loc = σ9.loc → ∀ c : ℕ, c ≤ 3 →
      ESR lim σ' r' (v 4 +' k c) ((out+c : ℕ) : ℤ) := fun σ' r' hl c hc =>
    ESR.addN (ESR.var (by rw [hl]; exact q4) : ESR lim σ' r' (v 4) (out : ℤ))
      (ESR.const (n := c) (by omega) : ESR lim σ' r' (k c) ((c : ℕ) : ℤ)) (hW _ (by omega))
  have hVG : ∀ (σ' : State) (r' : Set ℤ), σ'.loc = σ9.loc → ∀ (x : ℕ) (z : ℤ), σ9.loc x = z →
      ESR lim σ' r' (v x) z := fun σ' r' hl x z hz => ESR.var (by rw [hl]; exact hz)
  have hA0 : ESR lim σ9 r9 (v 4) ((out : ℕ) : ℤ) := ESR.var q4
  refine IEnds.storeG hA0 (hVG σ9 r9 rfl 5 e q5) (by omega) (by simp [Expr.cost]) ?_
  intro τ1 l1 m1a m1b
  refine IEnds.storeG (b := out+1) (hAG τ1 (insert ((out : ℕ) : ℤ) r9) l1 1 (by norm_num))
    (hVG τ1 (insert ((out : ℕ) : ℤ) r9) l1 10 _ q10) (by omega) (by simp [Expr.cost]) ?_
  intro τ2 l2 m2a m2b
  have l2' : τ2.loc = σ9.loc := by rw [l2, l1]
  refine IEnds.storeG (b := out+2) (hAG τ2 (insert ((out+1 : ℕ) : ℤ) (insert ((out : ℕ) : ℤ) r9)) l2' 2 (by norm_num))
    (hVG τ2 (insert ((out+1 : ℕ) : ℤ) (insert ((out : ℕ) : ℤ) r9)) l2' 11 _ q11) (by omega) (by simp [Expr.cost]) ?_
  intro τ3 l3 m3a m3b
  have l3' : τ3.loc = σ9.loc := by rw [l3, l2']
  have ea := hAG τ3 (insert ((out+2 : ℕ) : ℤ) (insert ((out+1 : ℕ) : ℤ) (insert ((out : ℕ) : ℤ) r9))) l3' 3 (by norm_num)
  have ee := hVG τ3 (insert ((out+2 : ℕ) : ℤ) (insert ((out+1 : ℕ) : ℤ) (insert ((out : ℕ) : ℤ) r9))) l3' 12 _ q12
  refine IEnds.store ea.1 ee.1 ⟨by rw [ea.2.1]; omega, by rw [ea.2.1]; omega⟩
    ea.2.2 ee.2.2 (by simp [Expr.cost]) ?_
  have eaV : Expr.val τ3 (v 4 +' k 3) = ((out+3 : ℕ) : ℤ) := ea.2.1
  have eeV : Expr.val τ3 (v 12) = ((cols^(h2q3cjpDep inner keys+1) : ℕ) : ℤ) := ee.2.1
  rw [eaV, eeV]
  refine ⟨?_, ?_⟩
  · funext y
    have e3 : ((out+3 : ℕ) : ℤ).toNat = out+3 := Int.toNat_natCast _
    simp only [e3, Function.update_apply]
    by_cases h3 : y = out+3
    · simp [h3]
    by_cases h2 : y = out+2
    · simp [h3, h2, m3a]
    by_cases h1 : y = out+1
    · subst h1
      have := m3b (out+1) (by omega)
      simp [h3, h2, this, m2a]
    by_cases h0 : y = out
    · subst h0
      have := m3b y (by omega)
      have := m2b y (by omega)
      simp [h3, h2, h1, m3b y (by omega), m2b y (by omega), m1a]
    simp [h3, h2, h1, h0, m3b y h2, m2b y h1, m1b y h0, qm]
  · simp [Set.insert_comm]

theorem h2q3cjp_shape_imeets {p tb len e0 keys out e rows inner cols : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    (hp : P[p]? = some h2q3cjpShapeBody)
    (h100 : (100 : ℤ) ≤ lim.word) (hsw : (lim.space : ℤ) ≤ lim.word)
    (he : (e0 < len ∧ e = e0) ∨ (¬ e0 < len ∧ e = 0))
    (hz : tb+3*e+2 < lim.space) (hout : out+3 < lim.space)
    (hlen' : len ≤ lim.space) (hkeys : keys+1 ≤ lim.space)
    (m0 : μ (tb+3*e) = rows) (m1 : μ (tb+3*e+1) = inner) (m2 : μ (tb+3*e+2) = cols)
    (v0 : ((tb+3*e : ℕ) : ℤ) ∈ r) (v1 : ((tb+3*e+1 : ℕ) : ℤ) ∈ r) (v2 : ((tb+3*e+2 : ℕ) : ℤ) ∈ r)
    (hP : ((inner*(keys+1) : ℕ) : ℤ) ≤ lim.word)
    (hR : ∀ j ≤ Nat.log inner keys, ((rows^(j+1) : ℕ) : ℤ) ≤ lim.word)
    (hC : ∀ j ≤ Nat.log inner keys, ((cols^(j+1) : ℕ) : ℤ) ≤ lim.word) :
    IMeets lim P p d [(tb : ℤ),(len : ℤ),(e0 : ℤ),(keys : ℤ),(out : ℤ)] μ r
      (22*(h2q3cjpDep inner keys)+100) fun _ μ' r' =>
      μ' = Function.update (Function.update (Function.update (Function.update μ out (e : ℤ))
        (out+1) ((h2q3cjpDep inner keys+1 : ℕ) : ℤ)) (out+2)
        ((rows^(h2q3cjpDep inner keys+1) : ℕ) : ℤ)) (out+3)
        ((cols^(h2q3cjpDep inner keys+1) : ℕ) : ℤ) ∧
      r' = insert ((out+3 : ℕ) : ℤ) (insert ((out+2 : ℕ) : ℤ) (insert ((out+1 : ℕ) : ℤ)
        (insert (out : ℤ) r))) := by
  refine IMeets.of_body hp ?_
  exact h2q3cjp_shape_iends (σ := ⟨frame [(tb : ℤ),(len : ℤ),(e0 : ℤ),(keys : ℤ),(out : ℤ)], μ⟩)
    h100 hsw (by simp [frame]) (by simp [frame]) (by simp [frame]) (by simp [frame]) (by simp [frame])
    he hz hout hlen' hkeys m0 m1 m2 v0 v1 v2 hP hR hC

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
# H2 / Q3, c1' `jobs`, JA (`plan_of`): the program and its step lemmas

Frame `[b, r, fr]`; the locals (`pS`, `pC` the shape and ceil procedures):
```
3 ro, 4 rowT, 5 rd, 6 ra, 7 cols, 8 ng, 9 grp                  (prologue loads)
fr .. fr+3·len : the menu triples (rows, inner, cols) per entry   (literals)
11 sh = fr+3·len, 12 total, 13 ng' (= ng if 0 < cols else 0)
pass 1, for 14 < ng': 15 e0, 16 keys, 17 cnt, 18 out = sh+6·s ; shape [tb,len,e0,keys,out] ;
   20 R, 21 C, 22 NR = ceil(cnt, R), 23 NC = ceil(cols, C) ; M(out+4) := NR ; M(out+5) := NC ;
   12 += NR·NC
24 jp = sh+6·ng', 25 gt = jp+3·total, 26 rec = gt+4·total, 27 n = 0
pass 2, for 14 < ng': 30 = sh+6·s, 15 NR, 16 NC, 17..20 e,d,R,C ; for 28 < NR: for 29 < NC:
   M(jp+3n..) := [s, rb, cb] ; M(gt+4n..) := [e,d,R,C] ; n += 1
epilogue: M(rec..rec+4) := [rec+5, r, total, jp, gt] ; 0 := rec
```
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The menu triples as literal stores at `fr+3i`. -/
def h2q3cjpMenu : List SelectorArenaMenuAction → ℕ → Stmt
  | [], _ => .skip
  | t :: ts, i => .store (v 2 +' k (3*i)) (k t.rows) ;; .store (v 2 +' k (3*i+1)) (k t.inner) ;;
      .store (v 2 +' k (3*i+2)) (k t.cols) ;; h2q3cjpMenu ts (i+1)

def h2q3cjpP1Body (pS pC len : ℕ) : Stmt :=
  .set 15 (M (v 9 +' k 4 *' v 14 +' k 1)) ;;
  .set 16 (M (v 9 +' k 4 *' v 14 +' k 2)) ;;
  .set 17 (M (v 4 +' k 4 *' v 14 +' k 1)) ;;
  .set 18 (v 11 +' k 6 *' v 14) ;;
  .call pS [v 2, k len, v 15, v 16, v 18] 19 ;;
  .set 20 (M (v 18 +' k 2)) ;;
  .set 21 (M (v 18 +' k 3)) ;;
  .call pC [v 17, v 20] 22 ;;
  .call pC [v 7, v 21] 23 ;;
  .store (v 18 +' k 4) (v 22) ;;
  .store (v 18 +' k 5) (v 23) ;;
  .set 12 (v 12 +' v 22 *' v 23)

def h2q3cjpInner : Stmt :=
  .store (v 24 +' k 3 *' v 27) (v 14) ;;
  .store (v 24 +' k 3 *' v 27 +' k 1) (v 28) ;;
  .store (v 24 +' k 3 *' v 27 +' k 2) (v 29) ;;
  .store (v 25 +' k 4 *' v 27) (v 17) ;;
  .store (v 25 +' k 4 *' v 27 +' k 1) (v 18) ;;
  .store (v 25 +' k 4 *' v 27 +' k 2) (v 19) ;;
  .store (v 25 +' k 4 *' v 27 +' k 3) (v 20) ;;
  .set 27 (v 27 +' k 1)

def h2q3cjpP2Body : Stmt :=
  .set 30 (v 11 +' k 6 *' v 14) ;;
  .set 15 (M (v 30 +' k 4)) ;; .set 16 (M (v 30 +' k 5)) ;;
  .set 17 (M (v 30)) ;; .set 18 (M (v 30 +' k 1)) ;; .set 19 (M (v 30 +' k 2)) ;;
  .set 20 (M (v 30 +' k 3)) ;;
  Stmt.for 28 (v 15) (Stmt.for 29 (v 16) h2q3cjpInner)

def h2q3cjpEpi : Stmt :=
  .store (v 26) (v 26 +' k 5) ;; .store (v 26 +' k 1) (v 1) ;; .store (v 26 +' k 2) (v 12) ;;
  .store (v 26 +' k 3) (v 24) ;; .store (v 26 +' k 4) (v 25) ;; .set 0 (v 26)

def h2q3cjpBody (Mn : H2MMenu) (pS pC : ℕ) : Stmt :=
  .set 3 (M (v 1 +' k 1)) ;; .set 4 (M (v 1 +' k 2)) ;; .set 5 (M (v 3 +' k 1)) ;;
  .set 6 (M (v 5 +' k 1)) ;; .set 7 (M (v 6 +' k 4)) ;; .set 8 (M (v 3 +' k 2)) ;;
  .set 9 (M (v 3 +' k 3)) ;;
  h2q3cjpMenu Mn.tiles 0 ;;
  .set 11 (v 2 +' k (3*Mn.tiles.length)) ;; .set 12 (k 0) ;;
  .ite (k 0 <' v 7) (.set 13 (v 8)) (.set 13 (k 0)) ;;
  Stmt.for 14 (v 13) (h2q3cjpP1Body pS pC Mn.tiles.length) ;;
  .set 24 (v 11 +' k 6 *' v 13) ;; .set 25 (v 24 +' k 3 *' v 12) ;;
  .set 26 (v 25 +' k 4 *' v 12) ;; .set 27 (k 0) ;;
  Stmt.for 14 (v 13) h2q3cjpP2Body ;;
  h2q3cjpEpi

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JA (`plan_of`): step lemmas (expressions, calls, the menu stores)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem ESR.cjpIdx {σ : State} {r : Set ℤ} {a i : ℕ} {A I : ℕ} (c o : ℕ) (ha : σ.loc a = A)
    (hi : σ.loc i = I) (hc : (c : ℤ) ≤ lim.word) (ho : (o : ℤ) ≤ lim.word)
    (hb : ((A+c*I+o : ℕ) : ℤ) ≤ lim.word) :
    ESR lim σ r (v a +' k c *' v i +' k o) ((A+c*I+o : ℕ) : ℤ) := by
  have h1 : ((c*I : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : c*I ≤ A+c*I+o)) hb
  have h2 : ((A+c*I : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : A+c*I ≤ A+c*I+o)) hb
  exact ESR.addN (a := v a +' k c *' v i) (b := k o) (za := A+c*I) (zb := o)
    (ESR.addN (ESR.var ha) (ESR.mulN (ESR.const hc) (ESR.var hi) h1) h2) (ESR.const ho) hb

theorem ESR.cjpIdx0 {σ : State} {r : Set ℤ} {a i : ℕ} {A I : ℕ} (c : ℕ) (ha : σ.loc a = A)
    (hi : σ.loc i = I) (hc : (c : ℤ) ≤ lim.word) (hb : ((A+c*I : ℕ) : ℤ) ≤ lim.word) :
    ESR lim σ r (v a +' k c *' v i) ((A+c*I : ℕ) : ℤ) := by
  have h1 : ((c*I : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : c*I ≤ A+c*I)) hb
  exact ESR.addN (ESR.var ha) (ESR.mulN (ESR.const hc) (ESR.var hi) h1) hb

theorem ESR.cjpOff {σ : State} {r : Set ℤ} {a : ℕ} {A : ℕ} (o : ℕ) (ha : σ.loc a = A)
    (ho : (o : ℤ) ≤ lim.word) (hb : ((A+o : ℕ) : ℤ) ≤ lim.word) :
    ESR lim σ r (v a +' k o) ((A+o : ℕ) : ℤ) :=
  ESR.addN (ESR.var ha) (ESR.const ho) hb

/-- A call, then the rest; the state is arbitrary. -/
theorem IEnds.cjpCall {σ : State} {r : Set ℤ} {T p x : ℕ} {args : List Expr} {vals : List ℤ}
    {T' : ℕ} {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop} {s : Stmt} {Q : State → Set ℤ → Prop}
    (hp : IMeets lim P p (d+1) vals σ.mem r T' R) (ha : ∀ e ∈ args, e.Safe lim σ)
    (hv : args.map (·.val σ) = vals) (hra : ∀ e ∈ args, OracleNativeExpressionReads σ r e)
    (hd : d < lim.depth) (hT : (args.map Expr.cost).sum+2+T' ≤ T)
    (h : ∀ ret μ' r', R ret μ' r' →
      IEnds lim P d s ⟨Function.update σ.loc x ret, μ'⟩ r' (T-((args.map Expr.cost).sum+2+T')) Q) :
    IEnds lim P d (.call p args x ;; s) σ r T Q :=
  IEnds.seq _ (IEnds.call (Q := fun σ' r' => ∃ ret μ', R ret μ' r' ∧
      σ' = ⟨Function.update σ.loc x ret, μ'⟩) hp ha hv hra hd le_rfl
    (fun ret μ' r' hR => ⟨ret, μ', hR, rfl⟩)) (by
      rintro _ r' ⟨ret, μ', hR, rfl⟩
      exact h ret μ' r' hR) hT

theorem h2q3cjp_menu_iends (hsw : (lim.space : ℤ) ≤ lim.word) {fr : ℕ} :
    ∀ (ts : List SelectorArenaMenuAction) (i : ℕ) (σ : State) (r : Set ℤ), σ.loc 2 = fr →
      fr+3*(i+ts.length) ≤ lim.space →
      (∀ t ∈ ts, (t.rows : ℤ) ≤ lim.word ∧ (t.inner : ℤ) ≤ lim.word ∧ (t.cols : ℤ) ≤ lim.word) →
      (3 : ℤ) ≤ lim.word →
      IEnds lim P d (h2q3cjpMenu ts i) σ r (40*ts.length+1) fun σ' r' =>
        σ'.loc = σ.loc ∧ r ⊆ r' ∧ (∀ x, x < fr+3*i → σ'.mem x = σ.mem x) ∧
        (∀ x, fr+3*(i+ts.length) ≤ x → σ'.mem x = σ.mem x) ∧
        (∀ j (hj : j < ts.length), σ'.mem (fr+3*(i+j)) = ts[j].rows ∧
          σ'.mem (fr+3*(i+j)+1) = ts[j].inner ∧ σ'.mem (fr+3*(i+j)+2) = ts[j].cols) ∧
        (∀ c < 3*ts.length, ((fr+3*i+c : ℕ) : ℤ) ∈ r') := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  intro ts
  induction ts with
  | nil =>
    intro i σ r h2 hroom hw h3
    exact IEnds.skip ⟨rfl, subset_rfl, fun _ _ => rfl, fun _ _ => rfl,
      fun j hj => by simp at hj, fun c hc => by simp at hc⟩
  | cons t ts ih =>
    intro i σ r h2 hroom hw h3
    obtain ⟨w1, w2, w3⟩ := hw t (by simp)
    simp only [List.length_cons] at hroom ⊢
    have a0 : ESR lim σ r (v 2 +' k (3*i)) ((fr+3*i : ℕ) : ℤ) :=
      ESR.cjpOff (3*i) h2 (hW _ (by omega)) (hW _ (by omega))
    refine IEnds.h2crStore (b := fr+3*i) (z := (t.rows : ℤ)) a0 (ESR.const w1) (by omega)
      (by simp only [Expr.cost]; omega) ?_
    set σ1 : State := { σ with mem := Function.update σ.mem (fr+3*i) (t.rows : ℤ) } with hσ1
    have h2' : σ1.loc 2 = fr := h2
    have a1 : ESR lim σ1 (insert ((fr+3*i : ℕ) : ℤ) r) (v 2 +' k (3*i+1)) ((fr+(3*i+1) : ℕ) : ℤ) := by
      have := ESR.cjpOff (r := insert ((fr+3*i : ℕ) : ℤ) r) (3*i+1) h2' (hW _ (by omega))
        (hW _ (by omega))
      exact this
    refine IEnds.h2crStore (b := fr+(3*i+1)) (z := (t.inner : ℤ)) a1 (ESR.const w2) (by omega)
      (by simp only [Expr.cost]; omega) ?_
    set σ2 : State := { σ1 with mem := Function.update σ1.mem (fr+(3*i+1)) (t.inner : ℤ) } with hσ2
    have h2'' : σ2.loc 2 = fr := h2
    have a2 : ESR lim σ2 (insert ((fr+(3*i+1) : ℕ) : ℤ) (insert ((fr+3*i : ℕ) : ℤ) r))
        (v 2 +' k (3*i+2)) ((fr+(3*i+2) : ℕ) : ℤ) :=
      ESR.cjpOff (3*i+2) h2'' (hW _ (by omega)) (hW _ (by omega))
    refine IEnds.h2crStore (b := fr+(3*i+2)) (z := (t.cols : ℤ)) a2 (ESR.const w3) (by omega)
      (by simp only [Expr.cost]; omega) ?_
    set σ3 : State := { σ2 with mem := Function.update σ2.mem (fr+(3*i+2)) (t.cols : ℤ) } with hσ3
    have h2''' : σ3.loc 2 = fr := h2
    have hih := ih (i+1) σ3 (insert ((fr+(3*i+2) : ℕ) : ℤ) (insert ((fr+(3*i+1) : ℕ) : ℤ)
      (insert ((fr+3*i : ℕ) : ℤ) r))) h2''' (by omega)
      (fun t' ht' => hw t' (by simp [ht'])) h3
    refine hih.mono (by simp only [Expr.cost]; omega) ?_
    rintro σ' r' ⟨q1, q2, q3, q4, q5, q6⟩
    have hmem : ∀ x, x ≠ fr+3*i → x ≠ fr+(3*i+1) → x ≠ fr+(3*i+2) → σ3.mem x = σ.mem x := by
      intro x h1 h2 h3
      simp [hσ3, hσ2, hσ1, Function.update_apply, h1, h2, h3]
    refine ⟨q1.trans rfl, ?_, ?_, ?_, ?_, ?_⟩
    · intro z hz
      exact q2 (by simp [hz])
    · intro x hx
      rw [q3 x (by omega)]
      exact hmem x (by omega) (by omega) (by omega)
    · intro x hx
      rw [q4 x (by omega)]
      exact hmem x (by omega) (by omega) (by omega)
    · intro j hj
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · refine ⟨?_, ?_, ?_⟩
        · rw [q3 _ (by omega)]; simp only [hσ3, hσ2, hσ1, Function.update_apply]
          split_ifs <;> first | rfl | omega | simp
        · rw [q3 _ (by omega)]; simp only [hσ3, hσ2, hσ1, Function.update_apply]
          split_ifs <;> first | rfl | omega | simp
        · rw [q3 _ (by omega)]; simp only [hσ3, hσ2, hσ1, Function.update_apply]
          split_ifs <;> first | rfl | omega | simp
      · obtain ⟨j', rfl⟩ : ∃ j', j = j'+1 := ⟨j-1, by omega⟩
        have := q5 j' (by simpa using hj)
        simp only [List.getElem_cons_succ]
        have e : i+1+j' = i+(j'+1) := by omega
        rw [e] at this
        exact this
    · intro c hc
      by_cases hc3 : c < 3
      · interval_cases c
        · exact q2 (by simp only [Set.mem_insert_iff]; right; right; left; push_cast; ring)
        · exact q2 (by simp only [Set.mem_insert_iff]; right; left; push_cast; ring)
        · exact q2 (by simp only [Set.mem_insert_iff]; left; push_cast; ring)
      · have := q6 (c-3) (by omega)
        have e : fr+3*(i+1)+(c-3) = fr+3*i+c := by omega
        rw [e] at this; exact this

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
# H2 / Q3, c1' `rows`: frame lemma of `H2MOwnedAt'`

The owner tables only read cells below the record `r`, and the bank cells they read lie below `rd`
(the group tags are request tags, by routedness).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem H2MTabsAt'.frame {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {hc : D.AnchorsCapped} {O : H2MOwner D} {ng : ℕ} {gs : Fin ng → Fin O.groups}
    {slot : ∀ g, O.K g ≃ Fin (O.keys g)} {valPtr : Fin ng → ℕ}
    {rl : Fin (h2QReqs x hp) → List (Fin ng)} {sk : Fin (h2QReqs x hp) → Fin ng → List ℕ}
    {rPtr aPtr : Fin (h2QReqs x hp) → ℕ} {mem mem' : ℕ → ℤ} {live live' : Set ℤ}
    {grp rOff aOff fr : ℕ} (hOw : H2MOwnerFacts hc O)
    (hReq : ∀ z, D.request z < D.tags) (hBank : D.bank+D.tags*(D.cols*D.count) ≤ fr)
    (h : H2MTabsAt' hc O gs slot valPtr rl sk rPtr aPtr mem live grp rOff aOff fr)
    (hSame : ∀ z < fr, mem' z = mem z) (hLive : live ⊆ live') :
    H2MTabsAt' hc O gs slot valPtr rl sk rPtr aPtr mem' live' grp rOff aOff fr := by
  letI := D.fin
  letI := D.ord
  obtain ⟨hinj, g1, g2, r1, r2, a1, a2, hG, hR, hA, hAll, hInc, hBl, hKv, hKp, hOQ, hBv⟩ := h
  refine ⟨hinj, g1, h2q3_dense_mono hLive g2, r1, h2q3_dense_mono hLive r2, a1,
    h2q3_dense_mono hLive a2, fun s => ?_, fun z => ?_, fun z => ?_, hAll, hInc, hBl, hKv, hKp, hOQ,
    fun s k c => ?_⟩
  · obtain ⟨s1, s2, s3, s4⟩ := hG s
    refine ⟨s1.congr fun i hi => hSame _ (by simp at hi; omega), s2, h2q3_dense_mono hLive s3,
      fun k c => ?_⟩
    have hvk : (slot (gs s) k).val*D.cols+c.val < O.keys (gs s)*D.cols := by
      have := (slot (gs s) k).2
      have := c.2
      nlinarith
    rw [hSame _ (by omega), s4 k c]
    have ⟨z, hz⟩ := hAll s
    have hg : gs s ∈ O.route z := (hR z).2.2.2.2.2 _ |>.mpr ⟨s, hz, rfl⟩
    have htag : O.tag (gs s) = D.request z := ((hOw.2.2.2 z _ hg)).symm
    unfold alignedCompressedOwnerValue
    refine Finset.sum_congr rfl fun β _ => ?_
    have hcell : D.cell (O.tag (gs s)) (D.rank β).val c.val < fr := by
      have hc1 : O.tag (gs s) < D.tags := htag ▸ hReq z
      have hc2 : c.val < D.cols := c.2
      have hc3 : (D.rank β).val < D.count := (D.rank β).2
      unfold H2ADict.cell
      have e1 : D.cols*(D.rank β).val+c.val < D.cols*D.count := by nlinarith
      have e2 : (O.tag (gs s)+1)*(D.cols*D.count) ≤ D.tags*(D.cols*D.count) :=
        Nat.mul_le_mul_right _ hc1
      nlinarith
    exact (hSame _ hcell).symm
  · obtain ⟨t1, t2, t3, t4, t5, t6⟩ := hR z
    exact ⟨t1.congr fun i hi => hSame _ (by simp at hi; omega), t2.congr fun i hi => hSame _
      (by simp at hi; omega), t3, h2q3_dense_mono hLive t4, t5, t6⟩
  · obtain ⟨t1, t2, t3, t4, t5, t6⟩ := hA z
    refine ⟨t1.congr fun i hi => hSame _ (by simp at hi; omega), t2, h2q3_dense_mono hLive t3, t4,
      t5, fun t => ?_⟩
    have ht := t.2
    obtain ⟨kp, e1, e2, e3, e4, e5⟩ := t6 t
    generalize sk z ((rl z).get t) = L at e2 e3 e4 e5 ⊢
    exact ⟨kp, by rw [hSame _ (by omega)]; exact e1, by rw [hSame _ (by omega)]; exact e2,
      e3.congr fun i hi => hSame _ (by simp at hi; omega), e4, h2q3_dense_mono hLive e5⟩
  · have s2 := (hG s).2.1
    have hvk : k.val*D.cols+c.val < O.keys (gs s)*D.cols := by
      have := k.2
      have := c.2
      nlinarith
    rw [hSame _ (by omega)]
    exact hBv s k c


theorem H2MOwnedAt'.frame {M : H2MMenu} {ps : PlanStage} {x : OracleInst} [NeZero x.p]
    {hp : 0 < x.p} {D : H2ADict x hp} {hc : D.AnchorsCapped} {F T : ℕ} {G : H2MGeom D hc F T}
    {O : H2MOwner D} {ng : ℕ} {gs : Fin ng → Fin O.groups} {slot : ∀ g, O.K g ≃ Fin (O.keys g)}
    {valPtr : Fin ng → ℕ} {rl : Fin (h2QReqs x hp) → List (Fin ng)}
    {sk : Fin (h2QReqs x hp) → Fin ng → List ℕ} {rPtr aPtr : Fin (h2QReqs x hp) → ℕ}
    {lim : Limits} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem mem' : ℕ → ℤ} {live live' : Set ℤ}
    {rd frd grp rOff aOff r fr : ℕ}
    (h : H2MOwnedAt' M ps D hc G O gs slot valPtr rl sk rPtr aPtr lim hn source plan b hb mem live
      rd frd grp rOff aOff r fr)
    (hSame : ∀ z < fr, mem' z = mem z) (hLive : live ⊆ live') :
    H2MOwnedAt' M ps D hc G O gs slot valPtr rl sk rPtr aPtr lim hn source plan b hb mem' live'
      rd frd grp rOff aOff r fr := by
  obtain ⟨hS, hd, hfr, hrf, hNat, hOw, hInv, hT⟩ := h
  refine ⟨hS.congr fun i hi => hSame _ (by simp at hi; omega), h2q3_dense_mono hLive hd, hfr, hrf,
    ?_, hOw, hInv, ?_⟩
  · obtain ⟨ra, fra, dsc, geo, e, n1, n2, n3, n4, n5, n6, n7⟩ := hNat
    refine ⟨ra, fra, dsc, geo, e, n1.congr fun i hi => hSame _ (by simp at hi; omega),
      h2q3_dense_mono hLive n2, n3, n4, ?_, ?_, ?_⟩
    · exact H2ADictAt.frame n5 (fun z hz => hSame z (by omega)) hLive
    · exact H2ADictNat.frame n6 (fun z hz => hSame z (by omega)) hLive
    · exact H2MGeomAt.frame n7 (fun z hz => hSame z (by omega)) hLive
  · obtain ⟨ra, fra, dsc, geo, e, n1, n2, n3, n4, n5, n6, n7⟩ := hNat
    obtain ⟨ctx, -, -, -, -, -, hBk, -, hq, -⟩ := n5
    exact H2MTabsAt'.frame hOw (fun z => (hq z).1) (by omega) hT
      (fun z hz => hSame z (by omega)) hLive

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JB: the program

Frame `[b, r, fr]`, `r = [fra, rr, L, jp, gt]` (JA's record).
```
regs: 3 rr := M(r+1); 4 L := M(r+2); 5 jp := M(r+3); 6 gt := M(r+4); 7 ro := M(rr+1); 8 rowT := M(rr+2);
9 ng := M(ro+2); 25 rd := M(ro+1); 26 ra := M(rd+1); 11 cols := M(ra+4); 27 ctx := M(ra+1);
12 reqs := M(ctx+10)-M(ctx+9); 28 dsc := M(rd+2); 10 jobTab := M(dsc+6)
13 N := Σ_s M(rowT+4s+3)                                                 -- the stream length
layout from fr: cn (L+1) | cz (reqs) | cj (L+1) | rowBlk (reqs) | colBlk (cols) | S (4N) |
                ct (3(L+1)) | qb (N) | rb2 (2N) | zt (N) | record (4)
zero [cn, rowBlk)
pass 1: for s < ng: the record's jobs start at the running job index `jb` iff `jp[3 jb] = s`;
        the row table `rowBlk[i] = i/R` (i < |rw s|) and the column table `colBlk[v] = v/C`
        (v < cols) by wrapping counters, `NR = rowBlk[|rw s|-1]+1`, `NC = colBlk[cols-1]+1`,
        then its incidences
        (z, job, row mod R, job mod C) go to S, counts to cn and cz
prefix over j ≤ L: ct[j] = [cn j, qb+off, rb2+2 off];  prefix over z: the fold table, cz := cursors
pass 2: for k < N: cell := cz[z]++, i := cj[j]++, qp[i] := cell, rp[2i], rp[2i+1]
record [fr', r, ct, zt]
```
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- Block table: `arr[i] := i / R` for `i < n` by a wrapping counter. -/
def h2q3cjsBlkS (arr n R q m i : ℕ) : Stmt :=
  .set q (k 0) ;; .set m (k 0) ;;
  Stmt.for i (v n) (.store (v arr +' v i) (v q) ;; .set m (v m +' k 1) ;;
    .ite (v m =' v R) (.set m (k 0) ;; .set q (v q +' k 1)) .skip)

def h2q3cjsPrologue : Stmt :=
  .set 3 (M (v 1 +' k 1)) ;; .set 4 (M (v 1 +' k 2)) ;; .set 5 (M (v 1 +' k 3)) ;;
  .set 6 (M (v 1 +' k 4)) ;; .set 7 (M (v 3 +' k 1)) ;; .set 8 (M (v 3 +' k 2)) ;;
  .set 9 (M (v 7 +' k 2)) ;; .set 25 (M (v 7 +' k 1)) ;; .set 26 (M (v 25 +' k 1)) ;;
  .set 11 (M (v 26 +' k 4)) ;; .set 27 (M (v 26 +' k 1)) ;;
  .set 12 (M (v 27 +' k 10) -' M (v 27 +' k 9)) ;; .set 28 (M (v 25 +' k 2)) ;;
  .set 10 (M (v 28 +' k 6)) ;;
  .ite (v 9 <' k 1) (.set 11 (k 0)) .skip

def h2q3cjsNLoop : Stmt :=
  .set 13 (k 0) ;; Stmt.for 29 (v 9) (.set 13 (v 13 +' M (v 8 +' k 4 *' v 29 +' k 3)))

def h2q3cjsLayout : Stmt :=
  .set 14 (v 2) ;; .set 15 (v 14 +' v 4 +' k 1) ;; .set 16 (v 15 +' v 12) ;;
  .set 17 (v 16 +' v 4 +' k 1) ;; .set 18 (v 17 +' v 12) ;; .set 19 (v 18 +' v 11) ;;
  .set 20 (v 19 +' k 4 *' v 13) ;; .set 21 (v 20 +' k 3 *' (v 4 +' k 1)) ;;
  .set 22 (v 21 +' v 13) ;; .set 23 (v 22 +' k 2 *' v 13) ;; .set 24 (v 23 +' v 13)

def h2q3cjsFill : Stmt :=
  .set 29 (v 14) ;; .set 30 (v 17 -' v 14) ;; Stmt.for 31 (v 30) (.store (v 29 +' v 31) (k 0))

/-- The record has jobs iff the running job index `36` points at one of its jobs (flag `29`). -/
def h2q3cjsHasS : Stmt :=
  .set 29 (k 0) ;;
  .ite (v 36 <' v 4) (.set 30 (M (v 5 +' k 3 *' v 36)) ;;
    .ite (v 30 =' v 25) (.set 29 (k 1)) .skip) .skip

def h2q3cjsBlock : Stmt :=
  .set 31 (M (v 6 +' k 4 *' v 36 +' k 2)) ;; .set 32 (M (v 6 +' k 4 *' v 36 +' k 3)) ;;
  h2q3cjsBlkS 17 26 31 38 39 40 ;; h2q3cjsBlkS 18 11 32 38 39 40 ;;
  .set 33 (M (v 17 +' v 26 -' k 1) +' k 1) ;; .set 34 (M (v 18 +' v 11 -' k 1) +' k 1)

def h2q3cjsIncBody : Stmt :=
  .set 41 (M (v 27 +' k 2 *' v 40)) ;; .set 42 (M (v 27 +' k 2 *' v 40 +' k 1)) ;;
  .set 43 (M (v 10 +' v 41)) ;;
  .ite (v 29 <' k 1)
    (.set 44 (v 4) ;; .set 45 (k 0) ;; .set 46 (k 0))
    (.set 48 (M (v 17 +' v 42)) ;; .set 49 (M (v 18 +' v 43)) ;;
      .set 44 (v 36 +' v 48 *' v 34 +' v 49) ;;
      .set 45 (v 42 -' v 48 *' v 31) ;; .set 46 (v 43 -' v 49 *' v 32)) ;;
  .store (v 19 +' k 4 *' v 47) (v 41) ;; .store (v 19 +' k 4 *' v 47 +' k 1) (v 44) ;;
  .store (v 19 +' k 4 *' v 47 +' k 2) (v 45) ;; .store (v 19 +' k 4 *' v 47 +' k 3) (v 46) ;;
  .store (v 14 +' v 44) (M (v 14 +' v 44) +' k 1) ;;
  .store (v 15 +' v 41) (M (v 15 +' v 41) +' k 1) ;;
  .set 47 (v 47 +' k 1)

def h2q3cjsPass1Body : Stmt :=
  .set 26 (M (v 8 +' k 4 *' v 25 +' k 1)) ;; .set 27 (M (v 8 +' k 4 *' v 25 +' k 2)) ;;
  .set 28 (M (v 8 +' k 4 *' v 25 +' k 3)) ;;
  h2q3cjsHasS ;;
  .ite (v 29 <' k 1) (.set 31 (k 0) ;; .set 32 (k 0) ;; .set 34 (k 0)) h2q3cjsBlock ;;
  Stmt.for 40 (v 28) h2q3cjsIncBody ;;
  .ite (v 29 <' k 1) .skip (.set 36 (v 36 +' v 33 *' v 34))

def h2q3cjsPass1 : Stmt :=
  .set 36 (k 0) ;; .set 47 (k 0) ;; Stmt.for 25 (v 9) h2q3cjsPass1Body

def h2q3cjsPrefJ : Stmt :=
  .set 25 (k 0) ;;
  Stmt.for 26 (v 4 +' k 1) (
    .set 27 (M (v 14 +' v 26)) ;;
    .store (v 20 +' k 3 *' v 26) (v 27) ;; .store (v 20 +' k 3 *' v 26 +' k 1) (v 21 +' v 25) ;;
    .store (v 20 +' k 3 *' v 26 +' k 2) (v 22 +' k 2 *' v 25) ;; .set 25 (v 25 +' v 27))

def h2q3cjsPrefZ : Stmt :=
  .set 25 (k 0) ;;
  Stmt.for 26 (v 12) (
    .set 27 (M (v 15 +' v 26)) ;; .store (v 15 +' v 26) (v 25) ;;
    Stmt.for 28 (v 27) (.store (v 23 +' v 25 +' v 28) (v 26)) ;;
    .set 25 (v 25 +' v 27))

def h2q3cjsPass2 : Stmt :=
  Stmt.for 25 (v 13) (
    .set 26 (M (v 19 +' k 4 *' v 25)) ;; .set 27 (M (v 19 +' k 4 *' v 25 +' k 1)) ;;
    .set 28 (M (v 19 +' k 4 *' v 25 +' k 2)) ;; .set 29 (M (v 19 +' k 4 *' v 25 +' k 3)) ;;
    .set 30 (M (v 15 +' v 26)) ;; .store (v 15 +' v 26) (v 30 +' k 1) ;;
    .set 31 (M (v 16 +' v 27)) ;; .store (v 16 +' v 27) (v 31 +' k 1) ;;
    .set 32 (M (v 20 +' k 3 *' v 27 +' k 1)) ;; .set 33 (M (v 20 +' k 3 *' v 27 +' k 2)) ;;
    .store (v 32 +' v 31) (v 30) ;; .store (v 33 +' k 2 *' v 31) (v 28) ;;
    .store (v 33 +' k 2 *' v 31 +' k 1) (v 29))

def h2q3cjsEpilogue : Stmt :=
  .store (v 24) (v 24 +' k 4) ;; .store (v 24 +' k 1) (v 1) ;; .store (v 24 +' k 2) (v 20) ;;
  .store (v 24 +' k 3) (v 23) ;; .set 0 (v 24)

def h2q3cjsBody : Stmt :=
  h2q3cjsPrologue ;; h2q3cjsNLoop ;; h2q3cjsLayout ;; h2q3cjsFill ;; h2q3cjsPass1 ;;
  h2q3cjsPrefJ ;; h2q3cjsPrefZ ;; h2q3cjsPass2 ;; h2q3cjsEpilogue

def h2q3cjsLib (_base : ℕ) : Program := [h2q3cjsBody]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JB: generic loops (fill, block table)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- Zero `n` cells from `a`: registers `a = 29`, `n = 30`, counter `31`. -/
def h2q3cjsFillS : Stmt := Stmt.for 31 (v 30) (.store (v 29 +' v 31) (k 0))

theorem h2q3cjsFill_iends {σ : State} {r : Set ℤ} {a n : ℕ} (hsw : (lim.space : ℤ) ≤ lim.word)
    (ha : σ.loc 29 = a) (hn : σ.loc 30 = n) (hroom : a+n ≤ lim.space) :
    IEnds lim P d h2q3cjsFillS σ r (13*n+6) fun σ' r' =>
      (∀ x, x ≠ 31 → σ'.loc x = σ.loc x) ∧
      (∀ z, σ'.mem z = if a ≤ z ∧ z < a+n then 0 else σ.mem z) ∧
      (∀ i < n, ((a+i : ℕ) : ℤ) ∈ r') ∧ r ⊆ r' := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  refine IEnds.forVar (fun j σ1 r1 => (∀ x, x ≠ 31 → σ1.loc x = σ.loc x) ∧
      (∀ z, σ1.mem z = if a ≤ z ∧ z < a+j then 0 else σ.mem z) ∧
      (∀ i < j, ((a+i : ℕ) : ℤ) ∈ r1) ∧ r ⊆ r1) n (fun _ => 5) ?_ ?_ ?_ ?_ (hW n (by omega)) ?_
  · refine ⟨fun x hx => ?_, fun z => ?_, fun i hi => by omega, subset_rfl⟩
    · simp [Function.update_apply, hx]
    · simp
  · intro j σ1 r1 hj hj31 ⟨h1, h2, h3, h4⟩
    have e29 : σ1.loc 29 = a := by rw [h1 29 (by norm_num)]; exact ha
    have e30 : σ1.loc 30 = n := by rw [h1 30 (by norm_num)]; exact hn
    have hav : (v 29 +' v 31).val σ1 = ((a+j : ℕ) : ℤ) := by
      simp [Expr.val, Op.eval, e29, hj31]
    have hajW : ((a+j : ℕ) : ℤ) ≤ lim.word := hW _ (by omega)
    refine IEnds.mono (T := 5) (IEnds.store (a := v 29 +' v 31) (e := k 0)
      (Q := fun σ' r' => σ' = { σ1 with mem := Function.update σ1.mem (a+j) 0 } ∧
        r' = insert ((a+j : ℕ) : ℤ) r1) ?_ ?_ ?_ (reads_reg (by decide)) (reads_reg (by decide))
      (by simp [Expr.cost]) ?_) le_rfl ?_
    · refine ⟨trivial, trivial, ?_⟩
      simp only [Op.eval, Expr.val, e29, hj31]
      rw [abs_of_nonneg (by positivity)]; push_cast at hajW ⊢; exact hajW
    · change ((0 : ℕ) : ℤ) ≤ lim.word
      exact hW 0 (by omega)
    · rw [hav]; exact ⟨by positivity, by exact_mod_cast (by omega : a+j < lim.space)⟩
    · rw [hav, Int.toNat_natCast]
      simp [Expr.val]
    · rintro σ' r' ⟨rfl, rfl⟩
      refine ⟨by simp [hj31], fun x hx => ?_, fun z => ?_, fun i hi => ?_, ?_⟩
      · simp [Function.update_apply, hx, h1 x hx]
      · by_cases hz : z = a+j
        · subst hz
          simp [Function.update_apply]
        · simp only [Function.update_apply]
          rw [if_neg hz, h2 z]
          by_cases hz2 : a ≤ z ∧ z < a+j
          · rw [if_pos hz2, if_pos (by omega)]
          · rw [if_neg hz2, if_neg (by omega)]
      · by_cases hi' : i < j
        · exact Set.mem_insert_of_mem _ (h3 i hi')
        · have : i = j := by omega
          subst this; exact Set.mem_insert _ _
      · exact h4.trans (Set.subset_insert _ _)
  · intro σ1 r1 h31 ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, h4⟩
  · intro j σ1 r1 hj h31 ⟨h1, h2, h3, h4⟩
    have e30 : σ1.loc 30 = n := by rw [h1 30 (by norm_num)]; exact hn
    exact ⟨trivial, by simpa [Expr.val] using e30, reads_reg (by decide)⟩
  · simp only [Expr.cost, Finset.sum_const, Finset.card_range, smul_eq_mul]
    nlinarith

end

end

end Frontier
end APSPResearch

end
