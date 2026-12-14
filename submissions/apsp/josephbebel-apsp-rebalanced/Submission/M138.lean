import Submission.M112
import Submission.M115
import Submission.M119
import Submission.M120
import Submission.M121
import Submission.M123
import Submission.M124
import Submission.M125
import Submission.M126
import Submission.M127
import Submission.M128
import Submission.M131
import Submission.M132
import Submission.M135
import Submission.M136
import Submission.M137
import Submission.M139
import Submission.M141
import Submission.M147
import Submission.M153
import Submission.M156
import Submission.M4
import Submission.M58
import Submission.M59
import Submission.M6
import Submission.M61
import Submission.M62
import Submission.M63
import Submission.M64
import Submission.M66
import Submission.M70
import Submission.M73
import Submission.M75
import Submission.M76
import Submission.M77
import Submission.M79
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
# L2 writer, B2 roots, stage: the `a` loop

One round of the `a'` loop (`v10`): split `a'`, set `nb, ob, wo`, the input and output bases and
`oo·S`, then run the `g` loop.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

def l2wbrABody : Stmt :=
  l2wbrFlag 10 14 15 ;;
  .set 16 (v 5 *' v 12 +' (k 1 -' v 5) *' v 14) ;;
  .set 17 (v 5 *' v 14 +' (k 1 -' v 5) *' v 12) ;;
  .set 19 (k 2 -' v 17) ;;
  .set 25 (v 23 +' v 15 *' v 4) ;;
  .set 26 (v 24 +' v 10 *' v 4) ;;
  .set 27 (k 2 *' v 17 *' v 6) ;;
  l2wbrGLoop

def l2wbrALoop : Stmt := Stmt.for 10 (v 7) l2wbrABody

def l2wbrKeepA (y : ℕ) : Prop :=
  y < 11 ∨ y = 12 ∨ y = 13 ∨ (20 ≤ y ∧ y ≤ 24) ∨ (28 ≤ y ∧ y ≤ 31)

/-- The global facts of one stage. -/
structure L2StEnv (lim : Limits) (t H D inB outB : ℕ) (W μ0 : ℕ → ℤ) : Prop where
  hD : 1 ≤ D
  hH : 1 ≤ H
  hW : ∀ j < 12*H*(2^t*2^t*D), μ0 (inB+j) = W j
  hbd : ∀ j < 12*H*(2^t*2^t*D), 8*|W j| ≤ lim.word
  hin : inB + 12*H*(2^t*2^t*D) ≤ outB
  hout : outB + H*(2*2^t)*(2*2^t)*D ≤ lim.space
  hsw : (lim.space : ℤ) ≤ lim.word
  hw64 : 64 ≤ lim.word

theorem l2wbr_two_le (t H D : ℕ) (hD : 1 ≤ D) (hH : 1 ≤ H) :
    2*2^t ≤ 12*H*(2^t*2^t*D) := by
  have h1 : 1 ≤ 2^t := Nat.one_le_two_pow
  have h2 : 2^t ≤ 2^t*2^t := Nat.le_mul_of_pos_right _ h1
  have h3 : 2^t*2^t ≤ 2^t*2^t*D := Nat.le_mul_of_pos_right _ hD
  have h4 : 2^t*2^t*D ≤ H*(2^t*2^t*D) := Nat.le_mul_of_pos_left _ hH
  calc 2*2^t ≤ 12*(H*(2^t*2^t*D)) := by omega
    _ = 12*H*(2^t*2^t*D) := by ring

theorem l2wbr_nb (right α β : Bool) :
    (if right then (1 : ℤ) else 0) * (if β then 1 else 0) +
      (1 - (if right then (1 : ℤ) else 0)) * (if α then 1 else 0) =
      if (if right then β else α) then 1 else 0 := by
  cases right <;> cases α <;> cases β <;> simp



section

variable {lim : Limits} {P : Program} {d : ℕ}


def l2wbrKeepB (y : ℕ) : Prop :=
  y < 10 ∨ y = 12 ∨ y = 13 ∨ (20 ≤ y ∧ y ≤ 24) ∨ (28 ≤ y ∧ y ≤ 31)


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
# L2 writer, B2 roots, stage: the `b` loop

One round of the `b'` loop (`v9`): split `b'`, set the input base `v23` and the output base `v24`,
then run the `a'` loop.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

def l2wbrBBody : Stmt :=
  l2wbrFlag 9 12 13 ;;
  .set 23 (v 20 +' v 13 *' v 3 *' v 4) ;;
  .set 24 (v 1 +' (v 8 *' v 7 +' v 9) *' v 7 *' v 4) ;;
  l2wbrALoop

def l2wbrBLoop : Stmt := Stmt.for 9 (v 7) l2wbrBBody

def l2wbrKeepC (y : ℕ) : Prop := y < 10 ∨ (20 ≤ y ∧ y ≤ 22) ∨ (28 ≤ y ∧ y ≤ 31)

section

variable {lim : Limits} {P : Program} {d : ℕ}


def l2wbrKeepD (y : ℕ) : Prop := y < 9 ∨ (20 ≤ y ∧ y ≤ 22) ∨ (28 ≤ y ∧ y ≤ 31)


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
# L2 writer, B2 roots, stage: the outer `h` loop

One round of the `h` loop (`v8`): set `v20 := inB + 12·h·S`, then run the `b'` loop.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

def l2wbrHBody : Stmt := .set 20 (v 0 +' k 12 *' v 8 *' v 6) ;; l2wbrBLoop

def l2wbrHLoop : Stmt := Stmt.for 8 (v 2) l2wbrHBody

def l2wbrKeepE (y : ℕ) : Prop := y < 9 ∨ (21 ≤ y ∧ y ≤ 22) ∨ (28 ≤ y ∧ y ≤ 31)

def l2wbrKeepF (y : ℕ) : Prop := y < 8 ∨ (21 ≤ y ∧ y ≤ 22) ∨ (28 ≤ y ∧ y ≤ 31)

/-- The time of the `b` loop. -/
def l2wbrTB (D t : ℕ) : ℕ := (2*2^t)*((2*2^t)*(80*D+78)+68)+6

section

variable {lim : Limits} {P : Program} {d : ℕ}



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
# L2 writer, B2 roots: the stage procedure

Body (frame `[inB, outB, H, P, D, rf]`):
```
if H = 0 then v0 := 0 else
  v6 := P·P·D ; v7 := 2P ; v29 := 3·v6 ; v30 := 6·v6 ; v31 := 9·v6
  for v8 < H: v20 := inB + 12·v8·v6 ; for v9 < v7: ... (see `StageB`, `StageA`, `StageG`)
  v0 := 0
```
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

def l2wbrStageBody : Stmt :=
  .ite (v 2 =' k 0) (.set 0 (k 0))
    (.set 6 (v 3 *' v 3 *' v 4) ;; .set 7 (v 3 +' v 3) ;;
     .set 29 (k 3 *' v 6) ;; .set 30 (k 6 *' v 6) ;; .set 31 (k 9 *' v 6) ;;
     l2wbrHLoop ;; .set 0 (k 0))

def l2wbrStageLib (_ : ℕ) : Program := [l2wbrStageBody]

theorem l2wbr_clock (t H D : ℕ) (hD : 1 ≤ D) (hH : 1 ≤ H) :
    H*(l2wbrTB D t+16)+34 ≤ 250*(H*((2*2^t)*(2*2^t))*D+1) := by
  have hP : 1 ≤ 2^t := Nat.one_le_two_pow
  obtain ⟨P, hPd⟩ : ∃ P, P = 2^t := ⟨_, rfl⟩
  rw [← hPd] at hP ⊢
  unfold l2wbrTB
  rw [← hPd]
  have h1 : P ≤ P*P*D := by nlinarith
  have h2 : P*P ≤ P*P*D := Nat.le_mul_of_pos_right _ hD
  have h3 : 1 ≤ P*P*D := by nlinarith
  have key : (2*P)*((2*P)*(80*D+78)+68)+6+16 ≤ 790*(P*P*D) := by nlinarith
  calc H*((2*P)*((2*P)*(80*D+78)+68)+6+16)+34 ≤ H*(790*(P*P*D))+34 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ key) _
    _ ≤ 250*(H*((2*P)*(2*P))*D+1) := by nlinarith


end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit header: the stage `L2WELists → L2WEmitted ps l2weW` (skeleton)

## Library (installed at `b`)

`[l2wehBody b, l2weGeoBody (b+3), l2wejBody, log2Body, pcClog4Body, pcCeilBody]`. It has the lists
library's shape, so the prelude `l2welPre b` (and `l2welPre_iends`) is reused verbatim;
`l2wejBody` is unused.

## Code (frame `[0, r, fr]`)

The record at `r` is `[fr₀, pr, bt, lay, B, lt, src, w]` (`src` is the lists' fresh table).

* `l2welPre b`. It sets the registers of `L2welCfg.Regs` and writes the copy prefix table at `fr`.
  It also sets `G = fr+copies+1`, `src2 = G+4` (the spec table `spc`), `base`, `P0` and `acc = 0`.
* `46 stage = base-width = 128+2Σ`, `47 cacc = 0`.
* The **walk** `l2wehRound` handles job `j = t-1-i`:
  1. Load the plan row: `nr, nc, depth, gp`. Then `cnt = nr·nc`.
  2. Call `geo [w, depth, G]`.
  3. Compute `P = P0+acc`, `st = P+cnt+6+bits` and `cacc += cnt`.
  4. Compute `R = stage-2·cacc` (`= l2weR D j`).
  5. Write the 20 words `l2weSpecWords w width D j D[j]` at `spc+S·j` (`S = l2wehS`, the stride). Here `start % k = start`,
     since `start < k`.
  6. `acc += blk`.
* The **record** at `r' = spc+S·t+109` (so `fr' = r'+10 ≥ 119`) is
  `[r'+10, src, w, t, base, hi = P0+acc, stage, width, spc, org = spc+2S·t]`. This gives
  `org+128 = (fr'+9)+S·t`.

## Parts

* `l2wehRound_iends` (native, L): one round, `L2wehInv i → L2wehInv (i+1)`.
* `l2wehWalk_iends` (native, S): the loop (`IEnds.forVar`).
* `l2wehRec_iends` (native, S): the record.
* `l2wehBody_iends` (native, M): prelude (`l2welPre_iends`) ⋙ `46, 47` ⋙ walk ⋙ record.
* `l2weh_decode` (glue, M): from the `L2WELists` facts, either as `l2wel_decode` does or by
  calling it. It also yields the header facts `L2wehWF` (the starts `< k`, `c.width = l2Packed`,
  the space of the spec table and record).
* `l2weh_post` (glue, L): the body output and `frontierL2WE_tiles` at `spec = fr'+9` give
  `L2WEmitted`. The parts of this:
  * `H2QDenseIn2`: the spec words via the tiles' `h2QSpecWords = l2weSpecWords`; the A, B,
    request and offset words from `L2WEAAt`, `L2WPanelsAt`/`L2WEBPtr` and the lists, matched
    against `L2WRealizes`; `h2QDenseIndex u c = ⟦u⟧·inner^d+⟦c⟧`.
  * `L2WOut` and `L2WLay` from the tiles.
* The clock and the need are the lists' (`l2wel_clockFits`, `l2welNeed_poly`). The header time
  is at most the lists' (`l2wehBodyTime_le`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! ## Code -/

/-- The spec stride: the number of words per job in the spec table. -/
def l2wehS : ℕ := 20

/-- The offset of the arena metadata from the arena start. -/
def l2wehMeta : ℕ := 2+l2weK*l2weL+l2weK*l2weRt+l2weO*l2weK

def l2wehRound (b : ℕ) : Stmt :=
  .set 33 (v 8 -' k 1 -' v 32) ;;
  .set 25 (v 7 +' k 8 *' v 33) ;;
  .set 35 (M (v 25 +' k 1)) ;; .set 37 (M (v 25 +' k 3)) ;; .set 38 (M (v 25 +' k 4)) ;;
  .set 39 (M (v 25 +' k 5)) ;;
  .set 40 (v 35 *' v 37) ;;
  .call (b+1) [v 6,v 38,v 26] 41 ;;
  .set 42 (v 30 +' v 31) ;;
  .set 43 (v 42 +' v 40 +' k 6 +' M (v 26 +' k 1)) ;;
  .set 47 (v 47 +' v 40) ;;
  .set 48 (v 46 -' k 2 *' v 47) ;;
  .set 44 (v 27 +' k l2wehS *' v 33) ;;
  .store (v 44) (v 29 +' k 11 *' v 33) ;;
  .store (v 44 +' k 1) (v 43 +' k l2wehMeta) ;;
  .store (v 44 +' k 2) (v 42) ;;
  .store (v 44 +' k 3) (v 29 +' k 11 *' v 8 +' M (v 39 +' k 8) *' v 22) ;;
  .store (v 44 +' k 4) (k 0) ;;
  .store (v 44 +' k 5) (v 48) ;;
  .store (v 44 +' k 6) (v 48 +' v 40) ;;
  .store (v 44 +' k 7) (v 40) ;;
  .store (v 44 +' k 8) (M (v 26 +' k 3)) ;;
  .store (v 44 +' k 9) (M (v 26 +' k 1)) ;;
  .store (v 44 +' k 10) (v 42 +' v 40 +' k 6) ;;
  .store (v 44 +' k 11) (v 42 +' v 40) ;;
  .store (v 44 +' k 12) (v 43) ;;
  .store (v 44 +' k 13) (v 38) ;;
  .store (v 44 +' k 14) (k l2wAction.rows) ;;
  .store (v 44 +' k 15) (k l2wAction.inner) ;;
  .store (v 44 +' k 16) (k l2wAction.cols) ;;
  .store (v 44 +' k 17) (k l2wAction.rank) ;;
  .store (v 44 +' k 18) (k 0) ;;
  .store (v 44 +' k 19) (v 46) ;;
  .set 31 (v 31 +' v 40 +' k 6 +' M (v 26 +' k 1) +' M (v 26))

def l2wehRec : Stmt :=
  .set 50 (v 27 +' k l2wehS *' v 8 +' k 109) ;;
  .store (v 50) (v 50 +' k 10) ;; .store (v 50 +' k 1) (v 5) ;; .store (v 50 +' k 2) (v 6) ;;
  .store (v 50 +' k 3) (v 8) ;; .store (v 50 +' k 4) (v 29) ;; .store (v 50 +' k 5) (v 30 +' v 31) ;;
  .store (v 50 +' k 6) (v 46) ;; .store (v 50 +' k 7) (v 22) ;; .store (v 50 +' k 8) (v 27) ;;
  .store (v 50 +' k 9) (v 27 +' k (2*l2wehS) *' v 8) ;;
  .set 0 (v 50)

def l2wehBody (b : ℕ) : Stmt :=
  l2welPre b ;; .set 46 (v 29 -' v 22) ;; .set 47 (k 0) ;;
  Stmt.for 32 (v 8) (l2wehRound b) ;; l2wehRec

def l2wehLib (b : ℕ) : Program :=
  [l2wehBody b,l2weGeoBody (b+3),l2wejBody,log2Body,pcClog4Body,pcCeilBody]

theorem l2wehLib_get {P : Program} {base : ℕ} (h : Installed P base (l2wehLib base)) :
    P[base+0]? = some (l2wehBody base) ∧ P[base+1]? = some (l2weGeoBody (base+3)) ∧
    P[base+2]? = some l2wejBody ∧ P[base+3]? = some log2Body ∧ P[base+4]? = some pcClog4Body ∧
    P[base+5]? = some pcCeilBody :=
  ⟨h 0 (by simp [l2wehLib]),h 1 (by simp [l2wehLib]),h 2 (by simp [l2wehLib]),
    h 3 (by simp [l2wehLib]),h 4 (by simp [l2wehLib]),h 5 (by simp [l2wehLib])⟩

/-! ## The configuration -/

namespace L2welCfg

variable {Mm k : ℕ} (c : L2welCfg Mm k)

/-- The tracked accumulator `128+2Σ`. -/
def stage : ℕ := 128+2*c.sigma
/-- The record of the header. -/
def rH : ℕ := c.src2+l2wehS*c.t+109
/-- The top of the virtual region. -/
def hi : ℕ := c.P0+(c.D.map (l2weBlk c.w)).sum
/-- The group start of job `j`. -/
def startF (j : ℕ) : ℕ := (c.D.map fun J => J.grp.start).getD j 0
/-- The spec words of job `j`. -/
def specW (j : ℕ) : List ℤ := (c.D[j]?.map fun J => l2weSpecWords c.w c.width c.D j J).getD []

end L2welCfg

/-- (header) The extra walk facts: the group starts. -/
structure L2wehWF {Mm k : ℕ} (c : L2welCfg Mm k) (E : L2welData) (μ : ℕ → ℤ) (live : Set ℤ) :
    Prop where
  start : ∀ j < c.t, μ (E.gp j+8) = c.startF j ∧ ((E.gp j+8 : ℕ) : ℤ) ∈ live ∧
    E.gp j+9 ≤ c.fr ∧ c.startF j < k

/-- (walk) The invariant before round `i`: jobs `t-i … t-1` have their spec words. `μ0, live0`
are the memory and live set after the prelude. -/
def L2wehInv {Mm k : ℕ} (c : L2welCfg Mm k) (μ0 : ℕ → ℤ) (live0 : Set ℤ) (i : ℕ) (σ : State)
    (r : Set ℤ) : Prop :=
  c.Regs σ ∧
  σ.loc 31 = (((c.D.drop (c.t-i)).map (l2weBlk c.w)).sum : ℕ) ∧
  σ.loc 46 = (c.stage : ℤ) ∧
  σ.loc 47 = (((c.D.drop (c.t-i)).map l2weCnt).sum : ℕ) ∧
  live0 ⊆ r ∧
  (∀ z, z < c.G ∨ c.src2+l2wehS*c.t ≤ z → σ.mem z = μ0 z) ∧
  ∀ j, c.t-i ≤ j → j < c.t →
    Seg σ.mem (c.src2+l2wehS*j) (c.specW j) ∧ oracleLightDenseSpan r (c.src2+l2wehS*j) l2wehS

/-! ## Times -/

def l2wehRoundTime {Mm k : ℕ} (c : L2welCfg Mm k) (j : ℕ) : ℕ := l2weGeoTime (c.depF j)+300

def l2wehWalkTime {Mm k : ℕ} (c : L2welCfg Mm k) : ℕ :=
  ∑ j ∈ Finset.range c.t, (l2wehRoundTime c j+8)+6

def l2wehBodyTime {Mm k : ℕ} (c : L2welCfg Mm k) (K : ℕ) : ℕ :=
  l2welPreTime c K+l2wehWalkTime c+100

theorem l2wehBodyTime_le {Mm k : ℕ} (c : L2welCfg Mm k) (K : ℕ) :
    l2wehBodyTime c K ≤ l2welBodyTime c K := by
  unfold l2wehBodyTime l2welBodyTime l2wehWalkTime l2welWalkTime
  have : ∑ j ∈ Finset.range c.t, (l2wehRoundTime c j+8) ≤ ∑ j ∈ Finset.range c.t, (l2welRoundTime c j+8) :=
    Finset.sum_le_sum fun j _ => by unfold l2wehRoundTime l2welRoundTime; omega
  omega

/-! ## The output of the body -/

/-- After the body (from `σ0`, live set `r0`): the record at `rH`, the memory below `fr` kept, the
spec table. -/
def L2wehBodyOut {Mm k : ℕ} (c : L2welCfg Mm k) (σ0 : State) (r0 : Set ℤ) (σ' : State)
    (r' : Set ℤ) : Prop :=
  σ'.loc 0 = (c.rH : ℤ) ∧
  Seg σ'.mem c.rH [((c.rH+10 : ℕ) : ℤ),(c.src : ℤ),(c.w : ℤ),(c.t : ℤ),(c.base : ℤ),(c.hi : ℤ),
    (c.stage : ℤ),(c.width : ℤ),(c.src2 : ℤ),((c.src2+2*l2wehS*c.t : ℕ) : ℤ)] ∧
  oracleLightDenseSpan r' c.rH 10 ∧
  (∀ z < c.fr, σ'.mem z = σ0.mem z) ∧ r0 ⊆ r' ∧
  ∀ j < c.t, Seg σ'.mem (c.src2+l2wehS*j) (c.specW j) ∧ oracleLightDenseSpan r' (c.src2+l2wehS*j) l2wehS

/-! ## The parts -/

set_option linter.unusedVariables false in
/-- (round, native L) One round of the walk: job `j = t-1-i`. -/
def l2wehRound_iends.stmt {lim : Limits} {P : Program} {d b : ℕ} {Mm k : ℕ} (c : L2welCfg Mm k)
    (E : L2welData) {μ0 : ℕ → ℤ} {live0 : Set ℤ}
    (hb1 : P[b+1]? = some (l2weGeoBody (b+3))) (hb3 : P[b+3]? = some log2Body)
    (hd : d+1 < lim.depth) (F : L2welWF lim c E μ0 live0) (H : L2wehWF c E μ0 live0)
    (hsp : c.rH+10+l2wehS*c.t ≤ lim.space) {i : ℕ} (hi : i < c.t) {σ : State} {r : Set ℤ} (h32 : σ.loc 32 = i)
    (hI : L2wehInv c μ0 live0 i σ r) (_ :
    IEnds lim P d (l2wehRound b) σ r (l2wehRoundTime c (c.t-1-i)) fun σ' r' =>
      σ'.loc 32 = i ∧ L2wehInv c μ0 live0 (i+1) σ' r') :
    Prop := True

set_option linter.unusedVariables false in
/-- (walk, native S) The loop, from `L2wehInv 0` to `L2wehInv t`. -/
def l2wehWalk_iends.stmt {lim : Limits} {P : Program} {d b : ℕ} {Mm k : ℕ} (c : L2welCfg Mm k)
    (E : L2welData) {μ0 : ℕ → ℤ} {live0 : Set ℤ}
    (hb1 : P[b+1]? = some (l2weGeoBody (b+3))) (hb3 : P[b+3]? = some log2Body)
    (hd : d+1 < lim.depth) (F : L2welWF lim c E μ0 live0) (H : L2wehWF c E μ0 live0)
    (hsp : c.rH+10+l2wehS*c.t ≤ lim.space) {σ : State} {r : Set ℤ}
    (hI : L2wehInv c μ0 live0 0 σ r) (_ :
    IEnds lim P d (Stmt.for 32 (v 8) (l2wehRound b)) σ r (l2wehWalkTime c) fun σ' r' =>
      L2wehInv c μ0 live0 c.t σ' r') :
    Prop := True

set_option maxHeartbeats 4000000 in
/-- (record, native S) The record at `rH`. -/
theorem l2wehRec_iends {lim : Limits} {P : Program} {d : ℕ} {Mm kk : ℕ} (c : L2welCfg Mm kk)
    {σ : State} {r : Set ℤ} (hR : c.Regs σ)
    (h31 : σ.loc 31 = (((c.D.map (l2weBlk c.w)).sum : ℕ) : ℤ)) (h46 : σ.loc 46 = (c.stage : ℤ))
    (hsp : c.rH+10+l2wehS*c.t ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hhi : (c.hi : ℤ) ≤ lim.word) :
    IEnds lim P d l2wehRec σ r 80 fun σ' r' =>
      σ'.loc 0 = (c.rH : ℤ) ∧
      Seg σ'.mem c.rH [((c.rH+10 : ℕ) : ℤ),(c.src : ℤ),(c.w : ℤ),(c.t : ℤ),(c.base : ℤ),(c.hi : ℤ),
        (c.stage : ℤ),(c.width : ℤ),(c.src2 : ℤ),((c.src2+2*l2wehS*c.t : ℕ) : ℤ)] ∧
      oracleLightDenseSpan r' c.rH 10 ∧
      (∀ z, (z < c.rH ∨ c.rH+10 ≤ z) → σ'.mem z = σ.mem z) ∧ r ⊆ r' := by

  obtain ⟨R1,R2,R3,R4,R5,R6,R7,R8,R11,R14,R17,R18,R21,R22,R26,R27,R29,R30⟩ := hR
  have wsp : ((lim.space : ℕ) : ℤ) ≤ lim.word := hsw
  have W (x : ℕ) (hx : x ≤ lim.space) : (x : ℤ) ≤ lim.word := l2we_wle hx wsp
  have hS : l2wehS = 20 := rfl
  have hsp' : c.src2+l2wehS*c.t+109+10+l2wehS*c.t ≤ lim.space := hsp
  have h2S : 2*l2wehS*c.t = 2*(l2wehS*c.t) := by ring
  unfold l2wehRec
  refine IEnds.setG (x := 50) (ESR.addN (ESR.addN (ESR.var R27) (ESR.mulN (ESR.const (W l2wehS (by omega)))
    (ESR.var R8) (W _ (by omega))) (W _ (by omega))) (ESR.const (W 109 (by omega))) (W _ (by omega)))
    (by simp [Expr.cost]) fun σ1 h1 h2 h3 => ?_
  have h1' : σ1.loc 50 = (c.rH : ℤ) := h1
  have Vr (τ : State) (hτ : τ.loc = σ1.loc) (n : ℕ) (hn : n ≠ 50) (x : ℤ) (hx : σ.loc n = x) :
      τ.loc n = x := by rw [hτ, h2 n hn]; exact hx
  have A (i : ℕ) (hi : i < 10) (τ : State) (hτ : τ.loc = σ1.loc) (r' : Set ℤ) :
      ESR lim τ r' (v 50 +' k i) ((c.rH+i : ℕ) : ℤ) :=
    ESR.addN (ESR.var (by rw [hτ]; exact h1')) (ESR.const (W i (by omega))) (W _ (by omega))
  refine IEnds.storeG (b := c.rH) (ESR.var h1') (ESR.addN (ESR.var h1') (ESR.const (W 10 (by omega)))
    (W _ (by omega))) (by omega) (by simp [Expr.cost]) fun σ2 p0 m0 o0 => ?_
  have q2 : σ2.loc = σ1.loc := p0
  refine IEnds.storeG (b := c.rH+1) (A 1 (by norm_num) σ2 q2 _)
    (ESR.var (Vr σ2 q2 5 (by norm_num) _ R5)) (by omega) (by simp [Expr.cost]) fun σ3 p1 m1 o1 => ?_
  have q3 : σ3.loc = σ1.loc := p1.trans q2
  refine IEnds.storeG (b := c.rH+2) (A 2 (by norm_num) σ3 q3 _)
    (ESR.var (Vr σ3 q3 6 (by norm_num) _ R6)) (by omega) (by simp [Expr.cost]) fun σ4 p2 m2 o2 => ?_
  have q4 : σ4.loc = σ1.loc := p2.trans q3
  refine IEnds.storeG (b := c.rH+3) (A 3 (by norm_num) σ4 q4 _)
    (ESR.var (Vr σ4 q4 8 (by norm_num) _ R8)) (by omega) (by simp [Expr.cost]) fun σ5 p3 m3 o3 => ?_
  have q5 : σ5.loc = σ1.loc := p3.trans q4
  refine IEnds.storeG (b := c.rH+4) (A 4 (by norm_num) σ5 q5 _)
    (ESR.var (Vr σ5 q5 29 (by norm_num) _ R29)) (by omega) (by simp [Expr.cost]) fun σ6 p4 m4 o4 => ?_
  have q6 : σ6.loc = σ1.loc := p4.trans q5
  refine IEnds.storeG (b := c.rH+5) (A 5 (by norm_num) σ6 q6 _)
    (show ESR lim σ6 _ (v 30 +' v 31) ((c.hi : ℕ) : ℤ) from ESR.addN (ESR.var (Vr σ6 q6 30 (by norm_num) _ R30)) (ESR.var (Vr σ6 q6 31 (by norm_num) _ h31)) hhi) (by omega) (by simp [Expr.cost]) fun σ7 p5 m5 o5 => ?_
  have q7 : σ7.loc = σ1.loc := p5.trans q6
  refine IEnds.storeG (b := c.rH+6) (A 6 (by norm_num) σ7 q7 _)
    (ESR.var (Vr σ7 q7 46 (by norm_num) _ h46)) (by omega) (by simp [Expr.cost]) fun σ8 p6 m6 o6 => ?_
  have q8 : σ8.loc = σ1.loc := p6.trans q7
  refine IEnds.storeG (b := c.rH+7) (A 7 (by norm_num) σ8 q8 _)
    (ESR.var (Vr σ8 q8 22 (by norm_num) _ R22)) (by omega) (by simp [Expr.cost]) fun σ9 p7 m7 o7 => ?_
  have q9 : σ9.loc = σ1.loc := p7.trans q8
  refine IEnds.storeG (b := c.rH+8) (A 8 (by norm_num) σ9 q9 _)
    (ESR.var (Vr σ9 q9 27 (by norm_num) _ R27)) (by omega) (by simp [Expr.cost]) fun σ10 p8 m8 o8 => ?_
  have q10 : σ10.loc = σ1.loc := p8.trans q9
  refine IEnds.storeG (b := c.rH+9) (A 9 (by norm_num) σ10 q10 _)
    (ESR.addN (ESR.var (Vr σ10 q10 27 (by norm_num) _ R27)) (ESR.mulN (ESR.const (W (2*l2wehS) (by omega))) (ESR.var (Vr σ10 q10 8 (by norm_num) _ R8)) (W _ (by omega))) (W _ (by omega))) (by omega) (by simp [Expr.cost]) fun σ11 p9 m9 o9 => ?_
  have q11 : σ11.loc = σ1.loc := p9.trans q10
  refine IEnds.l2vsSetL (ESR.var (show σ11.loc 50 = (c.rH : ℤ) by rw [q11]; exact h1')) (by simp [Expr.cost]) fun σ12 j1 j2 j3 => ?_
  have F : ∀ z, σ12.mem z = if c.rH ≤ z ∧ z < c.rH+10 then
      ([((c.rH+10 : ℕ) : ℤ),(c.src : ℤ),(c.w : ℤ),(c.t : ℤ),(c.base : ℤ),(c.hi : ℤ),(c.stage : ℤ),
        (c.width : ℤ),(c.src2 : ℤ),((c.src2+2*l2wehS*c.t : ℕ) : ℤ)] : List ℤ).getD (z-c.rH) 0
      else σ.mem z := by
    intro z
    rw [j3]
    by_cases g9 : z = c.rH+9
    · subst g9; rw [m9]; simp
    rw [o9 _ g9]
    by_cases g8 : z = c.rH+8
    · subst g8; rw [m8]; simp
    rw [o8 _ g8]
    by_cases g7 : z = c.rH+7
    · subst g7; rw [m7]; simp
    rw [o7 _ g7]
    by_cases g6 : z = c.rH+6
    · subst g6; rw [m6]; simp
    rw [o6 _ g6]
    by_cases g5 : z = c.rH+5
    · subst g5; rw [m5]; simp
    rw [o5 _ g5]
    by_cases g4 : z = c.rH+4
    · subst g4; rw [m4]; simp
    rw [o4 _ g4]
    by_cases g3 : z = c.rH+3
    · subst g3; rw [m3]; simp
    rw [o3 _ g3]
    by_cases g2 : z = c.rH+2
    · subst g2; rw [m2]; simp
    rw [o2 _ g2]
    by_cases g1 : z = c.rH+1
    · subst g1; rw [m1]; simp
    rw [o1 _ g1]
    by_cases g0 : z = c.rH
    · subst g0; rw [m0]; simp
    rw [o0 _ g0, h3, if_neg (by omega)]
  refine ⟨j1,?_,?_,fun z hz => by rw [F, if_neg (by omega)],fun z hz => by
    simp only [Set.mem_insert_iff]; tauto⟩
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    rw [F, if_pos (by omega)]
    interval_cases i <;> simp
  · intro i h0 h10
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have hn : n < 10 := by omega
    interval_cases n <;> simp

set_option linter.unusedVariables false in
/-- (body, native M) The prelude, the walk and the record. -/
def l2wehBody_iends.stmt {lim : Limits} {P : Program} {d b : ℕ} {σ : State} {r : Set ℤ}
    {Mm k : ℕ} (c : L2welCfg Mm k) (E : L2welData) {s p lo K : ℕ}
    (hb1 : P[b+1]? = some (l2weGeoBody (b+3))) (hb3 : P[b+3]? = some log2Body)
    (hb4 : P[b+4]? = some pcClog4Body) (hb5 : P[b+5]? = some pcCeilBody) (hd : d+1 < lim.depth)
    (I : L2welIn lim c σ r E.act s p lo K) (F : L2welWF lim c E σ.mem r) (H : L2wehWF c E σ.mem r)
    (hsp : c.rH+10+l2wehS*c.t ≤ lim.space) (_ :
    IEnds lim P d (l2wehBody b) σ r (l2wehBodyTime c K) (L2wehBodyOut c σ r)) :
    Prop := True

/-- The need of the header: the lists' word and depth. The cells cover the record and also a
gap of `S·t` above it, so that `org = spc+2S·t < fr'+S·t` fits in a word. -/
def l2wehNeed (pars : List ℕ) : Need :=
  ⟨4*(2^l2weWid pars)^2+4*2^l2weWid pars+16,2048*2^l2weWid pars,3⟩

theorem l2wehNeed_of (h : PolyNeedN l2welNeed) : PolyNeedN l2wehNeed := by
  obtain ⟨s,k,hs⟩ := h
  refine ⟨s+11,k,fun ps => ?_⟩
  obtain ⟨h1,h2,h3⟩ := hs ps
  simp only [l2welNeed] at h1 h2 h3
  have e : polyBound (s+11) k ps = 2048*polyBound s k ps := by
    unfold polyBound; rw [pow_add]; ring
  simp only [l2wehNeed]
  refine ⟨?_,?_,?_⟩ <;> rw [e] <;> omega

/-- `L2WELists` with its witnesses named. -/
def L2wehListsAt (ps : PlanStage) (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)
    (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (gh : L2Ghost) (mem : ℕ → ℤ) (live : Set ℤ)
    (r fr pr bt lt src r₀ : ℕ) (D : List (L2WJob (mid x hp) (outer x hp)))
    (aPtr bPtr reqPtr offPtr : ℕ → ℕ) : Prop :=
  L2welPanelsAt ps lim x hp hn source plan gh mem live r fr pr bt lt src r₀ D aPtr bPtr reqPtr offPtr ∧
  ∀ j : Fin D.length, ∀ i < l2weCnt D[j],
    mem (reqPtr j+i) = l2weReq x hp plan D[j] i ∧
    mem (offPtr j+i) = l2weOff x hp (l2weWid (foldedScratchOracleTask.pars x)) (l2Packed x hp plan) D j D[j] i

theorem l2wehLists_unpack {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p]
    {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {gh : L2Ghost}
    {mem : ℕ → ℤ} {live : Set ℤ} {r fr : ℕ}
    (h : L2WELists ps lim x hp hn source plan gh mem live r fr) :
    ∃ (pr bt lt src r₀ : ℕ) (D : List (L2WJob (mid x hp) (outer x hp))) (aPtr bPtr reqPtr offPtr : ℕ → ℕ),
      L2wehListsAt ps lim x hp hn source plan gh mem live r fr pr bt lt src r₀ D aPtr bPtr reqPtr
        offPtr := by
  obtain ⟨h1,h2,pr,bt,lt,src,r₀,D,aPtr,bPtr,reqPtr,offPtr,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := h
  exact ⟨pr,bt,lt,src,r₀,D,aPtr,bPtr,reqPtr,offPtr,⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩,h12⟩

set_option linter.unusedVariables false in
/-- (decode, glue M) The configuration, the data, the prelude and walk facts, the header facts. -/
def l2weh_decode.stmt {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {gh : L2Ghost} {mem : ℕ → ℤ} {live : Set ℤ}
    {r fr pr bt lt src r₀ d : ℕ} {D : List (L2WJob (mid x hp) (outer x hp))}
    {aPtr bPtr reqPtr offPtr : ℕ → ℕ}
    (hP : L2wehListsAt ps lim x hp hn source plan gh mem live r fr pr bt lt src r₀ D aPtr bPtr reqPtr
      offPtr)
    (hOk : (l2wehNeed (foldedScratchOracleTask.pars x)).Ok lim fr d) (_ :
    ∃ (c : L2welCfg (mid x hp) (outer x hp)) (E : L2welData) (s p lo K : ℕ),
      c.r = r ∧ c.fr = fr ∧ c.pr = pr ∧ c.lay = gh.lay ∧ c.src = src ∧ c.D = D ∧
      c.w = l2weWid (foldedScratchOracleTask.pars x) ∧ c.copies = l2Copies x hp plan ∧
      c.width = l2Packed x hp plan ∧ K ≤ 11*mid x hp+1 ∧
      L2welIn lim c ⟨frame [0,(r : ℤ),(fr : ℤ)],mem⟩ live E.act s p lo K ∧ L2welWF lim c E mem live ∧
      L2wehWF c E mem live ∧
      c.rH+10+l2wehS*c.t ≤ fr+(l2wehNeed (foldedScratchOracleTask.pars x)).cells) :
    Prop := True

set_option linter.unusedVariables false in
/-- (post, glue L) The output of the body gives `L2WEmitted`, with the ghost tiles of
`frontierL2WE_tiles` at `spec = rH+19`. -/
def l2weh_post.stmt {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {gh : L2Ghost} {mem : ℕ → ℤ} {live : Set ℤ}
    {r fr pr bt lt src r₀ : ℕ} {D : List (L2WJob (mid x hp) (outer x hp))}
    {aPtr bPtr reqPtr offPtr : ℕ → ℕ}
    (hTiles : stub_pi% @frontierL2WE_tiles.stmt)
    (hP : L2wehListsAt ps lim x hp hn source plan gh mem live r fr pr bt lt src r₀ D aPtr bPtr reqPtr
      offPtr)
    (hword : ((4*(2^l2weWid (foldedScratchOracleTask.pars x))^2+4*2^l2weWid (foldedScratchOracleTask.pars x)+16 : ℕ) : ℤ) ≤ lim.word)
    (c : L2welCfg (mid x hp) (outer x hp)) (hr : c.r = r) (hfr : c.fr = fr) (hsrc : c.src = src)
    (hD : c.D = D) (hw : c.w = l2weWid (foldedScratchOracleTask.pars x))
    (hwd : c.width = l2Packed x hp plan)
    {σ' : State} {live' : Set ℤ}
    (hOut : L2wehBodyOut c ⟨frame [0,(r : ℤ),(fr : ℤ)],mem⟩ live σ' live') (_ :
    L2WEmitted ps l2weW lim x hp hn source plan gh σ'.mem live' c.rH (c.rH+10)) :
    Prop := True

/-! ## Composition -/

set_option maxHeartbeats 4000000 in
/-- (composition) `frontierL2WE_header` from the parts and the tiles. -/
theorem frontierL2WE_header_of (hTiles : stub_pi% @frontierL2WE_tiles.stmt)
    (hBody : stub_pi% @l2wehBody_iends.stmt) (hDec : stub_pi% @l2weh_decode.stmt)
    (hPost : stub_pi% @l2weh_post.stmt) (hClk : stub_pi% @l2wel_clockFits.stmt)
    (hNeed : stub_pi% @l2welNeed_poly.stmt) :
    stub_pi% @frontierL2WE_header.stmt := by
  intro ps hPanel
  obtain ⟨Kc,Nc,g,hC⟩ := hClk ps.pairC hPanel
  refine ⟨{
    lib := l2wehLib
    entry := 0
    K := Kc
    N := Nc
    g := g
    need := l2wehNeed
    need_poly := l2wehNeed_of hNeed
    spec := ?_ }⟩
  intro base P hInst lim d x _ hp hn source plan gh mem live r fr hPre hOk
  obtain ⟨hb0,hb1,hb2,hb3,hb4,hb5⟩ := l2wehLib_get hInst
  obtain ⟨pr,bt,lt,src,r₀,D,aPtr,bPtr,reqPtr,offPtr,hP⟩ := l2wehLists_unpack hPre
  obtain ⟨c,E,s,p,lo,K,cr,cfr,cpr,clay,csrc,cD,cw,ccop,cwd,hK,I,F,H,hcells⟩ := hDec hP hOk
  have hd : d+1 < lim.depth := by have := hOk.depth; simp only [l2wehNeed] at this; omega
  have hsp : c.rH+10+l2wehS*c.t ≤ lim.space := by have := hOk.cells; omega
  have hR := hBody (P := P) (d := d) (b := base) (σ := ⟨frame [0,(r : ℤ),(fr : ℤ)],mem⟩) (r := live)
    c E hb1 hb3 hb4 hb5 hd I F H hsp
  obtain ⟨σ',t,live',hExec,ht,hOut⟩ := hR
  have hPG : PlanGood x hp plan ps.pairC := hP.1.1.1.2.2.1
  have hPO : L2WPlanOut x hp hn source plan D := by
    obtain ⟨⟨-,-,-,-,-,-,⟨-,-,-,hPan,-⟩,-⟩,-⟩ := hP
    rcases hPan with h0|⟨inst,hW,hG,-⟩
    · exact Or.inl h0
    · exact Or.inr ⟨inst,hW,hG⟩
  have hTime := hC x hp hn source plan D hPG hPO
  have hBT := (l2wehBodyTime_le c K).trans (l2welBodyTime_le c K)
  have ht' : c.t = D.length := by rw [L2welCfg.t,cD]
  have hDT : l2welDTime c.D = l2welDTime D := by rw [cD]
  rw [ccop,ht',hDT] at hBT
  have hword : ((4*(2^l2weWid (foldedScratchOracleTask.pars x))^2+4*2^l2weWid (foldedScratchOracleTask.pars x)+16 : ℕ) : ℤ) ≤ lim.word := by
    exact hOk.word
  obtain ⟨o0,oseg,ospan,olow,olive,ojobs⟩ := hOut
  have hfr : c.fr ≤ c.rH := by unfold L2welCfg.rH L2welCfg.src2 L2welCfg.G; omega
  refine ⟨_,by simpa using hb0,σ',t,live',c.rH,c.rH+10,?_,hExec,o0,by omega,
    by omega,by omega,?_,?_,?_,?_⟩
  · have : t ≤ 12*mid x hp+10*(11*mid x hp+1)+60*l2Copies x hp plan+60*D.length+1200+l2welDTime D := by
      omega
    exact this.trans hTime
  · simpa using oseg 0 (by simp)
  · have := ospan 0 (le_refl _) (by norm_num); simpa using this
  · intro z hz; rw [olow z (by omega)]
  · exact hPost hTiles hP hword c cr cfr csrc cD cw cwd ⟨o0,oseg,ospan,olow,olive,ojobs⟩


end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit header: the walk and the body

`l2wehWalk_done` and `l2wehBody_done` prove the parts `l2wehWalk_iends` and `l2wehBody_iends`;
the round (`l2wehRound_iends`) stays a hypothesis of the walk.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- `L2wehInv` ignores register `32`. -/
theorem L2wehInv.upd32 {Mm kk : ℕ} {c : L2welCfg Mm kk} {μ0 : ℕ → ℤ} {live0 : Set ℤ} {i : ℕ}
    {σ : State} {r : Set ℤ} (z : ℤ) (h : L2wehInv c μ0 live0 i σ r) :
    L2wehInv c μ0 live0 i { σ with loc := Function.update σ.loc 32 z } r := by
  obtain ⟨hR,h31,h46,h47,rest⟩ := h
  refine ⟨hR.of fun y hy _ _ _ _ _ _ _ _ _ _ _ _ => by simp [Function.update_apply,show y ≠ 32 by omega],
    by simp [Function.update_apply,h31],by simp [Function.update_apply,h46],
    by simp [Function.update_apply,h47],rest⟩

/-- The walk facts only read memory below `fr`. -/
theorem L2welWF.l2wehMove {lim : Limits} {Mm kk : ℕ} {c : L2welCfg Mm kk} {E : L2welData}
    {μ μ' : ℕ → ℤ} {live live' : Set ℤ} (F : L2welWF lim c E μ live)
    (hμ : ∀ z < c.fr, μ' z = μ z) (hl : live ⊆ live') : L2welWF lim c E μ' live' := by
  obtain ⟨row,rowL,htab,grp,srcL,hsrc,rows,cols,c1lt,lens,hlen,pos,runs1,sw,wO,bits,wGeo,wTop,wOff,
    wQ,wReq,hsp⟩ := F
  refine ⟨fun j hj => ?_,fun j hj q hq => hl (rowL j hj q hq),htab,fun j hj => ?_,
    fun j hj => ⟨hl (srcL j hj).1,hl (srcL j hj).2⟩,hsrc,fun j hj a ha => ?_,fun j hj b hb => ?_,c1lt,
    fun q hq => ?_,hlen,pos,runs1,sw,wO,bits,wGeo,wTop,wOff,wQ,wReq,hsp⟩
  · have e := row j hj
    rw [hμ (c.tab+8*j) (by omega),hμ (c.tab+8*j+1) (by omega),hμ (c.tab+8*j+2) (by omega),
      hμ (c.tab+8*j+3) (by omega),hμ (c.tab+8*j+4) (by omega),hμ (c.tab+8*j+5) (by omega)]
    exact e
  · obtain ⟨g4,g5,l4,l5,g6⟩ := grp j hj
    rw [hμ (E.gp j+4) (by omega),hμ (E.gp j+5) (by omega)]
    exact ⟨g4,g5,hl l4,hl l5,g6⟩
  · obtain ⟨e,l,b⟩ := rows j hj a ha
    rw [hμ _ b]; exact ⟨e,hl l,b⟩
  · obtain ⟨e0,e1,e2,l0,l1,l2,b2⟩ := cols j hj b hb
    rw [hμ (E.cp j+3*b) (by omega),hμ (E.cp j+3*b+1) (by omega),hμ (E.cp j+3*b+2) (by omega)]
    exact ⟨e0,e1,e2,hl l0,hl l1,hl l2,b2⟩
  · obtain ⟨e,l⟩ := lens q hq
    rw [hμ (c.lengths+q) (by omega)]; exact ⟨e,hl l⟩

theorem L2wehWF.l2wehMove {Mm kk : ℕ} {c : L2welCfg Mm kk} {E : L2welData}
    {μ μ' : ℕ → ℤ} {live live' : Set ℤ} (H : L2wehWF c E μ live)
    (hμ : ∀ z < c.fr, μ' z = μ z) (hl : live ⊆ live') : L2wehWF c E μ' live' := by
  refine ⟨fun j hj => ?_⟩
  obtain ⟨e,l,b,s⟩ := H.start j hj
  rw [hμ (E.gp j+8) (by omega)]; exact ⟨e,hl l,b,s⟩

theorem L2welCfg.specW_length_le {Mm kk : ℕ} (c : L2welCfg Mm kk) (j : ℕ) :
    (c.specW j).length ≤ l2wehS := by
  unfold L2welCfg.specW
  cases c.D[j]? <;> simp [l2weSpecWords, l2wehS]

/-- (walk) from the round. -/
theorem l2wehWalk_of (hRound : stub_pi% @l2wehRound_iends.stmt) : stub_pi% @l2wehWalk_iends.stmt := by
  intro lim P d b Mm kk c E μ0 live0 hb1 hb3 hd F H hsp σ r hI
  have hL : c.L = c.fr+c.copies+5+4*c.t := c.L_eq
  have htw : (c.t : ℤ) ≤ lim.word := by
    have h1 := F.hsp
    have : c.t ≤ lim.space := by omega
    exact le_trans (by exact_mod_cast this) F.sw
  refine IEnds.forVar (fun j σ r => L2wehInv c μ0 live0 j σ r) c.t
    (fun j => l2wehRoundTime c (c.t-1-j)) (hI.upd32 0)
    (fun j σ r hj h32 hI => (hRound c E hb1 hb3 hd F H hsp hj h32 hI).mono le_rfl
      fun σ' r' h => ⟨h.1,h.2.upd32 _⟩) (fun σ r _ h => h) (fun j σ r _ _ hI => ?_) htw ?_
  · obtain ⟨hR,-⟩ := hI
    obtain ⟨-,-,-,-,-,-,-,h8,-⟩ := hR
    exact ESR.var h8
  · have e : ∑ j ∈ Finset.range c.t, ((v 8).cost+l2wehRoundTime c (c.t-1-j)+7) =
        ∑ j ∈ Finset.range c.t, (l2wehRoundTime c j+8) := by
      rw [← Finset.sum_range_reflect (fun j => l2wehRoundTime c j+8) c.t]
      exact Finset.sum_congr rfl fun j _ => by simp only [Expr.cost]; omega
    rw [e]; unfold l2wehWalkTime; simp only [Expr.cost]; omega


set_option maxHeartbeats 4000000 in
/-- (body) from the walk. -/
theorem l2wehBody_of (hWalk : stub_pi% @l2wehWalk_iends.stmt) : stub_pi% @l2wehBody_iends.stmt := by
  intro lim P d b σ r Mm kk c E s p lo K hb1 hb3 hb4 hb5 hd I F H hsp
  unfold l2wehBody l2wehBodyTime
  refine IEnds.seq (l2welPreTime c K) (l2welPre_iends c hb4 hb5 (by omega) I) ?_ (by omega)
  rintro σ1 r1 ⟨R,h28,h31,hpre,hlow,hsub,hlive⟩
  have R' := R
  obtain ⟨R1,R2,R3,R4,R5,R6,R7,R8,R11,R14,R17,R18,R21,R22,R26,R27,R29,R30⟩ := R'
  have hb : (c.base : ℤ)-(c.width : ℤ) = (c.stage : ℤ) := by
    simp only [L2welCfg.base,L2welCfg.stage]; push_cast; ring
  have hst : c.stage ≤ c.P0+(c.D.map (l2weBlk c.w)).sum := by
    unfold L2welCfg.stage L2welCfg.P0 L2welCfg.base; omega
  have hstW : (c.stage : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hst) F.wTop
  have h0W : ((0 : ℕ) : ℤ) ≤ lim.word := le_trans (by positivity) hstW
  refine IEnds.setG (x := 46) (ESR.sub (ESR.var R29) (ESR.var R22)
    (by rw [hb,abs_of_nonneg (by positivity)]; exact hstW)) (by simp only [Expr.cost]; omega) fun σ2 f1 f2 f3 => ?_
  refine IEnds.setG (x := 47) (ESR.const h0W) (by simp only [Expr.cost]; omega) fun σ3 g1 g2 g3 => ?_
  have ht : c.t = c.D.length := rfl
  have hI0 : L2wehInv c σ1.mem r1 0 σ3 r1 := by
    refine ⟨R.of fun y hy _ _ _ _ _ _ _ _ _ _ _ _ => by rw [g2 y (by omega),f2 y (by omega)],?_,?_,?_,
      subset_refl _,fun z _ => by rw [g3,f3],fun j hj1 hj2 => by omega⟩
    · rw [g2 31 (by norm_num),f2 31 (by norm_num),h31]; simp [ht]
    · rw [g2 46 (by norm_num),f1,hb]
    · rw [g1]; simp [ht]
  have F1 := F.l2wehMove (fun z hz => hlow z (Or.inl hz)) hsub
  have H1 := H.l2wehMove (fun z hz => hlow z (Or.inl hz)) hsub
  refine IEnds.seq (l2wehWalkTime c) (hWalk c E hb1 hb3 hd F1 H1 hsp hI0) ?_ (by simp only [Expr.cost]; omega)
  rintro σ4 r4 ⟨hR4,h31',h46',h47',hl4,hm4,hj4⟩
  have h31'' : σ4.loc 31 = (((c.D.map (l2weBlk c.w)).sum : ℕ) : ℤ) := by rw [h31']; simp
  refine (l2wehRec_iends c hR4 h31'' h46' hsp F.sw F.wTop).mono (by simp only [Expr.cost]; omega) ?_
  rintro σ5 r5 ⟨o0,oseg,ospan,olow,olive⟩
  have hfr : c.fr+c.copies+1 ≤ c.G := le_refl _
  have hS2 : c.rH = c.src2+l2wehS*c.t+109 := rfl
  have hG2 : c.src2 = c.G+4 := rfl
  refine ⟨o0,oseg,ospan,fun z hz => ?_,fun z hz => olive (hl4 (hsub hz)),fun j hj => ?_⟩
  · rw [olow z (Or.inl (by omega)),hm4 z (Or.inl (by omega)),hlow z (Or.inl hz)]
  · obtain ⟨hs,hsp'⟩ := hj4 j (by omega) hj
    have hlen := c.specW_length_le j
    have hjt : l2wehS*j+l2wehS ≤ l2wehS*c.t := by
      have : j+1 ≤ c.t := hj
      calc l2wehS*j+l2wehS = l2wehS*(j+1) := by ring
        _ ≤ l2wehS*c.t := Nat.mul_le_mul_left _ this
    refine ⟨fun i hi => ?_,fun i h0 h1 => olive (hsp' i h0 h1)⟩
    rw [olow _ (Or.inl (by omega))]
    exact hs i hi


end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit header: one round of the walk

`l2wehRound_done` proves `l2wehRound_iends`: the round for job `j = t-1-i` writes the 20 spec
words `l2weSpecWords` of job `j` at `spc+20j`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- The arena constants lie below the span. -/
theorem l2weh_span_ge (d : ℕ) : l2wehMeta ≤ l2weSpan d ∧ l2wAction.rows ≤ l2weSpan d ∧
    l2wAction.inner ≤ l2weSpan d ∧ l2wAction.cols ≤ l2weSpan d ∧ l2wAction.rank ≤ l2weSpan d := by
  obtain ⟨hL,hRt,hO,-⟩ := l2we_pos
  have hin : 0 < l2wAction.inner := by
    unfold l2weL at hL; rcases Nat.eq_zero_or_pos l2wAction.inner with h|h
    · rw [h] at hL; simp at hL
    · exact h
  have hro : 0 < l2wAction.rows := by
    unfold l2weL at hL; rcases Nat.eq_zero_or_pos l2wAction.rows with h|h
    · rw [h] at hL; simp at hL
    · exact h
  have h1 : l2wAction.rows ≤ l2weL := Nat.le_mul_of_pos_right _ hin
  have h2 : l2wAction.inner ≤ l2weL := Nat.le_mul_of_pos_left _ hro
  have h3 : l2wAction.cols ≤ l2weRt := Nat.le_mul_of_pos_left _ hin
  have h4 : l2wAction.rank = l2weK := rfl
  rw [l2we_span_eq]
  unfold l2weC0 l2weC1 l2wehMeta
  omega

/-- The arena metadata of an arena at `st`. -/
theorem l2weh_meta (st d : ℕ) : (l2weArena st d).metadata.start = st+l2wehMeta := by
  simp only [l2weArena,SelectorTileArena.metadata,SelectorTileArena.outCoef,
    SelectorTileArena.rightCoef,SelectorTileArena.leftCoef,SelectorTileArena.leftWidth,
    SelectorTileArena.rightWidth,SelectorTileArena.outWidth,l2wehMeta,l2weK,l2weL,l2weRt,l2weO]
  ring

/-- The spec words of job `j`, in the form the round computes them. -/
theorem l2weh_specW_eq {Mm kk : ℕ} (c : L2welCfg Mm kk) (j : ℕ) (hj : j < c.t)
    (hst : c.startF j < kk) :
    c.specW j = [((c.base+11*j : ℕ) : ℤ),((c.stF c.w j+l2wehMeta : ℕ) : ℤ),
      ((c.P0+c.accF c.w j : ℕ) : ℤ),((c.base+11*c.t+c.startF j*c.width : ℕ) : ℤ),((0 : ℕ) : ℤ),
      ((l2weR c.D j : ℕ) : ℤ),((l2weR c.D j+c.nrF j*c.ncF j : ℕ) : ℤ),((c.nrF j*c.ncF j : ℕ) : ℤ),
      ((l2weDiv (c.depF j) : ℕ) : ℤ),((l2weBits c.w (c.depF j) : ℕ) : ℤ),
      ((c.P0+c.accF c.w j+c.nrF j*c.ncF j+6 : ℕ) : ℤ),((c.P0+c.accF c.w j+c.nrF j*c.ncF j : ℕ) : ℤ),
      ((c.stF c.w j : ℕ) : ℤ),((c.depF j : ℕ) : ℤ),((l2wAction.rows : ℕ) : ℤ),
      ((l2wAction.inner : ℕ) : ℤ),((l2wAction.cols : ℕ) : ℤ),((l2wAction.rank : ℕ) : ℤ),((0 : ℕ) : ℤ),
      ((c.stage : ℕ) : ℤ)] := by
  have hjD : j < c.D.length := hj
  have e1 : c.D[j]? = some c.D[j] := List.getElem?_eq_getElem hjD
  have hstart : c.startF j = c.D[j].grp.start := by
    unfold L2welCfg.startF; rw [l2wel_getD_map _ _ _ hjD]
  have hP : l2weP c.w c.width c.D j = c.P0+c.accF c.w j := by
    unfold l2weP l2weBank l2weBase l2weStage L2welCfg.P0 L2welCfg.base L2welCfg.accF L2welCfg.sigma
    rfl
  have hc : l2weCnt c.D[j] = c.nrF j*c.ncF j := by
    unfold L2welCfg.nrF L2welCfg.ncF l2welNr l2welNc
    rw [l2wel_getD_map _ _ _ hjD,l2wel_getD_map _ _ _ hjD]; rfl
  have hd : c.D[j].depth = c.depF j := by
    unfold L2welCfg.depF; rw [l2wel_getD_map _ _ _ hjD]
  have hSt : l2weSt c.w c.width c.D j c.D[j] = c.stF c.w j := by
    unfold l2weSt L2welCfg.stF; rw [hP,hc,hd]
  unfold L2welCfg.specW
  rw [e1]
  simp only [Option.map_some,Option.getD_some,l2weSpecWords,List.cons_append,List.nil_append]
  rw [hSt,l2weh_meta,hP,hc,hd,← hstart,Nat.mod_eq_of_lt hst]
  rfl

set_option maxHeartbeats 40000000 in
/-- (round) One round of the header walk. -/
theorem l2wehRound_done : stub_pi% @l2wehRound_iends.stmt := by
  intro lim P d b Mm kk c E μ0 live0 hb1 hb3 hd F H hsp i hi s0 r h32 hI
  obtain ⟨hR,h31,h46,h47,hl0,hm0,hjobs⟩ := hI
  have hR' := hR
  obtain ⟨R1,R2,R3,R4,R5,R6,R7,R8,R11,R14,R17,R18,R21,R22,R26,R27,R29,R30⟩ := hR'
  obtain ⟨j, hjd⟩ : ∃ j, j = c.t-1-i := ⟨_, rfl⟩
  rw [← hjd]
  have hj : j < c.t := by omega
  have hti : c.t-i = j+1 := by omega
  have htj : c.t-(i+1) = j := by omega
  have h31' : s0.loc 31 = ((c.accF c.w j : ℕ) : ℤ) := by rw [h31,hti]; try rfl
  have h47' : s0.loc 47 = ((((c.D.drop (j+1)).map l2weCnt).sum : ℕ) : ℤ) := by rw [h47,hti]
  rw [hti] at hjobs
  have EC : ∀ {σ : State} {r : Set ℤ} {e : Expr} {z z' : ℤ}, ESR lim σ r e z → z = z' →
      ESR lim σ r e z' := fun h e => e ▸ h
  have hsw := F.sw
  have W (x : ℕ) (hx : x ≤ lim.space) : (x : ℤ) ≤ lim.word := l2we_wle hx hsw
  have WH (x : ℕ) (hx : x ≤ c.P0+(c.D.map (l2weBlk c.w)).sum) : (x : ℤ) ≤ lim.word :=
    l2we_wle hx F.wTop
  have hW0 : (0 : ℤ) ≤ lim.word := le_trans (by positivity) (W 0 (by first | omega_lite | omega))
  have hL : c.L = c.fr+c.copies+5+4*c.t := c.L_eq
  have hG : c.G = c.fr+c.copies+1 := rfl
  have hS2 : c.src2 = c.G+4 := rfl
  have hS : l2wehS = 20 := rfl
  have hsp' : c.src2+l2wehS*c.t+109+10+l2wehS*c.t ≤ lim.space := hsp
  have hSj : l2wehS*j+l2wehS ≤ l2wehS*c.t := by
    calc l2wehS*j+l2wehS = l2wehS*(j+1) := by ring
      _ ≤ l2wehS*c.t := Nat.mul_le_mul_left _ hj
  have htab := F.htab
  have htab8 : c.tab+8*j+6 ≤ c.fr := by omega
  obtain ⟨w0,w1,w2,w3,w4,w5⟩ := F.row j hj
  have hstart := H.start j hj
  have hgp : E.gp j+9 ≤ c.fr := hstart.2.2.1
  have hstk : c.startF j < kk := hstart.2.2.2
  have hcnt := c.cnt_le_sigma j hj
  have hacc := c.acc_le c.w j hj
  have hct := c.cnt_drop j hj
  have hbd := c.blk_drop c.w j hj
  have hFsp := F.hsp
  have hTW : (c.t : ℤ) ≤ lim.word := W _ (by first | omega_lite | omega)
  have hP0 : c.P0 = c.base+11*c.t+kk*c.width := rfl
  have hbase : c.base = 128+2*c.sigma+c.width := rfl
  have hstage : c.stage = 128+2*c.sigma := rfl
  have hstF : c.stF c.w j = c.P0+c.accF c.w j+c.nrF j*c.ncF j+6+l2weBits c.w (c.depF j) := rfl
  have hspan := l2weh_span_ge (c.depF j)
  have hswk : c.startF j*c.width ≤ kk*c.width := Nat.mul_le_mul_right _ hstk.le
  have hsw3 : c.startF j*c.width ≤ c.P0+(c.D.map (l2weBlk c.w)).sum := by omega
  have htd : ((c.D.take j).map l2weCnt).sum+((c.D.drop j).map l2weCnt).sum = c.sigma := by
    rw [List.map_take,List.map_drop,List.sum_take_add_sum_drop]; rfl
  have hRle : l2weR c.D j+c.nrF j*c.ncF j ≤ c.stage := by unfold l2weR; omega
  have hRv : (c.stage : ℤ)-((2*(((c.D.drop (j+1)).map l2weCnt).sum+c.nrF j*c.ncF j) : ℕ) : ℤ) =
      ((l2weR c.D j : ℕ) : ℤ) := by unfold l2weR; omega
  have hblk : ((c.accF c.w j+c.nrF j*c.ncF j+6+l2weBits c.w (c.depF j)+l2weSpan (c.depF j) : ℕ) : ℤ) =
      ((((c.D.drop j).map (l2weBlk c.w)).sum : ℕ) : ℤ) := by rw [hbd]; push_cast; ring
  have hSL : c.L+2*c.sigma+8 ≤ lim.space := hFsp
  unfold l2wehRound l2wehRoundTime
  -- registers
  refine IEnds.setG (x := 33) (show ESR lim s0 _ _ ((j : ℕ) : ℤ) from EC (ESR.sub (ESR.sub (ESR.var R8) (ESR.const (W 1 (by first | omega_lite | omega))) (by rw [abs_le]; constructor <;> omega)) (ESR.var h32) (by rw [abs_le]; constructor <;> omega)) (by first | omega_lite | omega))
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun s1 v1 f1 m1 => ?_
  refine IEnds.setG (x := 25) (show ESR lim s1 _ _ ((c.tab+8*j : ℕ) : ℤ) from ESR.addN (ESR.var (show s1.loc 7 = (c.tab : ℤ) by rw [f1 7 (by norm_num)]; exact R7)) (ESR.mulN (ESR.const (W 8 (by first | omega_lite | omega))) (ESR.var v1) (W _ (by first | omega_lite | omega))) (W _ (by first | omega_lite | omega)))
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun s2 v2 f2 m2 => ?_
  refine IEnds.setG (x := 35) (show ESR lim s2 _ _ ((c.nrF j : ℕ) : ℤ) from ESR.load (ESR.addN (ESR.var v2) (ESR.const (W 1 (by first | omega_lite | omega))) (W _ (by first | omega_lite | omega))) (by first | omega_lite | omega)
      (show s2.mem (c.tab+8*j+1) = ((c.nrF j : ℕ) : ℤ) by rw [m2, m1, hm0 (c.tab+8*j+1) (Or.inl (by first | omega_lite | omega))]; exact w1)
      (hl0 (F.rowL j hj 1 (by norm_num))))
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun s3 v3 f3 m3 => ?_
  refine IEnds.setG (x := 37) (show ESR lim s3 _ _ ((c.ncF j : ℕ) : ℤ) from ESR.load (ESR.addN (ESR.var (show s3.loc 25 = ((c.tab+8*j : ℕ) : ℤ) by rw [f3 25 (by norm_num)]; exact v2)) (ESR.const (W 3 (by first | omega_lite | omega))) (W _ (by first | omega_lite | omega))) (by first | omega_lite | omega)
      (show s3.mem (c.tab+8*j+3) = ((c.ncF j : ℕ) : ℤ) by rw [m3, m2, m1, hm0 (c.tab+8*j+3) (Or.inl (by first | omega_lite | omega))]; exact w3)
      (hl0 (F.rowL j hj 3 (by norm_num))))
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun s4 v4 f4 m4 => ?_
  refine IEnds.setG (x := 38) (show ESR lim s4 _ _ ((c.depF j : ℕ) : ℤ) from ESR.load (ESR.addN (ESR.var (show s4.loc 25 = ((c.tab+8*j : ℕ) : ℤ) by rw [f4 25 (by norm_num), f3 25 (by norm_num)]; exact v2)) (ESR.const (W 4 (by first | omega_lite | omega))) (W _ (by first | omega_lite | omega))) (by first | omega_lite | omega)
      (show s4.mem (c.tab+8*j+4) = ((c.depF j : ℕ) : ℤ) by rw [m4, m3, m2, m1, hm0 (c.tab+8*j+4) (Or.inl (by first | omega_lite | omega))]; exact w4)
      (hl0 (F.rowL j hj 4 (by norm_num))))
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun s5 v5 f5 m5 => ?_
  refine IEnds.setG (x := 39) (show ESR lim s5 _ _ ((E.gp j : ℕ) : ℤ) from ESR.load (ESR.addN (ESR.var (show s5.loc 25 = ((c.tab+8*j : ℕ) : ℤ) by rw [f5 25 (by norm_num), f4 25 (by norm_num), f3 25 (by norm_num)]; exact v2)) (ESR.const (W 5 (by first | omega_lite | omega))) (W _ (by first | omega_lite | omega))) (by first | omega_lite | omega)
      (show s5.mem (c.tab+8*j+5) = ((E.gp j : ℕ) : ℤ) by rw [m5, m4, m3, m2, m1, hm0 (c.tab+8*j+5) (Or.inl (by first | omega_lite | omega))]; exact w5)
      (hl0 (F.rowL j hj 5 (by norm_num))))
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun s6 v6 f6 m6 => ?_
  refine IEnds.setG (x := 40) (show ESR lim s6 _ _ ((c.nrF j*c.ncF j : ℕ) : ℤ) from ESR.mulN (ESR.var (show s6.loc 35 = ((c.nrF j : ℕ) : ℤ) by rw [f6 35 (by norm_num), f5 35 (by norm_num), f4 35 (by norm_num)]; exact v3)) (ESR.var (show s6.loc 37 = ((c.ncF j : ℕ) : ℤ) by rw [f6 37 (by norm_num), f5 37 (by norm_num)]; exact v4)) (W _ (by first | omega_lite | omega)))
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun s7 v7 f7 m7 => ?_
  refine IEnds.callG (x := 41) (l2weGeo_imeets (d := d+1) (μ := s7.mem) (r := r) hb1 hb3 (F.wGeo j hj)
    (by first | omega_lite | omega) hsw hd)
    (List.Forall₂.cons (ESR.var (show s7.loc 6 = (c.w : ℤ) by rw [f7 6 (by norm_num), f6 6 (by norm_num), f5 6 (by norm_num), f4 6 (by norm_num), f3 6 (by norm_num), f2 6 (by norm_num), f1 6 (by norm_num)]; exact R6)) (List.Forall₂.cons (ESR.var (show s7.loc 38 = ((c.depF j : ℕ) : ℤ) by rw [f7 38 (by norm_num), f6 38 (by norm_num)]; exact v5)) (List.Forall₂.cons (ESR.var (show s7.loc 26 = (c.G : ℤ) by rw [f7 26 (by norm_num), f6 26 (by norm_num), f5 26 (by norm_num), f4 26 (by norm_num), f3 26 (by norm_num), f2 26 (by norm_num), f1 26 (by norm_num)]; exact R26)) List.Forall₂.nil)))
    (by first | omega_lite | omega) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)
    fun ret μ' rc ⟨⟨G0,G1,G2,G3,gso⟩,rsub,gl⟩ s8 v8 f8 m8 => ?_
  have G1' : μ' (c.G+1) = ((l2weBits c.w (c.depF j) : ℕ) : ℤ) := by
    rw [G1]; unfold l2weBits; have := F.bits j hj; omega
  have lG (q : ℕ) (hq : q < 4) : ((c.G+q : ℕ) : ℤ) ∈ rc := gl q hq
  have lr (z : ℤ) (hz : z ∈ r) : z ∈ rc := rsub hz
  refine IEnds.setG (x := 42) (show ESR lim s8 _ _ ((c.P0+c.accF c.w j : ℕ) : ℤ) from ESR.addN (ESR.var (show s8.loc 30 = (c.P0 : ℤ) by rw [f8 30 (by norm_num), f7 30 (by norm_num), f6 30 (by norm_num), f5 30 (by norm_num), f4 30 (by norm_num), f3 30 (by norm_num), f2 30 (by norm_num), f1 30 (by norm_num)]; exact R30)) (ESR.var (show s8.loc 31 = ((c.accF c.w j : ℕ) : ℤ) by rw [f8 31 (by norm_num), f7 31 (by norm_num), f6 31 (by norm_num), f5 31 (by norm_num), f4 31 (by norm_num), f3 31 (by norm_num), f2 31 (by norm_num), f1 31 (by norm_num)]; exact h31')) (WH _ (by first | omega_lite | omega)))
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun s9 v9 f9 m9 => ?_
  refine IEnds.setG (x := 43) (show ESR lim s9 _ _ ((c.stF c.w j : ℕ) : ℤ) from ESR.addN (ESR.addN (ESR.addN (ESR.var v9) (ESR.var (show s9.loc 40 = ((c.nrF j*c.ncF j : ℕ) : ℤ) by rw [f9 40 (by norm_num), f8 40 (by norm_num)]; exact v7)) (WH _ (by first | omega_lite | omega))) (ESR.const (W 6 (by first | omega_lite | omega))) (WH _ (by first | omega_lite | omega)))
      (ESR.load (ESR.addN (ESR.var (show s9.loc 26 = (c.G : ℤ) by rw [f9 26 (by norm_num), f8 26 (by norm_num), f7 26 (by norm_num), f6 26 (by norm_num), f5 26 (by norm_num), f4 26 (by norm_num), f3 26 (by norm_num), f2 26 (by norm_num), f1 26 (by norm_num)]; exact R26)) (ESR.const (W 1 (by first | omega_lite | omega))) (W _ (by first | omega_lite | omega))) (by first | omega_lite | omega) (show s9.mem (c.G+1) = ((l2weBits c.w (c.depF j) : ℕ) : ℤ) by rw [m9, m8]; exact G1') (lG 1 (by norm_num)))
      (WH _ (by first | omega_lite | omega)))
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun s10 v10 f10 m10 => ?_
  refine IEnds.setG (x := 47) (show ESR lim s10 _ _ ((((c.D.drop (j+1)).map l2weCnt).sum+c.nrF j*c.ncF j : ℕ) : ℤ) from ESR.addN (ESR.var (show s10.loc 47 = ((((c.D.drop (j+1)).map l2weCnt).sum : ℕ) : ℤ) by rw [f10 47 (by norm_num), f9 47 (by norm_num), f8 47 (by norm_num), f7 47 (by norm_num), f6 47 (by norm_num), f5 47 (by norm_num), f4 47 (by norm_num), f3 47 (by norm_num), f2 47 (by norm_num), f1 47 (by norm_num)]; exact h47')) (ESR.var (show s10.loc 40 = ((c.nrF j*c.ncF j : ℕ) : ℤ) by rw [f10 40 (by norm_num), f9 40 (by norm_num), f8 40 (by norm_num)]; exact v7)) (W _ (by first | omega_lite | omega)))
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun s11 v11 f11 m11 => ?_
  refine IEnds.setG (x := 48) (show ESR lim s11 _ _ ((l2weR c.D j : ℕ) : ℤ) from EC (ESR.sub (ESR.var (show s11.loc 46 = (c.stage : ℤ) by rw [f11 46 (by norm_num), f10 46 (by norm_num), f9 46 (by norm_num), f8 46 (by norm_num), f7 46 (by norm_num), f6 46 (by norm_num), f5 46 (by norm_num), f4 46 (by norm_num), f3 46 (by norm_num), f2 46 (by norm_num), f1 46 (by norm_num)]; exact h46)) (ESR.mulN (ESR.const (W 2 (by first | omega_lite | omega))) (ESR.var v11) (W _ (by first | omega_lite | omega))) (by rw [hRv]; exact abs_le.mpr ⟨by omega, WH _ (by first | omega_lite | omega)⟩)) hRv)
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun s12 v12 f12 m12 => ?_
  refine IEnds.setG (x := 44) (show ESR lim s12 _ _ ((c.src2+l2wehS*j : ℕ) : ℤ) from ESR.addN (ESR.var (show s12.loc 27 = (c.src2 : ℤ) by rw [f12 27 (by norm_num), f11 27 (by norm_num), f10 27 (by norm_num), f9 27 (by norm_num), f8 27 (by norm_num), f7 27 (by norm_num), f6 27 (by norm_num), f5 27 (by norm_num), f4 27 (by norm_num), f3 27 (by norm_num), f2 27 (by norm_num), f1 27 (by norm_num)]; exact R27)) (ESR.mulN (ESR.const (W l2wehS (by first | omega_lite | omega))) (ESR.var (show s12.loc 33 = ((j : ℕ) : ℤ) by rw [f12 33 (by norm_num), f11 33 (by norm_num), f10 33 (by norm_num), f9 33 (by norm_num), f8 33 (by norm_num), f7 33 (by norm_num), f6 33 (by norm_num), f5 33 (by norm_num), f4 33 (by norm_num), f3 33 (by norm_num), f2 33 (by norm_num)]; exact v1)) (W _ (by first | omega_lite | omega))) (W _ (by first | omega_lite | omega)))
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun s13 v13 f13 m13 => ?_
  -- the spec words
  refine IEnds.storeG (b := c.src2+l2wehS*j) (ESR.var v13)
    (ESR.addN (ESR.var (show s13.loc 29 = (c.base : ℤ) by rw [f13 29 (by norm_num), f12 29 (by norm_num), f11 29 (by norm_num), f10 29 (by norm_num), f9 29 (by norm_num), f8 29 (by norm_num), f7 29 (by norm_num), f6 29 (by norm_num), f5 29 (by norm_num), f4 29 (by norm_num), f3 29 (by norm_num), f2 29 (by norm_num), f1 29 (by norm_num)]; exact R29)) (ESR.mulN (ESR.const (W 11 (by first | omega_lite | omega))) (ESR.var (show s13.loc 33 = ((j : ℕ) : ℤ) by rw [f13 33 (by norm_num), f12 33 (by norm_num), f11 33 (by norm_num), f10 33 (by norm_num), f9 33 (by norm_num), f8 33 (by norm_num), f7 33 (by norm_num), f6 33 (by norm_num), f5 33 (by norm_num), f4 33 (by norm_num), f3 33 (by norm_num), f2 33 (by norm_num)]; exact v1)) (WH _ (by first | omega_lite | omega))) (WH _ (by first | omega_lite | omega)))
    (by first | omega_lite | omega) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun s14 f14 v14 m14 => ?_
  refine IEnds.storeG (b := c.src2+l2wehS*j+1) (ESR.addN (ESR.var (show s14.loc 44 = ((c.src2+l2wehS*j : ℕ) : ℤ) by rw [f14]; exact v13)) (ESR.const (W 1 (by first | omega_lite | omega))) (W _ (by first | omega_lite | omega)))
    (ESR.addN (ESR.var (show s14.loc 43 = ((c.stF c.w j : ℕ) : ℤ) by rw [f14, f13 43 (by norm_num), f12 43 (by norm_num), f11 43 (by norm_num)]; exact v10)) (ESR.const (WH l2wehMeta (by first | omega_lite | omega))) (WH _ (by first | omega_lite | omega)))
    (by first | omega_lite | omega) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun s15 f15 v15 m15 => ?_
  refine IEnds.storeG (b := c.src2+l2wehS*j+2) (ESR.addN (ESR.var (show s15.loc 44 = ((c.src2+l2wehS*j : ℕ) : ℤ) by rw [f15, f14]; exact v13)) (ESR.const (W 2 (by first | omega_lite | omega))) (W _ (by first | omega_lite | omega)))
    ((ESR.var (show s15.loc 42 = ((c.P0+c.accF c.w j : ℕ) : ℤ) by rw [f15, f14, f13 42 (by norm_num), f12 42 (by norm_num), f11 42 (by norm_num), f10 42 (by norm_num)]; exact v9)))
    (by first | omega_lite | omega) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun s16 f16 v16 m16 => ?_
  refine IEnds.storeG (b := c.src2+l2wehS*j+3) (ESR.addN (ESR.var (show s16.loc 44 = ((c.src2+l2wehS*j : ℕ) : ℤ) by rw [f16, f15, f14]; exact v13)) (ESR.const (W 3 (by first | omega_lite | omega))) (W _ (by first | omega_lite | omega)))
    (ESR.addN (ESR.addN (ESR.var (show s16.loc 29 = (c.base : ℤ) by rw [f16, f15, f14, f13 29 (by norm_num), f12 29 (by norm_num), f11 29 (by norm_num), f10 29 (by norm_num), f9 29 (by norm_num), f8 29 (by norm_num), f7 29 (by norm_num), f6 29 (by norm_num), f5 29 (by norm_num), f4 29 (by norm_num), f3 29 (by norm_num), f2 29 (by norm_num), f1 29 (by norm_num)]; exact R29)) (ESR.mulN (ESR.const (W 11 (by first | omega_lite | omega))) (ESR.var (show s16.loc 8 = (c.t : ℤ) by rw [f16, f15, f14, f13 8 (by norm_num), f12 8 (by norm_num), f11 8 (by norm_num), f10 8 (by norm_num), f9 8 (by norm_num), f8 8 (by norm_num), f7 8 (by norm_num), f6 8 (by norm_num), f5 8 (by norm_num), f4 8 (by norm_num), f3 8 (by norm_num), f2 8 (by norm_num), f1 8 (by norm_num)]; exact R8)) (WH _ (by first | omega_lite | omega))) (WH _ (by first | omega_lite | omega)))
      (ESR.mulN (ESR.load (ESR.addN (ESR.var (show s16.loc 39 = ((E.gp j : ℕ) : ℤ) by rw [f16, f15, f14, f13 39 (by norm_num), f12 39 (by norm_num), f11 39 (by norm_num), f10 39 (by norm_num), f9 39 (by norm_num), f8 39 (by norm_num), f7 39 (by norm_num)]; exact v6)) (ESR.const (W 8 (by first | omega_lite | omega))) (W _ (by first | omega_lite | omega))) (by first | omega_lite | omega) (show s16.mem (E.gp j+8) = ((c.startF j : ℕ) : ℤ) by rw [m16 (E.gp j+8) (by first | omega_lite | omega), m15 (E.gp j+8) (by first | omega_lite | omega), m14 (E.gp j+8) (by first | omega_lite | omega), m13, m12, m11, m10, m9, m8, gso (E.gp j+8) (Or.inl (by first | omega_lite | omega)), m7, m6, m5, m4, m3, m2, m1, hm0 (E.gp j+8) (Or.inl (by first | omega_lite | omega))]; exact hstart.1) (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (lr _ (hl0 hstart.2.1))))))
        (ESR.var (show s16.loc 22 = (c.width : ℤ) by rw [f16, f15, f14, f13 22 (by norm_num), f12 22 (by norm_num), f11 22 (by norm_num), f10 22 (by norm_num), f9 22 (by norm_num), f8 22 (by norm_num), f7 22 (by norm_num), f6 22 (by norm_num), f5 22 (by norm_num), f4 22 (by norm_num), f3 22 (by norm_num), f2 22 (by norm_num), f1 22 (by norm_num)]; exact R22)) (WH _ hsw3)) (WH _ (by first | omega_lite | omega)))
    (by first | omega_lite | omega) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun s17 f17 v17 m17 => ?_
  refine IEnds.storeG (b := c.src2+l2wehS*j+4) (ESR.addN (ESR.var (show s17.loc 44 = ((c.src2+l2wehS*j : ℕ) : ℤ) by rw [f17, f16, f15, f14]; exact v13)) (ESR.const (W 4 (by first | omega_lite | omega))) (W _ (by first | omega_lite | omega)))
    (ESR.const (W 0 (by first | omega_lite | omega)))
    (by first | omega_lite | omega) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun s18 f18 v18 m18 => ?_
  refine IEnds.storeG (b := c.src2+l2wehS*j+5) (ESR.addN (ESR.var (show s18.loc 44 = ((c.src2+l2wehS*j : ℕ) : ℤ) by rw [f18, f17, f16, f15, f14]; exact v13)) (ESR.const (W 5 (by first | omega_lite | omega))) (W _ (by first | omega_lite | omega)))
    ((ESR.var (show s18.loc 48 = ((l2weR c.D j : ℕ) : ℤ) by rw [f18, f17, f16, f15, f14, f13 48 (by norm_num)]; exact v12)))
    (by first | omega_lite | omega) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun s19 f19 v19 m19 => ?_
  refine IEnds.storeG (b := c.src2+l2wehS*j+6) (ESR.addN (ESR.var (show s19.loc 44 = ((c.src2+l2wehS*j : ℕ) : ℤ) by rw [f19, f18, f17, f16, f15, f14]; exact v13)) (ESR.const (W 6 (by first | omega_lite | omega))) (W _ (by first | omega_lite | omega)))
    (ESR.addN (ESR.var (show s19.loc 48 = ((l2weR c.D j : ℕ) : ℤ) by rw [f19, f18, f17, f16, f15, f14, f13 48 (by norm_num)]; exact v12)) (ESR.var (show s19.loc 40 = ((c.nrF j*c.ncF j : ℕ) : ℤ) by rw [f19, f18, f17, f16, f15, f14, f13 40 (by norm_num), f12 40 (by norm_num), f11 40 (by norm_num), f10 40 (by norm_num), f9 40 (by norm_num), f8 40 (by norm_num)]; exact v7)) (WH _ (by first | omega_lite | omega)))
    (by first | omega_lite | omega) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun s20 f20 v20 m20 => ?_
  refine IEnds.storeG (b := c.src2+l2wehS*j+7) (ESR.addN (ESR.var (show s20.loc 44 = ((c.src2+l2wehS*j : ℕ) : ℤ) by rw [f20, f19, f18, f17, f16, f15, f14]; exact v13)) (ESR.const (W 7 (by first | omega_lite | omega))) (W _ (by first | omega_lite | omega)))
    ((ESR.var (show s20.loc 40 = ((c.nrF j*c.ncF j : ℕ) : ℤ) by rw [f20, f19, f18, f17, f16, f15, f14, f13 40 (by norm_num), f12 40 (by norm_num), f11 40 (by norm_num), f10 40 (by norm_num), f9 40 (by norm_num), f8 40 (by norm_num)]; exact v7)))
    (by first | omega_lite | omega) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun s21 f21 v21 m21 => ?_
  refine IEnds.storeG (b := c.src2+l2wehS*j+8) (ESR.addN (ESR.var (show s21.loc 44 = ((c.src2+l2wehS*j : ℕ) : ℤ) by rw [f21, f20, f19, f18, f17, f16, f15, f14]; exact v13)) (ESR.const (W 8 (by first | omega_lite | omega))) (W _ (by first | omega_lite | omega)))
    (ESR.load (ESR.addN (ESR.var (show s21.loc 26 = (c.G : ℤ) by rw [f21, f20, f19, f18, f17, f16, f15, f14, f13 26 (by norm_num), f12 26 (by norm_num), f11 26 (by norm_num), f10 26 (by norm_num), f9 26 (by norm_num), f8 26 (by norm_num), f7 26 (by norm_num), f6 26 (by norm_num), f5 26 (by norm_num), f4 26 (by norm_num), f3 26 (by norm_num), f2 26 (by norm_num), f1 26 (by norm_num)]; exact R26)) (ESR.const (W 3 (by first | omega_lite | omega))) (W _ (by first | omega_lite | omega))) (by first | omega_lite | omega) (show s21.mem (c.G+3) = ((l2weDiv (c.depF j) : ℕ) : ℤ) by rw [m21 (c.G+3) (by first | omega_lite | omega), m20 (c.G+3) (by first | omega_lite | omega), m19 (c.G+3) (by first | omega_lite | omega), m18 (c.G+3) (by first | omega_lite | omega), m17 (c.G+3) (by first | omega_lite | omega), m16 (c.G+3) (by first | omega_lite | omega), m15 (c.G+3) (by first | omega_lite | omega), m14 (c.G+3) (by first | omega_lite | omega), m13, m12, m11, m10, m9, m8]; exact G3) (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (lG 3 (by norm_num)))))))))))
    (by first | omega_lite | omega) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun s22 f22 v22 m22 => ?_
  refine IEnds.storeG (b := c.src2+l2wehS*j+9) (ESR.addN (ESR.var (show s22.loc 44 = ((c.src2+l2wehS*j : ℕ) : ℤ) by rw [f22, f21, f20, f19, f18, f17, f16, f15, f14]; exact v13)) (ESR.const (W 9 (by first | omega_lite | omega))) (W _ (by first | omega_lite | omega)))
    (ESR.load (ESR.addN (ESR.var (show s22.loc 26 = (c.G : ℤ) by rw [f22, f21, f20, f19, f18, f17, f16, f15, f14, f13 26 (by norm_num), f12 26 (by norm_num), f11 26 (by norm_num), f10 26 (by norm_num), f9 26 (by norm_num), f8 26 (by norm_num), f7 26 (by norm_num), f6 26 (by norm_num), f5 26 (by norm_num), f4 26 (by norm_num), f3 26 (by norm_num), f2 26 (by norm_num), f1 26 (by norm_num)]; exact R26)) (ESR.const (W 1 (by first | omega_lite | omega))) (W _ (by first | omega_lite | omega))) (by first | omega_lite | omega) (show s22.mem (c.G+1) = ((l2weBits c.w (c.depF j) : ℕ) : ℤ) by rw [m22 (c.G+1) (by first | omega_lite | omega), m21 (c.G+1) (by first | omega_lite | omega), m20 (c.G+1) (by first | omega_lite | omega), m19 (c.G+1) (by first | omega_lite | omega), m18 (c.G+1) (by first | omega_lite | omega), m17 (c.G+1) (by first | omega_lite | omega), m16 (c.G+1) (by first | omega_lite | omega), m15 (c.G+1) (by first | omega_lite | omega), m14 (c.G+1) (by first | omega_lite | omega), m13, m12, m11, m10, m9, m8]; exact G1') (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (lG 1 (by norm_num))))))))))))
    (by first | omega_lite | omega) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun s23 f23 v23 m23 => ?_
  refine IEnds.storeG (b := c.src2+l2wehS*j+10) (ESR.addN (ESR.var (show s23.loc 44 = ((c.src2+l2wehS*j : ℕ) : ℤ) by rw [f23, f22, f21, f20, f19, f18, f17, f16, f15, f14]; exact v13)) (ESR.const (W 10 (by first | omega_lite | omega))) (W _ (by first | omega_lite | omega)))
    (ESR.addN (ESR.addN (ESR.var (show s23.loc 42 = ((c.P0+c.accF c.w j : ℕ) : ℤ) by rw [f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13 42 (by norm_num), f12 42 (by norm_num), f11 42 (by norm_num), f10 42 (by norm_num)]; exact v9)) (ESR.var (show s23.loc 40 = ((c.nrF j*c.ncF j : ℕ) : ℤ) by rw [f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13 40 (by norm_num), f12 40 (by norm_num), f11 40 (by norm_num), f10 40 (by norm_num), f9 40 (by norm_num), f8 40 (by norm_num)]; exact v7)) (WH _ (by first | omega_lite | omega))) (ESR.const (W 6 (by first | omega_lite | omega))) (WH _ (by first | omega_lite | omega)))
    (by first | omega_lite | omega) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun s24 f24 v24 m24 => ?_
  refine IEnds.storeG (b := c.src2+l2wehS*j+11) (ESR.addN (ESR.var (show s24.loc 44 = ((c.src2+l2wehS*j : ℕ) : ℤ) by rw [f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14]; exact v13)) (ESR.const (W 11 (by first | omega_lite | omega))) (W _ (by first | omega_lite | omega)))
    (ESR.addN (ESR.var (show s24.loc 42 = ((c.P0+c.accF c.w j : ℕ) : ℤ) by rw [f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13 42 (by norm_num), f12 42 (by norm_num), f11 42 (by norm_num), f10 42 (by norm_num)]; exact v9)) (ESR.var (show s24.loc 40 = ((c.nrF j*c.ncF j : ℕ) : ℤ) by rw [f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13 40 (by norm_num), f12 40 (by norm_num), f11 40 (by norm_num), f10 40 (by norm_num), f9 40 (by norm_num), f8 40 (by norm_num)]; exact v7)) (WH _ (by first | omega_lite | omega)))
    (by first | omega_lite | omega) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun s25 f25 v25 m25 => ?_
  refine IEnds.storeG (b := c.src2+l2wehS*j+12) (ESR.addN (ESR.var (show s25.loc 44 = ((c.src2+l2wehS*j : ℕ) : ℤ) by rw [f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14]; exact v13)) (ESR.const (W 12 (by first | omega_lite | omega))) (W _ (by first | omega_lite | omega)))
    ((ESR.var (show s25.loc 43 = ((c.stF c.w j : ℕ) : ℤ) by rw [f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13 43 (by norm_num), f12 43 (by norm_num), f11 43 (by norm_num)]; exact v10)))
    (by first | omega_lite | omega) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun s26 f26 v26 m26 => ?_
  refine IEnds.storeG (b := c.src2+l2wehS*j+13) (ESR.addN (ESR.var (show s26.loc 44 = ((c.src2+l2wehS*j : ℕ) : ℤ) by rw [f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14]; exact v13)) (ESR.const (W 13 (by first | omega_lite | omega))) (W _ (by first | omega_lite | omega)))
    ((ESR.var (show s26.loc 38 = ((c.depF j : ℕ) : ℤ) by rw [f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13 38 (by norm_num), f12 38 (by norm_num), f11 38 (by norm_num), f10 38 (by norm_num), f9 38 (by norm_num), f8 38 (by norm_num), f7 38 (by norm_num), f6 38 (by norm_num)]; exact v5)))
    (by first | omega_lite | omega) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun s27 f27 v27 m27 => ?_
  refine IEnds.storeG (b := c.src2+l2wehS*j+14) (ESR.addN (ESR.var (show s27.loc 44 = ((c.src2+l2wehS*j : ℕ) : ℤ) by rw [f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14]; exact v13)) (ESR.const (W 14 (by first | omega_lite | omega))) (W _ (by first | omega_lite | omega)))
    (ESR.const (WH l2wAction.rows (by first | omega_lite | omega)))
    (by first | omega_lite | omega) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun s28 f28 v28 m28 => ?_
  refine IEnds.storeG (b := c.src2+l2wehS*j+15) (ESR.addN (ESR.var (show s28.loc 44 = ((c.src2+l2wehS*j : ℕ) : ℤ) by rw [f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14]; exact v13)) (ESR.const (W 15 (by first | omega_lite | omega))) (W _ (by first | omega_lite | omega)))
    (ESR.const (WH l2wAction.inner (by first | omega_lite | omega)))
    (by first | omega_lite | omega) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun s29 f29 v29 m29 => ?_
  refine IEnds.storeG (b := c.src2+l2wehS*j+16) (ESR.addN (ESR.var (show s29.loc 44 = ((c.src2+l2wehS*j : ℕ) : ℤ) by rw [f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14]; exact v13)) (ESR.const (W 16 (by first | omega_lite | omega))) (W _ (by first | omega_lite | omega)))
    (ESR.const (WH l2wAction.cols (by first | omega_lite | omega)))
    (by first | omega_lite | omega) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun s30 f30 v30 m30 => ?_
  refine IEnds.storeG (b := c.src2+l2wehS*j+17) (ESR.addN (ESR.var (show s30.loc 44 = ((c.src2+l2wehS*j : ℕ) : ℤ) by rw [f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14]; exact v13)) (ESR.const (W 17 (by first | omega_lite | omega))) (W _ (by first | omega_lite | omega)))
    (ESR.const (WH l2wAction.rank (by first | omega_lite | omega)))
    (by first | omega_lite | omega) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun s31 f31 v31 m31 => ?_
  refine IEnds.storeG (b := c.src2+l2wehS*j+18) (ESR.addN (ESR.var (show s31.loc 44 = ((c.src2+l2wehS*j : ℕ) : ℤ) by rw [f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14]; exact v13)) (ESR.const (W 18 (by first | omega_lite | omega))) (W _ (by first | omega_lite | omega)))
    (ESR.const (W 0 (by first | omega_lite | omega)))
    (by first | omega_lite | omega) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun s32 f32 v32 m32 => ?_
  refine IEnds.storeG (b := c.src2+l2wehS*j+19) (ESR.addN (ESR.var (show s32.loc 44 = ((c.src2+l2wehS*j : ℕ) : ℤ) by rw [f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14]; exact v13)) (ESR.const (W 19 (by first | omega_lite | omega))) (W _ (by first | omega_lite | omega)))
    ((ESR.var (show s32.loc 46 = (c.stage : ℤ) by rw [f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13 46 (by norm_num), f12 46 (by norm_num), f11 46 (by norm_num), f10 46 (by norm_num), f9 46 (by norm_num), f8 46 (by norm_num), f7 46 (by norm_num), f6 46 (by norm_num), f5 46 (by norm_num), f4 46 (by norm_num), f3 46 (by norm_num), f2 46 (by norm_num), f1 46 (by norm_num)]; exact h46)))
    (by first | omega_lite | omega) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun s33 f33 v33 m33 => ?_
  refine IEnds.l2vsSetL (x := 31) (show ESR lim s33 _ _ ((((c.D.drop j).map (l2weBlk c.w)).sum : ℕ) : ℤ) from
    EC (ESR.addN (ESR.addN (ESR.addN (ESR.addN (ESR.var (show s33.loc 31 = ((c.accF c.w j : ℕ) : ℤ) by rw [f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13 31 (by norm_num), f12 31 (by norm_num), f11 31 (by norm_num), f10 31 (by norm_num), f9 31 (by norm_num), f8 31 (by norm_num), f7 31 (by norm_num), f6 31 (by norm_num), f5 31 (by norm_num), f4 31 (by norm_num), f3 31 (by norm_num), f2 31 (by norm_num), f1 31 (by norm_num)]; exact h31')) (ESR.var (show s33.loc 40 = ((c.nrF j*c.ncF j : ℕ) : ℤ) by rw [f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13 40 (by norm_num), f12 40 (by norm_num), f11 40 (by norm_num), f10 40 (by norm_num), f9 40 (by norm_num), f8 40 (by norm_num)]; exact v7)) (WH _ (by first | omega_lite | omega))) (ESR.const (W 6 (by first | omega_lite | omega)))
      (WH _ (by first | omega_lite | omega))) (ESR.load (ESR.addN (ESR.var (show s33.loc 26 = (c.G : ℤ) by rw [f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13 26 (by norm_num), f12 26 (by norm_num), f11 26 (by norm_num), f10 26 (by norm_num), f9 26 (by norm_num), f8 26 (by norm_num), f7 26 (by norm_num), f6 26 (by norm_num), f5 26 (by norm_num), f4 26 (by norm_num), f3 26 (by norm_num), f2 26 (by norm_num), f1 26 (by norm_num)]; exact R26)) (ESR.const (W 1 (by first | omega_lite | omega))) (W _ (by first | omega_lite | omega))) (by first | omega_lite | omega)
        (show s33.mem (c.G+1) = ((l2weBits c.w (c.depF j) : ℕ) : ℤ) by rw [m33 (c.G+1) (by first | omega_lite | omega), m32 (c.G+1) (by first | omega_lite | omega), m31 (c.G+1) (by first | omega_lite | omega), m30 (c.G+1) (by first | omega_lite | omega), m29 (c.G+1) (by first | omega_lite | omega), m28 (c.G+1) (by first | omega_lite | omega), m27 (c.G+1) (by first | omega_lite | omega), m26 (c.G+1) (by first | omega_lite | omega), m25 (c.G+1) (by first | omega_lite | omega), m24 (c.G+1) (by first | omega_lite | omega), m23 (c.G+1) (by first | omega_lite | omega), m22 (c.G+1) (by first | omega_lite | omega), m21 (c.G+1) (by first | omega_lite | omega), m20 (c.G+1) (by first | omega_lite | omega), m19 (c.G+1) (by first | omega_lite | omega), m18 (c.G+1) (by first | omega_lite | omega), m17 (c.G+1) (by first | omega_lite | omega), m16 (c.G+1) (by first | omega_lite | omega), m15 (c.G+1) (by first | omega_lite | omega), m14 (c.G+1) (by first | omega_lite | omega), m13, m12, m11, m10, m9, m8]; exact G1')
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (lG 1 (by norm_num))))))))))))))))))))))) (WH _ (by first | omega_lite | omega)))
      (ESR.load (ESR.var (show s33.loc 26 = (c.G : ℤ) by rw [f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13 26 (by norm_num), f12 26 (by norm_num), f11 26 (by norm_num), f10 26 (by norm_num), f9 26 (by norm_num), f8 26 (by norm_num), f7 26 (by norm_num), f6 26 (by norm_num), f5 26 (by norm_num), f4 26 (by norm_num), f3 26 (by norm_num), f2 26 (by norm_num), f1 26 (by norm_num)]; exact R26)) (by first | omega_lite | omega)
        (show s33.mem c.G = ((l2weSpan (c.depF j) : ℕ) : ℤ) by rw [m33 (c.G) (by first | omega_lite | omega), m32 (c.G) (by first | omega_lite | omega), m31 (c.G) (by first | omega_lite | omega), m30 (c.G) (by first | omega_lite | omega), m29 (c.G) (by first | omega_lite | omega), m28 (c.G) (by first | omega_lite | omega), m27 (c.G) (by first | omega_lite | omega), m26 (c.G) (by first | omega_lite | omega), m25 (c.G) (by first | omega_lite | omega), m24 (c.G) (by first | omega_lite | omega), m23 (c.G) (by first | omega_lite | omega), m22 (c.G) (by first | omega_lite | omega), m21 (c.G) (by first | omega_lite | omega), m20 (c.G) (by first | omega_lite | omega), m19 (c.G) (by first | omega_lite | omega), m18 (c.G) (by first | omega_lite | omega), m17 (c.G) (by first | omega_lite | omega), m16 (c.G) (by first | omega_lite | omega), m15 (c.G) (by first | omega_lite | omega), m14 (c.G) (by first | omega_lite | omega), m13, m12, m11, m10, m9, m8]; exact G0)
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (show ((c.G : ℕ) : ℤ) ∈ rc by simpa using lG 0 (by norm_num))))))))))))))))))))))) (WH _ (by first | omega_lite | omega))) hblk)
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun s34 vF fF mF => ?_  -- the post-state
  have hreg : ∀ y, y ≠ 33 → y ≠ 25 → y ≠ 35 → y ≠ 37 → y ≠ 38 → y ≠ 39 → y ≠ 40 → y ≠ 41 → y ≠ 42 → y ≠ 43 → y ≠ 47 → y ≠ 48 → y ≠ 44 → y ≠ 31 → s34.loc y = s0.loc y := by
    intro y a33 a25 a35 a37 a38 a39 a40 a41 a42 a43 a47 a48 a44 a31
    rw [fF y a31, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13 y a44, f12 y a48, f11 y a47, f10 y a43, f9 y a42, f8 y a41, f7 y a40, f6 y a39, f5 y a38, f4 y a37, f3 y a35, f2 y a25, f1 y a33]
  have hreg' : ∀ y, (y < 25 ∨ (25 < y ∧ y < 31) ∨ y = 32 ∨ y = 46) → s34.loc y = s0.loc y :=
    fun y hy => hreg y (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega)
  refine ⟨by rw [hreg' 32 (by first | omega_lite | omega)]; exact h32,
    hR.of fun y hy _ _ _ _ _ _ _ _ _ _ h25 _ => hreg' y (by first | omega_lite | omega),
    by rw [htj]; exact vF, by rw [hreg' 46 (by first | omega_lite | omega)]; exact h46,
    by rw [htj, fF 47 (by norm_num), f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13 47 (by norm_num), f12 47 (by norm_num), v11, hct]; push_cast; ring,
    fun z hz => (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (lr _ (hl0 hz)))))))))))))))))))))), fun z hz => ?_, fun j' hj' hj't => ?_⟩
  · rw [mF, m33 (z) (by first | omega_lite | omega), m32 (z) (by first | omega_lite | omega), m31 (z) (by first | omega_lite | omega), m30 (z) (by first | omega_lite | omega), m29 (z) (by first | omega_lite | omega), m28 (z) (by first | omega_lite | omega), m27 (z) (by first | omega_lite | omega), m26 (z) (by first | omega_lite | omega), m25 (z) (by first | omega_lite | omega), m24 (z) (by first | omega_lite | omega), m23 (z) (by first | omega_lite | omega), m22 (z) (by first | omega_lite | omega), m21 (z) (by first | omega_lite | omega), m20 (z) (by first | omega_lite | omega), m19 (z) (by first | omega_lite | omega), m18 (z) (by first | omega_lite | omega), m17 (z) (by first | omega_lite | omega), m16 (z) (by first | omega_lite | omega), m15 (z) (by first | omega_lite | omega), m14 (z) (by first | omega_lite | omega), m13, m12, m11, m10, m9, m8, gso (z) (by first | omega_lite | omega), m7, m6, m5, m4, m3, m2, m1]
    exact hm0 z hz
  rw [htj] at hj'
  rcases Nat.eq_or_lt_of_le hj' with hjj | hjj
  · subst hjj
    refine ⟨?_, ?_⟩
    · rw [l2weh_specW_eq c j hj hstk]
      intro q hq
      simp only [List.length_cons, List.length_nil] at hq
      interval_cases q
      · rw [Nat.add_zero]; rw [mF, m33 (c.src2+l2wehS*j) (by first | omega_lite | omega), m32 (c.src2+l2wehS*j) (by first | omega_lite | omega), m31 (c.src2+l2wehS*j) (by first | omega_lite | omega), m30 (c.src2+l2wehS*j) (by first | omega_lite | omega), m29 (c.src2+l2wehS*j) (by first | omega_lite | omega), m28 (c.src2+l2wehS*j) (by first | omega_lite | omega), m27 (c.src2+l2wehS*j) (by first | omega_lite | omega), m26 (c.src2+l2wehS*j) (by first | omega_lite | omega), m25 (c.src2+l2wehS*j) (by first | omega_lite | omega), m24 (c.src2+l2wehS*j) (by first | omega_lite | omega), m23 (c.src2+l2wehS*j) (by first | omega_lite | omega), m22 (c.src2+l2wehS*j) (by first | omega_lite | omega), m21 (c.src2+l2wehS*j) (by first | omega_lite | omega), m20 (c.src2+l2wehS*j) (by first | omega_lite | omega), m19 (c.src2+l2wehS*j) (by first | omega_lite | omega), m18 (c.src2+l2wehS*j) (by first | omega_lite | omega), m17 (c.src2+l2wehS*j) (by first | omega_lite | omega), m16 (c.src2+l2wehS*j) (by first | omega_lite | omega), m15 (c.src2+l2wehS*j) (by first | omega_lite | omega), v14]; try rfl
      · rw [mF, m33 (c.src2+l2wehS*j+1) (by first | omega_lite | omega), m32 (c.src2+l2wehS*j+1) (by first | omega_lite | omega), m31 (c.src2+l2wehS*j+1) (by first | omega_lite | omega), m30 (c.src2+l2wehS*j+1) (by first | omega_lite | omega), m29 (c.src2+l2wehS*j+1) (by first | omega_lite | omega), m28 (c.src2+l2wehS*j+1) (by first | omega_lite | omega), m27 (c.src2+l2wehS*j+1) (by first | omega_lite | omega), m26 (c.src2+l2wehS*j+1) (by first | omega_lite | omega), m25 (c.src2+l2wehS*j+1) (by first | omega_lite | omega), m24 (c.src2+l2wehS*j+1) (by first | omega_lite | omega), m23 (c.src2+l2wehS*j+1) (by first | omega_lite | omega), m22 (c.src2+l2wehS*j+1) (by first | omega_lite | omega), m21 (c.src2+l2wehS*j+1) (by first | omega_lite | omega), m20 (c.src2+l2wehS*j+1) (by first | omega_lite | omega), m19 (c.src2+l2wehS*j+1) (by first | omega_lite | omega), m18 (c.src2+l2wehS*j+1) (by first | omega_lite | omega), m17 (c.src2+l2wehS*j+1) (by first | omega_lite | omega), m16 (c.src2+l2wehS*j+1) (by first | omega_lite | omega), v15]; try rfl
      · rw [mF, m33 (c.src2+l2wehS*j+2) (by first | omega_lite | omega), m32 (c.src2+l2wehS*j+2) (by first | omega_lite | omega), m31 (c.src2+l2wehS*j+2) (by first | omega_lite | omega), m30 (c.src2+l2wehS*j+2) (by first | omega_lite | omega), m29 (c.src2+l2wehS*j+2) (by first | omega_lite | omega), m28 (c.src2+l2wehS*j+2) (by first | omega_lite | omega), m27 (c.src2+l2wehS*j+2) (by first | omega_lite | omega), m26 (c.src2+l2wehS*j+2) (by first | omega_lite | omega), m25 (c.src2+l2wehS*j+2) (by first | omega_lite | omega), m24 (c.src2+l2wehS*j+2) (by first | omega_lite | omega), m23 (c.src2+l2wehS*j+2) (by first | omega_lite | omega), m22 (c.src2+l2wehS*j+2) (by first | omega_lite | omega), m21 (c.src2+l2wehS*j+2) (by first | omega_lite | omega), m20 (c.src2+l2wehS*j+2) (by first | omega_lite | omega), m19 (c.src2+l2wehS*j+2) (by first | omega_lite | omega), m18 (c.src2+l2wehS*j+2) (by first | omega_lite | omega), m17 (c.src2+l2wehS*j+2) (by first | omega_lite | omega), v16]; try rfl
      · rw [mF, m33 (c.src2+l2wehS*j+3) (by first | omega_lite | omega), m32 (c.src2+l2wehS*j+3) (by first | omega_lite | omega), m31 (c.src2+l2wehS*j+3) (by first | omega_lite | omega), m30 (c.src2+l2wehS*j+3) (by first | omega_lite | omega), m29 (c.src2+l2wehS*j+3) (by first | omega_lite | omega), m28 (c.src2+l2wehS*j+3) (by first | omega_lite | omega), m27 (c.src2+l2wehS*j+3) (by first | omega_lite | omega), m26 (c.src2+l2wehS*j+3) (by first | omega_lite | omega), m25 (c.src2+l2wehS*j+3) (by first | omega_lite | omega), m24 (c.src2+l2wehS*j+3) (by first | omega_lite | omega), m23 (c.src2+l2wehS*j+3) (by first | omega_lite | omega), m22 (c.src2+l2wehS*j+3) (by first | omega_lite | omega), m21 (c.src2+l2wehS*j+3) (by first | omega_lite | omega), m20 (c.src2+l2wehS*j+3) (by first | omega_lite | omega), m19 (c.src2+l2wehS*j+3) (by first | omega_lite | omega), m18 (c.src2+l2wehS*j+3) (by first | omega_lite | omega), v17]; try rfl
      · rw [mF, m33 (c.src2+l2wehS*j+4) (by first | omega_lite | omega), m32 (c.src2+l2wehS*j+4) (by first | omega_lite | omega), m31 (c.src2+l2wehS*j+4) (by first | omega_lite | omega), m30 (c.src2+l2wehS*j+4) (by first | omega_lite | omega), m29 (c.src2+l2wehS*j+4) (by first | omega_lite | omega), m28 (c.src2+l2wehS*j+4) (by first | omega_lite | omega), m27 (c.src2+l2wehS*j+4) (by first | omega_lite | omega), m26 (c.src2+l2wehS*j+4) (by first | omega_lite | omega), m25 (c.src2+l2wehS*j+4) (by first | omega_lite | omega), m24 (c.src2+l2wehS*j+4) (by first | omega_lite | omega), m23 (c.src2+l2wehS*j+4) (by first | omega_lite | omega), m22 (c.src2+l2wehS*j+4) (by first | omega_lite | omega), m21 (c.src2+l2wehS*j+4) (by first | omega_lite | omega), m20 (c.src2+l2wehS*j+4) (by first | omega_lite | omega), m19 (c.src2+l2wehS*j+4) (by first | omega_lite | omega), v18]; try rfl
      · rw [mF, m33 (c.src2+l2wehS*j+5) (by first | omega_lite | omega), m32 (c.src2+l2wehS*j+5) (by first | omega_lite | omega), m31 (c.src2+l2wehS*j+5) (by first | omega_lite | omega), m30 (c.src2+l2wehS*j+5) (by first | omega_lite | omega), m29 (c.src2+l2wehS*j+5) (by first | omega_lite | omega), m28 (c.src2+l2wehS*j+5) (by first | omega_lite | omega), m27 (c.src2+l2wehS*j+5) (by first | omega_lite | omega), m26 (c.src2+l2wehS*j+5) (by first | omega_lite | omega), m25 (c.src2+l2wehS*j+5) (by first | omega_lite | omega), m24 (c.src2+l2wehS*j+5) (by first | omega_lite | omega), m23 (c.src2+l2wehS*j+5) (by first | omega_lite | omega), m22 (c.src2+l2wehS*j+5) (by first | omega_lite | omega), m21 (c.src2+l2wehS*j+5) (by first | omega_lite | omega), m20 (c.src2+l2wehS*j+5) (by first | omega_lite | omega), v19]; try rfl
      · rw [mF, m33 (c.src2+l2wehS*j+6) (by first | omega_lite | omega), m32 (c.src2+l2wehS*j+6) (by first | omega_lite | omega), m31 (c.src2+l2wehS*j+6) (by first | omega_lite | omega), m30 (c.src2+l2wehS*j+6) (by first | omega_lite | omega), m29 (c.src2+l2wehS*j+6) (by first | omega_lite | omega), m28 (c.src2+l2wehS*j+6) (by first | omega_lite | omega), m27 (c.src2+l2wehS*j+6) (by first | omega_lite | omega), m26 (c.src2+l2wehS*j+6) (by first | omega_lite | omega), m25 (c.src2+l2wehS*j+6) (by first | omega_lite | omega), m24 (c.src2+l2wehS*j+6) (by first | omega_lite | omega), m23 (c.src2+l2wehS*j+6) (by first | omega_lite | omega), m22 (c.src2+l2wehS*j+6) (by first | omega_lite | omega), m21 (c.src2+l2wehS*j+6) (by first | omega_lite | omega), v20]; try rfl
      · rw [mF, m33 (c.src2+l2wehS*j+7) (by first | omega_lite | omega), m32 (c.src2+l2wehS*j+7) (by first | omega_lite | omega), m31 (c.src2+l2wehS*j+7) (by first | omega_lite | omega), m30 (c.src2+l2wehS*j+7) (by first | omega_lite | omega), m29 (c.src2+l2wehS*j+7) (by first | omega_lite | omega), m28 (c.src2+l2wehS*j+7) (by first | omega_lite | omega), m27 (c.src2+l2wehS*j+7) (by first | omega_lite | omega), m26 (c.src2+l2wehS*j+7) (by first | omega_lite | omega), m25 (c.src2+l2wehS*j+7) (by first | omega_lite | omega), m24 (c.src2+l2wehS*j+7) (by first | omega_lite | omega), m23 (c.src2+l2wehS*j+7) (by first | omega_lite | omega), m22 (c.src2+l2wehS*j+7) (by first | omega_lite | omega), v21]; try rfl
      · rw [mF, m33 (c.src2+l2wehS*j+8) (by first | omega_lite | omega), m32 (c.src2+l2wehS*j+8) (by first | omega_lite | omega), m31 (c.src2+l2wehS*j+8) (by first | omega_lite | omega), m30 (c.src2+l2wehS*j+8) (by first | omega_lite | omega), m29 (c.src2+l2wehS*j+8) (by first | omega_lite | omega), m28 (c.src2+l2wehS*j+8) (by first | omega_lite | omega), m27 (c.src2+l2wehS*j+8) (by first | omega_lite | omega), m26 (c.src2+l2wehS*j+8) (by first | omega_lite | omega), m25 (c.src2+l2wehS*j+8) (by first | omega_lite | omega), m24 (c.src2+l2wehS*j+8) (by first | omega_lite | omega), m23 (c.src2+l2wehS*j+8) (by first | omega_lite | omega), v22]; try rfl
      · rw [mF, m33 (c.src2+l2wehS*j+9) (by first | omega_lite | omega), m32 (c.src2+l2wehS*j+9) (by first | omega_lite | omega), m31 (c.src2+l2wehS*j+9) (by first | omega_lite | omega), m30 (c.src2+l2wehS*j+9) (by first | omega_lite | omega), m29 (c.src2+l2wehS*j+9) (by first | omega_lite | omega), m28 (c.src2+l2wehS*j+9) (by first | omega_lite | omega), m27 (c.src2+l2wehS*j+9) (by first | omega_lite | omega), m26 (c.src2+l2wehS*j+9) (by first | omega_lite | omega), m25 (c.src2+l2wehS*j+9) (by first | omega_lite | omega), m24 (c.src2+l2wehS*j+9) (by first | omega_lite | omega), v23]; try rfl
      · rw [mF, m33 (c.src2+l2wehS*j+10) (by first | omega_lite | omega), m32 (c.src2+l2wehS*j+10) (by first | omega_lite | omega), m31 (c.src2+l2wehS*j+10) (by first | omega_lite | omega), m30 (c.src2+l2wehS*j+10) (by first | omega_lite | omega), m29 (c.src2+l2wehS*j+10) (by first | omega_lite | omega), m28 (c.src2+l2wehS*j+10) (by first | omega_lite | omega), m27 (c.src2+l2wehS*j+10) (by first | omega_lite | omega), m26 (c.src2+l2wehS*j+10) (by first | omega_lite | omega), m25 (c.src2+l2wehS*j+10) (by first | omega_lite | omega), v24]; try rfl
      · rw [mF, m33 (c.src2+l2wehS*j+11) (by first | omega_lite | omega), m32 (c.src2+l2wehS*j+11) (by first | omega_lite | omega), m31 (c.src2+l2wehS*j+11) (by first | omega_lite | omega), m30 (c.src2+l2wehS*j+11) (by first | omega_lite | omega), m29 (c.src2+l2wehS*j+11) (by first | omega_lite | omega), m28 (c.src2+l2wehS*j+11) (by first | omega_lite | omega), m27 (c.src2+l2wehS*j+11) (by first | omega_lite | omega), m26 (c.src2+l2wehS*j+11) (by first | omega_lite | omega), v25]; try rfl
      · rw [mF, m33 (c.src2+l2wehS*j+12) (by first | omega_lite | omega), m32 (c.src2+l2wehS*j+12) (by first | omega_lite | omega), m31 (c.src2+l2wehS*j+12) (by first | omega_lite | omega), m30 (c.src2+l2wehS*j+12) (by first | omega_lite | omega), m29 (c.src2+l2wehS*j+12) (by first | omega_lite | omega), m28 (c.src2+l2wehS*j+12) (by first | omega_lite | omega), m27 (c.src2+l2wehS*j+12) (by first | omega_lite | omega), v26]; try rfl
      · rw [mF, m33 (c.src2+l2wehS*j+13) (by first | omega_lite | omega), m32 (c.src2+l2wehS*j+13) (by first | omega_lite | omega), m31 (c.src2+l2wehS*j+13) (by first | omega_lite | omega), m30 (c.src2+l2wehS*j+13) (by first | omega_lite | omega), m29 (c.src2+l2wehS*j+13) (by first | omega_lite | omega), m28 (c.src2+l2wehS*j+13) (by first | omega_lite | omega), v27]; try rfl
      · rw [mF, m33 (c.src2+l2wehS*j+14) (by first | omega_lite | omega), m32 (c.src2+l2wehS*j+14) (by first | omega_lite | omega), m31 (c.src2+l2wehS*j+14) (by first | omega_lite | omega), m30 (c.src2+l2wehS*j+14) (by first | omega_lite | omega), m29 (c.src2+l2wehS*j+14) (by first | omega_lite | omega), v28]; try rfl
      · rw [mF, m33 (c.src2+l2wehS*j+15) (by first | omega_lite | omega), m32 (c.src2+l2wehS*j+15) (by first | omega_lite | omega), m31 (c.src2+l2wehS*j+15) (by first | omega_lite | omega), m30 (c.src2+l2wehS*j+15) (by first | omega_lite | omega), v29]; try rfl
      · rw [mF, m33 (c.src2+l2wehS*j+16) (by first | omega_lite | omega), m32 (c.src2+l2wehS*j+16) (by first | omega_lite | omega), m31 (c.src2+l2wehS*j+16) (by first | omega_lite | omega), v30]; try rfl
      · rw [mF, m33 (c.src2+l2wehS*j+17) (by first | omega_lite | omega), m32 (c.src2+l2wehS*j+17) (by first | omega_lite | omega), v31]; try rfl
      · rw [mF, m33 (c.src2+l2wehS*j+18) (by first | omega_lite | omega), v32]; try rfl
      · rw [mF, v33]; try rfl
    · intro q h0 h1
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
      have hn : n < 20 := by rw [hS] at h1; omega
      interval_cases n <;> simp
  · obtain ⟨hs, hspn⟩ := hjobs j' (by first | omega_lite | omega) hj't
    have hjj' : l2wehS*j+l2wehS ≤ l2wehS*j' := by
      calc l2wehS*j+l2wehS = l2wehS*(j+1) := by ring
        _ ≤ l2wehS*j' := Nat.mul_le_mul_left _ hjj
    have hj't' : l2wehS*j'+l2wehS ≤ l2wehS*c.t := by
      calc l2wehS*j'+l2wehS = l2wehS*(j'+1) := by ring
        _ ≤ l2wehS*c.t := Nat.mul_le_mul_left _ hj't
    have hlen := c.specW_length_le j'
    refine ⟨fun q hq => ?_, fun q h0 h1 => ?_⟩
    · rw [mF, m33 (c.src2+l2wehS*j'+q) (by first | omega_lite | omega), m32 (c.src2+l2wehS*j'+q) (by first | omega_lite | omega), m31 (c.src2+l2wehS*j'+q) (by first | omega_lite | omega), m30 (c.src2+l2wehS*j'+q) (by first | omega_lite | omega), m29 (c.src2+l2wehS*j'+q) (by first | omega_lite | omega), m28 (c.src2+l2wehS*j'+q) (by first | omega_lite | omega), m27 (c.src2+l2wehS*j'+q) (by first | omega_lite | omega), m26 (c.src2+l2wehS*j'+q) (by first | omega_lite | omega), m25 (c.src2+l2wehS*j'+q) (by first | omega_lite | omega), m24 (c.src2+l2wehS*j'+q) (by first | omega_lite | omega), m23 (c.src2+l2wehS*j'+q) (by first | omega_lite | omega), m22 (c.src2+l2wehS*j'+q) (by first | omega_lite | omega), m21 (c.src2+l2wehS*j'+q) (by first | omega_lite | omega), m20 (c.src2+l2wehS*j'+q) (by first | omega_lite | omega), m19 (c.src2+l2wehS*j'+q) (by first | omega_lite | omega), m18 (c.src2+l2wehS*j'+q) (by first | omega_lite | omega), m17 (c.src2+l2wehS*j'+q) (by first | omega_lite | omega), m16 (c.src2+l2wehS*j'+q) (by first | omega_lite | omega), m15 (c.src2+l2wehS*j'+q) (by first | omega_lite | omega), m14 (c.src2+l2wehS*j'+q) (by first | omega_lite | omega), m13, m12, m11, m10, m9, m8, gso (c.src2+l2wehS*j'+q) (Or.inr (by first | omega_lite | omega)), m7, m6, m5, m4, m3, m2, m1]
      exact hs q hq
    · exact (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (lr _ (hspn q h0 h1))))))))))))))))))))))

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit header: the post glue

`l2weh_post_of` proves `l2weh_post`: the output of the header body, the lists' facts and the tiles
of `frontierL2WE_tiles` at `spec = rH+19` give `L2WEmitted`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- A dense panel stated on equal shapes. -/
theorem l2weh_bridge {n a b n' a' b' : ℕ} (hn : n = n') (ha : a = a') (hb : b = b')
    {F : (Fin n → Fin a) → (Fin n → Fin b) → ℤ} {G : ℕ → ℕ → ℤ} {M : ℕ → ℤ}
    (hF : ∀ u v, F u v = G (finFunctionFinEquiv u).val (finFunctionFinEquiv v).val)
    (hM : ∀ (u : Fin n' → Fin a') (v : Fin n' → Fin b'),
      M (h2QDenseIndex u v) = G (finFunctionFinEquiv u).val (finFunctionFinEquiv v).val) :
    ∀ u v, M (h2QDenseIndex u v) = F u v := by
  subst hn ha hb
  intro u v
  rw [hF]
  exact hM u v

/-- The dense index lies in the panel. -/
theorem l2weh_index_lt {n a b : ℕ} (u : Fin n → Fin a) (v : Fin n → Fin b) :
    h2QDenseIndex u v < (a*b)^n := by
  unfold h2QDenseIndex
  have h1 := (finFunctionFinEquiv u).isLt
  have h2 := (finFunctionFinEquiv v).isLt
  rw [mul_pow]
  have : (finFunctionFinEquiv u).val*b^n+(finFunctionFinEquiv v).val <
      ((finFunctionFinEquiv u).val+1)*b^n := by nlinarith
  exact this.trans_le (Nat.mul_le_mul_right _ h1)

set_option maxHeartbeats 8000000 in
/-- (post) from the tiles. -/
theorem l2weh_post_done : stub_pi% @l2weh_post.stmt := by
  intro ps lim x _ hp hn source plan gh mem live r fr pr bt lt src r₀ D aPtr bPtr reqPtr offPtr
    hTiles hP hword c hr hfr hsrc hD hw hwd σ' live' hOut
  obtain ⟨⟨hLaid,hlay11,hSeg,hspan8,hr8,hr0,hKept,hAlloc,hBPtr,hApart,hAAt⟩,hLists⟩ := hP
  obtain ⟨o0,oseg,ospan,olow,olive,ojobs⟩ := hOut
  subst hr hfr hsrc hD
  obtain ⟨hA1,hA2,hA3,hA4,hA5⟩ := hAlloc
  have hlow : ∀ z < c.fr, σ'.mem z = mem z := olow
  have hfrH : c.fr+c.copies+5 ≤ c.src2 := by unfold L2welCfg.src2 L2welCfg.G; omega
  have hrH : c.rH = c.src2+l2wehS*c.t+109 := rfl
  have hS : l2wehS = 20 := rfl
  have ht : c.t = c.D.length := rfl
  have hIn := hLaid.1.1
  have hP1 : 1 < x.p := hIn.guard.1.2
  have hFit : (x.s*x.p)^4 ≤ x.n := hIn.guard.2.2
  have hPG : PlanGood x hp plan ps.pairC := hLaid.1.2.2.1
  have hPO : L2WPlanOut x hp hn source plan c.D := by
    rcases hAAt with h0|⟨inst,hW,hG,-⟩
    · exact Or.inl h0
    · exact Or.inr ⟨inst,hW,hG⟩
  have hword' : 4*((2^l2weWid (foldedScratchOracleTask.pars x) : ℕ) : ℤ)^2+
      4*(2^l2weWid (foldedScratchOracleTask.pars x) : ℕ)+16 ≤ lim.word := by
    have := hword; push_cast at this ⊢; exact this
  obtain ⟨T,hTw,hTt,hTbase,hTlo,hThi,hTst,hTwd,hTspec,hTorg,hTact,hTout,hTlay,hTpure,hTleft,
    hTjobs⟩ := hTiles hP1 hFit hPG hPO lim hword' (c.rH+19) (by omega)
  have hTt' : T.total = c.t := hTt
  refine ⟨frontierL2Bd_laidTransport hLaid (fun z hz => hlow z (by omega)) olive,by omega,T,
    ⟨c.src,c.src2,aPtr,bPtr,reqPtr,offPtr,?seg,ospan,le_refl _,hTspec,?org,hTpure,?specs,?spcLe,
      ?spcSpan,hTleft,?srcRows,by omega,?srcSpan,?jobs⟩,?out,hTlay⟩
  case seg =>
    have e : ([((c.rH+10 : ℕ) : ℤ),(c.src : ℤ),(T.w : ℤ),(T.total : ℤ),(T.base : ℤ),(T.hi : ℤ),
        (T.stage : ℤ),(T.width : ℤ),(c.src2 : ℤ),(T.org : ℤ)] : List ℤ) =
        [((c.rH+10 : ℕ) : ℤ),(c.src : ℤ),(c.w : ℤ),(c.t : ℤ),(c.base : ℤ),(c.hi : ℤ),(c.stage : ℤ),
        (c.width : ℤ),(c.src2 : ℤ),((c.src2+2*l2wehS*c.t : ℕ) : ℤ)] := by
      have eo : T.org = c.src2+2*l2wehS*c.t := by rw [hTorg,hrH,← ht,hS]; omega
      rw [hTw,hTt,hTbase,hThi,hTst,hTwd,eo,← hw,← hwd]
      rfl
    rw [e]; exact oseg
  case org => rw [hTorg,hTlo,hTspec]; omega
  case specs =>
    intro j hj
    obtain ⟨jf,rfl⟩ : ∃ jf : Fin c.D.length, jf.val = j := ⟨⟨j,by omega⟩,rfl⟩
    have hj' := jf.isLt
    rw [(hTjobs jf).1,← hw,← hwd]
    have h := (ojobs jf hj').1
    unfold L2welCfg.specW at h
    rw [List.getElem?_eq_getElem hj'] at h
    exact h
  case spcLe => rw [hTt',hrH,hS]; omega
  case spcSpan =>
    intro q h0 h1
    obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have hn : n < 20*c.t := by rw [hTt'] at h1; exact_mod_cast h1
    have hj : n/20 < c.t := by omega
    have := (ojobs (n/20) hj).2 ((n%20 : ℕ) : ℤ) (Int.natCast_nonneg _) (by rw [hS]; exact_mod_cast Nat.mod_lt n (by norm_num))
    have e : ((c.src2 : ℕ) : ℤ)+((n : ℕ) : ℤ) = ((c.src2+l2wehS*(n/20) : ℕ) : ℤ)+((n%20 : ℕ) : ℤ) := by
      rw [hS]; omega
    rw [e]; exact this
  case srcRows =>
    intro j hj q hq
    have hj' : j < c.D.length := by omega
    have h := hA1 j hj' q hq
    simp only [List.length_cons,List.length_nil] at hq
    rw [hlow _ (by omega)]
    exact h
  case srcSpan =>
    rw [hTt']; exact fun q h0 h1 => olive (hA4 q h0 h1)
  case out =>
    rcases hTout with ⟨h0,hD0⟩|⟨inst,hW,hG,hR⟩
    · exact Or.inl ⟨h0,by simp [hTt,hD0]⟩
    · exact Or.inr ⟨inst,hW,c.D,hG,hR⟩
  case jobs =>
    intro j hj
    dsimp only
    obtain ⟨jf,rfl⟩ : ∃ jf : Fin c.D.length, jf.val = j := ⟨⟨j,by omega⟩,rfl⟩
    rcases hTout with ⟨-,hD0⟩|⟨inst,hW,hG,hR⟩
    · have h1 : c.D.length = 0 := by rw [hD0]; rfl
      have := jf.isLt; omega
    obtain ⟨-,hRj⟩ := hR
    obtain ⟨-,eR,eI,eC,-,eD,eN,-,eA,eB⟩ := hRj jf
    obtain ⟨-,hAa,-,hAr,-,hAo,hAsA,hAsR,hAsO⟩ := hA5 jf
    have hA : ∀ a < l2wAction.rows^c.D[jf].depth, ∀ cc < l2wAction.inner^c.D[jf].depth,
        mem (aPtr jf+(a*l2wAction.inner^c.D[jf].depth+cc)) =
          l2wAEntry x hp hn source plan hW c.D[jf] a cc := by
      rcases hAAt with ⟨-,hD0⟩|⟨inst',hW',hG',hA⟩
      · have h1 : c.D.length = 0 := by rw [hD0]; rfl
        have := jf.isLt; omega
      · exact hA jf
    obtain ⟨b,hb,hbB,hbS,hbV⟩ : ∃ b : ℕ, mem (bt+jf) = b ∧
        b+(l2wAction.inner*l2wAction.cols)^c.D[jf].depth ≤ r₀ ∧
        oracleLightDenseSpan live b ((l2wAction.inner*l2wAction.cols)^c.D[jf].depth) ∧
        ∀ (cc : Fin c.D[jf].depth → Fin l2wAction.inner) (v : Fin c.D[jf].depth → Fin l2wAction.cols),
          mem (b+h2QDenseIndex cc v) =
            l2wBEntry x hp hn source plan hW c.D[jf] (finFunctionFinEquiv cc).val (finFunctionFinEquiv v).val := by
      obtain ⟨-,-,-,hPan,-⟩ := hKept
      rcases hPan with ⟨-,hD0⟩|⟨inst',hW',hG',hbt,hbtS,hPj⟩
      · have h1 : c.D.length = 0 := by rw [hD0]; rfl
        have := jf.isLt; omega
      · exact hPj jf
    have hbP : b = bPtr jf := by
      have := hBPtr jf jf.isLt; rw [hb] at this; exact_mod_cast this
    subst hbP
    have hcnt : (T.jobs jf).b.count = l2weCnt c.D[jf] := eN
    refine ⟨?_,?_,fun i hi => ?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · refine l2weh_bridge eD eR eI (M := fun z => σ'.mem (aPtr jf+z)) eA fun u cc => ?_
      have hlt := l2weh_index_lt u cc
      show σ'.mem (aPtr jf+h2QDenseIndex u cc) = _
      rw [hlow _ (by omega)]
      exact hA _ (finFunctionFinEquiv u).isLt _ (finFunctionFinEquiv cc).isLt
    · refine l2weh_bridge eD eI eC (M := fun z => σ'.mem (bPtr jf+z)) eB fun cc v => ?_
      have hlt := l2weh_index_lt cc v
      show σ'.mem (bPtr jf+h2QDenseIndex cc v) = _
      rw [hlow _ (by omega)]
      exact hbV cc v
    · rw [hcnt] at hi
      obtain ⟨q1,q2⟩ := hLists jf i hi
      obtain ⟨t1,t2⟩ := (hTjobs jf).2 i hi
      refine ⟨?_,?_⟩
      · rw [hlow _ (by omega),t1]; exact q1
      · rw [hlow _ (by omega),t2]; exact q2
    · rw [eR,eI,eD]; omega
    · rw [eI,eC,eD]; omega
    · rw [hcnt]; omega
    · rw [hcnt]; omega
    · rw [eR,eI,eD]; exact fun q h0 h1 => olive (hAsA q h0 h1)
    · rw [eI,eC,eD]; exact fun q h0 h1 => olive (hbS q h0 h1)
    · rw [hcnt]; exact fun q h0 h1 => olive (hAsR q h0 h1)
    · rw [hcnt]; exact fun q h0 h1 => olive (hAsO q h0 h1)

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit header: assembly

`frontierL2WE_header_of2` proves the header stage from the tiles, the decode and the lists' clock
and need. The native parts (round, walk, record, body) and the post glue are proved.
-/

namespace APSPResearch
namespace Frontier

/-- The header from the tiles, the decode, the clock and the need. -/
theorem frontierL2WE_header_of2 (hTiles : stub_pi% @frontierL2WE_tiles.stmt)
    (hDec : stub_pi% @l2weh_decode.stmt) (hClk : stub_pi% @l2wel_clockFits.stmt)
    (hNeed : stub_pi% @l2welNeed_poly.stmt) : stub_pi% @frontierL2WE_header.stmt :=
  frontierL2WE_header_of hTiles (l2wehBody_of (l2wehWalk_of l2wehRound_done)) hDec l2weh_post_done
    hClk hNeed

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit tiles: the cells and words of one placed job

For `J = l2etJob h` (ids `P`, scatter descriptor `P+c`, division table `P+c+6`, arena at
`st = P+c+6+bits`), every read, prepared, descriptor and data cell is in the descriptor row, in
`[P, P+c+6)`, an offsets cell `ofs+tgt i`, or the arena; and every descriptor word is signed.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

section Cells

variable {w d nr nc c R stage ofs P bits : ℕ} {A B : ℕ → ℕ → ℤ} {tgt : ℕ → ℕ}

theorem l2et_rowWords_length (h : L2ETOk w d nr nc c R stage ofs P bits A B tgt) :
    (l2etJob h).rowWords.length = 11 := rfl

theorem l2et_arena_ranges (st d : ℕ) :
    let p := l2weArena st d
    p.start = st ∧ p.leftCoef = st+2 ∧ p.leftInput = p.metadata.start+51 ∧
      p.rightInput = p.leftInput+p.leftWidth^d ∧ p.leftWork = p.rightInput+p.rightWidth^d ∧
      p.leftWork ≤ p.endAddress ∧ st+2 ≤ p.metadata.start := by
  intro p
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩ := l2et_chain p
  refine ⟨rfl,rfl,rfl,rfl,rfl,by omega,?_⟩
  have : p.start ≤ p.leftCoef := h0
  have e : p.leftCoef = st+2 := rfl
  omega

/-- Read cells of the placed job. -/
theorem l2et_readCell (h : L2ETOk w d nr nc c R stage ofs P bits A B tgt) (row z : ℤ)
    (hz : (l2etJob h).ReadCell row z) :
    (row ≤ z ∧ z < row+11) ∨ ((P : ℤ) ≤ z ∧ z < (P : ℤ)+c+6) ∨ (∃ i < c, z = (ofs : ℤ)+(tgt i : ℤ)) ∨
      (((P+c+6+bits : ℕ) : ℤ) ≤ z ∧ z < ((l2weArena (P+c+6+bits) d).leftWork : ℤ)) := by
  obtain ⟨hMeta,hL,hR,hO,hIL,hIR⟩ := (l2etJob h).p.prepared_input_ranges (l2etJob h).h
  have hs : (l2etJob h).p.start = P+c+6+bits := rfl
  have hlw : (l2etJob h).p.leftWork = (l2weArena (P+c+6+bits) d).leftWork := rfl
  have hA (x : ℕ) (hx : (l2etJob h).p.start ≤ x ∧ x < (l2etJob h).p.leftWork) :
      (((P+c+6+bits : ℕ) : ℤ) ≤ (x : ℤ) ∧ (x : ℤ) < ((l2weArena (P+c+6+bits) d).leftWork : ℤ)) := by
    rw [hs,hlw] at hx; exact ⟨by exact_mod_cast hx.1,by exact_mod_cast hx.2⟩
  cases hz with
  | descriptor i =>
    have hi : i.val < 11 := i.isLt.trans_le (l2et_rowWords_length h).le
    left; omega
  | metadata i => right; right; right; have := hA _ (hMeta i); push_cast at this ⊢; exact this
  | coefL i j => right; right; right; have := hA _ (hL i j); push_cast at this ⊢; exact this
  | coefR i j => right; right; right; have := hA _ (hR i j); push_cast at this ⊢; exact this
  | coefO i j => right; right; right; have := hA _ (hO i j); push_cast at this ⊢; exact this
  | inputL x hx => right; right; right; exact hA x (hIL x hx)
  | inputR x hx => right; right; right; exact hA x (hIR x hx)
  | ids j hj =>
    change j < c at hj
    right; left; change (P : ℤ) ≤ (P : ℤ)+(j : ℤ) ∧ (P : ℤ)+(j : ℤ) < (P : ℤ)+c+6; omega
  | offsets j hj =>
    change j < c at hj
    right; right; left; exact ⟨j,hj,rfl⟩
  | scatter k =>
    have := k.isLt
    right; left; change (P : ℤ) ≤ ((P+c : ℕ) : ℤ)+(k.val : ℤ) ∧ ((P+c : ℕ) : ℤ)+(k.val : ℤ) < (P : ℤ)+c+6
    push_cast; omega

/-- Prepared cells of the placed job. -/
theorem l2et_prepCell (h : L2ETOk w d nr nc c R stage ofs P bits A B tgt) (row z : ℕ)
    (hz : z ∈ h2PreparedCells (l2etJob h) row) :
    (row ≤ z ∧ z < row+11) ∨ (P ≤ z ∧ z < P+c+6) ∨ (∃ i < c, z = ofs+tgt i) ∨
      (P+c+6+bits ≤ z ∧ z < (l2weArena (P+c+6+bits) d).leftWork) := by
  obtain ⟨r0,r1,r2,r3,r4,r5,r6⟩ := l2et_arena_ranges (P+c+6+bits) d
  have eE : (l2etJob h).p.endAddress = (l2weArena (P+c+6+bits) d).endAddress := rfl
  have eMS : (l2etJob h).p.metadata.start = (l2weArena (P+c+6+bits) d).metadata.start := rfl
  have eLC : (l2etJob h).p.leftCoef = (l2weArena (P+c+6+bits) d).leftCoef := rfl
  have eLI : (l2etJob h).p.leftInput = (l2weArena (P+c+6+bits) d).leftInput := rfl
  have eRI : (l2etJob h).p.rightInput = (l2weArena (P+c+6+bits) d).rightInput := rfl
  have eLW : (l2etJob h).p.leftWork = (l2weArena (P+c+6+bits) d).leftWork := rfl
  have eLD : (l2etJob h).p.leftWidth^(l2etJob h).p.depth = (l2weArena (P+c+6+bits) d).leftWidth^d := rfl
  have eRD : (l2etJob h).p.rightWidth^(l2etJob h).p.depth = (l2weArena (P+c+6+bits) d).rightWidth^d := rfl
  have eLD' : (l2weArena (P+c+6+bits) d).leftWidth^(l2weArena (P+c+6+bits) d).depth =
    (l2weArena (P+c+6+bits) d).leftWidth^d := rfl
  have eRD' : (l2weArena (P+c+6+bits) d).rightWidth^(l2weArena (P+c+6+bits) d).depth =
    (l2weArena (P+c+6+bits) d).rightWidth^d := rfl
  have hML := (l2etJob h).p.packedMetadata_length (l2etJob h).h
  have hCE := (l2etJob h).p.coefficientWords_end (l2etJob h).F
  have hp : (l2etJob h).p = l2weArena (P+c+6+bits) d := rfl
  have hdesc : (l2etJob h).scatter.desc.toNat = P+c := by
    change (((P+c : ℕ) : ℤ)).toNat = P+c; simp
  have hsw : (l2etJob h).scatterWords.length = 6 := rfl
  have hrw := l2et_rowWords_length h
  simp only [h2PreparedCells,Set.mem_union,Set.mem_setOf_eq,hML,hrw,hdesc,hsw] at hz
  rcases hz with ((((((hz|hz)|hz)|hz)|hz)|hz)|hz)
  · left; omega
  · right; right; right; omega
  · right; right; right; omega
  · right; left; omega
  · right; right; right; omega
  · right; right; right; omega
  · obtain ⟨j,hj,hj'|hj'⟩ := hz
    · change j < c at hj
      change z = ((P : ℤ)+(j : ℤ)).toNat at hj'
      right; left; omega
    · change j < c at hj
      change z = ((ofs : ℤ)+(tgt j : ℤ)).toNat at hj'
      right; right; left; exact ⟨j,hj,by omega⟩

/-- Descriptor cells of the placed job. -/
theorem l2et_descCell (h : L2ETOk w d nr nc c R stage ofs P bits A B tgt) (row z : ℕ)
    (hz : z ∈ h2QDescCells (l2etJob h) row) :
    (row ≤ z ∧ z < row+11) ∨ (P+c ≤ z ∧ z < P+c+6) ∨
      (P+c+6+bits ≤ z ∧ z < (l2weArena (P+c+6+bits) d).leftInput) := by
  obtain ⟨r0,r1,r2,r3,r4,r5,r6⟩ := l2et_arena_ranges (P+c+6+bits) d
  have eE : (l2etJob h).p.endAddress = (l2weArena (P+c+6+bits) d).endAddress := rfl
  have eMS : (l2etJob h).p.metadata.start = (l2weArena (P+c+6+bits) d).metadata.start := rfl
  have eLC : (l2etJob h).p.leftCoef = (l2weArena (P+c+6+bits) d).leftCoef := rfl
  have eLI : (l2etJob h).p.leftInput = (l2weArena (P+c+6+bits) d).leftInput := rfl
  have eRI : (l2etJob h).p.rightInput = (l2weArena (P+c+6+bits) d).rightInput := rfl
  have eLW : (l2etJob h).p.leftWork = (l2weArena (P+c+6+bits) d).leftWork := rfl
  have eLD : (l2etJob h).p.leftWidth^(l2etJob h).p.depth = (l2weArena (P+c+6+bits) d).leftWidth^d := rfl
  have eRD : (l2etJob h).p.rightWidth^(l2etJob h).p.depth = (l2weArena (P+c+6+bits) d).rightWidth^d := rfl
  have eLD' : (l2weArena (P+c+6+bits) d).leftWidth^(l2weArena (P+c+6+bits) d).depth =
    (l2weArena (P+c+6+bits) d).leftWidth^d := rfl
  have eRD' : (l2weArena (P+c+6+bits) d).rightWidth^(l2weArena (P+c+6+bits) d).depth =
    (l2weArena (P+c+6+bits) d).rightWidth^d := rfl
  have hML := (l2etJob h).p.packedMetadata_length (l2etJob h).h
  have hCE := (l2etJob h).p.coefficientWords_end (l2etJob h).F
  have hp : (l2etJob h).p = l2weArena (P+c+6+bits) d := rfl
  have hdesc : (l2etJob h).scatter.desc.toNat = P+c := by
    change (((P+c : ℕ) : ℤ)).toNat = P+c; simp
  have hsw : (l2etJob h).scatterWords.length = 6 := rfl
  have hrw := l2et_rowWords_length h
  simp only [h2QDescCells,Set.mem_union,Set.mem_setOf_eq,hML,hrw,hdesc,hsw] at hz
  rcases hz with (((hz|hz)|hz)|hz)
  · left; omega
  · right; right; omega
  · right; right; omega
  · right; left; omega

/-- Data cells of the placed job. -/
theorem l2et_dataCell (h : L2ETOk w d nr nc c R stage ofs P bits A B tgt) (z : ℕ)
    (hz : z ∈ h2QDataCells (l2etJob h)) :
    ((l2weArena (P+c+6+bits) d).leftInput ≤ z ∧ z < (l2weArena (P+c+6+bits) d).leftWork) ∨
      (P ≤ z ∧ z < P+c) ∨ (∃ i < c, z = ofs+tgt i) := by
  obtain ⟨r0,r1,r2,r3,r4,r5,r6⟩ := l2et_arena_ranges (P+c+6+bits) d
  have eE : (l2etJob h).p.endAddress = (l2weArena (P+c+6+bits) d).endAddress := rfl
  have eMS : (l2etJob h).p.metadata.start = (l2weArena (P+c+6+bits) d).metadata.start := rfl
  have eLC : (l2etJob h).p.leftCoef = (l2weArena (P+c+6+bits) d).leftCoef := rfl
  have eLI : (l2etJob h).p.leftInput = (l2weArena (P+c+6+bits) d).leftInput := rfl
  have eRI : (l2etJob h).p.rightInput = (l2weArena (P+c+6+bits) d).rightInput := rfl
  have eLW : (l2etJob h).p.leftWork = (l2weArena (P+c+6+bits) d).leftWork := rfl
  have eLD : (l2etJob h).p.leftWidth^(l2etJob h).p.depth = (l2weArena (P+c+6+bits) d).leftWidth^d := rfl
  have eRD : (l2etJob h).p.rightWidth^(l2etJob h).p.depth = (l2weArena (P+c+6+bits) d).rightWidth^d := rfl
  have eLD' : (l2weArena (P+c+6+bits) d).leftWidth^(l2weArena (P+c+6+bits) d).depth =
    (l2weArena (P+c+6+bits) d).leftWidth^d := rfl
  have eRD' : (l2weArena (P+c+6+bits) d).rightWidth^(l2weArena (P+c+6+bits) d).depth =
    (l2weArena (P+c+6+bits) d).rightWidth^d := rfl
  have hp : (l2etJob h).p = l2weArena (P+c+6+bits) d := rfl
  simp only [h2QDataCells,Set.mem_union,Set.mem_setOf_eq] at hz
  rcases hz with ((hz|hz)|hz)
  · left; omega
  · left; omega
  · obtain ⟨j,hj,hj'|hj'⟩ := hz
    · change j < c at hj
      change z = ((P : ℤ)+(j : ℤ)).toNat at hj'
      right; left; omega
    · change j < c at hj
      change z = ((ofs : ℤ)+(tgt j : ℤ)).toNat at hj'
      right; right; exact ⟨j,hj,by omega⟩

/-- The job cells (`h2JobCells` clause) of the placed job. -/
theorem l2et_jobCell (h : L2ETOk w d nr nc c R stage ofs P bits A B tgt) (row z : ℤ)
    (hz : (l2etJob h).ReadCell row z ∨
      (((l2etJob h).p.start : ℤ) ≤ z ∧ z ≤ (l2etJob h).p.endAddress) ∨
      ((l2etJob h).b.state ≤ z ∧ 128 ≤ z ∧ z < (l2etJob h).b.results+(l2etJob h).b.count) ∨
      ((l2etJob h).d.table ≤ z ∧ z < (l2etJob h).d.table+(l2etJob h).d.bits) ∨
      (∃ i < (l2etJob h).b.count, z = (l2etJob h).b.source i)) :
    (row ≤ z ∧ z < row+11) ∨ ((128 : ℤ) ≤ z ∧ z < (R : ℤ)+2*c) ∨ (∃ i < c, z = (ofs : ℤ)+(tgt i : ℤ)) ∨
      ((P : ℤ) ≤ z ∧ z ≤ ((l2weArena (P+c+6+bits) d).endAddress : ℤ)) := by
  obtain ⟨r0,r1,r2,r3,r4,r5,r6⟩ := l2et_arena_ranges (P+c+6+bits) d
  have eE : (l2etJob h).p.endAddress = (l2weArena (P+c+6+bits) d).endAddress := rfl
  have eMS : (l2etJob h).p.metadata.start = (l2weArena (P+c+6+bits) d).metadata.start := rfl
  have eLC : (l2etJob h).p.leftCoef = (l2weArena (P+c+6+bits) d).leftCoef := rfl
  have eLI : (l2etJob h).p.leftInput = (l2weArena (P+c+6+bits) d).leftInput := rfl
  have eRI : (l2etJob h).p.rightInput = (l2weArena (P+c+6+bits) d).rightInput := rfl
  have eLW : (l2etJob h).p.leftWork = (l2weArena (P+c+6+bits) d).leftWork := rfl
  have eLD : (l2etJob h).p.leftWidth^(l2etJob h).p.depth = (l2weArena (P+c+6+bits) d).leftWidth^d := rfl
  have eRD : (l2etJob h).p.rightWidth^(l2etJob h).p.depth = (l2weArena (P+c+6+bits) d).rightWidth^d := rfl
  have eLD' : (l2weArena (P+c+6+bits) d).leftWidth^(l2weArena (P+c+6+bits) d).depth =
    (l2weArena (P+c+6+bits) d).leftWidth^d := rfl
  have eRD' : (l2weArena (P+c+6+bits) d).rightWidth^(l2weArena (P+c+6+bits) d).depth =
    (l2weArena (P+c+6+bits) d).rightWidth^d := rfl
  have r5' : ((l2weArena (P+c+6+bits) d).leftWork : ℤ) ≤ (l2weArena (P+c+6+bits) d).endAddress := by
    exact_mod_cast r5
  rcases hz with hz|hz|hz|hz|hz
  · rcases l2et_readCell h row z hz with hz|hz|hz|hz
    · left; exact hz
    · right; right; right; push_cast at hz ⊢; omega
    · right; right; left; exact hz
    · right; right; right; push_cast at hz ⊢; omega
  · right; right; right
    change ((P+c+6+bits : ℕ) : ℤ) ≤ z ∧ _ at hz
    push_cast at hz; omega
  · right; left
    change (65 : ℤ) ≤ z ∧ 128 ≤ z ∧ z < ((R+c : ℕ) : ℤ)+(c : ℤ) at hz
    push_cast at hz; omega
  · right; right; right
    change ((P+c+6 : ℕ) : ℤ) ≤ z ∧ z < ((P+c+6 : ℕ) : ℤ)+(bits : ℤ) at hz
    push_cast at hz ⊢
    have : ((P+c+6+bits : ℕ) : ℤ) ≤ (l2weArena (P+c+6+bits) d).endAddress := by
      exact_mod_cast (l2weArena (P+c+6+bits) d).start_le_endAddress
    push_cast at this
    omega
  · right; right; right
    obtain ⟨i,-,rfl⟩ := hz
    obtain ⟨s1,s2⟩ := l2et_src_bounds (P+c+6+bits) d nc i
    obtain ⟨-,-,-,-,-,h6,-⟩ := l2et_arena_chain (P+c+6+bits) d
    change (P : ℤ) ≤ ((l2etSrc (P+c+6+bits) d nc i : ℕ) : ℤ) ∧
      ((l2etSrc (P+c+6+bits) d nc i : ℕ) : ℤ) ≤ ((l2weArena (P+c+6+bits) d).endAddress : ℤ)
    constructor
    · have : P ≤ (l2weArena (P+c+6+bits) d).outputWork := by omega
      exact_mod_cast this.trans s1
    · exact_mod_cast s2.le


theorem l2et_coefWords (st d : ℕ) :
    (l2weArena st d).coefficientWords l2wAction.formula = l2wAction.words := rfl

/-- The shape scalars of the arena are below its end. -/
theorem l2et_shape_le (st d : ℕ) :
    let p := l2weArena st d
    p.depth ≤ p.endAddress ∧ p.rows ≤ p.endAddress ∧ p.inner ≤ p.endAddress ∧
      p.cols ≤ p.endAddress ∧ p.rank ≤ p.endAddress := by
  intro p
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩ := l2et_chain p
  have hWid : p.leftWidth+p.rightWidth+p.outWidth+p.rank ≤ p.endAddress := by
    unfold SelectorTileArena.endAddress; omega
  have hDep : p.depth ≤ p.space := by unfold SelectorTileArena.space; omega
  have e1 : p.rows ≤ p.leftWidth := Nat.le_mul_of_pos_right _ l2wAction_inner_pos
  have e2 : p.inner ≤ p.rightWidth := Nat.le_mul_of_pos_right _ l2wAction_cols_pos
  have e3 : p.cols ≤ p.rightWidth := Nat.le_mul_of_pos_left _ l2wAction_inner_pos
  refine ⟨by omega,by omega,by omega,by omega,by omega⟩

/-- The descriptor words of the placed job are signed. -/
theorem l2et_descWords (h : L2ETOk w d nr nc c R stage ofs P bits A B tgt)
    (hDiv : l2weDiv d < 2^(w-1)) (hCoef : ∀ z ∈ l2wAction.words, h2QSigned w z) :
    ∀ z ∈ h2QDescWords (l2etJob h), h2QSigned w z := by
  obtain ⟨e1,e2⟩ := h.endN
  obtain ⟨a,b,e,f⟩ := h.lin
  obtain ⟨r0,r1,r2,r3,r4,r5,r6⟩ := l2et_arena_ranges (P+c+6+bits) d
  have eE : (l2etJob h).p.endAddress = (l2weArena (P+c+6+bits) d).endAddress := rfl
  have eMS : (l2etJob h).p.metadata.start = (l2weArena (P+c+6+bits) d).metadata.start := rfl
  have eLC : (l2etJob h).p.leftCoef = (l2weArena (P+c+6+bits) d).leftCoef := rfl
  have eLI : (l2etJob h).p.leftInput = (l2weArena (P+c+6+bits) d).leftInput := rfl
  have eRI : (l2etJob h).p.rightInput = (l2weArena (P+c+6+bits) d).rightInput := rfl
  have eLW : (l2etJob h).p.leftWork = (l2weArena (P+c+6+bits) d).leftWork := rfl
  have eLD : (l2etJob h).p.leftWidth^(l2etJob h).p.depth = (l2weArena (P+c+6+bits) d).leftWidth^d := rfl
  have eRD : (l2etJob h).p.rightWidth^(l2etJob h).p.depth = (l2weArena (P+c+6+bits) d).rightWidth^d := rfl
  have eLD' : (l2weArena (P+c+6+bits) d).leftWidth^(l2weArena (P+c+6+bits) d).depth =
    (l2weArena (P+c+6+bits) d).leftWidth^d := rfl
  have eRD' : (l2weArena (P+c+6+bits) d).rightWidth^(l2weArena (P+c+6+bits) d).depth =
    (l2weArena (P+c+6+bits) d).rightWidth^d := rfl
  have hE : ((l2weArena (P+c+6+bits) d).endAddress : ℤ) < (2 : ℤ)^(w-1) := by exact_mod_cast e2
  have hD : ((l2weDiv d : ℕ) : ℤ) < (2 : ℤ)^(w-1) := by exact_mod_cast hDiv
  have hP0 : (0 : ℤ) < (2 : ℤ)^(w-1) := by positivity
  have hms : (l2weArena (P+c+6+bits) d).metadata.start ≤ (l2weArena (P+c+6+bits) d).endAddress := by
    omega
  intro z hz
  simp only [h2QDescWords,List.mem_append] at hz
  rcases hz with ((hz|hz)|hz)|hz
  · change z ∈ [((l2weArena (P+c+6+bits) d).metadata.start : ℤ),(P : ℤ),(ofs : ℤ),0,(R : ℤ),
      ((R+c : ℕ) : ℤ),(c : ℤ),((l2weDiv d : ℕ) : ℤ),(bits : ℤ),((P+c+6 : ℕ) : ℤ),((P+c : ℕ) : ℤ)+6] at hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      refine ⟨?_,?_⟩ <;> push_cast <;> omega
  · have := l2et_meta_bound (l2etJob h).p (l2etJob h).h z hz
    change -(((l2weArena (P+c+6+bits) d).endAddress : ℕ) : ℤ) ≤ z ∧ z ≤ _ at this
    exact ⟨by omega,by omega⟩
  · change z ∈ (l2weArena (P+c+6+bits) d).coefficientWords l2wAction.formula at hz
    rw [l2et_coefWords] at hz
    exact hCoef z hz
  · change z ∈ [(P : ℤ),((R+c : ℕ) : ℤ),(stage : ℤ),-(c : ℤ),-1,1] at hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl <;> refine ⟨?_,?_⟩ <;> push_cast <;> omega

/-- The spec words of the placed job are signed. -/
theorem l2et_specWords (h : L2ETOk w d nr nc c R stage ofs P bits A B tgt)
    (hDiv : l2weDiv d < 2^(w-1)) (row : ℕ) (hRow : row < 2^(w-1)) :
    ∀ z ∈ h2QSpecWords (l2etJob h) row 0, h2QSigned w z := by
  obtain ⟨e1,e2⟩ := h.endN
  obtain ⟨a,b,e,f⟩ := h.lin
  obtain ⟨r0,r1,r2,r3,r4,r5,r6⟩ := l2et_arena_ranges (P+c+6+bits) d
  have eE : (l2etJob h).p.endAddress = (l2weArena (P+c+6+bits) d).endAddress := rfl
  have eMS : (l2etJob h).p.metadata.start = (l2weArena (P+c+6+bits) d).metadata.start := rfl
  have eLC : (l2etJob h).p.leftCoef = (l2weArena (P+c+6+bits) d).leftCoef := rfl
  have eLI : (l2etJob h).p.leftInput = (l2weArena (P+c+6+bits) d).leftInput := rfl
  have eRI : (l2etJob h).p.rightInput = (l2weArena (P+c+6+bits) d).rightInput := rfl
  have eLW : (l2etJob h).p.leftWork = (l2weArena (P+c+6+bits) d).leftWork := rfl
  have eLD : (l2etJob h).p.leftWidth^(l2etJob h).p.depth = (l2weArena (P+c+6+bits) d).leftWidth^d := rfl
  have eRD : (l2etJob h).p.rightWidth^(l2etJob h).p.depth = (l2weArena (P+c+6+bits) d).rightWidth^d := rfl
  have eLD' : (l2weArena (P+c+6+bits) d).leftWidth^(l2weArena (P+c+6+bits) d).depth =
    (l2weArena (P+c+6+bits) d).leftWidth^d := rfl
  have eRD' : (l2weArena (P+c+6+bits) d).rightWidth^(l2weArena (P+c+6+bits) d).depth =
    (l2weArena (P+c+6+bits) d).rightWidth^d := rfl
  obtain ⟨s1,s2,s3,s4,s5⟩ := l2et_shape_le (P+c+6+bits) d
  have hE : ((l2weArena (P+c+6+bits) d).endAddress : ℤ) < (2 : ℤ)^(w-1) := by exact_mod_cast e2
  have hD : ((l2weDiv d : ℕ) : ℤ) < (2 : ℤ)^(w-1) := by exact_mod_cast hDiv
  have hR : ((row : ℕ) : ℤ) < (2 : ℤ)^(w-1) := by exact_mod_cast hRow
  have hP0 : (0 : ℤ) < (2 : ℤ)^(w-1) := by positivity
  have hms : (l2weArena (P+c+6+bits) d).metadata.start ≤ (l2weArena (P+c+6+bits) d).endAddress := by
    omega
  intro z hz
  change z ∈ [(row : ℤ),((l2weArena (P+c+6+bits) d).metadata.start : ℤ),(P : ℤ),(ofs : ℤ),0,(R : ℤ),
      ((R+c : ℕ) : ℤ),(c : ℤ),((l2weDiv d : ℕ) : ℤ),(bits : ℤ),((P+c+6 : ℕ) : ℤ),((P+c : ℕ) : ℤ)] ++
    [((l2weArena (P+c+6+bits) d).start : ℤ),((l2weArena (P+c+6+bits) d).depth : ℤ),
      ((l2weArena (P+c+6+bits) d).rows : ℤ),((l2weArena (P+c+6+bits) d).inner : ℤ),
      ((l2weArena (P+c+6+bits) d).cols : ℤ),((l2weArena (P+c+6+bits) d).rank : ℤ),((0 : ℕ) : ℤ),
      (stage : ℤ)] at hz
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)|(rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;>
    refine ⟨?_,?_⟩ <;> push_cast <;> omega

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
# L2 writer, emit tiles: one memory for all the data cells

The data cells of a job (both packed operands, the ids and the offsets) are indexed by
`L2ETCellT J`. If the cell addresses of all the jobs are injective, one memory (`Classical.choice`
over the address preimage) satisfies every job's `H2QDataReady`, and each of its words is `0` or a
cell value.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The data cells of a job. -/
abbrev L2ETCellT {w : ℕ} (J : SelectorTileScheduledJob w) : Type :=
  (Fin J.p.depth → Fin J.p.leftWidth) ⊕ (Fin J.p.depth → Fin J.p.rightWidth) ⊕
    Fin J.b.count ⊕ Fin J.b.count

/-- The address of a data cell. -/
def l2etAddr {w : ℕ} {J : SelectorTileScheduledJob w} : L2ETCellT J → ℕ
  | .inl u => J.p.leftInput+(finFunctionFinEquiv u).val
  | .inr (.inl u) => J.p.rightInput+(finFunctionFinEquiv u).val
  | .inr (.inr (.inl i)) => (J.ids+i.val).toNat
  | .inr (.inr (.inr i)) => (J.offsets+J.request i.val).toNat

/-- The value of a data cell. -/
def l2etCV {w : ℕ} {J : SelectorTileScheduledJob w} : L2ETCellT J → ℤ
  | .inl u => selectorTraceReadMatrices J.A J.B (Sum.inl u)
  | .inr (.inl u) => selectorTraceReadMatrices J.A J.B (Sum.inr u)
  | .inr (.inr (.inl i)) => J.request i.val
  | .inr (.inr (.inr i)) => J.offset i.val

open Classical in
/-- The memory of all data cells. -/
def l2etMu {w total : ℕ} (jobs : ℕ → SelectorTileScheduledJob w) (a : ℕ) : ℤ :=
  if h : ∃ s : (Σ j : Fin total, L2ETCellT (jobs j)), l2etAddr s.2 = a then l2etCV (Classical.choose h).2
  else 0

theorem l2etMu_addr {w total : ℕ} (jobs : ℕ → SelectorTileScheduledJob w)
    (hInj : ∀ s s' : (Σ j : Fin total, L2ETCellT (jobs j)), l2etAddr s.2 = l2etAddr s'.2 → s = s')
    (s : Σ j : Fin total, L2ETCellT (jobs j)) :
    l2etMu (total := total) jobs (l2etAddr s.2) = l2etCV s.2 := by
  have h : ∃ s' : (Σ j : Fin total, L2ETCellT (jobs j)), l2etAddr s'.2 = l2etAddr s.2 := ⟨s,rfl⟩
  unfold l2etMu
  rw [dif_pos h]
  rw [hInj _ _ (Classical.choose_spec h)]

theorem l2etMu_cases {w total : ℕ} (jobs : ℕ → SelectorTileScheduledJob w) (a : ℕ) :
    l2etMu (total := total) jobs a = 0 ∨
      ∃ s : (Σ j : Fin total, L2ETCellT (jobs j)), l2etMu (total := total) jobs a = l2etCV s.2 := by
  unfold l2etMu
  split_ifs with h
  · exact Or.inr ⟨_,rfl⟩
  · exact Or.inl rfl

theorem l2etMu_ready {w total : ℕ} (jobs : ℕ → SelectorTileScheduledJob w)
    (hInj : ∀ s s' : (Σ j : Fin total, L2ETCellT (jobs j)), l2etAddr s.2 = l2etAddr s'.2 → s = s')
    (j : ℕ) (hj : j < total) : H2QDataReady (jobs j) (l2etMu (total := total) jobs) := by
  have hM := l2etMu_addr jobs hInj
  refine ⟨fun u => hM ⟨⟨j,hj⟩,.inl u⟩,fun u => hM ⟨⟨j,hj⟩,.inr (.inl u)⟩,
    fun i hi => hM ⟨⟨j,hj⟩,.inr (.inr (.inl ⟨i,hi⟩))⟩,fun i hi => hM ⟨⟨j,hj⟩,.inr (.inr (.inr ⟨i,hi⟩))⟩⟩

/-! ## The data cells of a placed job -/

section Placed

variable {w d nr nc c R stage ofs P bits : ℕ} {A B : ℕ → ℕ → ℤ} {tgt : ℕ → ℕ}

theorem l2et_cellAddr (h : L2ETOk w d nr nc c R stage ofs P bits A B tgt) {J : SelectorTileScheduledJob w}
    (hJ : J = l2etJob h) (q : L2ETCellT J) :
    ((l2weArena (P+c+6+bits) d).leftInput ≤ l2etAddr q ∧
        l2etAddr q < (l2weArena (P+c+6+bits) d).leftWork) ∨
      (∃ i < c, l2etAddr q = P+i) ∨ (∃ i < c, l2etAddr q = ofs+tgt i) := by
  subst hJ
  obtain ⟨r0,r1,r2,r3,r4,r5,r6⟩ := l2et_arena_ranges (P+c+6+bits) d
  rcases q with u | u | i | i
  · have hu : (finFunctionFinEquiv u).val < (l2weArena (P+c+6+bits) d).leftWidth^d := (finFunctionFinEquiv u).isLt
    left
    show (l2weArena (P+c+6+bits) d).leftInput ≤ (l2weArena (P+c+6+bits) d).leftInput+(finFunctionFinEquiv u).val ∧
      (l2weArena (P+c+6+bits) d).leftInput+(finFunctionFinEquiv u).val < (l2weArena (P+c+6+bits) d).leftWork
    omega
  · have hu : (finFunctionFinEquiv u).val < (l2weArena (P+c+6+bits) d).rightWidth^d := (finFunctionFinEquiv u).isLt
    left
    show (l2weArena (P+c+6+bits) d).leftInput ≤ (l2weArena (P+c+6+bits) d).rightInput+(finFunctionFinEquiv u).val ∧
      (l2weArena (P+c+6+bits) d).rightInput+(finFunctionFinEquiv u).val < (l2weArena (P+c+6+bits) d).leftWork
    omega
  · right; left
    exact ⟨i.val,i.isLt,by show ((P : ℤ)+(i.val : ℤ)).toNat = P+i.val; omega⟩
  · right; right
    exact ⟨i.val,i.isLt,by show ((ofs : ℤ)+(tgt i.val : ℤ)).toNat = ofs+tgt i.val; omega⟩

theorem l2et_cellInj (h : L2ETOk w d nr nc c R stage ofs P bits A B tgt) {J : SelectorTileScheduledJob w}
    (hJ : J = l2etJob h) (htgt : ∀ i < c, ∀ i' < c, tgt i = tgt i' → i = i') (q q' : L2ETCellT J)
    (he : l2etAddr q = l2etAddr q') : q = q' := by
  subst hJ
  obtain ⟨r0,r1,r2,r3,r4,r5,r6⟩ := l2et_arena_ranges (P+c+6+bits) d
  obtain ⟨a,b,e,f⟩ := h.lin
  have hT := h.tgtLt
  have eL : (l2etJob h).p.leftInput = (l2weArena (P+c+6+bits) d).leftInput := rfl
  have eR : (l2etJob h).p.rightInput = (l2weArena (P+c+6+bits) d).rightInput := rfl
  have eI : (l2etJob h).ids = (P : ℤ) := rfl
  have eO : (l2etJob h).offsets = (ofs : ℤ) := rfl
  have eQ : ∀ i, (l2etJob h).request i = (tgt i : ℤ) := fun _ => rfl
  have eC : (l2etJob h).b.count = c := rfl
  have eLD : (l2etJob h).p.leftWidth^(l2etJob h).p.depth = (l2weArena (P+c+6+bits) d).leftWidth^d := rfl
  have eRD : (l2etJob h).p.rightWidth^(l2etJob h).p.depth = (l2weArena (P+c+6+bits) d).rightWidth^d := rfl
  have bL (u : Fin (l2etJob h).p.depth → Fin (l2etJob h).p.leftWidth) :
      (finFunctionFinEquiv u).val < (l2weArena (P+c+6+bits) d).leftWidth^d := (finFunctionFinEquiv u).isLt
  have bR (u : Fin (l2etJob h).p.depth → Fin (l2etJob h).p.rightWidth) :
      (finFunctionFinEquiv u).val < (l2weArena (P+c+6+bits) d).rightWidth^d := (finFunctionFinEquiv u).isLt
  rcases q with u | u | i | i <;> rcases q' with u' | u' | i' | i' <;>
    simp only [l2etAddr,eL,eR,eI,eO,eQ] at he
  · exact congrArg Sum.inl (finFunctionFinEquiv.injective (Fin.ext (by omega)))
  · exfalso; have := bL u; have := bR u'; omega
  · exfalso; have := bL u; have := i'.isLt; omega
  · exfalso; have := bL u; have := hT _ i'.isLt; omega
  · exfalso; have := bR u; have := bL u'; omega
  · exact congrArg (fun t => Sum.inr (Sum.inl t)) (finFunctionFinEquiv.injective (Fin.ext (by omega)))
  · exfalso; have := bR u; have := i'.isLt; omega
  · exfalso; have := bR u; have := hT _ i'.isLt; omega
  · exfalso; have := i.isLt; have := bL u'; omega
  · exfalso; have := i.isLt; have := bR u'; omega
  · exact congrArg (fun t => Sum.inr (Sum.inr (Sum.inl t))) (Fin.ext (by omega))
  · exfalso; have := i.isLt; have := hT _ i'.isLt; omega
  · exfalso; have := hT _ i.isLt; have := bL u'; omega
  · exfalso; have := hT _ i.isLt; have := bR u'; omega
  · exfalso; have := hT _ i.isLt; have := i'.isLt; omega
  · exact congrArg (fun t => Sum.inr (Sum.inr (Sum.inr t)))
      (Fin.ext (htgt _ i.isLt _ i'.isLt (by omega)))

/-- The cell values are signed. -/
theorem l2et_cellVal (h : L2ETOk w d nr nc c R stage ofs P bits A B tgt) {J : SelectorTileScheduledJob w}
    (hJ : J = l2etJob h) (hA : ∀ r k, h2QSigned w (A r k)) (hB : ∀ k v, h2QSigned w (B k v))
    (q : L2ETCellT J) : h2QSigned w (l2etCV q) := by
  subst hJ
  obtain ⟨a,b,e,f⟩ := h.lin
  obtain ⟨e1,e2⟩ := h.endN
  rcases q with u | u | i | i
  · exact hA _ _
  · exact hB _ _
  · have := h.tgtLt i.val i.isLt
    change -(2 : ℤ)^(w-1) ≤ ((tgt i.val : ℕ) : ℤ) ∧ ((tgt i.val : ℕ) : ℤ) < (2 : ℤ)^(w-1)
    have h2 : tgt i.val < 2^(w-1) := by omega
    have h3 : ((tgt i.val : ℕ) : ℤ) < (2 : ℤ)^(w-1) := by exact_mod_cast h2
    have h4 : (0 : ℤ) ≤ (2 : ℤ)^(w-1) := by positivity
    omega
  · obtain ⟨s1,s2⟩ := l2et_src_arena h i.val
    change -(2 : ℤ)^(w-1) ≤ ((l2etSrc (P+c+6+bits) d nc i.val : ℕ) : ℤ) ∧
      ((l2etSrc (P+c+6+bits) d nc i.val : ℕ) : ℤ) < (2 : ℤ)^(w-1)
    have h3 : ((l2etSrc (P+c+6+bits) d nc i.val : ℕ) : ℤ) < (2 : ℤ)^(w-1) := by exact_mod_cast s2
    have h4 : (0 : ℤ) ≤ (2 : ℤ)^(w-1) := by positivity
    omega

end Placed

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit tiles: `l2et_layout`

Global facts about the explicit placement. The descriptor rows are at `[base, bank)`, the offsets
bank at `[bank, bank+k·W)`, and job `j`'s block at `[P j, P j+blk j)`. Blocks come in reverse job
order, so for `i < j` we have `P j+blk j ≤ P i`. Every cell is either a request/result cell in
`[128, stage)` or lies in `[base, hi)`; the tracked cells `[stage, base)` are untouched.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem l2et_take_mono {α : Type*} (D : List α) (f : α → ℕ) {a b : ℕ} (hab : a ≤ b) :
    ((D.take a).map f).sum ≤ ((D.take b).map f).sum := by
  have := l2et_take_le (D.take b) f a
  rwa [List.take_take,min_eq_left hab] at this

/-- Blocks come in reverse job order. -/
theorem l2et_P_order {M k : ℕ} (w width : ℕ) (D : List (L2WJob M k)) (i j : Fin D.length)
    (hij : i.val < j.val) : l2weP w width D j+l2weBlk w D[j] ≤ l2weP w width D i := by
  unfold l2weP
  have h1 := l2et_take_drop D (l2weBlk w) (i+1)
  have h2 := l2et_take_drop D (l2weBlk w) j
  have h3 := l2et_take_drop D (l2weBlk w) (j+1)
  have h4 : ((D.take j).map (l2weBlk w)).sum+l2weBlk w D[j] = ((D.take (j+1)).map (l2weBlk w)).sum :=
    l2et_take_add D (l2weBlk w) j j.2
  have h5 := l2et_take_mono D (l2weBlk w) (show i.val+1 ≤ j.val by omega)
  omega

theorem l2et_end_eq {M k : ℕ} (w width : ℕ) (D : List (L2WJob M k)) (j : Fin D.length) :
    (l2weArena (l2weP w width D j+l2weCnt D[j]+6+l2weBits w D[j].depth) D[j].depth).endAddress+1 =
      l2weP w width D j+l2weBlk w D[j] := by
  rw [l2we_arena_end]; unfold l2weBlk l2weSpan; omega

theorem l2et_not_tracked {z : ℤ} {stage W : ℕ} (h : z < stage ∨ (stage : ℤ)+W ≤ z) :
    z ∉ h2Tracked (stage : ℤ) W := by
  rintro ⟨c,hc,rfl⟩; omega

theorem l2et_natAbs_le_sum : ∀ (l : List ℤ) (z : ℤ), z ∈ l → z.natAbs ≤ (l.map Int.natAbs).sum
  | [],z,h => by simp at h
  | a :: l,z,h => by
    simp only [List.mem_cons] at h
    simp only [List.map_cons,List.sum_cons]
    rcases h with rfl | h
    · omega
    · have := l2et_natAbs_le_sum l z h; omega

/-- The coefficient words are signed. -/
theorem l2et_coef_signed (pars : List ℕ) : ∀ z ∈ l2wAction.words, h2QSigned (l2weWid pars) z := by
  intro z hz
  have h := Nat.lt_pow_succ_log_self (b := 2) (by decide)
    (l2wAction.rank+l2wAction.formula.scale.toNat+(l2wAction.words.map Int.natAbs).sum+2)
  have hz' := l2et_natAbs_le_sum _ z hz
  have hA : z.natAbs < 2^l2weAct := by unfold l2weAct; omega
  have hw' : l2weAct+1 ≤ l2weWid pars := by
    unfold l2weWid h2WMax l2weW
    nlinarith [Nat.zero_le (Nat.log 2 (parN pars)),Nat.zero_le l2weAct]
  have hw : l2weAct ≤ l2weWid pars-1 := by omega
  have h2 : 2^l2weAct ≤ 2^(l2weWid pars-1) := Nat.pow_le_pow_right (by decide) hw
  have h3 : (z.natAbs : ℤ) < (2 : ℤ)^(l2weWid pars-1) := by exact_mod_cast hA.trans_le h2
  constructor <;> omega

theorem l2et_cellAddr' {w d nr nc c R stage ofs P bits : ℕ} {A B : ℕ → ℕ → ℤ} {tgt : ℕ → ℕ}
    (h : L2ETOk w d nr nc c R stage ofs P bits A B tgt) {J : SelectorTileScheduledJob w}
    (hJ : J = l2etJob h) (q : L2ETCellT J) (a : ℕ) (ha : l2etAddr q = a) :
    ((l2weArena (P+c+6+bits) d).leftInput ≤ a ∧ a < (l2weArena (P+c+6+bits) d).leftWork) ∨
      (∃ i < c, a = P+i) ∨ (∃ i < c, a = ofs+tgt i) := by
  subst ha; exact l2et_cellAddr h hJ q

/-- The hypotheses of `l2et_layout`, bundled. -/
structure L2ETCtx (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (plan : Plan x hp)
    (D : List (L2WJob (mid x hp) (outer x hp))) (Aof Bof : ℕ → ℕ → ℕ → ℤ) : Prop where
  ok : ∀ j : Fin D.length, l2etOk x hp plan (l2weWid (foldedScratchOracleTask.pars x))
    (l2Packed x hp plan) D j D[j] (Aof j) (Bof j)
  cnt : (D.map l2weCnt).sum = outer x hp*l2Packed x hp plan
  wid : l2Packed x hp plan ≤ (D.map l2weCnt).sum
  start : ∀ j : Fin D.length, D[j].grp.start < outer x hp
  tgt : ∀ j : Fin D.length, ∀ i < l2weCnt D[j], l2etTgt x hp plan D[j] i < l2Packed x hp plan
  inj : ∀ j j' : Fin D.length, ∀ i < l2weCnt D[j], ∀ i' < l2weCnt D[j'],
    D[j].grp.start*l2Packed x hp plan+l2etTgt x hp plan D[j] i =
      D[j'].grp.start*l2Packed x hp plan+l2etTgt x hp plan D[j'] i' → j = j' ∧ i = i'
  signed : ∀ j : Fin D.length, (∀ r c, h2QSigned (l2weWid (foldedScratchOracleTask.pars x)) (Aof j r c)) ∧
    (∀ c v, h2QSigned (l2weWid (foldedScratchOracleTask.pars x)) (Bof j c v))
  hi : l2weHi (l2weWid (foldedScratchOracleTask.pars x)) (l2Packed x hp plan) D+l2weSpan 0+200 ≤
    2^(l2weWid (foldedScratchOracleTask.pars x)-1)
  div : ∀ j : Fin D.length, l2weDiv D[j].depth < 2^(l2weWid (foldedScratchOracleTask.pars x)-1)

section Ctx

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {plan : Plan x hp}
  {D : List (L2WJob (mid x hp) (outer x hp))} {Aof Bof : ℕ → ℕ → ℕ → ℤ}
  {junk : SelectorTileScheduledJob (l2weWid (foldedScratchOracleTask.pars x))} {spec : ℕ}
  (H : L2ETCtx x hp plan D Aof Bof)

local notation "𝕨" => l2weWid (foldedScratchOracleTask.pars x)
local notation "𝕎" => l2Packed x hp plan
local notation "𝕋" => l2etTiles x hp plan (l2weWid (foldedScratchOracleTask.pars x)) (l2Packed x hp plan)
  D Aof Bof junk spec

include H

theorem L2ETCtx.job (j : Fin D.length) : (𝕋).jobs j = l2etJob (H.ok j) := l2etTiles_jobs j (H.ok j)

/-- The per-job placement facts. -/
theorem L2ETCtx.jf (j : Fin D.length) :
    128 ≤ l2weR D j ∧ l2weR D j+2*l2weCnt D[j] ≤ l2weStage D ∧
    l2weBase 𝕎 D+11*j.val+11 ≤ l2weBank 𝕎 D ∧
    (∀ i < l2weCnt D[j], l2weBank 𝕎 D ≤ l2weBank 𝕎 D+D[j].grp.start%outer x hp*𝕎+l2etTgt x hp plan D[j] i ∧
      l2weBank 𝕎 D+D[j].grp.start%outer x hp*𝕎+l2etTgt x hp plan D[j] i < l2weBank 𝕎 D+outer x hp*𝕎) ∧
    l2weBank 𝕎 D+outer x hp*𝕎 ≤ l2weP 𝕨 𝕎 D j ∧
    (l2weArena (l2weP 𝕨 𝕎 D j+l2weCnt D[j]+6+l2weBits 𝕨 D[j].depth) D[j].depth).endAddress+1 =
      l2weP 𝕨 𝕎 D j+l2weBlk 𝕨 D[j] ∧
    l2weP 𝕨 𝕎 D j+l2weBlk 𝕨 D[j] ≤ l2weHi 𝕨 𝕎 D := by
  have hk := H.ok j
  unfold l2etOk at hk
  have hs := H.start j
  have hmod : D[j].grp.start%outer x hp = D[j].grp.start := Nat.mod_eq_of_lt hs
  refine ⟨hk.r128,hk.rs,?_,?_,?_,l2et_end_eq _ _ D j,l2et_block_le _ _ D j⟩
  · unfold l2weBank; have := j.2; omega
  · intro i hi
    have ht := H.tgt j i hi
    rw [hmod]
    have : D[j].grp.start*𝕎+𝕎 ≤ outer x hp*𝕎 := by
      have := Nat.mul_le_mul_right 𝕎 (show D[j].grp.start+1 ≤ outer x hp by omega)
      rw [Nat.add_mul,Nat.one_mul] at this; exact this
    omega
  · unfold l2weP; omega

theorem L2ETCtx.glob :
    128 ≤ l2weStage D ∧ l2weStage D+𝕎 = l2weBase 𝕎 D ∧ l2weBase 𝕎 D+11*D.length = l2weBank 𝕎 D ∧
      l2weBank 𝕎 D+outer x hp*𝕎 ≤ l2weHi 𝕨 𝕎 D ∧ l2weHi 𝕨 𝕎 D+l2weSpan 0+200 ≤ 2^(𝕨-1) ∧
      400 ≤ 𝕨 := by
  refine ⟨by unfold l2weStage; omega,rfl,rfl,by unfold l2weHi; omega,H.hi,
    l2weWid_ge (foldedScratchOracleTask.pars x)⟩

/-- Read cells of job `j` are in `[base, P j+blk j)`. -/
theorem L2ETCtx.readZone (j : Fin D.length) (z : ℤ)
    (hz : ((𝕋).jobs j).ReadCell (((l2weBase 𝕎 D : ℕ) : ℤ)+11*(j.val : ℤ)) z) :
    ((l2weBase 𝕎 D : ℕ) : ℤ) ≤ z ∧ z < ((l2weP 𝕨 𝕎 D j+l2weBlk 𝕨 D[j] : ℕ) : ℤ) := by
  rw [H.job j] at hz
  have hk := H.ok j
  unfold l2etOk at hk
  obtain ⟨f1,f2,f3,f4,f5,f6,f7⟩ := H.jf j
  obtain ⟨g1,g2,g3,g4,g5,g6⟩ := H.glob
  obtain ⟨r0,r1,r2,r3,r4,r5,r6⟩ := l2et_arena_ranges
    (l2weP 𝕨 𝕎 D j+l2weCnt D[j]+6+l2weBits 𝕨 D[j].depth) D[j].depth
  rcases l2et_readCell hk _ z hz with hz|hz|⟨i,hi,rfl⟩|hz
  · push_cast at hz ⊢; omega
  · push_cast at hz ⊢; omega
  · have := f4 i hi; omega
  · push_cast at hz ⊢; omega

/-- Job cells are request/result cells below the stage, or in `[base, hi)`. -/
theorem L2ETCtx.jobZone (z : ℤ) (hz : z ∈ h2JobCells (𝕋).jobs (𝕋).total (𝕋).base) :
    ((128 : ℤ) ≤ z ∧ z < l2weStage D) ∨ (((l2weBase 𝕎 D : ℕ) : ℤ) ≤ z ∧ z < l2weHi 𝕨 𝕎 D) := by
  obtain ⟨g1,g2,g3,g4,g5,g6⟩ := H.glob
  rcases hz with ⟨h1,h2⟩ | ⟨j,hj,hz⟩
  · right
    change ((l2weBase 𝕎 D : ℕ) : ℤ) ≤ z at h1
    change z < ((l2weBase 𝕎 D : ℕ) : ℤ)+11*((D.length : ℕ) : ℤ) at h2
    constructor <;> omega
  · obtain ⟨jf,rfl⟩ : ∃ jf : Fin D.length, jf.val = j := ⟨⟨j,hj⟩,rfl⟩
    rw [H.job jf] at hz
    have hk := H.ok jf
    unfold l2etOk at hk
    obtain ⟨f1,f2,f3,f4,f5,f6,f7⟩ := H.jf jf
    rcases l2et_jobCell hk _ z hz with hz|hz|⟨i,hi,rfl⟩|hz
    · right
      have hTB : (((𝕋).base : ℕ) : ℤ) = ((l2weBase 𝕎 D : ℕ) : ℤ) := rfl
      push_cast at hz ⊢; omega
    · left; push_cast at hz ⊢; omega
    · right; have := f4 i hi; omega
    · right; push_cast at hz ⊢; omega

/-- Prepared cells are in `[base, hi)`. -/
theorem L2ETCtx.prepZone (j : Fin D.length) (z : ℕ)
    (hz : z ∈ h2PreparedCells ((𝕋).jobs j) (l2weBase 𝕎 D+11*j.val)) :
    l2weBase 𝕎 D ≤ z ∧ z < l2weHi 𝕨 𝕎 D := by
  rw [H.job j] at hz
  have hk := H.ok j
  unfold l2etOk at hk
  obtain ⟨f1,f2,f3,f4,f5,f6,f7⟩ := H.jf j
  obtain ⟨g1,g2,g3,g4,g5,g6⟩ := H.glob
  obtain ⟨r0,r1,r2,r3,r4,r5,r6⟩ := l2et_arena_ranges
    (l2weP 𝕨 𝕎 D j+l2weCnt D[j]+6+l2weBits 𝕨 D[j].depth) D[j].depth
  rcases l2et_prepCell hk _ z hz with hz|hz|⟨i,hi,rfl⟩|hz
  · omega
  · omega
  · have := f4 i hi; omega
  · omega

/-- The block facts of two jobs: equal, or blocks disjoint. -/
theorem L2ETCtx.order (i j : Fin D.length) (hij : i ≠ j) :
    l2weP 𝕨 𝕎 D i+l2weBlk 𝕨 D[i] ≤ l2weP 𝕨 𝕎 D j ∨ l2weP 𝕨 𝕎 D j+l2weBlk 𝕨 D[j] ≤ l2weP 𝕨 𝕎 D i := by
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
  · exact Or.inr (l2et_P_order _ _ D i j h)
  · exact Or.inl (l2et_P_order _ _ D j i h)

theorem L2ETCtx.descDisj (i j : Fin D.length) (hij : i ≠ j) :
    Disjoint (h2QDescCells ((𝕋).jobs i) (l2weBase 𝕎 D+11*i.val))
      (h2QDescCells ((𝕋).jobs j) (l2weBase 𝕎 D+11*j.val)) := by
  rw [Set.disjoint_left]
  intro z hz1 hz2
  rw [H.job i] at hz1
  rw [H.job j] at hz2
  have hki := H.ok i
  unfold l2etOk at hki
  have hkj := H.ok j
  unfold l2etOk at hkj
  have A1 := l2et_descCell hki _ z hz1
  have A2 := l2et_descCell hkj _ z hz2
  obtain ⟨f1,f2,f3,f4,f5,f6,f7⟩ := H.jf i
  obtain ⟨f1',f2',f3',f4',f5',f6',f7'⟩ := H.jf j
  obtain ⟨r0,r1,r2,r3,r4,r5,r6⟩ := l2et_arena_ranges
    (l2weP 𝕨 𝕎 D i+l2weCnt D[i]+6+l2weBits 𝕨 D[i].depth) D[i].depth
  obtain ⟨r0',r1',r2',r3',r4',r5',r6'⟩ := l2et_arena_ranges
    (l2weP 𝕨 𝕎 D j+l2weCnt D[j]+6+l2weBits 𝕨 D[j].depth) D[j].depth
  have hne := Fin.val_ne_of_ne hij
  have ho := H.order i j hij
  rcases A1 with A1|A1|A1 <;> rcases A2 with A2|A2|A2 <;> omega

theorem L2ETCtx.descData (i j : Fin D.length) :
    Disjoint (h2QDescCells ((𝕋).jobs i) (l2weBase 𝕎 D+11*i.val)) (h2QDataCells ((𝕋).jobs j)) := by
  rw [Set.disjoint_left]
  intro z hz1 hz2
  rw [H.job i] at hz1
  rw [H.job j] at hz2
  have hki := H.ok i
  unfold l2etOk at hki
  have hkj := H.ok j
  unfold l2etOk at hkj
  have A1 := l2et_descCell hki _ z hz1
  have A2 := l2et_dataCell hkj z hz2
  obtain ⟨f1,f2,f3,f4,f5,f6,f7⟩ := H.jf i
  obtain ⟨f1',f2',f3',f4',f5',f6',f7'⟩ := H.jf j
  obtain ⟨r0,r1,r2,r3,r4,r5,r6⟩ := l2et_arena_ranges
    (l2weP 𝕨 𝕎 D i+l2weCnt D[i]+6+l2weBits 𝕨 D[i].depth) D[i].depth
  obtain ⟨r0',r1',r2',r3',r4',r5',r6'⟩ := l2et_arena_ranges
    (l2weP 𝕨 𝕎 D j+l2weCnt D[j]+6+l2weBits 𝕨 D[j].depth) D[j].depth
  by_cases hij : i = j
  · subst hij
    rcases A2 with A2|A2|⟨t,ht,rfl⟩
    · rcases A1 with A1|A1|A1 <;> omega
    · rcases A1 with A1|A1|A1 <;> omega
    · have := f4' t ht; rcases A1 with A1|A1|A1 <;> omega
  · have ho := H.order i j hij
    rcases A2 with A2|A2|⟨t,ht,rfl⟩
    · rcases A1 with A1|A1|A1 <;> omega
    · rcases A1 with A1|A1|A1 <;> omega
    · have := f4' t ht; rcases A1 with A1|A1|A1 <;> omega

/-- The data cells of all jobs have distinct addresses. -/
theorem L2ETCtx.cellInj :
    ∀ s s' : (Σ j : Fin D.length, L2ETCellT ((𝕋).jobs j)), l2etAddr s.2 = l2etAddr s'.2 → s = s' := by
  rintro ⟨j,q⟩ ⟨j',q'⟩ he
  have hkj := H.ok j
  unfold l2etOk at hkj
  have hkj' := H.ok j'
  unfold l2etOk at hkj'
  obtain ⟨a,ha,ha'⟩ : ∃ a, l2etAddr q = a ∧ l2etAddr q' = a := ⟨_,he,rfl⟩
  have Cj := l2et_cellAddr' hkj (H.job j) q a ha
  have Cj' := l2et_cellAddr' hkj' (H.job j') q' a ha'
  have hjj : j = j' := by
    by_contra hne
    have ho := H.order j j' hne
    obtain ⟨f1,f2,f3,f4,f5,f6,f7⟩ := H.jf j
    obtain ⟨f1',f2',f3',f4',f5',f6',f7'⟩ := H.jf j'
    obtain ⟨r0,r1,r2,r3,r4,r5,r6⟩ := l2et_arena_ranges
      (l2weP 𝕨 𝕎 D j+l2weCnt D[j]+6+l2weBits 𝕨 D[j].depth) D[j].depth
    obtain ⟨r0',r1',r2',r3',r4',r5',r6'⟩ := l2et_arena_ranges
      (l2weP 𝕨 𝕎 D j'+l2weCnt D[j']+6+l2weBits 𝕨 D[j'].depth) D[j'].depth
    rcases Cj with C|⟨t,ht,C⟩|⟨t,ht,C⟩ <;> rcases Cj' with C'|⟨t',ht',C'⟩|⟨t',ht',C'⟩
    · omega
    · omega
    · have := f4' t' ht'; omega
    · omega
    · omega
    · have := f4' t' ht'; omega
    · have := f4 t ht; omega
    · have := f4 t ht; omega
    -- both offsets
    have hm := Nat.mod_eq_of_lt (H.start j)
    have hm' := Nat.mod_eq_of_lt (H.start j')
    rw [hm] at C
    rw [hm'] at C'
    exact hne (H.inj j j' t ht t' ht' (by omega)).1
  subst hjj
  have htgt : ∀ i < l2weCnt D[j], ∀ i' < l2weCnt D[j],
      l2etTgt x hp plan D[j] i = l2etTgt x hp plan D[j] i' → i = i' :=
    fun i hi i' hi' h => (H.inj j j i hi i' hi' (by rw [h])).2
  rw [l2et_cellInj hkj (H.job j) htgt q q' he]

theorem L2ETCtx.muSigned (a : ℕ) : h2QSigned 𝕨 (l2etMu (total := D.length) (𝕋).jobs a) := by
  rcases l2etMu_cases (total := D.length) (𝕋).jobs a with h | ⟨⟨j,q⟩,h⟩
  · rw [h]; constructor <;> simp
  · rw [h]
    have hkj := H.ok j
    unfold l2etOk at hkj
    exact l2et_cellVal hkj (H.job j) (H.signed j).1 (H.signed j).2 q

/-- (code-level layout) -/
theorem L2ETCtx.lay : L2WLay l2weW 𝕋 x hp plan := by
  obtain ⟨g1,g2,g3,g4,g5,g6⟩ := H.glob
  have hg2 : ((l2weStage D : ℕ) : ℤ)+((𝕎 : ℕ) : ℤ) = ((l2weBase 𝕎 D : ℕ) : ℤ) := by exact_mod_cast g2
  refine ⟨by show 12 ≤ 𝕨; omega,le_rfl,?_,rfl,g1,?_,?_,?_,?_,?_,?_,?_⟩
  · show l2wWLow (foldedScratchOracleTask.pars x) ≤ l2weWid (foldedScratchOracleTask.pars x)
    unfold l2wWLow l2weWid h2WMax l2weW
    nlinarith [Nat.zero_le (Nat.log 2 (parN (foldedScratchOracleTask.pars x))),Nat.zero_le l2weAct]
  · show ((l2weStage D : ℕ) : ℤ)+((𝕎 : ℕ) : ℤ) < (2 : ℤ)^(𝕨-1)
    have : l2weStage D+𝕎 < 2^(𝕨-1) := by omega
    exact_mod_cast this
  · intro z hz
    rcases H.jobZone z hz with ⟨a,b⟩|⟨a,b⟩
    · exact ⟨a,l2et_not_tracked (stage := l2weStage D) (W := 𝕎) (Or.inl b)⟩
    · exact ⟨by omega,l2et_not_tracked (stage := l2weStage D) (W := 𝕎) (Or.inr (by omega))⟩
  · intro j hj z hz
    obtain ⟨jf,rfl⟩ : ∃ jf : Fin D.length, jf.val = j := ⟨⟨j,hj⟩,rfl⟩
    have := H.prepZone jf z hz
    refine ⟨by omega,l2et_not_tracked (stage := l2weStage D) (W := 𝕎) (Or.inr ?_)⟩
    exact_mod_cast (show l2weStage D+𝕎 ≤ z by omega)
  · intro j hj i hi
    obtain ⟨jf,rfl⟩ : ∃ jf : Fin D.length, jf.val = j := ⟨⟨j,hj⟩,rfl⟩
    rw [H.job jf] at hi ⊢
    exact ⟨l2etTgt x hp plan D[jf] i,H.tgt jf i hi,rfl⟩
  · refine ⟨?_,?_,?_,?_,?_,?_⟩
    · show (81 : ℤ) ≤ ((l2weBase 𝕎 D : ℕ) : ℤ)
      exact_mod_cast (show 81 ≤ l2weBase 𝕎 D by omega)
    · show ((l2weBase 𝕎 D : ℕ) : ℤ)+11*((D.length : ℕ) : ℤ) < (2 : ℤ)^(𝕨-1)
      exact_mod_cast (show l2weBase 𝕎 D+11*D.length < 2^(𝕨-1) by omega)
    · intro j hj z hz
      obtain ⟨jf,rfl⟩ : ∃ jf : Fin D.length, jf.val = j := ⟨⟨j,hj⟩,rfl⟩
      have := H.readZone jf z hz
      omega
    · intro i j hij hj hc z hz
      obtain ⟨jf,rfl⟩ : ∃ jf : Fin D.length, jf.val = j := ⟨⟨j,hj⟩,rfl⟩
      obtain ⟨jf',rfl⟩ : ∃ jf' : Fin D.length, jf'.val = i := ⟨⟨i,hij.trans hj⟩,rfl⟩
      have hR := H.readZone jf z hz
      have ho := l2et_P_order 𝕨 𝕎 D jf' jf hij
      rw [H.job jf']
      have hki := H.ok jf'
      unfold l2etOk at hki
      refine ⟨l2etBatch_caller hki z (Or.inr (Or.inr ⟨?_,?_⟩)),?_⟩
      · omega
      · push_cast at hR ⊢; omega
      · intro k hk
        change k < l2weCnt D[jf'] at hk
        have := H.tgt jf' k hk
        change z ≠ ((l2weStage D : ℕ) : ℤ)+((l2etTgt x hp plan D[jf'] k : ℕ) : ℤ)
        omega
    · rintro z ⟨c,hc,rfl⟩
      show (81 : ℤ) ≤ ((l2weStage D : ℕ) : ℤ)+(c : ℤ)
      omega
    · intro j hj hc z hz
      obtain ⟨jf,rfl⟩ : ∃ jf : Fin D.length, jf.val = j := ⟨⟨j,hj⟩,rfl⟩
      obtain ⟨c',hc',rfl⟩ := hz
      change c' < 𝕎 at hc'
      obtain ⟨f1,f2,f3,f4,f5,f6,f7⟩ := H.jf jf
      rw [H.job jf]
      have hk := H.ok jf
      unfold l2etOk at hk
      exact l2etBatch_caller hk (((l2weStage D : ℕ) : ℤ)+(c' : ℤ)) (Or.inr (Or.inr ⟨by omega,by
        push_cast; omega⟩))
  · show l2weHi 𝕨 𝕎 D-128 ≤ ∑ j ∈ Finset.range D.length, l2wJobCells ((𝕋).jobs j)
    rw [Finset.sum_range]
    have hterm : ∀ j : Fin D.length, l2wJobCells ((𝕋).jobs j) = l2weBlk 𝕨 D[j]+4*l2weCnt D[j]+33 := by
      intro j
      rw [H.job j]
      have hE := l2we_arena_end (l2weP 𝕨 𝕎 D j+l2weCnt D[j]+6+l2weBits 𝕨 D[j].depth) D[j].depth
      show (l2weArena (l2weP 𝕨 𝕎 D j+l2weCnt D[j]+6+l2weBits 𝕨 D[j].depth) D[j].depth).endAddress+1-
        (l2weP 𝕨 𝕎 D j+l2weCnt D[j]+6+l2weBits 𝕨 D[j].depth)+l2weBits 𝕨 D[j].depth+5*l2weCnt D[j]+39 = _
      unfold l2weBlk l2weSpan
      omega
    rw [Finset.sum_congr rfl (fun j _ => hterm j),Finset.sum_add_distrib,Finset.sum_add_distrib,
      ← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,
      ← l2et_sum_fin D (l2weBlk 𝕨),← l2et_sum_fin D l2weCnt]
    have hc := H.cnt
    have hw := H.wid
    unfold l2weHi l2weBank l2weBase l2weStage
    omega
  · intro j hj
    obtain ⟨jf,rfl⟩ : ∃ jf : Fin D.length, jf.val = j := ⟨⟨j,hj⟩,rfl⟩
    rw [H.job jf]
    show l2weBits 𝕨 D[jf].depth ≤ 𝕨
    unfold l2weBits; omega

/-- (pure tile facts) -/
theorem L2ETCtx.pure {lim : Limits}
    (hword : 4*((2^𝕨 : ℕ) : ℤ)^2+4*(2^𝕨 : ℕ)+16 ≤ lim.word) : H2QTilePure l2wMenu 𝕋 lim := by
  obtain ⟨g1,g2,g3,g4,g5,g6⟩ := H.glob
  have hge := l2we_hi_ge 𝕨 𝕎 D
  refine ⟨le_refl 128,hge,by show 1 < 𝕨; omega,by show l2weHi 𝕨 𝕎 D ≤ 2^(𝕨-1); omega,hword,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j hj z hz
    obtain ⟨jf,rfl⟩ : ∃ jf : Fin D.length, jf.val = j := ⟨⟨j,hj⟩,rfl⟩
    rw [H.job jf] at hz
    have hk := H.ok jf
    unfold l2etOk at hk
    obtain ⟨f1,f2,f3,f4,f5,f6,f7⟩ := H.jf jf
    exact l2et_specWords hk (H.div jf) _ (by show l2weBase 𝕎 D+11*jf.val < 2^(𝕨-1); omega) z hz
  · intro j hj
    obtain ⟨jf,rfl⟩ : ∃ jf : Fin D.length, jf.val = j := ⟨⟨j,hj⟩,rfl⟩
    refine ⟨l2wAction,rfl,?_⟩
    rw [H.job jf]
    exact l2et_coefWords _ _
  · intro j hj z hz
    obtain ⟨jf,rfl⟩ : ∃ jf : Fin D.length, jf.val = j := ⟨⟨j,hj⟩,rfl⟩
    have := H.prepZone jf z hz
    exact ⟨by show 128 ≤ z; omega,by show z < l2weHi 𝕨 𝕎 D; omega⟩
  · intro z hz
    have hS : ((l2weStage D : ℕ) : ℤ) ≤ ((l2weHi 𝕨 𝕎 D : ℕ) : ℤ) := by
      exact_mod_cast (show l2weStage D ≤ l2weHi 𝕨 𝕎 D by omega)
    have hB : ((l2weBase 𝕎 D : ℕ) : ℤ) ≥ 128 := by exact_mod_cast (show 128 ≤ l2weBase 𝕎 D by omega)
    show ((128 : ℕ) : ℤ) ≤ z ∧ z < ((l2weHi 𝕨 𝕎 D : ℕ) : ℤ)
    rcases H.jobZone z hz with ⟨a,b⟩|⟨a,b⟩ <;> constructor <;> push_cast <;> omega
  · intro i hi j hj hij
    obtain ⟨jf,rfl⟩ : ∃ jf : Fin D.length, jf.val = j := ⟨⟨j,hj⟩,rfl⟩
    obtain ⟨jf',rfl⟩ : ∃ jf' : Fin D.length, jf'.val = i := ⟨⟨i,hi⟩,rfl⟩
    exact H.descDisj jf' jf (fun h => hij (congrArg Fin.val h))
  · intro i hi j hj
    obtain ⟨jf,rfl⟩ : ∃ jf : Fin D.length, jf.val = j := ⟨⟨j,hj⟩,rfl⟩
    obtain ⟨jf',rfl⟩ : ∃ jf' : Fin D.length, jf'.val = i := ⟨⟨i,hi⟩,rfl⟩
    exact H.descData jf' jf
  · intro j hj z hz
    obtain ⟨jf,rfl⟩ : ∃ jf : Fin D.length, jf.val = j := ⟨⟨j,hj⟩,rfl⟩
    rw [H.job jf] at hz
    have hk := H.ok jf
    unfold l2etOk at hk
    exact l2et_descWords hk (H.div jf) (l2et_coef_signed _) z hz
  · exact ⟨l2etMu (total := D.length) (𝕋).jobs,fun j hj => l2etMu_ready (𝕋).jobs H.cellInj j hj,
      fun a _ _ => H.muSigned a⟩
  · show l2weBase 𝕎 D < 2^(𝕨-1); omega
  · show l2weStage D ≤ 2^(𝕨-1); omega
  · intro j hj z h1 h2
    obtain ⟨jf,rfl⟩ : ∃ jf : Fin D.length, jf.val = j := ⟨⟨j,hj⟩,rfl⟩
    obtain ⟨f1,f2,f3,f4,f5,f6,f7⟩ := H.jf jf
    change z < l2weBase 𝕎 D+11*jf.val+11 at h2
    rw [H.job jf]
    refine ⟨Or.inl ?_,Or.inl ?_⟩
    · show z < l2weP 𝕨 𝕎 D jf+l2weCnt D[jf]+6+l2weBits 𝕨 D[jf].depth+2
      omega
    · show (z : ℤ) < ((l2weP 𝕨 𝕎 D jf+l2weCnt D[jf] : ℕ) : ℤ)
      exact_mod_cast (show z < l2weP 𝕨 𝕎 D jf+l2weCnt D[jf] by omega)

end Ctx

/-- (layout) -/
theorem l2et_layout_done : stub_pi% @l2et_layout.stmt := by
  intro x _ hp plan D Aof Bof junk spec lim hOk hCnt hWid hStart hTgt hInj hSigned hHi hDiv hword T
  have H : L2ETCtx x hp plan D Aof Bof := ⟨hOk,hCnt,hWid,hStart,hTgt,hInj,hSigned,hHi,hDiv⟩
  exact ⟨H.lay (junk := junk) (spec := spec),H.pure (junk := junk) (spec := spec) hword,fun j _ => rfl⟩

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit tiles: the composition from the proved parts
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- (composition, proved parts) -/
theorem frontierL2WE_tiles_of_value (l2et_value : stub_pi% @APSPResearch.Frontier.l2et_value.stmt) :
    stub_pi% @APSPResearch.Frontier.frontierL2WE_tiles.stmt := by
  intro x _ hp hn source plan pairC D hP hFit hGood hD lim hword spec _hspec
  obtain ⟨hHi,hDiv⟩ := l2et_hi_done hP hFit hGood hD
  have hw3 : 3 ≤ l2weWid (foldedScratchOracleTask.pars x) := by
    have := l2weWid_ge (foldedScratchOracleTask.pars x); omega
  have hge := l2we_hi_ge (l2weWid (foldedScratchOracleTask.pars x)) (l2Packed x hp plan) D
  have hJ := l2et_junkOk hw3 (by omega)
  rcases hD with ⟨h0,rfl⟩ | ⟨inst,hW,hDg⟩
  · have hWid0 := l2et_outer0_done (plan := plan) hP h0
    obtain ⟨hLay,hPure,hLeft⟩ := l2et_layout_done (x := x) (hp := hp) (plan := plan) (D := [])
      (Aof := fun _ _ _ => 0) (Bof := fun _ _ _ => 0) (junk := l2etJunk hJ) (spec := spec) (lim := lim)
      (fun j => j.elim0) (by rw [h0, Nat.zero_mul]; rfl) (by rw [hWid0]; exact Nat.zero_le _) (fun j => j.elim0) (fun j => j.elim0)
      (fun j => j.elim0) (fun j => j.elim0) hHi (fun j => j.elim0) hword
    exact ⟨l2etTiles x hp plan _ _ [] (fun _ _ _ => 0) (fun _ _ _ => 0) (l2etJunk hJ) spec,
      rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ => rfl,Or.inl ⟨h0,rfl⟩,hLay,hPure,hLeft,fun j => j.elim0⟩
  · obtain ⟨hCnt,hStart,hTgt,hInj⟩ := l2et_count_done hDg
    have hV := l2et_value hP hFit hGood hDg
    have hOk := l2et_ok_done hStart hTgt (fun j => (hV j).1) hHi
    have hk : 1 ≤ outer x hp := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
    obtain ⟨hLay,hPure,hLeft⟩ := l2et_layout_done (junk := l2etJunk hJ) (spec := spec) (lim := lim)
      hOk hCnt (by rw [hCnt]; exact Nat.le_mul_of_pos_left _ hk) hStart hTgt hInj
      (fun j => ⟨(hV j).2.1,(hV j).2.2⟩) hHi hDiv hword
    exact ⟨l2etTiles x hp plan _ _ D (l2etA x hp hn source plan hW D) (l2etB x hp hn source plan hW D)
      (l2etJunk hJ) spec,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ => rfl,Or.inr ⟨inst,hW,hDg,l2et_realize_done hDg hOk⟩,
      hLay,hPure,hLeft,l2et_words_done hOk⟩

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# The low tile construction

`frontierL2WE_tiles`, from the tile parts and the entry value bound.
-/

namespace APSPResearch
namespace Frontier

theorem frontierL2WE_tiles_done : stub_pi% @frontierL2WE_tiles.stmt :=
  frontierL2WE_tiles_of_value l2et_value_done

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 emit lists decode: arithmetic

* `l2wel_big`: `40000·(2n)² ≤ 2^w`.
* `l2wel_idx_lt`: `l2weIdx R C d a b < (RC)^d`; `l2wel_rel_idx_lt`: `rel d+i < span d` for
  `i < (RC)^d`.
* `l2wel_slot`: a slot of a good plan has `Q < slabWidth`, `c₁ < copies`, `c₂ < active c₁`.
* `l2wel_req_lt`: the request word is below `2·slab·S`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

theorem l2wel_big (x : OracleInst) (hn : 0 < x.n) :
    40000*(2*x.n)^2 ≤ 2^l2weWid (foldedScratchOracleTask.pars x) := by
  have hw : l2weWid (foldedScratchOracleTask.pars x) = l2weW*(Nat.log 2 x.n+2) := rfl
  have hW : 200 ≤ l2weW := by unfold l2weW; omega
  have h1 : x.n < 2^(Nat.log 2 x.n+1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have h2 : 2*x.n ≤ 2^(Nat.log 2 x.n+2) := by rw [pow_succ]; omega
  calc 40000*(2*x.n)^2 ≤ 2^16*(2^(Nat.log 2 x.n+2))^2 :=
        Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left h2 2)
    _ = 2^(2*Nat.log 2 x.n+20) := by rw [← pow_mul,← pow_add]; ring_nf
    _ ≤ 2^l2weWid (foldedScratchOracleTask.pars x) := by
        apply Nat.pow_le_pow_right (by norm_num)
        rw [hw]; nlinarith

theorem l2wel_idx_lt (R C d a b : ℕ) (hR : 0 < R) (hC : 0 < C) : l2weIdx R C d a b < (R*C)^d := by
  induction d with
  | zero => simp [l2weIdx]
  | succ d ih =>
    unfold l2weIdx at ih ⊢
    rw [Finset.sum_range_succ,pow_succ]
    have h1 : a/R^d%R < R := Nat.mod_lt _ hR
    have h2 : b/C^d%C < C := Nat.mod_lt _ hC
    have h3 : (a/R^d%R)*C+b/C^d%C+1 ≤ R*C := by
      have := Nat.mul_le_mul_right C (Nat.succ_le_of_lt h1)
      rw [Nat.succ_mul] at this; omega
    have h4 : ((a/R^d%R)*C+b/C^d%C)*(R*C)^d+(R*C)^d ≤ (R*C)^d*(R*C) := by
      have := Nat.mul_le_mul_right ((R*C)^d) h3
      rw [Nat.add_mul,one_mul,mul_comm (R*C)] at this; exact this
    omega

theorem l2wel_rel_idx_lt (d i : ℕ) (hi : i < (l2wAction.rows*l2wAction.cols)^d) :
    l2weRel d+i < l2weSpan d := by
  obtain ⟨-,-,-,-,-,-,h7⟩ := l2et_arena_chain 0 d
  have h := selectorTraceAddress_mem (l2wAction.rows*l2wAction.cols) l2wAction.rank d
    (l2weArena 0 d).outputWork ⟨i,hi⟩
  unfold selectorTraceAddress at h
  unfold l2weRel l2weSpan
  have e1 : (l2weArena 0 d).rows*(l2weArena 0 d).cols = l2wAction.rows*l2wAction.cols := rfl
  have e2 : (l2weArena 0 d).rank = l2wAction.rank := rfl
  have e3 : (l2weArena 0 d).depth = d := rfl
  rw [e1,e2,e3] at h7
  simp only at h
  omega

section Slot

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
  {plan : Plan x hp} [NeZero (outer x hp)] {hW : l2Win x hp ≤ outer x hp}

theorem l2wel_slot {D : List (L2WJob (mid x hp) (outer x hp))}
    (hD : L2WPlanGood x hp hn source plan hW D) (j : ℕ) (hj : j < D.length) (a : ℕ)
    (ha : a < D[j].rows.length) (b : ℕ) (hb : b < D[j].cols.length) :
    ((D[j].cols[b].1*(x.n*x.n)+D[j].rows[a])*runs x hp+D[j].grp.run) < slabWidth x hp ∧
      D[j].cols[b].2.1 < l2Copies x hp plan ∧
      D[j].cols[b].2.2 < l2Active x hp plan D[j].cols[b].2.1 := by
  obtain ⟨ρ,s,h1,-,-,h4⟩ := hD.2.1 ⟨⟨j,hj⟩,(⟨a,ha⟩,⟨b,hb⟩)⟩
  simp only [Fin.getElem_fin] at h1 h4
  obtain ⟨hJ,hA⟩ := ρ.2
  have e1 : ρ.1.1 = ((D[j].cols[b].1*(x.n*x.n)+D[j].rows[a])*runs x hp+D[j].grp.run)*
      l2Copies x hp plan+D[j].cols[b].2.1 := by rw [h1]; rfl
  have e2 : D[j].cols[b].2.1 = ρ.1.1%l2Copies x hp plan := by rw [h4]; rfl
  have e3 : D[j].cols[b].2.2 = ρ.1.2.2 := by rw [h4]; rfl
  have hJ' : ρ.1.1 < slabWidth x hp*l2Copies x hp plan := hJ
  have hc : 0 < l2Copies x hp plan := by
    rcases Nat.eq_zero_or_pos (l2Copies x hp plan) with h|h
    · rw [h] at hJ'; simp at hJ'
    · exact h
  have hc1 : D[j].cols[b].2.1 < l2Copies x hp plan := by rw [e2]; exact Nat.mod_lt _ hc
  refine ⟨?_,hc1,?_⟩
  · by_contra hQ
    rw [not_lt] at hQ
    have : slabWidth x hp*l2Copies x hp plan ≤
        ((D[j].cols[b].1*(x.n*x.n)+D[j].rows[a])*runs x hp+D[j].grp.run)*l2Copies x hp plan :=
      Nat.mul_le_mul_right _ hQ
    omega
  · rw [e3,e2,← l2we_active_mod]; exact hA

end Slot

theorem l2wel_req_lt (Q S slab pre act c2 side : ℕ) (hQ : Q < slab) (hc2 : c2 < act) (hs : side ≤ 1)
    (hS : pre+act ≤ S) : 2*(Q*S+pre)+side*act+c2 < 2*slab*S := by
  have h1 : (Q+1)*S ≤ slab*S := Nat.mul_le_mul_right _ hQ
  have h2 : side*act ≤ act := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs with h|h <;> simp [h]
  nlinarith

theorem l2wel_pre_act (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (plan : Plan x hp) {c : ℕ}
    (hc : c < l2Copies x hp plan) :
    l2wePre x hp plan c+l2Active x hp plan c ≤ l2weS1 x hp plan := by
  unfold l2wePre l2weS1
  rw [← Finset.sum_range_succ]
  exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr hc)

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 emit lists decode: the word bounds of the walk

`l2wel_words`: from `hi+200 ≤ 2^(w-1)`, the divisors below `2^(w-1)` and the slot facts, the
fields `bits`, `wGeo`, `wTop`, `wOff`, `wQ`, `wReq` of `L2welWF`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

theorem l2wel_log_bits {w d : ℕ} (hw : 2 ≤ w) (h : l2weDiv d < 2^(w-1)) :
    Nat.log 2 (l2weDiv d)+2 ≤ w := by
  have hpos := l2weDiv_pos d
  have := Nat.log_lt_of_lt_pow (by omega) h
  omega

set_option maxHeartbeats 4000000 in
theorem l2wel_words {lim : Limits} {Mm kk : ℕ} (c : L2welCfg Mm kk) (E : L2welData)
    (hw2 : 2 ≤ c.w)
    (hHi : c.P0+(c.D.map (l2weBlk c.w)).sum+200 ≤ 2^(c.w-1))
    (hDiv : ∀ j < c.t, l2weDiv (c.depF j) < 2^(c.w-1))
    (hword : ((4*(2^c.w)^2+4*2^c.w+16 : ℕ) : ℤ) ≤ lim.word)
    (hslabW : (c.slab : ℤ) ≤ lim.word)
    (hRC : ∀ j < c.t, c.nrF j ≤ l2wAction.rows^(c.depF j) ∧ c.ncF j ≤ l2wAction.cols^(c.depF j))
    (hslot : ∀ j < c.t, ∀ a < c.nrF j, ∀ b < c.ncF j, (c.jcfg c.w E j).Q a b < c.slab ∧
      E.c1 j b < c.copies ∧ E.c2 j b < E.act (E.c1 j b))
    (hside : ∀ j < c.t, E.side j ≤ 1)
    (hpa : ∀ q < c.copies, E.pre q+E.act q ≤ c.S) :
    (∀ j < c.t, Nat.log 2 (l2weDiv (c.depF j))+2 ≤ c.w) ∧
    (∀ j < c.t, ((c.w+2*l2weDiv (c.depF j)+2*l2weSpan (c.depF j)+4 : ℕ) : ℤ) ≤ lim.word) ∧
    ((c.P0+(c.D.map (l2weBlk c.w)).sum : ℕ) : ℤ) ≤ lim.word ∧
    (∀ j < c.t, ∀ a < c.nrF j, ∀ b < c.ncF j, ((c.jcfg c.w E j).offV a b : ℤ) ≤ lim.word) ∧
    (∀ j < c.t, ∀ a < c.nrF j, ∀ b < c.ncF j, ((c.jcfg c.w E j).Q a b : ℤ) ≤ lim.word) ∧
    (∀ j < c.t, ∀ a < c.nrF j, ∀ b < c.ncF j, ((c.jcfg c.w E j).reqV a b : ℤ) ≤ lim.word) := by
  have hp1 : 2^(c.w-1) ≤ 2^c.w := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hsq : 2^c.w ≤ (2^c.w)^2 := Nat.le_self_pow (by norm_num) _
  have hwlt : c.w < 2^c.w := Nat.lt_two_pow_self
  have W {z : ℕ} (h : z ≤ 4*(2^c.w)^2+4*2^c.w+16) : (z : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast h) hword
  have hP0w : c.width ≤ c.P0 := by unfold L2welCfg.P0 L2welCfg.base; omega
  obtain ⟨hR,hC,hO⟩ := l2we_RC
  refine ⟨fun j hj => l2wel_log_bits hw2 (hDiv j hj),fun j hj => ?_,W (by omega),
    fun j hj a ha b hb => ?_,fun j hj a ha b hb => ?_,fun j hj a ha b hb => ?_⟩
  · have := c.acc_le c.w j hj
    have := hDiv j hj
    exact W (by omega)
  · -- the offset word
    have hacc := c.acc_le c.w j hj
    obtain ⟨hr,hc⟩ := hRC j hj
    have hidx := l2we_idx_eq l2weRw l2weCl (c.depF j) a b (by omega) (by omega)
      (lt_of_lt_of_le ha hr) (lt_of_lt_of_le hb hc)
    have hlt := l2wel_idx_lt l2weRw l2weCl (c.depF j) a b (by omega) (by omega)
    have hin := l2wel_rel_idx_lt (c.depF j) _ hlt
    have e : (c.jcfg c.w E j).offV a b = c.stF c.w j+(l2weRel (c.depF j)+
        l2weIdx l2weRw l2weCl (c.depF j) a b) := by
      unfold L2wejCfg.offV; rw [hidx]; show c.obF c.w j+_+_ = _; unfold L2welCfg.obF; ring
    rw [e]
    unfold L2welCfg.stF at ⊢
    exact W (by omega)
  · obtain ⟨hq,-,-⟩ := hslot j hj a ha b hb
    exact le_trans (by exact_mod_cast hq.le) hslabW
  · obtain ⟨hq,h1,h2⟩ := hslot j hj a ha b hb
    have hlt := l2wel_req_lt _ c.S c.slab _ _ _ _ hq h2 (hside j hj) (hpa _ h1)
    have hwd : c.width = 2*c.slab*c.S := rfl
    have : (c.jcfg c.w E j).reqV a b < c.width := by
      rw [hwd]; exact hlt
    exact W (by omega)

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 emit lists decode: the shared core

`l2wel_decodeCore`: from the placed panels (`L2welPanelsAt`), `fr+64·2^w ≤ space` and the word,
the configuration `c` (with `c.width = l2Packed`), the data `E`, the prelude and walk facts, the
identities, the sizes, and the group starts (for the header stage).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- The configuration of the stage. -/
def l2welCfgOf (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (plan : Plan x hp)
    (D : List (L2WJob (mid x hp) (outer x hp))) (r fr pr lay src tab stop hdr lengths : ℕ) :
    L2welCfg (mid x hp) (outer x hp) where
  r := r
  fr := fr
  pr := pr
  lay := lay
  src := src
  w := l2weWid (foldedScratchOracleTask.pars x)
  tab := tab
  stop := stop
  hdr := hdr
  lengths := lengths
  copies := l2Copies x hp plan
  n := x.n
  runs := runs x hp
  slab := slabWidth x hp
  S := l2weS1 x hp plan
  D := D

/-- The data of the stage. -/
def l2welDataOf (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (plan : Plan x hp)
    (D : List (L2WJob (mid x hp) (outer x hp))) (rp cp gp : ℕ → ℕ) : L2welData where
  rp := rp
  cp := cp
  gp := gp
  rowv := fun j a => ((D.map (·.rows)).getD j []).getD a 0
  c0 := fun j b => (((D.map (·.cols)).getD j []).getD b (0,0,0)).1
  c1 := fun j b => (((D.map (·.cols)).getD j []).getD b (0,0,0)).2.1
  c2 := fun j b => (((D.map (·.cols)).getD j []).getD b (0,0,0)).2.2
  run := fun j => (D.map (·.grp.run)).getD j 0
  side := fun j => (D.map fun J => if J.grp.side then 1 else 0).getD j 0
  pre := l2wePre x hp plan
  act := l2Active x hp plan

theorem l2wel_spanAt {live : Set ℤ} {a : ℕ} {L : ℤ} (h : oracleLightDenseSpan live a L) (i : ℕ)
    (hi : (i : ℤ) < L) : ((a+i : ℕ) : ℤ) ∈ live := by
  have := h i (by positivity) hi; push_cast; exact this

theorem l2wel_getD_map' {α β : Type*} (D : List α) (f : α → β) (d : β) {j : ℕ} (hj : j < D.length) :
    (D.map f).getD j d = f D[j] := by
  simp [List.getD_eq_getElem?_getD,hj]

theorem l2wel_getD' {α : Type*} (l : List α) (d : α) {j : ℕ} (hj : j < l.length) :
    l.getD j d = l[j] := by
  simp [List.getD_eq_getElem?_getD,hj]

theorem l2wel_size_arith {copies t sigma width P0 n2 W2 Wh : ℕ} (hA1 : 11*t+2*sigma+width ≤ P0)
    (hA2 : P0+200 ≤ Wh) (hpw : Wh*2 = W2) (hc : copies ≤ n2) (hbig : 40000*n2 ≤ W2) :
    copies+40*t+2*sigma+200 ≤ 64*W2 := by omega

theorem l2wel_sp_arith {P0 fr copies t n nn n2 K M S1 width W2 Wh space sigma : ℕ}
    (hA1 : 11*t+2*sigma+width ≤ P0) (hS : S1 ≤ width) (hA2 : P0+200 ≤ Wh) (hpw : Wh*2 = W2)
    (hc : copies ≤ n2) (hbig : 40000*n2 ≤ W2) (hnn : nn ≤ n2) (hn4 : 4*n ≤ n2) (hM : M ≤ 2*n)
    (hK : K ≤ 11*M) (hn : 0 < n) (hcell : fr+64*W2 ≤ space) :
    P0+(fr+copies+5+4*t)+nn+2*n+(2*K+1)+10107*M+1000*K+20000+S1 ≤ space := by omega

set_option maxHeartbeats 32000000 in
theorem l2wel_decodeCore {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {gh : L2Ghost} {mem : ℕ → ℤ} {live : Set ℤ}
    {r fr pr bt lt src r₀ : ℕ} {D : List (L2WJob (mid x hp) (outer x hp))}
    {aPtr bPtr reqPtr offPtr : ℕ → ℕ}
    (hP : L2welPanelsAt ps lim x hp hn source plan gh mem live r fr pr bt lt src r₀ D aPtr bPtr reqPtr
      offPtr)
    (hcell : fr+64*2^l2weWid (foldedScratchOracleTask.pars x) ≤ lim.space)
    (hword : ((4*(2^l2weWid (foldedScratchOracleTask.pars x))^2+
      4*2^l2weWid (foldedScratchOracleTask.pars x)+16 : ℕ) : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) :
    ∃ (c : L2welCfg (mid x hp) (outer x hp)) (E : L2welData) (s p lo K : ℕ),
      c.r = r ∧ c.fr = fr ∧ c.pr = pr ∧ c.lay = gh.lay ∧ c.src = src ∧ c.D = D ∧
      c.w = l2weWid (foldedScratchOracleTask.pars x) ∧ c.copies = l2Copies x hp plan ∧
      c.width = l2Packed x hp plan ∧ K ≤ 11*mid x hp+1 ∧
      L2welIn lim c ⟨frame [0,(r : ℤ),(fr : ℤ)],mem⟩ live E.act s p lo K ∧ L2welWF lim c E mem live ∧
      (∀ q ≤ c.copies, E.pre q = ∑ i ∈ Finset.range q, E.act i) ∧
      ((r+2 : ℕ) : ℤ) ∈ live ∧ ((r+4 : ℕ) : ℤ) ∈ live ∧ ((r+5 : ℕ) : ℤ) ∈ live ∧
      c.copies+40*c.t+2*c.sigma+200 ≤ 64*2^l2weWid (foldedScratchOracleTask.pars x) ∧
      L2welIds x hp plan c E D ∧
      (∀ j < c.t, mem (E.gp j+8) = (((c.D.map fun J => J.grp.start).getD j 0 : ℕ) : ℤ) ∧
        ((E.gp j+8 : ℕ) : ℤ) ∈ live ∧ E.gp j+9 ≤ c.fr ∧
        (c.D.map fun J => J.grp.start).getD j 0 < outer x hp) := by
  obtain ⟨hLaid,hlr,hseg,hspan,hrf,hr0,hKept,hAlloc,-,-,hAAt⟩ := hP
  obtain ⟨hSI,hCtx,hCtxL,hStopLay,hLayL,hdr,ragged,lengths,h1,h2,h9,h10,hs1,hs2,hs3,hrag,-,hL⟩ :=
    hLaid
  obtain ⟨hI,-,hGood,hfree⟩ := hSI
  dsimp only [L2BLayout] at hL
  obtain ⟨-,-,-,-,-,a6,a7,-,a9,a10,a11,a12,-,-⟩ := hL
  obtain ⟨hlpr,hpr0,hPlan,-,-⟩ := hKept
  obtain ⟨tab,hpseg,hpspan,hprtab,htabr,htabL,hjobs⟩ := hPlan
  choose rpF cpF gpF hJ using hjobs
  obtain ⟨-,hsrc0,hsrcr,hsrcL,-⟩ := hAlloc
  obtain ⟨-,hs1',hsn,hp1⟩ := hI.pre
  have hP1 : 1 < x.p := hI.guard.1.2
  have hFit4 : (x.s*x.p)^4 ≤ x.n := hI.guard.2.2
  have hPO : L2WPlanOut x hp hn source plan D := by
    rcases hAAt with h0|⟨inst,hW,hG,-⟩
    · exact Or.inl h0
    · exact Or.inr ⟨inst,hW,hG⟩
  obtain ⟨hHi,hDiv⟩ := l2et_hi_done hP1 hFit4 hGood hPO
  obtain ⟨h3M,hW11,hMW,h4Mx,h2W,-,-,-⟩ := pcLayout_size x hp hn hs1' hI.guard.2
  obtain ⟨hKiff,hK11,hMK⟩ := pcCeil_facts (mid x hp) (pcW x hp) (pcW_eq x hp)
  have hbig := l2wel_big x hn
  set W := l2weWid (foldedScratchOracleTask.pars x) with hWdef
  have hW400 : 400 ≤ W := l2weWid_ge _
  -- the data
  set rp : ℕ → ℕ := fun j => if h : j < D.length then rpF ⟨j,h⟩ else 0 with hrp
  set cp : ℕ → ℕ := fun j => if h : j < D.length then cpF ⟨j,h⟩ else 0 with hcp
  set gp : ℕ → ℕ := fun j => if h : j < D.length then gpF ⟨j,h⟩ else 0 with hgp
  set c := l2welCfgOf x hp plan D r fr pr gh.lay src tab gh.stop hdr lengths with hc
  set E := l2welDataOf x hp plan D rp cp gp with hE
  have ct : c.t = D.length := rfl
  have hwd : c.width = l2Packed x hp plan := by
    rw [l2we_packed_eq]; show 2*slabWidth x hp*l2weS1 x hp plan = _; ring
  have hP0e : c.P0 = l2weBank (l2Packed x hp plan) D+outer x hp*l2Packed x hp plan := by
    show 128+2*(D.map l2weCnt).sum+c.width+11*D.length+outer x hp*c.width = _
    rw [hwd]; unfold l2weBank l2weBase l2weStage; ring
  have hHiE : c.P0+(c.D.map (l2weBlk c.w)).sum = l2weHi W (l2Packed x hp plan) D := by
    rw [hP0e]; rfl

  -- the job rows
  have JF : ∀ j (hj : j < D.length),
      Seg mem (tab+8*j) [(rp j : ℤ),(D[j].rows.length : ℤ),(cp j : ℤ),(D[j].cols.length : ℤ),
        (D[j].depth : ℤ),(gp j : ℤ),0,0] ∧
      (∀ a (ha : a < D[j].rows.length), mem (rp j+a) = D[j].rows[a]) ∧
      (∀ b (hb : b < D[j].cols.length), Seg mem (cp j+3*b)
        [(D[j].cols[b].1 : ℤ),(D[j].cols[b].2.1 : ℤ),(D[j].cols[b].2.2 : ℤ)]) ∧
      Seg mem (gp j) (l2wGroupWords D[j].grp) ∧
      rp j+D[j].rows.length ≤ r₀ ∧ cp j+3*D[j].cols.length ≤ r₀ ∧ gp j+10 ≤ r₀ ∧
      oracleLightDenseSpan live (rp j) D[j].rows.length ∧
      oracleLightDenseSpan live (cp j) (3*D[j].cols.length) ∧ oracleLightDenseSpan live (gp j) 10 := by
    intro j hj
    have e1 : rp j = rpF ⟨j,hj⟩ := dif_pos hj
    have e2 : cp j = cpF ⟨j,hj⟩ := dif_pos hj
    have e3 : gp j = gpF ⟨j,hj⟩ := dif_pos hj
    obtain ⟨q1,q2,q3,q4,q5,q6,q7,q8,q9,q10⟩ := hJ ⟨j,hj⟩
    simp only [Fin.getElem_fin] at q1 q2 q3 q4 q5 q6 q7 q8 q9 q10
    rw [e1,e2,e3]
    exact ⟨q1,fun a ha => q2 ⟨a,ha⟩,fun b hb => q3 ⟨b,hb⟩,q4,q5,q6,q7,q8,q9,q10⟩
  -- the good plan
  have GD : ∀ j (hj : j < D.length),
      (∀ a (ha : a < D[j].rows.length) b (hb : b < D[j].cols.length),
        ((D[j].cols[b].1*(x.n*x.n)+D[j].rows[a])*runs x hp+D[j].grp.run) < slabWidth x hp ∧
        D[j].cols[b].2.1 < l2Copies x hp plan ∧
        D[j].cols[b].2.2 < l2Active x hp plan D[j].cols[b].2.1) ∧
      0 < D[j].rows.length ∧ D[j].rows.length ≤ l2wAction.rows^D[j].depth ∧
      0 < D[j].cols.length ∧ D[j].cols.length ≤ l2wAction.cols^D[j].depth ∧
      D[j].grp.start < outer x hp := by
    rcases hAAt with ⟨-,hD0⟩|⟨inst,hW,hDg,-⟩
    · intro j hj; subst hD0; simp at hj
    · intro j hj
      obtain ⟨-,g2,-,-,g5⟩ := (hDg.2.2.1 ⟨j,hj⟩)
      obtain ⟨-,hst,-,-⟩ := l2et_count_done hDg
      have := hDg.2.2.1 ⟨j,hj⟩
      simp only [Fin.getElem_fin] at this
      obtain ⟨-,g2,g3,g4,g5⟩ := this
      have hs := hst ⟨j,hj⟩
      simp only [Fin.getElem_fin] at hs
      exact ⟨fun a ha b hb => l2wel_slot hDg j hj a ha b hb,g2,g3,g4,g5,hs⟩

  -- the context, the record, the header
  have ctxv : ∀ i (hi : i < 14), mem (gh.stop+i) = (passContext x hp gh.fr₀ gh.stop)[i]'(by
      simpa [passContext,slabArgVals,foldedScratchOracleTask] using hi) := fun i hi => hCtx i _
  have e0 : mem gh.stop = x.n := by
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using ctxv 0 (by norm_num)
  have e5 : mem (gh.stop+5) = x.s := by
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using ctxv 5 (by norm_num)
  have e6 : mem (gh.stop+6) = x.p := by
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using ctxv 6 (by norm_num)
  have e9 : mem (gh.stop+9) = ((loBase x gh.fr₀ : ℕ) : ℤ) := by
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using ctxv 9 (by norm_num)
  have e10 : mem (gh.stop+10) = ((loBase x gh.fr₀+slabWidth x hp : ℕ) : ℤ) := by
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using ctxv 10 (by norm_num)
  have lctx (i : ℕ) (hi : i < 14) : ((gh.stop+i : ℕ) : ℤ) ∈ live := l2wel_spanAt hCtxL i (by omega)
  have llay (i : ℕ) (hi : i < 11) : ((gh.lay+i : ℕ) : ℤ) ∈ live := l2wel_spanAt hLayL i (by omega)
  have lrec (i : ℕ) (hi : i < 8) : ((r+i : ℕ) : ℤ) ∈ live := l2wel_spanAt hspan i (by omega)
  have lpr (i : ℕ) (hi : i < 5) : ((pr+i : ℕ) : ℤ) ∈ live := l2wel_spanAt hpspan i (by omega)
  have lhdr (i : ℕ) (hi : i < 7) : ((hdr+i : ℕ) : ℤ) ∈ live := l2wel_spanAt a7 i (by omega)
  have hh1 : mem (hdr+1) = (l2Copies x hp plan : ℤ) := by
    simpa [oracleLightLowWorkspaceHeader] using a6 1 (by simp [oracleLightLowWorkspaceHeader])
  have hlen1 : 1 ≤ x.len := by
    have h1' : 1 ≤ (x.n+x.s-1)/x.s := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have h2' : 1 ≤ x.n*x.n := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    change 1 ≤ (x.n+x.s-1)/x.s*(x.n*x.n)
    exact Nat.mul_pos h1' h2'
  have hslab1 : 1 ≤ slabWidth x hp := by
    change 1 ≤ x.len*runs x hp
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by simp [runs]))
  have hjobs : l2Copies x hp plan ≤ l2Jobs x hp plan := by
    change _ ≤ slabWidth x hp*l2Copies x hp plan
    exact Nat.le_mul_of_pos_left _ hslab1
  have llen (i : ℕ) (hi : i < l2Jobs x hp plan) : ((lengths+i : ℕ) : ℤ) ∈ live :=
    l2wel_spanAt a9 i (by exact_mod_cast hi)
  have ltab (i : ℕ) (hi : i < 8*D.length) : ((tab+i : ℕ) : ℤ) ∈ live :=
    l2wel_spanAt htabL i (by exact_mod_cast hi)

  -- sizes
  have hpaS : ∀ q < l2Copies x hp plan, l2wePre x hp plan q+l2Active x hp plan q ≤ l2weS1 x hp plan :=
    fun q hq => l2wel_pre_act x hp plan hq
  have hwdE : c.width = 2*slabWidth x hp*l2weS1 x hp plan := rfl
  have hSw : l2weS1 x hp plan ≤ c.width := by rw [hwdE]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hcopies : l2Copies x hp plan ≤ (2*x.n)^2 := by
    have hcps := l2wc_copies_eq (x := x) (hp := hp) (plan := plan)
    have hE4 : l2wcPre (2*mid x hp) (selectorLowFullFoldCutoff (mid x hp)) ≤ 4^mid x hp :=
      l2wj_channelCount_le (mid x hp)
    have hT : plan.shiftsL.length*plan.shiftsR.length ≤ 4^mid x hp :=
      calc _ ≤ 2^mid x hp*2^mid x hp := Nat.mul_le_mul hGood.1 hGood.2.1
        _ = 4^mid x hp := by rw [← mul_pow]; norm_num
    rw [hcps]
    calc _ ≤ 4^mid x hp*4^mid x hp := Nat.mul_le_mul hE4 hT
      _ ≤ (2*x.n)*(2*x.n) := Nat.mul_le_mul h4Mx h4Mx
      _ = (2*x.n)^2 := by ring
  have hMn : mid x hp ≤ 2*x.n := (Nat.lt_pow_self (by norm_num : 1 < 4)).le.trans h4Mx
  have hpw : 2^(W-1)*2 = 2^W := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  have hHi' : c.P0+(c.D.map (l2weBlk c.w)).sum+200 ≤ 2^(W-1) := by
    rw [hHiE]; have := l2we_hi_ge W (l2Packed x hp plan) D; omega
  have hA1 : 11*c.t+2*c.sigma+c.width ≤ c.P0 := by
    have : 128+2*c.sigma+c.width+11*c.t+outer x hp*c.width = c.P0 := rfl
    omega
  have hA2 : c.P0+200 ≤ 2^(W-1) := by omega
  have hn2 : x.n*x.n ≤ (2*x.n)^2 := by rw [show (2*x.n)^2 = 4*(x.n*x.n) by ring]; omega
  have hn4 : 4*x.n ≤ (2*x.n)^2 := by rw [show (2*x.n)^2 = 4*(x.n*x.n) by ring]; have := Nat.le_mul_self x.n; omega
  have hcc : c.copies = l2Copies x hp plan := rfl
  have hsize : c.copies+40*c.t+2*c.sigma+200 ≤ 64*2^W :=
    l2wel_size_arith hA1 hA2 hpw (hcc ▸ hcopies) hbig
  have hspIn : c.P0+c.L+c.n*c.n+2*c.n+c.runs+10107*mid x hp+1000*pcW x hp+20000+
      (∑ i ∈ Finset.range c.copies, l2Active x hp plan i) ≤ lim.space := by
    have hLe : c.L = fr+l2Copies x hp plan+5+4*c.t := c.L_eq
    have hS1 : (∑ i ∈ Finset.range c.copies, l2Active x hp plan i) = l2weS1 x hp plan := rfl
    have hruns : c.runs = 2*pcW x hp+1 := rfl
    have hcn : c.n = x.n := rfl
    rw [hS1,hruns,hcn,hLe]
    exact l2wel_sp_arith hA1 hSw hA2 hpw hcopies hbig hn2 hn4 hMn hW11 hn hcell

  -- the data facts
  have enr : ∀ j (hj : j < D.length), c.nrF j = D[j].rows.length := fun j hj => l2wel_nr_eq D hj
  have enc : ∀ j (hj : j < D.length), c.ncF j = D[j].cols.length := fun j hj => l2wel_nc_eq D hj
  have edep : ∀ j (hj : j < D.length), c.depF j = D[j].depth := fun j hj => (c.dep_eq j hj).symm
  have erow : ∀ j (hj : j < D.length) a (ha : a < D[j].rows.length), E.rowv j a = D[j].rows[a] := by
    intro j hj a ha
    simp only [hE,l2welDataOf]
    rw [l2wel_getD_map' _ _ _ hj,l2wel_getD' _ _ ha]
  have ecol : ∀ j (hj : j < D.length) b (hb : b < D[j].cols.length),
      (E.c0 j b,E.c1 j b,E.c2 j b) = D[j].cols[b] := by
    intro j hj b hb
    simp only [hE,l2welDataOf]
    rw [l2wel_getD_map' _ _ _ hj,l2wel_getD' _ _ hb]
  have erun : ∀ j (hj : j < D.length), E.run j = D[j].grp.run := by
    intro j hj; simp only [hE,l2welDataOf]; rw [l2wel_getD_map' _ _ _ hj]
  have eside : ∀ j (hj : j < D.length), E.side j = if D[j].grp.side then 1 else 0 := by
    intro j hj; simp only [hE,l2welDataOf]; rw [l2wel_getD_map' _ _ _ hj]
  have estart : ∀ j (hj : j < D.length), (c.D.map fun J => J.grp.start).getD j 0 = D[j].grp.start :=
    fun j hj => l2wel_getD_map' _ _ _ hj
  have eE : E.rp = rp ∧ E.cp = cp ∧ E.gp = gp ∧ E.pre = l2wePre x hp plan ∧
      E.act = l2Active x hp plan := ⟨rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨eRp,eCp,eGp,ePre,eAct⟩ := eE
  -- the slot facts in the walk's terms
  have hslotW : ∀ j < c.t, ∀ a < c.nrF j, ∀ b < c.ncF j, (c.jcfg c.w E j).Q a b < c.slab ∧
      E.c1 j b < c.copies ∧ E.c2 j b < E.act (E.c1 j b) := by
    intro j hj a ha b hb
    rw [enr j hj] at ha; rw [enc j hj] at hb
    obtain ⟨q1,q2,q3⟩ := (GD j hj).1 a ha b hb
    have ec := ecol j hj b hb
    simp only [Prod.ext_iff] at ec
    obtain ⟨c0e,c1e,c2e⟩ := ec
    refine ⟨?_,?_,?_⟩
    · show (E.c0 j b*(x.n*x.n)+E.rowv j a)*runs x hp+E.run j < slabWidth x hp
      rw [c0e,erow j hj a ha,erun j hj]; exact q1
    · rw [c1e]; exact q2
    · rw [c1e,c2e,eAct]; exact q3
  have hsideW : ∀ j < c.t, E.side j ≤ 1 := by
    intro j hj; rw [eside j hj]; split_ifs <;> omega
  have hpaW : ∀ q < c.copies, E.pre q+E.act q ≤ c.S := fun q hq => by
    rw [ePre,eAct]; exact hpaS q hq
  have hRCW : ∀ j < c.t, c.nrF j ≤ l2wAction.rows^(c.depF j) ∧ c.ncF j ≤ l2wAction.cols^(c.depF j) := by
    intro j hj
    obtain ⟨-,-,g3,-,g5,-⟩ := GD j hj
    rw [enr j hj,enc j hj,edep j hj]; exact ⟨g3,g5⟩
  have hDivW : ∀ j < c.t, l2weDiv (c.depF j) < 2^(c.w-1) := by
    intro j hj; rw [edep j hj]; exact hDiv ⟨j,hj⟩
  have hfreeE : freeBase x hp gh.fr₀ = loBase x gh.fr₀+2*slabWidth x hp+Nat.size x.s+8 := rfl
  have hslabW : (c.slab : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (show slabWidth x hp ≤ lim.space by omega)) hsw
  obtain ⟨wBits,wGeo,wTop,wOff,wQ,wReq⟩ := l2wel_words (lim := lim) c E (by show 2 ≤ W; omega) hHi' hDivW
    hword hslabW hRCW hslotW hsideW hpaW
  have hO : ((l2weO : ℕ) : ℤ) ≤ lim.word := by
    obtain ⟨-,-,-,-,-,-,-,hrc⟩ := l2wAction_spec
    have hact := l2eh_act.1
    have hA : l2weAct ≤ W := by
      have e1 : W = l2weW*(Nat.log 2 x.n+2) := rfl
      have e2 : l2weW = 200+64*l2weAct := rfl
      rw [e1,e2]; exact Nat.le_trans (by omega : l2weAct ≤ 200+64*l2weAct) (Nat.le_mul_of_pos_right _ (by omega))
    have h2 : 2^l2weAct ≤ 2^W := Nat.pow_le_pow_right (by norm_num) hA
    have h3 : l2weO ≤ l2wAction.rank := hrc.2
    have h4 : 2^W ≤ (2^W)^2 := Nat.le_self_pow (by norm_num) _
    exact le_trans (by exact_mod_cast (show l2weO ≤ 4*(2^W)^2+4*2^W+16 by omega)) hword
  have hpcW : pcW x hp = mid x hp+outer x hp := rfl
  have hcL : c.L = fr+l2Copies x hp plan+5+4*D.length := c.L_eq
  refine ⟨c,E,x.s,x.p,loBase x gh.fr₀,pcW x hp,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hwd,by omega,?_,?_,
    fun q _ => rfl,lrec 2 (by norm_num),lrec 4 (by norm_num),lrec 5 (by norm_num),hsize,?_,?_⟩
  · -- the prelude facts
    refine ⟨by show frame [0,(r : ℤ),(fr : ℤ)] 1 = (r : ℤ); simp [frame],
      by show frame [0,(r : ℤ),(fr : ℤ)] 2 = (fr : ℤ); simp [frame],
      by show mem (r+1) = (pr : ℤ); simpa using hseg 1 (by simp),
      by show mem (r+3) = (gh.lay : ℤ); simpa using hseg 3 (by simp),
      by show mem (r+6) = (src : ℤ); simpa using hseg 6 (by simp),
      by show mem (r+7) = (W : ℤ); simpa using hseg 7 (by simp),
      by show mem (pr+1) = (tab : ℤ); simpa using hpseg 1 (by simp),
      by show mem (pr+2) = (D.length : ℤ); simpa using hpseg 2 (by simp),
      h1,h9,h10,hh1,e0,e5,e6,e9,e10,fun i hi => a10 i (by omega),?_,
      lrec 1 (by norm_num),lrec 3 (by norm_num),lrec 6 (by norm_num),lrec 7 (by norm_num),
      lpr 1 (by norm_num),lpr 2 (by norm_num),llay 1 (by norm_num),llay 9 (by norm_num),
      llay 10 (by norm_num),lhdr 1 (by norm_num),
      by show ((gh.stop : ℕ) : ℤ) ∈ live; simpa using lctx 0 (by norm_num),
      lctx 5 (by norm_num),lctx 6 (by norm_num),lctx 9 (by norm_num),lctx 10 (by norm_num),
      fun i hi => llen i (by omega),?_,hrf,by show pr+3 ≤ fr; omega,by show gh.lay+11 ≤ fr; omega,
      by show hdr+2 ≤ fr; omega,by show gh.stop+11 ≤ fr; omega,
      by show lengths+l2Copies x hp plan ≤ fr; omega,by show tab+8*D.length ≤ fr; omega,rfl,
      rfl,h4Mx,hKiff,hMK,by omega,rfl,hspIn,by show loBase x gh.fr₀+slabWidth x hp ≤ lim.space; omega,
      by show 2*slabWidth x hp ≤ lim.space; omega,
      fun z hz => le_trans (by exact_mod_cast hz) hsw⟩
    · intro j hj
      have sg := (JF j hj).1
      refine ⟨?_,?_⟩
      · show mem (tab+8*j+1) = ((l2welNr D j : ℕ) : ℤ)
        rw [l2wel_nr_eq D hj]; simpa using sg 1 (by simp)
      · show mem (tab+8*j+3) = ((l2welNc D j : ℕ) : ℤ)
        rw [l2wel_nc_eq D hj]; simpa using sg 3 (by simp)
    · intro j hj
      refine ⟨?_,?_⟩
      · have := ltab (8*j+1) (by omega); rwa [← Nat.add_assoc] at this
      · have := ltab (8*j+3) (by omega); rwa [← Nat.add_assoc] at this
  · -- the walk facts
    refine ⟨fun j hj => ?_,fun j hj q hq => ?_,by show tab+8*D.length ≤ fr; omega,fun j hj => ?_,
      fun j hj => ?_,by show src+4*D.length ≤ fr; omega,fun j hj a ha => ?_,fun j hj b hb => ?_,
      fun j hj b hb => ?_,fun q hq => ⟨a10 q (by omega),llen q (by omega)⟩,
      by show lengths+l2Copies x hp plan ≤ fr; omega,fun j hj => ?_,
      by show 1 ≤ 2*(mid x hp+outer x hp)+1; omega,hsw,hO,wBits,wGeo,wTop,wOff,wQ,wReq,by omega⟩
    · obtain ⟨sg,-⟩ := JF j hj
      refine ⟨by show mem (tab+8*j) = ((rp j : ℕ) : ℤ); simpa using sg 0 (by simp),?_,
        by show mem (tab+8*j+2) = ((cp j : ℕ) : ℤ); simpa using sg 2 (by simp),?_,?_,
        by show mem (tab+8*j+5) = ((gp j : ℕ) : ℤ); simpa using sg 5 (by simp)⟩
      · rw [enr j hj]; show mem (tab+8*j+1) = _; simpa using sg 1 (by simp)
      · rw [enc j hj]; show mem (tab+8*j+3) = _; simpa using sg 3 (by simp)
      · rw [edep j hj]; show mem (tab+8*j+4) = _; simpa using sg 4 (by simp)
    · have := ltab (8*j+q) (by omega); rwa [← Nat.add_assoc] at this
    · obtain ⟨-,-,-,sg4,-,-,g10,-,-,sp4⟩ := JF j hj
      refine ⟨?_,?_,l2wel_spanAt sp4 4 (by norm_num),l2wel_spanAt sp4 5 (by norm_num),by show gp j+6 ≤ fr; omega⟩
      · show mem (gp j+4) = _; rw [erun j hj]
        simpa [l2wGroupWords] using sg4 4 (by simp [l2wGroupWords])
      · show mem (gp j+5) = _; rw [eside j hj]
        cases hs : D[j].grp.side <;> simpa [l2wGroupWords,hs] using sg4 5 (by simp [l2wGroupWords])
    · refine ⟨l2wel_spanAt hsrcL (4*j) (by push_cast; omega),?_⟩
      have := l2wel_spanAt hsrcL (4*j+1) (by push_cast; omega); rwa [← Nat.add_assoc] at this
    · rw [enr j hj] at ha
      obtain ⟨-,sr,-,-,g5,-,-,sp1,-,-⟩ := JF j hj
      exact ⟨by rw [erow j hj a ha]; exact sr a ha,l2wel_spanAt sp1 a (by exact_mod_cast ha),
        by show rp j+a < fr; omega⟩
    · rw [enc j hj] at hb
      obtain ⟨-,-,sc,-,-,g6,-,-,sp2,-⟩ := JF j hj
      have ec := ecol j hj b hb
      simp only [Prod.ext_iff] at ec
      obtain ⟨c0e,c1e,c2e⟩ := ec
      have sg := sc b hb
      refine ⟨?_,?_,?_,l2wel_spanAt sp2 (3*b) (by push_cast; omega),?_,?_,
        by show cp j+3*b+2 < fr; omega⟩
      · show mem (cp j+3*b) = _; rw [c0e]; simpa using sg 0 (by simp)
      · show mem (cp j+3*b+1) = _; rw [c1e]; simpa using sg 1 (by simp)
      · show mem (cp j+3*b+2) = _; rw [c2e]; simpa using sg 2 (by simp)
      · have := l2wel_spanAt sp2 (3*b+1) (by push_cast; omega); rwa [← Nat.add_assoc] at this
      · have := l2wel_spanAt sp2 (3*b+2) (by push_cast; omega); rwa [← Nat.add_assoc] at this
    · rw [enc j hj] at hb
      obtain ⟨gs,g1,-,-,-,-⟩ := GD j hj
      have ec := ecol j hj b hb
      simp only [Prod.ext_iff] at ec
      rw [ec.2.1]; exact (gs 0 g1 b hb).2.1
    · obtain ⟨-,g1,-,g3,-,-⟩ := GD j hj
      rw [enr j hj,enc j hj]; exact ⟨g1,g3⟩
  · -- the identities
    exact l2wel_ids c E rfl rfl hP0e rfl rfl rfl rfl rfl (fun q => rfl) (fun q => rfl)
      (fun j hj a ha => erow j hj a ha) (fun j hj b hb => ecol j hj b hb) erun eside
      (fun j hj b hb => ((GD j hj).1 0 (GD j hj).2.1 b hb).2.1) (fun j hj => (GD j hj).2.2.1)
      (fun j hj => (GD j hj).2.2.2.2.1)
  · -- the group starts
    intro j hj
    obtain ⟨-,-,-,sg4,-,-,g10,-,-,sp4⟩ := JF j hj
    rw [estart j hj]
    exact ⟨by show mem (gp j+8) = _; simpa [l2wGroupWords] using sg4 8 (by simp [l2wGroupWords]),
      l2wel_spanAt sp4 8 (by norm_num),by show gp j+9 ≤ fr; omega,(GD j hj).2.2.2.2.2⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 emit lists and header decodes

`l2wel_decode_done` and `l2weh_decode_done`, both from `l2wel_decodeCore`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

theorem l2wel_decode_done : stub_pi% @l2wel_decode.stmt := by
  intro ps lim x _ hp hn source plan gh mem live r fr pr bt lt src r₀ d D aPtr bPtr reqPtr offPtr hP hOk
  obtain ⟨c,E,s,p,lo,K,cr,cfr,cpr,clay,csrc,cD,cw,ccop,-,hK,I,F,hpre,l2,l4,l5,hsize,hid,-⟩ :=
    l2wel_decodeCore hP (by exact hOk.cells) (by exact hOk.word) hOk.space
  refine ⟨c,E,s,p,lo,K,cr,cfr,cpr,clay,csrc,cD,cw,ccop,hK,I,F,hpre,l2,l4,l5,?_,hid⟩
  have hL := c.L_eq
  show c.L+2*c.sigma+8 ≤ fr+64*2^l2weWid (foldedScratchOracleTask.pars x)
  omega

theorem l2weh_decode_done : stub_pi% @l2weh_decode.stmt := by
  intro ps lim x _ hp hn source plan gh mem live r fr pr bt lt src r₀ d D aPtr bPtr reqPtr offPtr hP hOk
  have hcell : fr+64*2^l2weWid (foldedScratchOracleTask.pars x) ≤ lim.space := by
    have : fr+2048*2^l2weWid (foldedScratchOracleTask.pars x) ≤ lim.space := hOk.cells
    omega
  obtain ⟨c,E,s,p,lo,K,cr,cfr,cpr,clay,csrc,cD,cw,ccop,cwd,hK,I,F,-,-,-,-,hsize,-,hst⟩ :=
    l2wel_decodeCore hP.1 hcell (by exact hOk.word) hOk.space
  refine ⟨c,E,s,p,lo,K,cr,cfr,cpr,clay,csrc,cD,cw,ccop,cwd,hK,I,F,⟨fun j hj => hst j hj⟩,?_⟩
  have hL := c.L_eq
  show c.src2+l2wehS*c.t+109+10+l2wehS*c.t ≤ fr+2048*2^l2weWid (foldedScratchOracleTask.pars x)
  have hs2 : c.src2 = c.fr+c.copies+5 := rfl
  have h20 : l2wehS = 20 := rfl
  rw [hs2,h20]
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
# L2 writer, emit header: the stage

`frontierL2WE_header_final`: `frontierL2WE_header_of2` with the tiles, the decode, the clock and
the need.
-/

namespace APSPResearch
namespace Frontier

theorem frontierL2WE_header_final : stub_pi% @frontierL2WE_header.stmt :=
  frontierL2WE_header_of2 frontierL2WE_tiles_done l2weh_decode_done l2wel_clockFits_done
    l2welNeed_poly_done

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit lists: the stage

`frontierL2WE_lists_final`: `frontierL2WE_lists_of` with the body, the decode, the post, the clock
and the need.
-/

namespace APSPResearch
namespace Frontier

theorem frontierL2WE_lists_final : stub_pi% @frontierL2WE_lists.stmt :=
  frontierL2WE_lists_of l2welBody_iends_done l2wel_decode_done l2wel_post_done l2wel_clockFits_done
    l2welNeed_poly_done

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-! # L2 writer, math part `cover` (2/2): `L2WOut ⇒ L2Cover` (`frontierL2W_cover_done`)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open scoped Matrix Polynomial

noncomputable section

section Value

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
  {plan : Plan x hp}

theorem l2wm_inner_pos : 1 < l2wAction.inner := by
  obtain ⟨t,ht0,-,hin,-⟩ := l2wAction_spec
  rw [hin]
  exact Nat.one_lt_pow ht0.ne' (by norm_num)

theorem l2wm_lab [NeZero (outer x hp)] (hW : l2Win x hp ≤ outer x hp)
    {D : List (L2WJob (mid x hp) (outer x hp))} (hPG : L2WPlanGood x hp hn source plan hW D)
    (jj : Fin D.length) (a1 : Fin D[jj].rows.length) (ρ : L2Req x hp plan)
    (s : Fin (outer x hp)) (hg : D[jj].grp = l2wGroupOf x hp hn source plan hW ρ s)
    (hrow : D[jj].rows[a1] = ρ.pair) :
    l2wLabelsOf x hp hn source plan D[jj].grp D[jj].rows[a1] (D[jj].cols.headD (0,0,0)) =
      l2Labels x hp hn source plan ρ := by
  obtain ⟨-,hNJ,hShape,-⟩ := hPG
  have hc0 := (hShape jj).2.2.2.1
  obtain ⟨ρ0,s0,h01,h02,h03,-⟩ := hNJ ⟨jj,a1,⟨0,hc0⟩⟩
  have hd : l2wDec x hp plan D[jj].grp D[jj].rows[a1] (D[jj].cols.headD (0,0,0)) = some ρ0 :=
    l2wm_dec_eq _ _ _ ρ0 (by rw [l2wm_headD _ _ hc0]; exact h01)
  unfold l2wLabelsOf
  rw [hd, Option.elim_some]
  exact l2wm_labels_eq ρ0 ρ (h03.symm.trans hrow) (congrArg L2WGroup.side (h02.symm.trans hg))

theorem l2wm_raw [NeZero (outer x hp)] (hW : l2Win x hp ≤ outer x hp)
    {D : List (L2WJob (mid x hp) (outer x hp))} (hPG : L2WPlanGood x hp hn source plan hW D)
    (jj : Fin D.length) (b1 : Fin D[jj].cols.length) (ρ : L2Req x hp plan)
    (s : Fin (outer x hp)) (hg : D[jj].grp = l2wGroupOf x hp hn source plan hW ρ s)
    (hcol : D[jj].cols[b1] = ρ.col) :
    l2wCompOf x hp hn source plan hW D[jj].grp (D[jj].rows.headD 0) D[jj].cols[b1] =
      l2Comp x hp hn source plan hW ρ (l2wStart x hp D[jj].grp) := by
  obtain ⟨-,hNJ,hShape,-⟩ := hPG
  have hr0 := (hShape jj).2.1
  obtain ⟨ρ1,s1,h11,h12,-,h14⟩ := hNJ ⟨jj,⟨0,hr0⟩,b1⟩
  have hd : l2wDec x hp plan D[jj].grp (D[jj].rows.headD 0) D[jj].cols[b1] = some ρ1 :=
    l2wm_dec_eq _ _ _ ρ1 (by rw [l2wm_headD _ _ hr0]; exact h11)
  have e1 := h12.symm.trans hg
  have hgeom : l2wGeom x hp hn source plan ρ1 = l2wGeom x hp hn source plan ρ := by
    show ((l2wGroupOf x hp hn source plan hW ρ1 s1).bandL,(l2wGroupOf x hp hn source plan hW ρ1 s1).bandR,
        (l2wGroupOf x hp hn source plan hW ρ1 s1).blockL,(l2wGroupOf x hp hn source plan hW ρ1 s1).blockR) =
      ((l2wGroupOf x hp hn source plan hW ρ s).bandL,(l2wGroupOf x hp hn source plan hW ρ s).bandR,
        (l2wGroupOf x hp hn source plan hW ρ s).blockL,(l2wGroupOf x hp hn source plan hW ρ s).blockR)
    rw [e1]
  unfold l2wCompOf
  rw [hd, Option.elim_some]
  exact l2wm_comp_eq hW ρ1 ρ _ (h14.symm.trans hcol) hgeom (Fin.ext (congrArg L2WGroup.run e1))
    (congrArg L2WGroup.side e1)

set_option maxHeartbeats 1600000 in
/-- A realized entry `(a, b)` of job `jj` serving `(ρ, s)` has value `l2Piece ρ s`. -/
theorem l2wm_value [NeZero (outer x hp)] (hW : l2Win x hp ≤ outer x hp)
    {D : List (L2WJob (mid x hp) (outer x hp))} (hPG : L2WPlanGood x hp hn source plan hW D)
    {T : H2QTiles} (hR : L2WRealizes x hp hn source plan hW D T) (jj : Fin D.length)
    (a1 : Fin D[jj].rows.length) (b1 : Fin D[jj].cols.length) (ρ : L2Req x hp plan)
    (s : Fin (outer x hp)) (hg : D[jj].grp = l2wGroupOf x hp hn source plan hW ρ s)
    (hrow : D[jj].rows[a1] = ρ.pair) (hcol : D[jj].cols[b1] = ρ.col)
    (ht : a1.val*D[jj].cols.length+b1.val < (T.jobs jj).b.count) :
    ((T.jobs jj).A*(T.jobs jj).B) ((T.jobs jj).rows (a1.val*D[jj].cols.length+b1.val))
      ((T.jobs jj).cols (a1.val*D[jj].cols.length+b1.val)) = l2Piece x hp hn source plan hW ρ s := by
  have hPG' := hPG
  obtain ⟨-,hNJ,hShape,-⟩ := hPG'
  obtain ⟨-,hJ⟩ := hR
  obtain ⟨-,hpr,hpi,hpc,-,hdep,-,hRC,hA,hB⟩ := hJ jj
  obtain ⟨hdepth,hr0,hrle,hc0,hcle⟩ := hShape jj
  have hRows : D[jj].rows.length ≤ (T.jobs jj).p.rows^(T.jobs jj).p.depth := by
    rw [hpr,hdep]; exact hrle
  have hCols : D[jj].cols.length ≤ (T.jobs jj).p.cols^(T.jobs jj).p.depth := by
    rw [hpc,hdep]; exact hcle
  have hInner : l2wInner x hp hW D[jj].grp ≤ (T.jobs jj).p.inner^(T.jobs jj).p.depth := by
    rw [hpi,hdep,hdepth]
    exact (Nat.le_pow_clog l2wm_inner_pos _).trans
      (Nat.pow_le_pow_right (by have := l2wm_inner_pos; omega) (le_max_right _ _))
  obtain ⟨hra,hcb,-⟩ := hRC a1 b1 a1.2 b1.2
  have hr : (T.jobs jj).rows (a1.val*D[jj].cols.length+b1.val) =
      finFunctionFinEquiv.symm (Fin.castLE hRows a1) := by
    apply finFunctionFinEquiv.injective; rw [Equiv.apply_symm_apply]; exact Fin.ext hra
  have hc : (T.jobs jj).cols (a1.val*D[jj].cols.length+b1.val) =
      finFunctionFinEquiv.symm (Fin.castLE hCols b1) := by
    apply finFunctionFinEquiv.injective; rw [Equiv.apply_symm_apply]; exact Fin.ext hcb
  have hLab := l2wm_lab hW hPG jj a1 ρ s hg hrow
  have hRaw := l2wm_raw hW hPG jj b1 ρ s hg hcol
  have hRd := l2wm_read_eq hW D[jj].grp ρ s hg _ _ hLab hRaw
  rw [← (T.jobs jj).value _ ht]
  rw [selectorLowGroupedPaddedTile_coeff (T.jobs jj) (l2wInside x hp hW D[jj].grp)
    (l2wCapOf x hp D[jj].grp.rem) (lowWindowMixedGroupKey (l2wInside x hp hW D[jj].grp) D[jj].grp.key)
    (l2wCoord x hp hW D[jj].grp)
    (fun a : Fin D[jj].rows.length => l2wLabelsOf x hp hn source plan D[jj].grp D[jj].rows[a]
      (D[jj].cols.headD (0,0,0)))
    (fun b : Fin D[jj].cols.length => l2wCompOf x hp hn source plan hW D[jj].grp (D[jj].rows.headD 0) D[jj].cols[b])
    (fun b : Fin D[jj].cols.length => D[jj].cols[b].2.2) hRows hInner hCols
    (l2wm_A_eq hW _ D[jj] hA) (l2wm_B_eq hW _ D[jj] hB) a1 b1 hRd.2 _ ht hr hc]
  have hdeg : D[jj].cols[b1].2.2 = ρ.1.2.2 := congrArg (fun c => c.2.2) hcol
  rw [hdeg]
  exact hRd.1

end Value

set_option maxHeartbeats 1600000 in
theorem frontierL2W_cover_done : stub_pi% @APSPResearch.Frontier.frontierL2W_cover.stmt := by
  intro x _ hp hn source plan pairC hP hGood T h
  classical
  rcases h with ⟨h0,hT0⟩ | ⟨hk,hW,D,hPG,hR⟩
  · -- `outer = 0`: no requests
    have hM : mid x hp = 0 := by
      by_contra hne
      have hpos : 0 < mid x hp := Nat.pos_of_ne_zero hne
      have hlt : mid x hp < ⌈(10107/1000 : ℝ)*((mid x hp : ℕ) : ℝ)⌉₊ := by
        apply Nat.lt_ceil.mpr
        have : (0 : ℝ) < (mid x hp : ℝ) := by exact_mod_cast hpos
        linarith
      have h0' : ⌈(10107/1000 : ℝ)*((mid x hp : ℕ) : ℝ)⌉₊-mid x hp = 0 := h0
      omega
    have hsp : x.s*x.p ≤ 1 := by
      by_contra hlt
      have := Nat.clog_pos (by norm_num : 1 < 4) (not_le.mp hlt)
      have h' : Nat.clog 4 (x.s*x.p) = 0 := hM
      omega
    have hs0 : x.s = 0 := by
      rcases Nat.eq_zero_or_pos x.s with h|h
      · exact h
      · exfalso
        have := Nat.mul_le_mul (show 1 ≤ x.s by omega) (show 2 ≤ x.p by omega)
        omega
    have hJ : l2Jobs x hp plan = 0 := by
      simp [l2Jobs,slabWidth,Light.Filter2.OracleInst.len,hs0]
    have hE : IsEmpty (L2Entry T.jobs T.total) := ⟨fun e => by have := e.1.2; omega⟩
    have hρ : IsEmpty (L2Req x hp plan) := ⟨fun ρ => by have := ρ.2.1; omega⟩
    exact ⟨fun e => (hE.false e).elim,fun e => (hE.false e).elim,fun ρ => (hρ.false ρ).elim⟩
  · have hPG' := hPG
    obtain ⟨hCover,hNJ,hShape,-⟩ := hPG'
    have hTot : T.total = D.length := hR.1
    have hcols : ∀ jj : Fin D.length, 0 < D[jj].cols.length := fun jj => (hShape jj).2.2.2.1
    let jf : Fin T.total → Fin D.length := fun t => ⟨t.val,by have := t.2; omega⟩
    have hcnt : ∀ t : Fin T.total, (T.jobs t).b.count = D[jf t].rows.length*D[jf t].cols.length :=
      fun t => ((hR.2 (jf t)).2.2.2.2.2.2.1)
    let slotOf : L2Entry T.jobs T.total → L2WSlot x hp D := fun e =>
      ⟨jf e.1,⟨e.2.val/D[jf e.1].cols.length,
        (Nat.div_lt_iff_lt_mul (hcols _)).2 (lt_of_lt_of_eq e.2.2 (hcnt e.1))⟩,
        ⟨e.2.val%D[jf e.1].cols.length,Nat.mod_lt _ (hcols _)⟩⟩
    have hbound : ∀ sl : L2WSlot x hp D,
        sl.2.1.val*D[sl.1].cols.length+sl.2.2.val < D[sl.1].rows.length*D[sl.1].cols.length := by
      intro sl
      have h1 := Nat.mul_le_mul_right D[sl.1].cols.length (Nat.succ_le_of_lt sl.2.1.2)
      rw [Nat.succ_mul] at h1
      have := sl.2.2.2
      omega
    let entOf : L2WSlot x hp D → L2Entry T.jobs T.total := fun sl =>
      ⟨⟨sl.1.val,by have := sl.1.2; omega⟩,⟨sl.2.1.val*D[sl.1].cols.length+sl.2.2.val,by
        rw [hcnt]; exact hbound sl⟩⟩
    have hslot_ent : ∀ sl, slotOf (entOf sl) = sl := by
      intro sl
      have hc := hcols sl.1
      have hb := sl.2.2.2
      refine Sigma.ext rfl (heq_of_eq (Prod.ext (Fin.ext ?_) (Fin.ext ?_)))
      · show (sl.2.1.val*D[sl.1].cols.length+sl.2.2.val)/D[sl.1].cols.length = sl.2.1.val
        rw [add_comm,Nat.add_mul_div_right _ _ hc,Nat.div_eq_of_lt hb,zero_add]
      · show (sl.2.1.val*D[sl.1].cols.length+sl.2.2.val)%D[sl.1].cols.length = sl.2.2.val
        rw [add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hb]
    have hent_slot : ∀ e, entOf (slotOf e) = e := by
      intro e
      refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
      show e.2.val/D[jf e.1].cols.length*D[jf e.1].cols.length+e.2.val%D[jf e.1].cols.length = e.2.val
      exact Nat.div_add_mod' _ _
    let req : L2Entry T.jobs T.total → L2Req x hp plan := fun e => (hNJ (slotOf e)).choose
    let sOf : L2Entry T.jobs T.total → Fin (outer x hp) := fun e => (hNJ (slotOf e)).choose_spec.choose
    have hspec : ∀ e sl, slotOf e = sl → ((req e).1 = l2wReqOf x hp plan D[sl.1].grp
          D[sl.1].rows[sl.2.1] D[sl.1].cols[sl.2.2] ∧
        D[sl.1].grp = l2wGroupOf x hp hn source plan hW (req e) (sOf e) ∧
        D[sl.1].rows[sl.2.1] = (req e).pair ∧ D[sl.1].cols[sl.2.2] = (req e).col) := by
      intro e sl h
      subst h
      exact (hNJ (slotOf e)).choose_spec.choose_spec
    refine ⟨req,?_,?_⟩
    · intro e
      have h1 := (hspec e _ rfl).1
      have ha : e.2.val/D[jf e.1].cols.length < D[jf e.1].rows.length := (slotOf e).2.1.2
      have hb : e.2.val%D[jf e.1].cols.length < D[jf e.1].cols.length := (slotOf e).2.2.2
      have h3 := ((hR.2 (jf e.1)).2.2.2.2.2.2.2.1 _ _ ha hb).2.2
      rw [Nat.div_add_mod'] at h3
      rw [h1]
      exact h3
    · intro ρ
      rw [frontierL2D_split_done hn source hGood hW ρ]
      let eOf : Fin (outer x hp) → L2WSlot x hp D := fun s => (hCover ρ s).exists.choose
      have heOf : ∀ s, D[(eOf s).1].grp = l2wGroupOf x hp hn source plan hW ρ s ∧
          D[(eOf s).1].rows[(eOf s).2.1] = ρ.pair ∧ D[(eOf s).1].cols[(eOf s).2.2] = ρ.col :=
        fun s => (hCover ρ s).exists.choose_spec
      have hreqE : ∀ s, req (entOf (eOf s)) = ρ := by
        intro s
        obtain ⟨h1,-⟩ := hspec (entOf (eOf s)) (eOf s) (hslot_ent _)
        apply Subtype.ext
        rw [h1,(heOf s).1,(heOf s).2.1,(heOf s).2.2]
        exact l2wm_reqOf_self hW ρ s
      have huniq : ∀ e, req e = ρ → eOf (sOf e) = slotOf e := by
        intro e he
        obtain ⟨-,h2,h3,h4⟩ := hspec e _ rfl
        rw [he] at h2 h3 h4
        exact (hCover ρ (sOf e)).unique (heOf (sOf e)) ⟨h2,h3,h4⟩
      refine Finset.sum_nbij' sOf (fun s => entOf (eOf s)) ?_ ?_ ?_ ?_ ?_
      · intro e _; exact Finset.mem_univ _
      · intro s _; exact Finset.mem_filter.2 ⟨Finset.mem_univ _,hreqE s⟩
      · intro e he
        have he' := (Finset.mem_filter.1 he).2
        show entOf (eOf (sOf e)) = e
        rw [huniq e he',hent_slot]
      · intro s _
        show sOf (entOf (eOf s)) = s
        have h := (hspec (entOf (eOf s)) (eOf s) (hslot_ent _)).2.1
        rw [(heOf s).1,hreqE s] at h
        exact Fin.ext (congrArg L2WGroup.start h).symm
      · intro e he
        have he' := (Finset.mem_filter.1 he).2
        obtain ⟨-,hg,hrow,hcol⟩ := hspec e _ rfl
        rw [he'] at hg hrow hcol
        have hidx : (slotOf e).2.1.val*D[(slotOf e).1].cols.length+(slotOf e).2.2.val = e.2.val :=
          Nat.div_add_mod' _ _
        have hv := l2wm_value hW hPG hR (slotOf e).1 (slotOf e).2.1 (slotOf e).2.2 ρ (sOf e) hg hrow hcol
          (by rw [hidx]; exact e.2.2)
        rw [hidx] at hv
        exact hv

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch.Frontier


end APSPResearch.Frontier


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill`: the scan `scan(M, k, st, pw, out)` (code and loop invariants)

One loop over `t < L = M+k`, position `pos = L-1-t` (descending). Registers `0 M, 1 k, 2 st, 3 pw,
4 out, 5 t, 6 L, 7 card, 8 mask, 9 rN, 10 rO, 11 nb, 12 j, 13 pos, 14 dN, 15 dO, 16 pw[pos],
17 pw[j]`. The post step zeroes `nb` unless `card = M`, and stores the five words.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def h2q3k1fScanPre : List Sm :=
  [.set 6 (v 0 +' v 1), .set 7 (k 0), .set 8 (k 0), .set 9 (k 0), .set 10 (k 0), .set 11 (k 0),
   .set 12 (k 0)]

def h2q3k1fScanBody : List Sm :=
  [.set 13 ((v 6 -' v 5) -' k 1), .ld 14 (v 2 +' v 13), .ld 15 ((v 2 +' v 6) +' v 13),
   .ld 16 (v 3 +' v 13), .cset (.lt (k 1) (v 14)) 7 (v 7 +' k 1),
   .cset (.lt (k 1) (v 14)) 8 (v 8 +' v 16), .cset (.eq (v 14) (k 3)) 9 (v 9 +' k 1),
   .cset (.eq (v 15) (k 2)) 10 (v 10 +' k 1), .ld 17 (v 3 +' v 12),
   .cset (.eq (v 14) (k 1)) 11 (v 11 +' v 17), .cset (.lt (v 14) (k 2)) 12 (v 12 +' k 1)]

def h2q3k1fScanPost : List Sm :=
  [.cset (.lt (v 7) (v 0)) 11 (k 0), .cset (.lt (v 0) (v 7)) 11 (k 0), .st (v 4) (v 7),
   .st (v 4 +' k 1) (v 8), .st (v 4 +' k 2) (v 9), .st (v 4 +' k 3) (v 10), .st (v 4 +' k 4) (v 11)]

def h2q3k1fScan : Stmt :=
  smStmt h2q3k1fScanPre ;; (Stmt.for 5 (v 6) (smStmt h2q3k1fScanBody) ;; smStmt h2q3k1fScanPost)

/-- The `(j, nb)` pair of the scan after `t` steps (`dN p` is the normal digit at `p`). -/
def h2q3k1fJNb (L : ℕ) (dN : ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | t+1 => if dN (L-t-1) < 2 then ((h2q3k1fJNb L dN t).1+1,
      if dN (L-t-1) = 1 then (h2q3k1fJNb L dN t).2 + 2^(h2q3k1fJNb L dN t).1 else (h2q3k1fJNb L dN t).2)
    else h2q3k1fJNb L dN t

/-- The counters `(card, mask, rare N, rare O)` of the scan after `t` steps. -/
def h2q3k1fCnts (L : ℕ) (dN dO pwv : ℕ → ℕ) : ℕ → ℕ × ℕ × ℕ × ℕ
  | 0 => (0, 0, 0, 0)
  | t+1 =>
    ((h2q3k1fCnts L dN dO pwv t).1 + (if 1 < dN (L-t-1) then 1 else 0),
     (h2q3k1fCnts L dN dO pwv t).2.1 + (if 1 < dN (L-t-1) then pwv (L-t-1) else 0),
     (h2q3k1fCnts L dN dO pwv t).2.2.1 + (if dN (L-t-1) = 3 then 1 else 0),
     (h2q3k1fCnts L dN dO pwv t).2.2.2 + (if dO (L-t-1) = 2 then 1 else 0))

def h2q3k1fDig (μ : ℕ → ℤ) (a p : ℕ) : ℕ := (μ (a+p)).toNat

section

variable (E : SmEnv)

theorem h2q3k1fJNb_le (L : ℕ) (dN : ℕ → ℕ) (t : ℕ) : (h2q3k1fJNb L dN t).1 ≤ t := by
  induction t with
  | zero => simp [h2q3k1fJNb]
  | succ t ih =>
    simp only [h2q3k1fJNb]
    split_ifs <;> first | omega | (simp; omega) | simp | skip

theorem h2q3k1fScan_iter (M k st pw out : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hpw : ∀ p < M+k+1, (μ (pw+p)).toNat = 2^p) (hdN : ∀ p < M+k, (μ (st+p)).toNat < 4) :
    ∀ j ≤ M+k, (smIter E h2q3k1fScanBody 5 (smRun E h2q3k1fScanPre (m3init [M, k, st, pw, out] μ r0)) j).ρ 0 = M ∧
      (smIter E h2q3k1fScanBody 5 (smRun E h2q3k1fScanPre (m3init [M, k, st, pw, out] μ r0)) j).ρ 1 = k ∧
      (smIter E h2q3k1fScanBody 5 (smRun E h2q3k1fScanPre (m3init [M, k, st, pw, out] μ r0)) j).ρ 2 = st ∧
      (smIter E h2q3k1fScanBody 5 (smRun E h2q3k1fScanPre (m3init [M, k, st, pw, out] μ r0)) j).ρ 3 = pw ∧
      (smIter E h2q3k1fScanBody 5 (smRun E h2q3k1fScanPre (m3init [M, k, st, pw, out] μ r0)) j).ρ 4 = out ∧
      (smIter E h2q3k1fScanBody 5 (smRun E h2q3k1fScanPre (m3init [M, k, st, pw, out] μ r0)) j).ρ 5 = j ∧
      (smIter E h2q3k1fScanBody 5 (smRun E h2q3k1fScanPre (m3init [M, k, st, pw, out] μ r0)) j).ρ 6 = M+k ∧
      (smIter E h2q3k1fScanBody 5 (smRun E h2q3k1fScanPre (m3init [M, k, st, pw, out] μ r0)) j).ρ 7 =
        (h2q3k1fCnts (M+k) (h2q3k1fDig μ st) (h2q3k1fDig μ (st+(M+k))) (h2q3k1fDig μ pw) j).1 ∧
      (smIter E h2q3k1fScanBody 5 (smRun E h2q3k1fScanPre (m3init [M, k, st, pw, out] μ r0)) j).ρ 8 =
        (h2q3k1fCnts (M+k) (h2q3k1fDig μ st) (h2q3k1fDig μ (st+(M+k))) (h2q3k1fDig μ pw) j).2.1 ∧
      (smIter E h2q3k1fScanBody 5 (smRun E h2q3k1fScanPre (m3init [M, k, st, pw, out] μ r0)) j).ρ 9 =
        (h2q3k1fCnts (M+k) (h2q3k1fDig μ st) (h2q3k1fDig μ (st+(M+k))) (h2q3k1fDig μ pw) j).2.2.1 ∧
      (smIter E h2q3k1fScanBody 5 (smRun E h2q3k1fScanPre (m3init [M, k, st, pw, out] μ r0)) j).ρ 10 =
        (h2q3k1fCnts (M+k) (h2q3k1fDig μ st) (h2q3k1fDig μ (st+(M+k))) (h2q3k1fDig μ pw) j).2.2.2 ∧
      (smIter E h2q3k1fScanBody 5 (smRun E h2q3k1fScanPre (m3init [M, k, st, pw, out] μ r0)) j).ρ 11 =
        (h2q3k1fJNb (M+k) (h2q3k1fDig μ st) j).2 ∧
      (smIter E h2q3k1fScanBody 5 (smRun E h2q3k1fScanPre (m3init [M, k, st, pw, out] μ r0)) j).ρ 12 =
        (h2q3k1fJNb (M+k) (h2q3k1fDig μ st) j).1 ∧
      (smIter E h2q3k1fScanBody 5 (smRun E h2q3k1fScanPre (m3init [M, k, st, pw, out] μ r0)) j).μ = μ ∧
      (smIter E h2q3k1fScanBody 5 (smRun E h2q3k1fScanPre (m3init [M, k, st, pw, out] μ r0)) j).r = r0 := by
  intro j
  induction j with
  | zero =>
    intro _
    simp [smIter, smRun, m3init, Sm.step, slEv, Function.update_apply, h2q3k1fScanPre, h2q3k1fCnts,
      h2q3k1fJNb]
  | succ j ih =>
    intro hj
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hm, hr'⟩ := ih (by omega)
    simp only [smIter]
    generalize smIter E h2q3k1fScanBody 5 (smRun E h2q3k1fScanPre (m3init [M, k, st, pw, out] μ r0)) j = s at *
    have hpos : M + k - j - 1 < M + k := by omega
    have hjn := h2q3k1fJNb_le (M+k) (h2q3k1fDig μ st) j
    have hpj := hpw (h2q3k1fJNb (M+k) (h2q3k1fDig μ st) j).1 (by omega)
    have hcases : ∀ x : ℕ, x < 4 → x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := fun x hx => by omega
    rcases hcases (μ (st+(M+k-j-1))).toNat (hdN _ hpos) with hx | hx | hx | hx
    all_goals by_cases hy : (μ (st+(M+k)+(M+k-j-1))).toNat = 2
    all_goals simp only [smRun, h2q3k1fScanBody, Sm.step, slEv, Function.update_apply, h0, h1, h2, h3, h4,
      h5, h6, h7, h8, h9, h10, h11, h12, hm, hr', Cn.b, hx, hy, h2q3k1fCnts, h2q3k1fJNb,
      h2q3k1fDig, Nat.reduceEqDiff, ↓reduceIte, Nat.reduceLT, decide_true, decide_false, Int.toNat_natCast,
      Nat.not_lt_zero, Nat.lt_irrefl, hpj, ite_true, ite_false, Bool.false_eq_true, Nat.one_lt_ofNat]
    all_goals (try simp)

theorem h2q3k1fJNb_lt (L : ℕ) (dN : ℕ → ℕ) (t : ℕ) :
    (h2q3k1fJNb L dN t).2 < 2^(h2q3k1fJNb L dN t).1 := by
  induction t with
  | zero => simp [h2q3k1fJNb]
  | succ t ih =>
    simp only [h2q3k1fJNb]
    split_ifs <;> first | omega | (rw [pow_succ]; omega)

theorem h2q3k1fCnts_mask (L : ℕ) (dN dO pwv : ℕ → ℕ) (hp : ∀ p < L, pwv p = 2^p) (t : ℕ) (ht : t ≤ L) :
    (h2q3k1fCnts L dN dO pwv t).2.1 + 2^(L-t) ≤ 2^L := by
  induction t with
  | zero => simp [h2q3k1fCnts]
  | succ t ih =>
    have ih := ih (by omega)
    have e : 2^(L-t) = 2*2^(L-t-1) := by rw [← pow_succ']; congr 1; omega
    simp only [h2q3k1fCnts]
    rw [hp _ (by omega), show L-(t+1) = L-t-1 by omega]
    split_ifs <;> omega

theorem h2q3k1fCnts_le (L : ℕ) (dN dO pwv : ℕ → ℕ) (t : ℕ) :
    (h2q3k1fCnts L dN dO pwv t).1 ≤ t ∧ (h2q3k1fCnts L dN dO pwv t).2.2.1 ≤ t ∧
      (h2q3k1fCnts L dN dO pwv t).2.2.2 ≤ t := by
  induction t with
  | zero => simp [h2q3k1fCnts]
  | succ t ih =>
    simp only [h2q3k1fCnts]
    split_ifs <;> omega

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
# H2 / Q3, bank F1a, `fill`: the scan, side conditions, cost and `IMeets`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable (E : SmEnv) {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 1600000 in
theorem h2q3k1fScan_ok {B : ℕ} (M k st pw out : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hpw : ∀ p < M+k+1, (μ (pw+p)).toNat = 2^p) (hdN : ∀ p < M+k, (μ (st+p)).toNat < 4)
    (hz : ∀ i < 2*(M+k), 0 ≤ μ (st+i)) (hpz : ∀ p < M+k+1, 0 ≤ μ (pw+p))
    (hst : st+2*(M+k) ≤ lim.space) (hps : pw+(M+k+1) ≤ lim.space) (hsB : lim.space ≤ B)
    (hpowB : 2^(M+k+1) ≤ B) (h100 : 100 ≤ B)
    (hrs : ∀ i < 2*(M+k), ((st+i : ℕ) : ℤ) ∈ r0) (hrp : ∀ i < M+k+1, ((pw+i : ℕ) : ℤ) ∈ r0) :
    ∀ j < M+k, smOk E lim P d B h2q3k1fScanBody
      (smIter E h2q3k1fScanBody 5 (smRun E h2q3k1fScanPre (m3init [M, k, st, pw, out] μ r0)) j) := by
  intro j hj
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hm, hr'⟩ :=
    h2q3k1fScan_iter E M k st pw out μ r0 hpw hdN j hj.le
  generalize smIter E h2q3k1fScanBody 5 (smRun E h2q3k1fScanPre (m3init [M, k, st, pw, out] μ r0)) j = s at *
  have hmask := h2q3k1fCnts_mask (M+k) (h2q3k1fDig μ st) (h2q3k1fDig μ (st+(M+k))) (h2q3k1fDig μ pw)
    (fun p hp => hpw p (by omega)) j hj.le
  have hle := h2q3k1fCnts_le (M+k) (h2q3k1fDig μ st) (h2q3k1fDig μ (st+(M+k))) (h2q3k1fDig μ pw) j
  have hjn := h2q3k1fJNb_le (M+k) (h2q3k1fDig μ st) j
  have hjl := h2q3k1fJNb_lt (M+k) (h2q3k1fDig μ st) j
  have hpj := hpw (h2q3k1fJNb (M+k) (h2q3k1fDig μ st) j).1 (by omega)
  have hpp := hpw (M+k-j-1) (by omega)
  have hpos : M + k - j - 1 < M + k := by omega
  have hpow1 : 2^(M+k) ≤ B := le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hpowB
  have hpow2 : 2^(h2q3k1fJNb (M+k) (h2q3k1fDig μ st) j).1 * 2 ≤ 2^(M+k) := by
    rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpw2 : 2^(M+k-j-1) ≤ 2^(M+k-j) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hrN := hrs (M+k-j-1) (by omega)
  have hrO : ((st+(M+k)+(M+k-j-1) : ℕ) : ℤ) ∈ r0 := by
    have := hrs (M+k+(M+k-j-1)) (by omega); rwa [← Nat.add_assoc] at this
  have hzO : 0 ≤ μ (st+(M+k)+(M+k-j-1)) := by
    have := hz (M+k+(M+k-j-1)) (by omega); rwa [← Nat.add_assoc] at this
  have hzN : 0 ≤ μ (st+(M+k-j-1)) := by have := hz (M+k-j-1) (by omega); exact this
  have hcases : ∀ x : ℕ, x < 4 → x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := fun x hx => by omega
  rcases hcases (μ (st+(M+k-j-1))).toNat (hdN _ hpos) with hx | hx | hx | hx
  all_goals by_cases hy : (μ (st+(M+k)+(M+k-j-1))).toNat = 2
  all_goals simp only [smOk, h2q3k1fScanBody, Sm.ok, Sm.step, slRok, slEv, Function.update_apply, h0, h1, h2, h3,
    h4, h5, h6, h7, h8, h9, h10, h11, h12, hm, hr', Cn.b, Cn.ok, hx, hy, Nat.reduceEqDiff, ↓reduceIte,
    Nat.reduceLT, decide_true, decide_false, Int.toNat_natCast, Nat.not_lt_zero, Nat.lt_irrefl,
    ite_true, ite_false, Bool.false_eq_true, Nat.one_lt_ofNat, Nat.lt_irrefl, hpj, true_implies]
  all_goals and_intros
  all_goals try first | trivial | omega | (intro h; exact h.elim) | exact hrp _ (by omega) |
    exact hpz _ (by omega)
  all_goals try (intro _; and_intros <;> first | trivial | omega)

/-- The five scan values. -/
def h2q3k1fScanVals (μ : ℕ → ℤ) (M k st pw : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  let c := h2q3k1fCnts (M+k) (h2q3k1fDig μ st) (h2q3k1fDig μ (st+(M+k))) (h2q3k1fDig μ pw) (M+k)
  (c.1, c.2.1, c.2.2.1, c.2.2.2, if c.1 = M then (h2q3k1fJNb (M+k) (h2q3k1fDig μ st) (M+k)).2 else 0)

/-- The memory after the five stores. -/
def h2q3k1fScanMem (μ : ℕ → ℤ) (out : ℕ) (v : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ → ℤ :=
  Function.update (Function.update (Function.update (Function.update (Function.update μ out (v.1 : ℤ))
    (out+1) (v.2.1 : ℤ)) (out+2) (v.2.2.1 : ℤ)) (out+3) (v.2.2.2.1 : ℤ)) (out+4) (v.2.2.2.2 : ℤ)

theorem h2q3k1fScan_cost (M k st pw out : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) :
    m3cost E h2q3k1fScanPre h2q3k1fScanBody h2q3k1fScanPost 5 (v 6) (M+k)
      (m3init [M, k, st, pw, out] μ r0) = 84*(M+k)+57 := by
  unfold m3cost
  simp [smCost, Sm.cost, Expr.cost, h2q3k1fScanBody, h2q3k1fScanPre, h2q3k1fScanPost, Finset.sum_const,
    Cn.cost, Sm.step, slEv]
  omega

theorem h2q3k1fScan_imeets (E : SmEnv) {B p : ℕ} (hB : (B : ℤ) ≤ lim.word)
    (hp : P[p]? = some h2q3k1fScan) (M k st pw out : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hpw : ∀ p < M+k+1, (μ (pw+p)).toNat = 2^p) (hdN : ∀ p < M+k, (μ (st+p)).toNat < 4)
    (hz : ∀ i < 2*(M+k), 0 ≤ μ (st+i)) (hpz : ∀ p < M+k+1, 0 ≤ μ (pw+p))
    (hst : st+2*(M+k) ≤ lim.space) (hps : pw+(M+k+1) ≤ lim.space) (hos : out+5 ≤ lim.space)
    (hsB : lim.space ≤ B) (hpowB : 2^(M+k+1) ≤ B) (h100 : 100 ≤ B)
    (hrs : ∀ i < 2*(M+k), ((st+i : ℕ) : ℤ) ∈ r0) (hrp : ∀ i < M+k+1, ((pw+i : ℕ) : ℤ) ∈ r0) :
    IMeets lim P p d [(M : ℤ),(k : ℤ),(st : ℤ),(pw : ℤ),(out : ℤ)] μ r0 (84*(M+k)+57)
      fun ret μ' r' => μ' = h2q3k1fScanMem μ out (h2q3k1fScanVals μ M k st pw) ∧ r0 ⊆ r' ∧
        ∀ i < 5, ((out+i : ℕ) : ℤ) ∈ r' := by
  have hit := h2q3k1fScan_iter E M k st pw out μ r0 hpw hdN
  have hok := h2q3k1fScan_ok E (lim := lim) (P := P) (d := d) (B := B) M k st pw out μ r0 hpw hdN hz hpz hst hps
    hsB hpowB h100 hrs hrp
  have hLB : M+k ≤ B := le_trans (Nat.le_of_lt Nat.lt_two_pow_self |>.trans (Nat.pow_le_pow_right (by norm_num) (by omega))) hpowB
  refine (m3proc3_imeets (d := d) E hB h2q3k1fScanPre h2q3k1fScanPost h2q3k1fScanBody 5 (v 6)
    (M+k) [M, k, st, pw, out] μ r0 hp ?_ ?_ ?_ hok ?_ ?_).mono (by rw [h2q3k1fScan_cost]) ?_
  · simp [smOk, h2q3k1fScanPre, Sm.ok, slRok, Sm.step, slEv, m3init]
    omega
  · simp [h2q3k1fScanBody, Sm.dest]
  · intro j hj
    obtain ⟨-, -, -, -, -, -, h6, -⟩ := hit j hj
    simp only [slRok, slEv, h6]; exact ⟨trivial, trivial⟩
  · obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hm, hr'⟩ := hit (M+k) le_rfl
    generalize smIter E h2q3k1fScanBody 5 (smRun E h2q3k1fScanPre (m3init [M, k, st, pw, out] μ r0)) (M+k) = s at *
    have hle := h2q3k1fCnts_le (M+k) (h2q3k1fDig μ st) (h2q3k1fDig μ (st+(M+k))) (h2q3k1fDig μ pw) (M+k)
    have hmask := h2q3k1fCnts_mask (M+k) (h2q3k1fDig μ st) (h2q3k1fDig μ (st+(M+k))) (h2q3k1fDig μ pw)
      (fun p hp => hpw p (by omega)) (M+k) le_rfl
    have hpow1 : 2^(M+k) ≤ B := le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hpowB
    generalize (h2q3k1fCnts (M + k) (h2q3k1fDig μ st) (h2q3k1fDig μ (st + (M + k))) (h2q3k1fDig μ pw) (M + k)).1 = c at *
    rcases lt_trichotomy c M with hc | hc | hc
    · have hc2 : ¬ M < c := by omega
      simp [smOk, h2q3k1fScanPost, Sm.ok, Sm.step, slRok, slEv, Function.update_apply, h7, h8, h9, h10,
        h11, h4, h0, Cn.ok, Cn.b, hc, hc2]
      omega
    · subst hc
      simp [smOk, h2q3k1fScanPost, Sm.ok, Sm.step, slRok, slEv, Function.update_apply, h7, h8, h9, h10,
        h11, h4, h0, Cn.ok, Cn.b]
      omega
    · have hc2 : ¬ c < M := by omega
      simp [smOk, h2q3k1fScanPost, Sm.ok, Sm.step, slRok, slEv, Function.update_apply, h7, h8, h9, h10,
        h11, h4, h0, Cn.ok, Cn.b, hc, hc2]
      omega
  · exact le_trans (by exact_mod_cast hLB) hB
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨h0, h1', h2', h3', h4, h5, h6, h7, h8, h9, h10, h11, h12, hm, hr'⟩ := hit (M+k) le_rfl
    simp only [m3fin] at h2 h3 ⊢
    generalize smIter E h2q3k1fScanBody 5 (smRun E h2q3k1fScanPre (m3init [M, k, st, pw, out] μ r0)) (M+k) = s at *
    simp only [h2q3k1fScanVals, h2q3k1fScanMem]
    generalize (h2q3k1fCnts (M + k) (h2q3k1fDig μ st) (h2q3k1fDig μ (st + (M + k))) (h2q3k1fDig μ pw) (M + k)).1 = c at *
    refine ⟨?_, ?_, ?_⟩
    · rcases lt_trichotomy c M with hc | hc | hc
      · have hc2 : ¬ M < c := by omega
        rw [h2]; simp [smRun, h2q3k1fScanPost, Sm.step, slEv, Function.update_apply, h7, h8, h9, h10, h11, h4,
          h0, hm, Cn.b, hc, hc2, hc.ne]
      · subst hc
        rw [h2]; simp [smRun, h2q3k1fScanPost, Sm.step, slEv, Function.update_apply, h7, h8, h9, h10, h11, h4,
          h0, hm, Cn.b]
      · have hc2 : ¬ c < M := by omega
        rw [h2]; simp [smRun, h2q3k1fScanPost, Sm.step, slEv, Function.update_apply, h7, h8, h9, h10, h11, h4,
          h0, hm, Cn.b, hc, hc2, hc.ne']
    all_goals
      have hr3 : (smRun E h2q3k1fScanPost s).r = insert ((out+4 : ℕ) : ℤ) (insert ((out+3 : ℕ) : ℤ)
          (insert ((out+2 : ℕ) : ℤ) (insert ((out+1 : ℕ) : ℤ) (insert (out : ℤ) r0)))) := by
        by_cases hh : s.ρ 7 < s.ρ 0 <;>
        simp [hh, smRun, h2q3k1fScanPost, Sm.step, slEv, Function.update_apply, h4, hr', Cn.b, apply_ite (fun f : ℕ → ℕ => f 4), apply_ite (fun f : ℕ → ℕ => f 0), apply_ite (fun f : ℕ → ℕ => f 7)]
      rw [hr3] at h3
    · intro z hz
      exact h3 (by simp [hz])
    · intro i hi
      apply h3
      interval_cases i <;> simp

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
# H2 / Q3, bank F1a, `fill`: the scan counters and the outer-site bits (math only)

`h2q3k1fJNb` is the fold of the descending scan; `h2q3k1f_jnb_eq` identifies its second component
with the sum over the list of outer positions (`retainedIndices` of the complement).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- One scan step. -/
def h2q3k1fStep {α : Type} (o : α → Prop) [DecidablePred o] (bit : α → ℕ) (s : ℕ × ℕ) (p : α) : ℕ × ℕ :=
  if o p then (s.1+1, s.2 + bit p * 2^s.1) else s

theorem h2q3k1f_foldl {α : Type} (o : α → Prop) [DecidablePred o] (bit : α → ℕ) (l : List α) :
    ∀ c n0 : ℕ, l.foldl (h2q3k1fStep o bit) (c, n0) =
      (c + (l.filter (fun p => decide (o p))).length,
       n0 + ∑ i ∈ Finset.range (l.filter (fun p => decide (o p))).length,
         ((l.filter (fun p => decide (o p))).map bit).getD i 0 * 2^(c+i)) := by
  induction l with
  | nil => intro c n0; simp
  | cons p l ih =>
    intro c n0
    by_cases h : o p
    · simp only [List.foldl_cons, h2q3k1fStep, h, ite_true, List.filter_cons, decide_true, List.length_cons,
        List.map_cons]
      rw [ih, Finset.sum_range_succ']
      simp only [Prod.mk.injEq, List.getD_cons_succ, List.getD_cons_zero]
      constructor
      · omega
      · rw [show c + 1 = c + 1 from rfl]
        have : ∀ i, 2^(c+(i+1)) = 2^(c+1+i) := fun i => by congr 1; omega
        simp only [this, Nat.add_zero, pow_zero, mul_one]
        ring_nf
    · simp [List.foldl_cons, h2q3k1fStep, h, List.filter_cons, ih]

/-- The scan order: positions `L-1, …, 0`. -/
def h2q3k1fRev (L : ℕ) : List (Fin L) := (List.finRange L).reverse

theorem h2q3k1fRev_get (L t : ℕ) (ht : t < L) :
    (h2q3k1fRev L)[t]? = some ⟨L-t-1, by omega⟩ := by
  unfold h2q3k1fRev
  rw [List.getElem?_reverse (by simpa using ht)]
  simp
  rw [List.getElem?_eq_getElem (by simp; omega)]
  simp only [List.getElem_finRange, Option.some.injEq]
  exact Fin.ext (by simp; omega)

theorem h2q3k1f_jnb_eq (L : ℕ) (d : ℕ → ℕ) :
    ∀ t ≤ L, h2q3k1fJNb L d t = ((h2q3k1fRev L).take t).foldl
      (h2q3k1fStep (fun p : Fin L => d p.val < 2) (fun p => if d p.val = 1 then 1 else 0)) (0, 0) := by
  intro t
  induction t with
  | zero => intro _; simp [h2q3k1fJNb]
  | succ t ih =>
    intro ht
    have ih' := ih (by omega)
    rw [List.take_add_one, h2q3k1fRev_get L t (by omega)]
    simp only [Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih']
    simp only [h2q3k1fJNb, h2q3k1fStep]
    rw [ih']
    split_ifs <;> simp_all

theorem h2q3k1f_nbits (M k : ℕ) (N : Fin (M+k) → Fin 4) (d : ℕ → ℕ)
    (hd : ∀ p : Fin (M+k), d p.val = (N p).val)
    (hc : (alignedNormalPrivate N).card = M) :
    (h2q3k1fJNb (M+k) d (M+k)).2 = h2q3k1aBits (fun j : Fin k =>
      decide (N (binaryLocatorIndex M k ⟨alignedNormalPrivate N, hc⟩ (.inr j)) = 1)) := by
  classical
  have hlen : (retainedIndices (alignedNormalPrivate N)ᶜ).length = k := by
    rw [retainedIndices_length, Finset.card_compl]; simp [hc]
  have hret : retainedIndices (alignedNormalPrivate N)ᶜ =
      (h2q3k1fRev (M+k)).filter (fun p => decide (d p.val < 2)) := by
    unfold retainedIndices h2q3k1fRev
    rw [List.filter_reverse]
    congr 1
    refine List.filter_congr fun p _ => ?_
    simp only [Finset.mem_compl, alignedNormalPrivate, Finset.mem_filter, Finset.mem_univ, true_and, hd]
    have := (N p).isLt
    have h2 : (N p) = 2 ↔ (N p).val = 2 := by simp [Fin.ext_iff]
    have h3 : (N p) = 3 ↔ (N p).val = 3 := by simp [Fin.ext_iff]
    by_cases h : (N p).val < 2
    · simp [h, h2, h3]; omega
    · simp [h, h2, h3]; omega
  rw [h2q3k1f_jnb_eq (M+k) d (M+k) le_rfl, List.take_of_length_le (by simp [h2q3k1fRev]),
    h2q3k1f_foldl]
  simp only [zero_add]
  rw [← hret]
  simp only [hlen, h2q3k1aBits]
  rw [← Fin.sum_univ_eq_sum_range (fun i => ((((retainedIndices (alignedNormalPrivate N)ᶜ)).map
    (fun p : Fin (M+k) => if d p.val = 1 then 1 else 0)).getD i 0) * 2^i) k]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : j.val < (retainedIndices (alignedNormalPrivate N)ᶜ).length := by omega
  have e1 : binaryLocatorIndex M k ⟨alignedNormalPrivate N, hc⟩ (.inr j) =
      (retainedIndices (alignedNormalPrivate N)ᶜ).get ⟨j.val, hj⟩ := rfl
  simp only [e1]
  rw [List.getD_eq_getElem?_getD]
  simp only [List.getElem?_map, List.get_eq_getElem, List.getElem?_eq_getElem hj, Option.map_some,
    Option.getD_some, hd]
  by_cases h : (N (retainedIndices (alignedNormalPrivate N)ᶜ)[j.val]).val = 1
  · have h' : N (retainedIndices (alignedNormalPrivate N)ᶜ)[j.val] = 1 := Fin.ext h
    simp [h, h']
  · have h' : ¬ N (retainedIndices (alignedNormalPrivate N)ᶜ)[j.val] = 1 := fun hh => h (by simp [hh])
    simp [h, h']

theorem h2q3k1f_cnts_eq (L : ℕ) (dN dO pwv : ℕ → ℕ) (t : ℕ) :
    h2q3k1fCnts L dN dO pwv t =
      (∑ q ∈ Finset.range t, if 1 < dN (L-q-1) then 1 else 0,
       ∑ q ∈ Finset.range t, if 1 < dN (L-q-1) then pwv (L-q-1) else 0,
       ∑ q ∈ Finset.range t, if dN (L-q-1) = 3 then 1 else 0,
       ∑ q ∈ Finset.range t, if dO (L-q-1) = 2 then 1 else 0) := by
  induction t with
  | zero => simp [h2q3k1fCnts]
  | succ t ih => simp only [h2q3k1fCnts, ih, Finset.sum_range_succ]

theorem h2q3k1f_sum_rev (L : ℕ) (g : ℕ → ℕ) :
    ∑ q ∈ Finset.range L, g (L-q-1) = ∑ i : Fin L, g i.val := by
  rw [Fin.sum_univ_eq_sum_range g L, ← Finset.sum_range_reflect g L]
  exact Finset.sum_congr rfl fun q _ => by congr 1; omega

theorem h2q3k1f_cnts_final (L : ℕ) (N : Fin L → Fin 4) (O : Fin L → Fin 3) (dN dO pwv : ℕ → ℕ)
    (hN : ∀ p : Fin L, dN p.val = (N p).val) (hO : ∀ p : Fin L, dO p.val = (O p).val)
    (hp : ∀ p : Fin L, pwv p.val = 2^p.val) :
    (h2q3k1fCnts L dN dO pwv L).1 = (alignedNormalPrivate N).card ∧
    (h2q3k1fCnts L dN dO pwv L).2.1 = h2q3k1aMask (alignedNormalPrivate N) ∧
    (h2q3k1fCnts L dN dO pwv L).2.2.1 = (alignedNormalRare N).card ∧
    (h2q3k1fCnts L dN dO pwv L).2.2.2 = (alignedOppositeRare O).card := by
  rw [h2q3k1f_cnts_eq]
  simp only
  rw [h2q3k1f_sum_rev L (fun p => if 1 < dN p then 1 else 0),
    h2q3k1f_sum_rev L (fun p => if 1 < dN p then pwv p else 0),
    h2q3k1f_sum_rev L (fun p => if dN p = 3 then 1 else 0),
    h2q3k1f_sum_rev L (fun p => if dO p = 2 then 1 else 0)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [alignedNormalPrivate, Finset.card_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    have := (N p).isLt
    simp only [hN]
    have h2 : (N p) = 2 ↔ (N p).val = 2 := by simp [Fin.ext_iff]
    have h3 : (N p) = 3 ↔ (N p).val = 3 := by simp [Fin.ext_iff]
    by_cases h : 1 < (N p).val
    · rw [if_pos h, if_pos]; omega
    · rw [if_neg h, if_neg]; omega
  · rw [h2q3k1aMask, alignedNormalPrivate, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    have := (N p).isLt
    simp only [hN, hp]
    have h2 : (N p) = 2 ↔ (N p).val = 2 := by simp [Fin.ext_iff]
    have h3 : (N p) = 3 ↔ (N p).val = 3 := by simp [Fin.ext_iff]
    by_cases h : 1 < (N p).val
    · rw [if_pos h, if_pos]; omega
    · rw [if_neg h, if_neg]; omega
  · rw [alignedNormalRare, Finset.card_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [hN, Fin.ext_iff]; rfl
  · rw [alignedOppositeRare, Finset.card_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [hO, Fin.ext_iff]; rfl

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill`: the scan helper `h2Q3K1a2_fScan_done`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false

noncomputable section

/-- A call-free environment. -/
def h2q3k1fE0 : SmEnv where
  O _ _ _ := 0
  Mf _ _ μ := μ
  Rf _ _ r := r
  Tc _ _ := 0

theorem h2q3k1fScan_spec (A : H2Q3K1a2Addr) (P : Program) (hp : P[A.a1]? = some h2q3k1fScan) :
    H2Q3K1a2ScanSpec 150 A P := by
  intro lim d M k st pw out u mem live hS hd hw hWord hSeg hdPw hst hps hos hout1 hout2
  have hsw := hS.space_le
  have h100 := hS.const_le
  obtain ⟨hW1, hW2⟩ := hWord
  set B := lim.word.toNat with hBdef
  have hBw : (B : ℤ) = lim.word := Int.toNat_of_nonneg (by omega)
  have hsB : lim.space ≤ B := by omega
  have hpowB : 2^(M+k+1) ≤ B := by omega
  have hB100 : 100 ≤ B := by omega
  have hpwv : ∀ p < M+k+1, (mem (pw+p)).toNat = 2^p := fun p hp => by
    have := hSeg p (by simp [powList]; omega)
    rw [this]; simp [powList]; rfl
  have hdN : ∀ p < M+k, (mem (st+p)).toNat < 4 := fun p hp => by
    have := (hW1 ⟨p, hp⟩).1
    rw [this, Int.toNat_natCast]; exact (u.1 _).isLt
  have hz : ∀ i < 2*(M+k), 0 ≤ mem (st+i) := fun i hi => by
    by_cases h : i < M+k
    · have := (hW1 ⟨i, h⟩).1; rw [this]; positivity
    · have := (hW1 ⟨i-(M+k), by omega⟩).2
      rw [show st+i = st+(M+k)+(i-(M+k)) by omega, this]; positivity
  have hpz : ∀ p < M+k+1, 0 ≤ mem (pw+p) := fun p hp => by
    have := hpwv p hp
    by_contra h
    have h' : mem (pw+p) < 0 := not_le.mp h
    have : (mem (pw+p)).toNat = 0 := by omega
    have := Nat.two_pow_pos p; omega
  have hm := h2q3k1fScan_imeets (lim := lim) (P := P) (d := d) h2q3k1fE0 (B := B) hBw.le hp M k st pw out mem live
    hpwv hdN hz hpz hst hps hos hsB hpowB hB100
    (fun i hi => by have := hW2 i (by positivity) (by exact_mod_cast hi); simpa using this)
    (fun i hi => by have := hdPw i (by positivity) (by exact_mod_cast hi); simpa using this)
  refine hm.mono (by nlinarith) ?_
  rintro ret μ' r' ⟨h1, h2, h3⟩
  have hv : h2q3k1fScanVals mem M k st pw = (((alignedNormalPrivate u.1).card, h2q3k1aMask (alignedNormalPrivate u.1),
      (alignedNormalRare u.1).card, (alignedOppositeRare u.2).card, h2q3k1a2NBits u.1)) := by
    have hN : ∀ p : Fin (M+k), h2q3k1fDig mem st p.val = (u.1 p).val := fun p => by
      have := (hW1 p).1; unfold h2q3k1fDig; rw [this, Int.toNat_natCast]
    have hO : ∀ p : Fin (M+k), h2q3k1fDig mem (st+(M+k)) p.val = (u.2 p).val := fun p => by
      have := (hW1 p).2; unfold h2q3k1fDig; rw [this, Int.toNat_natCast]
    have hP : ∀ p : Fin (M+k), h2q3k1fDig mem pw p.val = 2^p.val := fun p => by
      unfold h2q3k1fDig; exact hpwv p.val (by omega)
    obtain ⟨c1, c2, c3, c4⟩ := h2q3k1f_cnts_final (M+k) u.1 u.2 _ _ _ hN hO hP
    unfold h2q3k1fScanVals h2q3k1a2NBits
    simp only [c1, c2, c3, c4]
    by_cases hc : (alignedNormalPrivate u.1).card = M
    · rw [dif_pos hc, if_pos hc, h2q3k1f_nbits M k u.1 (h2q3k1fDig mem st) hN hc]
    · rw [dif_neg hc, if_neg hc]
  rw [hv] at h1
  refine ⟨?_, h2, ?_, ?_⟩
  · intro y hy
    rw [h1]
    simp only [h2q3k1fScanMem, Function.update_apply]
    rcases hy with hy | hy
    · simp [show y ≠ out by omega, show y ≠ out+1 by omega, show y ≠ out+2 by omega,
        show y ≠ out+3 by omega, show y ≠ out+4 by omega]
    · simp [show y ≠ out by omega, show y ≠ out+1 by omega, show y ≠ out+2 by omega,
        show y ≠ out+3 by omega, show y ≠ out+4 by omega]
  · intro i hi
    rw [h1]
    simp only [h2q3k1a2Scan, List.length_cons, List.length_nil] at hi
    simp only [h2q3k1fScanMem, h2q3k1a2Scan, Function.update_apply]
    interval_cases i <;> simp
  · intro i hi0 hi1
    have := h3 i.toNat (by omega)
    have e : ((out + i.toNat : ℕ) : ℤ) = (out : ℤ) + i := by push_cast; omega
    rwa [e] at this

/-- (F-1, proved) -/
theorem h2Q3K1a2_fScan_done : stub_pi% @h2Q3K1a2_fScan.stmt :=
  ⟨150, ⟨{ lib := fun _ => [h2q3k1fScan]
           len := 1
           hlen := fun _ => rfl
           ent := ![0]
           spec := fun A P base hown hinst _ => by
             have h0 : A.a1 = base := by simpa using hown 0
             have e0 := hinst 0 (by simp)
             subst h0
             exact h2q3k1fScan_spec A P (by simpa using e0) }⟩⟩


end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill`: the parity loop `par(rp, L, sp, tg)` (shared by `fAddr`)

`par` returns `(Σ_{i<L} [mem[sp+i] = tg] · mem[rp+i]) mod 2` (`mem[rp+i] ∈ {0,1}`), read only. It
flips the register `5` on each hit. Registers `0 rp, 1 L, 2 sp, 3 tg, 4 i, 5 par, 6 bit, 7 dig,
8 hit`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def h2q3k1fParBody : List Sm :=
  [.ld 6 (v 0 +' v 4), .ld 7 (v 2 +' v 4), .set 8 (k 0), .cset (.eq (v 7) (v 3)) 8 (v 6),
   .cset (.eq (v 8) (k 1)) 5 (k 1 -' v 5)]

def h2q3k1fPar : Stmt :=
  smStmt [.set 5 (k 0)] ;; (Stmt.for 4 (v 1) (smStmt h2q3k1fParBody) ;; smStmt [.set 0 (v 5)])

section

variable {lim : Limits} {P : Program} {d : ℕ} (E : SmEnv)

theorem h2q3k1fPar_iter (rp L sp tg : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hb : ∀ i < L, (μ (rp+i)).toNat ≤ 1) :
    ∀ j ≤ L, (smIter E h2q3k1fParBody 4 (smRun E [.set 5 (k 0)] (m3init [rp, L, sp, tg] μ r0)) j).ρ 0 = rp ∧
      (smIter E h2q3k1fParBody 4 (smRun E [.set 5 (k 0)] (m3init [rp, L, sp, tg] μ r0)) j).ρ 1 = L ∧
      (smIter E h2q3k1fParBody 4 (smRun E [.set 5 (k 0)] (m3init [rp, L, sp, tg] μ r0)) j).ρ 2 = sp ∧
      (smIter E h2q3k1fParBody 4 (smRun E [.set 5 (k 0)] (m3init [rp, L, sp, tg] μ r0)) j).ρ 3 = tg ∧
      (smIter E h2q3k1fParBody 4 (smRun E [.set 5 (k 0)] (m3init [rp, L, sp, tg] μ r0)) j).ρ 4 = j ∧
      (smIter E h2q3k1fParBody 4 (smRun E [.set 5 (k 0)] (m3init [rp, L, sp, tg] μ r0)) j).ρ 5 =
        h2q3k1fCntSum μ rp sp tg j % 2 ∧
      (smIter E h2q3k1fParBody 4 (smRun E [.set 5 (k 0)] (m3init [rp, L, sp, tg] μ r0)) j).μ = μ ∧
      (smIter E h2q3k1fParBody 4 (smRun E [.set 5 (k 0)] (m3init [rp, L, sp, tg] μ r0)) j).r = r0 := by
  intro j
  induction j with
  | zero =>
    intro _
    simp [smIter, smRun, m3init, Sm.step, slEv, Function.update_apply, h2q3k1fCntSum]
  | succ j ih =>
    intro hj
    obtain ⟨h0, h1, h2, h3, h4, h5, hm, hr'⟩ := ih (by omega)
    simp only [smIter]
    generalize smIter E h2q3k1fParBody 4 (smRun E [.set 5 (k 0)] (m3init [rp, L, sp, tg] μ r0)) j = s at *
    have hbj := hb j (by omega)
    by_cases hc : (μ (sp+j)).toNat = tg
    · by_cases h1' : (μ (rp+j)).toNat = 1
      · simp [smRun, h2q3k1fParBody, Sm.step, slEv, Function.update_apply, h0, h1, h2, h3, h4, h5,
          hm, hr', Cn.b, h2q3k1fCntSum, Finset.sum_range_succ, hc, h1']
        simp only [h2q3k1fCntSum] at h5
        omega
      · simp [smRun, h2q3k1fParBody, Sm.step, slEv, Function.update_apply, h0, h1, h2, h3, h4, h5,
          hm, hr', Cn.b, h2q3k1fCntSum, Finset.sum_range_succ, hc, h1']
        have : (μ (rp+j)).toNat = 0 := by omega
        simp [this]
    · simp [smRun, h2q3k1fParBody, Sm.step, slEv, Function.update_apply, h0, h1, h2, h3, h4, h5,
        hm, hr', Cn.b, h2q3k1fCntSum, Finset.sum_range_succ, hc]

theorem h2q3k1fPar_cost (s0 : SlSt) (n : ℕ) :
    m3cost E [.set 5 (k 0)] h2q3k1fParBody [.set 0 (v 5)] 4 (v 1) n s0 = 34*n+10 := by
  unfold m3cost
  simp [smCost, Sm.cost, Expr.cost, h2q3k1fParBody, Finset.sum_const, Cn.cost]
  omega

theorem h2q3k1fPar_imeets (E : SmEnv) {p B : ℕ} (hB : (B : ℤ) ≤ lim.word) (hp : P[p]? = some h2q3k1fPar)
    (rp L sp tg : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hrp : rp+L ≤ B) (hsp : sp+L ≤ B) (hLB : L ≤ B) (h2 : 2 ≤ B)
    (hrs : rp+L ≤ lim.space) (hss : sp+L ≤ lim.space)
    (hr : ∀ i < L, ((rp+i : ℕ) : ℤ) ∈ r0) (hs : ∀ i < L, ((sp+i : ℕ) : ℤ) ∈ r0)
    (hb : ∀ i < L, 0 ≤ μ (rp+i) ∧ (μ (rp+i)).toNat ≤ 1) (hd : ∀ i < L, 0 ≤ μ (sp+i)) :
    IMeets lim P p d [(rp : ℤ),(L : ℤ),(sp : ℤ),(tg : ℤ)] μ r0 (34*L+10)
      fun ret μ' r' => ret = ((h2q3k1fCntSum μ rp sp tg L % 2 : ℕ) : ℤ) ∧ μ' = μ ∧ r0 ⊆ r' := by
  have hit := h2q3k1fPar_iter E rp L sp tg μ r0 (fun i hi => (hb i hi).2)
  have hle := h2q3k1fCntSum_le μ rp sp tg
  refine (m3proc3_imeets (d := d) E hB [.set 5 (k 0)] [.set 0 (v 5)] h2q3k1fParBody 4 (v 1) L
    [rp, L, sp, tg] μ r0 hp ?_ ?_ ?_ ?_ ?_ ?_).mono (by rw [h2q3k1fPar_cost]) ?_
  · simp [smOk, Sm.ok, slRok, Expr.cost]
  · simp [h2q3k1fParBody, Sm.dest]
  · intro j hj
    obtain ⟨h0, h1, -⟩ := hit j hj
    simp only [slRok, slEv, h1]; exact ⟨trivial, trivial⟩
  · intro j hj
    obtain ⟨h0, h1, h2', h3, h4, h5, hm, hr'⟩ := hit j hj.le
    generalize smIter E h2q3k1fParBody 4 (smRun E [.set 5 (k 0)] (m3init [rp, L, sp, tg] μ r0)) j = s at *
    have e1 := hb j hj
    have e2 := hd j hj
    simp only [h2q3k1fParBody, smOk, Sm.ok, Sm.step, slRok, slEv, h0, h2', h4, h5, hm, hr', Cn.ok,
      Function.update_apply, Cn.b]
    simp only [Nat.reduceEqDiff, ↓reduceIte, Int.toNat_natCast, h3]
    have e3 : sp+j ≤ B := by omega
    by_cases hc : (μ (sp+j)).toNat = tg
    all_goals (and_intros)
    all_goals try first | trivial | omega | exact hr j hj | exact hs j hj | exact e1.1 | exact e2
    all_goals (intro _)
    all_goals (try simp only [hc, decide_eq_true_eq, ↓reduceIte, Function.update_apply, Nat.reduceEqDiff, ite_true, ite_false] at *)
    all_goals (and_intros <;> first | trivial | omega)
  · simp [smOk, Sm.ok, slRok]
  · exact le_trans (by exact_mod_cast hLB) hB
  · rintro ret μ' r' ⟨h1, h2', h3⟩
    obtain ⟨-, -, -, -, -, h5, hm, hr'⟩ := hit L le_rfl
    simp only [m3fin] at h1 h2' h3
    generalize smIter E h2q3k1fParBody 4 (smRun E [.set 5 (k 0)] (m3init [rp, L, sp, tg] μ r0)) L = s at *
    simp only [smRun, Sm.step, slEv, Function.update_apply, ite_true] at h1 h2' h3
    exact ⟨by rw [h1, h5], by rw [h2', hm], hr' ▸ h3⟩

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
# H2 / Q3, bank F1a, `fill`: the `GF(2)` address `addr(mat, dd, L, st, letter, pw)` (code, loop)

Registers `0 mat, 1 dd, 2 L, 3 st, 4 letter, 5 pw, 6 i, 7 acc, 8 rp, 9 par, 10 pwi, 11 t`. Row `i`
at `rp = mat+i*L`; `par` (library slot `b+1`) is the row parity of the hit positions.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def h2q3k1fAddrBody (b : ℕ) : List Sm :=
  [.set 8 (v 0 +' (v 6 *' v 2)), .call (b+1) [v 8, v 2, v 3, v 4] 9, .ld 10 (v 5 +' v 6),
   .set 11 (v 9 *' v 10), .set 7 (v 7 +' v 11)]

def h2q3k1fAddr (b : ℕ) : Stmt :=
  smStmt [.set 7 (k 0)] ;; (Stmt.for 6 (v 1) (smStmt (h2q3k1fAddrBody b)) ;; smStmt [.set 0 (v 7)])

def h2q3k1fAddrLib (b : ℕ) : Program := [h2q3k1fAddr b, h2q3k1fPar]

def h2q3k1fEP : SmEnv where
  O _ args μ := h2q3k1fCntSum μ (args.getD 0 0) (args.getD 2 0) (args.getD 3 0) (args.getD 1 0) % 2
  Mf _ _ μ := μ
  Rf _ _ r := r
  Tc _ args := 34*(args.getD 1 0)+10

/-- The accumulator after `j` rows. -/
def h2q3k1fAccSum (μ : ℕ → ℤ) (mat L st letter pw j : ℕ) : ℕ :=
  ∑ r ∈ Finset.range j, (μ (pw+r)).toNat * (h2q3k1fCntSum μ (mat+r*L) st letter L % 2)

theorem h2q3k1fAccSum_lt (μ : ℕ → ℤ) (mat L st letter pw : ℕ) (dd : ℕ) (hp : ∀ r < dd, (μ (pw+r)).toNat = 2^r) (j : ℕ) (hj : j ≤ dd) :
    h2q3k1fAccSum μ mat L st letter pw j < 2^j := by
  induction j with
  | zero => simp [h2q3k1fAccSum]
  | succ j ih =>
    have ih := ih (by omega)
    unfold h2q3k1fAccSum at *
    rw [Finset.sum_range_succ, hp j (by omega), pow_succ]
    have : h2q3k1fCntSum μ (mat+j*L) st letter L % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have : 2^j * (h2q3k1fCntSum μ (mat+j*L) st letter L % 2) ≤ 2^j * 1 := Nat.mul_le_mul_left _ (by omega)
    omega

section

variable (b : ℕ)

theorem h2q3k1fAddr_iter (mat dd L st letter pw : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) :
    ∀ j ≤ dd, (smIter h2q3k1fEP (h2q3k1fAddrBody b) 6 (smRun h2q3k1fEP [.set 7 (k 0)] (m3init [mat, dd, L, st, letter, pw] μ r0)) j).ρ 0 = mat ∧
      (smIter h2q3k1fEP (h2q3k1fAddrBody b) 6 (smRun h2q3k1fEP [.set 7 (k 0)] (m3init [mat, dd, L, st, letter, pw] μ r0)) j).ρ 1 = dd ∧
      (smIter h2q3k1fEP (h2q3k1fAddrBody b) 6 (smRun h2q3k1fEP [.set 7 (k 0)] (m3init [mat, dd, L, st, letter, pw] μ r0)) j).ρ 2 = L ∧
      (smIter h2q3k1fEP (h2q3k1fAddrBody b) 6 (smRun h2q3k1fEP [.set 7 (k 0)] (m3init [mat, dd, L, st, letter, pw] μ r0)) j).ρ 3 = st ∧
      (smIter h2q3k1fEP (h2q3k1fAddrBody b) 6 (smRun h2q3k1fEP [.set 7 (k 0)] (m3init [mat, dd, L, st, letter, pw] μ r0)) j).ρ 4 = letter ∧
      (smIter h2q3k1fEP (h2q3k1fAddrBody b) 6 (smRun h2q3k1fEP [.set 7 (k 0)] (m3init [mat, dd, L, st, letter, pw] μ r0)) j).ρ 5 = pw ∧
      (smIter h2q3k1fEP (h2q3k1fAddrBody b) 6 (smRun h2q3k1fEP [.set 7 (k 0)] (m3init [mat, dd, L, st, letter, pw] μ r0)) j).ρ 6 = j ∧
      (smIter h2q3k1fEP (h2q3k1fAddrBody b) 6 (smRun h2q3k1fEP [.set 7 (k 0)] (m3init [mat, dd, L, st, letter, pw] μ r0)) j).ρ 7 =
        h2q3k1fAccSum μ mat L st letter pw j ∧
      (smIter h2q3k1fEP (h2q3k1fAddrBody b) 6 (smRun h2q3k1fEP [.set 7 (k 0)] (m3init [mat, dd, L, st, letter, pw] μ r0)) j).μ = μ ∧
      (smIter h2q3k1fEP (h2q3k1fAddrBody b) 6 (smRun h2q3k1fEP [.set 7 (k 0)] (m3init [mat, dd, L, st, letter, pw] μ r0)) j).r = r0 := by
  intro j
  induction j with
  | zero =>
    intro _
    simp [smIter, smRun, m3init, Sm.step, slEv, Function.update_apply, h2q3k1fAccSum]
  | succ j ih =>
    intro hj
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, hm, hr'⟩ := ih (by omega)
    simp only [smIter]
    generalize smIter h2q3k1fEP (h2q3k1fAddrBody b) 6 (smRun h2q3k1fEP [.set 7 (k 0)] (m3init [mat, dd, L, st, letter, pw] μ r0)) j = s at *
    simp [smRun, h2q3k1fAddrBody, Sm.step, slEv, Function.update_apply, h0, h1, h2, h3, h4, h5, h6, h7,
      hm, hr', h2q3k1fEP, List.map, h2q3k1fAccSum, Finset.sum_range_succ, mul_comm]

theorem h2q3k1fAddr_bodycost (mat dd L st letter pw : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (j : ℕ) (hj : j ≤ dd) :
    smCost h2q3k1fEP (h2q3k1fAddrBody b)
      (smIter h2q3k1fEP (h2q3k1fAddrBody b) 6 (smRun h2q3k1fEP [.set 7 (k 0)] (m3init [mat, dd, L, st, letter, pw] μ r0)) j) =
      34*L+35 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, hm, hr'⟩ := h2q3k1fAddr_iter b mat dd L st letter pw μ r0 j hj
  generalize smIter h2q3k1fEP (h2q3k1fAddrBody b) 6 (smRun h2q3k1fEP [.set 7 (k 0)] (m3init [mat, dd, L, st, letter, pw] μ r0)) j = s at *
  simp [smCost, Sm.cost, Expr.cost, h2q3k1fAddrBody, Sm.step, slEv, h2q3k1fEP, Function.update_apply, h2]
  omega

theorem h2q3k1fAddr_ok {lim : Limits} {P : Program} {d B : ℕ} (hB : (B : ℤ) ≤ lim.word)
    (hq : P[b+1]? = some h2q3k1fPar) (hd : d < lim.depth) (mat dd L st letter pw : ℕ) (μ : ℕ → ℤ)
    (r0 : Set ℤ) (hsp : mat+dd*L ≤ lim.space) (hst : st+L ≤ lim.space) (hpws : pw+dd ≤ lim.space)
    (hsB : lim.space ≤ B) (hpowB : 2^(dd+1) ≤ B) (h100 : 100 ≤ B) (hLB : L ≤ B)
    (hr : ∀ i < dd*L, ((mat+i : ℕ) : ℤ) ∈ r0) (hs : ∀ i < L, ((st+i : ℕ) : ℤ) ∈ r0)
    (hpr : ∀ i < dd, ((pw+i : ℕ) : ℤ) ∈ r0)
    (hbit : ∀ r < dd, ∀ i < L, 0 ≤ μ (mat+r*L+i) ∧ (μ (mat+r*L+i)).toNat ≤ 1)
    (hdig : ∀ i < L, 0 ≤ μ (st+i)) (hpw : ∀ r < dd, μ (pw+r) = ((2^r : ℕ) : ℤ)) :
    ∀ j < dd, smOk h2q3k1fEP lim P d B (h2q3k1fAddrBody b)
      (smIter h2q3k1fEP (h2q3k1fAddrBody b) 6 (smRun h2q3k1fEP [.set 7 (k 0)] (m3init [mat, dd, L, st, letter, pw] μ r0)) j) := by
  intro j hj
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, hm, hr'⟩ := h2q3k1fAddr_iter b mat dd L st letter pw μ r0 j hj.le
  generalize smIter h2q3k1fEP (h2q3k1fAddrBody b) 6 (smRun h2q3k1fEP [.set 7 (k 0)] (m3init [mat, dd, L, st, letter, pw] μ r0)) j = s at *
  have hjL : j*L + L ≤ dd*L := by nlinarith
  have hlt := h2q3k1fAccSum_lt μ mat L st letter pw dd (fun r hr => by rw [hpw r hr, Int.toNat_natCast]) (j+1) (by omega)
  have hlt' : 2^(j+1) ≤ 2^(dd+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hp2 : μ (pw+j) = ((2^j : ℕ) : ℤ) := hpw j hj
  have hpj : 2^j ≤ 2^dd := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpj2 : 2^dd < 2^(dd+1) := by rw [pow_succ]; have := Nat.two_pow_pos dd; omega
  have hrow : ∀ i < L, ((mat+j*L+i : ℕ) : ℤ) ∈ r0 := fun i hi => by
    have := hr (j*L+i) (by omega)
    rwa [← Nat.add_assoc] at this
  have hbj := hbit j hj
  have hacc : h2q3k1fAccSum μ mat L st letter pw (j+1) = h2q3k1fAccSum μ mat L st letter pw j +
      2^j * (h2q3k1fCntSum μ (mat+j*L) st letter L % 2) := by
    unfold h2q3k1fAccSum; rw [Finset.sum_range_succ, hpw j hj, Int.toNat_natCast, mul_comm]
  have hpwn : (μ (pw+j)).toNat = 2^j := by rw [hp2, Int.toNat_natCast]
  have hmod : h2q3k1fCntSum μ (mat+j*L) st letter L % 2 < 2 := Nat.mod_lt _ (by norm_num)
  simp only [smOk, h2q3k1fAddrBody, Sm.ok, Sm.step, slRok, slEv, Function.update_apply, h0, h1, h2, h3, h4, h5,
    h6, h7, hm, hr', h2q3k1fEP, List.map, Nat.reduceEqDiff, ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ]
  and_intros
  all_goals try first | trivial | omega
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> simp [slRok, Function.update_apply, h2, h3, h4] <;> omega
  · intro r1 hr1
    refine (h2q3k1fPar_imeets h2q3k1fEP hB hq (mat+j*L) L st letter μ r1 (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (fun i hi => hr1 (hrow i hi))
      (fun i hi => hr1 (hs i hi)) hbj hdig).mono (by omega) ?_
    rintro ret μ' r' ⟨a, b, c⟩
    exact ⟨a, b, hr1 |>.trans c⟩
  · exact hpr j hj
  · rw [hpwn]; nlinarith
  · rw [hpwn, mul_comm (h2q3k1fCntSum μ (mat+j*L) st letter L % 2)]; omega

theorem h2q3k1fAddr_cost (mat dd L st letter pw : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) :
    m3cost h2q3k1fEP [.set 7 (k 0)] (h2q3k1fAddrBody b) [.set 0 (v 7)] 6 (v 1) dd
      (m3init [mat, dd, L, st, letter, pw] μ r0) ≤ dd*(34*L+43)+10 := by
  unfold m3cost
  have : ∑ j ∈ Finset.range dd, (Expr.cost (v 1) + smCost h2q3k1fEP (h2q3k1fAddrBody b)
      (smIter h2q3k1fEP (h2q3k1fAddrBody b) 6 (smRun h2q3k1fEP [.set 7 (k 0)] (m3init [mat, dd, L, st, letter, pw] μ r0)) j) + 7) =
      ∑ j ∈ Finset.range dd, (34*L+43) := Finset.sum_congr rfl fun j hj => by
    rw [h2q3k1fAddr_bodycost b mat dd L st letter pw μ r0 j (Finset.mem_range.1 hj).le]
    simp [Expr.cost]
    omega
  rw [this]
  simp [smCost, Sm.cost, Expr.cost, Sm.step, slEv, Finset.sum_const]
  omega

theorem h2q3k1fAddr_imeets {lim : Limits} {P : Program} {d B p : ℕ} (hB : (B : ℤ) ≤ lim.word)
    (hp : P[p]? = some (h2q3k1fAddr p)) (hq : P[p+1]? = some h2q3k1fPar) (hd : d < lim.depth)
    (mat dd L st letter pw : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hsp : mat+dd*L ≤ lim.space) (hst : st+L ≤ lim.space) (hpws : pw+dd ≤ lim.space)
    (hsB : lim.space ≤ B) (hpowB : 2^(dd+1) ≤ B) (h100 : 100 ≤ B) (hLB : L ≤ B)
    (hr : ∀ i < dd*L, ((mat+i : ℕ) : ℤ) ∈ r0) (hs : ∀ i < L, ((st+i : ℕ) : ℤ) ∈ r0)
    (hpr : ∀ i < dd, ((pw+i : ℕ) : ℤ) ∈ r0)
    (hbit : ∀ r < dd, ∀ i < L, 0 ≤ μ (mat+r*L+i) ∧ (μ (mat+r*L+i)).toNat ≤ 1)
    (hdig : ∀ i < L, 0 ≤ μ (st+i)) (hpw : ∀ r < dd, μ (pw+r) = ((2^r : ℕ) : ℤ)) :
    IMeets lim P p d [(mat : ℤ),(dd : ℤ),(L : ℤ),(st : ℤ),(letter : ℤ),(pw : ℤ)] μ r0
      (100*((dd+1)*(L+1)))
      fun ret μ' r' => ret = ((h2q3k1fAccSum μ mat L st letter pw dd : ℕ) : ℤ) ∧ μ' = μ ∧ r0 ⊆ r' := by
  have hit := h2q3k1fAddr_iter p mat dd L st letter pw μ r0
  have hok := h2q3k1fAddr_ok p hB hq hd mat dd L st letter pw μ r0 hsp hst hpws hsB hpowB h100 hLB hr hs hpr hbit hdig hpw
  have hddB : dd ≤ B := by
    have := Nat.lt_two_pow_self (n := dd+1); omega
  refine (m3proc3_imeets (d := d) h2q3k1fEP hB [.set 7 (k 0)] [.set 0 (v 7)] (h2q3k1fAddrBody p) 6 (v 1)
    dd [mat, dd, L, st, letter, pw] μ r0 hp ?_ ?_ ?_ hok ?_ ?_).mono ?_ ?_
  · simp [smOk, Sm.ok, slRok, Sm.step, slEv, m3init]
  · simp [h2q3k1fAddrBody, Sm.dest]
  · intro j hj
    obtain ⟨-, h1, -⟩ := hit j hj
    simp only [slRok, slEv, h1]; exact ⟨trivial, trivial⟩
  · simp [smOk, Sm.ok, slRok]
  · exact le_trans (by exact_mod_cast hddB) hB
  · have := h2q3k1fAddr_cost p mat dd L st letter pw μ r0
    refine this.trans ?_
    nlinarith [Nat.zero_le (dd*L)]
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨-, -, -, -, -, -, -, h5, hm, hr'⟩ := hit dd le_rfl
    simp only [m3fin] at h1 h2 h3
    generalize smIter h2q3k1fEP (h2q3k1fAddrBody p) 6 (smRun h2q3k1fEP [.set 7 (k 0)] (m3init [mat, dd, L, st, letter, pw] μ r0)) dd = s at *
    simp only [smRun, Sm.step, slEv, Function.update_apply, ite_true] at h1 h2 h3
    exact ⟨by rw [h1, h5], by rw [h2, hm], hr' ▸ h3⟩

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
# H2 / Q3, bank F1a, `fill`: the address helper `h2Q3K1a2_fAddr_done`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false

noncomputable section

theorem h2q3k1fPar_ns (P : Program) (f : ℕ) : H2q3k1fNS P f h2q3k1fPar := by
  unfold h2q3k1fPar
  refine .seq (smStmt_ns f _ fun a ha => by simp at ha; subst ha; trivial)
    (.seq ?_ (smStmt_ns f _ fun a ha => by simp at ha; subst ha; trivial))
  refine .seq .set (.while (.seq (smStmt_ns f _ fun a ha => ?_) .set))
  simp [h2q3k1fParBody] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> trivial

theorem h2q3k1fAddr_ns (P : Program) (b f : ℕ) (hq : P[b+1]? = some h2q3k1fPar) :
    H2q3k1fNS P (f+1) (h2q3k1fAddr b) := by
  unfold h2q3k1fAddr
  refine .seq (smStmt_ns _ _ fun a ha => by simp at ha; subst ha; trivial)
    (.seq ?_ (smStmt_ns _ _ fun a ha => by simp at ha; subst ha; trivial))
  refine .seq .set (.while (.seq (smStmt_ns _ _ fun a ha => ?_) .set))
  simp [h2q3k1fAddrBody] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> first | trivial | exact ⟨f, rfl, fun body hb => by
    rw [hq] at hb; cases hb; exact h2q3k1fPar_ns P f⟩

/-- The row parity is the address bit. -/
theorem h2q3k1f_addr_bit {M k dd : ℕ} {l : ℕ} (μ : ℕ → ℤ) (mat st : ℕ)
    (Mx : Matrix (Fin dd) (Fin (M+k)) (ZMod 2)) (w : Fin (M+k) → Fin l) (letter : Fin l)
    (hM : ∀ (i : Fin dd) (j : Fin (M+k)), μ (mat+i.val*(M+k)+j.val) = ((Mx i j).val : ℤ))
    (hw : ∀ j : Fin (M+k), μ (st+j.val) = ((w j).val : ℤ)) (i : Fin dd) :
    h2q3k1fCntSum μ (mat+i.val*(M+k)) st letter.val (M+k) % 2 =
      if walshRawAddress Mx w letter i then 1 else 0 := by
  have e1 : h2q3k1fCntSum μ (mat+i.val*(M+k)) st letter.val (M+k) =
      ∑ t : Fin (M+k), if w t = letter then (Mx i t).val else 0 := by
    unfold h2q3k1fCntSum
    rw [← Fin.sum_univ_eq_sum_range (fun t => if (μ (st+t)).toNat = letter.val then
      (μ (mat+i.val*(M+k)+t)).toNat else 0) (M+k)]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hw t, hM i t, Int.toNat_natCast, Int.toNat_natCast]
    by_cases h : w t = letter
    · simp [h]
    · have : (w t).val ≠ letter.val := fun hh => h (Fin.ext hh)
      simp [h, this]
  have e2 : (walshRawAddress Mx w letter i = true) ↔
      ((∑ t : Fin (M+k), if w t = letter then (Mx i t).val else 0) : ℕ) % 2 = 1 := by
    unfold walshRawAddress
    simp [walshVectorEquiv, walshBitEquiv, Matrix.mulVec, dotProduct]
    have hc : ((∑ t : Fin (M+k), if w t = letter then (Mx i t).val else 0 : ℕ) : ZMod 2) =
        ∑ x, if w x = letter then Mx i x else 0 := by
      push_cast
      refine Finset.sum_congr rfl fun t _ => ?_
      split_ifs <;> simp
    rw [← hc, ← ZMod.val_natCast]
    exact (by decide : ∀ z : ZMod 2, z = 1 ↔ z.val = 1) _
  rw [e1]
  by_cases h : walshRawAddress Mx w letter i = true
  · simp [h]; exact e2.1 h
  · have := mt e2.2 h
    simp [h]; omega

theorem h2q3k1fAddr_spec (A : H2Q3K1a2Addr) (P : Program) (hp : P[A.a2]? = some (h2q3k1fAddr A.a2))
    (hq : P[A.a2+1]? = some h2q3k1fPar) : H2Q3K1a2AddrSpec 100 A P := by
  intro lim d M k dd l mat st pw Mx w letter mem live hS hd hw hMat hdMat hW hdW hSeg hdPw hsp hss hps
  have hsw := hS.space_le
  have h100 := hS.const_le
  set B := lim.word.toNat with hBdef
  have hBw : (B : ℤ) = lim.word := Int.toNat_of_nonneg (by omega)
  have hw' : 2^(dd+1)*(M+k+1) ≤ B := by omega
  have hsB : lim.space ≤ B := by omega
  have hLB : M+k ≤ B := by nlinarith [Nat.two_pow_pos (dd+1)]
  have hpowB : 2^(dd+1) ≤ B := by nlinarith [Nat.zero_le (2^(dd+1)*(M+k))]
  have hB100 : 100 ≤ B := by omega
  have hpwv : ∀ r < dd, mem (pw+r) = ((2^r : ℕ) : ℤ) := fun r hr => by
    have := hSeg r (by simp [powList]; omega)
    simpa [powList] using this
  have hm := h2q3k1fAddr_imeets (lim := lim) (P := P) (d := d) (B := B) (p := A.a2) hBw.le hp hq
    (by omega) mat dd (M+k) st letter.val pw mem live hsp hss (by omega) hsB hpowB hB100 hLB
    (fun i hi => by
      have := hdMat i (by positivity) (by exact_mod_cast hi)
      simpa using this)
    (fun i hi => by
      have := hdW i (by positivity) (by exact_mod_cast hi)
      simpa using this)
    (fun i hi => by
      have := hdPw i (by positivity) (by exact_mod_cast (by omega : i < dd+1))
      simpa using this)
    (fun r hr i hi => by
      have := hMat ⟨r, hr⟩ ⟨i, hi⟩
      simp only at this; rw [this, Int.toNat_natCast]
      have := ZMod.val_lt (Mx ⟨r, hr⟩ ⟨i, hi⟩)
      exact ⟨by positivity, by omega⟩)
    (fun i hi => by
      have := hW ⟨i, hi⟩
      simp only at this; rw [this]; positivity)
    hpwv
  have hx := IMeets.exact hm (fun body hb => by
    rw [hp] at hb; cases hb
    have : lim.depth - d = (lim.depth - d - 1)+1 := by omega
    rw [this]; exact h2q3k1fAddr_ns P A.a2 _ hq)
  refine (hx.mono (by nlinarith [Nat.zero_le (dd*(M+k))]) ?_)
  rintro ret μ' r' ⟨⟨h1, h2, h3⟩, h4⟩
  refine ⟨?_, h2, h4⟩
  rw [h1]
  congr 1
  unfold h2q3k1fAccSum h2q3k1aBits
  rw [← Fin.sum_univ_eq_sum_range (fun r => (mem (pw+r)).toNat *
    (h2q3k1fCntSum mem (mat+r*(M+k)) st letter.val (M+k) % 2)) dd]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h2q3k1f_addr_bit mem mat st Mx w letter hMat hW i, hpwv i i.isLt, Int.toNat_natCast]
  split_ifs <;> simp

/-- (F-2, proved) -/
theorem h2Q3K1a2_fAddr_done : stub_pi% @h2Q3K1a2_fAddr.stmt :=
  ⟨100, ⟨{ lib := fun A => h2q3k1fAddrLib A.a2
           len := 2
           hlen := fun _ => rfl
           ent := ![0]
           spec := fun A P base hown hinst _ => by
             have h0 : A.a2 = base := by simpa using hown 0
             have e0 := hinst 0 (by simp [h2q3k1fAddrLib])
             have e1 := hinst 1 (by simp [h2q3k1fAddrLib])
             simp only [h2q3k1fAddrLib, Nat.add_zero] at e0 e1
             subst h0
             exact h2q3k1fAddr_spec A P (by simpa using e0) (by simpa using e1) }⟩⟩

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill`: the context helper `prep` (code and postcondition)

`prep(r₀, side, pr)`, locals `0 r₀, 1 side, 2 pr, 3 rw, 4 r₁, 5 ctx, 6 fb, 7 mid, 8 dsc, 9 S, 10 L,
11 rc, 12 rp, 13 pw, 14 rg, 15 cn, 16 co, 17 k`. It follows `r₀+1 → rw`, `rw+1 → r₁`, `r₁+1 → ctx`,
`ctx+12 → fb` (the stored plan), halves the site count `S = mem[mem[rw+2]]` to get `L`, writes the
powers of two (`l2gPwBody`), the region rows (`l2f2RowsBody`) and the five header words.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def h2q3k1afPrepBody (pH pW pR : ℕ) : Stmt :=
  .set 3 (M (v 0 +' k 1)) ;;
  .set 4 (M (v 3 +' k 1)) ;;
  .set 5 (M (v 4 +' k 1)) ;;
  .set 6 (M (v 5 +' k 12)) ;;
  .set 7 (M (v 0 +' k 7)) ;;
  .set 8 (M (v 3 +' k 2)) ;;
  .set 9 (M (v 8)) ;;
  .call pH [v 9] 10 ;;
  .set 11 (M (v 6 +' k 4)) ;;
  .set 12 (M (v 6 +' k 5)) ;;
  .set 13 (v 2 +' k 5) ;;
  .set 14 (v 13 +' v 10 +' k 1) ;;
  .set 15 (k 1 +' v 1) ;;
  .set 16 (k 2 -' v 1) ;;
  .set 17 (v 10 -' v 7) ;;
  .call pW [v 13, v 10] 30 ;;
  .call pR [v 12, v 11, v 14, v 10, v 13, v 15, v 16] 30 ;;
  .store (v 2) (v 7) ;;
  .store (v 2 +' k 1) (v 17) ;;
  .store (v 2 +' k 2) (v 11) ;;
  .store (v 2 +' k 3) (v 14) ;;
  .store (v 2 +' k 4) (v 13) ;;
  .set 0 (k 0)

/-- The library at `base`: `prep`, `half`, `pw`, `bits`, `rows`. -/
def h2q3k1afPrepLib (base : ℕ) : Program :=
  [h2q3k1afPrepBody (base+1) (base+2) (base+4), h2q3k1lHalf, l2gPwBody, l2gBitsBody,
    l2f2RowsBody (base+3)]

def h2q3k1afPrepTime (L rc : ℕ) : ℕ := rc*(32*L+100)+100*L+1000

/-- What `prep` leaves behind (`rg = pr+5+(L+1)`). -/
def H2q3k1afPrepPost (μ μ' : ℕ → ℤ) (r r' : Set ℤ) (pr Mid L rc : ℕ) (mask cN cO : ℕ → ℕ) : Prop :=
  (∀ z, (z < pr ∨ pr+5+(L+1)+rc*(L+2) ≤ z) → μ' z = μ z) ∧ r ⊆ r' ∧
  (μ' pr = (Mid : ℤ) ∧ ((pr : ℕ) : ℤ) ∈ r') ∧
  (μ' (pr+1) = ((L-Mid : ℕ) : ℤ) ∧ ((pr+1 : ℕ) : ℤ) ∈ r') ∧
  (μ' (pr+2) = (rc : ℤ) ∧ ((pr+2 : ℕ) : ℤ) ∈ r') ∧
  (μ' (pr+3) = ((pr+5+(L+1) : ℕ) : ℤ) ∧ ((pr+3 : ℕ) : ℤ) ∈ r') ∧
  (μ' (pr+4) = ((pr+5 : ℕ) : ℤ) ∧ ((pr+4 : ℕ) : ℤ) ∈ r') ∧
  (∀ t ≤ L, μ' (pr+5+t) = ((2^t : ℕ) : ℤ) ∧ ((pr+5+t : ℕ) : ℤ) ∈ r') ∧
  (∀ q < rc, (∀ t < L, μ' (pr+5+(L+1)+q*(L+2)+t) = ((l2gBit (mask q) t : ℕ) : ℤ) ∧
        ((pr+5+(L+1)+q*(L+2)+t : ℕ) : ℤ) ∈ r') ∧
      (μ' (pr+5+(L+1)+q*(L+2)+L) = ((cN q : ℕ) : ℤ) ∧ ((pr+5+(L+1)+q*(L+2)+L : ℕ) : ℤ) ∈ r') ∧
      (μ' (pr+5+(L+1)+q*(L+2)+L+1) = ((cO q : ℕ) : ℤ) ∧
        ((pr+5+(L+1)+q*(L+2)+L+1 : ℕ) : ℤ) ∈ r'))

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill`: the context helper `prep` as an `IMeets` (arithmetic level)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- A call-free environment (for the halving procedure). -/
def h2q3k1afE0 : SmEnv where
  O _ _ _ := 0
  Mf _ _ μ := μ
  Rf _ _ r := r
  Tc _ _ := 0

macro "h2q3k1aftm" : tactic => `(tactic| (simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost,Light.M,h2q3k1afPrepTime]; omega))

set_option maxHeartbeats 16000000 in
theorem h2q3k1afPrep_imeets {lim : Limits} {P : Program} {d p pH pW pR pB : ℕ}
    (hP : P[p]? = some (h2q3k1afPrepBody pH pW pR)) (hH : P[pH]? = some h2q3k1lHalf)
    (hW : P[pW]? = some l2gPwBody) (hR : P[pR]? = some (l2f2RowsBody pB))
    (hB : P[pB]? = some l2gBitsBody) (hd : d+2 < lim.depth)
    {μ : ℕ → ℤ} {r : Set ℤ} {r0 side pr rw r1 ctx fb Mid dsc L rc rp : ℕ} {mask cN cO : ℕ → ℕ}
    (hside : side ≤ 1)
    (e1 : μ (r0+1) = rw ∧ ((r0+1 : ℕ) : ℤ) ∈ r) (e2 : μ (rw+1) = r1 ∧ ((rw+1 : ℕ) : ℤ) ∈ r)
    (e3 : μ (r1+1) = ctx ∧ ((r1+1 : ℕ) : ℤ) ∈ r) (e4 : μ (ctx+12) = fb ∧ ((ctx+12 : ℕ) : ℤ) ∈ r)
    (e5 : μ (r0+7) = Mid ∧ ((r0+7 : ℕ) : ℤ) ∈ r) (e6 : μ (rw+2) = dsc ∧ ((rw+2 : ℕ) : ℤ) ∈ r)
    (e7 : μ dsc = ((2*L : ℕ) : ℤ) ∧ ((dsc : ℕ) : ℤ) ∈ r)
    (e8 : μ (fb+4) = rc ∧ ((fb+4 : ℕ) : ℤ) ∈ r) (e9 : μ (fb+5) = rp ∧ ((fb+5 : ℕ) : ℤ) ∈ r)
    (hML : Mid ≤ L)
    (hmask : ∀ q < rc, μ (rp+3*q) = ((mask q : ℕ) : ℤ) ∧ ((rp+3*q : ℕ) : ℤ) ∈ r)
    (hmask2 : ∀ q, mask q < 2^L)
    (hcN : ∀ q < rc, μ (rp+3*q+(1+side)) = ((cN q : ℕ) : ℤ) ∧ ((rp+3*q+(1+side) : ℕ) : ℤ) ∈ r)
    (hcO : ∀ q < rc, μ (rp+3*q+(2-side)) = ((cO q : ℕ) : ℤ) ∧ ((rp+3*q+(2-side) : ℕ) : ℤ) ∈ r)
    (l1 : r0+7 < pr) (l2 : rw+2 < pr) (l3 : r1+1 < pr) (l4 : ctx+12 < pr) (l5 : dsc < pr)
    (l6 : fb+5 < pr) (l7 : rp+3*rc+2 ≤ pr)
    (hspace : pr+5+(L+1)+rc*(L+2) ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw : ((2^(L+1) : ℕ) : ℤ) ≤ lim.word)
    (h16 : (16 : ℤ) ≤ lim.word) (h4L : ((4*L+4 : ℕ) : ℤ) ≤ lim.word) :
    IMeets lim P p d [(r0 : ℤ),(side : ℤ),(pr : ℤ)] μ r (h2q3k1afPrepTime L rc)
      fun _ μ' r' => H2q3k1afPrepPost μ μ' r r' pr Mid L rc mask cN cO := by
  refine IMeets.of_body hP ?_
  unfold h2q3k1afPrepBody
  have hW' : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hsw
  have hk : ∀ n : ℕ, n ≤ 16 → (n : ℤ) ≤ lim.word := fun n hn => le_trans (by exact_mod_cast hn) h16
  have hd0 : d < lim.depth := by omega
  have hL1 : L + 1 ≤ 2^(L+1) := Nat.lt_two_pow_self.le
  set σ0 : State := ⟨frame [(r0 : ℤ),(side : ℤ),(pr : ℤ)],μ⟩ with hσ0
  refine IEnds.l2gSetS (z := (rw : ℤ)) (ESR.load (ESR.addN (za := r0) (zb := 1)
    (ESR.var (by simp [hσ0,frame])) (ESR.const (n := 1) (hk 1 (by omega))) (hW' _ (by omega)))
    (by omega) e1.1 e1.2) (by h2q3k1aftm) ?_
  refine IEnds.l2gSetS (z := (r1 : ℤ)) (ESR.load (ESR.addN (za := rw) (zb := 1)
    (ESR.var (by simp [hσ0,frame])) (ESR.const (n := 1) (hk 1 (by omega))) (hW' _ (by omega)))
    (by omega) e2.1 e2.2) (by h2q3k1aftm) ?_
  refine IEnds.l2gSetS (z := (ctx : ℤ)) (ESR.load (ESR.addN (za := r1) (zb := 1)
    (ESR.var (by simp [hσ0,frame,Function.update_apply])) (ESR.const (n := 1) (hk 1 (by omega)))
    (hW' _ (by omega))) (by omega) e3.1 e3.2) (by h2q3k1aftm) ?_
  refine IEnds.l2gSetS (z := (fb : ℤ)) (ESR.load (ESR.addN (za := ctx) (zb := 12)
    (ESR.var (by simp [hσ0,frame,Function.update_apply])) (ESR.const (n := 12) (hk 12 (by omega)))
    (hW' _ (by omega))) (by omega) e4.1 e4.2) (by h2q3k1aftm) ?_
  refine IEnds.l2gSetS (z := (Mid : ℤ)) (ESR.load (ESR.addN (za := r0) (zb := 7)
    (ESR.var (by simp [hσ0,frame,Function.update_apply])) (ESR.const (n := 7) (hk 7 (by omega)))
    (hW' _ (by omega))) (by omega) e5.1 e5.2) (by h2q3k1aftm) ?_
  refine IEnds.l2gSetS (z := (dsc : ℤ)) (ESR.load (ESR.addN (za := rw) (zb := 2)
    (ESR.var (by simp [hσ0,frame,Function.update_apply])) (ESR.const (n := 2) (hk 2 (by omega)))
    (hW' _ (by omega))) (by omega) e6.1 e6.2) (by h2q3k1aftm) ?_
  refine IEnds.l2gSetS (z := ((2*L : ℕ) : ℤ)) (ESR.load (ESR.var (by simp [hσ0,frame,Function.update_apply]))
    (by omega) e7.1 e7.2) (by h2q3k1aftm) ?_
  refine IEnds.l2gCallS (x := 10) (T' := 60*L+40) (vals := [((2*L : ℕ) : ℤ)])
    (R := fun ret μ' r' => ret = (L : ℤ) ∧ μ' = μ ∧ r ⊆ r') ?hp ?hargs hd0 ?hT ?cont
  case hp => exact h2q3k1l_half_imeets h2q3k1afE0 h4L hH L le_rfl μ r (by omega)
  case hargs => exact .cons (ESR.var (by simp [hσ0,frame,Function.update_apply])) .nil
  case hT => h2q3k1aftm
  case cont =>
  rintro ret μ1 r1' ⟨rfl, hμ, hs1⟩
  have hμ' : μ = μ1 := hμ.symm
  subst hμ'
  have hLE : Mid ≤ L := hML
  refine IEnds.l2gSetS (z := (rc : ℤ)) (ESR.load (ESR.addN (za := fb) (zb := 4)
    (ESR.var (by simp [hσ0,frame,Function.update_apply])) (ESR.const (n := 4) (hk 4 (by omega)))
    (hW' _ (by omega))) (by omega) e8.1 (hs1 e8.2)) (by h2q3k1aftm) ?_
  refine IEnds.l2gSetS (z := (rp : ℤ)) (ESR.load (ESR.addN (za := fb) (zb := 5)
    (ESR.var (by simp [hσ0,frame,Function.update_apply])) (ESR.const (n := 5) (hk 5 (by omega)))
    (hW' _ (by omega))) (by omega) e9.1 (hs1 e9.2)) (by h2q3k1aftm) ?_
  refine IEnds.l2gSetS (z := ((pr+5 : ℕ) : ℤ)) (ESR.addN (za := pr) (zb := 5)
    (ESR.var (by simp [hσ0,frame,Function.update_apply])) (ESR.const (n := 5) (hk 5 (by omega)))
    (hW' _ (by omega))) (by h2q3k1aftm) ?_
  refine IEnds.l2gSetS (z := ((pr+5+(L+1) : ℕ) : ℤ)) (ESR.l2f2To (ESR.addN (za := pr+5+L) (zb := 1)
    (ESR.addN (za := pr+5) (zb := L) (ESR.var (by simp [hσ0,frame,Function.update_apply]))
      (ESR.var (by simp [hσ0,frame,Function.update_apply])) (hW' _ (by omega)))
    (ESR.const (n := 1) (hk 1 (by omega))) (hW' _ (by omega))) (by push_cast; ring))
    (by h2q3k1aftm) ?_
  refine IEnds.l2gSetS (z := ((1+side : ℕ) : ℤ)) (ESR.addN (za := 1) (zb := side)
    (ESR.const (n := 1) (hk 1 (by omega))) (ESR.var (by simp [hσ0,frame,Function.update_apply]))
    (hW' _ (by omega))) (by h2q3k1aftm) ?_
  refine IEnds.l2gSetS (z := ((2-side : ℕ) : ℤ)) (ESR.subN (za := 2) (zb := side)
    (ESR.const (n := 2) (hk 2 (by omega))) (ESR.var (by simp [hσ0,frame,Function.update_apply]))
    (by omega) (hW' _ (by omega))) (by h2q3k1aftm) ?_
  refine IEnds.l2gSetS (z := ((L-Mid : ℕ) : ℤ)) (ESR.subN (za := L) (zb := Mid)
    (ESR.var (by simp [hσ0,frame,Function.update_apply]))
    (ESR.var (by simp [hσ0,frame,Function.update_apply])) hML (hW' _ (by omega)))
    (by h2q3k1aftm) ?_
  refine IEnds.l2gCallS (x := 30) (T' := 23*L+9) (vals := [((pr+5 : ℕ) : ℤ),(L : ℤ)])
    (R := fun _ μ' r' => GWr μ μ' r1' r' (pr+5) (L+1) (fun t => ((2^t : ℕ) : ℤ))) ?hp ?hargs hd0 ?hT ?cont
  case hp => exact l2gPw_imeets hW (by omega) hw hsw
  case hargs =>
    refine .cons (ESR.var ?_) (.cons (ESR.var ?_) .nil)
    · simp [hσ0,frame,Function.update_apply]
    · simp [hσ0,frame,Function.update_apply]
  case hT => h2q3k1aftm
  case cont =>
  rintro ret2 μ2 r2 hR2
  have hb2 : ∀ z, (z < pr ∨ pr+5+(L+1)+rc*(L+2) ≤ z) → μ2 z = μ z := fun z hz =>
    hR2.2.1 z (by omega)
  have hs2 : r ⊆ r2 := hs1.trans hR2.2.2.1
  have hpw2 : GRd μ2 r2 (pr+5) (L+1) (fun t => ((2^t : ℕ) : ℤ)) := hR2.rd
  have hpL : 2^L ≤ 2^(L+1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ L)
  have hwL : ((2^L : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hpL) hw
  have h3w : (3 : ℤ) ≤ lim.word := by have := hk 3 (by omega); exact_mod_cast this
  have hmask2' : ∀ q < rc, μ2 (rp+3*q) = ((mask q : ℕ) : ℤ) ∧ ((rp+3*q : ℕ) : ℤ) ∈ r2 := fun q hq =>
    ⟨by rw [hb2 _ (Or.inl (by omega))]; exact (hmask q hq).1, hs2 (hmask q hq).2⟩
  have hcN2 : ∀ q < rc, μ2 (rp+3*q+(1+side)) = ((cN q : ℕ) : ℤ) ∧
      ((rp+3*q+(1+side) : ℕ) : ℤ) ∈ r2 := fun q hq =>
    ⟨by rw [hb2 _ (Or.inl (by omega))]; exact (hcN q hq).1, hs2 (hcN q hq).2⟩
  have hcO2 : ∀ q < rc, μ2 (rp+3*q+(2-side)) = ((cO q : ℕ) : ℤ) ∧
      ((rp+3*q+(2-side) : ℕ) : ℤ) ∈ r2 := fun q hq =>
    ⟨by rw [hb2 _ (Or.inl (by omega))]; exact (hcO q hq).1, hs2 (hcO q hq).2⟩
  refine IEnds.l2gCallS (x := 30) (T' := rc*(32*L+100)+20)
    (vals := [(rp : ℤ),(rc : ℤ),((pr+5+(L+1) : ℕ) : ℤ),(L : ℤ),((pr+5 : ℕ) : ℤ),((1+side : ℕ) : ℤ),
      ((2-side : ℕ) : ℤ)])
    (R := fun _ μ' r' => L2f2RowsAt μ2 μ' r2 r' (pr+5+(L+1)) L rc mask cN cO) ?hp ?hargs hd0 ?hT ?cont
  case hp =>
    exact l2f2Rows_imeets hR hB (by omega) hmask2' hmask2 hcN2 hcO2 (by omega) (by omega)
      (hpw2.mono subset_rfl (by omega)) (Or.inl (by omega)) (by omega) (by omega) (by omega) hsw hwL h3w
  case hargs =>
    exact .cons (ESR.var (by simp [hσ0,frame,Function.update_apply])) (.cons (ESR.var (by simp [hσ0,frame,Function.update_apply])) (.cons (ESR.var (by simp [hσ0,frame,Function.update_apply])) (.cons (ESR.var (by simp [hσ0,frame,Function.update_apply]))
      (.cons (ESR.var (by simp [hσ0,frame,Function.update_apply])) (.cons (ESR.var (by simp [hσ0,frame,Function.update_apply])) (.cons (ESR.var (by simp [hσ0,frame,Function.update_apply])) .nil))))))
  case hT => h2q3k1aftm
  case cont =>
  rintro ret3 μ3 r3 hRW
  have hb3 : ∀ z, (z < pr ∨ pr+5+(L+1)+rc*(L+2) ≤ z) → μ3 z = μ z := fun z hz => by
    rw [hRW.1 z (by omega), hb2 z hz]
  have hs3 : r ⊆ r3 := hs2.trans hRW.2.1
  have hpw3 : GRd μ3 r3 (pr+5) (L+1) (fun t => ((2^t : ℕ) : ℤ)) := fun t ht =>
    ⟨by rw [hRW.1 _ (Or.inl (by omega))]; exact (hpw2 t ht).1, hRW.2.1 (hpw2 t ht).2⟩
  refine IEnds.l2f2StoreS (b := pr) (z := (Mid : ℤ)) (ESR.var (by simp [hσ0,frame,Function.update_apply]))
    (ESR.var (by simp [hσ0,frame,Function.update_apply])) (by omega) (by h2q3k1aftm) ?_
  refine IEnds.l2f2StoreS (b := pr+1) (z := ((L-Mid : ℕ) : ℤ)) (ESR.addN (za := pr) (zb := 1)
    (ESR.var (by simp [hσ0,frame,Function.update_apply])) (ESR.const (n := 1) (hk 1 (by omega)))
    (hW' _ (by omega))) (ESR.var (by simp [hσ0,frame,Function.update_apply])) (by omega)
    (by h2q3k1aftm) ?_
  refine IEnds.l2f2StoreS (b := pr+2) (z := (rc : ℤ)) (ESR.addN (za := pr) (zb := 2)
    (ESR.var (by simp [hσ0,frame,Function.update_apply])) (ESR.const (n := 2) (hk 2 (by omega)))
    (hW' _ (by omega))) (ESR.var (by simp [hσ0,frame,Function.update_apply])) (by omega)
    (by h2q3k1aftm) ?_
  refine IEnds.l2f2StoreS (b := pr+3) (z := ((pr+5+(L+1) : ℕ) : ℤ)) (ESR.addN (za := pr) (zb := 3)
    (ESR.var (by simp [hσ0,frame,Function.update_apply])) (ESR.const (n := 3) (hk 3 (by omega)))
    (hW' _ (by omega))) (ESR.var (by simp [hσ0,frame,Function.update_apply])) (by omega)
    (by h2q3k1aftm) ?_
  refine IEnds.l2f2StoreS (b := pr+4) (z := ((pr+5 : ℕ) : ℤ)) (ESR.addN (za := pr) (zb := 4)
    (ESR.var (by simp [hσ0,frame,Function.update_apply])) (ESR.const (n := 4) (hk 4 (by omega)))
    (hW' _ (by omega))) (ESR.var (by simp [hσ0,frame,Function.update_apply])) (by omega)
    (by h2q3k1aftm) ?_
  refine IEnds.l2gSetL (z := ((0 : ℕ) : ℤ)) (ESR.const (n := 0) (hk 0 (by omega)))
    (by h2q3k1aftm) ?_
  dsimp only
  have hU : ∀ z, pr+5 ≤ z → (Function.update (Function.update (Function.update (Function.update
      (Function.update μ3 pr (Mid : ℤ)) (pr+1) ((L-Mid : ℕ) : ℤ)) (pr+2) (rc : ℤ))
      (pr+3) ((pr+5+(L+1) : ℕ) : ℤ)) (pr+4) ((pr+5 : ℕ) : ℤ)) z = μ3 z := fun z hz => by
    simp only [Function.update_apply]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  refine ⟨fun z hz => ?_, fun x hx => ?_, ?_, ?_, ?_, ?_, ?_, fun t ht => ?_, fun q hq => ?_⟩
  · rcases hz with hz | hz
    · simp only [Function.update_apply]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      exact hb3 z (Or.inl hz)
    · rw [hU z (by omega)]; exact hb3 z (Or.inr hz)
  · simp only [Set.mem_insert_iff]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hs3 hx)))))
  · simp
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · simp
  · rw [hU _ (by omega)]
    refine ⟨(hpw3 t (by omega)).1, ?_⟩
    simp only [Set.mem_insert_iff]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hpw3 t (by omega)).2))))
  · obtain ⟨hb, hn, ho⟩ := hRW.2.2 q hq
    refine ⟨fun t ht => ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [hU _ (by omega)]; exact (hb t ht).1
    · simp only [Set.mem_insert_iff]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hb t ht).2))))
    · rw [hU _ (by omega)]; exact hn.1
    · simp only [Set.mem_insert_iff]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hn.2))))
    · rw [hU _ (by omega)]; exact ho.1
    · simp only [Set.mem_insert_iff]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ho.2))))

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill`: the output of `prep` is `H2Q3K1a2FCtxAt`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3k1af_ctxAt {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (plan : Plan x hp) (right : Bool)
    {μ μ' : ℕ → ℤ} {r r' : Set ℤ} {pr rc : ℕ}
    (hreg : plan.regions = Finset.range rc)
    (hpost : H2q3k1afPrepPost μ μ' r r' pr (mid x hp) (mid x hp+outer x hp) rc
      (fun q => siteMask (plan.sites q)) (fun q => if right then plan.capR q else plan.capL q)
      (fun q => if right then plan.capL q else plan.capR q)) :
    H2Q3K1a2FCtxAt plan right μ' r' pr := by
  obtain ⟨-, -, h0, h1, h2, h3, h4, hpw, hrows⟩ := hpost
  have hk : mid x hp+outer x hp-mid x hp = outer x hp := by omega
  rw [hk] at h1
  refine ⟨rc, ?_, ?_, ?_, ?_, hreg, ?_⟩
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    interval_cases i
    · simpa using h0.1
    · simpa using h1.1
    · simpa using h2.1
    · simpa using h3.1
    · simpa using h4.1
  · intro i hi0 hi1
    lift i to ℕ using hi0
    have hi5 : i < 5 := by exact_mod_cast hi1
    interval_cases i
    · simpa using h0.2
    · simpa using h1.2
    · simpa using h2.2
    · simpa using h3.2
    · simpa using h4.2
  · intro i hi
    simp only [length_powList] at hi
    rw [getElem_powList]
    have := (hpw i (by omega)).1
    rw [this]
  · intro i hi0 hi1
    lift i to ℕ using hi0
    have hi5 : i < mid x hp+outer x hp+1 := by exact_mod_cast hi1
    have := (hpw i (by omega)).2
    convert this using 1; push_cast; ring
  · refine ⟨fun q hq => ⟨fun t => ?_, ?_, ?_⟩, ?_⟩
    · obtain ⟨hb, -, -⟩ := hrows q hq
      have := (hb t.val t.isLt).1
      rw [this]
      simp only []
      rw [l2wf2_siteBit]
      by_cases h : t ∈ plan.sites q <;> simp [h]
    · obtain ⟨-, hn, -⟩ := hrows q hq
      exact hn.1.trans (by cases right <;> rfl)
    · obtain ⟨-, -, ho⟩ := hrows q hq
      exact ho.1.trans (by cases right <;> rfl)
    · intro i hi0 hi1
      lift i to ℕ using hi0
      have hi' : i < rc*(mid x hp+outer x hp+2) := by exact_mod_cast hi1
      have hq : i/(mid x hp+outer x hp+2) < rc := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]; linarith
      have hm : i%(mid x hp+outer x hp+2) < mid x hp+outer x hp+2 := Nat.mod_lt _ (by omega)
      have hdm := Nat.div_add_mod' i (mid x hp+outer x hp+2)
      obtain ⟨hb, hn, ho⟩ := hrows _ hq
      have key : ∀ m : ℕ, m = pr+5+(mid x hp+outer x hp+1)+i → ((m : ℕ) : ℤ) ∈ r' →
          (↑pr + 5 + (↑(mid x hp) + ↑(outer x hp) + 1) + (i : ℤ) : ℤ) ∈ r' := by
        intro m hm h; subst hm; convert h using 1; push_cast; ring
      have hsplit : pr+5+(mid x hp+outer x hp+1)+i = pr+5+(mid x hp+outer x hp+1)+
          (i/(mid x hp+outer x hp+2))*(mid x hp+outer x hp+2)+i%(mid x hp+outer x hp+2) := by
        have := Nat.div_add_mod' i (mid x hp+outer x hp+2); omega
      rcases Nat.lt_or_ge (i%(mid x hp+outer x hp+2)) (mid x hp+outer x hp) with h | h
      · exact key (pr+5+(mid x hp+outer x hp+1)+(i/(mid x hp+outer x hp+2))*(mid x hp+outer x hp+2)+
          i%(mid x hp+outer x hp+2)) hsplit.symm ((hb _ h).2)
      · have : i%(mid x hp+outer x hp+2) = mid x hp+outer x hp ∨
            i%(mid x hp+outer x hp+2) = mid x hp+outer x hp+1 := by omega
        rcases this with h' | h'
        · exact key (pr+5+(mid x hp+outer x hp+1)+(i/(mid x hp+outer x hp+2))*(mid x hp+outer x hp+2)+
            (mid x hp+outer x hp)) (by rw [hsplit, h']) hn.2
        · exact key (pr+5+(mid x hp+outer x hp+1)+(i/(mid x hp+outer x hp+2))*(mid x hp+outer x hp+2)+
            (mid x hp+outer x hp)+1) (by rw [hsplit, h']; ring) ho.2

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill`: the context helper `h2Q3K1a2_fPrep_done`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false

noncomputable section

theorem h2q3k1af_Wk_ge (oc S cnt : ℕ) : oc ≤ h2q3k1aWk oc S cnt := by
  unfold h2q3k1aWk h2q3k1aTab h2q3k1aTb h2q3k1aLc; omega

set_option maxHeartbeats 4000000 in
theorem h2q3k1afPrep_spec (Q : H2MDictReq) (ps : PlanStage) (A : H2Q3K1a2Addr) (P : Program)
    (hP : P[A.a4]? = some (h2q3k1afPrepBody (A.a4+1) (A.a4+2) (A.a4+4)))
    (hH : P[A.a4+1]? = some h2q3k1lHalf) (hW : P[A.a4+2]? = some l2gPwBody)
    (hB : P[A.a4+3]? = some l2gBitsBody) (hR : P[A.a4+4]? = some (l2f2RowsBody (A.a4+3))) :
    H2Q3K1a2FPrepSpec Q ps (1100*(ps.pairC+1)) A P := by
  intro lim d x _ hp hn source plan b hb mem₀ mem live₀ live o oc pr right hPre hd hWk hFl
  obtain ⟨hRec, hStd, hfr, hoc, hWW, hlow, hliv⟩ := hPre
  obtain ⟨ctx, fb, stop, rc, rp, f1, f2, f3, f4, f5, f6, hreg, hrc, hrows, hrp, hstop, hc14, hfb6,
    hr1rw, hrwr0, hr0fr⟩ := h2q3k1af_prep_facts hRec
  have hrf := h2q3k1bl_rec_facts hRec
  obtain ⟨g1, g2, g3, -, -, g6, g7, g8, g9, g10, g11, -⟩ := hrf
  obtain ⟨hs1, hpn, hsp⟩ := h2q3kw_of_rec hRec
  have hWkoc := h2q3k1af_Wk_ge oc (h2QSites x hp) o.D.count
  have tr : ∀ y c, y < oc → mem₀ y = c → mem y = c := fun y c hy h => by rw [hlow y hy]; exact h
  have hSL : h2QSites x hp = (mid x hp+outer x hp)+(mid x hp+outer x hp) := rfl
  have hW34 := h2q3km_pow_le_W x hp hpn hsp 17 400 (by norm_num) (by norm_num)
  have hbig : ((2^(17*h2QSites x hp+400) : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hW34) hWW
  have hlt : ∀ n : ℕ, n ≤ 17*h2QSites x hp+400 → ((2^n : ℕ) : ℤ) ≤ lim.word := fun n hn =>
    le_trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hn) hbig
  have hw : ((2^(mid x hp+outer x hp+1) : ℕ) : ℤ) ≤ lim.word := hlt _ (by omega)
  have h16 : (16 : ℤ) ≤ lim.word := by
    have := hlt 4 (by omega); simpa using this
  have h4L : ((4*(mid x hp+outer x hp)+4 : ℕ) : ℤ) ≤ lim.word := by
    have h1 : 4*(mid x hp+outer x hp)+4 ≤ 2^(mid x hp+outer x hp+3) := by
      have := Nat.lt_two_pow_self (n := mid x hp+outer x hp+1)
      rw [pow_add]; omega
    exact le_trans (by exact_mod_cast h1) (hlt _ (by omega))
  have hspace : pr+5+((mid x hp+outer x hp)+1)+rc*((mid x hp+outer x hp)+2) ≤ lim.space := by
    have h1 : rc*((mid x hp+outer x hp)+2) ≤ ps.pairC*((mid x hp+outer x hp)+2) :=
      Nat.mul_le_mul_right _ hrc
    unfold h2q3k1a2FLen at hFl
    omega
  have hlow' : ∀ y < oc, ∀ c : ℤ, mem₀ y = c → mem y = c := fun y hy c h => by rw [hlow y hy]; exact h
  have hbl : o.r₀+10 ≤ oc := by omega
  have hprWk : oc ≤ pr := by omega
  have hm := h2q3k1afPrep_imeets (lim := lim) (P := P) (d := d) (p := A.a4) (pH := A.a4+1)
    (pW := A.a4+2) (pR := A.a4+4) (pB := A.a4+3) hP hH hW hR hB (by omega)
    (μ := mem) (r := live) (r0 := o.r₀) (side := if right then 1 else 0) (pr := pr) (rw := o.rw)
    (r1 := o.r₁) (ctx := ctx) (fb := fb) (Mid := mid x hp) (dsc := o.dsc)
    (L := mid x hp+outer x hp) (rc := rc) (rp := rp) (mask := fun q => siteMask (plan.sites q))
    (cN := fun q => if right then plan.capR q else plan.capL q)
    (cO := fun q => if right then plan.capL q else plan.capR q)
    (by cases right <;> simp)
    ⟨hlow' _ (by omega) _ g1, hliv g9⟩
    ⟨hlow' _ (by omega) _ f1.1, hliv f1.2⟩
    ⟨hlow' _ (by omega) _ f2.1, hliv f2.2⟩
    ⟨hlow' _ (by omega) _ f3.1, hliv f3.2⟩
    ⟨hlow' _ (by omega) _ f6.1, hliv f6.2⟩
    ⟨hlow' _ (by omega) _ g2, hliv g10⟩
    ⟨by rw [hlow' _ (by omega) _ g3]; simp [hSL]; ring, hliv g11⟩
    ⟨hlow' _ (by omega) _ f4.1, hliv f4.2⟩
    ⟨hlow' _ (by omega) _ f5.1, hliv f5.2⟩
    (by omega)
    (fun q hq => ⟨hlow' _ (by omega) _ (hrows q hq).1.1, hliv (hrows q hq).1.2⟩)
    (fun q => siteMask_lt' _)
    (fun q hq => by
      cases right
      · simpa using (⟨hlow' _ (by omega) _ (hrows q hq).2.1.1, hliv (hrows q hq).2.1.2⟩ : _ ∧ _)
      · simpa using (⟨hlow' _ (by omega) _ (hrows q hq).2.2.1, hliv (hrows q hq).2.2.2⟩ : _ ∧ _))
    (fun q hq => by
      cases right
      · simpa using (⟨hlow' _ (by omega) _ (hrows q hq).2.2.1, hliv (hrows q hq).2.2.2⟩ : _ ∧ _)
      · simpa using (⟨hlow' _ (by omega) _ (hrows q hq).2.1.1, hliv (hrows q hq).2.1.2⟩ : _ ∧ _))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    hspace hStd.space_le hw h16 h4L
  have e01 : ((if right = true then 1 else 0 : ℕ) : ℤ) = if right = true then 1 else 0 := by
    cases right <;> simp
  rw [e01] at hm
  refine hm.mono ?_ ?_
  · unfold h2q3k1afPrepTime
    rw [hSL]
    have h1 : rc*(32*(mid x hp+outer x hp)+100) ≤ ps.pairC*(32*(mid x hp+outer x hp)+100) :=
      Nat.mul_le_mul_right _ hrc
    generalize mid x hp+outer x hp = L at h1 ⊢
    generalize ps.pairC = c at h1 ⊢
    clear * - h1
    nlinarith [Nat.zero_le (c*L), Nat.zero_le L, Nat.zero_le (L*L), Nat.zero_le (c*(L*L))]
  · rintro ret μ' r' hpost
    refine ⟨fun y hy => ?_, hpost.2.1, h2q3k1af_ctxAt plan right hreg hpost⟩
    refine hpost.1 y ?_
    unfold h2q3k1a2FLen at hy
    have h1 : rc*((mid x hp+outer x hp)+2) ≤ ps.pairC*((mid x hp+outer x hp)+2) :=
      Nat.mul_le_mul_right _ hrc
    omega

/-- (F-4, proved) -/
theorem h2Q3K1a2_fPrep_done : stub_pi% @h2Q3K1a2_fPrep.stmt := fun Q ps =>
  ⟨1100*(ps.pairC+1), ⟨{
    lib := fun A => h2q3k1afPrepLib A.a4
    len := 5
    hlen := fun _ => rfl
    ent := ![0]
    spec := fun A P base hown hinst _ => by
      have h0 : A.a4 = base := by simpa using hown 0
      have e0 := hinst 0 (by simp [h2q3k1afPrepLib])
      have e1 := hinst 1 (by simp [h2q3k1afPrepLib])
      have e2 := hinst 2 (by simp [h2q3k1afPrepLib])
      have e3 := hinst 3 (by simp [h2q3k1afPrepLib])
      have e4 := hinst 4 (by simp [h2q3k1afPrepLib])
      simp only [h2q3k1afPrepLib, Nat.add_zero] at e0 e1 e2 e3 e4
      subst h0
      exact h2q3k1afPrep_spec Q ps A P (by simpa using e0) (by simpa using e1)
        (by simpa using e2) (by simpa using e3) (by simpa using e4) }⟩⟩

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

private def seedMapArgs : List Expr := [v 2,k 4,v 0 +' v 2 *' v 4]
private def seedMapStep (pPack : ℕ) : Stmt :=
  .call pPack seedMapArgs 5 ;; .store (v 1 +' v 4) (v 5)
private def seedMapLoop (pPack : ℕ) : Stmt :=
  .while (v 4 <' v 3) (.seq (seedMapStep pPack) (.set 4 (v 4 +' k 1)))

private theorem seedMapLoop_initialized
    {lim : Limits} {P : Program} {d t pPack : ℕ} {s : Stmt} {a b : State}
    {initial live : Set ℤ} {digitBase rankBase n count : ℤ}
    (he : P[pPack]? = some selectorHighZetaPackDigitsBody)
    (h : Exec lim P d s a b t) (hCode : s = seedMapLoop pPack)
    (hLoc : a.loc 0 = digitBase ∧ a.loc 1 = rankBase ∧ a.loc 2 = n ∧ a.loc 3 = count)
    (hStart : 0 ≤ a.loc 4) (hLive : initial ⊆ live)
    (hRows : ∀ i : ℤ, 0 ≤ i → i < count → oracleLightDenseSpan initial (digitBase+n*i) n) :
    ∃ out, OracleNativeInitializedExec lim P d s a b t live out ∧
      ∀ i : ℤ, a.loc 4 ≤ i → i < count → rankBase+i ∈ out := by
  unfold seedMapLoop at hCode
  induction h generalizing live with
  | whileFalse hs hStop =>
    cases hCode
    refine ⟨live,.whileFalse hs hStop ⟨trivial,trivial⟩,?_⟩
    change ¬ _ < _ at hStop
    intro i hi he
    exact (hStop (lt_of_le_of_lt hi (by simpa [Expr.val,hLoc.2.2.2] using he))).elim
  | @whileTrue dep a mid _ _ _ _ _ hs hOn hStep hTail _ ihTail =>
    cases hCode
    have hEnd : a.loc 4 < count := by
      change a.loc 4 < a.loc 3 at hOn
      rwa [hLoc.2.2.2] at hOn
    cases hStep with | seq hStoreCall hInc =>
    unfold seedMapStep at hStoreCall
    cases hStoreCall with | seq hCall hStore =>
    cases hCall with | @call _ _ called _ _ _ _ _ hArgs hLookup hDepth hRun =>
    rw [he,Option.some.injEq] at hLookup
    subst_vars
    have hPackReady : oracleLightDenseSpan live (digitBase+n*a.loc 4) n :=
      fun j hj hN => hLive (hRows (a.loc 4) hStart hEnd j hj hN)
    have hTrack := oracleLightHighZetaPackDigits_initialized hRun (ready := live) (by
      simpa [seedMapArgs,Expr.val,Op.eval,frame,hLoc.1,hLoc.2.2.1] using hPackReady)
    have hCall' := OracleNativeInitializedExec.call (x := 5) (r := live) hArgs
      (by simp [seedMapArgs,OracleNativeExpressionReads]) he hDepth hTrack
    cases hStore with | store ha hv haAddr =>
    cases hInc with | set hIncSafe =>
    let afterStore := insert (rankBase+a.loc 4) live
    have hStore' := OracleNativeInitializedExec.store (r := live) (d := dep) (P := P)
      ha hv haAddr ⟨trivial,trivial⟩ trivial
    have hInserted : insert ((v 1 +' v 4).val ⟨Function.update a.loc 5 (called.loc 0),called.mem⟩)
        live = afterStore := by simp [afterStore,Expr.val,Op.eval,Function.update_of_ne,hLoc.2.1]
    rw [hInserted] at hStore'
    have hOther : initial ⊆ afterStore := hLive.trans (Set.subset_insert ..)
    obtain ⟨final,hTail',hResult⟩ := ihTail (live := afterStore) rfl
      (by simpa [Expr.val,Op.eval,Function.update_of_ne] using hLoc)
      (by simp [Expr.val,Op.eval,Function.update_of_ne]; omega) hOther
    refine ⟨final,.whileTrue hs hOn ⟨trivial,trivial⟩
      (.seq (.seq hCall' hStore') (.set hIncSafe ⟨trivial,trivial⟩)) hTail',?_⟩
    intro i hi hLast
    by_cases hEq : i = a.loc 4
    · subst i
      exact hTail'.keeps (Set.mem_insert _ _)
    · exact hResult i (by simp [Expr.val,Op.eval,Function.update_of_ne]; omega) hLast
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

theorem selectorHighDictionarySeedMap_initialized
    {lim : Limits} {P : Program} {d t pPack : ℕ}
    {a b : State} {ready : Set ℤ}
    (he : P[pPack]? = some selectorHighZetaPackDigitsBody)
    (h : Exec lim P d (selectorHighDictionarySeedMapBody pPack) a b t)
    (hRows : ∀ i : ℤ, 0 ≤ i → i < a.loc 3 →
      oracleLightDenseSpan ready (a.loc 0+a.loc 2*i) (a.loc 2)) :
    ∃ out, OracleNativeInitializedExec lim P d (selectorHighDictionarySeedMapBody pPack) a b t ready out ∧
      oracleLightDenseSpan out (a.loc 1) (a.loc 3) := by
  change Exec lim P d (.seq (.seq (.set 4 (k 0)) (seedMapLoop pPack)) (.set 0 (k 0))) a b t at h
  cases h with | seq hFor hOut =>
  cases hFor with | seq hInit hLoop =>
  cases hInit with | set hInitSafe =>
  cases hOut with | set hOutSafe =>
  obtain ⟨out,hLoop',hSpan⟩ := seedMapLoop_initialized (digitBase := a.loc 0) (rankBase := a.loc 1)
    (n := a.loc 2) (count := a.loc 3) he hLoop rfl
    (by simp [Function.update_of_ne]) (by simp [Expr.val]) Set.Subset.rfl hRows
  refine ⟨out,.seq (.seq (.set hInitSafe trivial) hLoop') (.set hOutSafe trivial),?_⟩
  simpa [oracleLightDenseSpan,Expr.val] using hSpan

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

theorem oracleLightHighDictionaryRawPowers_initialized
    {lim : Limits} {P : Program} {d t pPow : ℕ} {a b : State} {ready : Set ℤ}
    (hPow : P[pPow]? = some powTableBody)
    (h : Exec lim P d (selectorHighDictionaryRawPowersBody pPow) a b t) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighDictionaryRawPowersBody pPow)
      a b t ready final ∧ oracleLightDenseSpan final (a.loc 0) (a.loc 3) ∧
        oracleLightDenseSpan final (a.loc 1) (a.loc 3) ∧ oracleLightDenseSpan final (a.loc 2) (a.loc 4) := by
  unfold selectorHighDictionaryRawPowersBody at h ⊢
  cases h with | seq hA hTail =>
  cases hA with | call hArgsA hCodeA hDepthA hRunA =>
  rw [hPow,Option.some.injEq] at hCodeA
  cases hCodeA
  obtain ⟨rA,hTrackA,hSpanA⟩ := oracleLightPowTable_initialized (r := ready) hRunA
  cases hTail with | seq hB hC =>
  cases hB with | call hArgsB hCodeB hDepthB hRunB =>
  rw [hPow,Option.some.injEq] at hCodeB
  cases hCodeB
  obtain ⟨rB,hTrackB,hSpanB⟩ := oracleLightPowTable_initialized (r := rA) hRunB
  cases hC with | call hArgsC hCodeC hDepthC hRunC =>
  rw [hPow,Option.some.injEq] at hCodeC
  cases hCodeC
  obtain ⟨rC,hTrackC,hSpanC⟩ := oracleLightPowTable_initialized (r := rB) hRunC
  refine ⟨rC,.seq (.call hArgsA (by simp [OracleNativeExpressionReads]) hPow hDepthA hTrackA)
    (.seq (.call hArgsB (by simp [OracleNativeExpressionReads]) hPow hDepthB hTrackB)
      (.call hArgsC (by simp [OracleNativeExpressionReads]) hPow hDepthC hTrackC)),?_,?_,?_⟩
  · intro i hi hf
    have ht : ∀ j : ℤ, 0 ≤ j → j < a.loc 3 → a.loc 0+j ∈ rA := by
      simpa [frame,Expr.val] using hSpanA
    exact hTrackC.keeps (hTrackB.keeps (ht i hi hf))
  · intro i hi hf
    apply hTrackC.keeps
    have ht : ∀ j : ℤ, 0 ≤ j → j < a.loc 3 → a.loc 1+j ∈ rB := by
      simpa [frame,Expr.val,Function.update_of_ne] using hSpanB
    exact ht i hi hf
  · simpa [oracleLightDenseSpan,frame,Expr.val,Function.update_of_ne] using hSpanC

theorem oracleLightHighDictionaryRawRow_initialized
    {lim : Limits} {P : Program} {d t pDecode pDigit pDiv pMod pQuot : ℕ}
    {a b : State} {ready : Set ℤ}
    (hDecode : P[pDecode]? = some (selectorHighOwnerCatalogDecodeBody pDigit))
    (hDigit : P[pDigit]? = some (selectorHighOwnerCatalogDigitBody pDiv))
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hMod : P[pMod]? = some emodBody) (hQuot : P[pQuot]? = some exactQuotientBody)
    (h : Exec lim P d (selectorHighDictionaryRawRowBody pDecode) a b t)
    (hPowers : oracleLightDenseSpan ready (a.loc 8) (a.loc 9))
    (hA : oracleLightDenseSpan ready (a.loc 3) (a.loc 0))
    (hB : oracleLightDenseSpan ready (a.loc 4) (a.loc 0)) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighDictionaryRawRowBody pDecode)
      a b t ready final ∧ oracleLightDenseSpan final (a.loc 10) (a.loc 0+a.loc 0) := by
  unfold selectorHighDictionaryRawRowBody at h ⊢
  cases h with | seq hLeft hRight =>
  cases hLeft with | call hArgA hCodeA hDepthA hRunA =>
  rw [hDecode,Option.some.injEq] at hCodeA
  cases hCodeA
  obtain ⟨rA,hTrackA,hSpanA⟩ := oracleLightHighOwnerCatalogDecode_initialized hDigit hDiv hMod hQuot hRunA
    (by simpa [frame,Expr.val] using hPowers) (by simpa [frame,Expr.val] using hA)
  cases hRight with | call hArgB hCodeB hDepthB hRunB =>
  rw [hDecode,Option.some.injEq] at hCodeB
  cases hCodeB
  have hP' : oracleLightDenseSpan rA (a.loc 8) (a.loc 9) := fun i hi hN => hTrackA.keeps (hPowers i hi hN)
  have hB' : oracleLightDenseSpan rA (a.loc 4) (a.loc 0) := fun i hi hN => hTrackA.keeps (hB i hi hN)
  obtain ⟨rB,hTrackB,hSpanB⟩ := oracleLightHighOwnerCatalogDecode_initialized hDigit hDiv hMod hQuot hRunB
    (by simpa [frame,Expr.val,Function.update_of_ne] using hP')
    (by simpa [frame,Expr.val,Function.update_of_ne] using hB')
  refine ⟨rB,.seq (.call hArgA (by simp [OracleNativeExpressionReads]) hDecode hDepthA hTrackA)
    (.call hArgB (by simp [OracleNativeExpressionReads]) hDecode hDepthB hTrackB),?_⟩
  have hFirst : oracleLightDenseSpan rA (a.loc 10) (a.loc 0) := by
    simpa [frame,Expr.val] using hSpanA
  have hSecond : oracleLightDenseSpan rB (a.loc 10+a.loc 0) (a.loc 0) := by
    simpa [frame,Expr.val,Op.eval,Function.update_of_ne] using hSpanB
  intro i hi hEnd
  by_cases hlt : i < a.loc 0
  · exact hTrackB.keeps (hFirst i hi hlt)
  · have hadd : a.loc 10+a.loc 0+(i-a.loc 0) = a.loc 10+i := by omega
    rw [← hadd]
    exact hSecond (i-a.loc 0) (by omega) (by omega)


private def dictionaryInnerArgs : List Expr :=
  [v 0,v 1,v 11,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10 +' (v 0 +' v 0) *' v 11]

private theorem dictionaryInnerLoop_initialized
    {lim : Limits} {P : Program} {d t pRow pDecode pDigit pDiv pMod pQuot : ℕ}
    {s : Stmt} {a b origin : State} {known ready : Set ℤ}
    (hr : P[pRow]? = some (selectorHighDictionaryRawRowBody pDecode))
    (hc : P[pDecode]? = some (selectorHighOwnerCatalogDecodeBody pDigit))
    (hg : P[pDigit]? = some (selectorHighOwnerCatalogDigitBody pDiv))
    (hd : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (h : Exec lim P d s a b t)
    (hCode : s = .while (v 11 <' v 2)
      (.seq (.call pRow dictionaryInnerArgs 12) (.set 11 (v 11 +' k 1))))
    (hSame : ∀ i, i ≠ 11 → i ≠ 12 → a.loc i = origin.loc i)
    (hKnown : known ⊆ ready)
    (hP : oracleLightDenseSpan known (origin.loc 8) (origin.loc 9))
    (hA : oracleLightDenseSpan known (origin.loc 3) (origin.loc 0))
    (hB : oracleLightDenseSpan known (origin.loc 4) (origin.loc 0)) :
    ∃ final, OracleNativeInitializedExec lim P d s a b t ready final ∧
      ∀ j : ℤ, a.loc 11 ≤ j → j < origin.loc 2 →
        oracleLightDenseSpan final (origin.loc 10+(origin.loc 0+origin.loc 0)*j)
          (origin.loc 0+origin.loc 0) := by
  induction h generalizing ready with
  | @whileFalse _ a _ _ hs hStop =>
    cases hCode
    refine ⟨ready,.whileFalse hs hStop ⟨trivial,trivial⟩,?_⟩
    intro j hj hEnd
    have hStop' : ¬ a.loc 11 < origin.loc 2 := by
      simpa [Cond.Holds,Expr.val,hSame 2 (by decide) (by decide)] using hStop
    omega
  | @whileTrue dep a mid _ _ _ _ _ hs hOn hStep hTail _ ihTail =>
    cases hCode
    have hj : a.loc 11 < origin.loc 2 := by
      simpa [Cond.Holds,Expr.val,hSame 2 (by decide) (by decide)] using hOn
    cases hStep with | seq hCall hInc =>
    cases hCall with | call hArgs hEntry hDepth hRun =>
    rw [hr,Option.some.injEq] at hEntry
    cases hEntry
    obtain ⟨after,hTrack,hSpan⟩ := oracleLightHighDictionaryRawRow_initialized hc hg hd hm hq hRun
      (by simpa [dictionaryInnerArgs,frame,Expr.val,hSame] using (show oracleLightDenseSpan ready (origin.loc 8) (origin.loc 9) from
        fun i hi he => hKnown (hP i hi he)))
      (by simpa [dictionaryInnerArgs,frame,Expr.val,hSame] using (show oracleLightDenseSpan ready (origin.loc 3) (origin.loc 0) from
        fun i hi he => hKnown (hA i hi he)))
      (by simpa [dictionaryInnerArgs,frame,Expr.val,hSame] using (show oracleLightDenseSpan ready (origin.loc 4) (origin.loc 0) from
        fun i hi he => hKnown (hB i hi he)))
    cases hInc with | set hSafe =>
    obtain ⟨final,hTail',hRest⟩ := ihTail (ready := after) rfl
      (by intro i hi h12; simp [Function.update_of_ne,hi,h12,hSame])
      (hKnown.trans hTrack.keeps)
    refine ⟨final,.whileTrue hs hOn ⟨trivial,trivial⟩
      (.seq (.call hArgs (by simp [dictionaryInnerArgs,OracleNativeExpressionReads]) hr hDepth hTrack)
        (.set hSafe ⟨trivial,trivial⟩)) hTail',?_⟩
    intro j hlo hEnd i hi he
    by_cases hj' : j = a.loc 11
    · subst j
      apply hTail'.keeps
      have hCur : oracleLightDenseSpan after (origin.loc 10+(origin.loc 0+origin.loc 0)*a.loc 11)
          (origin.loc 0+origin.loc 0) := by
        simpa [dictionaryInnerArgs,frame,Expr.val,Op.eval,hSame] using hSpan
      exact hCur i hi he
    · exact hRest j (by simp [Expr.val,Op.eval,Function.update_of_ne]; omega) hEnd i hi he
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

theorem oracleLightHighDictionaryRawRowsInner_initialized
    {lim : Limits} {P : Program} {d t pRow pDecode pDigit pDiv pMod pQuot : ℕ}
    {a b : State} {ready : Set ℤ}
    (hr : P[pRow]? = some (selectorHighDictionaryRawRowBody pDecode))
    (hc : P[pDecode]? = some (selectorHighOwnerCatalogDecodeBody pDigit))
    (hg : P[pDigit]? = some (selectorHighOwnerCatalogDigitBody pDiv))
    (hd : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (h : Exec lim P d (selectorHighDictionaryRawRowsInnerBody pRow) a b t)
    (hP : oracleLightDenseSpan ready (a.loc 8) (a.loc 9))
    (hA : oracleLightDenseSpan ready (a.loc 3) (a.loc 0))
    (hB : oracleLightDenseSpan ready (a.loc 4) (a.loc 0)) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighDictionaryRawRowsInnerBody pRow)
      a b t ready final ∧ ∀ j : ℤ, 0 ≤ j → j < a.loc 2 →
        oracleLightDenseSpan final (a.loc 10+(a.loc 0+a.loc 0)*j) (a.loc 0+a.loc 0) := by
  unfold selectorHighDictionaryRawRowsInnerBody Stmt.for at h ⊢
  cases h with | seq hFor hRet =>
  cases hFor with | seq hInit hLoop =>
  cases hInit with | set hSafe =>
  cases hRet with | set hDone =>
  obtain ⟨final,hTrack,hSpan⟩ := dictionaryInnerLoop_initialized hr hc hg hd hm hq hLoop
    rfl (origin := a) (known := ready) (ready := ready)
    (by intro i hi _; simp [Function.update_of_ne,hi]) Set.Subset.rfl hP hA hB
  exact ⟨final,.seq (.seq (.set hSafe trivial) hTrack) (.set hDone trivial),
    by simpa [Expr.val] using hSpan⟩

private def dictionaryOuterArgs : List Expr :=
  [v 0,v 11,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10 +' ((v 0 +' v 0) *' v 2) *' v 11]

private theorem dictionaryOuterLoop_initialized
    {lim : Limits} {P : Program} {d t pInner pRow pDecode pDigit pDiv pMod pQuot : ℕ}
    {s : Stmt} {a b origin : State} {known ready : Set ℤ}
    (hn : P[pInner]? = some (selectorHighDictionaryRawRowsInnerBody pRow))
    (hr : P[pRow]? = some (selectorHighDictionaryRawRowBody pDecode))
    (hc : P[pDecode]? = some (selectorHighOwnerCatalogDecodeBody pDigit))
    (hg : P[pDigit]? = some (selectorHighOwnerCatalogDigitBody pDiv))
    (hd : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (h : Exec lim P d s a b t)
    (hCode : s = .while (v 11 <' v 1)
      (.seq (.call pInner dictionaryOuterArgs 12) (.set 11 (v 11 +' k 1))))
    (hSame : ∀ i, i ≠ 11 → i ≠ 12 → a.loc i = origin.loc i)
    (hKnown : known ⊆ ready)
    (hP : oracleLightDenseSpan known (origin.loc 8) (origin.loc 9))
    (hA : oracleLightDenseSpan known (origin.loc 3) (origin.loc 0))
    (hB : oracleLightDenseSpan known (origin.loc 4) (origin.loc 0)) :
    ∃ final, OracleNativeInitializedExec lim P d s a b t ready final ∧
      ∀ j : ℤ, a.loc 11 ≤ j → j < origin.loc 1 →
        ∀ k : ℤ, 0 ≤ k → k < origin.loc 2 →
          oracleLightDenseSpan final
            (origin.loc 10+((origin.loc 0+origin.loc 0)*origin.loc 2)*j+(origin.loc 0+origin.loc 0)*k)
            (origin.loc 0+origin.loc 0) := by
  induction h generalizing ready with
  | @whileFalse _ a _ _ hs hStop =>
    cases hCode
    refine ⟨ready,.whileFalse hs hStop ⟨trivial,trivial⟩,?_⟩
    intro j hj hEnd
    have hStop' : ¬ a.loc 11 < origin.loc 1 := by
      simpa [Cond.Holds,Expr.val,hSame 1 (by decide) (by decide)] using hStop
    omega
  | @whileTrue dep a mid _ _ _ _ _ hs hOn hStep hTail _ ihTail =>
    cases hCode
    have hj : a.loc 11 < origin.loc 1 := by
      simpa [Cond.Holds,Expr.val,hSame 1 (by decide) (by decide)] using hOn
    cases hStep with | seq hCall hInc =>
    cases hCall with | call hArgs hEntry hDepth hRun =>
    rw [hn,Option.some.injEq] at hEntry
    cases hEntry
    obtain ⟨after,hTrack,hSpan⟩ := oracleLightHighDictionaryRawRowsInner_initialized hr hc hg hd hm hq hRun
      (by simpa [dictionaryOuterArgs,frame,Expr.val,hSame] using (show oracleLightDenseSpan ready (origin.loc 8) (origin.loc 9) from
        fun i hi he => hKnown (hP i hi he)))
      (by simpa [dictionaryOuterArgs,frame,Expr.val,hSame] using (show oracleLightDenseSpan ready (origin.loc 3) (origin.loc 0) from
        fun i hi he => hKnown (hA i hi he)))
      (by simpa [dictionaryOuterArgs,frame,Expr.val,hSame] using (show oracleLightDenseSpan ready (origin.loc 4) (origin.loc 0) from
        fun i hi he => hKnown (hB i hi he)))
    cases hInc with | set hSafe =>
    obtain ⟨final,hTail',hRest⟩ := ihTail (ready := after) rfl
      (by intro i hi h12; simp [Function.update_of_ne,hi,h12,hSame])
      (hKnown.trans hTrack.keeps)
    refine ⟨final,.whileTrue hs hOn ⟨trivial,trivial⟩
      (.seq (.call hArgs (by simp [dictionaryOuterArgs,OracleNativeExpressionReads]) hn hDepth hTrack)
        (.set hSafe ⟨trivial,trivial⟩)) hTail',?_⟩
    intro j hlo hEnd k hk hK i hi he
    by_cases hj' : j = a.loc 11
    · subst j
      apply hTail'.keeps
      have hCur : oracleLightDenseSpan after
          (origin.loc 10+((origin.loc 0+origin.loc 0)*origin.loc 2)*a.loc 11+
            (origin.loc 0+origin.loc 0)*k) (origin.loc 0+origin.loc 0) := by
        have hK' := hSpan k hk
        simpa [dictionaryOuterArgs,frame,Expr.val,Op.eval,hSame] using
          hK' (by simpa [dictionaryOuterArgs,frame,Expr.val,hSame] using hK)
      exact hCur i hi he
    · exact hRest j (by simp [Expr.val,Op.eval,Function.update_of_ne]; omega) hEnd k hk hK i hi he
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

theorem oracleLightHighDictionaryRawRows_initialized
    {lim : Limits} {P : Program} {d t pInner pRow pDecode pDigit pDiv pMod pQuot : ℕ}
    {a b : State} {ready : Set ℤ}
    (hn : P[pInner]? = some (selectorHighDictionaryRawRowsInnerBody pRow))
    (hr : P[pRow]? = some (selectorHighDictionaryRawRowBody pDecode))
    (hc : P[pDecode]? = some (selectorHighOwnerCatalogDecodeBody pDigit))
    (hg : P[pDigit]? = some (selectorHighOwnerCatalogDigitBody pDiv))
    (hd : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (h : Exec lim P d (selectorHighDictionaryRawRowsBody pInner) a b t)
    (hP : oracleLightDenseSpan ready (a.loc 8) (a.loc 9))
    (hA : oracleLightDenseSpan ready (a.loc 3) (a.loc 0))
    (hB : oracleLightDenseSpan ready (a.loc 4) (a.loc 0)) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighDictionaryRawRowsBody pInner)
      a b t ready final ∧ ∀ j : ℤ, 0 ≤ j → j < a.loc 1 → ∀ k : ℤ, 0 ≤ k → k < a.loc 2 →
        oracleLightDenseSpan final (a.loc 10+((a.loc 0+a.loc 0)*a.loc 2)*j+(a.loc 0+a.loc 0)*k)
          (a.loc 0+a.loc 0) := by
  unfold selectorHighDictionaryRawRowsBody Stmt.for at h ⊢
  cases h with | seq hFor hRet =>
  cases hFor with | seq hInit hLoop =>
  cases hInit with | set hSafe =>
  cases hRet with | set hDone =>
  obtain ⟨final,hTrack,hSpan⟩ := dictionaryOuterLoop_initialized hn hr hc hg hd hm hq hLoop
    rfl (origin := a) (known := ready) (ready := ready)
    (by intro i hi _; simp [Function.update_of_ne,hi]) Set.Subset.rfl hP hA hB
  exact ⟨final,.seq (.seq (.set hSafe trivial) hTrack) (.set hDone trivial),
    by simpa [Expr.val] using hSpan⟩




/-- The two nested loops write a single row-major digit tape. -/
theorem oracleLightHighDictionaryRows_flatten
    {ready : Set ℤ} {base stride first second : ℤ} (hSecond : 0 < second)
    (hRows : ∀ i : ℤ, 0 ≤ i → i < first → ∀ j : ℤ, 0 ≤ j → j < second →
      oracleLightDenseSpan ready (base+(stride*second)*i+stride*j) stride) :
    ∀ i : ℤ, 0 ≤ i → i < first*second →
      oracleLightDenseSpan ready (base+stride*i) stride := by
  intro i hi hEnd
  have hQ : 0 ≤ i/second := Int.ediv_nonneg hi hSecond.le
  have hQL : i/second < first := (Int.ediv_lt_iff_lt_mul hSecond).2 hEnd
  have hR := Int.emod_nonneg i hSecond.ne'
  have hRL := Int.emod_lt_of_pos i hSecond
  have hE := Int.emod_add_ediv_mul i second
  have hAddr : base+(stride*second)*(i/second)+stride*(i%second) = base+stride*i := by
    calc
      _ = base+stride*(i%second+second*(i/second)) := by ring
      _ = base+stride*i := congrArg (fun x : ℤ => base+stride*x) (by simpa only [mul_comm second] using hE)
  rw [← hAddr]
  exact hRows (i/second) hQ hQL (i%second) hR hRL




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

/-- A weighted descriptor record has seven freshly initialized words. -/
theorem oracleLightHighOperandRecord_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {ready : Set ℤ}
    (h : Exec lim P d selectorHighOperandRecordBody a b t) :
    ∃ final, OracleNativeInitializedExec lim P d selectorHighOperandRecordBody a b t ready final ∧
      oracleLightDenseSpan final (a.loc 0) 7 := by
  change Exec lim P d (selectorArenaEmit (v 0) 0 ([1,2,3,4,5,6,7].map v)) a b t at h
  obtain ⟨final,ht,hs⟩ := oracleLightArenaEmit_initialized (r := ready) h (by decide)
  exact ⟨final,ht,by simpa [oracleLightDenseSpan,Expr.val] using hs⟩

private def seedDescriptorArgs : List Expr :=
  [v 0 +' k 7 *' v 8,v 9 +' v 4 *' v 2,v 9 +' (k 1 -' v 4) *' v 2,v 2,v 4,v 5,v 6,v 7]

private def seedDescriptorStep (pRecord : ℕ) : Stmt :=
  .set 9 (v 1 +' (v 2 +' v 2) *' v 8) ;;
  .call pRecord seedDescriptorArgs 10

private theorem seedDescriptorLoop_initialized
    {lim : Limits} {P : Program} {d t pRecord : ℕ} {s : Stmt} {a b origin : State}
    {ready : Set ℤ}
    (he : P[pRecord]? = some selectorHighOperandRecordBody)
    (h : Exec lim P d s a b t)
    (hCode : s = .while (v 8 <' v 3) (.seq (seedDescriptorStep pRecord) (.set 8 (v 8 +' k 1))))
    (hLoc : a.loc 0 = origin.loc 0 ∧ a.loc 3 = origin.loc 3) :
    ∃ final, OracleNativeInitializedExec lim P d s a b t ready final ∧
      ∀ j : ℤ, a.loc 8 ≤ j → j < origin.loc 3 →
        oracleLightDenseSpan final (origin.loc 0+7*j) 7 := by
  induction h generalizing ready with
  | @whileFalse _ a _ _ hs hf =>
    cases hCode
    have hStop : ¬ a.loc 8 < origin.loc 3 := by simpa [Cond.Holds,Expr.val,hLoc.2] using hf
    refine ⟨ready,.whileFalse hs hf ⟨trivial,trivial⟩,?_⟩
    intro j hj hEnd
    omega
  | @whileTrue dep a mid _ _ _ _ _ hs hOn hStep hTail _ ihTail =>
    cases hCode
    cases hStep with | seq hFirst hInc =>
    unfold seedDescriptorStep at hFirst
    cases hFirst with | seq hSet hCall =>
    cases hSet with | set hSafe =>
    cases hCall with | call hArgs hC hDepth hRun =>
    rw [he,Option.some.injEq] at hC
    cases hC
    obtain ⟨live,hTrack,hSpan⟩ := oracleLightHighOperandRecord_initialized (ready := ready) hRun
    cases hInc with | set hNext =>
    obtain ⟨final,hTail',hRest⟩ := ihTail (ready := live) rfl
      (by simpa [Function.update_of_ne] using hLoc)
    refine ⟨final,.whileTrue hs hOn ⟨trivial,trivial⟩
      (.seq (.seq (.set hSafe (by simp [OracleNativeExpressionReads]))
        (.call hArgs (by simp [OracleNativeExpressionReads,seedDescriptorArgs]) he hDepth hTrack))
        (.set hNext ⟨trivial,trivial⟩)) hTail',?_⟩
    intro j hlo hend
    by_cases hEq : j = a.loc 8
    · subst j
      intro off ho hb
      apply hTail'.keeps
      have hS : oracleLightDenseSpan live (origin.loc 0+7*a.loc 8) 7 := by
        simpa [frame,Expr.val,Op.eval,seedDescriptorArgs,Function.update_of_ne,hLoc.1] using hSpan
      exact hS off ho hb
    · exact hRest j (by simp [Expr.val,Op.eval,Function.update_of_ne]; omega) hend
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

theorem oracleLightHighDictionaryRawDescriptors_initialized
    {lim : Limits} {P : Program} {d t pRecord : ℕ} {a b : State} {ready : Set ℤ}
    (he : P[pRecord]? = some selectorHighOperandRecordBody)
    (h : Exec lim P d (selectorHighDictionaryRawDescriptorsBody pRecord) a b t) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighDictionaryRawDescriptorsBody pRecord)
      a b t ready final ∧ ∀ j : ℤ, 0 ≤ j → j < a.loc 3 →
        oracleLightDenseSpan final (a.loc 0+7*j) 7 := by
  unfold selectorHighDictionaryRawDescriptorsBody Stmt.for at h ⊢
  cases h with | seq hFirst hRet =>
  cases hFirst with | seq hSet hLoop =>
  cases hSet with | set hSafe =>
  cases hRet with | set hDone =>
  obtain ⟨final,hTrack,hSpan⟩ := seedDescriptorLoop_initialized he hLoop rfl
    (origin := a) (ready := ready) (by simp [Function.update_of_ne])
  exact ⟨final,.seq (.seq (.set hSafe trivial) hTrack) (.set hDone trivial),
    by simpa [Expr.val] using hSpan⟩


private def seedReadExpressions : List Expr := (List.range 7).map (fun i => M (v 3 +' k i))

def oracleLightSeedDescriptorState (mem : ℕ → ℤ) (base row : ℤ) : State :=
  ⟨frame ((List.range 7).map fun (i : ℕ) => mem (base+7*row+(i : ℤ)).toNat),mem⟩





private def seedScatterArgs : List Expr := [v 3,v 5,v 0 +' M (v 4 +' v 5)]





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
open Light ThreeSumApsp APSP.PriceCertificate









end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light ThreeSumApsp APSP.PriceCertificate





end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F1b `dict`, seed: the descriptors with a word-sized context

The legacy `selectorHighDictionaryRawDescriptors_meets` with `ctx ≤ lim.space` weakened to
`ctx ≤ lim.word` (it is only used to bound the record words).
-/


namespace APSPResearch
open Light

set_option maxHeartbeats 1600000 in
theorem selectorHighDictionaryRawDescriptors_meets_w
    {lim : Limits} {P : Program} {d entry pRecord rows digits L count powers ctx : ℕ}
    {μ : ℕ → ℤ} (right : Bool) (run : ℤ)
    (he : P[entry]? = some (selectorHighDictionaryRawDescriptorsBody pRecord))
    (hRecord : P[pRecord]? = some selectorHighOperandRecordBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 7 ≤ lim.word)
    (hRows : rows+7*count ≤ lim.space) (hDigits : digits+(L+L)*count ≤ lim.space)
    (hL : ((L+L : ℕ) : ℤ) ≤ lim.word) (hRun : |run| ≤ lim.word)
    (hPowers : powers ≤ lim.space) (hCtx : (ctx : ℤ) ≤ lim.word) :
    Meets lim P entry d [rows,digits,L,count,walshLocatorBitWord right,run,powers,ctx] μ
      (selectorHighDictionaryRawDescriptorsTime count)
      (fun ret out => ret = 0 ∧
        (∀ i < count, Seg out (rows+7*i)
          (walshWeightedReadWords (selectorHighDictionaryRawNormalPtr right digits L i)
            (selectorHighDictionaryRawOppositePtr right digits L i) L right run powers ctx)) ∧
        SameOutside μ out rows (7*count)) := by
  let val (i : ℕ) := walshWeightedReadWords (selectorHighDictionaryRawNormalPtr right digits L i)
    (selectorHighDictionaryRawOppositePtr right digits L i) L right run powers ctx
  let inv (seen : ℕ) (mem : ℕ → ℤ) :=
    (∀ i < seen, Seg mem (rows+7*i) (val i)) ∧ SameOutside μ mem rows (7*count)
  have hCountW : (count : ℤ) ≤ lim.word := by omega
  have hRunW := abs_le.mp hRun
  have hBit : |walshLocatorBitWord right| ≤ lim.word := by
    cases right <;> simp [walshLocatorBitWord] <;> omega
  have hBitW := abs_le.mp hBit
  apply Meets.of_body he
  unfold selectorHighDictionaryRawDescriptorsBody selectorHighDictionaryRawDescriptorsTime
  refine Ends.next (count*(selectorHighOperandRecordTime+95)+12)
    (Ends.forScratch [9,10] inv count (selectorHighOperandRecordTime+85)
      ⟨by simp,fun _ _ => rfl⟩ ?_ ?_ ?_ (by simp) (by simp) hCountW ?_) ?_
  · intro j loc mem hj invJ
    let base := digits+(L+L)*j
    have hDigitEnd := Nat.mul_le_mul_left (L+L) (Nat.succ_le_of_lt hj)
    rw [Nat.mul_succ] at hDigitEnd
    have hProductW : (((L+L)*j : ℕ) : ℤ) ≤ lim.word := by omega
    have hProductZ : ((L : ℤ)+L)*j ≤ lim.word := by exact_mod_cast hProductW
    have hProductNonneg : 0 ≤ ((L : ℤ)+L)*j := by positivity
    have hBaseW : (base : ℤ) ≤ lim.word := by unfold base; omega
    have hBaseZ : (digits : ℤ)+((L : ℤ)+L)*j ≤ lim.word := by exact_mod_cast hBaseW
    have hEndW : (base : ℤ)+L ≤ lim.word := by unfold base; omega
    have hEndZ : (digits : ℤ)+((L : ℤ)+L)*j+L ≤ lim.word := by
      exact_mod_cast (show ((digits+(L+L)*j+L : ℕ) : ℤ) ≤ lim.word by omega)
    light_set (base : ℤ) using base,Nat.cast_add,Nat.cast_mul
    have hWord : ∀ x ∈ val j, |x| ≤ lim.word := by
      unfold val walshWeightedReadWords selectorHighDictionaryRawNormalPtr selectorHighDictionaryRawOppositePtr
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [abs_of_nonneg (Int.natCast_nonneg _)]
        cases right
        · exact hBaseW
        · change ((base+L : ℕ) : ℤ) ≤ lim.word
          exact_mod_cast hEndW
      · rw [abs_of_nonneg (Int.natCast_nonneg _)]
        cases right
        · change ((base+L : ℕ) : ℤ) ≤ lim.word
          exact_mod_cast hEndW
        · exact hBaseW
      · simp; omega
      · exact hBit
      · exact hRun
      · simp; omega
      · simp; omega
    refine Ends.callTo (selectorHighOperandRecord_meets (d := d+1) right run hRecord
      (show rows+7*j+7 ≤ lim.space by omega) hSpace hWord) ?_ ?_ hDepth (by light_time)
    · rintro ret out ⟨hSeg,hFrame⟩
      refine ⟨?_,fun z hz => (hFrame z (by unfold Outside at *; omega)).trans (invJ.2 z hz)⟩
      intro i hi
      by_cases h : i = j
      · subst i
        exact hSeg
      · have hEarlier : i < j := by omega
        apply (invJ.1 i hEarlier).congr
        intro k hk
        have hLen : (val i).length = 7 := rfl
        rw [hLen] at hk
        exact hFrame _ (Or.inl (by omega))
    · cases right <;>
        light_side [val,base,walshWeightedReadWords,walshLocatorBitWord,
          selectorHighDictionaryRawNormalPtr,selectorHighDictionaryRawOppositePtr,
          Nat.cast_add,Nat.cast_mul]
  · intro _ _ h
    exact Ends.setTo 0 ⟨rfl,h.1,h.2⟩ (by light_side) (by light_time)
  · intros
    light_side
  · light_time
  · light_time

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 geometry, p9 `driver`: the query-word table of the descriptor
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

/-- `qwTab` of the descriptor (`dsc+7`), with the letters of the query words. -/
theorem h2q3g9_nat {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {e : D.I ≃ Fin (h2QSites x hp)} {mem : ℕ → ℤ} {live : Set ℤ} {dsc r₀ : ℕ}
    (h : H2ADictNat D e mem live dsc r₀) :
    ∃ qw : ℕ, mem (dsc+7) = qw ∧ ((dsc+7 : ℕ) : ℤ) ∈ live ∧ dsc+9 ≤ r₀ ∧
      qw+h2QReqs x hp*h2QSites x hp ≤ r₀ ∧
      oracleLightDenseSpan live qw ((h2QReqs x hp*h2QSites x hp : ℕ) : ℤ) ∧
      ∀ z : Fin (h2QReqs x hp), ∀ j < h2QSites x hp,
        mem (qw+z.val*h2QSites x hp+j) = (h2q3gWord D e z j : ℤ) := by
  letI := D.ord
  obtain ⟨nG, siteTab, capTab, reqTab, jobTab, qwTab, widTab, eG, hSeg, hd, hdf, hmono, hpos, hsite,
    hcap, hreq, hqw, hwid, b1, d1, b2, d2, b3, d3, b4, d4, b5, d5, b6, d6, hrest⟩ := h
  refine ⟨qwTab, h2q3gk4_seg_get hSeg (i := 7) (by simp), ?_, hdf, b6, by simpa using d6, ?_⟩
  · have := hd 7 (by positivity) (by norm_num); simpa using this
  · intro z j hj
    have := hqw z (e.symm ⟨j, hj⟩)
    simp only [Equiv.apply_symm_apply] at this
    simp only [h2q3gWord, dif_pos hj]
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
# H2 / Q3 geometry, p9 `driver`: from the tail post to `H2Q3GRes`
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

/-- Raising the frontier of the descriptor. -/
theorem h2q3g9_nat_raise {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {e : D.I ≃ Fin (h2QSites x hp)} {mem : ℕ → ℤ} {live : Set ℤ} {dsc fr fr' : ℕ}
    (h : H2ADictNat D e mem live dsc fr) (hle : fr ≤ fr') : H2ADictNat D e mem live dsc fr' := by
  letI := D.ord
  obtain ⟨nG, siteTab, capTab, reqTab, jobTab, qwTab, widTab, eG, hSeg, hd, hdf, hmono, hpos, hsite,
    hcap, hreq, hqw, hwid, b1, d1, b2, d2, b3, d3, b4, d4, b5, d5, b6, d6, hrest⟩ := h
  exact ⟨nG, siteTab, capTab, reqTab, jobTab, qwTab, widTab, eG, hSeg, hd, hdf.trans hle, hmono, hpos,
    hsite, hcap, hreq, hqw, hwid, b1.trans hle, d1, b2.trans hle, d2, b3.trans hle, d3, b4.trans hle,
    d4, b5.trans hle, d5, b6.trans hle, d6, hrest⟩

/-- The old formats on the new memory. -/
theorem h2q3g9_old (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) {lim : Limits} {x : OracleInst}
    [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem mem' : ℕ → ℤ} {live live' : Set ℤ}
    {o : H2Q3GObj x hp} (hrec : o.Rec Q ps lim hn source plan b hb mem live)
    (hbelow : ∀ z < o.fr₀, mem' z = mem z) (hlive : live ⊆ live') {rc : ℕ} (hrc : o.fr₀ ≤ rc) :
    H2ADictAt ps o.D lim hn source plan b hb mem' live' o.ra o.fra ∧
    H2ADictNat o.D o.e mem' live' o.dsc rc ∧ H2ADictCellCap o.D mem' rc ∧
    selectorLowFullFoldCutoff (mid x hp) ≤ o.D.anchor+1 ∧
    (h2Regular Q.N (foldedScratchOracleTask.pars x) → H2MDictPack Q.U Q.Cp Q.Cs Q.η o.D) := by
  obtain ⟨hseg, hdense, hfra, hr3, hAt, hNat, hCap, hcut, hPack⟩ := hrec
  refine ⟨hAt.frame (fun z hz => hbelow z (by omega)) hlive, ?_, ?_, hcut, hPack⟩
  · exact h2q3g9_nat_raise (hNat.frame (fun z hz => hbelow z (by omega)) hlive) (by omega)
  · obtain ⟨c1, c2, c3⟩ := hCap
    refine ⟨by omega, fun j hj => ?_, c3⟩
    rw [hbelow _ (by have := hj; omega)]
    exact c2 j hj

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 geometry, p9 `driver`: the result `H2Q3GRes` from the tail post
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

theorem h2q3g9_res (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) {lim : Limits} {x : OracleInst}
    [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ}
    {o : H2Q3GObj x hp} (hrec : o.Rec Q ps lim hn source plan b hb mem live)
    {σ σ' : State} {r r' : Set ℤ} (wd : ℕ → ℕ → ℕ)
    (hbelow : ∀ y, y < o.fr₀ → σ'.mem y = mem y) (hlive : live ⊆ r')
    (hwd : ∀ z : Fin (h2QReqs x hp), wd z.val = h2q3gWord o.D o.e z)
    (hP : h2q3g9TailPost C (h2QSites x hp) (h2QReqs x hp) (2*mid x hp)
      (h2q3gPlan C Q.F x.n (h2QSites x hp)).F (h2q3gPlan C Q.F x.n (h2QSites x hp)).T
      (h2q3gPlan C Q.F x.n (h2QSites x hp)).L (h2q3gPlan C Q.F x.n (h2QSites x hp)).nmax
      o.ra o.dsc o.fr₀ wd σ σ' r r') :
    let pl := h2q3gPlan C Q.F x.n (h2QSites x hp)
    H2Q3GRes C Q ps o lim hn source plan b hb σ'.mem r'
      (o.fr₀+15+pl.T*h2QSites x hp+h2QReqs x hp+pl.T*pl.F*(pl.L+2))
      (o.fr₀+15+pl.T*h2QSites x hp+h2QReqs x hp+pl.T*pl.F*(pl.L+2)+4) := by
  unfold H2Q3GRes H2Q3GTabsAt
  dsimp only
  generalize h2q3gPlan C Q.F x.n (h2QSites x hp) = pl at hP ⊢
  obtain ⟨l0, hb0, hs, hseg, hdh, hrow, hdr, hpick, hdp, hunit, hdu, m0, m1, m2, m3, hmem⟩ := hP
  have hr3 := hrec.2.2.2.1
  have hfra := hrec.2.2.1
  obtain ⟨hAt, hNat, hCap, hcut, hPack⟩ := h2q3g9_old C Q ps hrec hbelow hlive
    (rc := o.fr₀+15+pl.T*h2QSites x hp+h2QReqs x hp+pl.T*pl.F*(pl.L+2)) (by omega)
  refine ⟨o.fr₀, ?_, ?_, by omega, by omega, hAt, hNat, hCap, hcut, hPack,
    o.fr₀+15, o.fr₀+15+pl.T*h2QSites x hp, o.fr₀+15+pl.T*h2QSites x hp+h2QReqs x hp,
    hseg, hdh, by omega, ?_, ?_, ?_, by omega, ?_, by omega, ?_, by omega, ?_⟩
  · intro i hi
    have hi4 : i < 4 := by simpa using hi
    interval_cases i
    · simpa using m0
    · simpa using m1
    · simpa using m2
    · simpa using m3
  · exact h2q3g9_dense_of_mem hmem
  · intro τ hτ i hi
    exact hrow τ hτ i hi
  · intro z
    rw [hpick z.val z.2, hwd z]
  · intro τ hτ f hf k hk
    exact hunit τ hτ f hf k hk
  · simpa using hdr
  · exact hdp
  · simpa using hdu

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 geometry, p9 `driver`: the key theorem (whole body)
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

theorem h2q3g9_nmax_le (C : MixCert) (F₀ n S : ℕ) : (h2q3gPlan C F₀ n S).nmax ≤ S := by
  unfold h2q3gPlan
  dsimp only
  split_ifs
  · exact k4_nmax_le _ _
  · exact le_rfl

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 16000000 in
theorem h2q3g9_key (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) (cp cw ck cu : ℕ) (A : H2Q3GAddr)
    (hPl : H2Q3GPlanSpec C Q ps cp A P) (hRows : H2Q3GRowsSpec cw A P)
    (hK : H2Q3GPickSpec ck A P) (hU : H2Q3GUnitsSpec C cu A P)
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
    {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} {o : H2Q3GObj x hp}
    (hrec : o.Rec Q ps lim hn source plan b hb mem live) (hS : Std lim)
    (hd : d+h2q3gDepth Q.F ≤ lim.depth) (hsp : o.fr₀+h2q3gCells C Q.F x hp ≤ lim.space)
    (hword : ((h2q3gW C x : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d (h2q3g9Body A) ⟨frame [(b : ℤ),(o.r₀ : ℤ),(o.fr₀ : ℤ)], mem⟩ live
      (100+((cp*h2q3gPlanTime Q.F (h2QSites x hp) x.n+20)+
        (200+(100+(200+(((cw*h2q3gRowsTime (h2QSites x hp) (h2q3gPlan C Q.F x.n (h2QSites x hp)).F
          (h2q3gPlan C Q.F x.n (h2QSites x hp)).T+20)+
        ((h2QReqs x hp*(ck*h2q3gPickTime (h2QSites x hp) (h2q3gPlan C Q.F x.n (h2QSites x hp)).F
          (h2q3gPlan C Q.F x.n (h2QSites x hp)).T+80)+20)+
        ((cu*h2q3gUnitsTime (2*mid x hp) (h2q3gPlan C Q.F x.n (h2QSites x hp)).F
          (h2q3gPlan C Q.F x.n (h2QSites x hp)).L (h2q3gPlan C Q.F x.n (h2QSites x hp)).T+20)+100)))))))))
      (fun σ' r' => ∃ rc : ℕ, σ'.loc 0 = rc ∧ o.fr₀ ≤ rc ∧ rc+4 ≤ o.fr₀+h2q3gCells C Q.F x hp ∧
        σ'.mem rc = ((rc+4 : ℕ) : ℤ) ∧ ((rc : ℕ) : ℤ) ∈ r' ∧ (∀ z < o.fr₀, σ'.mem z = mem z) ∧
        H2Q3GRes C Q ps o lim hn source plan b hb σ'.mem r' rc (rc+4)) := by
  have hw := hS.space_le
  have hc := hS.const_le
  have hsw : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq => le_trans (by exact_mod_cast hq) hw
  have hrec' := hrec
  obtain ⟨hseg0, hdense0, hfra, hr3, hAt, hNat, hCap, hcut, hPack⟩ := hrec'
  obtain ⟨qw, mq, lq, hd9, hqwR, hdqw, hwd⟩ := h2q3g9_nat hNat
  obtain ⟨hS0, hF1, hFS, hFQ, hT, hLs, hW1, hW2⟩ := h2q3g9_nums C Q ps hrec
  have hnmS := h2q3g9_nmax_le C Q.F x.n (h2QSites x hp)
  have hm1 : mem (o.r₀+1) = o.ra := h2q3gk4_seg_get hseg0 (i := 1) (by simp)
  have hm2 : mem (o.r₀+2) = o.dsc := h2q3gk4_seg_get hseg0 (i := 2) (by simp)
  have hl1 : ((o.r₀+1 : ℕ) : ℤ) ∈ live := by
    have := hdense0 1 (by norm_num) (by norm_num); simpa using this
  have hl2 : ((o.r₀+2 : ℕ) : ℤ) ∈ live := by
    have := hdense0 2 (by norm_num) (by norm_num); simpa using this
  have hraf : o.ra+6 ≤ o.fra := by
    obtain ⟨ctx, -, -, -, -, hrb, hbf, -⟩ := hAt; omega
  unfold h2q3gCells at hsp
  dsimp only at hsp
  set pl := h2q3gPlan C Q.F x.n (h2QSites x hp) with hpl
  have hd0 := hd
  unfold h2q3gDepth at hd
  have hdF : d+11+pl.F ≤ lim.depth := by omega
  have hRW : h2q3gRowWs (h2QSites x hp) pl.F = 4*(h2QSites x hp+1)*(pl.F+1)+64 := rfl
  have hPW : h2q3gPickWs pl.F = 4*(pl.F+1)+64 := rfl
  have hPlW : h2q3gPlanWs = 64 := rfl
  have hspace : o.fr₀+79 ≤ lim.space := by omega
  obtain ⟨σ0, hσ0⟩ : ∃ σ0 : State, σ0 = ⟨frame [(b : ℤ),(o.r₀ : ℤ),(o.fr₀ : ℤ)], mem⟩ := ⟨_, rfl⟩
  have e1 : σ0.loc 1 = o.r₀ := by simp [hσ0, frame]
  have e2 : σ0.loc 2 = o.fr₀ := by simp [hσ0, frame]
  have e0m : σ0.mem = mem := by simp [hσ0]
  rw [← hσ0]
  unfold h2q3g9Body
  refine IEnds.ngkSeq 100 _ (h2q3g9Rd1_run (σ := σ0) (r := live) (r₀ := o.r₀) (ra := o.ra)
    (dsc := o.dsc) (qw := qw) hS e1 (by rw [e0m]; exact hm1) hl1 (by rw [e0m]; exact hm2) hl2
    (by rw [e0m]; exact mq) lq (by simp only [max_lt_iff]; omega)) ?_
  rintro σ1 r1 ⟨f1, fm1, hr1, a3, a4, a5⟩
  have hr1' : live = r1 := hr1.symm
  subst hr1'
  have g1 : σ1.loc 1 = o.r₀ := by rw [f1 1 (by omega) (by omega) (by omega)]; exact e1
  have g2 : σ1.loc 2 = o.fr₀ := by rw [f1 2 (by omega) (by omega) (by omega)]; exact e2
  refine IEnds.ngkSeq (cp*h2q3gPlanTime Q.F (h2QSites x hp) x.n+20) _
    (h2q3g9_plan_stage C Q ps cp A hPl hrec hS (by rw [fm1, e0m]) g1 g2 hd0 hspace hword) ?_
  rintro σ2 r2 ⟨fp, smp, hlp, hdenp, hsegp⟩
  obtain ⟨wd, hwdd⟩ : ∃ wd : ℕ → ℕ → ℕ, wd = fun z j =>
      if hz : z < h2QReqs x hp then h2q3gWord o.D o.e ⟨z, hz⟩ j else 0 := ⟨_, rfl⟩
  have hwd' : ∀ z : Fin (h2QReqs x hp), wd z.val = h2q3gWord o.D o.e z := by
    intro z; funext j; simp [hwdd, z.2]
  have h2' : σ2.loc 2 = o.fr₀ := by rw [fp 2 (by omega)]; exact g2
  have h3' : σ2.loc 3 = o.ra := by rw [fp 3 (by omega)]; exact a3
  have h4' : σ2.loc 4 = o.dsc := by rw [fp 4 (by omega)]; exact a4
  have h5' : σ2.loc 5 = qw := by rw [fp 5 (by omega)]; exact a5
  have hmm : ∀ y, y < o.fr₀ → σ2.mem y = mem y := fun y hy =>
    smp y ⟨Or.inl (by omega), Or.inl (by omega)⟩
  have hqw' : ∀ z < h2QReqs x hp, ∀ j < h2QSites x hp,
      σ2.mem (qw+z*h2QSites x hp+j) = (wd z j : ℤ) := by
    intro z hz j hj
    have := h2q3_idx_lt hz hj
    rw [hmm _ (by omega)]
    have := hwd ⟨z, hz⟩ j hj
    simpa [hwdd, hz] using this
  have hsegp' : Seg σ2.mem (o.fr₀+7) [(h2QSites x hp : ℤ),(h2QReqs x hp : ℤ),((2*mid x hp : ℕ) : ℤ),
      (x.n : ℤ),(pl.F : ℤ),(pl.T : ℤ),(pl.L : ℤ),(pl.nmax : ℤ)] := hsegp
  refine (h2q3g9_tail C cw ck cu A hRows hK hU wd hS h2' h3' h4' h5' hsegp' hdenp hF1 hT hLs hnmS
    (le_trans (by exact_mod_cast hW1) hword) (le_trans (by exact_mod_cast hW2) hword) (by omega)
    (hsw _ (by omega)) (hsw _ (by omega)) hdF (h2q3_dense_mono hlp hdqw) (by omega) hqw').mono (by omega) ?_
  rintro σ' r' hP
  have hP' := hP
  obtain ⟨l0, hb0, hs, hseg', hdh, hrow, hdr, hpick, hdp, hunit, hdu, m0, m1, m2, m3, hmem⟩ := hP
  have hbelow : ∀ y, y < o.fr₀ → σ'.mem y = mem y := fun y hy => by rw [hb0 y hy, hmm y hy]
  have hlive' : live ⊆ r' := hlp.trans hs
  refine ⟨o.fr₀+15+pl.T*h2QSites x hp+h2QReqs x hp+pl.T*pl.F*(pl.L+2), l0, by omega, (by unfold h2q3gCells; dsimp only; simp only [← hpl]; omega), m0,
    ?_, hbelow, h2q3g9_res C Q ps hrec wd hbelow hlive' hwd' hP'⟩
  simpa using hmem 0 (by norm_num)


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
# H2 / Q3 geometry, p9 `driver`: cost, the specification and the part

`h2q3g_p9_driver_done` (c = cp+cw+ck+cu+800).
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

theorem h2q3g9_cost (cp cw ck cu PT RT PK UT R S : ℕ) :
    100+((cp*PT+20)+(200+(100+(200+(((cw*RT+20)+((R*(ck*PK+80)+20)+((cu*UT+20)+100)))))))) ≤
      (cp+cw+ck+cu+800)*(PT+RT+(R+1)*(PK+1)+UT+R+S+8+1) := by
  have h1 : cp*PT ≤ cp*(PT+RT+(R+1)*(PK+1)+UT+R+S+8+1) := Nat.mul_le_mul_left _ (by omega)
  have h2 : cw*RT ≤ cw*(PT+RT+(R+1)*(PK+1)+UT+R+S+8+1) := Nat.mul_le_mul_left _ (by omega)
  have h3 : cu*UT ≤ cu*(PT+RT+(R+1)*(PK+1)+UT+R+S+8+1) := Nat.mul_le_mul_left _ (by omega)
  have h4 : R*(ck*PK+80) ≤ ck*(PT+RT+(R+1)*(PK+1)+UT+R+S+8+1) + 80*(PT+RT+(R+1)*(PK+1)+UT+R+S+8+1) := by
    have e1 : R*(ck*PK) ≤ ck*((R+1)*(PK+1)) := by nlinarith [Nat.zero_le (ck*R), Nat.zero_le (ck*PK), Nat.zero_le ck, Nat.zero_le (ck*R*PK)]
    have e2 : R*80 ≤ 80*(PT+RT+(R+1)*(PK+1)+UT+R+S+8+1) := by omega
    have e3 : ck*((R+1)*(PK+1)) ≤ ck*(PT+RT+(R+1)*(PK+1)+UT+R+S+8+1) := Nat.mul_le_mul_left _ (by omega)
    nlinarith
  nlinarith [Nat.zero_le (PT+RT+(R+1)*(PK+1)+UT+R+S+8+1)]

section

variable {P : Program}

theorem h2q3g9_spec (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) (cp cw ck cu : ℕ) (A : H2Q3GAddr)
    (hP : P[A.driver]? = some (h2q3g9Body A)) (hPl : H2Q3GPlanSpec C Q ps cp A P)
    (hRows : H2Q3GRowsSpec cw A P) (hK : H2Q3GPickSpec ck A P) (hU : H2Q3GUnitsSpec C cu A P) :
    H2Q3GDriverSpec C Q ps (cp+cw+ck+cu+800) A P := by
  intro lim d x _ hp hn source plan b hb mem live o hRec hS hd hroom hword
  refine ⟨h2q3g9Body A, hP, ?_⟩
  have key := h2q3g9_key C Q ps cp cw ck cu A hPl hRows hK hU hRec hS hd hroom hword
  obtain ⟨σ', t, r', hexec, ht, rc, l0, h1, h2, h3, h4, h5, hres⟩ := key
  refine ⟨σ', t, r', rc, ht.trans ?_, hexec, l0, h1, h2, h3, h4, h5, hres⟩
  have hc := h2q3g9_cost cp cw ck cu (h2q3gPlanTime Q.F (h2QSites x hp) x.n)
    (h2q3gRowsTime (h2QSites x hp) (h2q3gPlan C Q.F x.n (h2QSites x hp)).F
      (h2q3gPlan C Q.F x.n (h2QSites x hp)).T)
    (h2q3gPickTime (h2QSites x hp) (h2q3gPlan C Q.F x.n (h2QSites x hp)).F
      (h2q3gPlan C Q.F x.n (h2QSites x hp)).T)
    (h2q3gUnitsTime (2*mid x hp) (h2q3gPlan C Q.F x.n (h2QSites x hp)).F
      (h2q3gPlan C Q.F x.n (h2QSites x hp)).L (h2q3gPlan C Q.F x.n (h2QSites x hp)).T)
    (h2QReqs x hp) (h2QSites x hp)
  unfold h2q3gWork
  dsimp only
  refine le_trans (le_of_eq ?_) (le_trans hc (le_of_eq ?_))
  · ring
  · ring

end

/-- The driver part. -/
def h2q3g9Part (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) (cp cw ck cu : ℕ) :
    H2Q3GPart 1 (fun A _ => A.driver)
      (fun A P => H2Q3GPlanSpec C Q ps cp A P ∧ H2Q3GRowsSpec cw A P ∧ H2Q3GPickSpec ck A P ∧
        H2Q3GUnitsSpec C cu A P)
      (H2Q3GDriverSpec C Q ps (cp+cw+ck+cu+800)) where
  lib A := [h2q3g9Body A]
  len := 1
  hlen _ := rfl
  ent := ![0]
  spec := by
    intro A P base hown hinst hneed
    have hA : A.driver = base := by simpa using hown 0
    have hP : P[A.driver]? = some (h2q3g9Body A) := by
      rw [hA]; simpa using hinst 0 (by simp)
    obtain ⟨n0, n1, n2, n3⟩ := hneed
    exact h2q3g9_spec C Q ps cp cw ck cu A hP n0 n1 n2 n3

/-- (G9, M) -/
theorem h2q3g_p9_driver_done : stub_pi% @h2q3g_p9_driver.stmt :=
  fun C Q ps cp cw ck cu => ⟨cp+cw+ck+cu+800, ⟨h2q3g9Part C Q ps cp cw ck cu⟩⟩

end
end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `incid`, I2 `ireq` (`h2q3nik_`): the pure rows of one class code

The rows of the code `code` of request `z`: the product of the per-unit item lists with the header
`[τ, code, tag]`. They are exactly the route descriptors of the request with that code.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section


theorem nikp_prod_cons (l : List (List ℤ)) (ls : List (List (List ℤ))) :
    h2Q3NProd [] (l :: ls) = l.flatMap fun it => (h2Q3NProd [] ls).map fun rest => it ++ rest := by
  simp [h2Q3NProd]

theorem nikp_prod_mem : ∀ (ls : List (List (List ℤ))) (kw : List ℤ),
    kw ∈ h2Q3NProd [] ls ↔ ∃ ws : List (List ℤ), List.Forall₂ (fun w l => w ∈ l) ws ls ∧
      kw = ws.flatten
  | [], kw => by
    simp [h2Q3NProd]
  | l :: ls, kw => by
    rw [nikp_prod_cons]
    simp only [List.mem_flatMap, List.mem_map, nikp_prod_mem ls]
    constructor
    · rintro ⟨it, hit, rest, ⟨ws, hws, rfl⟩, rfl⟩
      exact ⟨it :: ws, List.Forall₂.cons hit hws, by simp⟩
    · rintro ⟨ws, hws, rfl⟩
      cases hws with
      | cons h1 h2 => exact ⟨_, h1, _, ⟨_, h2, rfl⟩, by simp⟩

theorem nikp_prod_nodup : ∀ ls : List (List (List ℤ)), (∀ l ∈ ls, l.Nodup) →
    (∀ l ∈ ls, ∀ it ∈ l, it.length = 2) → (h2Q3NProd [] ls).Nodup
  | [], _, _ => by simp [h2Q3NProd]
  | l :: ls, hn, hw => by
    rw [nikp_prod_cons, List.nodup_flatMap]
    have ih := nikp_prod_nodup ls (fun l' h => hn l' (by simp [h])) (fun l' h => hw l' (by simp [h]))
    refine ⟨fun it hit => ?_, ?_⟩
    · exact ih.map (fun a b h => List.append_cancel_left h)
    · have hl := hn l (by simp)
      refine hl.imp_of_mem (fun {a b} ha hb hab => ?_)
      show List.Disjoint _ _
      rw [List.disjoint_left]
      intro z hz hz'
      simp only [List.mem_map] at hz hz'
      obtain ⟨r1, -, rfl⟩ := hz
      obtain ⟨r2, -, h2⟩ := hz'
      have la := hw l (by simp) a ha
      have lb := hw l (by simp) b hb
      have := List.append_inj h2 (by omega)
      exact hab this.1.symm

theorem nikp_prod_mem_fin {F : ℕ} (items : Fin F → List (List ℤ)) (kw : List ℤ) :
    kw ∈ h2Q3NProd [] (List.ofFn items) ↔
      ∃ kws : Fin F → List ℤ, (∀ f, kws f ∈ items f) ∧ kw = (List.finRange F).flatMap kws := by
  rw [nikp_prod_mem]
  constructor
  · rintro ⟨ws, hws, rfl⟩
    have hlen : ws.length = F := by simpa using hws.length_eq
    refine ⟨fun f => ws[f.val]'(by omega), fun f => ?_, ?_⟩
    · have := List.forall₂_iff_get.1 hws
      obtain ⟨-, h⟩ := this
      have := h f.val (by omega) (by simp)
      simpa using this
    · have : (List.finRange F).map (fun f : Fin F => ws[f.val]'(by omega)) = ws := by
        apply List.ext_getElem <;> simp [hlen]
      rw [List.flatMap_def, this]
  · rintro ⟨kws, hk, rfl⟩
    refine ⟨List.ofFn kws, ?_, ?_⟩
    · rw [List.forall₂_iff_get]
      refine ⟨by simp, fun i h1 h2 => ?_⟩
      simpa using hk ⟨i, by simpa using h1⟩
    · rw [List.ofFn_eq_map, List.flatMap_def]

/-- The route descriptors of request `z` with class code `code`. -/
def nikRteC {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp)
    (z : Fin (h2QReqs x hp)) (code : ℕ) (e : List ℤ) : Prop :=
  h2Q3NRte o z e ∧ e.getD 1 0 = (code : ℤ)

/-- The header of a code's rows. -/
def nikHdr {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp)
    (z : Fin (h2QReqs x hp)) (code : ℕ) : List ℤ :=
  [((o.tau z).val : ℤ), (code : ℤ), ((o.D.request z : ℕ) : ℤ)]

/-- The rows of a code from the per-unit item lists. -/
def nikRows {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp)
    (z : Fin (h2QReqs x hp)) (code : ℕ) (items : Fin o.F → List (List ℤ)) : List (List ℤ) :=
  (h2Q3NProd [] (List.ofFn items)).map (nikHdr o z code ++ ·)

/-- The item list of unit `f` from the routed word list. -/
def nikItemsOf {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp)
    (z : Fin (h2QReqs x hp)) (c : (o.G.fam (o.tau z)).Cls) (f : Fin o.F)
    (ls : List (Word ((o.G.fam (o.tau z)).U f).n)) : List (List ℤ) :=
  match (o.act (o.tau z) c f).prefixIdx (o.G.qword (o.tau z) (o.D.query z) f) with
  | none => []
  | some p => ls.map fun ω => [(p.val : ℤ), (h2Q3WordCode ω : ℤ)]

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp)


theorem nik_code_rte_lt (hNC : ∀ τ, h2Q3NC (o.G.fam τ) ≤ o.NC) (z : Fin (h2QReqs x hp))
    (e : List ℤ) (h : h2Q3NRte o z e) : ∃ code < o.NC, e.getD 1 0 = (code : ℤ) := by
  obtain ⟨c, hv, p, ω, rfl, -⟩ := h
  refine ⟨h2Q3ClsCode _ c, lt_of_lt_of_le (h2q3s7c_clsCode_lt (o.G.fam (o.tau z)) c)
    (hNC _), ?_⟩
  simp [h2Q3NDescW]


theorem nik_rows_spec (z : Fin (h2QReqs x hp)) (c : (o.G.fam (o.tau z)).Cls)
    (hv : (o.G.fam (o.tau z)).ValidCls o.D.anchor c)
    (ls : ∀ f : Fin o.F, List (Word ((o.G.fam (o.tau z)).U f).n))
    (hls : ∀ (f : Fin o.F) p,
      (o.act (o.tau z) c f).prefixIdx (o.G.qword (o.tau z) (o.D.query z) f) = some p →
      (ls f).Nodup ∧ ∀ ω, ω ∈ ls f ↔ ω ∈ o.smp (o.tau z) c f p ∧
        (o.act (o.tau z) c f).RouteOK ((o.G.fam (o.tau z)).clsρ c f) p
          (o.G.qword (o.tau z) (o.D.query z) f) ω) :
    (nikRows o z (h2Q3ClsCode _ c) (fun f => nikItemsOf o z c f (ls f))).Nodup ∧
    (∀ e ∈ nikRows o z (h2Q3ClsCode _ c) (fun f => nikItemsOf o z c f (ls f)),
      e.length = 3+2*o.F) ∧
    ∀ e, e ∈ nikRows o z (h2Q3ClsCode _ c) (fun f => nikItemsOf o z c f (ls f)) ↔
      nikRteC o z (h2Q3ClsCode _ c) e := by
  classical
  have hmem : ∀ e, e ∈ nikRows o z (h2Q3ClsCode _ c) (fun f => nikItemsOf o z c f (ls f)) ↔
      ∃ kws : Fin o.F → List ℤ, (∀ f, kws f ∈ nikItemsOf o z c f (ls f)) ∧
        e = nikHdr o z (h2Q3ClsCode _ c) ++ (List.finRange o.F).flatMap kws := by
    intro e
    simp only [nikRows, List.mem_map, nikp_prod_mem_fin]
    constructor
    · rintro ⟨r, ⟨kws, hk, rfl⟩, rfl⟩; exact ⟨kws, hk, rfl⟩
    · rintro ⟨kws, hk, rfl⟩; exact ⟨_, ⟨kws, hk, rfl⟩, rfl⟩
  have hdescW : ∀ (pv ωv : Fin o.F → ℤ), h2Q3NDescW o.F (o.D.request z) (o.tau z).val
      (h2Q3ClsCode _ c) pv ωv = nikHdr o z (h2Q3ClsCode _ c) ++
        (List.finRange o.F).flatMap fun f => [pv f, ωv f] := fun pv ωv => rfl
  refine ⟨?_, ?_, ?_⟩
  · -- nodup
    unfold nikRows
    refine List.Nodup.map (fun a b h => List.append_cancel_left h) ?_
    refine nikp_prod_nodup _ ?_ ?_
    · intro l hl
      obtain ⟨f, rfl⟩ := List.mem_ofFn.1 hl
      unfold nikItemsOf
      split
      · exact List.nodup_nil
      · rename_i p hp'
        exact (hls f p hp').1.map (fun a b h => by
          have : h2Q3WordCode a = h2Q3WordCode b := by simpa using congrArg (fun l => l.getD 1 0) h
          exact h2q3s2a_code_inj a b this)
    · intro l hl it hit
      obtain ⟨f, rfl⟩ := List.mem_ofFn.1 hl
      unfold nikItemsOf at hit
      split at hit
      · simp at hit
      · simp only [List.mem_map] at hit
        obtain ⟨ω, -, rfl⟩ := hit
        rfl
  · intro e he
    rw [hmem] at he
    obtain ⟨kws, hk, rfl⟩ := he
    have : ∀ f, (kws f).length = 2 := by
      intro f
      have := hk f
      unfold nikItemsOf at this
      split at this
      · simp at this
      · simp only [List.mem_map] at this
        obtain ⟨ω, -, h⟩ := this
        rw [← h]; rfl
    simp [nikHdr, List.length_flatMap, this]
    omega
  · intro e
    rw [hmem]
    constructor
    · rintro ⟨kws, hk, rfl⟩
      have hex : ∀ f, ∃ (p : (o.act (o.tau z) c f).Pre) (ω : Word ((o.G.fam (o.tau z)).U f).n),
          (o.act (o.tau z) c f).prefixIdx (o.G.qword (o.tau z) (o.D.query z) f) = some p ∧
          ω ∈ ls f ∧ kws f = [(p.val : ℤ), (h2Q3WordCode ω : ℤ)] := by
        intro f
        have := hk f
        unfold nikItemsOf at this
        split at this
        · simp at this
        · rename_i p hp'
          simp only [List.mem_map] at this
          obtain ⟨ω, hω, h⟩ := this
          exact ⟨p, ω, hp', hω, h.symm⟩
      choose p ω hp' hω hk' using hex
      refine ⟨⟨c, hv, p, ω, ?_, fun f => ⟨hp' f, ((hls f (p f) (hp' f)).2 (ω f)).1 (hω f)⟩⟩, ?_⟩
      · rw [hdescW]
        congr 1
        exact List.flatMap_congr (fun f _ => hk' f)
      · simp [nikHdr]
    · rintro ⟨⟨c', hv', p, ω, he, hcond⟩, hcode⟩
      have hcc : h2Q3ClsCode _ c' = h2Q3ClsCode _ c := by
        rw [he] at hcode
        simp [h2Q3NDescW] at hcode
        exact_mod_cast hcode
      have hcc' : c' = c := by
        rw [← h2Q3S_clsOf_code_done _ c', hcc, h2Q3S_clsOf_code_done]
      subst hcc'
      refine ⟨fun f => [(p f).val, (h2Q3WordCode (ω f) : ℤ)], fun f => ?_, ?_⟩
      · obtain ⟨h1, h2, h3⟩ := hcond f
        unfold nikItemsOf
        rw [h1]
        simp only [List.mem_map]
        exact ⟨ω f, ((hls f (p f) h1).2 (ω f)).2 ⟨h2, h3⟩, rfl⟩
      · rw [he, hdescW]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `incid`, I2 `ireq` (`h2q3nik_`): the rows of all codes

The rows of the codes in increasing order are the route descriptors of the request, duplicate-free.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp)

/-- A descriptor of a code whose class is invalid does not exist. -/
theorem nik_rtec_invalid (z : Fin (h2QReqs x hp)) (code : ℕ)
    (hinv : ¬ (o.G.fam (o.tau z)).ValidCls o.D.anchor (h2Q3ClsOf (o.G.fam (o.tau z)) code))
    (e : List ℤ) : ¬ nikRteC o z code e := by
  rintro ⟨⟨c, hv, p, ω, he, -⟩, hcode⟩
  apply hinv
  have hcc : h2Q3ClsCode _ c = code := by
    rw [he] at hcode
    simp [h2Q3NDescW] at hcode
    exact_mod_cast hcode
  rw [← hcc, h2Q3S_clsOf_code_done]
  exact hv

/-- The class of a code below `NC` has that code. -/
theorem nik_code_cls (hNC : ∀ τ, (o.G.fam τ).nmax = o.nmax ∧ (o.G.fam τ).L = o.L)
    (hNC' : o.NC = (o.nmax+1)^(o.F*(o.L+1))) (z : Fin (h2QReqs x hp)) (code : ℕ)
    (hc : code < o.NC) :
    h2Q3ClsCode _ (h2Q3ClsOf (o.G.fam (o.tau z)) code) = code :=
  h2q3s7a_clsCode_clsOf _ _ (by rw [(hNC _).1, (hNC _).2, ← hNC']; exact hc)

theorem nik_rows_valid (hNC : ∀ τ, (o.G.fam τ).nmax = o.nmax ∧ (o.G.fam τ).L = o.L)
    (hNC' : o.NC = (o.nmax+1)^(o.F*(o.L+1))) (z : Fin (h2QReqs x hp)) (code : ℕ)
    (hc : code < o.NC)
    (hv : (o.G.fam (o.tau z)).ValidCls o.D.anchor (h2Q3ClsOf (o.G.fam (o.tau z)) code))
    (ls : ∀ f : Fin o.F, List (Word ((o.G.fam (o.tau z)).U f).n))
    (hls : ∀ (f : Fin o.F) p,
      (o.act (o.tau z) (h2Q3ClsOf (o.G.fam (o.tau z)) code) f).prefixIdx
        (o.G.qword (o.tau z) (o.D.query z) f) = some p →
      (ls f).Nodup ∧ ∀ ω, ω ∈ ls f ↔
        ω ∈ o.smp (o.tau z) (h2Q3ClsOf (o.G.fam (o.tau z)) code) f p ∧
        (o.act (o.tau z) (h2Q3ClsOf (o.G.fam (o.tau z)) code) f).RouteOK
          ((o.G.fam (o.tau z)).clsρ (h2Q3ClsOf (o.G.fam (o.tau z)) code) f) p
          (o.G.qword (o.tau z) (o.D.query z) f) ω) :
    (nikRows o z code (fun f => nikItemsOf o z (h2Q3ClsOf (o.G.fam (o.tau z)) code) f (ls f))).Nodup ∧
    (∀ e ∈ nikRows o z code (fun f => nikItemsOf o z (h2Q3ClsOf (o.G.fam (o.tau z)) code) f (ls f)),
      e.length = 3+2*o.F) ∧
    ∀ e, e ∈ nikRows o z code (fun f => nikItemsOf o z (h2Q3ClsOf (o.G.fam (o.tau z)) code) f (ls f)) ↔
      nikRteC o z code e := by
  have := nik_rows_spec o z (h2Q3ClsOf (o.G.fam (o.tau z)) code) hv ls hls
  rwa [nik_code_cls o hNC hNC' z code hc] at this

/-- The rows of the codes below `NC`, concatenated. -/
theorem nik_acc (hNC : ∀ τ, h2Q3NC (o.G.fam τ) ≤ o.NC) (z : Fin (h2QReqs x hp))
    (rows : ℕ → List (List ℤ)) (hn : ∀ code < o.NC, (rows code).Nodup)
    (hm : ∀ code < o.NC, ∀ e, e ∈ rows code ↔ nikRteC o z code e) :
    ((List.range o.NC).flatMap rows).Nodup ∧
    (∀ e, e ∈ (List.range o.NC).flatMap rows ↔ h2Q3NRte o z e) ∧
    ((List.range o.NC).flatMap rows).length = h2Q3NRCnt o z := by
  have hnd : ((List.range o.NC).flatMap rows).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun code hc => hn code (List.mem_range.1 hc), ?_⟩
    refine (List.nodup_range).imp_of_mem (fun {a b} ha hb hab => ?_)
    show List.Disjoint _ _
    rw [List.disjoint_left]
    intro e h1 h2
    have h1' := (hm a (List.mem_range.1 ha) e).1 h1
    have h2' := (hm b (List.mem_range.1 hb) e).1 h2
    exact hab (by have := h1'.2.symm.trans h2'.2; exact_mod_cast this)
  have hmem : ∀ e, e ∈ (List.range o.NC).flatMap rows ↔ h2Q3NRte o z e := by
    intro e
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨code, hc, he⟩
      exact ((hm code (List.mem_range.1 hc) e).1 he).1
    · intro h
      obtain ⟨code, hc, hcode⟩ := nik_code_rte_lt o hNC z e h
      exact ⟨code, List.mem_range.2 hc, (hm code hc e).2 ⟨h, hcode⟩⟩
  refine ⟨hnd, hmem, ?_⟩
  classical
  have hset : {e | h2Q3NRte o z e} = ↑((List.range o.NC).flatMap rows).toFinset := by
    ext e; simp [hmem]
  unfold h2Q3NRCnt
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `incid`, I2 `ireq` (`h2q3nik_`): the workspace layout of `icode`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- The addresses of the workspace of one request, from `ws` (digits `dg = ws`). -/
structure NikLay (F L S P5 ws : ℕ) where
  uA : ℕ
  scA : ℕ
  qbA : ℕ
  mkA : ℕ
  ibA : ℕ
  capA : ℕ
  tabA : ℕ
  hdrA : ℕ
  hu : uA = ws + F*(L+1)
  hsc : scA = uA + L*3 + 14
  hqb : qbA = scA + S + L + 8
  hmk : mkA = qbA + S*F*2
  hib : ibA = mkA + P5
  hcap : capA = (P5 + P5*P5)*2
  htab : tabA = ibA + F*capA
  hhdr : hdrA = tabA + F*2

/-- The layout of the workspace as a function. -/
def nikLayOf (F L S P5 ws : ℕ) : NikLay F L S P5 ws where
  uA := ws + F*(L+1)
  scA := ws + F*(L+1) + L*3 + 14
  qbA := ws + F*(L+1) + L*3 + 14 + S + L + 8
  mkA := ws + F*(L+1) + L*3 + 14 + S + L + 8 + S*F*2
  ibA := ws + F*(L+1) + L*3 + 14 + S + L + 8 + S*F*2 + P5
  capA := (P5 + P5*P5)*2
  tabA := ws + F*(L+1) + L*3 + 14 + S + L + 8 + S*F*2 + P5 + F*((P5 + P5*P5)*2)
  hdrA := ws + F*(L+1) + L*3 + 14 + S + L + 8 + S*F*2 + P5 + F*((P5 + P5*P5)*2) + F*2
  hu := rfl
  hsc := rfl
  hqb := rfl
  hmk := rfl
  hib := rfl
  hcap := rfl
  htab := rfl
  hhdr := rfl

/-- The layout fits the workspace. -/
theorem NikLay.fits {F L S P5 ws : ℕ} (A : NikLay F L S P5 ws) (hP5 : P5 = 5^S) :
    A.hdrA + 3 ≤ ws + (F*(L+1)+(11+3*(L+1))+(S+L+8)+F*(2*S)+F*(2*(5^S+25^S))+5^S+2*F+16) := by
  have h25 : (25:ℕ)^S = P5*P5 := by rw [hP5, ← mul_pow]; norm_num
  rw [A.hhdr, A.htab, A.hib, A.hmk, A.hqb, A.hsc, A.hu, A.hcap, h25, ← hP5]
  have e1 : S*F*2 = F*(2*S) := by ring
  have e2 : F*((P5 + P5*P5)*2) = F*(2*(P5+P5*P5)) := by ring
  rw [e1, e2]
  omega

/-- The workspace of a unit's query data lies between `sc` and `mk`. -/
theorem NikLay.qa_le {F L S P5 ws f : ℕ} (A : NikLay F L S P5 ws) (hf : f < F) :
    A.qbA + f*(S*2) + S*2 ≤ A.mkA := by
  have : (f+1)*(S*2) ≤ F*(S*2) := Nat.mul_le_mul_right _ hf
  have e : S*F*2 = F*(S*2) := by ring
  have e' : (f+1)*(S*2) = f*(S*2)+S*2 := by ring
  have h1 := A.hmk
  omega

/-- The item list of unit `f`. -/
theorem NikLay.ib_le {F L S P5 ws f : ℕ} (A : NikLay F L S P5 ws) (hf : f < F) :
    A.ibA + f*A.capA + A.capA ≤ A.tabA := by
  have : (f+1)*A.capA ≤ F*A.capA := Nat.mul_le_mul_right _ hf
  have e' : (f+1)*A.capA = f*A.capA+A.capA := by ring
  have h1 := A.htab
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
# H2 / Q3, owners `incid`, I2 `ireq` (`h2q3nik_`): the standing hypotheses and their numeric facts
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- The hypotheses of `ireq`, as one bundle (memory `mem0`, live set `live0`). -/
structure NikB (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)
    (lim : Limits) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp)
    (z : Fin (h2QReqs x hp)) (mem0 : ℕ → ℤ) (live0 : Set ℤ) (g ws out : ℕ) : Prop where
  env : H2Q3NEnv C Q Nb M ε ps lim o mem0 live0
  glob : H2Q3SGlobAt C o.G o.sel o.NC mem0 live0 g (g+(10+o.T*o.F))
  hfr : o.fr₀ ≤ g
  hws : g+(10+o.T*o.F) ≤ ws
  hout : ws+h2Q3NIWs o ≤ out
  hsp : out ≤ lim.space
  hstd : Std lim
  hw1 : ((h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) o.L : ℕ) : ℤ) ≤ lim.word
  hw2 : ((((x.n+h2QSites x hp+2)^2 : ℕ) : ℤ) ≤ lim.word)

/-- Numeric facts of a record. -/
structure NikNum {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (o : H2Q3NObj C x hp) : Prop where
  hF0 : 0 < o.F
  hFS : o.F ≤ h2QSites x hp
  hT0 : 0 < o.T
  hLn : ∀ τ, (o.G.fam τ).L = o.L ∧ (o.G.fam τ).nmax = o.nmax
  hsum : ∀ τ, ∑ f, ((o.G.fam τ).U f).n = h2QSites x hp
  hnS : ∀ τ f, ((o.G.fam τ).U f).n ≤ h2QSites x hp
  hNCd : ∀ τ, h2Q3NC (o.G.fam τ) ≤ o.NC
  hNCe : o.NC = (o.nmax+1)^(o.F*(o.L+1))
  hSG : ∀ τ c f p, (o.smp τ c f p).length ≤
    5^((o.G.fam τ).U f).n+5^((o.G.fam τ).U f).n*5^((o.G.fam τ).U f).n
  hNC1 : o.NC ≤ x.n+h2QSites x hp+1

theorem nik_num {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ}
    {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} (o : H2Q3NObj C x hp)
    (h : o.Rec Q Nb M ε ps lim hn source plan b hb mem live) : NikNum o := by
  obtain ⟨hF, hFS, hT, hL, -, hNC1, -, hnS⟩ := h2q3nik_atoms o h
  obtain ⟨-, -, -, hsum, hLn⟩ := h2q3nsm_base_facts o h
  obtain ⟨-, -, -, -, r5, -, -, r8, r9⟩ := h
  obtain ⟨polTab, entTab, -, -, -, p4, -⟩ := r5
  exact ⟨hF, hFS, hT, hLn, hsum, hnS, p4, r9, r8.2.1, hNC1⟩

/-- The standing facts persist when memory changes only above `fr₀`. -/
theorem NikB.frame {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
    {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {o : H2Q3NObj C x hp}
    {z : Fin (h2QReqs x hp)} {mem0 mem : ℕ → ℤ} {live0 live : Set ℤ} {g ws out : ℕ}
    (hB : NikB C Q Nb M ε ps lim o z mem0 live0 g ws out)
    (hSame : ∀ y < ws, mem y = mem0 y) (hLive : live0 ⊆ live) :
    NikB C Q Nb M ε ps lim o z mem live g ws out := by
  obtain ⟨⟨hn, source, plan, b, hb, hRec⟩, hg, h1, h2, h3, h4, h5, h6, h7⟩ := hB
  refine ⟨⟨hn, source, plan, b, hb, h2q3ngk_rec_frame o hRec (fun y hy => hSame y (by omega)) hLive⟩,
    h2q3s7c_globAt_frame C hg (fun y hy => hSame y (by omega)) hLive le_rfl, h1, h2, h3, h4, h5, h6, h7⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `incid`, I2 `ireq` (`h2q3nik_`): register-state combinators

Straight-line call-free segments (`smIEnds`), calls with a relational postcondition, tests, and
a signed load, all on `SlSt` states (registers are naturals).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ}

/-- A call-free segment. -/
theorem nikSeg (hB : (B : ℤ) ≤ lim.word) (l : List Sm) (s : SlSt) (r0 : Set ℤ) (hr : s.r ⊆ r0)
    (h : smOk nikE0 lim P d B l s) :
    IEnds lim P d (smStmt l) s.σ r0 (smCost nikE0 l s) fun σ' r' =>
      σ' = (smRun nikE0 l s).σ ∧ (smRun nikE0 l s).r ⊆ r' :=
  smIEnds nikE0 hB l s r0 hr h

/-- The state after a call, as a register state. -/
def nikAfter (s : SlSt) (x : ℕ) (ret : ℤ) (μ' : ℕ → ℤ) (r' : Set ℤ) : SlSt :=
  ⟨Function.update s.ρ x ret.toNat, μ', r'⟩

theorem nikAfter_σ (s : SlSt) (x : ℕ) (ret : ℤ) (μ' : ℕ → ℤ) (r' : Set ℤ) (h : 0 ≤ ret) :
    (⟨Function.update s.σ.loc x ret, μ'⟩ : State) = (nikAfter s x ret μ' r').σ := by
  have : ret = ((ret.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg h).symm
  simp only [nikAfter, SlSt.σ, State.mk.injEq, and_true]
  conv_lhs => rw [this]
  exact update_σ_loc s x _

/-- A call, with its result in register `x`. -/
theorem nikCallS (hB : (B : ℤ) ≤ lim.word) {s : SlSt} {r : Set ℤ} (hr : s.r ⊆ r) {p x : ℕ}
    {args : List Expr} {T' : ℕ} {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop} {Q : State → Set ℤ → Prop}
    (hargs : ∀ e ∈ args, slRok s.ρ B e) (hd : d < lim.depth) (Tc : ℕ)
    (hp : IMeets lim P p (d+1) (args.map fun e => (slEv s.ρ e : ℤ)) s.μ r T' R)
    (hT : (args.map Expr.cost).sum+2+T' ≤ Tc)
    (h : ∀ ret μ' r', R ret μ' r' → Q ⟨Function.update s.σ.loc x ret, μ'⟩ r') :
    IEnds lim P d (.call p args x) s.σ r Tc Q := by
  have hσ : ∀ y, s.σ.loc y = (s.ρ y : ℤ) := fun y => rfl
  refine IEnds.call (args := args) (vals := args.map fun e => (slEv s.ρ e : ℤ)) hp
    (fun e he => (slEsr (r := r) hσ hB e (hargs e he)).1) ?_
    (fun e he => (slEsr (r := r) hσ hB e (hargs e he)).2.2) hd hT h
  refine List.map_congr_left fun e he => ?_
  exact (slEsr (r := r) hσ hB e (hargs e he)).2.1


/-- A call whose result is junk: the register is reset to `0` at once. -/
theorem nikCallZ (hB : (B : ℤ) ≤ lim.word) {s : SlSt} {r : Set ℤ} (hr : s.r ⊆ r) {p x : ℕ}
    {args : List Expr} {T' : ℕ} {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop} {s₂ : Stmt}
    {Q : State → Set ℤ → Prop}
    (hargs : ∀ e ∈ args, slRok s.ρ B e) (hd : d < lim.depth) (Tc Tr : ℕ)
    (hp : IMeets lim P p (d+1) (args.map fun e => (slEv s.ρ e : ℤ)) s.μ r T' R)
    (hT : (args.map Expr.cost).sum+2+T' ≤ Tc) (hB1 : 1 ≤ B)
    (h : ∀ ret μ' r', R ret μ' r' →
      IEnds lim P d s₂ (nikAfter s x 0 μ' r').σ r' Tr Q) :
    IEnds lim P d (.call p args x ;; (.set x (k 0) ;; s₂)) s.σ r (Tc+(2+Tr)) Q := by
  refine IEnds.seq Tc (nikCallS hB hr hargs hd Tc hp hT (Q := fun σ' r' =>
    ∃ ret μ'', R ret μ'' r' ∧ σ' = ⟨Function.update s.σ.loc x ret, μ''⟩) (fun ret μ' r' hR => ⟨ret, μ', hR, rfl⟩)) ?_ (by omega)
  rintro σ' r' ⟨ret, μ', hR, rfl⟩
  have hB1' : (1 : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hB1) hB
  refine IEnds.seq 2 (IEnds.set (Q := fun σ'' r'' => σ'' = (nikAfter s x 0 μ' r').σ ∧ r'' = r')
      (by simp [Expr.Safe]; omega) trivial (by simp [Expr.cost])
      (by
        refine ⟨?_, rfl⟩
        simp only [nikAfter, SlSt.σ, State.mk.injEq, and_true, Expr.val, Function.update_idem]
        funext y; by_cases hy : y = x <;> simp [Function.update_apply, hy])) ?_ (by omega)
  rintro σ'' r'' ⟨rfl, rfl⟩
  exact (h ret μ' r'' hR).mono (by omega) (fun _ _ h => h)

/-- A test on registers. -/
theorem nikIteS (hB : (B : ℤ) ≤ lim.word) {s : SlSt} {r : Set ℤ} (c : Cn) (hc : c.ok s.ρ B)
    {s₁ s₂ : Stmt} {T₁ T₂ T : ℕ} {Q : State → Set ℤ → Prop}
    (h₁ : c.b s.ρ = true → IEnds lim P d s₁ s.σ r T₁ Q)
    (h₂ : c.b s.ρ = false → IEnds lim P d s₂ s.σ r T₂ Q) (hT : c.cost+1+max T₁ T₂ ≤ T) :
    IEnds lim P d (.ite c.cond s₁ s₂) s.σ r T Q := by
  have hσ : ∀ y, s.σ.loc y = (s.ρ y : ℤ) := fun y => rfl
  obtain ⟨hs, hrd, hh⟩ := Cn.iends_ite (r := r) c hB hσ hc
  refine IEnds.ite hs hrd (fun ht => ?_) (fun ht => ?_) (by rw [Cn.cond_cost]; omega)
  · refine (h₁ (hh.mp ht)).mono ?_ (fun _ _ h => h)
    rw [Cn.cond_cost]; omega
  · have : c.b s.ρ = false := by
      cases hb : c.b s.ρ
      · rfl
      · exact absurd (hh.mpr hb) ht
    refine (h₂ this).mono ?_ (fun _ _ h => h)
    rw [Cn.cond_cost]; omega

/-- A signed load `x := M[a]+1` (a natural, `0` for the value `-1`). -/
theorem nikLdP (hB : (B : ℤ) ≤ lim.word) (x : ℕ) (a : Expr) (s : SlSt) (r0 : Set ℤ)
    (hr : s.r ⊆ r0) (ha : slRok s.ρ B a) (hlt : slEv s.ρ a < lim.space)
    (hmem : ((slEv s.ρ a : ℕ) : ℤ) ∈ s.r) (hge : -1 ≤ s.μ (slEv s.ρ a))
    (hle : s.μ (slEv s.ρ a) + 1 ≤ B) (hB1 : 1 ≤ B) :
    IEnds lim P d (.set x (M a +' k 1)) s.σ r0 (a.cost+4) fun σ' r' =>
      σ' = (⟨Function.update s.ρ x (s.μ (slEv s.ρ a) + 1).toNat, s.μ, s.r⟩ : SlSt).σ ∧ s.r ⊆ r' := by
  have hσ : ∀ y, s.σ.loc y = (s.ρ y : ℤ) := fun y => rfl
  have hw : (B : ℤ) ≤ lim.word := hB
  have hae := slEsr (r := r0) hσ hB a ha
  have hv : (M a +' k 1).val s.σ = s.μ (slEv s.ρ a) + 1 := by
    simp only [Expr.val, Op.eval, hae.2.1, Int.toNat_natCast]; rfl
  have hB1' : (1 : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hB1) hB
  have hsafe : (M a +' k 1).Safe lim s.σ := by
    refine ⟨⟨hae.1, ?_⟩, ?_, ?_⟩
    · rw [hae.2.1]; exact ⟨by positivity, by exact_mod_cast hlt⟩
    · simpa [Expr.Safe] using hB1'
    · have : (Op.add).eval ((M a).val s.σ) ((k 1).val s.σ) = s.μ (slEv s.ρ a) + 1 := hv
      rw [this, abs_le]; constructor <;> omega
  refine IEnds.set hsafe ⟨⟨hae.2.2, ?_⟩, trivial⟩ (by simp [Expr.cost]) ?_
  · rw [hae.2.1]; exact hr hmem
  · refine ⟨?_, hr⟩
    simp only [SlSt.σ, State.mk.injEq, and_true]
    have hv' : Expr.val ⟨fun x => (s.ρ x : ℤ), s.μ⟩ (M a +' k 1) = s.μ (slEv s.ρ a) + 1 := hv
    rw [hv']
    funext y
    by_cases hy : y = x
    · subst hy; simp [Function.update_apply]; omega
    · simp [Function.update_apply, hy]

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
# H2 / Q3, owners `incid`, I2 `ireq` (`h2q3nik_`): the programs

`icode(r0, g, z, ws, out, code, τ, tag, S, P5)` writes the rows of one class code at `out` and
returns their number; `ireq(r0, g, z, ws, out)` hoists `qunit`, loops over the codes and sums.

`icode` registers: `0 r0 / result`, `1 g`, `2 z`, `3 ws = dg`, `4 out`, `5 code`, `6 τ`, `7 tag`,
`8 S`, `9 P5`, `10 F`, `11 L`, `12 smpT`, `13 pre`, `14 NC`, `15 u`, `16 sc`, `17 qb`, `18 mk`,
`19 ib`, `20 cap`, `21 tab`, `22 hdr`, `23, 24` call results, `25 f`, `26 .. 36` unit temporaries.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- The reads and the layout of `icode`. -/
def nikIPre : List Sm :=
  [.ld 10 (v 1 +' k 1), .ld 11 (v 1 +' k 2), .ld 12 (v 0 +' k 6), .ld 13 (v 0 +' k 4),
   .ld 14 (v 1 +' k 4), .set 15 (v 3 +' v 10 *' (v 11 +' k 1)),
   .set 16 (v 15 +' v 11 *' k 3 +' k 14), .set 17 (v 16 +' v 8 +' v 11 +' k 8),
   .set 18 (v 17 +' v 8 *' v 10 *' k 2), .set 19 (v 18 +' v 9),
   .set 20 ((v 9 +' v 9 *' v 9) *' k 2), .set 21 (v 19 +' v 10 *' v 20),
   .set 22 (v 21 +' v 10 *' k 2), .st (v 22) (v 6), .st (v 22 +' k 1) (v 5),
   .st (v 22 +' k 2) (v 7)]

/-- The unit-loop body. -/
def nikUPre : List Sm := [.ld 27 (v 15 +' k 3), .set 29 (v 21 +' v 25 *' k 2)]

def nikUNone : List Sm := [.st (v 29) (k 0), .st (v 29 +' k 1) (k 0)]

def nikUFound1 : List Sm :=
  [.set 28 (v 28 -' k 1), .ld 30 (v 12 +' (v 6 *' v 14 +' v 5) *' v 10 +' v 25),
   .set 31 (v 30 +' v 28 *' k 2), .ld 32 (v 31), .ld 33 (v 31 +' k 1),
   .set 34 (v 17 +' v 25 *' v 8 *' k 2), .set 35 (v 19 +' v 25 *' v 20)]

def nikUFound2 : List Sm := [.st (v 29) (v 35), .st (v 29 +' k 1) (v 36)]

/-- The pre-table read `p+1`. -/
def nikUP : Stmt := .set 28 (M (v 13 +' (v 2 *' v 10 +' v 25) *' (v 11 +' k 1) +' v 27) +' k 1)

def nikUBody (cx ir : ℕ) : Stmt :=
  .call cx [v 1, v 6, v 5, v 25, v 15, v 16, v 3] 26 ;; .set 26 (k 0) ;; smStmt nikUPre ;; nikUP ;;
  .ite (Cn.eq (v 28) (k 0)).cond (smStmt nikUNone)
    (smStmt nikUFound1 ;; .call ir [v 15, v 34, v 32, v 33, v 28, v 18, v 35] 36 ;;
      smStmt nikUFound2)

/-- `icode`. -/
def nikIcode (cd va cx ir pr : ℕ) : Stmt :=
  smStmt nikIPre ;; .call cd [v 1, v 6, v 5, v 3] 23 ;; .set 23 (k 0) ;; .call va [v 1, v 6, v 5, v 3] 24 ;;
  .ite (Cn.eq (v 24) (k 1)).cond
    (.for 25 (v 10) (nikUBody cx ir) ;; .call pr [v 10, v 21, v 22, k 3, k 2, v 4] 0)
    (.set 0 (k 0))

/-- `ireq`. -/
def nikIreqPre : List Sm :=
  [.ld 5 (v 0 +' k 1), .ld 6 (v 5 +' k 2), .ld 7 (v 5 +' k 3), .ld 8 (v 7 +' k 5),
   .ld 9 (v 8 +' v 2), .ld 10 (v 6 +' k 5), .ld 11 (v 10 +' v 2), .ld 12 (v 6),
   .ld 13 (v 1 +' k 1), .ld 14 (v 1 +' k 2), .ld 15 (v 1 +' k 4)]

def nikIreqLay : List Sm :=
  [.set 17 (v 3 +' v 13 *' (v 14 +' k 1) +' v 14 *' k 3 +' k 14 +' v 12 +' v 14 +' k 8),
   .set 20 (k 0), .set 21 (v 4)]

def nikIreqStep : List Sm :=
  [.set 21 (v 21 +' v 19 *' (v 13 *' k 2 +' k 3)), .set 20 (v 20 +' v 19)]

def nikIreq (qu ic pw : ℕ) : Stmt :=
  smStmt nikIreqPre ;; .call pw [v 12] 16 ;; smStmt nikIreqLay ;;
  .for 18 (v 13) (.call qu [v 0, v 2, v 18, v 17 +' v 18 *' v 12 *' k 2] 19 ;; .set 19 (k 0)) ;;
  .for 22 (v 15) (.call ic [v 0, v 1, v 2, v 3, v 21, v 22, v 9, v 11, v 12, v 16] 19 ;;
    smStmt nikIreqStep) ;;
  smStmt [.set 0 (v 20)]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `incid`, I2 `ireq` (`h2q3nik_`): the unit-loop invariant of `icode`

After `j` units of the code `code` of request `z`: the registers of the prelude, memory unchanged
outside the workspace, the header, the digits, the unit query data, and the item lists of units
`< j` with their table entries.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp)
  (z : Fin (h2QReqs x hp)) (mem0 : ℕ → ℤ) (live0 : Set ℤ) (g ws out code smpA preA : ℕ)
  (lay : NikLay o.F o.L (h2QSites x hp) (5^(h2QSites x hp)) ws)

/-- The registers of `icode` after the prelude. -/
def NikIReg (s : SlSt) : Prop :=
  s.ρ 1 = g ∧ s.ρ 2 = z.val ∧ s.ρ 3 = ws ∧ s.ρ 4 = out ∧ s.ρ 5 = code ∧ s.ρ 6 = (o.tau z).val ∧
  s.ρ 7 = o.D.request z ∧ s.ρ 8 = h2QSites x hp ∧ s.ρ 9 = 5^(h2QSites x hp) ∧ s.ρ 10 = o.F ∧
  s.ρ 11 = o.L ∧ s.ρ 12 = smpA ∧ s.ρ 13 = preA ∧ s.ρ 14 = o.NC ∧ s.ρ 15 = lay.uA ∧
  s.ρ 16 = lay.scA ∧ s.ρ 17 = lay.qbA ∧ s.ρ 18 = lay.mkA ∧ s.ρ 19 = lay.ibA ∧
  s.ρ 20 = lay.capA ∧ s.ρ 21 = lay.tabA ∧ s.ρ 22 = lay.hdrA

/-- The digits of the class code at `dg = ws`, as `cdig` writes them. -/
def NikDig (μ : ℕ → ℤ) (r : Set ℤ) : Prop :=
  (∀ (f : Fin o.F) (e : Fin ((o.G.fam (o.tau z)).L+1)),
    μ (ws+f.val*((o.G.fam (o.tau z)).L+1)+e.val) =
      ((h2Q3ClsOf (o.G.fam (o.tau z)) code f e : ℕ) : ℤ)) ∧
  H2Q3SIn r 0 (ws+o.F*((o.G.fam (o.tau z)).L+1)) ws (o.F*((o.G.fam (o.tau z)).L+1))

/-- The item table entry of unit `f`: a pointer and the items of `ls`. -/
def NikTabF (f : Fin o.F) (ls : List (Word ((o.G.fam (o.tau z)).U f).n)) (μ : ℕ → ℤ)
    (r : Set ℤ) : Prop :=
  ∃ ptr : ℕ,
    Seg μ (lay.tabA+2*f.val) [(ptr : ℤ), ((nikItemsOf o z (h2Q3ClsOf (o.G.fam (o.tau z)) code) f ls).length : ℤ)] ∧
    Seg μ ptr (nikItemsOf o z (h2Q3ClsOf (o.G.fam (o.tau z)) code) f ls).flatten ∧
    oracleLightDenseSpan r ((lay.tabA+2*f.val : ℕ) : ℤ) 2 ∧
    oracleLightDenseSpan r (ptr : ℤ) (((nikItemsOf o z (h2Q3ClsOf (o.G.fam (o.tau z)) code) f ls).length*2 : ℕ) : ℤ) ∧
    (ptr+(nikItemsOf o z (h2Q3ClsOf (o.G.fam (o.tau z)) code) f ls).length*2 ≤
          lay.ibA+f.val*lay.capA+lay.capA ∧
      ((nikItemsOf o z (h2Q3ClsOf (o.G.fam (o.tau z)) code) f ls).length = 0 ∨
        lay.ibA+f.val*lay.capA ≤ ptr))

/-- The list of the routed words of unit `f` is the one the spec of `iroute` describes. -/
def NikLsOk (f : Fin o.F) (ls : List (Word ((o.G.fam (o.tau z)).U f).n)) : Prop :=
  ∀ p, (o.act (o.tau z) (h2Q3ClsOf (o.G.fam (o.tau z)) code) f).prefixIdx
      (o.G.qword (o.tau z) (o.D.query z) f) = some p →
    ls.Nodup ∧ ∀ ω, ω ∈ ls ↔ ω ∈ o.smp (o.tau z) (h2Q3ClsOf (o.G.fam (o.tau z)) code) f p ∧
      (o.act (o.tau z) (h2Q3ClsOf (o.G.fam (o.tau z)) code) f).RouteOK
        ((o.G.fam (o.tau z)).clsρ (h2Q3ClsOf (o.G.fam (o.tau z)) code) f) p
        (o.G.qword (o.tau z) (o.D.query z) f) ω

/-- The unit-loop invariant. -/
def NikUI (j : ℕ) (s : SlSt) : Prop :=
  NikIReg o z g ws out code smpA preA lay s ∧
  (∀ y, (y < ws ∨ ws+h2Q3NIWs o ≤ y) → s.μ y = mem0 y) ∧ live0 ⊆ s.r ∧
  Seg s.μ lay.hdrA [((o.tau z).val : ℤ), (code : ℤ), ((o.D.request z : ℕ) : ℤ)] ∧
  oracleLightDenseSpan s.r (lay.hdrA : ℤ) 3 ∧
  NikDig o z ws code s.μ s.r ∧
  (∀ f : Fin o.F, H2Q3NQAt ((o.G.fam (o.tau z)).U f) (o.G.qword (o.tau z) (o.D.query z) f) s.μ s.r
    (lay.qbA+f.val*(h2QSites x hp*2)) (lay.qbA+f.val*(h2QSites x hp*2)+2*h2QSites x hp)) ∧
  (∀ f : Fin o.F, f.val < j → ∃ ls, NikLsOk o z code f ls ∧ NikTabF o z ws code lay f ls s.μ s.r)

/-- The cells the invariant after `j` units depends on: they are never written by a unit step. -/
def NikProt (j y : ℕ) : Prop :=
  (ws ≤ y ∧ y < lay.uA) ∨ (lay.qbA ≤ y ∧ y < lay.mkA) ∨ (lay.ibA ≤ y ∧ y < lay.ibA+j*lay.capA) ∨
    (lay.tabA ≤ y ∧ y < lay.tabA+2*j) ∨ (lay.hdrA ≤ y ∧ y < lay.hdrA+3)

theorem nik_items_len2 (f : Fin o.F) (c : (o.G.fam (o.tau z)).Cls)
    (ls : List (Word ((o.G.fam (o.tau z)).U f).n)) :
    ∀ it ∈ nikItemsOf o z c f ls, it.length = 2 := by
  intro it hit
  unfold nikItemsOf at hit
  split at hit
  · simp at hit
  · simp only [List.mem_map] at hit
    obtain ⟨ω, -, rfl⟩ := hit
    rfl

theorem nik_flat_len (f : Fin o.F) (c : (o.G.fam (o.tau z)).Cls)
    (ls : List (Word ((o.G.fam (o.tau z)).U f).n)) :
    (nikItemsOf o z c f ls).flatten.length = (nikItemsOf o z c f ls).length*2 := by
  have h := nik_items_len2 o z f c ls
  rw [List.length_flatten]
  generalize nikItemsOf o z c f ls = il at h ⊢
  induction il with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [h a (by simp), ih (fun it hit => h it (by simp [hit]))]
    ring

theorem nik_qa_frame {U : UnitSpec} {q : Word U.n} {μ μ' : ℕ → ℤ} {r r' : Set ℤ} {qa qtop : ℕ}
    (h : H2Q3NQAt U q μ r qa qtop) (hμ : ∀ y, qa ≤ y → y < qa+2*U.n → μ' y = μ y)
    (hr : r ⊆ r') : H2Q3NQAt U q μ' r' qa qtop := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h2q3s7c_in_mono h1 hr le_rfl, fun j => ?_, fun j d => ?_⟩
  · rw [hμ _ (by omega) (by have := j.isLt; omega)]; exact h2 j
  · rw [hμ _ (by omega) (by have := j.isLt; omega)]; exact h3 j d

theorem NikUI.congr {j : ℕ} {s s' : SlSt} (hN : NikNum o)
    (h : NikUI o z mem0 live0 g ws out code smpA preA lay j s)
    (hμ : ∀ y, NikProt o ws lay j y → s'.μ y = s.μ y) (hr : s.r ⊆ s'.r)
    (hρ : NikIReg o z g ws out code smpA preA lay s')
    (hout : ∀ y, (y < ws ∨ ws+h2Q3NIWs o ≤ y) → s'.μ y = mem0 y) :
    NikUI o z mem0 live0 g ws out code smpA preA lay j s' := by
  obtain ⟨hreg, hout0, hlive, hseg, hspan, ⟨hdig, hdigIn⟩, hqa, htab⟩ := h
  have hL : (o.G.fam (o.tau z)).L = o.L := (hN.hLn _).1
  refine ⟨hρ, hout, hlive.trans hr, ?_, h2q3_dense_mono hr hspan, ⟨?_, h2q3s7c_in_mono hdigIn hr le_rfl⟩, ?_, ?_⟩
  · refine hseg.congr fun i hi => hμ _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩))))
    · have := lay.hhdr; omega
    · simp at hi; omega
  · intro f e
    rw [hμ _ (Or.inl ⟨by omega, ?_⟩)]
    · exact hdig f e
    · have := lay.hu
      have h1 : f.val*((o.G.fam (o.tau z)).L+1)+e.val < o.F*((o.G.fam (o.tau z)).L+1) :=
        h2q3_idx_lt f.isLt e.isLt
      have h2 : o.F*(o.L+1) = o.F*((o.G.fam (o.tau z)).L+1) := by rw [hL]
      omega
  · intro f
    refine nik_qa_frame (hqa f) (fun y hy1 hy2 => hμ _ (Or.inr (Or.inl ⟨?_, ?_⟩))) hr
    · omega
    · have := hN.hnS (o.tau z) f
      have h3 := lay.hmk
      have h4 : (f.val+1)*(h2QSites x hp*2) ≤ o.F*(h2QSites x hp*2) := Nat.mul_le_mul_right _ f.isLt
      have e1 : (f.val+1)*(h2QSites x hp*2) = f.val*(h2QSites x hp*2)+h2QSites x hp*2 := by ring
      have e2 : h2QSites x hp*o.F*2 = o.F*(h2QSites x hp*2) := by ring
      omega
  · intro f hf
    obtain ⟨ls, hls, ptr, t1, t2, t3, t4, t5⟩ := htab f hf
    refine ⟨ls, hls, ptr, ?_, ?_, h2q3_dense_mono hr t3, h2q3_dense_mono hr t4, t5⟩
    · refine t1.congr fun i hi => hμ _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩))))
      · simp at hi; omega
      · simp at hi
        have hfj : (f.val+1)*2 ≤ j*2 := Nat.mul_le_mul_right _ hf
        nlinarith
    · have hlen := nik_flat_len o z f (h2Q3ClsOf (o.G.fam (o.tau z)) code) ls
      have hfj : (f.val+1)*lay.capA ≤ j*lay.capA := Nat.mul_le_mul_right _ hf
      have e1 : (f.val+1)*lay.capA = f.val*lay.capA+lay.capA := by ring
      refine t2.congr fun i hi => hμ _ (Or.inr (Or.inr (Or.inl ?_)))
      rw [hlen] at hi
      obtain ⟨h2, h0 | h1⟩ := t5
      · omega
      · constructor <;> omega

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
# H2 / Q3, owners `incid`, I2 `ireq` (`h2q3nik_`): one unit of `icode` — table facts
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {o : H2Q3NObj C x hp}
  {z : Fin (h2QReqs x hp)} {mem0 : ℕ → ℤ} {live0 : Set ℤ} {g ws out : ℕ}

/-- The record words `pre` and `smpT`, the shell/prefix table and the samples table, below `fr₀`. -/
theorem NikB.rec_parts (hB : NikB C Q Nb M ε ps lim o z mem0 live0 g ws out) :
    (mem0 (o.r₀+4) = (o.pre : ℤ) ∧ (((o.r₀+4 : ℕ) : ℤ) ∈ live0)) ∧
    (mem0 (o.r₀+6) = (o.smpT : ℤ) ∧ (((o.r₀+6 : ℕ) : ℤ) ∈ live0)) ∧
    H2Q3OShellAt o.G o.L o.nmax mem0 live0 o.sh o.pre o.r₀ ∧
    H2Q3OSmpAt C o.G o.sel o.smp mem0 live0 o.NC o.smpT o.r₀ ∧ o.r₀+7 ≤ o.fr₀ := by
  obtain ⟨⟨hn, source, plan, b, hb, hRec⟩, -⟩ := hB
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := hRec
  have hs := fun i (hi : i < 7) => r1 i hi
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, r4.2.2.2.2, r7, r3⟩
  · simpa using r1 4 (by simp)
  · simpa using r2 4 (by norm_num) (by norm_num)
  · simpa using r1 6 (by simp)
  · simpa using r2 6 (by norm_num) (by norm_num)

/-- The pre-table value of a query is the prefix index or `-1`. -/
theorem nik_prefix_val (U : UnitSpec) (A : UnitAct U) (q : Word U.n) :
    h2Q3Prefix U A.j q = match A.prefixIdx q with | none => -1 | some p => (p.val : ℤ) := by
  unfold h2Q3Prefix UnitAct.prefixIdx
  cases U.fullPath q with
  | none => rfl
  | some p =>
    simp only [Option.bind_some]
    cases (U.catalog A.j).finIdxOf? (histTrunc U.L A.j p) <;> rfl

theorem nik_sumW_arith (S F n : ℕ) (h : F ≤ S) : S+F ≤ (n+S+2)^2 := by
  have h1 : S+F ≤ 2*S := by omega
  have h2 : 2*S ≤ (S+2)^2 := by nlinarith
  have h3 : (S+2)^2 ≤ (n+S+2)^2 := Nat.pow_le_pow_left (by omega) 2
  omega

theorem nik_iws_ge {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp) :
    o.F*(o.L+1) + h2Q3SCtxW o.L + (h2QSites x hp+o.L+8) ≤ h2Q3NIWs o := by
  unfold h2Q3NIWs
  have h1 := Nat.zero_le (o.F*(2*h2QSites x hp))
  have h2 := Nat.zero_le (o.F*(2*(5^h2QSites x hp+25^h2QSites x hp)))
  have h3 := Nat.zero_le (5^h2QSites x hp)
  omega

/-- The effect of the `ctx` call on the invariant. -/
theorem nik_u_ctx {c7a : ℕ} {A : H2Q3SAddr} {P : Program} (hCls : H2Q3SClassSpec C c7a A P)
    (hB : NikB C Q Nb M ε ps lim o z mem0 live0 g ws out) (hN : NikNum o)
    {code smpA preA : ℕ} (hcode : code < o.NC)
    (hv : (o.G.fam (o.tau z)).ValidCls o.D.anchor (h2Q3ClsOf (o.G.fam (o.tau z)) code))
    (lay : NikLay o.F o.L (h2QSites x hp) (5^(h2QSites x hp)) ws) {d j : ℕ} (hd : d+4 ≤ lim.depth)
    (hj : j < o.F) {s : SlSt} {r : Set ℤ} (hr : s.r ⊆ r)
    (hs : NikUI o z mem0 live0 g ws out code smpA preA lay j s) :
    IMeets lim P A.ctx d [(g : ℤ), (((o.tau z).val : ℕ) : ℤ), (code : ℤ), (j : ℤ), (lay.uA : ℤ),
      (lay.scA : ℤ), (ws : ℤ)] s.μ r
      (c7a*((o.F+1)*((o.G.fam (o.tau z)).L+2)+(((o.G.fam (o.tau z)).U ⟨j, hj⟩).n+
        ((o.G.fam (o.tau z)).U ⟨j, hj⟩).L+2)^3))
      (fun ret μ' r' =>
        SameOn (fun y => (y < lay.uA ∨ lay.uA+h2Q3SCtxW (o.G.fam (o.tau z)).L ≤ y) ∧
          (y < lay.scA ∨ lay.scA+(((o.G.fam (o.tau z)).U ⟨j, hj⟩).n+
            ((o.G.fam (o.tau z)).U ⟨j, hj⟩).L+8) ≤ y)) s.μ μ' ∧ r ⊆ r' ∧
        H2Q3SCtxAt ((o.G.fam (o.tau z)).U ⟨j, hj⟩) (o.act (o.tau z) (h2Q3ClsOf (o.G.fam (o.tau z)) code) ⟨j, hj⟩)
          ((o.G.fam (o.tau z)).clsρ (h2Q3ClsOf (o.G.fam (o.tau z)) code) ⟨j, hj⟩) μ' r' lay.uA
          (lay.uA+h2Q3SCtxW (o.G.fam (o.tau z)).L) ∧
        H2Q3SBnd ((o.G.fam (o.tau z)).U ⟨j, hj⟩) (o.act (o.tau z) (h2Q3ClsOf (o.G.fam (o.tau z)) code) ⟨j, hj⟩)
          ((o.G.fam (o.tau z)).clsρ (h2Q3ClsOf (o.G.fam (o.tau z)) code) ⟨j, hj⟩)) := by
  obtain ⟨hreg, hout0, hlive, hhdr, hhsp, ⟨hdig, hdigIn⟩, hqa, htab⟩ := hs
  have hL : (o.G.fam (o.tau z)).L = o.L := (hN.hLn _).1
  have hfit := lay.fits rfl
  have hIWs : h2Q3NIWs o = o.F*(o.L+1)+(h2Q3SCtxW o.L)+(h2QSites x hp+o.L+8)+o.F*(2*h2QSites x hp)+
      o.F*(2*(5^h2QSites x hp+5^h2QSites x hp*5^h2QSites x hp))+5^h2QSites x hp+2*o.F+16 := by
    unfold h2Q3NIWs
    have : (25:ℕ)^h2QSites x hp = 5^h2QSites x hp*5^h2QSites x hp := by rw [← mul_pow]; norm_num
    rw [this]
  have hctxW : h2Q3SCtxW o.L = 11+3*(o.L+1) := rfl
  have hspace := hB.hout
  have hge := nik_iws_ge o
  have hsp := hB.hsp
  have hsd : ws+h2Q3NIWs o ≤ lim.space := by omega
  have hu := lay.hu
  have hsc := lay.hsc
  have hqb := lay.hqb
  have hmk := lay.hmk
  have hib := lay.hib
  have htab' := lay.htab
  have hhdr' := lay.hhdr
  have hglob : H2Q3SGlobAt C o.G o.sel o.NC s.μ r g (ws+o.F*((o.G.fam (o.tau z)).L+1)) := by
    refine h2q3s7c_globAt_frame C hB.glob (fun y hy => hout0 y (Or.inl (by have := hB.hws; omega)))
      (hlive.trans hr) ?_
    have := hB.hws; rw [hL]; omega
  have hwU : ((h2Q3SUnitWord (h2QSites x hp) (o.G.fam (o.tau z)).L : ℕ) : ℤ) ≤ lim.word := by
    rw [hL]
    refine le_trans ?_ hB.hw1
    exact_mod_cast Nat.le_mul_of_pos_left _ (h2Q3SOwnW_pos C)
  have hwO : ((h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) (o.G.fam (o.tau z)).L : ℕ) : ℤ) ≤ lim.word := by
    rw [hL]; exact hB.hw1
  have hsumW : ((∑ f : Fin o.F, (((o.G.fam (o.tau z)).U f).n+1) : ℕ) : ℤ) ≤ lim.word := by
    refine le_trans ?_ hB.hw2
    have h1 : ∑ f : Fin o.F, (((o.G.fam (o.tau z)).U f).n+1) = h2QSites x hp+o.F := by
      rw [Finset.sum_add_distrib, hN.hsum]; simp
    rw [h1]
    have := hN.hFS
    exact_mod_cast nik_sumW_arith _ _ _ this
  have hctx := hCls lim d o.D o.hc o.G o.sel o.NC s.μ r g (ws+o.F*((o.G.fam (o.tau z)).L+1))
    (o.tau z) code ws hglob (by rw [hL]; omega) hcode hdig (h2q3s7c_in_mono hdigIn hr le_rfl)
    hB.hstd hd hwU hwO (hN.hnS (o.tau z)) hsumW
  have hUL : ((o.G.fam (o.tau z)).U ⟨j, hj⟩).L = o.L := by rw [(o.G.fam (o.tau z)).hL, hL]
  have hnj := hN.hnS (o.tau z) ⟨j, hj⟩
  exact (hctx.2 hv ⟨j, hj⟩ lay.uA lay.scA (by rw [hL]; omega) (by rw [hL]; omega)
    (by rw [hUL]; omega))

/-- After the `ctx` call (and the reset of register `26`) the invariant still holds. -/
theorem nik_u_post (hB : NikB C Q Nb M ε ps lim o z mem0 live0 g ws out) (hN : NikNum o)
    {code smpA preA : ℕ} (lay : NikLay o.F o.L (h2QSites x hp) (5^(h2QSites x hp)) ws) {j : ℕ}
    (hj : j < o.F) {s : SlSt} {r r' : Set ℤ} {μ' : ℕ → ℤ}
    (hs : NikUI o z mem0 live0 g ws out code smpA preA lay j s)
    (hSO : SameOn (fun y => (y < lay.uA ∨ lay.uA+h2Q3SCtxW (o.G.fam (o.tau z)).L ≤ y) ∧
          (y < lay.scA ∨ lay.scA+(((o.G.fam (o.tau z)).U ⟨j, hj⟩).n+
            ((o.G.fam (o.tau z)).U ⟨j, hj⟩).L+8) ≤ y)) s.μ μ')
    (hr : s.r ⊆ r) (hrr : r ⊆ r') :
    NikUI o z mem0 live0 g ws out code smpA preA lay j (nikAfter s 26 0 μ' r') := by
  have hL : (o.G.fam (o.tau z)).L = o.L := (hN.hLn _).1
  have hUL : ((o.G.fam (o.tau z)).U ⟨j, hj⟩).L = o.L := by rw [(o.G.fam (o.tau z)).hL, hL]
  have hnj := hN.hnS (o.tau z) ⟨j, hj⟩
  have hfit := lay.fits rfl
  have hu := lay.hu
  have hsc := lay.hsc
  have hqb := lay.hqb
  have hmk := lay.hmk
  have hib := lay.hib
  have htab' := lay.htab
  have hhdr' := lay.hhdr
  have hctxW : h2Q3SCtxW (o.G.fam (o.tau z)).L = 11+3*(o.L+1) := by rw [hL]; rfl
  have hge : h2Q3NIWs o = o.F*(o.L+1)+(11+3*(o.L+1))+(h2QSites x hp+o.L+8)+o.F*(2*h2QSites x hp)+
      o.F*(2*(5^h2QSites x hp+25^h2QSites x hp))+5^h2QSites x hp+2*o.F+16 := rfl
  have h1 := Nat.zero_le (o.F*(2*h2QSites x hp))
  have h2 := Nat.zero_le (o.F*(2*(5^h2QSites x hp+25^h2QSites x hp)))
  have h3 := Nat.zero_le (5^h2QSites x hp)
  have hcap := lay.hcap
  have hhd : lay.hdrA = lay.tabA + o.F*2 := hhdr'
  refine NikUI.congr o z mem0 live0 g ws out code smpA preA lay hN hs (fun y hy => ?_)
    (hr.trans hrr) ?_ ?_
  · refine (hSO y ⟨?_, ?_⟩)
    · rcases hy with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> [left; right; right; right; right] <;> omega
    · rcases hy with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> [left; right; right; right; right] <;> omega
  · obtain ⟨hreg, -⟩ := hs
    simp only [NikIReg, nikAfter, Function.update_apply] at hreg ⊢
    simpa using hreg
  · intro y hy
    have := hs.2.1 y hy
    rw [← this]
    refine hSO y ⟨?_, ?_⟩
    · rcases hy with h' | h' <;> [left; right] <;> omega
    · rcases hy with h' | h' <;> [left; right] <;> omega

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
# H2 / Q3, owners `incid`, I2 `ireq` (`h2q3nik_`): the table entry store of a unit step

`NikUI.succ_of` adds a finished unit to the invariant; `nik_tab_store` is the effect of the two
stores of the table entry `[ptr, cnt]` of unit `j`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp)
  (z : Fin (h2QReqs x hp)) (mem0 : ℕ → ℤ) (live0 : Set ℤ) (g ws out code smpA preA : ℕ)
  (lay : NikLay o.F o.L (h2QSites x hp) (5^(h2QSites x hp)) ws)

theorem NikUI.succ_of {j : ℕ} {s : SlSt} (hj : j < o.F)
    (h : NikUI o z mem0 live0 g ws out code smpA preA lay j s) (ls : List (Word ((o.G.fam (o.tau z)).U ⟨j, hj⟩).n))
    (hls : NikLsOk o z code ⟨j, hj⟩ ls) (htab : NikTabF o z ws code lay ⟨j, hj⟩ ls s.μ s.r) :
    NikUI o z mem0 live0 g ws out code smpA preA lay (j+1) s := by
  obtain ⟨a, b, c, d, e, f, g', h8⟩ := h
  refine ⟨a, b, c, d, e, f, g', fun f' hf' => ?_⟩
  by_cases hlt : f'.val < j
  · exact h8 f' hlt
  · have : f' = ⟨j, hj⟩ := Fin.ext (by simp at hf' ⊢; omega)
    subst this
    exact ⟨ls, hls, htab⟩

theorem nik_hdr_fits : lay.hdrA+3 ≤ ws + h2Q3NIWs o := lay.fits rfl

/-- The effect of the two stores of the table entry of unit `j`. -/
theorem nik_tab_store (hN : NikNum o) {j : ℕ} (hj : j < o.F) {s : SlSt}
    (hs : NikUI o z mem0 live0 g ws out code smpA preA lay j s)
    (ls : List (Word ((o.G.fam (o.tau z)).U ⟨j, hj⟩).n)) (hls : NikLsOk o z code ⟨j, hj⟩ ls)
    (ptr : ℕ) (hseg : Seg s.μ ptr (nikItemsOf o z (h2Q3ClsOf (o.G.fam (o.tau z)) code) ⟨j, hj⟩ ls).flatten)
    (hdn : oracleLightDenseSpan s.r (ptr : ℤ)
      (((nikItemsOf o z (h2Q3ClsOf (o.G.fam (o.tau z)) code) ⟨j, hj⟩ ls).length*2 : ℕ) : ℤ))
    (hrng : ptr+(nikItemsOf o z (h2Q3ClsOf (o.G.fam (o.tau z)) code) ⟨j, hj⟩ ls).length*2 ≤
          lay.ibA+j*lay.capA+lay.capA ∧
      ((nikItemsOf o z (h2Q3ClsOf (o.G.fam (o.tau z)) code) ⟨j, hj⟩ ls).length = 0 ∨
        lay.ibA+j*lay.capA ≤ ptr)) :
    NikUI o z mem0 live0 g ws out code smpA preA lay (j+1)
      ⟨s.ρ, Function.update (Function.update s.μ (lay.tabA+2*j) (ptr : ℤ)) (lay.tabA+2*j+1)
        (((nikItemsOf o z (h2Q3ClsOf (o.G.fam (o.tau z)) code) ⟨j, hj⟩ ls).length : ℕ) : ℤ),
        insert (((lay.tabA+2*j+1 : ℕ)) : ℤ) (insert ((lay.tabA+2*j : ℕ) : ℤ) s.r)⟩ := by
  set il := nikItemsOf o z (h2Q3ClsOf (o.G.fam (o.tau z)) code) ⟨j, hj⟩ ls with hil
  have hfit := nik_hdr_fits o ws lay
  have hhd := lay.hhdr
  have hcap : j*lay.capA + lay.capA ≤ o.F*lay.capA := by
    have := Nat.mul_le_mul_right lay.capA (show j+1 ≤ o.F from hj)
    nlinarith
  have htb := lay.htab
  have h2F : 2*j+2 ≤ 2*o.F := by omega
  have hu := lay.hu; have hsc := lay.hsc; have hqb := lay.hqb; have hmk := lay.hmk; have hib := lay.hib
  have hLb := Nat.zero_le (o.F*(o.L+1))
  have h5 : 0 < 5^h2QSites x hp := by positivity
  have hprot : ∀ y, NikProt o ws lay j y → y ≠ lay.tabA+2*j ∧ y ≠ lay.tabA+2*j+1 := by
    intro y hy
    rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · omega
    · omega
    · omega
    · omega
    · omega
  have hout : ∀ y, (y < ws ∨ ws+h2Q3NIWs o ≤ y) → y ≠ lay.tabA+2*j ∧ y ≠ lay.tabA+2*j+1 := by
    intro y hy; omega
  have hs2 : NikUI o z mem0 live0 g ws out code smpA preA lay j
      (⟨s.ρ, Function.update (Function.update s.μ (lay.tabA+2*j) (ptr : ℤ)) (lay.tabA+2*j+1)
        ((il.length : ℕ) : ℤ),
        insert (((lay.tabA+2*j+1 : ℕ)) : ℤ) (insert ((lay.tabA+2*j : ℕ) : ℤ) s.r)⟩ : SlSt) := by
    refine NikUI.congr o z mem0 live0 g ws out code smpA preA lay hN hs (fun y hy => ?_) ?_ hs.1 ?_
    · obtain ⟨h1, h2⟩ := hprot y hy
      simp [Function.update_apply, h1, h2]
    · intro a ha; exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ha)
    · intro y hy
      obtain ⟨h1, h2⟩ := hout y hy
      show Function.update _ _ _ y = _
      simp [Function.update_apply, h1, h2]
      exact hs.2.1 y hy
  refine NikUI.succ_of o z mem0 live0 g ws out code smpA preA lay hj hs2 ls hls ?_
  have hflat : il.flatten.length = il.length*2 := nik_flat_len o z ⟨j, hj⟩ _ ls
  refine ⟨ptr, ?_, ?_, ?_, ?_, hrng⟩
  · intro i hi
    simp at hi
    interval_cases i
    · simp [Function.update_apply]
    · simp [Function.update_apply, hil]
  · intro i hi
    rw [hflat] at hi
    have hne : ptr+i ≠ lay.tabA+2*j ∧ ptr+i ≠ lay.tabA+2*j+1 := by
      obtain ⟨h2, h0 | h1⟩ := hrng
      · omega
      · omega
    show Function.update _ _ _ _ = _
    simp [Function.update_apply, hne.1, hne.2]
    exact hseg i (by rw [hflat]; exact hi)
  · intro i h0 h1
    show _ ∈ insert _ (insert _ _)
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · simp
    · simp
  · intro i h0 h1
    show _ ∈ insert _ (insert _ _)
    exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (hdn i h0 h1))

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
# H2 / Q3, marg `run` `pre`: the unit tables as `MRQTabs` (`mrc_map_lt`, `mrc_cnt_le`, offsets)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

open Classical in
theorem mrc_map_lt {U : UnitSpec} (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : A.Sample) (w : Word U.n)
    (p : A.Pre) : h2Q3MMap U A ρ S w p < (((h2Q3MSlots U A ρ S).length : ℕ) : ℤ) := by
  unfold h2Q3MMap
  split_ifs with h
  · obtain ⟨ω, hω, hk⟩ := h
    have := h2q3mm_slot_mem A ρ S p ω hω _ hk
    exact_mod_cast List.idxOf_lt_length_iff.2 this
  · have := Nat.zero_le (h2Q3MSlots U A ρ S).length
    omega

open Classical in
theorem mrc_map_inj {U : UnitSpec} (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : A.Sample) (w : Word U.n)
    (p p' : A.Pre) (j : ℕ) (h : h2Q3MMap U A ρ S w p = (j : ℤ)) (h' : h2Q3MMap U A ρ S w p' = (j : ℤ)) :
    p = p' := by
  unfold h2Q3MMap at h h'
  by_cases hf : ∃ ω ∈ S p, A.KeyFits ρ p ω (A.rawKey p w)
  · by_cases hf' : ∃ ω ∈ S p', A.KeyFits ρ p' ω (A.rawKey p' w)
    · rw [if_pos hf] at h
      rw [if_pos hf'] at h'
      obtain ⟨ω, hω, hk⟩ := hf
      obtain ⟨ω', hω', hk'⟩ := hf'
      have hm := h2q3mm_slot_mem A ρ S p ω hω _ hk
      have hm' := h2q3mm_slot_mem A ρ S p' ω' hω' _ hk'
      have h1 : (h2Q3MSlots U A ρ S).idxOf (p.val, h2Q3WordCode (A.rawKey p w).1) =
          (h2Q3MSlots U A ρ S).idxOf (p'.val, h2Q3WordCode (A.rawKey p' w).1) := by
        have := h.trans h'.symm
        exact_mod_cast this
      have h2 := (List.idxOf_inj hm).mp h1
      simp only [Prod.mk.injEq] at h2
      exact Fin.ext h2.1
    · rw [if_neg hf'] at h'
      omega
  · rw [if_neg hf] at h
    omega

theorem mrc_cnt_le {U : UnitSpec} (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : A.Sample) {μ : ℕ → ℤ}
    {um : ℕ} (htab : ∀ (i : Fin (h2Q3MProf U ρ).length) (p : A.Pre),
      μ (um+i.val*(U.catalog A.j).length+p.val) = h2Q3MMap U A ρ S ((h2Q3MProf U ρ).get i) p)
    (j i : ℕ) (hi : i < (h2Q3MProf U ρ).length) :
    h2Q3MCnt μ um (U.catalog A.j).length j i ≤ 1 := by
  classical
  unfold h2Q3MCnt
  set l := (List.range (U.catalog A.j).length).filter fun p => decide (μ (um+i*(U.catalog A.j).length+p) = (j : ℤ))
  have hnd : l.Nodup := (List.nodup_range).filter _
  by_cases he : l = []
  · simp [he]
  · obtain ⟨p0, hp0⟩ := List.exists_mem_of_ne_nil l he
    have hsub : l ⊆ [p0] := by
      intro q hq
      have key : ∀ q ∈ l, q < (U.catalog A.j).length ∧ μ (um+i*(U.catalog A.j).length+q) = (j : ℤ) := by
        intro q hq
        simp only [l, List.mem_filter, List.mem_range, decide_eq_true_eq] at hq
        exact hq
      obtain ⟨hq1, hq2⟩ := key q hq
      obtain ⟨hp1, hp2⟩ := key p0 hp0
      rw [htab ⟨i, hi⟩ ⟨q, hq1⟩] at hq2
      rw [htab ⟨i, hi⟩ ⟨p0, hp1⟩] at hp2
      have := mrc_map_inj A ρ S _ ⟨q, hq1⟩ ⟨p0, hp1⟩ j hq2 hp2
      have e : q = p0 := congrArg Fin.val this
      simp [e]
    have := (hnd.subperm hsub).length_le
    simpa using this

section

variable {F : ℕ} {fam : Mix.UnitFam F} {pol : fam.Policy} {cl : fam.Cls}

theorem mrc_kt_bnd (kt0 : ℕ) (f : Fin F) :
    kt0 ≤ mruKt fam pol cl kt0 f.val ∧
    mruKt fam pol cl kt0 f.val+mrpCat fam pol cl f*5^(fam.U f).n ≤
      kt0+∑ f' : Fin F, mrpCat fam pol cl f'*5^(fam.U f').n := by
  have hF := mrc_mruKt (fam := fam) (pol := pol) (cl := cl) (kt := kt0)
  have h1 := mruOff_mono (fun i => mruCat fam pol cl i*mruPw fam i) kt0 (show f.val+1 ≤ F from f.isLt)
  have h2 := mruOff_succ (fun i => mruCat fam pol cl i*mruPw fam i) kt0 f.val
  simp only [mruCat_fin, mruPw_fin] at h2
  unfold mruKt at hF ⊢
  have h3 : kt0 ≤ mruOff (fun i => mruCat fam pol cl i*mruPw fam i) kt0 f.val := by
    unfold mruOff; omega
  omega

theorem mrc_um_bnd (um0 : ℕ) (f : Fin F) :
    um0 ≤ mruUm fam pol cl um0 f.val ∧
    mruUm fam pol cl um0 f.val+h2Q3MDin fam cl f*mrpCat fam pol cl f ≤
      um0+∑ f' : Fin F, h2Q3MDin fam cl f'*mrpCat fam pol cl f' := by
  have hF := mrc_mruUm (fam := fam) (pol := pol) (cl := cl) (um := um0)
  have h1 := mruOff_mono (fun i => mruDin fam cl i*mruCat fam pol cl i) um0 (show f.val+1 ≤ F from f.isLt)
  have h2 := mruOff_succ (fun i => mruDin fam cl i*mruCat fam pol cl i) um0 f.val
  simp only [mruCat_fin, mruDin_fin] at h2
  unfold mruUm at hF ⊢
  have h3 : um0 ≤ mruOff (fun i => mruDin fam cl i*mruCat fam pol cl i) um0 f.val := by
    unfold mruOff; omega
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
# shells caps: the unit terms below powers of `W = h2Q3SW ℓ S`
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section Unit

variable (U : UnitSpec) (ℓ S : ℕ) (hn : U.n ≤ S) (hL : U.L+1 ≤ ℓ)

include hn hL in
theorem h2q3osx_catW : h2Q3OSCatW U.n U.L ≤ (h2Q3SW ℓ S)^(ℓ+7) := by
  have W2 := h2Q3SW_ge ℓ S
  have a1 : U.L+2 ≤ h2Q3SW ℓ S := by have := h2Q3SW_L U ℓ S hL; omega
  have a2 : (U.n+2)^(U.L+2) ≤ (h2Q3SW ℓ S)^(ℓ+1) :=
    (Nat.pow_le_pow_left (h2Q3SW_n U ℓ S hn) _).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  have a3 : 16^U.n ≤ (h2Q3SW ℓ S)^4 := h2Q3SW_pw U ℓ S hn 16 4 (by norm_num)
  unfold h2Q3OSCatW
  calc (U.L+2)^2*(U.n+2)^(U.L+2)*16^U.n
      ≤ (h2Q3SW ℓ S)^2*(h2Q3SW ℓ S)^(ℓ+1)*(h2Q3SW ℓ S)^4 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left a1 2) a2) a3
    _ = _ := by ring

include hn hL in
theorem h2q3osx_reqW : h2Q3OSReqW U.n U.L ≤ (h2Q3SW ℓ S)^(ℓ+7) := by
  have W2 := h2Q3SW_ge ℓ S
  have a1 : U.L+3 ≤ h2Q3SW ℓ S := by have := h2Q3SW_L U ℓ S hL; omega
  have a2 : (U.n+2)^(U.L+2) ≤ (h2Q3SW ℓ S)^(ℓ+1) :=
    (Nat.pow_le_pow_left (h2Q3SW_n U ℓ S hn) _).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  have a3 : 2^U.n ≤ h2Q3SW ℓ S := h2Q3SW_two U ℓ S hn
  unfold h2Q3OSReqW
  calc (U.L+3)^3*(U.n+2)^(U.L+2)*2^U.n
      ≤ (h2Q3SW ℓ S)^3*(h2Q3SW ℓ S)^(ℓ+1)*(h2Q3SW ℓ S) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left a1 3) a2) a3
    _ = (h2Q3SW ℓ S)^(ℓ+5) := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

include hn hL in
theorem h2q3osx_cellsU : h2Q3OSCatCellsU U ≤ (h2Q3SW ℓ S)^(ℓ+7) := by
  have W2 := h2Q3SW_ge ℓ S
  have c := h2Q3SW_catS U ℓ S hn hL
  have a1 : U.L+2 ≤ h2Q3SW ℓ S := by have := h2Q3SW_L U ℓ S hL; omega
  have e : h2Q3OSCatCellsU U = (U.L+2)*h2Q3SCatS U := by
    unfold h2Q3OSCatCellsU h2Q3SCatS
    rw [← Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun t => (U.catalog t).length)]
  rw [e]
  calc (U.L+2)*h2Q3SCatS U ≤ (h2Q3SW ℓ S)*(h2Q3SW ℓ S)^(ℓ+1) := Nat.mul_le_mul a1 c
    _ = (h2Q3SW ℓ S)^(ℓ+2) := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

end Unit

end

end Frontier
end APSPResearch


end

section

namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
noncomputable section
set_option maxHeartbeats 1000000 in
/-- (glue) `prepare ; finish` is a builder. -/
def H2PrepareStageR.toBuilder {ps : PlanStage} (S : H2PrepareStageR ps) (Cw Nw : ℕ)
    (hWidth : ∀ pars, h2Regular Nw pars → h2WidthMax pars ≤ Cw*(h2Env pars+1)) : H2Builder ps where
  lib := h2BuildLibR S
  entry := 0
  K := 214*S.K+2210
  W := S.W
  N := S.N
  g := h2BuildGR S
  need := h2BuildNeedR S
  need_poly := h2BuildNeedR_poly S
  spec base P hInst lim d x _ hp hn source mem live fr plan stop ctx b hb hIn hNeed := by
    set pars := foldedScratchOracleTask.pars x with hpars
    have hPrepNeed : (S.need pars).Ok lim (ctx+14) (d+1) :=
      hNeed.mono le_rfl le_rfl (by change d+1+_ ≤ d+((S.need pars).depth+3); omega)
    have hDepth : d+3 ≤ lim.depth := by
      have := hNeed.depth
      change d+((S.need pars).depth+3) ≤ lim.depth at this
      omega
    have hSpaceWord : (lim.space : ℤ) ≤ lim.word := hNeed.space
    have hBodyP : P[base+0]? = some (h2BuildBody (base+3+S.entry) (base+1)) := by
      simpa [h2BuildLibR] using h2BuildLibR_get hInst 0 (by omega)
    have hFinishP : P[base+1]? = some (h2FinishBody (base+2)) := by
      simpa [h2BuildLibR] using h2BuildLibR_get hInst 1 (by omega)
    have hFillP : P[base+2]? = some fillBody := by
      simpa [h2BuildLibR] using h2BuildLibR_get hInst 2 (by omega)
    obtain ⟨body₁,hBody₁,out₁,t₁,live₁,hdr,ht₁,hExec₁,hRet₁,hKeep₁,hStaged⟩ :=
      S.spec (base+3) P (h2BuildLibR_prep hInst) lim (d+1) x hp hn source mem live fr plan stop ctx b hb
        hIn hPrepNeed
    obtain ⟨w,V,bias,lower,bound,total,width,jobs,vjobs,base',stage,zl,hw1,hw12,hwMax,hPre,hV,hLowHdr,
      hHdrLower,hLowerBias,hBiasBound,hSeg,hHdrLive,hStage128,hStageTop,hTw,hJob,hPrepCells,hScat,
      hLive100,hLive101,hLayout,hBase100,hCount101,hPrep,hOwner,hLink,hCT,hTab,hSteps,hWSteps⟩ :=
      hStaged
    have hBoundSpace : bound ≤ lim.space := by have := hPre.free; omega
    have hPow12 : 2^11 ≤ 2^(w-1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hPowZ : (2 : ℤ)^(w-1) = ((2^(w-1) : ℕ) : ℤ) := by push_cast; rfl
    have hStageTopN : stage+width < 2^(w-1) := by
      have : ((stage+width : ℕ) : ℤ) < ((2^(w-1) : ℕ) : ℤ) := by push_cast at hStageTop ⊢; exact hStageTop
      exact_mod_cast this
    have hSegAt (i : ℕ) (hi6 : i < 6) := hSeg i (by simp; omega)
    have hH0 : out₁.mem hdr = bias := by simpa using hSegAt 0 (by omega)
    have hH4 : out₁.mem (hdr+4) = ((bias+stage : ℕ) : ℤ) := hSegAt 4 (by omega)
    have hH5 : out₁.mem (hdr+5) = (width : ℤ) := hSegAt 5 (by omega)
    obtain ⟨out₂,t₂,live₂,ht₂,hExec₂,hRet₂,hCtl,hStg,hSame⟩ :=
      frontierH2C5B_finish_done (P := P) (d := d+1) (mem := out₁.mem) (live := live₁) (hdr := hdr)
        (bias := bias) (stageL := bias+stage) (width := width) hFillP (by omega) hSpaceWord hH0
        hH4 hH5 hHdrLive (by omega) (by omega) (by omega)
    -- exec
    let σ₀ : State := ⟨frame [(ctx : ℤ),b,hiBase x hp fr],mem⟩
    let σ₁ : State := ⟨Function.update σ₀.loc 3 (out₁.loc 0),out₁.mem⟩
    let σ₂ : State := ⟨Function.update σ₁.loc 4 (out₂.loc 0),out₂.mem⟩
    have hE1 : OracleNativeInitializedExec lim P d (.call (base+3+S.entry) [v 0,v 1,v 2] 3) σ₀ σ₁
        (3+2+t₁) live live₁ := by
      refine .call (by simp [Expr.Safe]) (by simp [OracleNativeExpressionReads]) hBody₁ (by omega) ?_
      exact hExec₁
    have hLoc3 : σ₁.loc 3 = hdr := by simp [σ₁,hRet₁]
    have hE2 : OracleNativeInitializedExec lim P d (.call (base+1) [v 3] 4) σ₁ σ₂
        (1+2+t₂) live₁ live₂ := by
      refine .call (by simp [Expr.Safe]) (by simp [OracleNativeExpressionReads]) hFinishP (by omega) ?_
      have hArgs : ([v 3] : List Expr).map (·.val σ₁) = [(hdr : ℤ)] := by
        simp [Expr.val,hLoc3]
      rw [hArgs]
      exact hExec₂
    have hE3 : OracleNativeInitializedExec lim P d (.set 0 (v 3)) σ₂
        { σ₂ with loc := Function.update σ₂.loc 0 ((v 3).val σ₂) } (1+1) live₂ live₂ :=
      .set (by simp [Expr.Safe]) (by simp [OracleNativeExpressionReads])
    -- frame facts
    have hAddrN (a : ℕ) : oracleWordAddress bias (a : ℤ) = bias+a := by
      simp only [oracleWordAddress]; omega
    have hFar (z : ℤ) (h128 : 128 ≤ z) (hT : z ∉ h2Tracked (stage : ℤ) width) :
        out₂.mem (oracleWordAddress bias z) = out₁.mem (oracleWordAddress bias z) := by
      obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ z by omega)
      rw [hAddrN]
      apply hSame
      have h128' : 128 ≤ n := by exact_mod_cast h128
      by_cases hlt : n < stage
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩)))
      · by_cases hge : stage+width ≤ n
        · exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))
        · exact absurd ⟨n-stage,by omega,by push_cast [Nat.cast_sub (show stage ≤ n by omega)]; ring⟩ hT
    have hPos : (0 : ℤ) < (2 : ℤ)^(w-1) := pow_pos (by norm_num) _
    have hTrackedInit (z : ℤ) (hz : z ∈ h2Tracked (stage : ℤ) width) :
        ((oracleWordAddress bias z : ℕ) : ℤ) ∈ live₂ ∧
          -(2 : ℤ)^(w-1) ≤ out₂.mem (oracleWordAddress bias z) ∧
          out₂.mem (oracleWordAddress bias z) < (2 : ℤ)^(w-1) := by
      obtain ⟨c,hc,rfl⟩ := hz
      have hA : oracleWordAddress bias ((stage : ℤ)+(c : ℤ)) = bias+stage+c := by
        rw [show (stage : ℤ)+(c : ℤ) = ((stage+c : ℕ) : ℤ) by push_cast; rfl,hAddrN]; omega
      rw [hA,(hStg c hc).1]
      exact ⟨(hStg c hc).2,by omega,hPos⟩
    have hJobInit (z : ℤ) (hz : z ∈ h2JobCells jobs total (base' : ℤ)) :
        ((oracleWordAddress bias z : ℕ) : ℤ) ∈ live₂ ∧
          -(2 : ℤ)^(w-1) ≤ out₂.mem (oracleWordAddress bias z) ∧
          out₂.mem (oracleWordAddress bias z) < (2 : ℤ)^(w-1) := by
      obtain ⟨h128,hT,hL,hlo,hhi⟩ := hJob z hz
      rw [hFar z h128 hT]
      exact ⟨hExec₂.keeps hL,hlo,hhi⟩
    have hTop := hLayout.tableTop
    have hBaseLow := hLayout.baseLower
    have hInit : ∀ z ∈ h2Footprint jobs total (base' : ℤ) (h2Tracked (stage : ℤ) width),
        ((oracleWordAddress bias z : ℕ) : ℤ) ∈ live₂ ∧
          -(2 : ℤ)^(w-1) ≤ out₂.mem (oracleWordAddress bias z) ∧
          out₂.mem (oracleWordAddress bias z) < (2 : ℤ)^(w-1) := by
      have hCtlInit (z : ℤ) (h0 : 0 ≤ z) (h1 : z < 128) :
          ((oracleWordAddress bias z : ℕ) : ℤ) ∈ live₂ ∧
            -(2 : ℤ)^(w-1) ≤ out₂.mem (oracleWordAddress bias z) ∧
            out₂.mem (oracleWordAddress bias z) < (2 : ℤ)^(w-1) := by
        obtain ⟨i,rfl⟩ := Int.eq_ofNat_of_zero_le h0
        have hi : i < 128 := by exact_mod_cast h1
        rw [hAddrN]
        by_cases h100 : i = 100
        · subst h100
          rw [hSame _ (Or.inr (Or.inl rfl)),hBase100]
          exact ⟨hExec₂.keeps hLive100,by omega,by omega⟩
        · by_cases h101 : i = 101
          · subst h101
            rw [hSame _ (Or.inr (Or.inr (Or.inl rfl))),hCount101]
            exact ⟨hExec₂.keeps hLive101,by omega,by omega⟩
          · rw [(hCtl i hi h100 h101).1]
            exact ⟨(hCtl i hi h100 h101).2,by omega,hPos⟩
      intro z hz
      rcases hz with ((hz | hz) | hz) | hz
      · exact hCtlInit z hz.1 hz.2
      · exact hJobInit z (Or.inl hz)
      · exact hTrackedInit z hz
      · obtain ⟨j,hj,hc⟩ := hz
        rcases hc with hc | hc | hc | hc | ⟨i,hi,hc | hc⟩
        · exact hJobInit z (Or.inr ⟨j,hj,Or.inl hc⟩)
        · exact hJobInit z (Or.inr ⟨j,hj,Or.inr (Or.inl hc)⟩)
        · by_cases h128 : z < 128
          · have := (jobs j).b.stateLower
            exact hCtlInit z (by omega) h128
          · exact hJobInit z (Or.inr ⟨j,hj,Or.inr (Or.inr (Or.inl ⟨hc.1,by omega,hc.2⟩))⟩)
        · exact hJobInit z (Or.inr ⟨j,hj,Or.inr (Or.inr (Or.inr (Or.inl hc)))⟩)
        · exact hJobInit z (Or.inr ⟨j,hj,Or.inr (Or.inr (Or.inr (Or.inr ⟨i,hi,hc⟩)))⟩)
        · subst hc; exact hTrackedInit _ (hScat j hj i hi)
    have hPrep₂ (j : ℕ) (hj : j < total) : H2VirtualPrepared (jobs j) bias out₂.mem (base'+11*j) := by
      refine (hPrep j hj).transport (fun z hz => ?_)
      obtain ⟨h128,hT⟩ := hPrepCells j hj z hz
      have := hFar (z : ℤ) (by exact_mod_cast h128) hT
      rwa [hAddrN] at this
    have hRegClock : h2Clock S.K S.N S.g pars ≤ h2Clock (214*S.K+2210) S.N (h2BuildGR S) pars :=
      h2Clock_mono (by omega) le_rfl (by unfold h2BuildGR; omega)
    refine ⟨h2BuildBody (base+3+S.entry) (base+1),hBodyP,_,_,live₂,hdr,width,?_,
      .seq hE1 (.seq hE2 hE3),?_,?_,?_⟩
    · -- clock
      have ht₁' : t₁ ≤ h2Clock S.K S.N S.g pars := ht₁
      have ht₂' : t₂ ≤ 13*width+2000 := ht₂
      have hFold : h2FoldTime width = 200*width+200 := rfl
      have hW' : width ≤ h2Clock S.K S.N S.g pars := hWSteps
      exact h2Clock_scaleCD 214 2210 S.K S.N S.g pars _ (by omega)
    · simp [σ₂,σ₁,hRet₁,Expr.val]
    · intro z hz
      change out₂.mem z = mem z
      rw [hSame z (Or.inl (by omega))]
      exact hKeep₁ z hz
    · obtain ⟨zp,hZp1,hZp2,hZp3,hZp4,hZp5,hZp6⟩ := hTab
      have hTab₂ : H2FoldTable out₂.mem live₂ (ctx+14) hdr width zl :=
        ⟨zp,hZp1,hZp2,(hSame _ (Or.inl (by omega))).trans hZp3,hExec₂.keeps hZp4,
          fun i h0 h1 => hExec₂.keeps (hZp5 i h0 h1),
          fun c hc => (hSame _ (Or.inl (by omega))).trans (hZp6 c hc)⟩
      refine ⟨w,V,bias,lower,bound,total,jobs,vjobs,base',stage,
        h2Footprint jobs total (base' : ℤ) (h2Tracked (stage : ℤ) width),zl,hw1,hw12,hwMax,hPre,hV,
        hLowHdr,hHdrLower,hLowerBias,hBiasBound,
        h2Seg_transport hSeg (fun i hi => hSame _ (Or.inl (by simp at hi; omega))),
        fun i h0 h1 => hExec₂.keeps (hHdrLive i h0 h1),by omega,hStageTop,hInit,subset_rfl,hLayout,
        (hSame _ (Or.inr (Or.inl rfl))).trans hBase100,
        (hSame _ (Or.inr (Or.inr (Or.inl rfl)))).trans hCount101,hPrep₂,?_,hOwner,
        hLink,hCT,hTab₂,hSteps.trans hRegClock⟩
      intro c hc
      have := (hStg c hc).1
      rwa [Nat.add_assoc] at this
end
end Frontier
end APSPResearch

end

section

namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
noncomputable section
set_option maxHeartbeats 1000000 in
/-- (glue) `plan ; write` is the preparation stage. -/
def H2PlanStageR.toPrepare {ps : PlanStage} (S : H2PlanStageR ps) : H2PrepareStageR ps where
  lib := h2PrepLibR S
  entry := 0
  K := 41*S.K+300
  W := S.W
  N := S.N
  g pars := 41*h2Clock S.K S.N S.g pars+300
  need := h2PrepNeedR S
  need_poly := h2PrepNeedR_poly S
  spec base P hInst lim d x _ hp hn source mem live fr plan stop ctx b hb hIn hNeed := by
    set pars := foldedScratchOracleTask.pars x with hpars
    have hPlanNeed : (S.need pars).Ok lim (ctx+14) (d+1) :=
      hNeed.mono le_rfl le_rfl (by change d+1+_ ≤ d+((S.need pars).depth+2); omega)
    have hDepth : d+2 ≤ lim.depth := by
      have := hNeed.depth
      change d+((S.need pars).depth+2) ≤ lim.depth at this
      omega
    have hSpaceWord : (lim.space : ℤ) ≤ lim.word := hNeed.space
    have hGet (i : ℕ) (hi : i < 2) : P[base+i]? = (h2PrepLibR S base)[i]? :=
      hInst i (by simp [h2PrepLibR]; omega)
    have hBodyP : P[base+0]? = some (h2PrepBody (base+2+S.entry) (base+1)) := by
      simpa [h2PrepLibR] using hGet 0 (by omega)
    have hWriteP : P[base+1]? = some h2ImageWriteBody := by
      simpa [h2PrepLibR] using hGet 1 (by omega)
    have hInstPlan : Installed P (base+2) (S.lib (base+2)) := by
      intro i hi
      have := hInst (2+i) (by simp [h2PrepLibR]; omega)
      rw [← Nat.add_assoc] at this
      rw [this,h2PrepLibR,List.getElem?_append_right (by simp)]
      simp
    obtain ⟨body₁,hBody₁,out₁,t₁,live₁,hdr,ht₁,hExec₁,hRet₁,hKeep₁,hPlanned⟩ :=
      S.spec (base+2) P hInstPlan lim (d+1) x hp hn source mem live fr plan stop ctx b hb hIn hPlanNeed
    obtain ⟨w,V,bias,lower,bound,total,width,jobs,vjobs,base',stage,ip,img,zl,hw1,hw12,hwMax,hPre,hV,
      hLowHdr,hHdrIp,hIpLower,hLowerBias,hBiasBound,hSeg,hHdrLive,hImgSeg,hImgLive,hStage128,
      hStageTop,hTw,hNodup,hImgRange,hReal,hJob,h100,h101,hPrepCells,hScat,hLayout,hOwner,hLink,hCT,
      hTab,hSteps,hLen,hWSteps⟩ := hPlanned
    have hBoundSpace : bound ≤ lim.space := by have := hPre.free; omega
    have hWordPre : (4*V+4*2^w+16 : ℤ) ≤ lim.word := by exact_mod_cast hPre.word
    have hPowZ : (2 : ℤ)^(w-1) = ((2^(w-1) : ℕ) : ℤ) := by push_cast; rfl
    have hHalf : 2^(w-1) ≤ 2^w := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hHalfZ : (2 : ℤ)^(w-1) ≤ lim.word := by
      have : ((2^(w-1) : ℕ) : ℤ) ≤ ((2^w : ℕ) : ℤ) := by exact_mod_cast hHalf
      push_cast at this; omega
    obtain ⟨out₂,t₂,live₂,ht₂,hExec₂,hMem₂,hLive₂⟩ :=
      frontierH2C5P_write_done (P := P) (d := d+1) (mem := out₁.mem) (live := live₁) (ip := ip)
        (bias := bias) (img := img) hImgSeg hImgLive (by omega)
        (fun p hp' => by have := (hImgRange p hp').1; omega) hSpaceWord
        (fun p hp' => by
          obtain ⟨-,h1,h2⟩ := hImgRange p hp'
          rw [abs_le]; constructor <;> linarith)
    have hSegAt (i : ℕ) (hi8 : i < 8) := hSeg i (by simp; omega)
    have hH0 : out₁.mem hdr = bias := by simpa using hSegAt 0 (by omega)
    have hH6 : out₁.mem (hdr+6) = ip := hSegAt 6 (by omega)
    have hH7 : out₁.mem (hdr+7) = img.length := hSegAt 7 (by omega)
    have hHdrSpace : hdr+8 ≤ lim.space := by omega
    let σ₀ : State := ⟨frame [(ctx : ℤ),b,hiBase x hp fr],mem⟩
    let σ₁ : State := ⟨Function.update σ₀.loc 3 (out₁.loc 0),out₁.mem⟩
    let σ₂ : State := ⟨Function.update σ₁.loc 4 (out₂.loc 0),out₂.mem⟩
    have hE1 : OracleNativeInitializedExec lim P d (.call (base+2+S.entry) [v 0,v 1,v 2] 3) σ₀ σ₁
        (3+2+t₁) live live₁ := by
      refine .call (by simp [Expr.Safe]) (by simp [OracleNativeExpressionReads]) hBody₁ (by omega) ?_
      exact hExec₁
    have hLoc3 : σ₁.loc 3 = hdr := by simp [σ₁,hRet₁]
    have hHdrLive' (i : ℕ) (hi8 : i < 8) : (hdr : ℤ)+i ∈ live₁ :=
      hHdrLive i (by omega) (by exact_mod_cast hi8)
    have hE2 : OracleNativeInitializedExec lim P d
        (.call (base+1) [M (v 3 +' k 6),M (v 3 +' k 7),M (v 3)] 4) σ₁ σ₂
        ((([M (v 3 +' k 6),M (v 3 +' k 7),M (v 3)] : List Expr).map Expr.cost).sum+2+t₂) live₁ live₂ := by
      refine .call ?_ ?_ hWriteP (show d < lim.depth by omega) ?_
      · intro e he
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
        rcases he with rfl|rfl|rfl <;>
          simp [Expr.Safe,Expr.val,Op.eval,Limits.Addr,hLoc3] <;> (try omega) <;>
          exact ⟨⟨by omega,by rw [abs_of_nonneg (by omega)]; omega⟩,by omega,by omega⟩
      · intro e he
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
        rcases he with rfl|rfl|rfl <;>
          simp [OracleNativeExpressionReads,Expr.val,Op.eval,hLoc3]
        · exact_mod_cast hHdrLive' 6 (by omega)
        · exact_mod_cast hHdrLive' 7 (by omega)
        · simpa using hHdrLive' 0 (by omega)
      · have hArgs : ([M (v 3 +' k 6),M (v 3 +' k 7),M (v 3)] : List Expr).map (·.val σ₁) =
            [(ip : ℤ),(img.length : ℤ),(bias : ℤ)] := by
          simp only [List.map_cons,List.map_nil,Expr.val,Op.eval,hLoc3]
          have e6 : ((hdr : ℤ)+(6 : ℕ)).toNat = hdr+6 := by omega
          have e7 : ((hdr : ℤ)+(7 : ℕ)).toNat = hdr+7 := by omega
          change [out₁.mem ((hdr : ℤ)+(6 : ℕ)).toNat,out₁.mem ((hdr : ℤ)+(7 : ℕ)).toNat,
            out₁.mem (hdr : ℤ).toNat] = _
          rw [e6,e7,hH6,hH7,Int.toNat_natCast,hH0]
        rw [hArgs]
        exact hExec₂
    have hE3 : OracleNativeInitializedExec lim P d (.set 0 (v 3)) σ₂
        { σ₂ with loc := Function.update σ₂.loc 0 ((v 3).val σ₂) } (1+1) live₂ live₂ :=
      .set (by simp [Expr.Safe]) (by simp [OracleNativeExpressionReads])
    -- memory facts
    have hOut (a : ℕ) (ha : a < bias) : out₂.mem a = out₁.mem a := by
      rw [hMem₂]; exact h2ImageMem_of_not (fun p _ => by omega)
    have hImgVal (p : ℕ × ℤ) (hp' : p ∈ img) : out₂.mem (bias+p.1) = p.2 := by
      rw [hMem₂]; exact h2ImageMem_of_mem hNodup hp'
    obtain ⟨hPrep₂,hB100,hB101⟩ := hReal out₂.mem hImgVal
    refine ⟨h2PrepBody (base+2+S.entry) (base+1),hBodyP,_,_,live₂,hdr,?_,
      .seq hE1 (.seq hE2 hE3),?_,?_,?_⟩
    · have ht₁' : t₁ ≤ h2Clock S.K S.N S.g pars := ht₁
      have hLen' : img.length ≤ h2Clock S.K S.N S.g pars := hLen
      have ht₂' : t₂ ≤ 40*img.length+40 := ht₂
      have hc : (([M (v 3 +' k 6),M (v 3 +' k 7),M (v 3)] : List Expr).map Expr.cost).sum ≤ 30 := by
        simp [Expr.cost]
      exact h2Clock_scale S.K S.N S.g pars _ (by omega)
    · simp [σ₂,σ₁,hRet₁,Expr.val]
    · intro z hz
      change out₂.mem z = mem z
      rw [hOut z (by omega)]
      exact hKeep₁ z hz
    · have hSeg6 : Seg out₂.mem hdr [(bias : ℤ),bound,((2^(w-1) : ℕ) : ℤ),((2^w : ℕ) : ℤ),
          ((bias+stage : ℕ) : ℤ),(width : ℤ)] := by
        intro i hi
        simp only [List.length_cons,List.length_nil] at hi
        rw [hOut _ (by omega),hSeg i (by simp; omega)]
        interval_cases i <;> rfl
      have hAddr (z : ℤ) (hz : 0 ≤ z) : oracleWordAddress bias z = bias+z.toNat := by
        simp only [oracleWordAddress]; omega
      obtain ⟨zp,hZp1,hZp2,hZp3,hZp4,hZp5,hZp6⟩ := hTab
      have hTab₂ : H2FoldTable out₂.mem live₂ (ctx+14) hdr width zl :=
        ⟨zp,hZp1,hZp2,(hOut _ (by omega)).trans hZp3,hExec₂.keeps hZp4,
          fun i h0 h1 => hExec₂.keeps (hZp5 i h0 h1),
          fun c hc => (hOut _ (by omega)).trans (hZp6 c hc)⟩
      have hClkM : h2Clock S.K S.N S.g pars ≤
          h2Clock (41*S.K+300) S.N (fun pars => 41*h2Clock S.K S.N S.g pars+300) pars :=
        h2Clock_mono (by omega) le_rfl (by omega)
      refine ⟨w,V,bias,lower,bound,total,width,jobs,vjobs,base',stage,zl,hw1,hw12,hwMax,hPre,hV,
        hLowHdr,by omega,
        hLowerBias,hBiasBound,hSeg6,
        fun i h0 h1 => hExec₂.keeps (hHdrLive i h0 (lt_trans h1 (by norm_num))),hStage128,hStageTop,hTw,?_,hPrepCells,
        hScat,?_,?_,hLayout,hB100,hB101,hPrep₂,hOwner,hLink,hCT,hTab₂,
        hSteps.trans hClkM,hWSteps.trans hClkM⟩
      · intro z hz
        obtain ⟨h128,hT,xv,hxv⟩ := hJob z hz
        rw [hAddr z (by omega),hImgVal _ hxv]
        obtain ⟨-,h1,h2⟩ := hImgRange _ hxv
        exact ⟨h128,hT,hLive₂ _ hxv,h1,h2⟩
      · obtain ⟨xv,hxv⟩ := h100; exact hLive₂ _ hxv
      · obtain ⟨xv,hxv⟩ := h101; exact hLive₂ _ hxv
end
end Frontier
end APSPResearch

end

section

set_option lincert true
set_option cse true
namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix
noncomputable section
theorem h2Q3G_kit (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) : Nonempty (H2Q3GKit C Q ps) := by
  obtain ⟨X0⟩ := h2q3g_p0_div_done
  obtain ⟨cf, ⟨X1⟩⟩ := h2q3g_p1_fcap_done
  obtain ⟨cs, ⟨X2⟩⟩ := h2q3g_p2_share_done
  obtain ⟨ct, ⟨X3⟩⟩ := h2q3g_p3_tcount_done
  obtain ⟨cp, ⟨X4⟩⟩ := h2q3g_p4_plan_done C Q ps cf cs ct
  obtain ⟨cr, ⟨X5⟩⟩ := h2q3g_p5_row_done
  obtain ⟨cw, ⟨X6⟩⟩ := h2q3g_p6_rows_done cr
  obtain ⟨ck, ⟨X7⟩⟩ := h2q3g_p7_pick_done cs
  obtain ⟨cu, ⟨X8⟩⟩ := h2q3g_p8_units_done C cs
  obtain ⟨cd, ⟨X9⟩⟩ := h2q3g_p9_driver_done C Q ps cp cw ck cu
  exact ⟨⟨cf,cs,ct,cp,cr,cw,ck,cu,cd,X0,X1,X2,X3,X4,X5,X6,X7,X8,X9⟩⟩
namespace H2Q3GKit
variable {C : MixCert} {Q : H2MDictReq} {ps : PlanStage} (K : H2Q3GKit C Q ps)
end H2Q3GKit
/-- (proved from `h2Q3G_geom_ex` and `h2Q3G_regular`) The driver output is the a2 postcondition. -/
theorem h2Q3G_post (C : MixCert) (Q : H2MDictReq) (hF : 0 < Q.F) : ∃ N₀ : ℕ, ∀ N, N₀ ≤ N →
    ∀ (ps : PlanStage) (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
      (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
      (o : H2Q3GObj x hp) (r fr : ℕ), 0 < h2QSites x hp →
      H2Q3GRes C { Q with N := N } ps o lim hn source plan b hb mem live r fr →
      H2ADicted' C { Q with N := N } ps lim x hp hn source plan b hb mem live r fr := by
  obtain ⟨N₀, hN⟩ := h2Q3G_regular_done C Q hF
  refine ⟨N₀, fun N hN0 ps lim x _ hp hn source plan b hb mem live o r fr hS hRes => ?_⟩
  obtain ⟨geo, hSeg, hd, hfr, hrf, hAt, hNat, hCell, hLo, hPack, hT⟩ := hRes
  have hc : o.D.AnchorsCapped := by
    unfold H2ADictAt at hAt
    obtain ⟨ctx, -, -, -, -, -, -, -, -, -, hc, -⟩ := hAt
    exact hc
  obtain ⟨F, T, G, hF0, hFe, hGeo, hCap⟩ :=
    h2Q3G_geom_ex_done C { Q with N := N } ps hn source plan b hb mem live o hc geo r hAt hT hS
  refine ⟨o.D, hc, F, T, G, hF0, ⟨o.ra, o.fra, o.dsc, geo, o.e, hSeg, hd, hfr, hrf, hAt, hNat, hGeo⟩,
    hCap, hCell, fun hR => ?_⟩
  exact hN N hN0 ps hn source plan b hb mem live o hc geo r G hAt hNat.loose hT hGeo hFe hR (hPack hR) hLo
theorem frontierH2Q3D_geom_of_parts : stub_pi% @frontierH2Q3D_geom.stmt := fun C ps Q hF hUq => by
  obtain ⟨K₁, Nc, hcost⟩ := h2Q3G_cost_done C Q.F
  obtain ⟨Np, hpost⟩ := h2Q3G_post C Q hF
  refine ⟨max Nc Np, fun N hN => ?_⟩
  obtain ⟨s, k, hcap⟩ := h2Q3G_caps_done C { Q with N := N } ps
  obtain ⟨K⟩ := h2Q3G_kit C { Q with N := N } ps
  refine ⟨h2Q3GStage C { Q with N := N } ps K K₁ N s k ?_ hcap ?_ ?_⟩
  · intro x _ hp hR
    exact hcost x hp (h2Regular_mono (le_trans (le_max_left _ _) hN) hR)
  · intro lim x _ hp hn source plan b hb mem live o hRec
    exact h2Q3G_sites_pos_done { Q with N := N } ps hn source plan b hb mem live o hRec
  · intro lim x _ hp hn source plan b hb mem live o r fr hS hRes
    exact hpost N (le_trans (le_max_right _ _) hN) ps lim x hp hn source plan b hb mem live o r fr
      hS hRes
end
end Frontier
end APSPResearch

end

section

set_option lincert true
set_option cse true
namespace APSPResearch
namespace Mix
open scoped BigOperators
open Classical
open APSP.PriceCertificate
noncomputable section
universe u v
namespace MixSys
end MixSys
/-- A resolved count never exceeds its shell. -/
theorem UnitSpec.profileOf_le (U : UnitSpec) (q b : Word U.n) (h : U.Fits q b)
    (d : Fin (U.L+1)) : U.profileOf q b d ≤ U.shellSize d := by
  unfold UnitSpec.profileOf resolvedIn
  rw [← U.shell_card_done q b h d]
  exact Finset.card_filter_le _ _
namespace UnitFam
variable {F : ℕ} (fam : UnitFam F)
end UnitFam
namespace UnitFam
variable {F : ℕ} (fam : UnitFam F)
/-- For **any** policy and any samples meeting the correctness spec, the system of
one partition has the owner facts for its global incidences. -/
theorem globalSys_correct (anchor : ℕ) (pol : fam.Policy) (smp : fam.Smp pol)
    (hsmp : fam.SmpCorrect anchor pol smp) :
    (fam.globalSys anchor pol smp).Correct (fam.GlobalInc anchor) := by
  apply MixSys.sigma_correct
  intro c
  unfold classSys
  split_ifs with hv
  · refine (MixSys.pi_correct (Qi := fun f => Word (fam.U f).n) (Bi := fun f => Word (fam.U f).n) _
      (fun f => (fam.U f).Inc (fam.clsρ c f))
      (fun f => (fam.uact pol c f).unitSys_correct_done _ _ (hsmp c hv f).1
        (hsmp c hv f).2)).congr ?_
    intro q b
    constructor
    · intro h
      refine ⟨⟨fun f => ⟨(h f).1, (h f).2.1, (h f).2.2.1⟩, ?_⟩, ?_⟩
      · rw [← hv.1]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [(h f).2.2.2]
      · funext f d
        apply Fin.ext
        change (fam.U f).profileOf (q f) (b f) (fam.sh f d) = _
        rw [(h f).2.2.2]
        rfl
    · rintro ⟨⟨hfit, -⟩, hcls⟩ f
      refine ⟨(hfit f).1, (hfit f).2.1, (hfit f).2.2, ?_⟩
      funext d
      rw [← hcls]
      rfl
  · apply MixSys.empty_correct
    rintro q b ⟨⟨hfit, hsum⟩, hcls⟩
    apply hv
    subst hcls
    exact ⟨hsum, fun f d => (fam.U f).profileOf_le (q f) (b f) (hfit f) d⟩
end UnitFam
end
end Mix
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open scoped BigOperators
open Classical
noncomputable section
/-- For **any** geometry, any policy (good or not) and any samples meeting the
correctness spec, the owner system has the owner facts for the anchors, and routes respect
tags. -/
theorem ownerSys_correct (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {D : H2ADict x hp} {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (sel : Sel C G)
    (smp : SmpAll C G sel)
    (hsmp : ∀ τ, (G.fam τ).SmpCorrect D.anchor (selPolicy C (sel τ)) (smp τ))
    (hreq : ∀ z, D.request z < D.tags) :
    (ownerSys C G sel smp hreq).Correct (fun z β => β ∈ D.anchors hc z) ∧
      ∀ z g, g ∈ (ownerSys C G sel smp hreq).route z → D.request z = g.2.val := by
  have hs : (Mix.MixSys.sigma (partSys C G sel smp) (fun z _ => G.pick (D.query z))).Correct
      (fun z β => β ∈ D.anchors hc z) := by
    apply Mix.MixSys.sigma_correct
    intro τ
    refine (Mix.MixSys.restrict_correct _ _ _
      (Mix.MixSys.comap_correct _ _ _ ((G.fam τ).GlobalInc D.anchor)
        (fun z β => (G.fam τ).GlobalInc D.anchor (G.qword τ (D.query z)) (G.bw τ β))
        (fun _ _ => Iff.rfl) ((G.fam τ).globalSys_correct D.anchor _ _ (hsmp τ)))).congr ?_
    intro z β
    constructor
    · rintro ⟨h, hp⟩
      exact ⟨(G.anch_at hp).2 h, hp⟩
    · rintro ⟨h, hp⟩
      exact ⟨(G.anch_at hp).1 h, hp⟩
  obtain ⟨h1, h2⟩ := Mix.MixSys.tagged_correct _ (fun z => (⟨D.request z, hreq z⟩ : Fin D.tags)) _ hs
  exact ⟨h1, fun z g hg => congrArg Fin.val (h2 z g hg)⟩
end
end Frontier
end APSPResearch

end

section

set_option lincert true
set_option cse true
namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open scoped Matrix Polynomial
noncomputable section
section Words
variable (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)
  (plan : Plan x hp)
end Words
/-- (composition) `frontierL2W_emit` from the parts. -/
theorem frontierL2W_emit_of_parts : stub_pi% @APSPResearch.Frontier.frontierL2W_emit.stmt :=
  fun ps hPanel => by
    obtain ⟨E1⟩ := frontierL2WE_labels_done ps
    obtain ⟨E2⟩ := frontierL2WE_place_done ps hPanel
    obtain ⟨E3⟩ := frontierL2WE_apanels_done ps hPanel
    obtain ⟨E4⟩ := frontierL2WE_lists_final ps hPanel
    obtain ⟨E5⟩ := frontierL2WE_header_final ps hPanel
    exact ⟨l2weW,⟨E1.seq (E2.seq (E3.seq (E4.seq E5)))⟩⟩
end
end Frontier
end APSPResearch

end
