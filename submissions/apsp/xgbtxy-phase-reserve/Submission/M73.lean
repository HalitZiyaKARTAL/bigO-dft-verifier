import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Lean
import Submission.M30
import Submission.M38
import Submission.M4
import Submission.M6
import Submission.M64
import Submission.M65
import Submission.M70
import Submission.M71
import Submission.M72
import Submission.M74
import Submission.M8

set_option autoImplicit true
set_option maxHeartbeats 800000

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' `bank`: the fill kit (formats and procedure specifications)

The procedures:

| part | procedure | calls | size |
|---|---|---|---|
| F1a | `octx(r₀, z, side, oc)` + the operand reader `oper` | – | L |
| F1b | `dict(r₀, oc, side, dst, w)`: one capped dictionary of the operand of `oc` | `oper` | L |
| F1c | `obs(r₀, z, values, w)`: the observations `h2Q3DObs z (leaf j)` of request `z` | `octx`, `dict` | M |
| F2 | `links(r₀, lk, dst, zc, w)`: the capped zeta link table `H2Q3KLinksAt` | – | M |
| F3 | `szeta` (13-word ABI of `oracleLightLCMSeedZetaBody`): LCM seed + capped zeta passes | – | M |
| F4 | `store` (`selectorHighZetaColumnStoreBody`): one column into the bank | – | S |
| F5 | `driver`: the stage body | `obs, links, szeta, store` | M |

**Algorithm of the driver** (record `[fr,rw,repT,ordT,offT,powT,count,mid,cut]` at `r₀`,
frontier `fr₀`). Layout from `ra = fr₀`: header `[fra,ctx,bank,tags,cols,count]` at `ra`, bank
`[ra+6, ra+6+V)` (`V = tags·cols·count`), record `[fr', rw, ra]` at `r' = fra = ra+6+V`,
`fr' = r'+3`, then the workspace at `w₀ = r'+3`:
`zc = w₀` (one zero cell), `values = w₀+1` (`count`), `lk = values+count` (`5·count·sites`),
`wb = lk+5·count·sites` (`(H+1)²`, `H = 2·mid`), `scratch = wb+(H+1)²`, the clobber area of the
weight sweep `[scratch, scratch+10H+4)`, the zeta arena `dst = scratch+10H+4`
(`count·(sites+1)`), and the call workspace `cw = dst+count·(sites+1)` (`3·h2Q3KColWs`).
1. Write the header, zero the bank (`V` stores), write `zc := 0`.
2. If some column has a representative (a scan of `repT`), call `links(r₀, lk, dst, zc, cw)`
   once (the links hold absolute `dst` addresses, so every column reuses the same arena).
3. For `t < tags`, `c < cols` (nested counting loops, the row offset `t·cols` and the bank
   offset `t·cols·count` by accumulators, no `div/mod`): `z := repT[t·cols+c]`; if `z ≥ 0`:
   `obs(r₀, z, values, cw)`, `szeta(H, powT, 10H+3, scratch, wb, count, ordT, values, cut,
   anchor, dst, sites, lk)`, `store(count, dst+count·sites, bank+t·cols·count+c, cols)`.
4. Write the record `[fr', rw, ra]` at `r'` and return `r'`.
Values: column `(t,c)` is the zeta column of its representative (F3 with
`query = D.query z`, `h2Q3K_queryCounts` turns `H`, the baseline into `2·mid`, `2·outer`, so the
seed is `h2Q3KSeed`), which is that of every request of the column (`h2Q3K_obsZeta`).
Time: `c·(h2Q3KFillWork D+1)`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## The objects of the fill -/

/-- The objects of `H2Q3KTabs` with the record position `r₀` and its frontier `fr₀`. -/
structure H2Q3KObj (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) : Type 1 where
  D : H2ADict x hp
  e : D.I ≃ Fin (h2QSites x hp)
  rw : ℕ
  frw : ℕ
  r₁ : ℕ
  fr₁ : ℕ
  dsc : ℕ
  repT : ℕ
  ordT : ℕ
  offT : ℕ
  powT : ℕ
  r₀ : ℕ
  fr₀ : ℕ

namespace H2Q3KObj

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3KObj x hp)

/-- The `H2Q3KTabs` record of the objects at `r₀`. -/
def Rec (Q : H2MDictReq) (ps : PlanStage) (lim : Limits) (hn : 0 < x.n) (source : ℕ → ℤ)
    (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ)
    (live : Set ℤ) : Prop :=
  Seg mem o.r₀ [(o.fr₀ : ℤ),(o.rw : ℤ),(o.repT : ℤ),(o.ordT : ℤ),(o.offT : ℤ),(o.powT : ℤ),
    (o.D.count : ℤ),(mid x hp : ℤ),(selectorLowFullFoldCutoff (mid x hp) : ℤ),(b : ℤ)] ∧
  oracleLightDenseSpan live o.r₀ 10 ∧ o.frw ≤ o.r₀ ∧ o.r₀+10 ≤ o.fr₀ ∧
  H2Q3KWordsAt Q ps lim x hp hn source plan b hb mem live o.D o.e o.r₁ o.fr₁ o.dsc o.rw o.frw ∧
  H2Q3KRepAt o.D mem live o.repT o.r₀ ∧ H2Q3KStaticAt o.D mem live o.ordT o.offT o.powT o.r₀

end H2Q3KObj

/-- `H2Q3KTabs` is `Rec` for some objects. -/
theorem h2Q3K_tabs_iff {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {x : OracleInst}
    [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ} {r fr : ℕ} :
    H2Q3KTabs Q ps lim x hp hn source plan b hb mem live r fr ↔
      ∃ o : H2Q3KObj x hp, o.r₀ = r ∧ o.fr₀ = fr ∧
        o.Rec Q ps lim hn source plan b hb mem live := by
  constructor
  · rintro ⟨rw,frw,r₁,fr₁,dsc,repT,ordT,offT,powT,D,e,h⟩
    exact ⟨⟨D,e,rw,frw,r₁,fr₁,dsc,repT,ordT,offT,powT,r,fr⟩,rfl,rfl,h⟩
  · rintro ⟨o,rfl,rfl,h⟩
    exact ⟨o.rw,o.frw,o.r₁,o.fr₁,o.dsc,o.repT,o.ordT,o.offT,o.powT,o.D,o.e,h⟩

/-! ## Mathematical objects -/

/-- The two operands of request `z` (the `operands` of `h2AObserve`): the regional source-gated
crops of the global Walsh operands of the two physical bands of `z`. -/
def h2Q3KOps {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n) (source : ℕ → ℤ)
    (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (z : Fin (h2QReqs x hp)) :
    (WalshOperandWords (mid x hp+outer x hp) → ℤ) × (WalshOperandWords (mid x hp+outer x hp) → ℤ) :=
  let layout := oracleUnitPackedLayout x (finProdFinEquiv.symm z).1.val hp
  let M := layout.middleBits
  let k := outer x hp
  let good := selectorPhysicalGoodCatalog M k
  let order := selectorPhysicalSortedSuffixRank good
  let width := selectorPhysicalBandWidth good
  let pos := layout.positions source hn
  let l := (finProdFinEquiv pos.1).val
  let r := (finProdFinEquiv pos.2).val
  let pair := APSP.PriceCertificate.deterministicBinaryLocatorMatrices M k Finset.univ
  walshRegionalSourceGatedOperands good pair.1 pair.2
    (layout.physicalWalshBand false source good order (l/width))
    (layout.physicalWalshBand true source good order (r/width))
    plan.shiftsL plan.shiftsR plan.regions plan.sites plan.capL plan.capR
    (finProdFinEquiv.symm ⟨b,hb⟩).1 (finProdFinEquiv.symm ⟨b,hb⟩).2
    (((finProdFinEquiv.symm z).2.val : ℤ)-((mid x hp+outer x hp : ℕ) : ℤ))

/-- The operand of side `right` of request `z`. -/
def h2Q3KOp {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n) (source : ℕ → ℤ)
    (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (z : Fin (h2QReqs x hp)) (right : Bool) : WalshOperandWords (mid x hp+outer x hp) → ℤ :=
  if right then (h2Q3KOps hn source plan b hb z).2 else (h2Q3KOps hn source plan b hb z).1

/-- The dictionary value of side `right` of an operand at a word over `D.I`. -/
def h2Q3KDictVal {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp) (right : Bool)
    (operand : WalshOperandWords (mid x hp+outer x hp) → ℤ) (w : D.I → Option (Bool × Bool)) : ℤ :=
  if right then highWalshRightDictionary operand (w ∘ D.position)
  else highWalshLeftDictionary operand (w ∘ D.position)

/-- The observation is the product of the two dictionary values. -/
theorem h2Q3K_obs_eq {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp)
    (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) (z : Fin (h2QReqs x hp))
    (w : D.I → Option (Bool × Bool)) :
    h2Q3DObs hn source plan b hb D.position z w =
      h2Q3KDictVal D false (h2Q3KOp hn source plan b hb z false) w *
        h2Q3KDictVal D true (h2Q3KOp hn source plan b hb z true) w := rfl

open Classical in
/-- The capped zeta link table at `links` for the arena `dst` and the zero cell `zc` (the link
hypothesis of `oracleLightLCMCappedSeedZeta_meets` for `D`). -/
def H2Q3KLinksAt {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp) (mem : ℕ → ℤ)
    (links dst zc : ℕ) : Prop :=
  letI := D.fin
  letI := D.ord
  let ranking := alignedCappedBaseOffsetRank D.sites D.cap (alignedBlockOffsets _) rfl
  let leaf := fun j : Fin (∑ code, alignedMaskBlockSize D.sites D.cap code) => (ranking.symm j).val
  let fallback : {base // AlignedBaseWithinCaps D.sites D.cap base} :=
    ⟨fun _ => some (false,false),by intro group; simp⟩
  let lookup := fun base =>
    if h : AlignedBaseWithinCaps D.sites D.cap base then ranking ⟨base,h⟩ else ranking fallback
  let schedule := (Finset.univ.sort : List D.I).reverse
  ∀ k (hk : k < schedule.length) (i : Fin (∑ code, alignedMaskBlockSize D.sites D.cap code))
    (j : Fin 5),
    mem (links+5*D.count*k+(5*i.val+j.val)) =
      (highZetaRankAddress leaf lookup schedule[k] (dst+D.count*k) zc i j : ℤ)

/-- The reader scratch above the caller's frontier. -/
def h2Q3KReadWs (L : ℕ) : ℕ := 1024*(L+1)^2+1024

/-- **The operand reader contract** (the interface F1a → F1b). The reader at `pOper` for side
`right`, on the context `ctx` with run word `run`, built in memory `μ₀` with live set `live₀`
(the context and everything it reads lie below `top`): for every operand word `u` written at two
pointers (normal half, `Fin 4` digits, at `np`; opposite half, `Fin 3` digits, at `op`), every
memory that agrees with `μ₀` below `top`, and every live set containing `live₀`, the reader
returns `operand u` within `fuel` steps, writes only in the reader scratch
`[fr, fr+h2Q3KReadWs L)` above the caller's frontier `fr` and keeps the live set. (The upper bound
lets the dictionary frame its workspace; the reader gets it by running under limits restricted to
`fr+h2Q3KReadWs L`, `h2Q3K_imeets_restrict`.) This is the `hOperand` hypothesis of
`selectorHighDictionarySeedPhysicalPipeline_meets` (through
`selectorHighDictionaryRawDescriptor_digits`), in initialized form. (If the old `_initialized`
lemmas need the per-`Exec` form, F1a and F1b may strengthen this contract together.) -/
def H2Q3KOperOK (lim : Limits) (P : Program) (pOper L : ℕ) (right : Bool) (run : ℤ)
    (ctx top fuel : ℕ) (operand : WalshOperandWords L → ℤ) (μ₀ : ℕ → ℤ) (live₀ : Set ℤ) : Prop :=
  ∀ (d np op powers binLen fr : ℕ) (u : WalshOperandWords L) (mem : ℕ → ℤ) (r : Set ℤ),
    d+12 ≤ lim.depth → top ≤ fr → fr+h2Q3KReadWs L ≤ lim.space →
    (∀ z < top, mem z = μ₀ z) → live₀ ⊆ r →
    np+L ≤ fr → op+L ≤ fr →
    (∀ i : Fin L, mem (np+i.val) = ((u.1 i).val : ℤ) ∧ mem (op+i.val) = ((u.2 i).val : ℤ)) →
    oracleLightDenseSpan r np L → oracleLightDenseSpan r op L →
    L < binLen → powers+binLen ≤ fr → Seg mem powers (powList 2 binLen) →
    oracleLightDenseSpan r powers binLen →
    IMeets lim P pOper d (walshWeightedReadWords np op L right run powers ctx) mem r fuel
      (fun ret μ' r' => ret = operand u ∧
        (∀ z, (z < fr ∨ fr+h2Q3KReadWs L ≤ z) → μ' z = mem z) ∧ r ⊆ r')

/-! ## Linking -/

/-- Entry addresses of the fill procedures. -/
structure H2Q3KAddr where
  octx : ℕ
  oper : ℕ
  dict : ℕ
  obs : ℕ
  links : ℕ
  szeta : ℕ
  store : ℕ
  driver : ℕ

/-- A relocatable part of the fill library (as `H2Q3MPart`). A part may carry private helper
procedures: its library is installed at `base = own A 0 - ent 0`, so the helpers' addresses are
`base + i` (compute them from `A`). -/
structure H2Q3KPart (m : ℕ) (own : H2Q3KAddr → Fin m → ℕ)
    (Need Give : H2Q3KAddr → Program → Prop) where
  lib : H2Q3KAddr → Program
  len : ℕ
  hlen : ∀ A, (lib A).length = len
  ent : Fin m → ℕ
  spec : ∀ (A : H2Q3KAddr) (P : Program) (base : ℕ), (∀ i, own A i = base+ent i) →
    Installed P base (lib A) → Need A P → Give A P

/-- The word bound every fill procedure may assume (`polyBound h2Q3ValK h2Q3ValK [n]`, below
the stage's word need). -/
abbrev h2Q3KW (x : OracleInst) : ℕ := polyBound h2Q3ValK h2Q3ValK [x.n]

/-! ## Specifications of the procedures -/

/-- (F1a) `octx(r₀, z, side, oc)`, with the operand reader at `A.oper`. For request `z` and side
`right` (`side = 1` iff `right`), it writes at `oc` the record `[ctx, run]` and the reader context
in `[oc, oc+h2Q3KColWs D)`, after which the reader at `A.oper` meets the contract `H2Q3KOperOK`
for the operand `h2Q3KOp z right`, with `top = oc+h2Q3KColWs D` and fuel `c·(sites+1)^3`.

Algorithm/templates. `(q, ρ)` of `z` by the division procedure (`h2q3sDivBody`, spec
`h2q3bDiv_imeets`, `O(log)` once); the positions `ℓ(q), r(q)` from the reduced target as in the
words stage; `run = ρ − (mid+outer)`; the band numbers
`ℓ/width`, `r/width` (division procedure); the good catalog, the locator matrices, the shifts and
the region tables (`plan`) as the read context of the old reader chain
(`selectorHighDictionarySeedRegionalReader_meets` → `selectorHighDictionarySeedLoadedReader_meets`
→ `walshLocatorPhysicalContextBody`; context words `walshLocatorPhysicalArgs`, frames as in
`OracleLightPhysicalRequestFrameInitialization`).
**Cost risk:** the context must be built in `c·(count+1)·(sites+1)^4`; a band must not be
materialised at its full width `selectorPhysicalBandWidth` unless that is `≤ count·poly(sites)`
(else read the band lazily in the reader, within the fuel). -/
def H2Q3KOctxSpec (Q : H2MDictReq) (ps : PlanStage) (c : ℕ) (A : H2Q3KAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (mem : ℕ → ℤ) (live : Set ℤ) (o : H2Q3KObj x hp) (z : Fin (h2QReqs x hp)) (right : Bool)
    (oc : ℕ), o.Rec Q ps lim hn source plan b hb mem live → Std lim → d+24 ≤ lim.depth →
    o.fr₀ ≤ oc → oc+h2Q3KColWs o.D ≤ lim.space → ((h2Q3KW x : ℕ) : ℤ) ≤ lim.word →
    IMeets lim P A.octx d [(o.r₀ : ℤ),(z.val : ℤ),(if right then 1 else 0),(oc : ℤ)] mem live
      (c*h2Q3KY o.D)
      (fun _ μ' r' => SameOutside mem μ' oc (h2Q3KColWs o.D) ∧ live ⊆ r' ∧
        ∃ (ctx : ℕ) (run : ℤ), Seg μ' oc [(ctx : ℤ),run] ∧ oracleLightDenseSpan r' oc 2 ∧
          |run| ≤ lim.word ∧ (ctx : ℤ) ≤ lim.word ∧
          H2Q3KOperOK lim P A.oper (mid x hp+outer x hp) right run ctx (oc+h2Q3KColWs o.D)
            (c*(h2QSites x hp+1)^3) (h2Q3KOp hn source plan b hb z right) μ' r')

/-- (F1b) `dict(r₀, oc, side, dst, w)`: one capped dictionary. Reads `[ctx, run]` at `oc`; for
every capped base of rank `j`, `dst+j ↦ h2Q3KDictVal D right operand (leaf j)`. Workspace
`[w, w+h2Q3KColWs D)`.

Algorithm/templates: the old 48-word seeded dictionary entry, relocated (all its procedures take
their indices as parameters): `selectorHighSeededDictionaryEntry_meets` (seed, two place tables,
prepared sweep), the seed via `selectorHighDictionarySeedPhysicalPipeline_meets` with the
operand reader `A.oper` (its `hOperand` from `H2Q3KOperOK`, the digit cells by
`selectorHighDictionaryRawDescriptor_digits`), the sweep `selectorHighPreparedDictionarySchedule_meets`,
the output by `selectorHighDictionaryPhysicalRankedOutput`. The sites and caps come from the
descriptor (`H2ADictNat`: `siteTab`, `capTab`, over `Fin sites` through `e`); transport the ranks
to `D.I` with `StrictMono e` and `e ∘ position = finSumFinEquiv`. Raw rows `12^L ≤ count`
(`selectorHighDictionaryRawRows_le_cappedCount`). Clock per raw row: the reader fuel. -/
def H2Q3KDictSpec (Q : H2MDictReq) (ps : PlanStage) (c : ℕ) (A : H2Q3KAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (mem : ℕ → ℤ) (live : Set ℤ) (o : H2Q3KObj x hp) (right : Bool)
    (operand : WalshOperandWords (mid x hp+outer x hp) → ℤ) (B : ℕ) (oc ctx fuel dst w : ℕ)
    (run : ℤ), o.Rec Q ps lim hn source plan b hb mem live → Std lim → d+24 ≤ lim.depth →
    Seg mem oc [(ctx : ℤ),run] → oracleLightDenseSpan live oc 2 → o.fr₀ ≤ oc →
    H2Q3KOperOK lim P A.oper (mid x hp+outer x hp) right run ctx (oc+h2Q3KColWs o.D) fuel operand
      mem live →
    |run| ≤ lim.word → (ctx : ℤ) ≤ lim.word →
    (∀ u, |operand u| ≤ B) → (((B+1)*16^(h2QSites x hp+1) : ℕ) : ℤ) ≤ lim.word →
    oc+h2Q3KColWs o.D ≤ dst → dst+o.D.count ≤ w → w+h2Q3KColWs o.D ≤ lim.space →
    ((h2Q3KW x : ℕ) : ℤ) ≤ lim.word →
    IMeets lim P A.dict d [(o.r₀ : ℤ),(oc : ℤ),(if right then 1 else 0),(dst : ℤ),(w : ℤ)] mem live
      (c*((o.D.count+1)*((h2QSites x hp+1)^4+fuel)))
      (fun _ μ' r' => SameOn (fun y => (y < dst ∨ dst+o.D.count ≤ y) ∧
          (y < w ∨ w+h2Q3KColWs o.D ≤ y)) mem μ' ∧ live ⊆ r' ∧
        oracleLightDenseSpan r' dst o.D.count ∧
        ∀ j : Fin o.D.count, μ' (dst+j.val) = h2Q3KDictVal o.D right operand (h2Q3KLeaf o.D j))

/-- (F1c) `obs(r₀, z, values, w)`: the observations of request `z`,
`values+j ↦ h2Q3DObs z (leaf j)`. Workspace `[w, w+3·h2Q3KColWs D+2·count)`.

Algorithm: `octx(r₀,z,0,w)`, `octx(r₀,z,1,w+ColWs)`, `dict(r₀,w,0,uL,w')`,
`dict(r₀,w+ColWs,1,uR,w')` with `uL = w+2·ColWs`, `uR = uL+count`, `w' = uR+count` (the second
`dict` keeps the first context and `uL`: frames), then `values+j := uL[j]·uR[j]` (one loop).
Values: `h2Q3K_obs_eq`; the operand bound `B` and the word facts from `h2Q3K_words`. -/
def H2Q3KObsSpec (Q : H2MDictReq) (ps : PlanStage) (c : ℕ) (A : H2Q3KAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (mem : ℕ → ℤ) (live : Set ℤ) (o : H2Q3KObj x hp) (z : Fin (h2QReqs x hp)) (values w : ℕ),
    o.Rec Q ps lim hn source plan b hb mem live → Std lim → d+26 ≤ lim.depth →
    o.fr₀ ≤ values → values+o.D.count ≤ w → w+(3*h2Q3KColWs o.D+2*o.D.count) ≤ lim.space →
    ((h2Q3KW x : ℕ) : ℤ) ≤ lim.word →
    IMeets lim P A.obs d [(o.r₀ : ℤ),(z.val : ℤ),(values : ℤ),(w : ℤ)] mem live
      (c*h2Q3KY o.D)
      (fun _ μ' r' => SameOn (fun y => (y < values ∨ values+o.D.count ≤ y) ∧
          (y < w ∨ w+(3*h2Q3KColWs o.D+2*o.D.count) ≤ y)) mem μ' ∧ live ⊆ r' ∧
        oracleLightDenseSpan r' values o.D.count ∧
        ∀ j : Fin o.D.count,
          μ' (values+j.val) = h2Q3DObs hn source plan b hb o.D.position z (h2Q3KLeaf o.D j))

/-- (F2) `links(r₀, lk, dst, zc, w)`: the capped zeta link table `H2Q3KLinksAt D lk dst zc`
(`5·count·sites` cells at `lk`). Workspace `[w, w+h2Q3KColWs D)`.
-/
def H2Q3KLinksSpec (Q : H2MDictReq) (ps : PlanStage) (c : ℕ) (A : H2Q3KAddr) (P : Program) :
    Prop :=
  ∀ (lim : Limits) (d : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (mem : ℕ → ℤ) (live : Set ℤ) (o : H2Q3KObj x hp) (lk dst zc w : ℕ),
    o.Rec Q ps lim hn source plan b hb mem live → Std lim → d+12 ≤ lim.depth →
    o.fr₀ ≤ lk → lk+5*o.D.count*h2QSites x hp ≤ w → w+h2Q3KColWs o.D ≤ lim.space →
    dst+o.D.count*(h2QSites x hp+1) ≤ w → zc < w →
    ((h2Q3KW x : ℕ) : ℤ) ≤ lim.word →
    IMeets lim P A.links d [(o.r₀ : ℤ),(lk : ℤ),(dst : ℤ),(zc : ℤ),(w : ℤ)] mem live
      (c*((o.D.count+1)*(h2QSites x hp+1)^4))
      (fun _ μ' r' => SameOn (fun y => (y < lk ∨ lk+5*o.D.count*h2QSites x hp ≤ y) ∧
          (y < w ∨ w+h2Q3KColWs o.D ≤ y)) mem μ' ∧ live ⊆ r' ∧
        oracleLightDenseSpan r' lk (5*o.D.count*h2QSites x hp) ∧
        H2Q3KLinksAt o.D μ' lk dst zc)

open Classical in
/-- (F3) `szeta`: the LCM seed and the capped zeta passes, the 13-word ABI of
`oracleLightLCMSeedZetaBody`. This is `oracleLightLCMCappedSeedZeta_meets` together with
`oracleLightLCMCappedSeedZeta_initialized`, **re-proved with index parameters**: the bodies that
call fixed indices (`oracleLightLCMSeedZetaBody` → 59/61, `oracleLightLCMSeedEntryBody` → 56/58,
`oracleLightLCMWeightSweepBody` → 54) are copied with parameters; the library holds them with
`selectorHighZetaPassBody`, `selectorHighZetaScheduleBody`, `selectorHighRedistributionSeedSweepBody`,
`selectorHighRedistributionWeightReadBody`, `walshRedistributionWeightSetupBody`,
`walshRedistributionWeightsBody`, `walshLCMBody`, `walshGcdBody`, `emodBody`,
`exactQuotientBody` (their lemmas already take `P[i]? = some _`). Clock: the existing time
`oracleLightLCMSeedEntryTime H count+selectorHighZetaScheduleTime count passes+40`, bounded by
`oracleLightLCMSeedEntryTime_le`. -/
def H2Q3KSzetaSpec (c : ℕ) (A : H2Q3KAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) {I G : Type} [Fintype I] [LinearOrder I] (sites : G → Finset I)
    (cap : G → ℕ) (query : I → Option (Bool × Bool)) (observe : (I → Option (Bool × Bool)) → ℤ)
    (B : ℤ) (n powers scratch weightBase orders values t a dst links zeroCell : ℕ)
    (μ : ℕ → ℤ) (ready : Set ℤ),
    let count := ∑ code, alignedMaskBlockSize sites cap code
    let H := Fintype.card (alignedBasePrivateSites query)
    let baseline := (ordinaryLeafSites query).card
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let leaf := fun j : Fin count => (ranking.symm j).val
    let seed := alignedSharedScaledRedistributionSeed (Nat.lcmUpto H) baseline a t observe
    let fallback : {base // AlignedBaseWithinCaps sites cap base} :=
      ⟨fun _ => some (false,false),by intro group; simp⟩
    let lookup := fun base =>
      if h : AlignedBaseWithinCaps sites cap base then ranking ⟨base,h⟩ else ranking fallback
    let schedule := (Finset.univ.sort : List I).reverse
    let passes := schedule.length
    0 < n → H ≤ 6*(Nat.log 2 n+1) →
    d+8 ≤ lim.depth →
    scratch+(Nat.log 2 (2^(10*H)+1)+2) ≤ lim.space →
    powers+walshRedistributionWeightBits H ≤ scratch →
    weightBase+(H+1)^2 ≤ scratch →
    Apart weightBase ((H+1)^2) powers (walshRedistributionWeightBits H) →
    (lim.space : ℤ) ≤ lim.word → (2*n : ℤ)^132 ≤ lim.word →
    Seg μ powers (powList 2 (walshRedistributionWeightBits H)) →
    a ≤ t → a ≤ H → (t : ℤ) ≤ lim.word →
    orders+count ≤ scratch → values+count ≤ scratch → dst+count ≤ lim.space →
    Apart orders count weightBase ((H+1)^2) → Apart values count weightBase ((H+1)^2) →
    Apart dst count orders count → Apart dst count values count →
    Apart dst (count*(passes+1)) weightBase ((H+1)^2) →
    Apart dst (count*(passes+1)) powers (walshRedistributionWeightBits H) →
    (∀ j : Fin count, μ (orders+j.val) = (((ordinaryLeafSites (leaf j)).card-baseline : ℕ) : ℤ) ∧
      μ (values+j.val) = observe (leaf j) ∧ |observe (leaf j)| ≤ lim.word ∧
      (Nat.lcmUpto H : ℤ)*|observe (leaf j)| ≤ lim.word) →
    links+5*count*passes ≤ scratch → dst+count*(passes+1) ≤ lim.space →
    Apart dst (count*(passes+1)) links (5*count*passes) →
    Apart links (5*count*passes) weightBase ((H+1)^2) →
    (5*count : ℕ) ≤ lim.word → (5 : ℤ) ≤ lim.word → (passes : ℤ)+1 ≤ lim.word →
    0 ≤ B → 5^passes*B ≤ lim.word →
    (zeroCell < scratch ∧ Outside dst (count*(passes+1)) zeroCell ∧
      Outside weightBase ((H+1)^2) zeroCell ∧ μ zeroCell = 0) →
    (∀ i : Fin count, |seed (leaf i)| ≤ B) →
    (∀ k (hk : k < passes) (i : Fin count) (j : Fin 5),
      μ (links+5*count*k+(5*i.val+j.val)) =
        (highZetaRankAddress leaf lookup schedule[k] (dst+count*k) zeroCell i j : ℤ)) →
    oracleLightDenseSpan ready powers (walshRedistributionWeightBits H) →
    oracleLightDenseSpan ready orders count → oracleLightDenseSpan ready values count →
    oracleLightDenseSpan ready links (5*count*passes : ℕ) → (zeroCell : ℤ) ∈ ready →
    IMeets lim P A.szeta d
      [H,powers,walshRedistributionWeightBits H,scratch,weightBase,count,orders,values,t,a,dst,
        passes,links] μ ready
      (c*((count+1)*(passes+H+1)^4))
      (fun _ μ' r' => ready ⊆ r' ∧ oracleLightDenseSpan r' (dst+count*passes : ℕ) count ∧
        (∀ i : Fin count, μ' (dst+count*passes+i.val) = (alignedCappedZetaTable sites cap seed).get i) ∧
        (∀ z < scratch, Outside dst (count*(passes+1)) z →
          Outside weightBase ((H+1)^2) z → μ' z = μ z))

/-- (F4) `store`: `selectorHighZetaColumnStoreBody` (args `[count, src, dst+col, jobs]`),
`dst+i·jobs+col ↦ src+i`. From `selectorHighZetaColumnStore_meets` and
`selectorHighZetaColumnStore_initialized`. -/
def H2Q3KStoreSpec (c : ℕ) (A : H2Q3KAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d count src dst jobs col : ℕ) (μ : ℕ → ℤ) (ready : Set ℤ),
    Std lim → col < jobs → jobs ≤ lim.space → src+count ≤ lim.space →
    dst+count*jobs ≤ lim.space → Apart src count dst (count*jobs) →
    (∀ i < count, |μ (src+i)| ≤ lim.word) → oracleLightDenseSpan ready src count →
    IMeets lim P A.store d [(count : ℤ),(src : ℤ),((dst+col : ℕ) : ℤ),(jobs : ℤ)] μ ready
      (c*(count+1))
      (fun _ μ' r' => ready ⊆ r' ∧ (∀ i < count, μ' (dst+i*jobs+col) = μ (src+i)) ∧
        (∀ i < count, ((dst+i*jobs+col : ℕ) : ℤ) ∈ r') ∧
        ∀ z, (∀ i < count, z ≠ dst+i*jobs+col) → μ' z = μ z)

/-- (F5) **The stage body** at `driver`, on the tabs record `o` at `r₀ = o.r₀`, `fr₀ = o.fr₀`
(the algorithm and layout of the module doc). Cells below `fr₀` are unchanged. Time
`c·(h2Q3KFillWork D+1)`.

Obligations: the header and `H2ADictAt` (`ctx` and `H2QCtxOk` from the `H2Q3DRed` record at
`r₁`, framed by `frontierH2C5Q_passFrame`; the facts of `H2Q3DictFacts`; the zeta identity per
request column from the column's representative, `h2Q3K_obsZeta`, `h2Q3K_queryCounts`); unused
columns are zero (the zeroing pass, untouched by `store`); `H2Q3KWordsAt` by frame (below `fr₀`).
The word facts of `szeta` (`(2n)^132`, `B = max |seed|`, `5^sites·B`) from `h2Q3K_words`
and `h2Q3K_guard`. -/
def H2Q3KDriverSpec (Q : H2MDictReq) (ps : PlanStage) (c : ℕ) (A : H2Q3KAddr) (P : Program) :
    Prop :=
  ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (mem : ℕ → ℤ) (live : Set ℤ) (o : H2Q3KObj x hp),
    o.Rec Q ps lim hn source plan b hb mem live → Std lim → d+32 ≤ lim.depth →
    o.fr₀+h2Q3KFillCells o.D ≤ lim.space → ((h2Q3KW x : ℕ) : ℤ) ≤ lim.word →
    ∃ body, P[A.driver]? = some body ∧
      ∃ (out : State) (t : ℕ) (live' : Set ℤ) (r' : ℕ),
        t ≤ c*(h2Q3KFillWork o.D+1) ∧
        OracleNativeInitializedExec lim P d body ⟨frame [(b : ℤ),(o.r₀ : ℤ),(o.fr₀ : ℤ)],mem⟩ out t
          live live' ∧
        out.loc 0 = (r' : ℤ) ∧ o.fr₀ ≤ r' ∧ r'+3 ≤ o.fr₀+h2Q3KFillCells o.D ∧
        out.mem r' = ((r'+3 : ℕ) : ℤ) ∧ ((r' : ℕ) : ℤ) ∈ live' ∧ (∀ z < o.fr₀, out.mem z = mem z) ∧
        H2Q3KFilled Q ps lim x hp hn source plan b hb out.mem live' r' (r'+3)

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' `bank` fill: shared tools of the part sub-skeletons

* **Sub-parts** (`H2Q3KSub`): a part's private library is linked from relocatable sub-parts over
  the part's own address record `α`, in the same way as `H2Q3KPart` over `H2Q3KAddr`.
  That part's library at `A` is installed at
  `base = own A 0 - ent 0`, so the sub-addresses are computed from that base.
* **The transported dictionary** (`h2Q3KTSites`, `h2Q3KTCount`, `h2Q3KTLeaf`, `H2Q3KTLinksAt`).
  The legacy procedures (the link schedule, the seeded dictionary) are proved over
  `Fin ((M+k)+(M+k)) = Fin (h2QSites x hp)`, but the descriptor's dictionary is over `D.I`. The
  descriptor (`H2ADictNat`) gives `e : D.I ≃ Fin sites` with `StrictMono e`. The objects over
  `Fin sites` use the pushed sites `g ↦ (D.sites g).map e`. The transport lemmas
  follow from the rank formula `h2q3m2_rank_formula`.
* **Restricted limits** (`h2Q3KLim`). Legacy postconditions only frame the cells below their
  frontier `fr`, and their scratch is everything at or above `fr`. A part runs the legacy
  procedure under `⟨lim.word, top, lim.depth⟩` with `top` the end of its workspace. The tool
  `h2Q3K_iexec_restrict` turns that run into a run under `lim` that leaves every cell
  `≥ top` unchanged. This gives the upper frame of `H2Q3KLinksSpec` and `H2Q3KDictSpec`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## Sub-parts -/

/-- A relocatable sub-part of a fill part's private library, over the address record `α`. -/
structure H2Q3KSub (α : Type) (m : ℕ) (own : α → Fin m → ℕ) (Need Give : α → Program → Prop) where
  lib : α → Program
  len : ℕ
  hlen : ∀ A, (lib A).length = len
  ent : Fin m → ℕ
  spec : ∀ (A : α) (P : Program) (base : ℕ), (∀ i, own A i = base+ent i) →
    Installed P base (lib A) → Need A P → Give A P

/-- An installed concatenation installs both halves (as `h2Q3S_installed_append`). -/
theorem h2Q3K_installed_append {P : Program} {base : ℕ} {l₁ l₂ : Program}
    (h : Installed P base (l₁ ++ l₂)) : Installed P base l₁ ∧ Installed P (base+l₁.length) l₂ := by
  constructor
  · intro i hi
    rw [h i (by simp; omega), List.getElem?_append_left hi]
  · intro i hi
    have := h (l₁.length+i) (by simp; omega)
    rw [← Nat.add_assoc] at this
    rw [this, List.getElem?_append_right (by omega)]
    simp

/-- An installed list gives the code of each of its slots. -/
theorem h2Q3K_installed_get {P : Program} {base : ℕ} {l : Program} (h : Installed P base l)
    (i : ℕ) (hi : i < l.length) : P[base+i]? = some l[i] := by
  rw [h i hi]
  exact List.getElem?_eq_getElem hi

/-! ## Restricted limits -/

/-- The limits `lim` with the space cut down to `top`. -/
def h2Q3KLim (lim : Limits) (top : ℕ) : Limits := ⟨lim.word, top, lim.depth⟩

/-! ## The transported dictionary (over `Fin sites`) -/

section Transport

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

/-- The site groups pushed to `Fin sites` along `e`. -/
def h2Q3KTSites (D : H2ADict x hp) (e : D.I ≃ Fin (h2QSites x hp)) :
    D.SG → Finset (Fin (h2QSites x hp)) :=
  fun g => (D.sites g).map e.toEmbedding

open Classical in
/-- The number of capped bases over `Fin sites`. It equals `D.count` (`h2Q3KT_count`). -/
def h2Q3KTCount (D : H2ADict x hp) (e : D.I ≃ Fin (h2QSites x hp)) : ℕ :=
  ∑ code, alignedMaskBlockSize (h2Q3KTSites D e) D.cap code

open Classical in
/-- The capped base of rank `j` over `Fin sites`. -/
def h2Q3KTLeaf (D : H2ADict x hp) (e : D.I ≃ Fin (h2QSites x hp)) (j : Fin (h2Q3KTCount D e)) :
    Fin (h2QSites x hp) → Option (Bool × Bool) :=
  ((alignedCappedBaseOffsetRank (h2Q3KTSites D e) D.cap (alignedBlockOffsets _) rfl).symm j).val

open Classical in
/-- `H2Q3KLinksAt` over `Fin sites`: the conclusion of
`oracleLightHighCappedZetaLinkSchedule_produces` for the pushed sites. -/
def H2Q3KTLinksAt (D : H2ADict x hp) (e : D.I ≃ Fin (h2QSites x hp)) (mem : ℕ → ℤ)
    (links dst zc : ℕ) : Prop :=
  let sites := h2Q3KTSites D e
  let count := h2Q3KTCount D e
  let ranking := alignedCappedBaseOffsetRank sites D.cap (alignedBlockOffsets _) rfl
  let leaf := fun j : Fin count => (ranking.symm j).val
  let fallback : {base // AlignedBaseWithinCaps sites D.cap base} :=
    ⟨fun _ => some (false,false),by intro group; simp⟩
  let lookup := fun base =>
    if h : AlignedBaseWithinCaps sites D.cap base then ranking ⟨base,h⟩ else ranking fallback
  let schedule := (Finset.univ.sort : List (Fin (h2QSites x hp))).reverse
  ∀ k (hk : k < schedule.length) (i : Fin count) (j : Fin 5),
    mem (links+5*count*k+(5*i.val+j.val)) =
      (highZetaRankAddress leaf lookup schedule[k] (dst+count*k) zc i j : ℤ)

/-- The dictionary value of side `right` at a leaf over `Fin sites` (`L+L`), in the form of
`selectorHighDictionaryPhysicalRankedOutput`. -/
def h2Q3KTDictVal (right : Bool) (operand : WalshOperandWords (mid x hp+outer x hp) → ℤ)
    (w : Fin (h2QSites x hp) → Option (Bool × Bool)) : ℤ :=
  (if right then highWalshRightDictionary else highWalshLeftDictionary) operand (w ∘ finSumFinEquiv)

end Transport

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F1a `octx`/`oper`: sub-skeleton (formats and specifications)

## The cost risk, settled

`octx` materializes the **whole operand table** of side `right` of request `z`:
`tab + idx u ↦ h2Q3KOp z right u` for all `12^L` operand words `u` (`L = mid+outer`). The reader
`oper` then only computes the mixed-radix index `idx u` from the two digit words and does one
read, in `O(L)` steps.

* operand table: `12^L ≤ count` cells;
* gated band table: `2^L·4^k·4^k·4^M = 8^L ≤ count` cells (block by its mask code `< 2^L`,
  then the normal word, the frequency word, and the two middle words);
* locator matrices `Γ, Ξ` (`L·L` cells) and the good table (`2^L` cells).

Work per `octx` call:

* the locator matrices (the greedy `deterministicBinaryLocatorMatrices`, over `C(L,M)` subsets)
  and the good table: `2^{1.1L}·poly ≪ count`;
* the band: the source cells from `red`, then an **in-place fast Walsh transform** over the `k`
  frequency bits, `8^L·k` steps (a naive sum per cell costs `8^L·2^k`, about `2^{3.8L}`, which
  is too much), then translation and gate per cell: `8^L·poly`;
* the operand table: `12^L·poly(L)` (one locator read, a crop test over at most `pairC` regions,
  and one band read per word).

All of these fit in `c·(count+1)·(sites+1)^4`.

## Layout of the octx frame `[oc, oc+ColWs)` (`S = sites`, `cnt = count`)

| cells | content |
|---|---|
| `oc, oc+1` | `[ctx, run]` with `ctx = oc+2` |
| `oc+2 .. oc+4` | the reader record `[tab, p4, p3]` |
| `oc+5 .. oc+7` | the band key `[slab, bandNo, b]` (`H2Q3K1aKeyAt`, written by `top`) |
| `p4 = oc+8` | `powList 4 (L+1)` |
| `p3 = oc+8+(S+1)` | `powList 3 L` |
| `lc = h2q3k1aLc oc S` | `Γ` (rows `0..M-1`), `Ξ` (rows `M..L-1`), `L` columns each; then the good table at `lc+L·L` |
| `tb = h2q3k1aTb oc S cnt` | the gated band table (`h2q3k1aCell`) |
| `tab = h2q3k1aTab oc S cnt` | the operand table (`h2q3k1aIdx`) |
| `[h2q3k1aWk oc S cnt, oc+ColWs)` | sub-part scratch (`≥ 32·(cnt+1)·(S+8)²` cells) |

## Sub-parts

| sub-part | ABI | spec |
|---|---|---|
| K1a-r `oper` (body fixed here) | `walshWeightedReadWords` | `H2Q3K1aReaderSpec` |
| K1a-a `loc` | `[r₀, oc]` | `H2Q3K1aLocSpec` |
| K1a-b `band` | `[r₀, z, side, oc]` | `H2Q3K1aBandSpec` |
| K1a-c `fill` | `[r₀, z, side, oc]` (reads `run` at `oc+1`) | `H2Q3K1aFillSpec` |
| K1a-t `top` (`octx`) | `[r₀, z, side, oc]` | `H2Q3K1aTopSpec` (= `H2Q3KOctxSpec`) |
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## Encodings -/

/-- A bit word as a number. -/
def h2q3k1aBits {m : ℕ} (f : Fin m → Bool) : ℕ := ∑ i, if f i then 2^i.val else 0

/-- The mask code of a site set. -/
def h2q3k1aMask {n : ℕ} (Q : Finset (Fin n)) : ℕ := ∑ i ∈ Q, 2^i.val

/-- The operand-table index of an operand word: `Σ u.1 i·4^i + 4^L·Σ u.2 i·3^i < 12^L`. -/
def h2q3k1aIdx {L : ℕ} (u : WalshOperandWords L) : ℕ :=
  (∑ i, (u.1 i).val*4^i.val)+4^L*∑ i, (u.2 i).val*3^i.val

/-- The band-table cell of `(Q, normal, freq, h)` (`< 8^(M+k)`). -/
def h2q3k1aCell {M k : ℕ} (Q : WalshBandBlock M k) (normal freq : Fin k → Bool)
    (h : (Fin M → Bool) × (Fin M → Bool)) : ℕ :=
  h2q3k1aMask Q.1*4^(M+k)+(h2q3k1aBits normal*2^k+h2q3k1aBits freq)*4^M+
    h2q3k1aBits h.1*2^M+h2q3k1aBits h.2

/-! ## Layout -/

def h2q3k1aLc (oc S : ℕ) : ℕ := oc+16*(S+8)^2
def h2q3k1aTb (oc S cnt : ℕ) : ℕ := h2q3k1aLc oc S+S*S+cnt
def h2q3k1aTab (oc S cnt : ℕ) : ℕ := h2q3k1aTb oc S cnt+cnt
def h2q3k1aWk (oc S cnt : ℕ) : ℕ := h2q3k1aTab oc S cnt+cnt

/-! ## Mathematical objects -/

section Math

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

/-- The gated band of side `right` of request `z` (the `left'`/`right'` of
`walshRegionalSourceGatedOperands` in `h2Q3KOps`). -/
def h2q3k1aBand (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) (z : Fin (h2QReqs x hp)) (right : Bool) :
    WalshBandTransform ℤ (mid x hp) (outer x hp) :=
  let layout := oracleUnitPackedLayout x (finProdFinEquiv.symm z).1.val hp
  let M := layout.middleBits
  let k := outer x hp
  let good := selectorPhysicalGoodCatalog M k
  let order := selectorPhysicalSortedSuffixRank good
  let width := selectorPhysicalBandWidth good
  let pos := layout.positions source hn
  let l := (finProdFinEquiv pos.1).val
  let r := (finProdFinEquiv pos.2).val
  let pair := APSP.PriceCertificate.deterministicBinaryLocatorMatrices M k Finset.univ
  if right then
    walshRegionalSourceGatedBand true (layout.physicalWalshBand true source good order (r/width))
      pair.1 plan.shiftsL plan.shiftsR (finProdFinEquiv.symm ⟨b,hb⟩).1
      (finProdFinEquiv.symm ⟨b,hb⟩).2 plan.regions plan.sites plan.capR
  else
    walshRegionalSourceGatedBand false (layout.physicalWalshBand false source good order (l/width))
      pair.1 plan.shiftsL plan.shiftsR (finProdFinEquiv.symm ⟨b,hb⟩).1
      (finProdFinEquiv.symm ⟨b,hb⟩).2 plan.regions plan.sites plan.capL

/-- The run of request `z`. -/
def h2q3k1aRun (z : Fin (h2QReqs x hp)) : ℤ :=
  ((finProdFinEquiv.symm z).2.val : ℤ)-((mid x hp+outer x hp : ℕ) : ℤ)

/-- The slab `q/n²` of request `z = (q, ρ)`: the physical band depends on `q` only through it
(`l2bk_physicalWalshBand_congr`). -/
def h2q3k1aSlab (z : Fin (h2QReqs x hp)) : ℕ := (finProdFinEquiv.symm z).1.val/(x.n*x.n)

/-- The band number of side `right` of request `z` (`ℓ/width` or `r/width` in `h2q3k1aBand`). -/
def h2q3k1aBandNo (hn : 0 < x.n) (source : ℕ → ℤ) (z : Fin (h2QReqs x hp)) (right : Bool) : ℕ :=
  let layout := oracleUnitPackedLayout x (finProdFinEquiv.symm z).1.val hp
  let width := selectorPhysicalBandWidth (selectorPhysicalGoodCatalog layout.middleBits (outer x hp))
  let pos := layout.positions source hn
  if right then (finProdFinEquiv pos.2).val/width else (finProdFinEquiv pos.1).val/width

/-- The operand from the gated band. -/
theorem h2q3k1a_op_eq (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) (z : Fin (h2QReqs x hp)) (right : Bool) :
    h2Q3KOp hn source plan b hb z right =
      walshRegionalCrop plan.regions plan.sites (if right then plan.capR else plan.capL)
        (if right then plan.capL else plan.capR)
        (fun w => walshGlobalOperand right (selectorPhysicalGoodCatalog (mid x hp) (outer x hp))
          (APSP.PriceCertificate.deterministicBinaryLocatorMatrices (mid x hp) (outer x hp)
            Finset.univ).1
          (APSP.PriceCertificate.deterministicBinaryLocatorMatrices (mid x hp) (outer x hp)
            Finset.univ).2
          (h2q3k1aBand hn source plan b hb z right) (h2q3k1aRun z) w.1 w.2) := by
  cases right <;> rfl

end Math

/-! ## Memory records -/

/-- The reader record at `ctx`: `[tab, p4, p3]`, the place tables, and the operand table, all
initialized and below `top`. -/
def H2Q3K1aCtxAt (mem : ℕ → ℤ) (live : Set ℤ) (L ctx top : ℕ)
    (operand : WalshOperandWords L → ℤ) : Prop :=
  ∃ tab p4 p3 : ℕ, Seg mem ctx [(tab : ℤ),(p4 : ℤ),(p3 : ℤ)] ∧ oracleLightDenseSpan live ctx 3 ∧
    Seg mem p4 (powList 4 (L+1)) ∧ oracleLightDenseSpan live p4 (L+1) ∧
    Seg mem p3 (powList 3 L) ∧ oracleLightDenseSpan live p3 L ∧
    (∀ u, mem (tab+h2q3k1aIdx u) = operand u) ∧ oracleLightDenseSpan live tab (12^L) ∧
    ctx+3 ≤ top ∧ p4+(L+1) ≤ top ∧ p3+L ≤ top ∧ tab+12^L ≤ top

/-- The locator record at `lc`: `Γ`, `Ξ` as `0/1` cells and the good table by mask code. -/
def H2Q3K1aLocAt (mem : ℕ → ℤ) (live : Set ℤ) (M k lc : ℕ) : Prop :=
  (∀ (i : Fin M) (j : Fin (M+k)), mem (lc+i.val*(M+k)+j.val) =
    (((APSP.PriceCertificate.deterministicBinaryLocatorMatrices M k Finset.univ).1 i j).val : ℤ)) ∧
  (∀ (i : Fin k) (j : Fin (M+k)), mem (lc+(M+i.val)*(M+k)+j.val) =
    (((APSP.PriceCertificate.deterministicBinaryLocatorMatrices M k Finset.univ).2 i j).val : ℤ)) ∧
  (∀ Q : WalshBandBlock M k, mem (lc+(M+k)*(M+k)+h2q3k1aMask Q.1) =
    if Q ∈ selectorPhysicalGoodCatalog M k then 1 else 0) ∧
  oracleLightDenseSpan live lc ((M+k)*(M+k)+2^(M+k))

/-- The gated band table at `tb`. -/
def H2Q3K1aBandAt (mem : ℕ → ℤ) (live : Set ℤ) {M k : ℕ} (band : WalshBandTransform ℤ M k)
    (tb : ℕ) : Prop :=
  (∀ Q normal freq h, mem (tb+h2q3k1aCell Q normal freq h) = band Q normal freq h) ∧
  oracleLightDenseSpan live tb (8^(M+k))

/-- The band key at `oc+5`: `[slab, bandNo, b]`. The band needs it: `slab` and `bandNo` cost
`Θ(log n)` divisions from `z` (outside the band's clock, which is `n`-free), and the shift pair
`(i, j)` of `b` is not otherwise reachable. `top` writes it. -/
def H2Q3K1aKeyAt (mem : ℕ → ℤ) (live : Set ℤ) (oc slab bandNo b : ℕ) : Prop :=
  Seg mem (oc+5) [(slab : ℤ),(bandNo : ℤ),(b : ℤ)] ∧ oracleLightDenseSpan live (oc+5) 3

/-! ## The reader (fixed) -/

/-- The operand reader (locals as `walshWeightedReadWords`: `0 np, 1 op, 2 L, 3 bit, 4 run,
5 powers, 6 ctx`): `ret = tab[Σ np[i]·4^i + 4^L·Σ op[i]·3^i]`. -/
def h2q3k1aReaderBody : Stmt :=
  .set 7 (M (v 6 +' k 0)) ;; .set 8 (M (v 6 +' k 1)) ;; .set 9 (M (v 6 +' k 2)) ;;
  .set 10 (k 0) ;; .set 11 (k 0) ;;
  .for 12 (v 2)
    (.set 10 (v 10 +' (M (v 0 +' v 12) *' M (v 8 +' v 12))) ;;
      .set 11 (v 11 +' (M (v 1 +' v 12) *' M (v 9 +' v 12)))) ;;
  .set 13 (M (v 8 +' v 2)) ;;
  .set 0 (M ((v 7 +' v 10) +' (v 13 *' v 11)))

/-- (K1a-r) The reader at `A.oper` meets the reader contract on every reader record. -/
def H2Q3K1aReaderSpec (cr : ℕ) (pOper : ℕ) (P : Program) : Prop :=
  ∀ (lim : Limits) (L : ℕ) (right : Bool) (run : ℤ) (ctx top : ℕ)
    (operand : WalshOperandWords L → ℤ) (μ₀ : ℕ → ℤ) (live₀ : Set ℤ),
    Std lim → ((12^L : ℕ) : ℤ) ≤ lim.word → (top : ℤ) ≤ lim.word →
    H2Q3K1aCtxAt μ₀ live₀ L ctx top operand →
    H2Q3KOperOK lim P pOper L right run ctx top (cr*(L+1)) operand μ₀ live₀

/-! ## Sub-part addresses and specifications -/

/-- The sub-part addresses of F1a. -/
structure H2Q3K1aAddr where
  octx : ℕ
  oper : ℕ
  loc : ℕ
  band : ℕ
  fill : ℕ

/-- The common hypotheses of the F1a sub-specs: the objects `o` of `mem₀`, the octx frame `oc`,
and the current memory `mem`, which agrees with `mem₀` below `oc`. -/
def H2Q3K1aPre (Q : H2MDictReq) (ps : PlanStage) (lim : Limits) (d : ℕ) {x : OracleInst}
    [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem₀ mem : ℕ → ℤ) (live₀ live : Set ℤ)
    (o : H2Q3KObj x hp) (oc : ℕ) : Prop :=
  o.Rec Q ps lim hn source plan b hb mem₀ live₀ ∧ Std lim ∧ d+20 ≤ lim.depth ∧
  o.fr₀ ≤ oc ∧ oc+h2Q3KColWs o.D ≤ lim.space ∧ ((h2Q3KW x : ℕ) : ℤ) ≤ lim.word ∧
  (∀ y < oc, mem y = mem₀ y) ∧ live₀ ⊆ live

/-- The frame of an F1a sub-part writing `[out, out+n)` and the scratch above
`h2q3k1aWk`: nothing else in or out of the octx frame changes. -/
def H2Q3K1aFrame (mem μ' : ℕ → ℤ) (oc S cnt ws out n : ℕ) : Prop :=
  ∀ y, Outside out n y → (y < h2q3k1aWk oc S cnt ∨ ws ≤ y) → μ' y = mem y

/-- (K1a-a) `loc(r₀, oc)`: the locator record at `lc`. -/
def H2Q3K1aLocSpec (Q : H2MDictReq) (ps : PlanStage) (c : ℕ) (A : H2Q3K1aAddr) (P : Program) :
    Prop :=
  ∀ (lim : Limits) (d : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (mem₀ mem : ℕ → ℤ) (live₀ live : Set ℤ) (o : H2Q3KObj x hp) (oc : ℕ),
    H2Q3K1aPre Q ps lim d hn source plan b hb mem₀ mem live₀ live o oc →
    IMeets lim P A.loc d [(o.r₀ : ℤ),(oc : ℤ)] mem live (c*((o.D.count+1)*(h2QSites x hp+1)^4))
      (fun _ μ' r' => H2Q3K1aFrame mem μ' oc (h2QSites x hp) o.D.count (oc+h2Q3KColWs o.D)
          (h2q3k1aLc oc (h2QSites x hp)) ((h2QSites x hp)*(h2QSites x hp)+o.D.count) ∧
        live ⊆ r' ∧ H2Q3K1aLocAt μ' r' (mid x hp) (outer x hp) (h2q3k1aLc oc (h2QSites x hp)))

/-- (K1a-b) `band(r₀, z, side, oc)`: the gated band table at `tb`, given the locator record and
the band key at `oc+5` (spec fix: without the key the band would need `b`, which no record
holds, and `Θ(log n)` divisions, which its clock does not pay). -/
def H2Q3K1aBandSpec (Q : H2MDictReq) (ps : PlanStage) (c : ℕ) (A : H2Q3K1aAddr) (P : Program) :
    Prop :=
  ps.pairC ≤ planPairC →
  ∀ (lim : Limits) (d : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (mem₀ mem : ℕ → ℤ) (live₀ live : Set ℤ) (o : H2Q3KObj x hp) (z : Fin (h2QReqs x hp))
    (right : Bool) (oc : ℕ),
    H2Q3K1aPre Q ps lim d hn source plan b hb mem₀ mem live₀ live o oc →
    H2Q3K1aLocAt mem live (mid x hp) (outer x hp) (h2q3k1aLc oc (h2QSites x hp)) →
    H2Q3K1aKeyAt mem live oc (h2q3k1aSlab z) (h2q3k1aBandNo hn source z right) b →
    IMeets lim P A.band d [(o.r₀ : ℤ),(z.val : ℤ),(if right then 1 else 0),(oc : ℤ)] mem live
      (c*((o.D.count+1)*(h2QSites x hp+1)^4))
      (fun _ μ' r' => H2Q3K1aFrame mem μ' oc (h2QSites x hp) o.D.count (oc+h2Q3KColWs o.D)
          (h2q3k1aTb oc (h2QSites x hp) o.D.count) o.D.count ∧
        live ⊆ r' ∧ H2Q3K1aBandAt μ' r' (h2q3k1aBand hn source plan b hb z right)
          (h2q3k1aTb oc (h2QSites x hp) o.D.count))

/-- (K1a-c) `fill(r₀, z, side, oc)`: the operand table at `tab`, given the locator record, the
band table and `run` at `oc+1`. -/
def H2Q3K1aFillSpec (Q : H2MDictReq) (ps : PlanStage) (c : ℕ) (A : H2Q3K1aAddr) (P : Program) :
    Prop :=
  ps.pairC ≤ planPairC →
  ∀ (lim : Limits) (d : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (mem₀ mem : ℕ → ℤ) (live₀ live : Set ℤ) (o : H2Q3KObj x hp) (z : Fin (h2QReqs x hp))
    (right : Bool) (oc : ℕ),
    H2Q3K1aPre Q ps lim d hn source plan b hb mem₀ mem live₀ live o oc →
    H2Q3K1aLocAt mem live (mid x hp) (outer x hp) (h2q3k1aLc oc (h2QSites x hp)) →
    H2Q3K1aBandAt mem live (h2q3k1aBand hn source plan b hb z right)
      (h2q3k1aTb oc (h2QSites x hp) o.D.count) →
    mem (oc+1) = h2q3k1aRun z → (oc+1 : ℤ) ∈ live →
    IMeets lim P A.fill d [(o.r₀ : ℤ),(z.val : ℤ),(if right then 1 else 0),(oc : ℤ)] mem live
      (c*((o.D.count+1)*(h2QSites x hp+1)^4))
      (fun _ μ' r' => H2Q3K1aFrame mem μ' oc (h2QSites x hp) o.D.count (oc+h2Q3KColWs o.D)
          (h2q3k1aTab oc (h2QSites x hp) o.D.count) o.D.count ∧
        live ⊆ r' ∧
        oracleLightDenseSpan r' (h2q3k1aTab oc (h2QSites x hp) o.D.count)
          (12^(mid x hp+outer x hp)) ∧
        ∀ u, μ' (h2q3k1aTab oc (h2QSites x hp) o.D.count+h2q3k1aIdx u) =
          h2Q3KOp hn source plan b hb z right u)

/-- (K1a-t) The top `octx` at `A.octx` (with the reader at `A.oper`) meets `H2Q3KOctxSpec`. -/
def H2Q3K1aTopSpec (Q : H2MDictReq) (ps : PlanStage) (c : ℕ) (A : H2Q3K1aAddr) (P : Program) :
    Prop :=
  ∀ A' : H2Q3KAddr, A'.octx = A.octx → A'.oper = A.oper → H2Q3KOctxSpec Q ps c A' P

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Round-level spec of the generic locator pass

This file gives the per-round characterization the native proof needs.

* `locCandidate d a`: the candidate of rank `a < 2^d`. It is big-endian, so coordinate `t` is
  bit `d-1-t` of `a`. This is the order of `binaryColumnCandidates`
  (`binaryColumnCandidates_eq_map`).
* `locRoundScore d W F S act B j v`: the closed-form greedy score of candidate `v` at round
  `j`. It reads only the columns `< j` of the working matrix `B`. Each active row `i`
  contributes `locRoundTerm d L r (W-1-j)`, where
  - `L = locRowList S B j v i` is `[v]` if `j ∈ S i`, followed by the columns of `B` at the
    positions `< j` of `S i`, latest first;
  - `r = locRemain S j i` is the number of positions `> j` in `S i`.
* `locPassMatrix_col_eq`: if `B` agrees with the target on the columns `< j`, and `a < 2^d` is
  the first maximizer of `a ↦ locRoundScore … B j (locCandidate d a)`, then
  column `j` of the target is `locCandidate d a`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate

noncomputable section

/-! ## Candidates -/

/-- Big-endian candidate of rank `a`. -/
def locCandidate (d a : ℕ) : Fin d → ZMod 2 := fun t => ((a / 2^(d-1-t.val) % 2 : ℕ) : ZMod 2)

theorem locCandidate_succ (d a : ℕ) (ha : a < 2^d) (b : ℕ) (hb : b < 2) :
    locCandidate (d+1) (b*2^d+a) = Fin.cons (b : ZMod 2) (locCandidate d a) := by
  funext t
  refine Fin.cases ?_ (fun t => ?_) t
  · simp only [locCandidate, Fin.cons_zero, Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero]
    congr 1
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos d), Nat.div_eq_of_lt ha,
      Nat.zero_add, Nat.mod_eq_of_lt hb]
  · simp only [locCandidate, Fin.cons_succ, Fin.val_succ]
    congr 1
    have he : d+1-1-(t.val+1) = d-1-t.val := by omega
    rw [he]
    have hlt : d-1-t.val < d := by have := t.isLt; omega
    obtain ⟨c, hc⟩ : ∃ c, d = (d-1-t.val)+(c+1) := ⟨t.val, by have := t.isLt; omega⟩
    have hpow : b*2^d = (b*2^c*2)*2^(d-1-t.val) := by
      conv_lhs => rw [hc, pow_add, pow_succ]
      ring
    rw [hpow, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.add_mul_mod_self_right]

theorem binaryColumnCandidates_eq_map (d : ℕ) :
    binaryColumnCandidates d = (List.range (2^d)).map (locCandidate d) := by
  induction d with
  | zero =>
    simp only [binaryColumnCandidates, pow_zero, List.range_one, List.map_cons, List.map_nil]
    congr 1
    funext t
    exact t.elim0
  | succ d ih =>
    simp only [binaryColumnCandidates, ih, pow_succ, Nat.mul_two, List.range_add, List.map_append,
      List.map_map]
    congr 1
    · apply List.map_congr_left
      intro a ha
      have ha' := List.mem_range.mp ha
      have := locCandidate_succ d a ha' 0 (by decide)
      simpa using this.symm
    · apply List.map_congr_left
      intro a ha
      have ha' := List.mem_range.mp ha
      have := locCandidate_succ d a ha' 1 (by decide)
      simp only [Function.comp_apply, Nat.cast_one, one_mul] at this ⊢
      exact this.symm

/-! ## First maximizers -/

theorem argmax_map_snd {V W' S : Type*} [LinearOrder S] (g : V → W') (f : W' → S)
    (xs : List V) :
    ((xs.map g).map fun v => (v, f v)).argmax Prod.snd =
      ((xs.map fun x => (x, f (g x))).argmax Prod.snd).map (fun p => (g p.1, p.2)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons]
    rw [List.argmax_cons, List.argmax_cons]
    simp only [List.map_map, Function.comp_def] at ih ⊢
    rw [ih]
    cases (xs.map fun x => (x, f (g x))).argmax Prod.snd with
    | none => rfl
    | some c =>
      simp only [Option.map_some]
      split <;> rfl

theorem bestColumn_map {V W' S : Type*} [LinearOrder S] (g : V → W') (f : W' → S)
    (xs : List V) (x0 : V) :
    bestColumn (xs.map g) (g x0) f = g (bestColumn xs x0 (f ∘ g)) := by
  unfold bestColumn
  rw [argmax_map_snd]
  simp only [Function.comp_def]
  cases (xs.map fun x => (x, f (g x))).argmax Prod.snd <;> rfl

/-- The first maximizer of a score on `range N`, as checked by a native scan. -/
theorem bestColumn_range_eq_of_first {N : ℕ} (score : ℕ → ℕ) (a : ℕ) (ha : a < N)
    (hmax : ∀ i < N, score i ≤ score a ∧ (score i = score a → a ≤ i)) :
    bestColumn (List.range N) 0 score = a := by
  have hN : 0 < N := by omega
  rw [← selectorLocatorScanWinner_eq_bestColumn score N hN]
  obtain ⟨hb, hspec⟩ := selectorLocatorScanWinner_spec score N hN
  set b := selectorLocatorScanWinner score N
  have h1 := hspec a ha
  have h2 := hmax b hb
  have heq : score a = score b := le_antisymm h1.1 h2.1
  exact le_antisymm (h1.2 heq) (h2.2 heq.symm)

/-! ## Closed-form round score -/

section Round
variable (d W F : ℕ) (S : Fin F → Finset (Fin W)) (act : Fin F → Bool)

/-- Assigned list of row `i` after placing `v` in column `j`, latest first. -/
def locRowList (B : Matrix (Fin d) (Fin W) (ZMod 2)) (j : Fin W) (v : Fin d → ZMod 2)
    (i : Fin F) : List (Fin d → ZMod 2) :=
  (if j ∈ S i then [v] else []) ++
    ((((List.finRange W).take j.val).filter fun q => decide (q ∈ S i)).reverse.map B.col)

/-- Remaining positions of row `i` after round `j`. -/
def locRemain (j : Fin W) (i : Fin F) : ℕ :=
  (((List.finRange W).drop (j.val+1)).filter fun q => decide (q ∈ S i)).length

/-- One row's contribution, for `len` remaining rounds. -/
def locRoundTerm (L : List (Fin d → ZMod 2)) (r len : ℕ) : ℕ :=
  independentScoreNumerator 2 d L.length r (binaryIndependent L) <<< (d*len-d*r)

/-- Closed-form greedy score of candidate `v` at round `j`. -/
def locRoundScore (B : Matrix (Fin d) (Fin W) (ZMod 2)) (j : Fin W) (v : Fin d → ZMod 2) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i => act i = true),
    locRoundTerm d (locRowList d W F S B j v i) (locRemain W F S j i) (W-1-j.val)

end Round

/-- The paired mask list of a pass. -/
def locPairMask {F W : ℕ} (S : Fin F → Finset (Fin W)) : List (Fin F → Bool × Bool) :=
  (List.finRange W).map fun q i => (decide (q ∈ S i), false)

theorem binaryIndependent_nil {d : ℕ} : binaryIndependent ([] : List (Fin d → ZMod 2)) = true := by
  simp [binaryIndependent]

/-- The greedy's score at round `j`, from a committed prefix that matches `B`, is the closed
form. -/
theorem locRoundScore_eq (d W F : ℕ) (S : Fin F → Finset (Fin W)) (act : Fin F → Bool)
    (B : Matrix (Fin d) (Fin W) (ZMod 2)) (j : Fin W) (v : Fin d → ZMod 2) (w : Fin 0 → ZMod 2) :
    binaryLocatorFamilyNumerator d 0 (Finset.univ.filter fun i => act i = true)
      ((locPairMask S).drop (j.val+1))
      (extendLocatorFamily ((locPairMask S)[j.val]'(by simp [locPairMask]))
        (v, w)
        (replayLocatorColumns ((locPairMask S).take j.val)
          (((List.finRange W).take j.val).map fun q => (B.col q, (0 : Fin 0 → ZMod 2)))
          (fun _ => ([], [])))) =
      locRoundScore d W F S act B j v := by
  unfold binaryLocatorFamilyNumerator locRoundScore
  apply Finset.sum_congr rfl
  intro i _
  have hmask : (locPairMask S).take j.val =
      ((List.finRange W).take j.val).map fun q i => (decide (q ∈ S i), false) := by
    simp [locPairMask, List.map_take]
  have hget : (locPairMask S)[j.val]'(by simp [locPairMask]) =
      fun i => (decide (j ∈ S i), false) := by
    simp [locPairMask]
  rw [hmask, hget]
  simp only [extendLocatorFamily, replayLocatorColumns_indexed, List.append_nil]
  have hr : ((((locPairMask S).drop (j.val+1)).map fun f => (f i).1).count true) =
      locRemain W F S j i := by
    simp [locPairMask, locRemain, List.map_drop, List.count_eq_countP,
      List.countP_eq_length_filter, Function.comp_def]
    rw [← List.map_drop, List.filter_map, List.length_map]
    rfl
  have hs : ((((locPairMask S).drop (j.val+1)).map fun f => (f i).2).count true) = 0 := by
    simp [locPairMask, List.map_drop, List.count_eq_countP, List.countP_eq_length_filter]
    intro h
    have := List.mem_of_mem_drop h
    simp at this
  have hlen : ((locPairMask S).drop (j.val+1)).length = W-1-j.val := by
    simp [locPairMask]; omega
  simp only [hr, hs, hlen]
  have hRow : (if decide (j ∈ S i) then v :: (((List.finRange W).take j.val).filter
      (fun q => decide (q ∈ S i))).reverse.map (fun q => (B.col q, (0 : Fin 0 → ZMod 2)).1)
      else (((List.finRange W).take j.val).filter
      (fun q => decide (q ∈ S i))).reverse.map (fun q => (B.col q, (0 : Fin 0 → ZMod 2)).1)) =
      locRowList d W F S B j v i := by
    unfold locRowList
    by_cases h : j ∈ S i <;> simp [h]
  have hRight : (if (false : Bool) = true then [w] else
      (((List.finRange W).take j.val).filter (fun q => (false : Bool))).reverse.map
        (fun q => (B.col q, (0 : Fin 0 → ZMod 2)).2)) = [] := by
    simp
  simp only [Bool.false_eq_true, ↓reduceIte, List.filter_false, List.reverse_nil, List.map_nil]
  rw [show (if decide (j ∈ S i) = true then v :: (((List.finRange W).take j.val).filter
      (fun q => decide (q ∈ S i))).reverse.map (fun q => (B.col q, (0 : Fin 0 → ZMod 2)).1)
      else (((List.finRange W).take j.val).filter
      (fun q => decide (q ∈ S i))).reverse.map (fun q => (B.col q, (0 : Fin 0 → ZMod 2)).1)) =
      locRowList d W F S B j v i from hRow]
  simp [locRoundTerm, independentScoreNumerator, binaryIndependent_nil]

open private singleBinaryMask from Submission.M8 in
/-- Round characterization of the pass: column `j` of the target is the first maximizer of the
closed-form round score, computed from any working matrix that agrees with the target on the
columns `< j`. -/
theorem locPassMatrix_col_eq (d W F : ℕ) (S : Fin F → Finset (Fin W)) (act : Fin F → Bool)
    (B : Matrix (Fin d) (Fin W) (ZMod 2)) (j : Fin W)
    (hB : ∀ q : Fin W, q.val < j.val → B.col q = (locPassMatrix d W F S act).col q)
    (a : ℕ) (ha : a < 2^d)
    (hmax : ∀ i < 2^d,
      locRoundScore d W F S act B j (locCandidate d i) ≤
          locRoundScore d W F S act B j (locCandidate d a) ∧
        (locRoundScore d W F S act B j (locCandidate d i) =
          locRoundScore d W F S act B j (locCandidate d a) → a ≤ i)) :
    (locPassMatrix d W F S act).col j = locCandidate d a := by
  set fam := Finset.univ.filter fun i : Fin F => act i = true with hfam
  set T := locPassMatrix d W F S act with hT
  let cands : List ((Fin d → ZMod 2) × (Fin 0 → ZMod 2)) :=
    (binaryColumnCandidates d).map fun v => (v, 0)
  let score := binaryLocatorFamilyNumerator d 0 fam
  let init : Fin F → List (Fin d → ZMod 2) × List (Fin 0 → ZMod 2) := fun _ => ([], [])
  have hmask : (singleBinaryMask S).map (fun m i => (m i, false)) = locPairMask S := by
    simp [singleBinaryMask, locPairMask, List.map_map, Function.comp_def]
  let cols := (chooseLocatorColumns cands (0, 0) score (locPairMask S) init).1
  have hcolsDef : (singleBinaryLocatorColumns d fam (singleBinaryMask S)).1 = cols := by
    unfold singleBinaryLocatorColumns
    rw [hmask]
  have hlen : cols.length = W := by
    simp [cols, chooseLocatorColumns_length, locPairMask]
  have hTcol (q : Fin W) : T.col q = (cols[q.val]'(by omega)).1 := by
    funext i
    change ((singleBinaryLocatorColumns d fam (singleBinaryMask S)).1.get _).1 i = _
    simp only [List.get_eq_getElem, Fin.val_cast, hcolsDef]
  have hjm : j.val < (locPairMask S).length := by simp [locPairMask]
  have hgreedy := selectorLocatorGreedyColumn_eq_bestColumn cands (0, 0) score (locPairMask S)
    init ⟨j.val, hjm⟩
  simp only [selectorLocatorAssignedPrefix_eq_replay] at hgreedy
  have htake : cols.take j.val =
      ((List.finRange W).take j.val).map fun q => (B.col q, (0 : Fin 0 → ZMod 2)) := by
    apply List.ext_getElem
    · simp [hlen]
    · intro t h1 h2
      simp only [List.getElem_take, List.getElem_map, List.getElem_finRange]
      have ht : t < j.val := by simp at h2; omega
      have htW : t < W := by omega
      simp only [Fin.cast_mk]
      rw [hB ⟨t, htW⟩ ht, hTcol]
      exact Prod.ext rfl (Subsingleton.elim _ _)
  rw [htake] at hgreedy
  have hscore : (fun v : (Fin d → ZMod 2) × (Fin 0 → ZMod 2) =>
      score ((locPairMask S).drop (j.val+1))
        (extendLocatorFamily ((locPairMask S)[j.val]'hjm) v
          (replayLocatorColumns ((locPairMask S).take j.val)
            (((List.finRange W).take j.val).map fun q => (B.col q, (0 : Fin 0 → ZMod 2))) init))) =
      fun v => locRoundScore d W F S act B j v.1 := by
    funext v
    exact locRoundScore_eq d W F S act B j v.1 v.2
  rw [hscore] at hgreedy
  let g : ℕ → (Fin d → ZMod 2) × (Fin 0 → ZMod 2) := fun a => (locCandidate d a, 0)
  have hcands : cands = (List.range (2^d)).map g := by
    simp [cands, g, binaryColumnCandidates_eq_map, List.map_map, Function.comp_def]
  have h00 : ((0 : Fin d → ZMod 2), (0 : Fin 0 → ZMod 2)) = g 0 := by
    refine Prod.ext ?_ rfl
    funext t
    simp [g, locCandidate]
  have hbest : bestColumn cands (0, 0) (fun v => locRoundScore d W F S act B j v.1) = g a := by
    rw [hcands, h00, bestColumn_map]
    exact congrArg g (bestColumn_range_eq_of_first _ a ha hmax)
  rw [hbest] at hgreedy
  rw [hTcol j]
  exact congrArg Prod.fst hgreedy

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# The generic native locator pass, and the left and right sub-phases

`LocPassProgram` is the interface of one native greedy pass over a loaded subset table. It
writes `locPassMatrix d W F S' A` row-major at `dst`, where `S' i = S i` or `(S i)ᶜ`
(flag `comp`). The active rows are all rows (`useAct = false`) or the rows flagged in `act`.

* left: `[M, W, cap, locTab, locAct, 0, 0, pcMatBase, locScr]`; the result is `Γ.1` by
  `pcΓ_fst_eq_pass`;
* right: `[k, W, cap, locTab, locAct, 1, 1, pcMatBase+M·W, locScr]`; the result is `Γ.2` by
  `pcΓ_snd_eq_pass`.

The native proof of the pass should be a column sweep. Round `j` scans the ranks `a < 2^d`
for the first maximizer of `locRoundScore … B j (locCandidate d a)` and writes the winner into
column `j` of `dst`.

Time shape: `W` rounds × `2^d` candidates × `F` rows × `O(W^3)` (gather, elimination,
shifted bignum add of a cached numerator) gives `K·(W+1)^6·2^d·(F+1)`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate

noncomputable section

/-- Subsets used by a pass: the table rows or their complements. -/
def locPassSubsets {W F : ℕ} (S : Fin F → Finset (Fin W)) (comp : Bool) : Fin F → Finset (Fin W) :=
  fun i => if comp then (S i)ᶜ else S i

/-- Native greedy pass. ABI `[d, W, F, tab, act, useAct, comp, dst, scr]`. -/
structure LocPassProgram where
  lib : ℕ → Program
  entry : ℕ
  K : ℕ
  depth : ℕ
  scratch : ℕ → ℕ → ℕ → ℕ
  scratch_le : ∀ d W F, scratch d W F ≤ K*((W+1)^3*(F+1))
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (dep d W F tab act dst scr : ℕ) (useAct comp : Bool)
      (S : Fin F → Finset (Fin W)) (A : Fin F → Bool) (mem : ℕ → ℤ) (live : Set ℤ),
    dep+depth < lim.depth → (lim.space : ℤ) ≤ lim.word →
    ((2^(W+1)*((W+1)^3*(F+1)) : ℕ) : ℤ) ≤ lim.word →
    scr+scratch d W F ≤ lim.space →
    d ≤ W → dst+d*W ≤ tab → tab+W*F ≤ act → act+F ≤ scr →
    (∀ (i : Fin F) (q : Fin W), mem (tab+i.val*W+q.val) = if q ∈ S i then 1 else 0) →
    oracleLightDenseSpan live tab (W*F) →
    (useAct = true → (∀ i : Fin F, mem (act+i.val) = if A i then 1 else 0) ∧
      oracleLightDenseSpan live act F) →
    (useAct = false → ∀ i, A i = true) →
    ∃ body, P[base+entry]? = some body ∧
      ∃ (out : State) (t : ℕ) (live' : Set ℤ),
        t ≤ K*((W+1)^6*(2^d*(F+1))) ∧
        OracleNativeInitializedExec lim P dep body
          ⟨frame [(d : ℤ),W,F,tab,act,(useAct.toNat : ℤ),(comp.toNat : ℤ),dst,scr],mem⟩ out t
          live live' ∧
        (∀ (i : Fin d) (q : Fin W), out.mem (dst+i.val*W+q.val) =
          (((locPassMatrix d W F (locPassSubsets S comp) A) i q).val : ℤ)) ∧
        oracleLightDenseSpan live' dst (d*W) ∧
        ∀ z, (z < dst ∨ (dst+d*W ≤ z ∧ z < scr)) → out.mem z = mem z

/-! ## Parts -/

set_option linter.unusedVariables false in
/-- (L-2a, XL) The native pass. Its column sweep uses `locPassMatrix_col_eq`. -/
def frontierPC_locPass.stmt (_ : Nonempty LocPassProgram) :
    Prop := True

set_option linter.unusedVariables false in
/-- (L-2b, M) Clock of the right pass, the larger of the two: `2^k·cap·W^6` against
`n^2 (log n)^2`, using `(s·p)^4 ≤ n`, `2^M ≤ 2·(s·p)^{1/2}`, `k ≤ 9.107M+1` and
`cap = C(W,M) ≤ (e·W/M)^M`. Margin: `2^{9.107}·27.5 ≈ 15150 < 2^16`. -/
def frontierPC_locPassClock.stmt (_ : ∃ C : ℕ, ∀ (x : OracleInst) (hp : 0 < x.p),
    oracleLightPhysicalTrialFits 4 x.n x.s x.p →
    (pcW x hp+1)^6*(2^(outer x hp)*(pcCap x hp+1)) ≤
      C*(x.n^2*(Nat.log 2 x.n+1)^2+1)) :
    Prop := True

set_option linter.unusedVariables false in
/-- (L-2c, M) The left sub-phase: layout prelude, then one pass with `d = M`, all rows active. -/
def frontierPC_locLeft_of_pass.stmt (_ : Nonempty LocPassProgram → Nonempty LocLeftPhase) :
    Prop := True

set_option linter.unusedVariables false in
/-- (L-2d, M) The right sub-phase: layout prelude, then one pass with `d = k` over the
complements, survivors active. Includes the dense span of `[pcMatBase, +W·W)`. -/
def frontierPC_locRight_of_pass.stmt (_ : Nonempty LocPassProgram → Nonempty LocRightPhase) :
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
# Sub-skeleton for `frontierPC_locPass`: the native greedy pass

This file fixes the native program `locPassLib` and its per-procedure specifications
(`Lp*Spec`, all with initialized runs, `IMeets`). The assembly `frontierPC_locPass_of_main`
turns the top-level specification into `LocPassProgram`.

## The program (offsets from the library base `b`)

| off | name      | ABI                                                   |
|-----|-----------|-------------------------------------------------------|
|  0  | main      | `[d,W,F,tab,act,useAct,comp,dst,scr]`                 |
|  1  | round     | `[d,W,F,tab,act,useAct,comp,dst,scr,j,n,pw]`          |
|  2  | score     | `[d,W,F,tab,act,useAct,comp,dst,scr,j,n,a]` → `hi`    |
|  3  | row       | `[d,W,tab,comp,dst,scr,j,n,i]` → carry                |
|  4  | cnt       | `[rb,comp,lo,hi]` → number of selected flags          |
|  5  | gather    | `[d,W,rb,comp,dst,j,V,A]`                             |
|  6  | term      | `[d,X,Y,n,a,r,shift]`                                 |
|  7  | mul       | `[X,Y,n,d,c]`: `X := X·(2^d-2^c)`                     |
|  8  | cand      | `[d,a,V]`: big-endian bits of `a`                     |
|  9  | shiftedAdd| existing `selectorLocatorShiftedScoreAddBody`         |
| 10  | add       | existing `selectorLocatorScoreAddBody`                |
| 11  | compare   | existing `selectorLocatorScoreCompareBody`            |
| 12  | fill      | `fillBody`                                            |
| 13  | copy      | `copyBody`                                            |
| 14  | rank      | existing `selectorLocatorPrefixRankBody`              |
| 15–20 | GoodBinary stage, pivot, maybeSwap, swap, eliminate, rowAdd |

Scores are binary bignums of `n = d·W+1` limbs plus a word-sized high part `hi` that collects
the carries. One row term is `independentScoreNumerator 2 d a r ok · 2^(d(W-1-j)-d r)`, computed
as `2^shift` multiplied by `2^d-2^(a+t)` for `t < r`, each multiplication being a run of shifted
additions (`2^d-2^c = Σ_{c ≤ s < d} 2^s`).

Scratch layout from `scr` (`n = d·W+1`):
`best = scr`, `V = scr+n` (`d` cells), `acc = scr+n+d`, `X = acc+n`, `Y = X+n`,
`A = Y+n` (`d·d` cells), `SW = A+d·d` (`d` cells); total `4n+2d+d·d`.
-/

namespace APSPResearch
namespace Frontier

open Light APSP.PriceCertificate

noncomputable section

/-! ## The program -/

/-- main `[d0,W1,F2,tab3,act4,useAct5,comp6,dst7,scr8]`. -/
def lpMainBody (b : ℕ) : Stmt :=
  .set 9 (v 0 *' v 1 +' k 1) ;;
  .set 10 (k 1) ;;
  .for 11 (v 0) (.set 10 (v 10 +' v 10)) ;;
  .call (b+12) [v 8, v 9, k 0] 13 ;;
  .for 12 (v 1) (.call (b+1) [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 12, v 9, v 10] 13) ;;
  .set 0 (k 0)

/-- round `[d0,W1,F2,tab3,act4,useAct5,comp6,dst7,scr8,j9,n10,pw11]`. -/
def lpRoundBody (b : ℕ) : Stmt :=
  .set 12 (k 0) ;;
  .set 13 (k 0) ;;
  .for 14 (v 11) (
    .call (b+2) [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 14] 15 ;;
    .set 16 (k 0) ;;
    .ite (v 14 =' k 0) (.set 16 (k 1))
      (.ite (v 12 <' v 15) (.set 16 (k 1))
        (.ite (v 15 =' v 12)
          (.call (b+11) [v 8, v 8 +' v 10 +' v 0, v 10] 17 ;;
            .ite (v 17 <' k 0) (.set 16 (k 1)) .skip)
          .skip)) ;;
    .ite (v 16 =' k 1)
      (.call (b+13) [v 8 +' v 10 +' v 0, v 8, v 10] 17 ;; .set 12 (v 15) ;; .set 13 (v 14))
      .skip) ;;
  .call (b+8) [v 0, v 13, v 8 +' v 10] 17 ;;
  .for 18 (v 0) (.store (v 7 +' v 18 *' v 1 +' v 9) (M (v 8 +' v 10 +' v 18))) ;;
  .set 0 (k 0)

/-- score `[d0,W1,F2,tab3,act4,useAct5,comp6,dst7,scr8,j9,n10,a11]`, returns `hi`. -/
def lpScoreBody (b : ℕ) : Stmt :=
  .call (b+8) [v 0, v 11, v 8 +' v 10] 12 ;;
  .call (b+12) [v 8 +' v 10 +' v 0, v 10, k 0] 12 ;;
  .set 13 (k 0) ;;
  .for 14 (v 2) (
    .set 15 (k 1) ;;
    .ite (v 5 =' k 1) (.set 15 (M (v 4 +' v 14))) .skip ;;
    .ite (v 15 =' k 1)
      (.call (b+3) [v 0, v 1, v 3, v 6, v 7, v 8, v 9, v 10, v 14] 16 ;; .set 13 (v 13 +' v 16))
      .skip) ;;
  .set 0 (v 13)

/-- row `[d0,W1,tab2,comp3,dst4,scr5,j6,n7,i8]`, returns the carry of the accumulation. -/
def lpRowBody (b : ℕ) : Stmt :=
  .set 9 (v 2 +' v 8 *' v 1) ;;
  .call (b+4) [v 9, v 3, v 6, v 6 +' k 1] 10 ;;
  .call (b+4) [v 9, v 3, k 0, v 6] 11 ;;
  .call (b+4) [v 9, v 3, v 6 +' k 1, v 1] 12 ;;
  .set 13 (v 10 +' v 11) ;;
  .ite (v 0 <' v 13 +' v 12) (.set 0 (k 0))
    (.call (b+5) [v 0, v 1, v 9, v 3, v 4, v 6, v 5 +' v 7, v 5 +' k 4 *' v 7 +' v 0] 14 ;;
      .call (b+14) [v 5 +' k 4 *' v 7 +' v 0, v 0, v 5 +' k 4 *' v 7 +' v 0 +' v 0 *' v 0,
        v 13] 15 ;;
      .ite (v 15 =' k 1)
        (.call (b+6) [v 0, v 5 +' k 2 *' v 7 +' v 0, v 5 +' k 3 *' v 7 +' v 0, v 7, v 13, v 12,
            v 0 *' (v 1 -' k 1 -' v 6) -' v 0 *' v 12] 14 ;;
          .call (b+10) [v 5 +' v 7 +' v 0, v 5 +' k 2 *' v 7 +' v 0, v 7] 0)
        (.set 0 (k 0)))

/-- cnt `[rb0,comp1,lo2,hi3]`: the number of `q ∈ [lo,hi)` whose flag, complemented when
`comp = 1`, is set. -/
def lpCntBody : Stmt :=
  .set 4 (k 0) ;;
  .for 5 (v 3 -' v 2) (
    .set 6 (M (v 0 +' v 2 +' v 5)) ;;
    .ite (v 1 =' k 1) (.set 6 (k 1 -' v 6)) .skip ;;
    .set 4 (v 4 +' v 6)) ;;
  .set 0 (v 4)

/-- gather `[d0,W1,rb2,comp3,dst4,j5,V6,A7]`: loads the assigned list of the row as the first
columns of the `d×d` matrix at `A` (zero elsewhere). -/
def lpGatherBody (b : ℕ) : Stmt :=
  .call (b+12) [v 7, v 0 *' v 0, k 0] 8 ;;
  .set 9 (k 0) ;;
  .set 10 (M (v 2 +' v 5)) ;;
  .ite (v 3 =' k 1) (.set 10 (k 1 -' v 10)) .skip ;;
  .ite (v 10 =' k 1)
    (.for 11 (v 0) (.store (v 7 +' v 11 *' v 0) (M (v 6 +' v 11))) ;; .set 9 (k 1))
    .skip ;;
  .for 12 (v 5) (
    .set 13 (v 5 -' k 1 -' v 12) ;;
    .set 10 (M (v 2 +' v 13)) ;;
    .ite (v 3 =' k 1) (.set 10 (k 1 -' v 10)) .skip ;;
    .ite (v 10 =' k 1)
      (.for 11 (v 0) (.store (v 7 +' v 11 *' v 0 +' v 9) (M (v 4 +' v 11 *' v 1 +' v 13))) ;;
        .set 9 (v 9 +' k 1))
      .skip) ;;
  .set 0 (k 0)

/-- term `[d0,X1,Y2,n3,a4,r5,shift6]`: `X := 2^shift · ∏_{t<r} (2^d-2^(a+t))`. -/
def lpTermBody (b : ℕ) : Stmt :=
  .call (b+12) [v 1, v 3, k 0] 7 ;;
  .store (v 1 +' v 6) (k 1) ;;
  .for 8 (v 5) (.call (b+7) [v 1, v 2, v 3, v 0, v 4 +' v 8] 7) ;;
  .set 0 (k 0)

/-- mul `[X0,Y1,n2,d3,c4]`: `X := X·(2^d-2^c)`, through `Y`. -/
def lpMulBody (b : ℕ) : Stmt :=
  .call (b+12) [v 1, v 2, k 0] 5 ;;
  .for 6 (v 3 -' v 4) (.call (b+9) [v 1, v 0, v 2, v 4 +' v 6] 5) ;;
  .call (b+13) [v 1, v 0, v 2] 5 ;;
  .set 0 (k 0)

/-- cand `[d0,a1,V2]`: `V[t] := bit (d-1-t) of a`. -/
def lpCandBody : Stmt :=
  .set 3 (v 1) ;;
  .for 4 (v 0) (
    .set 5 (k 1) ;;
    .for 6 (v 0 -' k 1 -' v 4) (.set 5 (v 5 +' v 5)) ;;
    .ite (v 3 <' v 5) (.store (v 2 +' v 4) (k 0))
      (.store (v 2 +' v 4) (k 1) ;; .set 3 (v 3 -' v 5))) ;;
  .set 0 (k 0)

/-- The library of the pass. -/
def locPassLib (b : ℕ) : Program :=
  [lpMainBody b, lpRoundBody b, lpScoreBody b, lpRowBody b, lpCntBody, lpGatherBody b,
    lpTermBody b, lpMulBody b, lpCandBody,
    selectorLocatorShiftedScoreAddBody (b+10), selectorLocatorScoreAddBody,
    selectorLocatorScoreCompareBody, fillBody, copyBody,
    selectorLocatorPrefixRankBody (b+15),
    selectorGoodBinaryStageBody (b+16) (b+17) (b+19), selectorGoodBinaryPivotBody,
    selectorGoodBinaryMaybeSwapBody (b+18), selectorGoodBinarySwapBody (b+13),
    selectorGoodBinaryEliminateBody (b+20), selectorGoodBinaryRowAddBody]

theorem locPassLib_length (b : ℕ) : (locPassLib b).length = 21 := rfl

/-- Reading the installed library. -/
theorem locPassLib_at {P : Program} {b : ℕ} (h : Installed P b (locPassLib b)) (i : ℕ)
    (hi : i < 21) : P[b+i]? = (locPassLib b)[i]? :=
  h i (by rw [locPassLib_length]; exact hi)

/-! ## Mathematical side -/

/-- Number of limbs of a score. -/
def lpLimbs (d W : ℕ) : ℕ := d*W+1

/-- Scratch length. -/
def lpScratchLen (d W : ℕ) : ℕ := 4*lpLimbs d W+2*d+d*d

/-- `x` in binary, little-endian, in the `len` cells from `base`. -/
def BnHolds (μ : ℕ → ℤ) (base len x : ℕ) : Prop :=
  x < 2^len ∧ ∀ t < len, μ (base+t) = ((x / 2^t % 2 : ℕ) : ℤ)

/-- The candidate of rank `a`, as stored by `cand`. -/
def CandHolds (μ : ℕ → ℤ) (V d a : ℕ) : Prop :=
  ∀ t < d, μ (V+t) = ((a / 2^(d-1-t) % 2 : ℕ) : ℤ)

/-- The subset table, row-major, one flag per position. -/
def TabHolds {W F : ℕ} (μ : ℕ → ℤ) (tab : ℕ) (S : Fin F → Finset (Fin W)) : Prop :=
  ∀ (i : Fin F) (q : Fin W), μ (tab+i.val*W+q.val) = if q ∈ S i then 1 else 0

/-- The columns `< j` of the output hold `T`. -/
def MatPrefix {d W : ℕ} (μ : ℕ → ℤ) (dst : ℕ) (T : Matrix (Fin d) (Fin W) (ZMod 2)) (j : ℕ) :
    Prop :=
  ∀ (t : Fin d) (q : Fin W), q.val < j → μ (dst+t.val*W+q.val) = ((T t q).val : ℤ)

/-- The cells of the columns `< j` of the output are live. -/
def MatLive (r : Set ℤ) (dst d W j : ℕ) : Prop :=
  ∀ t < d, ∀ q < j, ((dst+t*W+q : ℕ) : ℤ) ∈ r

/-- The target of the pass. -/
abbrev lpTarget (d W F : ℕ) (S : Fin F → Finset (Fin W)) (comp : Bool) (A : Fin F → Bool) :
    Matrix (Fin d) (Fin W) (ZMod 2) :=
  locPassMatrix d W F (locPassSubsets S comp) A

/-- One row term of round `j` for the candidate of rank `a`. -/
def lpRowTerm (d W F : ℕ) (S' : Fin F → Finset (Fin W)) (T : Matrix (Fin d) (Fin W) (ZMod 2))
    (j : Fin W) (a : ℕ) (i : Fin F) : ℕ :=
  locRoundTerm d (locRowList d W F S' T j (locCandidate d a) i) (locRemain W F S' j i)
    (W-1-j.val)

/-! ## Specifications of the parts

Each specification holds for any installation of `locPassLib` and any depth with enough room
for the nested calls. The live set grows (`r ⊆ r'`). -/

/-- (cand) -/
def LpCandSpec : Prop :=
  ∃ K : ℕ, ∀ (lim : Limits) (P : Program) (b : ℕ), Installed P b (locPassLib b) →
    ∀ (dep d a V : ℕ) (μ : ℕ → ℤ) (r : Set ℤ),
    (lim.space : ℤ) ≤ lim.word → ((2^d : ℕ) : ℤ) ≤ lim.word → a < 2^d → V+d ≤ lim.space →
    IMeets lim P (b+8) dep [(d : ℤ), a, V] μ r (K*(d+1)^2) fun _ μ' r' =>
      CandHolds μ' V d a ∧ SameOutside μ μ' V d ∧ r ⊆ r' ∧ oracleLightDenseSpan r' V d

/-- (cnt) -/
def LpCntSpec : Prop :=
  ∃ K : ℕ, ∀ (lim : Limits) (P : Program) (b : ℕ), Installed P b (locPassLib b) →
    ∀ (dep rb lo hi : ℕ) (comp : Bool) (f : ℕ → Bool) (μ : ℕ → ℤ) (r : Set ℤ),
    (lim.space : ℤ) ≤ lim.word → 1 ≤ lim.word → lo ≤ hi → rb+hi ≤ lim.space →
    (∀ q, lo ≤ q → q < hi → μ (rb+q) = if f q then 1 else 0) →
    (∀ q, lo ≤ q → q < hi → ((rb+q : ℕ) : ℤ) ∈ r) →
    IMeets lim P (b+4) dep [(rb : ℤ), (comp.toNat : ℤ), lo, hi] μ r (K*(hi-lo+1))
      fun ret μ' r' => ret = (((Finset.Ico lo hi).filter fun q => xor (f q) comp = true).card : ℤ) ∧
        μ' = μ ∧ r ⊆ r'

/-- The assigned list of row `i` in round `j` (`locRowList`). -/
abbrev lpList (d W F : ℕ) (S' : Fin F → Finset (Fin W)) (T : Matrix (Fin d) (Fin W) (ZMod 2))
    (j : Fin W) (a : ℕ) (i : Fin F) : List (Fin d → ZMod 2) :=
  locRowList d W F S' T j (locCandidate d a) i

/-- The square matrix loaded by `gather`: the list as first columns, zero elsewhere. -/
def lpGatherMatrix {d : ℕ} (L : List (Fin d → ZMod 2)) : Matrix (Fin d) (Fin d) (ZMod 2) :=
  fun t c => if h : c.val < L.length then L[c.val] t else 0

/-- (gather) -/
def LpGatherSpec : Prop :=
  ∃ K : ℕ, ∀ (lim : Limits) (P : Program) (b : ℕ), Installed P b (locPassLib b) →
    ∀ (dep d W F tab dst V A : ℕ) (comp : Bool) (S : Fin F → Finset (Fin W))
      (T : Matrix (Fin d) (Fin W) (ZMod 2)) (j : Fin W) (a : ℕ) (i : Fin F)
      (μ : ℕ → ℤ) (r : Set ℤ),
    dep+1 < lim.depth → (lim.space : ℤ) ≤ lim.word → 1 ≤ lim.word → d ≤ W → a < 2^d →
    dst+d*W ≤ tab → tab+W*F ≤ V → V+d ≤ A → A+d*d ≤ lim.space →
    TabHolds μ tab S → oracleLightDenseSpan r tab (W*F) →
    MatPrefix μ dst T j.val → MatLive r dst d W j.val →
    CandHolds μ V d a → oracleLightDenseSpan r V d →
    (lpList d W F (locPassSubsets S comp) T j a i).length ≤ d →
    IMeets lim P (b+5) dep [(d : ℤ), W, tab+i.val*W, (comp.toNat : ℤ), dst, j.val, V, A] μ r
      (K*(W+1)^2) fun _ μ' r' =>
      SelectorGoodBinaryMatrixLoaded μ' A
          (lpGatherMatrix (lpList d W F (locPassSubsets S comp) T j a i)) ∧
        SameOutside μ μ' A (d*d) ∧ r ⊆ r' ∧ oracleLightDenseSpan r' A (d*d)

open Classical in
/-- (rank) the existing prefix-rank test, with initialized runs. -/
def LpRankSpec : Prop :=
  ∃ K : ℕ, ∀ (lim : Limits) (P : Program) (b : ℕ), Installed P b (locPassLib b) →
    ∀ (dep A n SW count : ℕ) (Am : Matrix (Fin n) (Fin n) (ZMod 2)) (μ : ℕ → ℤ) (r : Set ℤ),
    dep+4 < lim.depth → (lim.space : ℤ) ≤ lim.word → 1 ≤ lim.word →
    count ≤ n → A+n*n ≤ SW → SW+n ≤ lim.space →
    SelectorGoodBinaryMatrixLoaded μ A Am → oracleLightDenseSpan r A (n*n) →
    IMeets lim P (b+14) dep [(A : ℤ), n, SW, count] μ r (K*(n+1)^3) fun ret μ' r' =>
      ret = (if SelectorLocatorPrefixIndependent Am count then 1 else 0) ∧
      (∀ z, (z < A ∨ SW+n ≤ z) → μ' z = μ z) ∧ r ⊆ r'

/-- (term) -/
def LpTermSpec : Prop :=
  ∃ K : ℕ, ∀ (lim : Limits) (P : Program) (b : ℕ), Installed P b (locPassLib b) →
    ∀ (dep d X Y n a r shift : ℕ) (μ : ℕ → ℤ) (live : Set ℤ),
    dep+4 < lim.depth → (lim.space : ℤ) ≤ lim.word → 3 ≤ lim.word →
    a+r ≤ d → shift+d*r < n → X+n ≤ Y → Y+n ≤ lim.space →
    IMeets lim P (b+6) dep [(d : ℤ), X, Y, n, a, r, shift] μ live (K*((d+1)*(r+1)*(n+1)))
      fun _ μ' live' =>
        BnHolds μ' X n (independentScoreNumerator 2 d a r true*2^shift) ∧
        (∀ z, (z < X ∨ Y+n ≤ z) → μ' z = μ z) ∧ live ⊆ live' ∧
        oracleLightDenseSpan live' X n

/-- (row) -/
def LpRowSpec : Prop :=
  ∃ K : ℕ, ∀ (lim : Limits) (P : Program) (b : ℕ), Installed P b (locPassLib b) →
    ∀ (dep d W F tab dst scr : ℕ) (comp : Bool) (S : Fin F → Finset (Fin W))
      (j : Fin W) (a z : ℕ) (Aflag : Fin F → Bool) (i : Fin F) (μ : ℕ → ℤ) (r : Set ℤ),
    dep+8 < lim.depth → (lim.space : ℤ) ≤ lim.word →
    ((2^(W+1)*((W+1)^3*(F+1)) : ℕ) : ℤ) ≤ lim.word →
    d ≤ W → a < 2^d → dst+d*W ≤ tab → tab+W*F ≤ scr → scr+lpScratchLen d W ≤ lim.space →
    TabHolds μ tab S → oracleLightDenseSpan r tab (W*F) →
    MatPrefix μ dst (lpTarget d W F S comp Aflag) j.val → MatLive r dst d W j.val →
    CandHolds μ (scr+lpLimbs d W) d a → oracleLightDenseSpan r (scr+lpLimbs d W) d →
    BnHolds μ (scr+lpLimbs d W+d) (lpLimbs d W) z →
    oracleLightDenseSpan r (scr+lpLimbs d W+d) (lpLimbs d W) →
    IMeets lim P (b+3) dep [(d : ℤ), W, tab, (comp.toNat : ℤ), dst, scr, j.val, lpLimbs d W, i.val]
      μ r (K*((W+1)^2*(lpLimbs d W+1)))
      fun ret μ' r' => ∃ c z' : ℕ, ret = c ∧ c ≤ 1 ∧
        BnHolds μ' (scr+lpLimbs d W+d) (lpLimbs d W) z' ∧
        z'+2^(lpLimbs d W)*c =
          z+lpRowTerm d W F (locPassSubsets S comp) (lpTarget d W F S comp Aflag) j a i ∧
        (∀ x, (x < scr+lpLimbs d W+d ∨ scr+lpScratchLen d W ≤ x) → μ' x = μ x) ∧ r ⊆ r'

/-- (score) -/
def LpScoreSpec : Prop :=
  ∃ K : ℕ, ∀ (lim : Limits) (P : Program) (b : ℕ), Installed P b (locPassLib b) →
    ∀ (dep d W F tab act dst scr : ℕ) (useAct comp : Bool) (S : Fin F → Finset (Fin W))
      (Aflag : Fin F → Bool) (j : Fin W) (a : ℕ) (μ : ℕ → ℤ) (r : Set ℤ),
    dep+9 < lim.depth → (lim.space : ℤ) ≤ lim.word →
    ((2^(W+1)*((W+1)^3*(F+1)) : ℕ) : ℤ) ≤ lim.word →
    d ≤ W → a < 2^d → dst+d*W ≤ tab → tab+W*F ≤ act → act+F ≤ scr →
    scr+lpScratchLen d W ≤ lim.space →
    TabHolds μ tab S → oracleLightDenseSpan r tab (W*F) →
    (useAct = true → (∀ i : Fin F, μ (act+i.val) = if Aflag i then 1 else 0) ∧
      oracleLightDenseSpan r act F) →
    (useAct = false → ∀ i, Aflag i = true) →
    MatPrefix μ dst (lpTarget d W F S comp Aflag) j.val → MatLive r dst d W j.val →
    IMeets lim P (b+2) dep [(d : ℤ), W, F, tab, act, (useAct.toNat : ℤ), (comp.toNat : ℤ), dst,
        scr, j.val, lpLimbs d W, a] μ r (K*((F+1)*((W+1)^2*(lpLimbs d W+1))))
      fun ret μ' r' => ∃ hi z : ℕ, ret = hi ∧
        BnHolds μ' (scr+lpLimbs d W+d) (lpLimbs d W) z ∧
        hi*2^(lpLimbs d W)+z = locRoundScore d W F (locPassSubsets S comp) Aflag
          (lpTarget d W F S comp Aflag) j (locCandidate d a) ∧
        (∀ x, (x < scr+lpLimbs d W ∨ scr+lpScratchLen d W ≤ x) → μ' x = μ x) ∧ r ⊆ r' ∧
        oracleLightDenseSpan r' (scr+lpLimbs d W) (d+lpLimbs d W)

/-- (round) -/
def LpRoundSpec : Prop :=
  ∃ K : ℕ, ∀ (lim : Limits) (P : Program) (b : ℕ), Installed P b (locPassLib b) →
    ∀ (dep d W F tab act dst scr : ℕ) (useAct comp : Bool) (S : Fin F → Finset (Fin W))
      (Aflag : Fin F → Bool) (j : Fin W) (μ : ℕ → ℤ) (r : Set ℤ),
    dep+10 < lim.depth → (lim.space : ℤ) ≤ lim.word →
    ((2^(W+1)*((W+1)^3*(F+1)) : ℕ) : ℤ) ≤ lim.word →
    d ≤ W → dst+d*W ≤ tab → tab+W*F ≤ act → act+F ≤ scr →
    scr+lpScratchLen d W ≤ lim.space →
    TabHolds μ tab S → oracleLightDenseSpan r tab (W*F) →
    (useAct = true → (∀ i : Fin F, μ (act+i.val) = if Aflag i then 1 else 0) ∧
      oracleLightDenseSpan r act F) →
    (useAct = false → ∀ i, Aflag i = true) →
    MatPrefix μ dst (lpTarget d W F S comp Aflag) j.val → MatLive r dst d W j.val →
    oracleLightDenseSpan r scr (lpLimbs d W) →
    IMeets lim P (b+1) dep [(d : ℤ), W, F, tab, act, (useAct.toNat : ℤ), (comp.toNat : ℤ), dst,
        scr, j.val, lpLimbs d W, ((2^d : ℕ) : ℤ)] μ r
      (K*(2^d*((F+1)*((W+1)^2*(lpLimbs d W+1)))))
      fun _ μ' r' =>
        MatPrefix μ' dst (lpTarget d W F S comp Aflag) (j.val+1) ∧
        MatLive r' dst d W (j.val+1) ∧
        (∀ x, (x < dst ∨ (dst+d*W ≤ x ∧ x < scr) ∨ scr+lpScratchLen d W ≤ x) → μ' x = μ x) ∧
        r ⊆ r'

/-- (main) the whole pass, in the shape of `LocPassProgram.spec`. -/
def LpMainSpec : Prop :=
  ∃ K : ℕ, ∀ (lim : Limits) (P : Program) (b : ℕ), Installed P b (locPassLib b) →
    ∀ (dep d W F tab act dst scr : ℕ) (useAct comp : Bool) (S : Fin F → Finset (Fin W))
      (A : Fin F → Bool) (mem : ℕ → ℤ) (live : Set ℤ),
    dep+11 < lim.depth → (lim.space : ℤ) ≤ lim.word →
    ((2^(W+1)*((W+1)^3*(F+1)) : ℕ) : ℤ) ≤ lim.word →
    scr+lpScratchLen d W ≤ lim.space →
    d ≤ W → dst+d*W ≤ tab → tab+W*F ≤ act → act+F ≤ scr →
    TabHolds mem tab S → oracleLightDenseSpan live tab (W*F) →
    (useAct = true → (∀ i : Fin F, mem (act+i.val) = if A i then 1 else 0) ∧
      oracleLightDenseSpan live act F) →
    (useAct = false → ∀ i, A i = true) →
    IMeets lim P b dep [(d : ℤ), W, F, tab, act, (useAct.toNat : ℤ), (comp.toNat : ℤ), dst, scr]
      mem live (K*((W+1)^6*(2^d*(F+1)))) fun _ μ' live' =>
        (∀ (i : Fin d) (q : Fin W), μ' (dst+i.val*W+q.val) =
          (((locPassMatrix d W F (locPassSubsets S comp) A) i q).val : ℤ)) ∧
        oracleLightDenseSpan live' dst (d*W) ∧
        ∀ z, (z < dst ∨ (dst+d*W ≤ z ∧ z < scr)) → μ' z = mem z

/-! ## Assembly -/

theorem lpScratchLen_le (d W : ℕ) (hd : d ≤ W) : lpScratchLen d W ≤ 8*(W+1)^2 := by
  unfold lpScratchLen lpLimbs
  have h1 : d*W ≤ W*W := Nat.mul_le_mul_right W hd
  have h2 : d*d ≤ W*W := Nat.mul_le_mul hd hd
  nlinarith

/-- The pass from the top-level specification. -/
theorem frontierPC_locPass_of_main (h : LpMainSpec) : Nonempty LocPassProgram := by
  obtain ⟨K, hK⟩ := h
  refine ⟨{
    lib := locPassLib
    entry := 0
    K := K+8
    depth := 12
    scratch := fun d W _ => lpScratchLen (min d W) W
    scratch_le := ?_
    spec := ?_ }⟩
  · intro d W F
    have h1 := lpScratchLen_le (min d W) W (min_le_right _ _)
    have h2 : (W+1)^2 ≤ (W+1)^3*(F+1) := by
      calc (W+1)^2 ≤ (W+1)^3 := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ (W+1)^3*(F+1) := Nat.le_mul_of_pos_right _ (by omega)
    calc lpScratchLen (min d W) W ≤ 8*(W+1)^2 := h1
      _ ≤ (K+8)*((W+1)^3*(F+1)) := Nat.mul_le_mul (by omega) h2
  · intro base P hInst lim dep d W F tab act dst scr useAct comp S A mem live hDep hSpace hWord
      hScr hdW hDst hTab hAct hMem hLive hUse hAll
    have hmin : min d W = d := min_eq_left hdW
    rw [hmin] at hScr
    obtain ⟨body, hb, out, t, live', hExec, ht, hPost⟩ :=
      hK lim P base hInst dep d W F tab act dst scr useAct comp S A mem live (by omega) hSpace
        hWord hScr hdW hDst hTab hAct hMem hLive hUse hAll
    refine ⟨body, by simpa using hb, out, t, live', ?_, hExec, hPost⟩
    calc t ≤ K*((W+1)^6*(2^d*(F+1))) := ht
      _ ≤ (K+8)*((W+1)^6*(2^d*(F+1))) := Nat.mul_le_mul_right _ (by omega)

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Clock of the locator passes

`frontierPC_locPassClock_done`: `(W+1)^6·2^k·(cap+1) ≤ C·(n^2 (log n+1)^2+1)`.

The proof is all in `ℕ`.
* Binomial term: `C(W,M)·8^k ≤ 9^W`, from `(8+1)^W`.
* `5W ≤ 51M+5` (from the ceiling) and `9^51 ≤ 2^162` give `4·9^W ≤ 9·4096^M·4^W`.
* Together: `4·C(W,M)·2^k ≤ 9·16384^M`.
* Polynomial factor: `(M+1)^6 ≤ 729·4^M`.
* Alphabet: `65536^M ≤ 65536·n^2`, from `4^(M-1) < s·p` and `(s·p)^4 ≤ n`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate

theorem locClock_binom (W M : ℕ) (h : M ≤ W) : W.choose M*8^(W-M) ≤ 9^W := by
  have hsum := (add_pow (8 : ℕ) 1 W)
  simp only [one_pow, mul_one] at hsum
  have hterm : 8^(W-M)*W.choose (W-M) ≤ ∑ m ∈ Finset.range (W+1), 8^m*W.choose m :=
    Finset.single_le_sum (f := fun m => 8^m*W.choose m) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))
  rw [Nat.choose_symm h] at hterm
  calc W.choose M*8^(W-M) = 8^(W-M)*W.choose M := Nat.mul_comm _ _
    _ ≤ _ := hterm
    _ = 9^W := by rw [hsum]; simp

theorem locClock_poly (M : ℕ) : (M+1)^6 ≤ 729*4^M := by
  have hu : M/3+1 ≤ 2^(M/3) := Nat.lt_two_pow_self
  have h1 : M+1 ≤ 3*2^(M/3) := by omega
  calc (M+1)^6 ≤ (3*2^(M/3))^6 := Nat.pow_le_pow_left h1 6
    _ = 729*2^(6*(M/3)) := by rw [mul_pow, ← pow_mul]; ring_nf
    _ ≤ 729*2^(2*M) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    _ = 729*4^M := by rw [pow_mul]; norm_num

theorem locClock_ratio (W M : ℕ) (h5 : 5*W ≤ 51*M+5) : 4*9^W ≤ 9*4096^M*4^W := by
  -- (4·9^W)^5 ≤ (9·4096^M·4^W)^5
  apply (Nat.pow_le_pow_iff_left (n := 5) (by norm_num)).mp
  obtain ⟨e, he⟩ : ∃ e, 51*M+5 = 5*W+e := ⟨51*M+5-5*W, by omega⟩
  have key : 9^(5*W)*4^(51*M+5) ≤ 9^(51*M+5)*4^(5*W) := by
    rw [he, pow_add, pow_add]
    have : 4^e ≤ 9^e := Nat.pow_le_pow_left (by norm_num) e
    calc 9^(5*W)*(4^(5*W)*4^e) = 9^(5*W)*4^(5*W)*4^e := by ring
      _ ≤ 9^(5*W)*4^(5*W)*9^e := Nat.mul_le_mul_left _ this
      _ = _ := by ring
  have h51 : (9:ℕ)^51 ≤ 2^162 := by norm_num
  have hA : 9^(51*M+5) ≤ 9^5*2^(162*M) := by
    rw [pow_add, pow_mul, pow_mul, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h51 M)
  have hB : 4^(51*M+5) = 4^5*2^(102*M) := by
    rw [show (4:ℕ) = 2^2 by norm_num, ← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    ring
  have hC : 9^(5*W)*(4^5*2^(102*M)) ≤ 9^5*2^(162*M)*4^(5*W) := by
    rw [← hB]; exact key.trans (Nat.mul_le_mul_right _ hA)
  have hsplit : 2^(162*M) = 2^(60*M)*2^(102*M) := by rw [← pow_add]; ring_nf
  have hpos : 0 < 2^(102*M) := by positivity
  have hD : 9^(5*W)*4^5 ≤ 9^5*2^(60*M)*4^(5*W) := by
    rw [hsplit] at hC
    have : 9^(5*W)*4^5*2^(102*M) ≤ 9^5*2^(60*M)*4^(5*W)*2^(102*M) := by
      calc 9^(5*W)*4^5*2^(102*M) = 9^(5*W)*(4^5*2^(102*M)) := by ring
        _ ≤ 9^5*(2^(60*M)*2^(102*M))*4^(5*W) := hC
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right this hpos
  calc (4*9^W)^5 = 9^(5*W)*4^5 := by rw [mul_pow, ← pow_mul]; ring_nf
    _ ≤ 9^5*2^(60*M)*4^(5*W) := hD
    _ = (9*4096^M*4^W)^5 := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, show (4096:ℕ) = 2^12 by norm_num, ← pow_mul]
      ring_nf

theorem locClock_alphabet {n s p : ℕ} (hn : 0 < n) (hFit : (s*p)^4 ≤ n) :
    65536^(Nat.clog 4 (s*p)) ≤ 65536*n^2 := by
  set M := Nat.clog 4 (s*p) with hM
  rcases Nat.eq_zero_or_pos M with h0 | hpos
  · rw [h0]; have : 1 ≤ n^2 := Nat.one_le_pow _ _ hn; omega
  · have hlt : 4^(M-1) < s*p := Nat.pow_pred_clog_lt_self (by norm_num) (by
      by_contra hle
      push Not at hle
      have : M = 0 := Nat.clog_of_right_le_one hle 4
      omega)
    have h8 : (4^(M-1))^8 ≤ ((s*p)^4)^2 := by
      calc (4^(M-1))^8 ≤ (s*p)^8 := Nat.pow_le_pow_left hlt.le 8
        _ = ((s*p)^4)^2 := by ring
    calc 65536^M = 65536*(4^(M-1))^8 := by
          obtain ⟨t, ht⟩ : ∃ t, M = t+1 := ⟨M-1, by omega⟩
          rw [ht, Nat.add_sub_cancel, pow_succ, ← pow_mul,
            show (65536:ℕ)^t = (4^8)^t by norm_num, ← pow_mul]
          ring
      _ ≤ 65536*((s*p)^4)^2 := Nat.mul_le_mul_left _ h8
      _ ≤ 65536*n^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hFit 2)

theorem frontierPC_locPassClock_done : stub_pi% @APSPResearch.Frontier.frontierPC_locPassClock.stmt := by
  refine ⟨2*12^6*729*9*65536, fun x hp hFit => ?_⟩
  have hn : 0 < x.n := by have := hFit.1; omega
  have hMl : mid x hp = Nat.clog 4 (x.s*x.p) := rfl
  obtain ⟨hTiff, hT11, hMT⟩ := param_ceil_facts (mid x hp) _ rfl
  set M := mid x hp with hMdef
  set T := ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊ with hTdef
  have hOut : outer x hp = T-M := rfl
  have hW : pcW x hp = T := by
    change M+outer x hp = T; rw [hOut]; omega
  have h5 : 5*T ≤ 51*M+5 := by
    rcases Nat.eq_zero_or_pos T with h | h
    · omega
    · have := (hTiff (T-1)).mp (by omega); omega
  have hcapPos : 1 ≤ pcCap x hp := by
    change 1 ≤ (pcW x hp).choose M
    rw [hW]; exact Nat.choose_pos hMT
  have hcap : pcCap x hp = T.choose M := by change (pcW x hp).choose M = _; rw [hW]
  rw [hW, hOut, hcap]
  rw [hcap] at hcapPos
  set k := T-M with hk
  set c := T.choose M
  -- 4·c·2^k ≤ 9·16384^M
  have hbin := locClock_binom T M hMT
  have hrat := locClock_ratio T M h5
  have hT : T = M+k := by omega
  have hcore : 4*(c*2^k) ≤ 9*16384^M := by
    have h8 : (8:ℕ)^k = 2^k*4^k := by rw [← mul_pow]; norm_num
    have e1 : 4*(c*2^k)*4^k*4^M ≤ 9*16384^M*4^k*4^M := by
      calc 4*(c*2^k)*4^k*4^M = 4*(c*8^(T-M))*4^M := by rw [← hk, h8]; ring
        _ ≤ 4*9^T*4^M := by
          have := Nat.mul_le_mul_left 4 hbin
          exact Nat.mul_le_mul_right _ this
        _ ≤ 9*4096^M*4^T*4^M := Nat.mul_le_mul_right _ hrat
        _ = 9*16384^M*4^k*4^M := by
          rw [hT, pow_add, show (16384:ℕ) = 4096*4 by norm_num, mul_pow]; ring
    have hpos : 0 < 4^k*4^M := by positivity
    have : 4*(c*2^k)*(4^k*4^M) ≤ 9*16384^M*(4^k*4^M) := by
      simpa [mul_assoc] using e1
    exact Nat.le_of_mul_le_mul_right this hpos
  have hpoly : (T+1)^6 ≤ 12^6*(729*4^M) := by
    calc (T+1)^6 ≤ (12*(M+1))^6 := Nat.pow_le_pow_left (by omega) 6
      _ = 12^6*(M+1)^6 := mul_pow _ _ _
      _ ≤ _ := Nat.mul_le_mul_left _ (locClock_poly M)
  have halpha := locClock_alphabet hn hFit.2
  rw [← hMl] at halpha
  have hL : 1 ≤ (Nat.log 2 x.n+1)^2 := Nat.one_le_pow _ _ (by omega)
  have hY : 65536*x.n^2 ≤ 65536*(x.n^2*(Nat.log 2 x.n+1)^2+1) := by
    apply Nat.mul_le_mul_left
    nlinarith
  have h64 : (65536:ℕ)^M = 16384^M*4^M := by rw [← mul_pow]; norm_num
  have hc : 2^k*(c+1) ≤ 2*(c*2^k) := by
    calc 2^k*(c+1) ≤ 2^k*(2*c) := Nat.mul_le_mul_left _ (by omega)
      _ = 2*(c*2^k) := by ring
  have h1 : (T+1)^6*(2^k*(c+1)) ≤ (12^6*(729*4^M))*(2*(c*2^k)) := Nat.mul_le_mul hpoly hc
  have h2 : 2*((12^6*(729*4^M))*(2*(c*2^k))) = (12^6*729*4^M)*(4*(c*2^k)) := by ring
  have h3 : (12^6*729*4^M)*(4*(c*2^k)) ≤ (12^6*729*4^M)*(9*16384^M) :=
    Nat.mul_le_mul_left _ hcore
  have h4 : (12^6*729*4^M)*(9*16384^M) = 12^6*729*9*65536^M := by rw [h64]; ring
  calc (T+1)^6*(2^k*(c+1)) ≤ 2*(12^6*729*9*65536^M) := by omega
    _ ≤ 2*(12^6*729*9*(65536*x.n^2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ halpha)
    _ = 2*12^6*729*9*(65536*x.n^2) := by ring
    _ ≤ 2*12^6*729*9*65536*(x.n^2*(Nat.log 2 x.n+1)^2+1) := by
        rw [Nat.mul_assoc (2*12^6*729*9) 65536]
        exact Nat.mul_le_mul_left _ hY

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# The left and right locator sub-phases from the generic pass

`frontierPC_locLeft_of_pass_done` and `frontierPC_locRight_of_pass_done`. Each sub-phase body is
`pcLayoutPre`, then one `LocPassProgram` call:

* left (`flag = false`): `[M, W, cap, locTab, locAct, 0, 0, matBase, locScr]`;
* right (`flag = true`): `[k, W, cap, locTab, locAct, 1, 1, matBase+M·W, locScr]`.

The shared core is `locLR_core`. The results are `Γ.1` and `Γ.2` by `pcΓ_fst_eq_pass` and
`pcΓ_snd_eq_pass`; the time is bounded by the clock `frontierPC_locPassClock_done`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate

noncomputable section

/-! ## Program -/

/-- Pass arguments, read from the layout registers `13..22`. -/
def locPassArgs (flag : Bool) : List Expr :=
  [v (if flag then 15 else 13), v 14, v 18, v 20, v 20 +' (v 14 *' v 18),
    k flag.toNat, k flag.toNat, v 19 +' (k flag.toNat *' (v 13 *' v 14)),
    (v 20 +' (v 14 *' v 18)) +' v 18]

def locLRBody (b pPass : ℕ) (flag : Bool) : Stmt :=
  pcLayoutPre b ;; .call pPass (locPassArgs flag) 23

def locLRLib (Q : LocPassProgram) (flag : Bool) (base : ℕ) : Program :=
  [locLRBody (base+1) (base+6+Q.entry) flag] ++ (pcLayoutLib ++ Q.lib (base+6))

/-- Rows of the pass: `M` (left) or `k` (right). -/
abbrev locDim (x : OracleInst) (hp : 0 < x.p) (flag : Bool) : ℕ :=
  if flag then outer x hp else mid x hp

/-- Destination of the pass. -/
abbrev locDst (x : OracleInst) (hp : 0 < x.p) (ptr : ℕ) (flag : Bool) : ℕ :=
  pcMatBase x ptr+flag.toNat*(mid x hp*pcW x hp)

theorem locPassArgs_cost (flag : Bool) : ((locPassArgs flag).map Expr.cost).sum = 25 := by
  cases flag <;> simp [locPassArgs,Expr.cost]

/-! ## Need -/

def locLRNeed (Q : LocPassProgram) (pars : List ℕ) : Need :=
  ⟨0,18*(parN pars+1)+(2*Q.K+7)*(65536*(parN pars)^2)^4,Q.depth+2⟩

theorem locLRNeed_poly (Q : LocPassProgram) : PolyNeedN (locLRNeed Q) := by
  refine ⟨2*Q.K+89+Q.depth,8,fun pars => ?_⟩
  have hN : parN pars+1 ≤ (pars.map (·+1)).prod := oracleParam_le_prod pars 0
  set n := parN pars
  set Pr := (pars.map (·+1)).prod
  have hpb : polyBound (2*Q.K+89+Q.depth) 8 pars = 2^(2*Q.K+89+Q.depth)*Pr^8 := by
    simp [polyBound,Pr]
  have hP1 : 1 ≤ Pr^8 := Nat.one_le_pow _ _ (by omega)
  have hn8 : (n+1)^8 ≤ Pr^8 := Nat.pow_le_pow_left hN 8
  have hK : 2*Q.K+25 ≤ 2^(2*Q.K+25) := (Nat.lt_two_pow_self).le
  have hD : Q.depth+2 ≤ 2^(Q.depth+2) := (Nat.lt_two_pow_self).le
  have hsplit : 2^(2*Q.K+89+Q.depth) = 2^(2*Q.K+25)*2^64*2^Q.depth := by
    rw [← pow_add, ← pow_add]
  have hcells : 18*(n+1)+(2*Q.K+7)*(65536*n^2)^4 ≤ (2*Q.K+25)*2^64*(n+1)^8 := by
    have h1 : n+1 ≤ (n+1)^8 := Nat.le_self_pow (by norm_num) _
    have h2 : (65536*n^2)^4 ≤ 2^64*(n+1)^8 := by
      rw [mul_pow, ← pow_mul]
      have : n^(2*4) ≤ (n+1)^8 := Nat.pow_le_pow_left (by omega) 8
      calc 65536^4*n^(2*4) ≤ 65536^4*(n+1)^8 := Nat.mul_le_mul_left _ this
        _ = 2^64*(n+1)^8 := by norm_num
    have h3 : (2*Q.K+7)*(65536*n^2)^4 ≤ (2*Q.K+7)*(2^64*(n+1)^8) := Nat.mul_le_mul_left _ h2
    have h4 : 18*(n+1) ≤ 18*(2^64*(n+1)^8) := by
      have : (n+1)^8 ≤ 2^64*(n+1)^8 := Nat.le_mul_of_pos_left _ (by positivity)
      omega
    calc 18*(n+1)+(2*Q.K+7)*(65536*n^2)^4 ≤ 18*(2^64*(n+1)^8)+(2*Q.K+7)*(2^64*(n+1)^8) :=
          Nat.add_le_add h4 h3
      _ = (2*Q.K+25)*2^64*(n+1)^8 := by ring
  refine ⟨?_,?_,?_⟩
  · simp [locLRNeed]
  · show 18*(n+1)+(2*Q.K+7)*(65536*n^2)^4 ≤ _
    rw [hpb, hsplit]
    calc 18*(n+1)+(2*Q.K+7)*(65536*n^2)^4 ≤ (2*Q.K+25)*2^64*(n+1)^8 := hcells
      _ ≤ 2^(2*Q.K+25)*2^64*Pr^8 :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ hK) hn8
      _ ≤ 2^(2*Q.K+25)*2^64*2^Q.depth*Pr^8 := by
          apply Nat.mul_le_mul_right
          exact Nat.le_mul_of_pos_right _ (by positivity)
  · show Q.depth+2 ≤ _
    rw [hpb]
    have : 2^(Q.depth+2) ≤ 2^(2*Q.K+89+Q.depth) := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc Q.depth+2 ≤ 2^(2*Q.K+89+Q.depth) := hD.trans this
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)

/-! ## Arithmetic -/

theorem locLR_cells_aux {W cap A K Y : ℕ} (hW : W+1 ≤ Y) (hcap : cap ≤ Y) (hA : A ≤ Y) :
    W*W+1+cap+A*cap ≤ 7*Y^4 ∧ W*W+W*cap+cap+K*((W+1)^3*(cap+1)) ≤ (2*K+7)*Y^4 := by
  have hY : 1 ≤ Y := by omega
  have hY2 : Y^2 ≤ Y^4 := Nat.pow_le_pow_right hY (by norm_num)
  have hY1 : Y ≤ Y^4 := by
    calc Y = Y^1 := (pow_one _).symm
      _ ≤ Y^4 := Nat.pow_le_pow_right hY (by norm_num)
  have hWW : W*W ≤ Y^2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  have hWc : W*cap ≤ Y^2 := by rw [sq]; exact Nat.mul_le_mul (by omega) hcap
  have hAc : A*cap ≤ Y^2 := by rw [sq]; exact Nat.mul_le_mul hA hcap
  have hcube : (W+1)^3*(cap+1) ≤ 2*Y^4 := by
    calc (W+1)^3*(cap+1) ≤ Y^3*(2*Y) := Nat.mul_le_mul (Nat.pow_le_pow_left hW 3) (by omega)
      _ = 2*Y^4 := by ring
  have hK : K*((W+1)^3*(cap+1)) ≤ K*(2*Y^4) := Nat.mul_le_mul_left _ hcube
  have h1 : 1 ≤ Y^4 := Nat.one_le_pow _ _ hY
  constructor
  · omega
  · have : (2*K+7)*Y^4 = K*(2*Y^4)+7*Y^4 := by ring
    omega

theorem locLR_word_aux {W cap n : ℕ} (hcap : cap ≤ 2^W) (hY : 2^W ≤ 65536*n^2)
    (hn : 0 < n) : 2^(W+1)*((W+1)^3*(cap+1)) ≤ (2*n)^132 := by
  set Y := 2^W with hYdef
  have hW : W+1 ≤ Y := Nat.lt_two_pow_self
  have hY1 : 1 ≤ Y := by omega
  have h1 : 2^(W+1)*((W+1)^3*(cap+1)) ≤ (2*Y)*(Y^3*(2*Y)) := by
    rw [pow_succ, ← hYdef]
    have := Nat.mul_le_mul (Nat.pow_le_pow_left hW 3) (show cap+1 ≤ 2*Y by omega)
    calc Y*2*((W+1)^3*(cap+1)) ≤ Y*2*(Y^3*(2*Y)) := Nat.mul_le_mul_left _ this
      _ = _ := by ring
  have h2 : (2*Y)*(Y^3*(2*Y)) = 4*Y^5 := by ring
  have h3 : Y^5 ≤ (65536*n^2)^5 := Nat.pow_le_pow_left hY 5
  have h4 : 4*(65536*n^2)^5 = 2^82*n^10 := by
    rw [mul_pow, ← pow_mul]; norm_num; ring
  have h5 : n^10 ≤ n^132 := Nat.pow_le_pow_right hn (by norm_num)
  have h6 : 2^82*n^10 ≤ 2^132*n^132 :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by norm_num)) h5
  rw [mul_pow]
  omega

theorem locSpan_mono {r r' : Set ℤ} {base len : ℤ} (h : oracleLightDenseSpan r base len)
    (hs : r ⊆ r') : oracleLightDenseSpan r' base len := fun i h0 h1 => hs (h i h0 h1)

/-- Size facts used by both sub-phases. -/
theorem locLR_sizes (x : OracleInst) (hp : 0 < x.p) (hn : 0 < x.n) (hs : 1 ≤ x.s)
    (hFit : oracleLightPhysicalTrialFits 4 x.n x.s x.p) :
    pcW x hp+1 ≤ 2^pcW x hp ∧ pcCap x hp ≤ 2^pcW x hp ∧ pcA x hp ≤ 2^pcW x hp ∧
      2^pcW x hp ≤ 65536*x.n^2 ∧ mid x hp ≤ outer x hp := by
  obtain ⟨_,_,hMT,_,_,_,_,h2T⟩ := pcLayout_size x hp hn hs hFit
  obtain ⟨hTiff,_,_⟩ := pcCeil_facts (mid x hp) _ (pcW_eq x hp)
  refine ⟨Nat.lt_two_pow_self,Nat.choose_le_two_pow _ _,
    Nat.pow_le_pow_right (by norm_num) (by omega),h2T,?_⟩
  have hW : pcW x hp = mid x hp+outer x hp := rfl
  rcases Nat.eq_zero_or_pos (mid x hp) with h0 | hpos
  · omega
  · have := (hTiff (2*mid x hp)).mpr (by omega)
    omega

theorem locPassArgs_safe (flag : Bool) (lim : Limits) (σ : State) (M W kk cap mb cb : ℤ)
    (h13 : σ.loc 13 = M) (h14 : σ.loc 14 = W) (_h15 : σ.loc 15 = kk) (h18 : σ.loc 18 = cap)
    (h19 : σ.loc 19 = mb) (h20 : σ.loc 20 = cb)
    (hM : 0 ≤ M) (hW : 0 ≤ W) (hcap : 0 ≤ cap) (hmb : 0 ≤ mb)
    (hMW : M*W ≤ W*W) (hcb : cb = mb+W*W) (hB : cb+W*cap+cap ≤ lim.word) (h1 : 1 ≤ lim.word) :
    ∀ ex ∈ locPassArgs flag, ex.Safe lim σ ∧ oracleNativeRegisterExpr ex = true := by
  have c0 : 0 ≤ W*cap := mul_nonneg hW hcap
  have c1 : 0 ≤ M*W := mul_nonneg hM hW
  have c2 : 0 ≤ W*W := mul_nonneg hW hW
  intro ex hex
  cases flag <;>
    simp only [locPassArgs,List.mem_cons,List.mem_nil_iff,or_false,ite_true,ite_false,
      Bool.false_eq_true] at hex <;>
    rcases hex with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [Expr.Safe,Expr.val,Op.eval,oracleNativeRegisterExpr,h13,h14,h18,h19,h20,abs_le,
      abs_of_nonneg hM,abs_of_nonneg hW,abs_of_nonneg hcap,abs_of_nonneg hmb] <;>
    (try constructorm* _ ∧ _) <;> linarith

theorem locPassArgs_val (flag : Bool) (σ : State) (M W kk cap mb cb : ℤ)
    (h13 : σ.loc 13 = M) (h14 : σ.loc 14 = W) (h15 : σ.loc 15 = kk) (h18 : σ.loc 18 = cap)
    (h19 : σ.loc 19 = mb) (h20 : σ.loc 20 = cb) :
    (locPassArgs flag).map (·.val σ) =
      [if flag then kk else M,W,cap,cb,cb+W*cap,(flag.toNat : ℤ),(flag.toNat : ℤ),
        mb+(flag.toNat : ℤ)*(M*W),cb+W*cap+cap] := by
  cases flag <;> simp [locPassArgs,Expr.val,Op.eval,h13,h14,h15,h18,h19,h20]

set_option maxHeartbeats 4000000 in
/-- One sub-phase run: the layout prelude, then one pass call. -/
theorem locLR_core (Q : LocPassProgram) (flag : Bool) {base : ℕ} {P : Program}
    (hInst : Installed P base (locLRLib Q flag base)) {lim : Limits} {d : ℕ} {x : OracleInst}
    [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n) {source mem : ℕ → ℤ} {live : Set ℤ} {fr ptr : ℕ}
    (hIn : InputFacts x hp lim source mem live fr)
    (hNeed : (locLRNeed Q (foldedScratchOracleTask.pars x)).Ok lim ptr d)
    {Cc : ℕ} (hCc : ∀ (x : OracleInst) (hp : 0 < x.p),
      oracleLightPhysicalTrialFits 4 x.n x.s x.p →
      (pcW x hp+1)^6*(2^(outer x hp)*(pcCap x hp+1)) ≤ Cc*(x.n^2*(Nat.log 2 x.n+1)^2+1))
    (S : Fin (pcCap x hp) → Finset (Fin (pcW x hp)))
    (hTab : ∀ (i : Fin (pcCap x hp)) (q : Fin (pcW x hp)),
      mem (locTab x hp ptr+i.val*pcW x hp+q.val) = if q ∈ S i then 1 else 0)
    (hTabLive : oracleLightDenseSpan live (locTab x hp ptr) (pcW x hp*pcCap x hp))
    (A : Fin (pcCap x hp) → Bool)
    (hAct : flag = true → (∀ i : Fin (pcCap x hp), mem (locAct x hp ptr+i.val) = if A i then 1 else 0) ∧
      oracleLightDenseSpan live (locAct x hp ptr) (pcCap x hp))
    (hAll : flag = false → ∀ i, A i = true) :
    ∃ body, P[base+0]? = some body ∧
      ∃ (out : State) (t : ℕ) (live' : Set ℤ),
        t ≤ cheapTime (pcLayoutC+Q.K*Cc+27) (foldedScratchOracleTask.pars x) ∧
        OracleNativeInitializedExec lim P d body ⟨frame (coverArgVals x hp fr ptr),mem⟩ out t
          live live' ∧
        (∀ (i : Fin (locDim x hp flag)) (q : Fin (pcW x hp)),
          out.mem (locDst x hp ptr flag+i.val*pcW x hp+q.val) =
            (((locPassMatrix (locDim x hp flag) (pcW x hp) (pcCap x hp) (locPassSubsets S flag) A)
              i q).val : ℤ)) ∧
        oracleLightDenseSpan live' (locDst x hp ptr flag) (locDim x hp flag*pcW x hp) ∧
        live ⊆ live' ∧
        ∀ z, (z < locDst x hp ptr flag ∨
          (locDst x hp ptr flag+locDim x hp flag*pcW x hp ≤ z ∧ z < locScr x hp ptr)) →
          out.mem z = mem z := by
  -- code
  obtain ⟨hB,hR⟩ := frontierP_installed_append hInst
  obtain ⟨hL,hQ⟩ := frontierP_installed_append hR
  have hBody := hB 0 (by simp)
  have h6 : base+[locLRBody (base+1) (base+6+Q.entry) flag].length+pcLayoutLib.length =
      base+6 := by simp [pcLayoutLib]
  have h1 : base+[locLRBody (base+1) (base+6+Q.entry) flag].length = base+1 := by simp
  rw [h6] at hQ
  rw [h1] at hL
  refine ⟨_,by simpa using hBody,?_⟩
  -- sizes
  have hs : 1 ≤ x.s := hIn.pre.2.1
  have hFit := hIn.guard.2
  obtain ⟨hWY,hcapY,hAY,hYX,hMk⟩ := locLR_sizes x hp hn hs hFit
  have hWdef : pcW x hp = mid x hp+outer x hp := rfl
  have hddW : locDim x hp flag ≤ pcW x hp := by
    simp only [locDim]; split <;> omega
  have hddk : locDim x hp flag ≤ outer x hp := by simp only [locDim]; split <;> omega
  obtain ⟨hcA,hcB⟩ := locLR_cells_aux (K := Q.K) hWY hcapY hAY
  have hX4 : (2^pcW x hp)^4 ≤ (65536*x.n^2)^4 := Nat.pow_le_pow_left hYX 4
  have hlogn : Nat.log 2 x.n+1 ≤ x.n+1 := by
    have := Nat.log_lt_self 2 hn.ne'; omega
  have hpn : parN (foldedScratchOracleTask.pars x) = x.n := rfl
  have hCells := hNeed.cells
  simp only [locLRNeed,hpn] at hCells
  have hDep := hNeed.depth
  simp only [locLRNeed] at hDep
  have hSpace := hIn.space
  have hK7 : 7*(2^pcW x hp)^4 ≤ (2*Q.K+7)*(65536*x.n^2)^4 := Nat.mul_le_mul (by omega) hX4
  have hK7' : (2*Q.K+7)*(2^pcW x hp)^4 ≤ (2*Q.K+7)*(65536*x.n^2)^4 := Nat.mul_le_mul_left _ hX4
  have hScrRoom : pcScrBase x hp ptr ≤ lim.space := by
    have e1 : pcScrBase x hp ptr = ptr+18*(Nat.log 2 x.n+1)+
        (pcW x hp*pcW x hp+1+pcCap x hp+pcA x hp*pcCap x hp) := by
      simp only [pcScrBase,pcTabBase,pcCatBase,pcMatBase,pcRoom]; ring
    omega
  have hLocRoom : locScr x hp ptr+Q.scratch (locDim x hp flag) (pcW x hp) (pcCap x hp) ≤
      lim.space := by
    have hsc := Q.scratch_le (locDim x hp flag) (pcW x hp) (pcCap x hp)
    have e1 : locScr x hp ptr = ptr+18*(Nat.log 2 x.n+1)+
        (pcW x hp*pcW x hp+pcW x hp*pcCap x hp+pcCap x hp) := by
      simp only [locScr,locAct,locTab,pcMatBase,pcRoom]; ring
    have hsc' : Q.scratch (locDim x hp flag) (pcW x hp) (pcCap x hp) ≤
        Q.K*((pcW x hp+1)^3*(pcCap x hp+1)) := hsc
    omega
  -- prelude
  obtain ⟨loc',t1,live1,ht1,hE1,hRegs⟩ := pcLayoutPre_exec (d := d) hn hL hIn
    (loc := frame (coverArgVals x hp fr ptr)) (fun _ _ => rfl) hScrRoom (by omega)
  obtain ⟨_,h13,h14,h15,_,_,h18,h19,h20,_,_⟩ := hRegs
  have hsub1 := hE1.keeps
  -- pass
  have hWord : ((2^(pcW x hp+1)*((pcW x hp+1)^3*(pcCap x hp+1)) : ℕ) : ℤ) ≤ lim.word := by
    have h := locLR_word_aux hcapY hYX hn
    have h' : ((2^(pcW x hp+1)*((pcW x hp+1)^3*(pcCap x hp+1)) : ℕ) : ℤ) ≤
        (((2*x.n)^132 : ℕ) : ℤ) := by exact_mod_cast h
    have hw := hIn.word
    push_cast at h' hw ⊢
    exact h'.trans hw
  have hMW : mid x hp*pcW x hp ≤ pcW x hp*pcW x hp := Nat.mul_le_mul_right _ (by omega)
  have hTabDst : locDst x hp ptr flag+locDim x hp flag*pcW x hp ≤ locTab x hp ptr := by
    simp only [locDst,locTab,locDim]
    cases flag
    · simp only [Bool.toNat_false,zero_mul,add_zero,ite_false,Bool.false_eq_true]
      omega
    · simp only [Bool.toNat_true,one_mul,ite_true]
      have : mid x hp*pcW x hp+outer x hp*pcW x hp = pcW x hp*pcW x hp := by
        rw [← Nat.add_mul]
      omega
  obtain ⟨body',hCode,out,t2,live2,ht2,hE2,hMat,hSpan,hKeep⟩ :=
    Q.spec (base+6) P hQ lim (d+1) (locDim x hp flag) (pcW x hp) (pcCap x hp) (locTab x hp ptr)
      (locAct x hp ptr) (locDst x hp ptr flag) (locScr x hp ptr) flag flag S A mem live1
      (by omega) hSpace hWord hLocRoom hddW hTabDst (by simp only [locAct]; omega)
      (by simp only [locScr]; omega)
      hTab (locSpan_mono hTabLive hsub1)
      (fun h => ⟨(hAct h).1,locSpan_mono (hAct h).2 hsub1⟩) hAll
  -- the call
  have hVals : (locPassArgs flag).map (·.val ⟨loc',mem⟩) =
      [((locDim x hp flag : ℕ) : ℤ),((pcW x hp : ℕ) : ℤ),((pcCap x hp : ℕ) : ℤ),
        ((locTab x hp ptr : ℕ) : ℤ),((locAct x hp ptr : ℕ) : ℤ),
        (flag.toNat : ℤ),(flag.toNat : ℤ),((locDst x hp ptr flag : ℕ) : ℤ),
        ((locScr x hp ptr : ℕ) : ℤ)] := by
    rw [locPassArgs_val flag _ _ _ _ _ _ _ h13 h14 h15 h18 h19 h20]
    have e1 : ((locTab x hp ptr : ℕ) : ℤ) = ((pcCatBase x hp ptr : ℕ) : ℤ) := rfl
    have e2 : ((locAct x hp ptr : ℕ) : ℤ) = ((pcCatBase x hp ptr : ℕ) : ℤ)+
        ((pcW x hp : ℕ) : ℤ)*((pcCap x hp : ℕ) : ℤ) := by
      rw [← Nat.cast_mul, ← Nat.cast_add]
    have e3 : ((locScr x hp ptr : ℕ) : ℤ) = ((pcCatBase x hp ptr : ℕ) : ℤ)+
        ((pcW x hp : ℕ) : ℤ)*((pcCap x hp : ℕ) : ℤ)+((pcCap x hp : ℕ) : ℤ) := by
      rw [← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_add]
    have e4 : ((locDst x hp ptr flag : ℕ) : ℤ) = ((pcMatBase x ptr : ℕ) : ℤ)+
        (flag.toNat : ℤ)*(((mid x hp : ℕ) : ℤ)*((pcW x hp : ℕ) : ℤ)) := by
      simp only [locDst]; push_cast; ring
    rw [e1,e2,e3,e4]
    cases flag <;> rfl
  have hSafe := locPassArgs_safe flag lim ⟨loc',mem⟩ _ _ _ _ _ _ h13 h14 h15 h18 h19 h20
    (by positivity) (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast hMW) (by simp only [pcCatBase]; push_cast; ring)
    (by
      have e3 : ((pcCatBase x hp ptr : ℕ) : ℤ)+((pcW x hp : ℕ) : ℤ)*((pcCap x hp : ℕ) : ℤ)+
          ((pcCap x hp : ℕ) : ℤ) = ((locScr x hp ptr : ℕ) : ℤ) := by
        rw [← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_add]
      rw [e3]
      have : ((locScr x hp ptr : ℕ) : ℤ) ≤ (lim.space : ℤ) := by exact_mod_cast (by omega)
      omega)
    (by
      have hw := hIn.word
      have : (1 : ℤ) ≤ (2*x.n : ℤ)^132 := one_le_pow₀ (by omega)
      omega)
  have hC := OracleNativeInitializedExec.call (lim := lim) (P := P) (d := d)
    (σ := ⟨loc',mem⟩) (x := 23) (r := live1) (args := locPassArgs flag)
    (fun ex hex => (hSafe ex hex).1)
    (fun ex hex => oracleNativeRegisterExpr_reads (hSafe ex hex).2 _ _) hCode (by omega)
    (by rw [hVals]; simpa using hE2)
  rw [locPassArgs_cost] at hC
  refine ⟨_,_,live2,?_,.seq hE1 hC,hMat,hSpan,hsub1.trans hE2.keeps,fun z hz => hKeep z hz⟩
  -- time
  have hclk := hCc x hp hFit
  have hpow : 2^locDim x hp flag ≤ 2^(outer x hp) := Nat.pow_le_pow_right (by norm_num) hddk
  have ht2' : t2 ≤ Q.K*(Cc*(x.n^2*(Nat.log 2 x.n+1)^2+1)) := by
    refine ht2.trans (Nat.mul_le_mul_left _ (le_trans ?_ hclk))
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpow)
  simp only [cheapTime,hpn] at ht1 ⊢
  have hY : 1 ≤ x.n^2*(Nat.log 2 x.n+1)^2+1 := by omega
  have e5 : (pcLayoutC+Q.K*Cc+27)*(x.n^2*(Nat.log 2 x.n+1)^2+1) =
      pcLayoutC*(x.n^2*(Nat.log 2 x.n+1)^2+1)+Q.K*(Cc*(x.n^2*(Nat.log 2 x.n+1)^2+1))+
        27*(x.n^2*(Nat.log 2 x.n+1)^2+1) := by ring
  rw [e5]
  omega

theorem locIdx_lt {i cap q W : ℕ} (hi : i < cap) (hq : q < W) : i*W+q < W*cap := by
  calc i*W+q < i*W+W := by omega
    _ = (i+1)*W := by ring
    _ ≤ cap*W := Nat.mul_le_mul_right _ hi
    _ = W*cap := Nat.mul_comm _ _

/-- The table survives a pass: it lies in `[dst+d·W, scr)`. -/
theorem locTable_keep (flag : Bool) {x : OracleInst} {hp : 0 < x.p}
    {ptr : ℕ} {mem mem' : ℕ → ℤ} {live live' : Set ℤ} {e : Fin (pcCap x hp) → Finset (Fin (pcW x hp))}
    (h : LocTable x hp ptr mem live e) (hsub : live ⊆ live')
    (hKeep : ∀ z, (z < locDst x hp ptr flag ∨
          (locDst x hp ptr flag+locDim x hp flag*pcW x hp ≤ z ∧ z < locScr x hp ptr)) →
          mem' z = mem z) :
    LocTable x hp ptr mem' live' e := by
  obtain ⟨hcard,hinj,hTab,hLive⟩ := h
  have hWdef : pcW x hp = mid x hp+outer x hp := rfl
  have hTD : locDst x hp ptr flag+locDim x hp flag*pcW x hp ≤ locTab x hp ptr := by
    simp only [locDst,locTab,locDim]
    have hMW : mid x hp*pcW x hp ≤ pcW x hp*pcW x hp := Nat.mul_le_mul_right _ (by omega)
    cases flag
    · simp only [Bool.toNat_false,zero_mul,add_zero,ite_false,Bool.false_eq_true]
      omega
    · simp only [Bool.toNat_true,one_mul,ite_true]
      have : mid x hp*pcW x hp+outer x hp*pcW x hp = pcW x hp*pcW x hp := by
        rw [← Nat.add_mul]
      omega
  refine ⟨hcard,hinj,fun i q => ?_,locSpan_mono hLive hsub⟩
  have hlt := locIdx_lt i.isLt q.isLt
  rw [hKeep _ (Or.inr ⟨by omega,by simp only [locScr,locAct] at hlt ⊢; omega⟩)]
  exact hTab i q

/-- The left sub-phase from a pass and a clock constant. -/
def locLeftPhase (Q : LocPassProgram) (Cc : ℕ) (hCc : ∀ (x : OracleInst) (hp : 0 < x.p),
      oracleLightPhysicalTrialFits 4 x.n x.s x.p →
      (pcW x hp+1)^6*(2^(outer x hp)*(pcCap x hp+1)) ≤ Cc*(x.n^2*(Nat.log 2 x.n+1)^2+1)) :
    LocLeftPhase where
  lib := locLRLib Q false
  entry := 0
  C := pcLayoutC+Q.K*Cc+27
  need := locLRNeed Q
  need_poly := locLRNeed_poly Q
  spec base P hInst lim d x _ hp hn source mem live fr ptr hIn _ hNeed hPre := by
    obtain ⟨e,hT⟩ := hPre
    obtain ⟨hcard,hinj,hTab,hTabLive⟩ := hT
    obtain ⟨body,hb,out,t,live',ht,hE,hMat,hSpan,hsub,hKeep⟩ :=
      locLR_core Q false hInst hn hIn hNeed hCc e hTab hTabLive (fun _ => true) (by simp)
        (fun _ _ => rfl)
    have hDst : locDst x hp ptr false = pcMatBase x ptr := by simp [locDst]
    refine ⟨body,hb,out,t,live',ht,hE,⟨e,locTable_keep false ⟨hcard,hinj,hTab,hTabLive⟩ hsub hKeep,
      ⟨fun i q => ?_,?_⟩⟩,fun z hz => hKeep z (Or.inl ?_)⟩
    · have h1 := hMat i q
      rw [hDst] at h1
      rw [h1]
      have hΓ := pcΓ_fst_eq_pass (mid x hp) (outer x hp) e hcard hinj
      have hS : locPassSubsets e false = e := by funext i; simp [locPassSubsets]
      rw [hS]
      change _ = (((deterministicBinaryLocatorMatrices (mid x hp) (outer x hp) Finset.univ).1 i q).val : ℤ)
      rw [hΓ]
      rfl
    · have h2 := hSpan
      rw [hDst] at h2
      exact h2
    · rw [hDst]
      rcases hz with hz | ⟨_,hz⟩
      · simp only [pcMatBase]; omega
      · exact hz

/-- The right sub-phase from a pass and a clock constant. -/
def locRightPhase (Q : LocPassProgram) (Cc : ℕ) (hCc : ∀ (x : OracleInst) (hp : 0 < x.p),
      oracleLightPhysicalTrialFits 4 x.n x.s x.p →
      (pcW x hp+1)^6*(2^(outer x hp)*(pcCap x hp+1)) ≤ Cc*(x.n^2*(Nat.log 2 x.n+1)^2+1)) :
    LocRightPhase where
  lib := locLRLib Q true
  entry := 0
  C := pcLayoutC+Q.K*Cc+27
  need := locLRNeed Q
  need_poly := locLRNeed_poly Q
  spec base P hInst lim d x _ hp hn source mem live fr ptr hIn _ hNeed hPre := by
    obtain ⟨e,⟨hcard,hinj,hTab,hTabLive⟩,⟨hLeft,hLeftLive⟩,⟨hAct,hActLive⟩⟩ := hPre
    obtain ⟨body,hb,out,t,live',ht,hE,hMat,hSpan,hsub,hKeep⟩ :=
      locLR_core Q true hInst hn hIn hNeed hCc e hTab hTabLive
        (fun i => locSurvivor (mid x hp) (outer x hp) (pcΓ x hp).1 (e i))
        (fun _ => ⟨hAct,hActLive⟩) (by simp)
    have hWdef : pcW x hp = mid x hp+outer x hp := rfl
    have hDst : locDst x hp ptr true = pcMatBase x ptr+mid x hp*pcW x hp := by simp [locDst]
    have hMW : mid x hp*pcW x hp+outer x hp*pcW x hp = pcW x hp*pcW x hp := by
      rw [← Nat.add_mul]
    refine ⟨body,hb,out,t,live',ht,hE,⟨fun i q => ?_,fun i q => ?_,?_⟩,
      fun z hz => hKeep z (Or.inl ?_)⟩
    · have hlt : i.val*pcW x hp+q.val < mid x hp*pcW x hp := by
        have := locIdx_lt i.isLt q.isLt; rw [Nat.mul_comm (pcW x hp)] at this; exact this
      rw [hKeep _ (Or.inl (by rw [hDst]; omega))]
      exact hLeft i q
    · have h1 := hMat i q
      rw [hDst] at h1
      rw [h1]
      have hΓ := pcΓ_snd_eq_pass (mid x hp) (outer x hp) e hcard hinj
      have hS : locPassSubsets e true = fun i => (e i)ᶜ := by funext i; simp [locPassSubsets]
      rw [hS]
      change _ = (((deterministicBinaryLocatorMatrices (mid x hp) (outer x hp) Finset.univ).2 i q).val : ℤ)
      rw [hΓ]
      rfl
    · intro j h0 h1
      by_cases hj : j < ((mid x hp*pcW x hp : ℕ) : ℤ)
      · exact hsub (hLeftLive j h0 hj)
      · have hMWz : ((mid x hp : ℕ) : ℤ)*((pcW x hp : ℕ) : ℤ)+((outer x hp : ℕ) : ℤ)*((pcW x hp : ℕ) : ℤ) =
            ((pcW x hp : ℕ) : ℤ)*((pcW x hp : ℕ) : ℤ) := by exact_mod_cast hMW
        have h2 := hSpan (j-((mid x hp*pcW x hp : ℕ) : ℤ)) (by omega) (by
          change _ < ((outer x hp : ℕ) : ℤ)*((pcW x hp : ℕ) : ℤ)
          rw [Nat.cast_mul] at hj ⊢
          linarith)
        rw [hDst] at h2
        have e1 : ((pcMatBase x ptr+mid x hp*pcW x hp : ℕ) : ℤ)+
            (j-((mid x hp*pcW x hp : ℕ) : ℤ)) = (pcMatBase x ptr : ℤ)+j := by
          push_cast; ring
        rw [e1] at h2
        exact h2
    · rw [hDst]
      rcases hz with hz | ⟨_,hz⟩
      · exact lt_of_lt_of_le hz (Nat.le_add_right_of_le (Nat.le_add_right _ _))
      · exact lt_of_lt_of_le hz (Nat.le_add_right _ _)

theorem frontierPC_locLeft_of_pass_done :
    stub_pi% @APSPResearch.Frontier.frontierPC_locLeft_of_pass.stmt := by
  rintro ⟨Q⟩
  obtain ⟨Cc,hCc⟩ := frontierPC_locPassClock_done
  exact ⟨locLeftPhase Q Cc hCc⟩

theorem frontierPC_locRight_of_pass_done :
    stub_pi% @APSPResearch.Frontier.frontierPC_locRight_of_pass.stmt := by
  rintro ⟨Q⟩
  obtain ⟨Cc,hCc⟩ := frontierPC_locPassClock_done
  exact ⟨locRightPhase Q Cc hCc⟩

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# The shared subset visitor of the locator table and act phases

The `M`-subsets of `Fin W` are visited in the order of `selectorSubsetSequence` (the order of
`selectorGoodLocatorRank`) by the existing in-place subset visitor. The visit procedure
`locVisitBody` writes the flag row of the current subset at the row cursor `ctx+1` and, when the
flag `ctx+6` is set, the restriction-determinant bit of the matrix at `ctx+3` to the act cursor
`ctx+2`.

Context cells: `ctx = [W, rowCursor, actCursor, mat, work, scr, flag]`, followed by the `M`
coordinates at `sites = ctx+7`, the restriction work `work = sites+M` (`M·M` cells) and the
determinant scratch `scr = work+M·M` (`M` cells).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate

noncomputable section

/-! ## Expression helpers -/

theorem locG_load {lim : Limits} {σ : State} {x c base : ℕ} {z : ℤ} (hx : σ.loc x = base)
    (hz : σ.mem (base+c) = z) (hb : base+c < lim.space) (hw : (lim.space : ℤ) ≤ lim.word) :
    (M (v x +' k c)).Gives lim σ z := by
  have ht : ((base : ℤ)+(c : ℤ)).toNat = base+c := by omega
  simp only [Expr.Gives,Expr.Safe,Expr.val,Op.eval,Limits.Addr,hx,ht,hz,and_true,true_and,
    abs_le]
  omega

theorem locG_load0 {lim : Limits} {σ : State} {x base : ℕ} {z : ℤ} (hx : σ.loc x = base)
    (hz : σ.mem base = z) (hb : base < lim.space) :
    (M (v x)).Gives lim σ z := by
  simp only [Expr.Gives,Expr.Safe,Expr.val,Limits.Addr,hx,Int.toNat_natCast,hz,and_true,
    true_and]
  omega

theorem locG_add {lim : Limits} {σ : State} {x c base : ℕ} (hx : σ.loc x = base)
    (hb : base+c < lim.space) (hw : (lim.space : ℤ) ≤ lim.word) :
    (v x +' k c).Gives lim σ ((base+c : ℕ) : ℤ) := by
  simp only [Expr.Gives,Expr.Safe,Expr.val,Op.eval,hx,true_and,abs_le,Nat.cast_add]
  refine ⟨⟨?_,?_,?_⟩,trivial⟩ <;> omega

theorem locG_var {lim : Limits} {σ : State} {x : ℕ} {z : ℤ} (hx : σ.loc x = z) :
    (v x).Gives lim σ z := by
  simp [Expr.Gives,Expr.Safe,Expr.val,hx]

theorem locG_const {lim : Limits} {σ : State} {c : ℕ} (hc : (c : ℤ) ≤ lim.word) :
    (k c).Gives lim σ c := by
  simp [Expr.Gives,Expr.Safe,Expr.val,hc]

/-- A store at a natural address, followed by the rest. -/
theorem locStoreThen {lim : Limits} {P : Program} {d : ℕ} {loc μ : ℕ → ℤ} {T : ℕ} {a e : Expr}
    {s : Stmt} {Q : State → Prop} (b : ℕ) (z : ℤ)
    (h : Ends lim P d s ⟨loc,Function.update μ b z⟩ (T-(a.cost+e.cost+1)) Q)
    (ha : a.Gives lim ⟨loc,μ⟩ b) (he : e.Gives lim ⟨loc,μ⟩ z) (hb : b < lim.space)
    (hT : a.cost+e.cost+1 ≤ T) :
    Ends lim P d (.store a e ;; s) ⟨loc,μ⟩ T Q := by
  refine Ends.next _ (Ends.store ha.1 he.1 ?_ le_rfl ?_) hT
  · rw [ha.2]; exact ⟨Int.natCast_nonneg b,by exact_mod_cast hb⟩
  · simp only [ha.2,he.2,Int.toNat_natCast]; exact h

theorem locStoreLast {lim : Limits} {P : Program} {d : ℕ} {loc μ : ℕ → ℤ} {T : ℕ} {a e : Expr}
    {Q : State → Prop} (b : ℕ) (z : ℤ) (h : Q ⟨loc,Function.update μ b z⟩)
    (ha : a.Gives lim ⟨loc,μ⟩ b) (he : e.Gives lim ⟨loc,μ⟩ z) (hb : b < lim.space)
    (hT : a.cost+e.cost+1 ≤ T) :
    Ends lim P d (.store a e) ⟨loc,μ⟩ T Q := by
  refine Ends.store ha.1 he.1 ?_ hT ?_
  · rw [ha.2]; exact ⟨Int.natCast_nonneg b,by exact_mod_cast hb⟩
  · simp only [ha.2,he.2,Int.toNat_natCast]; exact h

/-! ## The visit procedure -/

/-- Visit one subset. ABI `[M, sites, ctx]`. The restriction test runs first, on the entry
memory; then the act bit is stored, the act cursor advanced, and the flag row written. -/
def locVisitBody (pTest : ℕ) : Stmt :=
  .ite (M (v 2 +' k 6) =' k 1)
    (.call pTest [M (v 2 +' k 3),M (v 2),v 0,v 1,M (v 2 +' k 4),M (v 2 +' k 5)] 6)
    (.set 6 (k 0)) ;;
  .set 7 (M (v 2 +' k 2)) ;;
  .store (v 7) (v 6) ;;
  .store (v 2 +' k 2) (v 7 +' k 1) ;;
  .set 3 (M (v 2 +' k 1)) ;;
  .set 4 (M (v 2)) ;;
  .for 5 (v 4) (.store (v 3 +' v 5) (k 0)) ;;
  .for 5 (v 0) (.store (v 3 +' M (v 1 +' v 5)) (k 1)) ;;
  .store (v 2 +' k 1) (v 3 +' v 4) ;;
  .set 0 (k 0)

def locVisitTime (m W : ℕ) : ℕ := 13*W+16*m+selectorGoodRestrictionTestTime m+100

/-- The act bit of one visit. -/
def locActVal (flag : Bool) {m W : ℕ} (A : Matrix (Fin m) (Fin W) (ZMod 2)) (c : ℕ → ℕ)
    (hc : ∀ i < m, c i < W) : ℤ :=
  if flag then (if (A.submatrix id (fun i : Fin m => (⟨c i,hc i i.isLt⟩ : Fin W))).det = 0
    then 0 else 1) else 0

/-- The code of the restriction tester. -/
structure LocTestLinks (P : Program) (pTest : ℕ) where
  (pRestrict pRow pDet pStage pFind pMaybeSwap pSwap pCopy pEliminate pAdd : ℕ)
  hTest : P[pTest]? = some (selectorGoodRestrictionTestBody pRestrict pDet)
  hRestrict : P[pRestrict]? = some (selectorGoodRestrictionBody pRow)
  hRow : P[pRow]? = some selectorGoodRestrictionRowBody
  hDet : P[pDet]? = some (selectorGoodBinaryDeterminantBody pStage)
  hStage : P[pStage]? = some (selectorGoodBinaryStageBody pFind pMaybeSwap pEliminate)
  hFind : P[pFind]? = some selectorGoodBinaryPivotBody
  hMaybeSwap : P[pMaybeSwap]? = some (selectorGoodBinaryMaybeSwapBody pSwap)
  hSwap : P[pSwap]? = some (selectorGoodBinarySwapBody pCopy)
  hCopy : P[pCopy]? = some copyBody
  hEliminate : P[pEliminate]? = some (selectorGoodBinaryEliminateBody pAdd)
  hAdd : P[pAdd]? = some selectorGoodBinaryRowAddBody

/-- Layout and register facts of one visit. -/
structure LocVisitEnv (lim : Limits) (m W r a mat ctx : ℕ) : Prop where
  space : (lim.space : ℤ) ≤ lim.word
  one : 1 ≤ lim.word
  mW : m ≤ W
  lay1 : mat+m*W ≤ r
  lay2 : r+W ≤ a
  lay3 : a < ctx
  room : ctx+7+m+m*m+m ≤ lim.space

theorem locG_addv {lim : Limits} {σ : State} {x y b1 b2 : ℕ} (hx : σ.loc x = b1)
    (hy : σ.loc y = b2) (hb : b1+b2 < lim.space) (hw : (lim.space : ℤ) ≤ lim.word) :
    (v x +' v y).Gives lim σ ((b1+b2 : ℕ) : ℤ) := by
  simp only [Expr.Gives,Expr.Safe,Expr.val,Op.eval,hx,hy,true_and,abs_le,Nat.cast_add]
  refine ⟨⟨?_,?_⟩,trivial⟩ <;> omega

theorem locG_addLoad {lim : Limits} {σ : State} {x y w b1 b2 t q : ℕ} (hx : σ.loc x = b1)
    (hy : σ.loc y = b2) (hw : σ.loc w = t) (hq : σ.mem (b2+t) = q) (hb : b2+t < lim.space)
    (hb1 : b1+q < lim.space) (hs : (lim.space : ℤ) ≤ lim.word) :
    (v x +' M (v y +' v w)).Gives lim σ ((b1+q : ℕ) : ℤ) := by
  have ht : ((b2 : ℤ)+(t : ℤ)).toNat = b2+t := by omega
  simp only [Expr.Gives,Expr.Safe,Expr.val,Op.eval,Limits.Addr,hx,hy,hw,ht,hq,true_and,abs_le,
    Nat.cast_add]
  refine ⟨⟨⟨⟨?_,?_⟩,?_,?_⟩,?_,?_⟩,trivial⟩ <;> omega

/-- The post of one visit. -/
def LocVisitPost (m W r a ctx work scr : ℕ) (c : ℕ → ℕ) (val : ℤ) (μ out : ℕ → ℤ) : Prop :=
  (∀ q < W, out (r+q) = if ∃ i < m, c i = q then 1 else 0) ∧
  out a = val ∧ out (ctx+1) = ((r+W : ℕ) : ℤ) ∧ out (ctx+2) = ((a+1 : ℕ) : ℤ) ∧
  ∀ z, z ≠ ctx+1 → z ≠ ctx+2 → z ≠ a → Outside r W z → Outside work (m*m) z →
    Outside scr m z → out z = μ z

set_option maxHeartbeats 8000000 in
theorem locVisit_meets {lim : Limits} {P : Program} {D pVisit pTest : ℕ}
    {m W r a mat ctx : ℕ} {μ : ℕ → ℤ} (flag : Bool)
    (A : Matrix (Fin m) (Fin W) (ZMod 2)) (c : ℕ → ℕ) (hc : ∀ i < m, c i < W)
    (hVisit : P[pVisit]? = some (locVisitBody pTest)) (L : LocTestLinks P pTest)
    (hDepth : D+5 < lim.depth) (E : LocVisitEnv lim m W r a mat ctx)
    (h0 : μ ctx = W) (h1 : μ (ctx+1) = r) (h2 : μ (ctx+2) = a) (h3 : μ (ctx+3) = mat)
    (h4 : μ (ctx+4) = ((ctx+7+m : ℕ) : ℤ)) (h5 : μ (ctx+5) = ((ctx+7+m+m*m : ℕ) : ℤ))
    (h6 : μ (ctx+6) = (flag.toNat : ℤ))
    (hCoords : ∀ i < m, μ (ctx+7+i) = c i)
    (hA : flag = true → ∀ (i : Fin m) (q : Fin W), μ (mat+i.val*W+q.val) = ((A i q).val : ℤ)) :
    Meets lim P pVisit D [(m : ℤ),((ctx+7 : ℕ) : ℤ),(ctx : ℤ)] μ (locVisitTime m W) fun _ out =>
      LocVisitPost m W r a ctx (ctx+7+m) (ctx+7+m+m*m) c (locActVal flag A c hc) μ out := by
  obtain ⟨hSpace,hOne,hmW,hL1,hL2,hL3,hRoom⟩ := E
  have hmm : m*m ≤ m*W := Nat.mul_le_mul_left _ hmW
  have hTv : locVisitTime m W = 13*W+16*m+selectorGoodRestrictionTestTime m+100 := rfl
  apply Meets.of_body hVisit
  unfold locVisitBody
  set l0 : ℕ → ℤ := frame [(m : ℤ),((ctx+7 : ℕ) : ℤ),(ctx : ℤ)] with hl0
  have e0 : l0 0 = m := rfl
  have e1 : l0 1 = ((ctx+7 : ℕ) : ℤ) := rfl
  have e2 : l0 2 = ctx := rfl
  clear_value l0
  -- the continuation after the test
  have hB : ∀ (ret : ℤ) (μ' : ℕ → ℤ), ret = locActVal flag A c hc →
      (∀ z, Outside (ctx+7+m) (m*m) z → Outside (ctx+7+m+m*m) m z → μ' z = μ z) →
      Ends lim P D (.set 7 (M (v 2 +' k 2)) ;; .store (v 7) (v 6) ;;
        .store (v 2 +' k 2) (v 7 +' k 1) ;; .set 3 (M (v 2 +' k 1)) ;; .set 4 (M (v 2)) ;;
        .for 5 (v 4) (.store (v 3 +' v 5) (k 0)) ;;
        .for 5 (v 0) (.store (v 3 +' M (v 1 +' v 5)) (k 1)) ;;
        .store (v 2 +' k 1) (v 3 +' v 4) ;; .set 0 (k 0))
        ⟨Function.update l0 6 ret,μ'⟩ (13*W+16*m+50) (fun σ' =>
          LocVisitPost m W r a ctx (ctx+7+m) (ctx+7+m+m*m) c (locActVal flag A c hc) μ σ'.mem) := by
    intro ret μ' hret hμ'
    have hK : ∀ z, z < ctx+7+m → μ' z = μ z := fun z hz => hμ' z (Or.inl hz) (Or.inl (by omega))
    have g0 : Function.update l0 6 ret 0 = m := by simp [Function.update_of_ne,e0]
    have g1 : Function.update l0 6 ret 1 = ((ctx+7 : ℕ) : ℤ) := by simp [Function.update_of_ne,e1]
    have g2 : Function.update l0 6 ret 2 = ctx := by simp [Function.update_of_ne,e2]
    refine Ends.setValThen (a : ℤ) ?_ (locG_load (base := ctx) g2
      (by dsimp only; rw [hK _ (by omega)]; exact h2) (by omega) hSpace)
      (by simp only [Expr.cost]; omega)
    refine locStoreThen a ret ?_ (locG_var (by simp)) (locG_var (by simp [Function.update_of_ne]))
      (by omega) (by simp only [Expr.cost]; omega)
    refine locStoreThen (ctx+2) ((a+1 : ℕ) : ℤ) ?_
      (locG_add (by simp [Function.update_of_ne,e2]) (by omega) hSpace)
      (locG_add (by simp) (by omega) hSpace) (by omega) (by simp only [Expr.cost]; omega)
    set μa := Function.update (Function.update μ' a ret) (ctx+2) ((a+1 : ℕ) : ℤ) with hμa
    have hKa : ∀ z, z < ctx+7+m → z ≠ a → z ≠ ctx+2 → μa z = μ z := by
      intro z hz ha hc2
      rw [hμa,Function.update_of_ne hc2,Function.update_of_ne ha]; exact hK z hz
    refine Ends.setValThen (r : ℤ) ?_ (locG_load (x := 2) (base := ctx)
      (by simp [Function.update_of_ne,e2])
      (by dsimp only; rw [hKa _ (by omega) (by omega) (by omega)]; exact h1) (by omega) hSpace)
      (by simp only [Expr.cost]; omega)
    refine Ends.setValThen (W : ℤ) ?_ (locG_load0 (base := ctx) (by simp [Function.update_of_ne,e2])
      (by dsimp only; rw [hKa _ (by omega) (by omega) (by omega)]; exact h0) (by omega))
      (by simp only [Expr.cost]; omega)
    set l2 := Function.update (Function.update (Function.update (Function.update l0 6 ret) 7 (a : ℤ))
      3 (r : ℤ)) 4 (W : ℤ) with hl2
    have f0 : l2 0 = m := by simp [hl2,Function.update_of_ne,e0]
    have f1 : l2 1 = ((ctx+7 : ℕ) : ℤ) := by simp [hl2,Function.update_of_ne,e1]
    have f2 : l2 2 = ctx := by simp [hl2,Function.update_of_ne,e2]
    have f3 : l2 3 = r := by simp [hl2,Function.update_of_ne]
    have f4 : l2 4 = W := by simp [hl2]
    clear_value l2
    -- zero the row
    let μ1 := wrote μa r (fun _ => 0) W
    refine Ends.pieceThen (T₁ := W*(1+5+7)+1+5)
      (R := fun σ => σ = ⟨Function.update l2 5 W,μ1⟩)
      (Ends.forMem (fun t μ'' => μ'' = wrote μa r (fun _ => 0) t) W 5 wrote_zero.symm ?_
        (fun μ'' h => by rw [h]) ?_ (by omega) (by simp [Expr.cost])) ?_
      (by simp only [Expr.cost]; omega)
    · intro t μ'' ht hI
      subst hI
      refine locStoreLast (r+t) 0 ⟨rfl,?_⟩
        (locG_addv (by simp [Function.update_of_ne,f3]) (by simp) (by omega) hSpace)
        (locG_const (by omega)) (by omega) (by simp [Expr.cost])
      exact wrote_succ (f := fun _ => (0 : ℤ))
    · intro t μ'' _ _
      simp [Expr.Safe,Expr.val,Function.update_of_ne,f4]
    rintro σ rfl
    -- the flags of the row
    have hμ1row : ∀ q < W, μ1 (r+q) = 0 := fun q hq => wrote_done hq
    have hμ1out : ∀ z, Outside r W z → μ1 z = μa z := fun z hz => wrote_rest hz
    let I2 : ℕ → (ℕ → ℤ) → Prop := fun t μ'' =>
      (∀ q < W, μ'' (r+q) = if ∃ i < t, c i = q then 1 else 0) ∧ ∀ z, Outside r W z → μ'' z = μa z
    refine Ends.pieceThen (T₁ := m*(1+8+7)+1+5)
      (R := fun σ => σ.loc = Function.update (Function.update l2 5 W) 5 m ∧ I2 m σ.mem)
      (Ends.forMem I2 m 8 ⟨fun q hq => by simp [hμ1row q hq],hμ1out⟩ ?_
        (fun μ'' h => ⟨rfl,h⟩) ?_ (by omega) (by simp [Expr.cost])) ?_
      (by simp only [Expr.cost]; omega)
    · intro t μ'' ht ⟨hrow,hout⟩
      have hct := hc t ht
      have hsite : μ'' (ctx+7+t) = c t := by
        rw [hout _ (Or.inr (by omega)),hKa _ (by omega) (by omega) (by omega)]
        exact hCoords t ht
      have g1' : Function.update (Function.update l2 5 (W : ℤ)) 5 (t : ℤ) 1 = ((ctx+7 : ℕ) : ℤ) := by
        simp [Function.update_of_ne,f1]
      have g3' : Function.update (Function.update l2 5 (W : ℤ)) 5 (t : ℤ) 3 = r := by
        simp [Function.update_of_ne,f3]
      refine locStoreLast (r+c t) 1 ⟨rfl,?_,?_⟩
        (locG_addLoad (σ := ⟨_,μ''⟩) g3' g1' (by simp) hsite (by omega) (by omega) hSpace)
        (locG_const (by omega)) (by omega) (by simp [Expr.cost])
      · intro q hq
        dsimp only
        by_cases hqt : q = c t
        · subst hqt; rw [Function.update_self, if_pos ⟨t,by omega,rfl⟩]
        · rw [Function.update_of_ne (by omega),hrow q hq]
          congr 1
          apply propext
          constructor
          · rintro ⟨i,hi,he⟩; exact ⟨i,by omega,he⟩
          · rintro ⟨i,hi,he⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
            · exact ⟨i,hi,he⟩
            · subst hi; exact absurd he.symm hqt
      · intro z hz
        dsimp only
        rw [Function.update_of_ne (by unfold Outside at hz; omega)]; exact hout z hz
    · intro t μ'' _ _
      simp [Expr.Safe,Expr.val,Function.update_of_ne,f0]
    rintro ⟨l3,μ2⟩ ⟨hl3,hrow2,hout2⟩
    simp only at hl3
    subst hl3
    have k2 : Function.update (Function.update l2 5 (W : ℤ)) 5 (m : ℤ) 2 = ctx := by
      simp [Function.update_of_ne,f2]
    have k3 : Function.update (Function.update l2 5 (W : ℤ)) 5 (m : ℤ) 3 = r := by
      simp [Function.update_of_ne,f3]
    have k4 : Function.update (Function.update l2 5 (W : ℤ)) 5 (m : ℤ) 4 = W := by
      simp [Function.update_of_ne,f4]
    refine locStoreThen (ctx+1) ((r+W : ℕ) : ℤ) ?_ (locG_add k2 (by omega) hSpace)
      (locG_addv k3 k4 (by omega) hSpace) (by omega) (by simp only [Expr.cost]; omega)
    refine Ends.setVal (0 : ℤ) ?_ (locG_const (by omega)) (by simp only [Expr.cost]; omega)
    dsimp only
    have hout' : ∀ z, Outside r W z → z ≠ ctx+1 →
        Function.update μ2 (ctx+1) ((r+W : ℕ) : ℤ) z = μa z := by
      intro z hz h1'; rw [Function.update_of_ne h1']; exact hout2 z hz
    refine ⟨fun q hq => ?_,?_,?_,?_,fun z hz1 hz2 hza hzr hzw hzs => ?_⟩
    · rw [Function.update_of_ne (by omega)]; exact hrow2 q hq
    · rw [hout' _ (Or.inr (by omega)) (by omega),hμa,Function.update_of_ne (by omega)]
      simp [hret]
    · simp
    · rw [hout' _ (Or.inr (by omega)) (by omega),hμa]; simp
    · rw [hout' _ hzr hz1,hμa,Function.update_of_ne hz2,Function.update_of_ne hza]
      exact hμ' z hzw hzs
  -- the branch
  have hfl : ((ctx : ℤ)+((6 : ℕ) : ℤ)).toNat = ctx+6 := by omega
  refine Ends.iteThen ?_ ?_ ?_ (by simp only [Cond.cost,Expr.cost]; omega)
  · intro hOn
    have hflag : flag = true := by
      simp only [Cond.Holds,Expr.val,Op.eval,e2] at hOn
      rw [hfl,h6] at hOn
      cases flag <;> simp_all
    subst hflag
    let sel : Fin m → Fin W := fun i => ⟨c i,hc i i.isLt⟩
    have hT := selectorGoodRestrictionTest_meets (d := D+1) (dst := ctx+7+m)
      (scratch := ctx+7+m+m*m) (sites := ctx+7) (source := mat) (μ := μ) A sel L.hTest L.hRestrict
      L.hRow L.hDet L.hStage L.hFind L.hMaybeSwap L.hSwap L.hCopy L.hEliminate L.hAdd (by omega)
      hSpace hOne (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))
      (Or.inr (by omega)) (Or.inl (by omega)) (hA rfl) (fun i => hCoords i i.isLt)
    refine Ends.callThen hT ?_ ?_ (by omega) (by simp only [Expr.cost,Cond.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    · rintro ret μ' ⟨hret,hsame⟩
      refine (hB ret μ' (by simp [locActVal,hret,sel]) (fun z hz1 hz2 => hsame z ⟨hz1,hz2⟩)).mono
        (by simp only [Expr.cost,Cond.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) (fun _ h => h)
    · have t3 : ((ctx : ℤ)+((3 : ℕ) : ℤ)).toNat = ctx+3 := by omega
      have t4 : ((ctx : ℤ)+((4 : ℕ) : ℤ)).toNat = ctx+4 := by omega
      have t5 : ((ctx : ℤ)+((5 : ℕ) : ℤ)).toNat = ctx+5 := by omega
      refine ⟨fun e he => ?_,?_⟩
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;>
          simp [Expr.Safe,Expr.val,Op.eval,Limits.Addr,e0,e1,e2,abs_le] <;> omega
      · have t3' : ((ctx : ℤ)+3).toNat = ctx+3 := by omega
        have t4' : ((ctx : ℤ)+4).toNat = ctx+4 := by omega
        have t5' : ((ctx : ℤ)+5).toNat = ctx+5 := by omega
        simp [Expr.val,Op.eval,e0,e1,e2,t3,t4,t5,t3',t4',t5',h0,h3,h4,h5]
  · intro hOff
    have hflag : flag = false := by
      simp only [Cond.Holds,Expr.val,Op.eval,e2] at hOff
      rw [hfl,h6] at hOff
      cases flag <;> simp_all
    subst hflag
    refine Ends.setValThen 0 ?_ (locG_const (by omega)) (by simp only [Expr.cost,Cond.cost]; omega)
    exact (hB 0 μ (by simp [locActVal]) (fun _ _ _ => rfl)).mono
      (by simp only [Expr.cost,Cond.cost]; omega) (fun _ h => h)
  · simp [Cond.Safe,Expr.Safe,Expr.val,Op.eval,Limits.Addr,e2,abs_le]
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
# Initialized execution of the catalog phase's main procedure
-/

namespace APSPResearch
namespace Frontier

open Light

theorem pcStore_init {lim : Limits} {P : Program} {d t : ℕ} {a e : Expr} {σ σ' : State}
    {r : Set ℤ} {z : ℤ} (h : Exec lim P d (.store a e) σ σ' t)
    (ha : OracleNativeExpressionReads σ r a) (he : OracleNativeExpressionReads σ r e)
    (hv : a.val σ = z) :
    OracleNativeInitializedExec lim P d (.store a e) σ σ' t r (insert z r) := by
  cases h with | store hA hE hAddr =>
  rw [← hv]
  exact .store hA hE hAddr ha he

set_option maxHeartbeats 8000000 in
theorem pcCatalogMain_initialized {lim : Limits} {P : Program}
    {d t pFill pPow pCtx pScan pStrip mat m k cat S : ℕ} {μ : ℕ → ℤ} {out : State}
    {ready : Set ℤ}
    (Mx : APSP.PriceCertificate.BinaryLocatorMatrixPair m k)
    (hFill : P[pFill]? = some fillBody) (hPowCode : P[pPow]? = some walshFrequencyPowersBody)
    (hCtxCode : P[pCtx]? = some pcCtxBody) (L : SelectorGoodCatalogScanLinks P pScan)
    (hStripCode : P[pStrip]? = some pcStripBody)
    (hDepth : d+12 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 17 ≤ lim.word)
    (hWord : ((2^(m+k) : ℕ) : ℤ) ≤ lim.word)
    (hMatCat : mat+(m+k)*(m+k) ≤ cat) (hCatS : cat+1+(m+k).choose m ≤ S)
    (hRoom : S+pcScanLen m k ≤ lim.space)
    (hA : ∀ i q, μ (mat+i.val*(m+k)+q.val) = ((Mx.1 i q).val : ℤ))
    (hB : ∀ i q, μ (mat+m*(m+k)+i.val*(m+k)+q.val) = ((Mx.2 i q).val : ℤ))
    (hMatLive : oracleLightDenseSpan ready mat ((m+k)*(m+k) : ℕ))
    (h : Exec lim P d (pcCatalogMainBody pFill pPow pCtx pScan pStrip)
      ⟨frame (pcCatalogMainArgs mat m k cat S),μ⟩ out t) :
    ∃ final, OracleNativeInitializedExec lim P d (pcCatalogMainBody pFill pPow pCtx pScan pStrip)
      ⟨frame (pcCatalogMainArgs mat m k cat S),μ⟩ out t ready final ∧
      oracleLightDenseSpan final cat
        (1+(selectorGoodCatalogPrefix (selectorGoodLocatorTag Mx) ((m+k).choose m)).length : ℕ) := by
  set tags := selectorGoodCatalogPrefix (selectorGoodLocatorTag Mx) ((m+k).choose m) with htags
  set n := m+k with hn
  set cap := n.choose m with hcap
  have e1 : (m+k).choose m = cap := rfl
  have e2 : selectorGoodCandidateScratch (m+k) = n*n+4*n := rfl
  have e3 : pcScanLen m k = n+18+m+cap+1+(n*n+4*n) := rfl
  have hmn : m*n ≤ n*n := Nat.mul_le_mul_right n (by omega)
  have hkn : k*n ≤ n*n := Nat.mul_le_mul_right n (by omega)
  have hmkn : m*n+k*n = n*n := by rw [← Nat.add_mul]
  have hTagsLen : tags.length ≤ cap := by
    rw [htags,selectorGoodCatalogPrefix_length]
    exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
  let ctx := S+n
  let sites := ctx+18
  let dst := sites+m
  let cursor := dst+cap
  let fr := cursor+1
  let len := pcScanLen m k
  have hArgs : pcCatalogMainArgs mat m k cat S = [mat,m,n,k,cap,cat,S,ctx,sites,dst,cursor,fr,len] := by
    simp only [pcCatalogMainArgs,ctx,sites,dst,cursor,fr,len,pcScanLen]; push_cast; rfl
  rw [hArgs] at h ⊢
  unfold pcCatalogMainBody at h ⊢
  cases h with | seq hF h =>
  cases h with | seq hP h =>
  cases h with | seq hC h =>
  cases h with | seq hS h =>
  cases h with | seq hSt h =>
  cases h with | seq hR h0 =>
  have hLenRoom : S+len ≤ lim.space := hRoom
  have hFin : fr+(n*n+4*n) = S+len := by simp only [fr,cursor,dst,sites,ctx,len]; omega
  -- fill
  have hvF : [v 6,v 12,Light.k 0].map (·.val ⟨frame [mat,m,n,k,cap,cat,S,ctx,sites,dst,cursor,fr,len],μ⟩) =
      [(S : ℤ),(len : ℤ),0] := by simp [Expr.val,frame]
  obtain ⟨hZero,hFillFrame⟩ := pcCall_post hvF
    (fill_meets (d := d+1) (μ := μ) (dst := S) (n := len) (x := 0) hFill hSpace hLenRoom) hF
  obtain ⟨r1,hT1,hSpan1⟩ := pcCall_init (R := fun r => oracleLightDenseSpan r S len) hvF hFill
    (by simp [OracleNativeExpressionReads]) hF (by
      intro out' t' hRun
      obtain ⟨r',hT,hW⟩ := oracleLightFill_initialized (r := ready) hRun
      exact ⟨r',hT,fun i hi hl => by simpa [frame] using hW i hi (by simpa [frame] using hl)⟩)
  cases hF with | call _ _ _ _ =>
  -- powers
  have hPowFit : ((2^n : ℕ) : ℤ) ≤ lim.word := hWord
  obtain ⟨_,hPow2,hPowFrame⟩ := pcCall_post (vals := [(S : ℤ),(n : ℤ)])
    (by simp [Expr.val,frame,Function.update_of_ne])
    (walshFrequencyPowers_meets (d := d+1) (dst := S) (bits := n) hPowCode (by omega) hSpace hPowFit) hP
  obtain ⟨r2,hT2,-⟩ := pcCall_init (R := fun _ => True) (vals := [(S : ℤ),(n : ℤ)])
    (by simp [Expr.val,frame,Function.update_of_ne]) hPowCode
    (by simp [OracleNativeExpressionReads]) hP (by
      intro out' t' hRun
      obtain ⟨r',hT⟩ := pcPowers_initialized hRun r1
      exact ⟨r',hT,trivial⟩)
  cases hP with | call _ _ _ _ =>
  -- context
  obtain ⟨hSeg3,h16,h17,hCtxFrame⟩ := pcCall_post
    (vals := [(mat : ℤ),(m : ℤ),(n : ℤ),(k : ℤ),(S : ℤ),(ctx : ℤ),(dst : ℤ),(cursor : ℤ),(fr : ℤ)])
    (by simp [Expr.val,frame,Function.update_of_ne])
    (pcCtx_meets (d := d+1) (mat := mat) (m := m) (W := n) (k := k) (S := S)
    (ctx := ctx) (dst := dst) (cursor := cursor) (fr := fr) hCtxCode (by omega)
    (by nlinarith) (by omega) (by omega) (by omega) (by omega) (by omega) hSpace) hC
  obtain ⟨r3,hT3,-⟩ := pcCall_init (R := fun _ => True)
    (vals := [(mat : ℤ),(m : ℤ),(n : ℤ),(k : ℤ),(S : ℤ),(ctx : ℤ),(dst : ℤ),(cursor : ℤ),(fr : ℤ)])
    (by simp [Expr.val,frame,Function.update_of_ne]) hCtxCode
    (by simp [OracleNativeExpressionReads]) hC (by
      intro out' t' hRun
      obtain ⟨r',hT⟩ := pcCtx_initialized hRun r2
      exact ⟨r',hT,trivial⟩)
  cases hC with | call _ _ _ _ =>
  -- the memory and live cells before the scan
  have hR13 : r1 ⊆ r3 := hT2.keeps.trans hT3.keeps
  have hReg (a l : ℕ) (ha : S ≤ a) (hl : a+l ≤ S+len) : oracleLightDenseSpan r3 a l :=
    pcDenseSpan_mono (pcDenseSpan_sub hSpan1 ha hl) hR13
  have hMat3 (a l : ℕ) (ha : mat ≤ a) (hl : a+l ≤ mat+n*n) : oracleLightDenseSpan r3 a l :=
    pcDenseSpan_mono (pcDenseSpan_sub hMatLive ha hl) (hT1.keeps.trans hR13)
  have hSrcIndex (rows : ℕ) (src : ℕ) (i : Fin rows) (q : Fin n) (hSrc : src+rows*n ≤ S) :
      src+i.val*n+q.val < S := by
    have hI := Nat.mul_le_mul_right n i.isLt
    rw [Nat.succ_mul] at hI
    have hQ := q.isLt
    omega
  have hKeep3 (z : ℕ) (hz : z < S) := (hCtxFrame z (Or.inl (by omega))).trans
    ((hPowFrame z (Or.inl hz)).trans (hFillFrame z (Or.inl hz)))
  obtain ⟨r4,hT4,-⟩ := pcCall_init (R := fun _ => True)
    (vals := [(m : ℤ),(n : ℤ),(sites : ℤ),(ctx : ℤ),(cursor : ℤ)])
    (by simp [Expr.val,frame,Function.update_of_ne]) L.collectCode
    (by simp [OracleNativeExpressionReads]) hS (by
      intro out' t' hRun
      have E : PCScanEnv lim Mx mat (mat+m*n) sites S ctx dst cursor fr (fr+n) (fr+n+n)
          (fr+n+n+n*n+n) _ r3 :=
        { space := hSpace, small := hSmall, word := hWord
          leftLe := by change mat+m*n ≤ sites; omega
          rightLe := by change mat+m*n+k*n ≤ sites; omega
          powLe := by omega
          ctxLe := by omega
          hDst := rfl, hCur := rfl, hFr := rfl, hOm := rfl, hWk := rfl, hSc := rfl
          room := by change fr+(n*n+4*n) ≤ lim.space; omega
          A := fun i q => (hKeep3 _ (hSrcIndex m mat i q (by omega))).trans (hA i q)
          B := fun i q => (hKeep3 _ (hSrcIndex k (mat+m*n) i q (by omega))).trans (hB i q)
          pow := fun i hi => (hCtxFrame _ (Or.inl (by omega))).trans (hPow2 i hi)
          seg := hSeg3
          curField := h16
          dstField := h17
          leftLive := hMat3 mat (m*n) le_rfl (by omega)
          rightLive := hMat3 (mat+m*n) (k*n) (by omega) (by omega)
          powLive := hReg S n le_rfl (by omega)
          ctxLive := hReg ctx 18 (by omega) (by omega)
          regionLive := hReg sites (m+cap+1+(n*n+4*n)) (by omega) (by omega) }
      obtain ⟨fin,hT⟩ := pcCatalogScan_initialized L E (by omega) hRun
      exact ⟨fin,hT,trivial⟩)
  have hScanMeets := selectorGoodCatalogConcrete_meets (d := d+1) (srcLeft := mat)
    (srcRight := mat+m*n) (sites := sites) (powers := S) (ctx := ctx) Mx L (by omega) hSpace hSmall
    hWord (by change mat+m*n ≤ sites; omega) (by change mat+m*n+k*n ≤ sites; omega)
    (by omega) (by omega) (by change sites+m+cap+1+(n*n+4*n) ≤ lim.space; omega)
    (fun i q => (hKeep3 _ (hSrcIndex m mat i q (by omega))).trans (hA i q))
    (fun i q => (hKeep3 _ (hSrcIndex k (mat+m*n) i q (by omega))).trans (hB i q))
    (fun i hi => (hCtxFrame _ (Or.inl (by omega))).trans (hPow2 i hi)) hSeg3 h16 h17
  obtain ⟨hRet,hStream,hScanFrame⟩ := pcCall_post
    (vals := [(m : ℤ),(n : ℤ),(sites : ℤ),(ctx : ℤ),(cursor : ℤ)])
    (by simp [Expr.val,frame,Function.update_of_ne]) hScanMeets hS
  have hCard : (Finset.univ.filter (fun s : WalshBandBlock m k =>
      APSP.PriceCertificate.binaryLocatorGood Mx s)).card = tags.length :=
    (selectorGoodLocatorCatalog_card Mx).symm
  rw [hCard] at hRet
  cases hS with | call _ _ _ _ =>
  simp only [Function.update_self] at hRet
  have hT5 := pcStore_init (r := r4) (z := cat) hSt trivial trivial
    (by simp [Expr.val,frame,Function.update_of_ne])
  have hR14 : r1 ⊆ r4 := hR13.trans hT4.keeps
  have hSrc5 : oracleLightDenseSpan (insert (cat : ℤ) r4) dst tags.length :=
    pcDenseSpan_mono (pcDenseSpan_mono (pcDenseSpan_sub hSpan1 (by omega) (by omega)) hR14)
      (Set.subset_insert _ _)
  cases hSt with | store _ _ _ =>
  obtain ⟨r6,hT6,hSpan6⟩ := pcCall_init
    (R := fun r => oracleLightDenseSpan r ((cat+1 : ℕ) : ℤ) (tags.length : ℤ))
    (vals := [(tags.length : ℤ),(dst : ℤ),((cat+1 : ℕ) : ℤ)])
    (by simp [Expr.val,frame,Function.update_of_ne,hRet]) hStripCode
    (by simp [OracleNativeExpressionReads]) hR (by
      intro out' t' hRun
      exact pcStrip_initialized hRun hSrc5)
  cases hR with | call _ _ _ _ =>
  cases h0 with | set hs0 =>
  refine ⟨r6,.seq hT1 (.seq hT2 (.seq hT3 (.seq hT4 (.seq hT5 (.seq hT6 (.set hs0 trivial)))))),?_⟩
  intro i hi hl
  rcases (show i = 0 ∨ 0 < i by omega) with h0 | hpos
  · subst h0
    simpa using hT6.keeps (Set.mem_insert (cat : ℤ) r4)
  · have := hSpan6 (i-1) (by omega) (by push_cast at hl ⊢; omega)
    convert this using 1
    push_cast
    ring

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# The subset scan of the locator table and act phases

The visitor loop runs `locVisitBody` once per `M`-subset of `Fin W`, in the order of
`selectorSubsetSequence`; after visit `j` the row `j` of the flag table and the act bit `j` are
written. This file proves the loop's `Meets` and its initialized execution.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate

noncomputable section

theorem locMeets_mono {lim : Limits} {P : Program} {p d : ℕ} {vals : List ℤ} {μ : ℕ → ℤ}
    {T T' : ℕ} {Q Q' : ℤ → (ℕ → ℤ) → Prop} (h : Meets lim P p d vals μ T Q) (hT : T ≤ T')
    (hQ : ∀ r out, Q r out → Q' r out) : Meets lim P p d vals μ T' Q' := by
  obtain ⟨body,hb,hE⟩ := h
  exact ⟨body,hb,hE.mono hT (fun σ h => hQ _ _ h)⟩

/-- The coordinates of subset `j`. -/
abbrev locCo {m W : ℕ} (hk : m ≤ W) (j : ℕ) : ℕ → ℕ := (selectorSubsetSequence hk j).coords

theorem locCo_lt {m W : ℕ} (hk : m ≤ W) (j : ℕ) : ∀ i < m, locCo hk j i < W :=
  fun i hi => (selectorSubsetSequence hk j).coords_valid.1 i hi

/-- The act bit of subset `j`. -/
def locActAt (flag : Bool) {m W : ℕ} (A : Matrix (Fin m) (Fin W) (ZMod 2)) (hk : m ≤ W) (j : ℕ) : ℤ :=
  locActVal flag A (locCo hk j) (locCo_lt hk j)

/-- The flag row of subset `j`. -/
def locRow {m W : ℕ} (hk : m ≤ W) (j q : ℕ) : ℤ := if ∃ i < m, locCo hk j i = q then 1 else 0

/-- Layout of the scan: matrix, table rows, act cells, context, coordinates, work, scratch. -/
structure LocLay (lim : Limits) (m W tab act mat ctx : ℕ) : Prop where
  space : (lim.space : ℤ) ≤ lim.word
  one : 1 ≤ lim.word
  mW : m ≤ W
  wW : (W : ℤ) ≤ lim.word
  matTab : mat+m*W ≤ tab
  tabAct : tab+W.choose m*W ≤ act
  actCtx : act+W.choose m ≤ ctx
  room : ctx+7+m+m*m+m ≤ lim.space

/-- The scan's invariant after `j` visits, from the loop-entry memory `μ`. -/
structure LocAcc (m W tab act mat ctx : ℕ) (flag : Bool) (A : Matrix (Fin m) (Fin W) (ZMod 2))
    (hk : m ≤ W) (μ : ℕ → ℤ) (j : ℕ) (mem : ℕ → ℤ) : Prop where
  f0 : mem ctx = W
  f1 : mem (ctx+1) = ((tab+j*W : ℕ) : ℤ)
  f2 : mem (ctx+2) = ((act+j : ℕ) : ℤ)
  f3 : mem (ctx+3) = mat
  f4 : mem (ctx+4) = ((ctx+7+m : ℕ) : ℤ)
  f5 : mem (ctx+5) = ((ctx+7+m+m*m : ℕ) : ℤ)
  f6 : mem (ctx+6) = (flag.toNat : ℤ)
  rows : ∀ i < j, ∀ q < W, mem (tab+i*W+q) = locRow hk i q
  acts : ∀ i < j, mem (act+i) = locActAt flag A hk i
  keep : ∀ z < tab, mem z = μ z

theorem locAcc_stable {m W tab act mat ctx : ℕ} {flag : Bool} {A : Matrix (Fin m) (Fin W) (ZMod 2)}
    {hk : m ≤ W} {μ : ℕ → ℤ} {j : ℕ} {mem out : ℕ → ℤ} (hj : j ≤ W.choose m)
    (hTA : tab+W.choose m*W ≤ act) (hAC : act+W.choose m ≤ ctx)
    (h : LocAcc m W tab act mat ctx flag A hk μ j mem) (hs : SameOutside mem out (ctx+7) m) :
    LocAcc m W tab act mat ctx flag A hk μ j out := by
  have hjW : j*W ≤ W.choose m*W := Nat.mul_le_mul_right _ hj
  refine ⟨?_,?_,?_,?_,?_,?_,?_,fun i hi q hq => ?_,fun i hi => ?_,fun z hz => ?_⟩
  · rw [hs _ (Or.inl (by omega))]; exact h.f0
  · rw [hs _ (Or.inl (by omega))]; exact h.f1
  · rw [hs _ (Or.inl (by omega))]; exact h.f2
  · rw [hs _ (Or.inl (by omega))]; exact h.f3
  · rw [hs _ (Or.inl (by omega))]; exact h.f4
  · rw [hs _ (Or.inl (by omega))]; exact h.f5
  · rw [hs _ (Or.inl (by omega))]; exact h.f6
  · have : i*W+W ≤ j*W := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
    rw [hs _ (Or.inl (by omega))]; exact h.rows i hi q hq
  · rw [hs _ (Or.inl (by omega))]; exact h.acts i hi
  · rw [hs _ (Or.inl (by omega))]; exact h.keep z hz

set_option maxHeartbeats 4000000 in
/-- One visit of the scan. -/
theorem locVisitStep_meets {lim : Limits} {P : Program} {D pVisit pTest : ℕ}
    {m W tab act mat ctx : ℕ} {flag : Bool} {A : Matrix (Fin m) (Fin W) (ZMod 2)} {μ : ℕ → ℤ}
    (Y : LocLay lim m W tab act mat ctx)
    (hVisit : P[pVisit]? = some (locVisitBody pTest)) (L : LocTestLinks P pTest)
    (hDepth : D+5 < lim.depth)
    (hA : flag = true → ∀ (i : Fin m) (q : Fin W), μ (mat+i.val*W+q.val) = ((A i q).val : ℤ))
    (j : ℕ) (hj : j < W.choose m) (mem : ℕ → ℤ)
    (h : LocAcc m W tab act mat ctx flag A Y.mW μ j mem)
    (hCo : ∀ i < m, mem (ctx+7+i) = (locCo Y.mW j i : ℤ)) :
    Meets lim P pVisit D [(m : ℤ),((ctx+7 : ℕ) : ℤ),(ctx : ℤ)] mem (locVisitTime m W) fun _ out =>
      LocAcc m W tab act mat ctx flag A Y.mW μ (j+1) out ∧
        ∀ i < m, out (ctx+7+i) = (locCo Y.mW j i : ℤ) := by
  obtain ⟨hSpace,hOne,hmW,_,hMT,hTA,hAC,hRoom⟩ := Y
  have hjW : (j+1)*W ≤ W.choose m*W := Nat.mul_le_mul_right _ hj
  rw [Nat.succ_mul] at hjW
  have E : LocVisitEnv lim m W (tab+j*W) (act+j) mat ctx :=
    ⟨hSpace,hOne,hmW,by omega,by omega,by omega,hRoom⟩
  have hSrc (i : Fin m) (q : Fin W) : mat+i.val*W+q.val < tab := by
    have hI := Nat.mul_le_mul_right W i.isLt
    rw [Nat.succ_mul] at hI
    have := q.isLt
    omega
  refine locMeets_mono (locVisit_meets flag A (locCo hmW j) (locCo_lt hmW j) hVisit L hDepth E
    h.f0 h.f1 h.f2 h.f3 h.f4 h.f5 h.f6 hCo
    (fun hf i q => (h.keep _ (hSrc i q)).trans (hA hf i q))) le_rfl ?_
  rintro _ out ⟨hRow,hAct,h1,h2,hFr⟩
  have hFr' (z : ℕ) (hz : (z < tab+j*W ∨ tab+j*W+W ≤ z) ∧ z ≠ act+j ∧ z ≠ ctx+1 ∧ z ≠ ctx+2 ∧
      z < ctx+7+m) : out z = mem z :=
    hFr z (by omega) (by omega) (by omega) (by unfold Outside; omega) (Or.inl (by omega))
      (Or.inl (by omega))
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,fun i hi q hq => ?_,fun i hi => ?_,fun z hz => ?_⟩,fun i hi => ?_⟩
  · rw [hFr' _ (by omega)]; exact h.f0
  · rw [h1]; congr 1; rw [Nat.succ_mul]; omega
  · rw [h2]; rfl
  · rw [hFr' _ (by omega)]; exact h.f3
  · rw [hFr' _ (by omega)]; exact h.f4
  · rw [hFr' _ (by omega)]; exact h.f5
  · rw [hFr' _ (by omega)]; exact h.f6
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · have : i*W+W ≤ j*W := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
      rw [hFr' _ (by omega)]; exact h.rows i hi q hq
    · rw [hRow q hq]; rfl
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · rw [hFr' _ (by omega)]; exact h.acts i hi
    · rw [hAct]; rfl
  · rw [hFr' _ (by omega)]; exact h.keep _ hz
  · rw [hFr' _ (by omega)]; exact hCo i hi

def locScanTime (m W : ℕ) : ℕ := 16*m+W.choose m*(locVisitTime m W+60*m+135)+65

theorem locAcc_zero {m W tab act mat ctx : ℕ} {flag : Bool} {A : Matrix (Fin m) (Fin W) (ZMod 2)}
    {hk : m ≤ W} {μ : ℕ → ℤ}
    (h0 : μ ctx = W) (h1 : μ (ctx+1) = tab) (h2 : μ (ctx+2) = act) (h3 : μ (ctx+3) = mat)
    (h4 : μ (ctx+4) = ((ctx+7+m : ℕ) : ℤ)) (h5 : μ (ctx+5) = ((ctx+7+m+m*m : ℕ) : ℤ))
    (h6 : μ (ctx+6) = (flag.toNat : ℤ)) :
    LocAcc m W tab act mat ctx flag A hk μ 0 μ :=
  ⟨h0,by simpa using h1,by simpa using h2,h3,h4,h5,h6,fun _ h => absurd h (Nat.not_lt_zero _),
    fun _ h => absurd h (Nat.not_lt_zero _),fun _ _ => rfl⟩

set_option maxHeartbeats 4000000 in
/-- The whole scan: after it, all `W.choose m` rows and act bits are written. -/
theorem locScan_meets {lim : Limits} {P : Program}
    {d pInit pSuf pLoop pVisit pStep pPivot pSuf2 pTest : ℕ}
    {m W tab act mat ctx : ℕ} {flag : Bool} {A : Matrix (Fin m) (Fin W) (ZMod 2)} {μ : ℕ → ℤ}
    (Y : LocLay lim m W tab act mat ctx)
    (hInitCode : P[pInit]? = some (selectorInitVisitSubsetsBody pSuf pLoop))
    (hSuf : P[pSuf]? = some selectorSubsetSuffixBody)
    (hLoop : P[pLoop]? = some (selectorVisitSubsetsBody pVisit pStep))
    (hStepCode : P[pStep]? = some (selectorSubsetStepBody pPivot pSuf2))
    (hPivot : P[pPivot]? = some selectorSubsetPivotBody)
    (hSuf2 : P[pSuf2]? = some selectorSubsetSuffixBody)
    (hVisit : P[pVisit]? = some (locVisitBody pTest)) (L : LocTestLinks P pTest)
    (hDepth : d+7 < lim.depth)
    (hA : flag = true → ∀ (i : Fin m) (q : Fin W), μ (mat+i.val*W+q.val) = ((A i q).val : ℤ))
    (h0 : μ ctx = W) (h1 : μ (ctx+1) = tab) (h2 : μ (ctx+2) = act) (h3 : μ (ctx+3) = mat)
    (h4 : μ (ctx+4) = ((ctx+7+m : ℕ) : ℤ)) (h5 : μ (ctx+5) = ((ctx+7+m+m*m : ℕ) : ℤ))
    (h6 : μ (ctx+6) = (flag.toNat : ℤ)) :
    Meets lim P pInit d [(m : ℤ),(W : ℤ),((ctx+7 : ℕ) : ℤ),(ctx : ℤ)] μ (locScanTime m W)
      fun _ out => LocAcc m W tab act mat ctx flag A Y.mW μ (W.choose m) out := by
  have Y' := Y
  obtain ⟨hSpace,hOne,hmW,hWw,hMT,hTA,hAC,hRoom⟩ := Y'
  have h := selectorVisitAllSubsets_meets (d := d) (k := m) (n := W) (ptr := ctx+7) (ctx := ctx)
    (μ := μ) (fun _ => locVisitTime m W) (LocAcc m W tab act mat ctx flag A hmW μ)
    hInitCode hSuf hLoop hStepCode hPivot hSuf2
    (fun mem hs => locAcc_stable (Nat.zero_le _) hTA hAC (locAcc_zero h0 h1 h2 h3 h4 h5 h6) hs)
    hmW (by omega) hWw (by omega) hSpace hOne (by omega)
    (fun j hj mem hacc hco => locVisitStep_meets Y hVisit L (by omega) hA j hj mem hacc hco)
    (fun j hj mem out hacc hs => locAcc_stable hj hTA hAC hacc hs)
  refine locMeets_mono h ?_ (fun _ _ h => h)
  simp only [Finset.sum_const,Finset.card_range,smul_eq_mul,locScanTime]
  apply le_of_eq; ring

/-! ## Initialized execution -/

theorem locInit_seq {lim : Limits} {P : Program} {d t₁ t₂ : ℕ} {s₁ s₂ : Stmt} {σ σ' σ'' : State}
    {ready : Set ℤ}
    (h₁ : ∀ r, ready ⊆ r → ∃ r', OracleNativeInitializedExec lim P d s₁ σ σ' t₁ r r')
    (h₂ : ∀ r, ready ⊆ r → ∃ r', OracleNativeInitializedExec lim P d s₂ σ' σ'' t₂ r r') :
    ∀ r, ready ⊆ r → ∃ r', OracleNativeInitializedExec lim P d (s₁ ;; s₂) σ σ'' (t₁+t₂) r r' := by
  intro r hr
  obtain ⟨r₁,H₁⟩ := h₁ r hr
  obtain ⟨r₂,H₂⟩ := h₂ r₁ (hr.trans H₁.keeps)
  exact ⟨r₂,.seq H₁ H₂⟩

/-- Statements that never assign register `j`. -/
def locNoWrite (j : ℕ) : Stmt → Bool
  | .skip => true
  | .set x _ => x != j
  | .store _ _ => true
  | .seq s t => locNoWrite j s && locNoWrite j t
  | .ite _ s t => locNoWrite j s && locNoWrite j t
  | .while _ s => locNoWrite j s
  | .call _ _ x => x != j

theorem locNoWrite_keeps {lim : Limits} {P : Program} {d t j : ℕ} {s : Stmt} {σ σ' : State}
    (h : Exec lim P d s σ σ' t) (hs : locNoWrite j s = true) : σ'.loc j = σ.loc j := by
  induction h with
  | skip => rfl
  | set _ =>
    simp only [locNoWrite,bne_iff_ne,ne_eq] at hs
    exact Function.update_of_ne (Ne.symm hs) ..
  | store => rfl
  | seq _ _ ih₁ ih₂ =>
    simp only [locNoWrite,Bool.and_eq_true] at hs
    exact (ih₂ hs.2).trans (ih₁ hs.1)
  | iteTrue _ _ _ ih =>
    simp only [locNoWrite,Bool.and_eq_true] at hs
    exact ih hs.1
  | iteFalse _ _ _ ih =>
    simp only [locNoWrite,Bool.and_eq_true] at hs
    exact ih hs.2
  | whileFalse => rfl
  | whileTrue _ _ _ _ ih₁ ih₂ =>
    exact (ih₂ hs).trans (ih₁ hs)
  | call =>
    simp only [locNoWrite,bne_iff_ne,ne_eq] at hs
    exact Function.update_of_ne (Ne.symm hs) ..

theorem locFor_init {lim : Limits} {P : Program} {idx len d t : ℕ} {a e : Expr} {σ σ' : State}
    {ready : Set ℤ} (h : Exec lim P d (.for idx (v len) (.store a e)) σ σ' t) (hNe : idx ≠ len)
    (hReads : ∀ τ live, (∀ j ≠ idx, τ.loc j = σ.loc j) → ready ⊆ live →
      0 ≤ τ.loc idx → τ.loc idx < σ.loc len →
      OracleNativeExpressionReads τ live a ∧ OracleNativeExpressionReads τ live e) :
    ∀ r, ready ⊆ r → ∃ r', OracleNativeInitializedExec lim P d (.for idx (v len) (.store a e))
      σ σ' t r r' := by
  intro r hr
  obtain ⟨f,hT,-⟩ := oracleTrackedStoreFor_initialized (ready := r) hNe (fun _ => ∅) h
    (fun τ live hl hs h0 h1 => ⟨(hReads τ live hl (hr.trans hs) h0 h1).1,
      (hReads τ live hl (hr.trans hs) h0 h1).2,Set.empty_subset _⟩)
  exact ⟨f,hT⟩

/-- The visit's tail after the test: every load reads the context or the coordinates. -/
theorem locTail_initialized {lim : Limits} {P : Program} {D t m ctx : ℕ} {σ out : State}
    {ready : Set ℤ}
    (hl0 : σ.loc 0 = m) (hl1 : σ.loc 1 = ((ctx+7 : ℕ) : ℤ)) (hl2 : σ.loc 2 = ctx)
    (hR : ∀ i < 7+m, (ctx : ℤ)+(i : ℤ) ∈ ready)
    (h : Exec lim P D (.set 7 (M (v 2 +' k 2)) ;; .store (v 7) (v 6) ;;
        .store (v 2 +' k 2) (v 7 +' k 1) ;; .set 3 (M (v 2 +' k 1)) ;; .set 4 (M (v 2)) ;;
        .for 5 (v 4) (.store (v 3 +' v 5) (k 0)) ;;
        .for 5 (v 0) (.store (v 3 +' M (v 1 +' v 5)) (k 1)) ;;
        .store (v 2 +' k 1) (v 3 +' v 4) ;; .set 0 (k 0)) σ out t) :
    ∀ r, ready ⊆ r → ∃ r', OracleNativeInitializedExec lim P D (.set 7 (M (v 2 +' k 2)) ;;
        .store (v 7) (v 6) ;;
        .store (v 2 +' k 2) (v 7 +' k 1) ;; .set 3 (M (v 2 +' k 1)) ;; .set 4 (M (v 2)) ;;
        .for 5 (v 4) (.store (v 3 +' v 5) (k 0)) ;;
        .for 5 (v 0) (.store (v 3 +' M (v 1 +' v 5)) (k 1)) ;;
        .store (v 2 +' k 1) (v 3 +' v 4) ;; .set 0 (k 0)) σ out t r r' := by
  have r0 : (ctx : ℤ) ∈ ready := by simpa using hR 0 (by omega)
  have r1 : (ctx : ℤ)+1 ∈ ready := by simpa using hR 1 (by omega)
  have r2 : (ctx : ℤ)+2 ∈ ready := by simpa using hR 2 (by omega)
  cases h with | seq h1 h =>
  cases h1 with | set hs1 =>
  cases h with | seq h2 h =>
  cases h2 with | store ha2 he2 hd2 =>
  cases h with | seq h3 h =>
  cases h3 with | store ha3 he3 hd3 =>
  cases h with | seq h4 h =>
  cases h4 with | set hs4 =>
  cases h with | seq h5 h =>
  cases h5 with | set hs5 =>
  cases h with | seq h6 h =>
  cases h with | seq h7 h =>
  cases h with | seq h8 h9 =>
  cases h8 with | store ha8 he8 hd8 =>
  cases h9 with | set hs9 =>
  refine locInit_seq (fun r hr => ⟨r,.set hs1 ?_⟩) (locInit_seq
    (fun r hr => ⟨_,.store ha2 he2 hd2 trivial trivial⟩) (locInit_seq
    (fun r hr => ⟨_,.store ha3 he3 hd3 ⟨trivial,trivial⟩ ⟨trivial,trivial⟩⟩) (locInit_seq
    (fun r hr => ⟨r,.set hs4 ?_⟩) (locInit_seq (fun r hr => ⟨r,.set hs5 ?_⟩) (locInit_seq
    (locFor_init h6 (by decide) ?_) (locInit_seq (locFor_init h7 (by decide) ?_) (locInit_seq
    (fun r hr => ⟨_,.store ha8 he8 hd8 ⟨trivial,trivial⟩ ⟨trivial,trivial⟩⟩)
    (fun r hr => ⟨r,.set hs9 trivial⟩))))))))
  · simp only [OracleNativeExpressionReads,Expr.val,Op.eval,hl2]
    exact ⟨⟨trivial,trivial⟩,hr r2⟩
  · simp [OracleNativeExpressionReads,Expr.val,Op.eval,Function.update_of_ne,hl2]
    exact hr r1
  · simp [OracleNativeExpressionReads,Expr.val,Op.eval,Function.update_of_ne,hl2]
    exact hr r0
  · intro τ live _ _ _ _; exact ⟨⟨trivial,trivial⟩,trivial⟩
  · intro τ live hLoc hsub hpos hlt
    refine ⟨⟨trivial,⟨trivial,trivial⟩,?_⟩,trivial⟩
    have k6 := fun j (hj : locNoWrite j (.for 5 (v 4) (.store (v 3 +' v 5) (k 0))) = true) =>
      locNoWrite_keeps h6 hj
    have e1 := (hLoc 1 (by decide)).trans (k6 1 rfl)
    have e0 := k6 0 rfl
    simp [Function.update_of_ne,hl1,hl0,Expr.val] at e1 e0
    rw [e0] at hlt
    simp only [Expr.val,Op.eval,e1]
    have hτ : 0 ≤ τ.loc 5 := hpos
    obtain ⟨i,hi⟩ := Int.eq_ofNat_of_zero_le hτ
    rw [hi] at hlt ⊢
    have := hR (7+i) (by omega)
    apply hsub
    convert this using 1
    push_cast; ring

set_option maxHeartbeats 4000000 in
/-- One visit reads only the context, the coordinates and (in the test) the matrix. -/
theorem locVisitBody_initialized {lim : Limits} {P : Program} {D t pTest : ℕ}
    {m W mat ctx dst scr : ℕ} {μ : ℕ → ℤ} {out : State} {ready : Set ℤ} (L : LocTestLinks P pTest)
    (hR : ∀ i < 7+m, (ctx : ℤ)+(i : ℤ) ∈ ready)
    (hMat : oracleLightDenseSpan ready mat ((m*W : ℕ) : ℤ))
    (h0 : μ ctx = W) (h3 : μ (ctx+3) = mat) (h4 : μ (ctx+4) = dst) (h5 : μ (ctx+5) = scr)
    (hSep : ctx+7+m ≤ dst)
    (hItem : ∀ i < m, 0 ≤ μ (ctx+7+i) ∧ μ (ctx+7+i) < W)
    (h : Exec lim P D (locVisitBody pTest) ⟨frame [(m : ℤ),((ctx+7 : ℕ) : ℤ),(ctx : ℤ)],μ⟩ out t) :
    ∃ final, OracleNativeInitializedExec lim P D (locVisitBody pTest)
      ⟨frame [(m : ℤ),((ctx+7 : ℕ) : ℤ),(ctx : ℤ)],μ⟩ out t ready final := by
  unfold locVisitBody at h ⊢
  cases h with | seq hIte hTail =>
  have hk (j : ℕ) (hj : j < 3) : _ := locNoWrite_keeps (j := j) hIte (by
    interval_cases j <;> rfl)
  have hl0 := hk 0 (by decide)
  have hl1 := hk 1 (by decide)
  have hl2 := hk 2 (by decide)
  simp only [frame,List.getD_cons_zero,List.getD_cons_succ] at hl0 hl1 hl2
  have r0 : (ctx : ℤ) ∈ ready := by simpa using hR 0 (by omega)
  have r3 : (ctx : ℤ)+3 ∈ ready := by simpa using hR 3 (by omega)
  have r4 : (ctx : ℤ)+4 ∈ ready := by simpa using hR 4 (by omega)
  have r5 : (ctx : ℤ)+5 ∈ ready := by simpa using hR 5 (by omega)
  have r6 : (ctx : ℤ)+6 ∈ ready := by simpa using hR 6 (by omega)
  have t3 : ((ctx : ℤ)+3).toNat = ctx+3 := by omega
  have t4 : ((ctx : ℤ)+4).toNat = ctx+4 := by omega
  have t5 : ((ctx : ℤ)+5).toNat = ctx+5 := by omega
  refine locInit_seq (ready := ready) (fun r hr => ?_)
    (locTail_initialized hl0 hl1 hl2 hR hTail) ready subset_rfl
  have hCond : OracleNativeConditionReads ⟨frame [(m : ℤ),((ctx+7 : ℕ) : ℤ),(ctx : ℤ)],μ⟩ r
      (M (v 2 +' k 6) =' k 1) := by
    refine ⟨⟨⟨trivial,trivial⟩,?_⟩,trivial⟩
    simpa [Expr.val,Op.eval,frame] using hr r6
  cases hIte with
  | iteFalse hs hc hSet =>
    cases hSet with | set hs' =>
    exact ⟨r,.iteFalse hs hc hCond (.set hs' trivial)⟩
  | iteTrue hs hc hCall =>
    have hv : [M (v 2 +' k 3),M (v 2),v 0,v 1,M (v 2 +' k 4),M (v 2 +' k 5)].map
        (·.val ⟨frame [(m : ℤ),((ctx+7 : ℕ) : ℤ),(ctx : ℤ)],μ⟩) =
        [((mat : ℕ) : ℤ),((W : ℕ) : ℤ),((m : ℕ) : ℤ),((ctx+7 : ℕ) : ℤ),((dst : ℕ) : ℤ),
          ((scr : ℕ) : ℤ)] := by
      simp [Expr.val,Op.eval,frame,t3,t4,t5,h0,h3,h4,h5]
    obtain ⟨r',hT,-⟩ := pcCall_init (R := fun _ => True) hv L.hTest
      (by
        intro e he
        simp only [List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl|rfl|rfl|rfl|rfl|rfl
        · exact ⟨⟨trivial,trivial⟩,by simpa [Expr.val,Op.eval,frame] using hr r3⟩
        · exact ⟨trivial,by simpa [Expr.val,Op.eval,frame] using hr r0⟩
        · trivial
        · trivial
        · exact ⟨⟨trivial,trivial⟩,by simpa [Expr.val,Op.eval,frame] using hr r4⟩
        · exact ⟨⟨trivial,trivial⟩,by simpa [Expr.val,Op.eval,frame] using hr r5⟩)
      hCall
      (by
        intro out' t' hRun
        obtain ⟨f,hf⟩ := oracleLightGoodRestrictionTestConcrete_initialized (ready := r)
          L.hRestrict L.hRow L.hDet L.hStage L.hFind L.hMaybeSwap L.hSwap L.hCopy L.hEliminate
          L.hAdd hRun (pcDenseSpan_mono hMat hr)
          (fun i hi hl => by
            have hi' : i.toNat < m := by omega
            have := hr (hR (7+i.toNat) (by omega))
            convert this using 1; push_cast; omega)
          hSep (fun i hi => by simpa using hItem i hi)
        exact ⟨f,hf,trivial⟩)
    exact ⟨r',.iteTrue hs hc hCond hT⟩

set_option maxHeartbeats 8000000 in
/-- The scan reads only initialized cells. -/
theorem locScan_initialized {lim : Limits} {P : Program}
    {d t pSuf pLoop pVisit pStep pPivot pSuf2 pTest : ℕ}
    {m W tab act mat ctx : ℕ} {flag : Bool} {A : Matrix (Fin m) (Fin W) (ZMod 2)} {μ : ℕ → ℤ}
    {out : State} {ready : Set ℤ}
    (Y : LocLay lim m W tab act mat ctx)
    (hSuf : P[pSuf]? = some selectorSubsetSuffixBody)
    (hLoop : P[pLoop]? = some (selectorVisitSubsetsBody pVisit pStep))
    (hStepCode : P[pStep]? = some (selectorSubsetStepBody pPivot pSuf2))
    (hPivot : P[pPivot]? = some selectorSubsetPivotBody)
    (hSuf2 : P[pSuf2]? = some selectorSubsetSuffixBody)
    (hVisit : P[pVisit]? = some (locVisitBody pTest)) (L : LocTestLinks P pTest)
    (hDepth : d+7 < lim.depth)
    (hA : flag = true → ∀ (i : Fin m) (q : Fin W), μ (mat+i.val*W+q.val) = ((A i q).val : ℤ))
    (h0 : μ ctx = W) (h1 : μ (ctx+1) = tab) (h2 : μ (ctx+2) = act) (h3 : μ (ctx+3) = mat)
    (h4 : μ (ctx+4) = ((ctx+7+m : ℕ) : ℤ)) (h5 : μ (ctx+5) = ((ctx+7+m+m*m : ℕ) : ℤ))
    (h6 : μ (ctx+6) = (flag.toNat : ℤ))
    (hR : ∀ i < 7+m, (ctx : ℤ)+(i : ℤ) ∈ ready)
    (hMat : oracleLightDenseSpan ready mat ((m*W : ℕ) : ℤ))
    (h : Exec lim P d (selectorInitVisitSubsetsBody pSuf pLoop)
      ⟨frame [(m : ℤ),(W : ℤ),((ctx+7 : ℕ) : ℤ),(ctx : ℤ)],μ⟩ out t) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorInitVisitSubsetsBody pSuf pLoop)
      ⟨frame [(m : ℤ),(W : ℤ),((ctx+7 : ℕ) : ℤ),(ctx : ℤ)],μ⟩ out t ready final := by
  have Y' := Y
  obtain ⟨hSpace,hOne,hmW,hWw,hMT,hTA,hAC,hRoom⟩ := Y'
  set cap := W.choose m with hcap
  have hCapPos : 0 < cap := Nat.choose_pos hmW
  have hSites (live : Set ℤ) (hl : ready ⊆ live) : oracleLightDenseSpan live ((ctx+7 : ℕ) : ℤ) m := by
    intro i hi hl'
    have := hl (hR (7+i.toNat) (by omega))
    convert this using 1; push_cast; omega
  let Inv : State → Set ℤ → Prop := fun st live => ready ⊆ live ∧ ∃ j ≤ cap,
    (0 < st.loc 4 → j < cap) ∧ LocAcc m W tab act mat ctx flag A hmW μ j st.mem ∧
    (j < cap → ∀ i < m, st.mem (ctx+7+i) = (locCo hmW j i : ℤ))
  let Seen : State → Set ℤ → Prop := fun st live => ready ⊆ live ∧ ∃ j < cap,
    LocAcc m W tab act mat ctx flag A hmW μ (j+1) st.mem ∧
    ∀ i < m, st.mem (ctx+7+i) = (locCo hmW j i : ℤ)
  have hl0 : frame [(m : ℤ),(W : ℤ),((ctx+7 : ℕ) : ℤ),(ctx : ℤ)] 0 = m := rfl
  have hl1 : frame [(m : ℤ),(W : ℤ),((ctx+7 : ℕ) : ℤ),(ctx : ℤ)] 1 = W := rfl
  have hl2 : frame [(m : ℤ),(W : ℤ),((ctx+7 : ℕ) : ℤ),(ctx : ℤ)] 2 = ((ctx+7 : ℕ) : ℤ) := rfl
  have hl3 : frame [(m : ℤ),(W : ℤ),((ctx+7 : ℕ) : ℤ),(ctx : ℤ)] 3 = ctx := rfl
  have hLoopRun : ∀ (mem : ℕ → ℤ) (next : Set ℤ) (stop : State) steps, ready ⊆ next →
      (∀ i < m, mem (ctx+7+i) = (i : ℤ)) ∧ SameOutside μ mem (ctx+7) m →
      Exec lim P (d+1) (selectorVisitSubsetsBody pVisit pStep)
        ⟨frame [(m : ℤ),(W : ℤ),((ctx+7 : ℕ) : ℤ),(ctx : ℤ)],mem⟩ stop steps →
      ∃ final, OracleNativeInitializedExec lim P (d+1) (selectorVisitSubsetsBody pVisit pStep)
        ⟨frame [(m : ℤ),(W : ℤ),((ctx+7 : ℕ) : ℤ),(ctx : ℤ)],mem⟩ stop steps next final := by
    intro mem next stop steps hNext ⟨hFirst,hSame⟩ hRun
    obtain ⟨final,hTrack,_⟩ := oracleLightGoodCatalogVisitSubsets_initialized Inv Seen hRun
      (by
        refine ⟨hNext,0,Nat.zero_le _,fun _ => hCapPos,
          locAcc_stable (Nat.zero_le _) hTA hAC (locAcc_zero h0 h1 h2 h3 h4 h5 h6) hSame,?_⟩
        intro _ i hi
        change mem (ctx+7+i) = _
        rw [hFirst i hi]
        exact_mod_cast (selectorSubsetSequence_first hmW i hi).symm)
      (by
        intro work start stp live hLoc hPos hInv hCall
        obtain ⟨hReady,j,hjle,hjlt,hAcc,hCo⟩ := hInv
        have hj := hjlt hPos
        have hCo' := hCo hj
        have s0 := (hLoc 0 (by decide)).trans hl0
        have s2 := (hLoc 2 (by decide)).trans hl2
        have s3 := (hLoc 3 (by decide)).trans hl3
        have hv : [v 0,v 2,v 3].map (·.val start) = [(m : ℤ),((ctx+7 : ℕ) : ℤ),(ctx : ℤ)] := by
          simp [Expr.val,s0,s2,s3]
        have hMeets := locVisitStep_meets (D := d+2) Y hVisit L (by omega) hA j hj start.mem hAcc hCo'
        obtain ⟨hAcc',hCo''⟩ := pcCall_post hv hMeets hCall
        obtain ⟨r',hT,-⟩ := pcCall_init (R := fun _ => True) hv hVisit
          (by simp [OracleNativeExpressionReads]) hCall
          (by
            intro out' t' hRun'
            obtain ⟨f,hf⟩ := locVisitBody_initialized (dst := ctx+7+m) (scr := ctx+7+m+m*m) L
              (fun i hi => hReady (hR i hi)) (pcDenseSpan_mono hMat hReady) hAcc.f0 hAcc.f3
              hAcc.f4 hAcc.f5 le_rfl
              (fun i hi => by rw [hCo' i hi]; have := locCo_lt hmW j i hi; omega) hRun'
            exact ⟨f,hf,trivial⟩)
        exact ⟨r',hT,hReady.trans hT.keeps,j,hj,hAcc',hCo''⟩)
      (by
        intro work start stp live hLoc hSeen hCall
        obtain ⟨hReady,j,hj,hAcc,hCo⟩ := hSeen
        have s0 := (hLoc 0 (by decide)).trans hl0
        have s1 := (hLoc 1 (by decide)).trans hl1
        have s2 := (hLoc 2 (by decide)).trans hl2
        let a := locCo hmW j
        have hMeets := selectorSubsetStep_meets (d := d+2) (k := m) (n := W) (ptr := ctx+7)
          (μ := start.mem) a hStepCode hPivot hSuf2 hCo (locCo_lt hmW j) hmW (by omega) hWw hSpace
          hOne (by omega)
        have hArgs : [v 0,v 1,v 2].map (·.val start) = [(m : ℤ),(W : ℤ),((ctx+7 : ℕ) : ℤ)] := by
          simp [Expr.val,s0,s1,s2]
        have hPost := oracleLightNativeCall_post (by rw [hArgs]; exact hMeets) hCall
        cases hCall with | call hSafe hCode hD hRun =>
        rw [hStepCode,Option.some.injEq] at hCode
        cases hCode
        rw [hArgs] at hRun
        obtain ⟨next,hTrack,_⟩ := oracleLightGoodCatalogSubsetStep_initialized (ready := live) a
          hPivot hSuf2 hCo (locCo_lt hmW j) hmW (by omega) hWw hSpace hOne (hSites live hReady) hRun
        refine ⟨next,.call hSafe (by simp [OracleNativeExpressionReads]) hStepCode hD
          (by rw [hArgs]; exact hTrack),hReady.trans hTrack.keeps,j+1,hj,?_⟩
        have hStop := selectorSubsetSequence_stop hmW hj
        simp only [Function.update_self] at hPost ⊢
        change (if selectorSubsetPivot a W m m = 0 then _ else _) at hPost
        by_cases hp : selectorSubsetPivot a W m m = 0
        · simp only [hp,↓reduceIte] at hPost
          obtain ⟨hRet,hSame⟩ := hPost
          refine ⟨fun hpos => by omega,?_,?_⟩
          · rw [hSame]; exact hAcc
          · intro hlt; exact absurd hlt (hStop.mp hp)
        · simp only [hp,↓reduceIte] at hPost
          obtain ⟨hRet,hNew,hSame⟩ := hPost
          have hNext : j+1 < cap := by
            by_contra hc; exact hp (hStop.mpr hc)
          refine ⟨fun _ => hNext,locAcc_stable hj hTA hAC hAcc hSame,?_⟩
          intro _ i hi
          show _ = ((selectorSubsetSequence hmW (j+1)).coords i : ℤ)
          rw [hNew i hi,selectorSubsetSequence_step hmW hj hi]
          simp only [a,hp,false_or])
    exact ⟨final,hTrack⟩
  obtain ⟨final,hT⟩ := pcInitVisit_initialized (ready := ready)
    (fun mem => (∀ i < m, mem (ctx+7+i) = (i : ℤ)) ∧ SameOutside μ mem (ctx+7) m)
    hSuf hLoop h
    (by
      intro mid steps hSufRun
      have hSufMeets := selectorSubsetSuffix_meets (d := d+1) (len := m) (ptr := ctx+7)
        (first := 0) (μ := μ) hSuf (by omega) (by push_cast; omega) hSpace hOne
      have hPost := pcMeets_post hSufMeets hSuf (by simpa [frame] using hSufRun)
      exact ⟨fun i hi => by simpa using hPost.2.1 i hi,hPost.2.2⟩)
    (by
      intro mem next stop steps hNext hRr hExec
      exact hLoopRun mem next stop steps hNext hRr (by simpa [frame] using hExec))
  exact ⟨final,hT⟩

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# The main procedure of the locator table and act phases

ABI `[M, W, start, len, tab, mat, act, ctx, flag]`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate

noncomputable section

def locMainBody (pFill pInit : ℕ) : Stmt :=
  .call pFill [v 2,v 3,k 0] 9 ;;
  .store (v 7) (v 1) ;;
  .store (v 7 +' k 1) (v 4) ;;
  .store (v 7 +' k 2) (v 6) ;;
  .store (v 7 +' k 3) (v 5) ;;
  .store (v 7 +' k 4) ((v 7 +' k 7) +' v 0) ;;
  .store (v 7 +' k 5) (((v 7 +' k 7) +' v 0) +' (v 0 *' v 0)) ;;
  .store (v 7 +' k 6) (v 8) ;;
  .call pInit [v 0,v 1,v 7 +' k 7,v 7] 9 ;;
  .set 0 (k 0)

def locMainTime (m W len : ℕ) : ℕ := 13*len+locScanTime m W+200

/-- The argument values of the main procedure. -/
abbrev locMainVals (m W start len tab mat act ctx : ℕ) (flag : Bool) : List ℤ :=
  [(m : ℤ),(W : ℤ),(start : ℤ),(len : ℤ),(tab : ℤ),(mat : ℤ),(act : ℤ),(ctx : ℤ),(flag.toNat : ℤ)]

theorem locG_c7 {lim : Limits} {σ : State} {x y c m : ℕ} (hx : σ.loc x = c) (hy : σ.loc y = m)
    (hb : c+7+m ≤ lim.space) (hw : (lim.space : ℤ) ≤ lim.word) :
    ((v x +' k 7) +' v y).Gives lim σ ((c+7+m : ℕ) : ℤ) := by
  simp only [Expr.Gives,Expr.Safe,Expr.val,Op.eval,hx,hy,true_and,and_true,abs_le,Nat.cast_add,
    Nat.cast_ofNat]
  omega

theorem locG_c7sq {lim : Limits} {σ : State} {x y c m : ℕ} (hx : σ.loc x = c) (hy : σ.loc y = m)
    (hb : c+7+m+m*m ≤ lim.space) (hw : (lim.space : ℤ) ≤ lim.word) :
    (((v x +' k 7) +' v y) +' (v y *' v y)).Gives lim σ ((c+7+m+m*m : ℕ) : ℤ) := by
  have hmm : ((m : ℤ)*m) ≤ lim.space := by
    have : ((m*m : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (by omega : m*m ≤ lim.space)
    simpa using this
  have hm0 : (0 : ℤ) ≤ (m : ℤ)*m := by positivity
  simp only [Expr.Gives,Expr.Safe,Expr.val,Op.eval,hx,hy,true_and,and_true,abs_le,Nat.cast_add,
    Nat.cast_mul,Nat.cast_ofNat]
  omega

set_option maxHeartbeats 8000000 in
theorem locMain_meets {lim : Limits} {P : Program}
    {d entry pFill pInit pSuf pLoop pVisit pStep pPivot pSuf2 pTest : ℕ}
    {m W start len tab act mat ctx : ℕ} {flag : Bool} {A : Matrix (Fin m) (Fin W) (ZMod 2)}
    {μ : ℕ → ℤ}
    (Y : LocLay lim m W tab act mat ctx)
    (hEntry : P[entry]? = some (locMainBody pFill pInit)) (hFill : P[pFill]? = some fillBody)
    (hInitCode : P[pInit]? = some (selectorInitVisitSubsetsBody pSuf pLoop))
    (hSuf : P[pSuf]? = some selectorSubsetSuffixBody)
    (hLoop : P[pLoop]? = some (selectorVisitSubsetsBody pVisit pStep))
    (hStepCode : P[pStep]? = some (selectorSubsetStepBody pPivot pSuf2))
    (hPivot : P[pPivot]? = some selectorSubsetPivotBody)
    (hSuf2 : P[pSuf2]? = some selectorSubsetSuffixBody)
    (hVisit : P[pVisit]? = some (locVisitBody pTest)) (L : LocTestLinks P pTest)
    (hDepth : d+8 < lim.depth)
    (hStart : start ≤ tab) (hEnd : ctx+7+m+m*m+m ≤ start+len) (hLen : start+len ≤ lim.space)
    (hA : flag = true → mat+m*W ≤ start ∧
      ∀ (i : Fin m) (q : Fin W), μ (mat+i.val*W+q.val) = ((A i q).val : ℤ)) :
    Meets lim P entry d (locMainVals m W start len tab mat act ctx flag) μ (locMainTime m W len)
      (fun _ out => (∀ i < W.choose m, ∀ q < W, out (tab+i*W+q) = locRow Y.mW i q) ∧
        (∀ i < W.choose m, out (act+i) = locActAt flag A Y.mW i) ∧ ∀ z < start, out z = μ z) := by
  have Y' := Y
  obtain ⟨hSpace,hOne,hmW,hWw,hMT,hTA,hAC,hRoom⟩ := Y'
  have hTm : locMainTime m W len = 13*len+locScanTime m W+200 := rfl
  have hc3 : (List.map Expr.cost [v 2,v 3,k 0]).sum = 3 := rfl
  have hc4 : (List.map Expr.cost [v 0,v 1,v 7 +' k 7,v 7]).sum = 6 := rfl
  have hfT : fillTime len = 13*len+6 := rfl
  apply Meets.of_body hEntry
  unfold locMainBody
  refine Ends.callThen (fill_meets (d := d+1) (μ := μ) (dst := start) (n := len) (x := 0) hFill
    hSpace hLen) ?_ ⟨?_,?_⟩ (by omega)
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,fillTime]; omega)
  · rintro r μ1 ⟨-,hF⟩
    have e0 : Function.update (frame (locMainVals m W start len tab mat act ctx flag)) 9 r 0 = m := by
      simp [Function.update_of_ne,frame]
    have e1 : Function.update (frame (locMainVals m W start len tab mat act ctx flag)) 9 r 1 = W := by
      simp [Function.update_of_ne,frame]
    have e4 : Function.update (frame (locMainVals m W start len tab mat act ctx flag)) 9 r 4 = tab := by
      simp [Function.update_of_ne,frame]
    have e5 : Function.update (frame (locMainVals m W start len tab mat act ctx flag)) 9 r 5 = mat := by
      simp [Function.update_of_ne,frame]
    have e6 : Function.update (frame (locMainVals m W start len tab mat act ctx flag)) 9 r 6 = act := by
      simp [Function.update_of_ne,frame]
    have e7 : Function.update (frame (locMainVals m W start len tab mat act ctx flag)) 9 r 7 = ctx := by
      simp [Function.update_of_ne,frame]
    have e8 : Function.update (frame (locMainVals m W start len tab mat act ctx flag)) 9 r 8 =
        (flag.toNat : ℤ) := by
      simp [Function.update_of_ne,frame]
    generalize Function.update (frame (locMainVals m W start len tab mat act ctx flag)) 9 r = l1
      at e0 e1 e4 e5 e6 e7 e8
    refine locStoreThen ctx (W : ℤ) ?_ (locG_var e7) (locG_var e1) (by omega)
      (by simp only [Expr.cost]; omega)
    refine locStoreThen (ctx+1) (tab : ℤ) ?_ (locG_add e7 (by omega) hSpace) (locG_var e4) (by omega)
      (by simp only [Expr.cost]; omega)
    refine locStoreThen (ctx+2) (act : ℤ) ?_ (locG_add e7 (by omega) hSpace) (locG_var e6) (by omega)
      (by simp only [Expr.cost]; omega)
    refine locStoreThen (ctx+3) (mat : ℤ) ?_ (locG_add e7 (by omega) hSpace) (locG_var e5) (by omega)
      (by simp only [Expr.cost]; omega)
    refine locStoreThen (ctx+4) ((ctx+7+m : ℕ) : ℤ) ?_ (locG_add e7 (by omega) hSpace)
      (locG_c7 (c := ctx) (m := m) e7 e0 (by omega) hSpace) (by omega) (by simp only [Expr.cost]; omega)
    refine locStoreThen (ctx+5) ((ctx+7+m+m*m : ℕ) : ℤ) ?_ (locG_add e7 (by omega) hSpace)
      (locG_c7sq (c := ctx) (m := m) e7 e0 (by omega) hSpace) (by omega) (by simp only [Expr.cost]; omega)
    refine locStoreThen (ctx+6) (flag.toNat : ℤ) ?_ (locG_add e7 (by omega) hSpace) (locG_var e8)
      (by omega) (by simp only [Expr.cost]; omega)
    set μ0 := Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update μ1 ctx (W : ℤ)) (ctx+1) (tab : ℤ)) (ctx+2) (act : ℤ))
      (ctx+3) (mat : ℤ)) (ctx+4) ((ctx+7+m : ℕ) : ℤ)) (ctx+5) ((ctx+7+m+m*m : ℕ) : ℤ))
      (ctx+6) (flag.toNat : ℤ) with hμ0
    have hK (z : ℕ) (hz : z < ctx) : μ0 z = μ1 z := by
      simp only [hμ0]
      rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega),
        Function.update_of_ne (by omega),Function.update_of_ne (by omega),
        Function.update_of_ne (by omega),Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
    have hK' (z : ℕ) (hz : z < start) : μ0 z = μ z :=
      (hK z (by omega)).trans (hF z (Or.inl hz))
    have hScan := locScan_meets (d := d+1) (μ := μ0) (A := A) (flag := flag) Y hInitCode hSuf hLoop
      hStepCode hPivot hSuf2 hVisit L (by omega)
      (fun hf i q => by
        obtain ⟨hle,hv⟩ := hA hf
        have hI := Nat.mul_le_mul_right W i.isLt
        rw [Nat.succ_mul] at hI
        have := q.isLt
        rw [hK' _ (by omega)]; exact hv i q)
      (by simp [hμ0]) (by simp [hμ0]) (by simp [hμ0]) (by simp [hμ0]) (by simp [hμ0])
      (by simp [hμ0]) (by simp [hμ0])
    refine Ends.callThen hScan ?_ ⟨?_,?_⟩ (by omega)
      (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    · rintro r' out hAcc
      refine Ends.setVal 0 ⟨hAcc.rows,hAcc.acts,fun z hz => ?_⟩ (locG_const (by omega))
        (by simp only [Expr.cost]; omega)
      exact (hAcc.keep z (by omega)).trans (hK' z hz)
    · intro e he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl|rfl <;>
        simp [Expr.Safe,Expr.val,Op.eval,e0,e1,e7,abs_le] <;> omega
    · simp [Expr.val,Op.eval,e0,e1,e7]
  · intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl <;> simp [Expr.Safe] <;> omega
  · simp [Expr.val,frame]

theorem locStore_init {lim : Limits} {P : Program} {d t : ℕ} {a e : Expr} {σ σ' : State}
    (h : Exec lim P d (.store a e) σ σ' t) (ha : oracleNativeRegisterExpr a = true)
    (he : oracleNativeRegisterExpr e = true) (r : Set ℤ) :
    ∃ r', OracleNativeInitializedExec lim P d (.store a e) σ σ' t r r' :=
  ⟨_,pcStore_init h (oracleNativeRegisterExpr_reads ha _ _) (oracleNativeRegisterExpr_reads he _ _) rfl⟩

set_option maxHeartbeats 8000000 in
theorem locMain_initialized {lim : Limits} {P : Program}
    {d t pFill pInit pSuf pLoop pVisit pStep pPivot pSuf2 pTest : ℕ}
    {m W start len tab act mat ctx : ℕ} {flag : Bool} {A : Matrix (Fin m) (Fin W) (ZMod 2)}
    {μ : ℕ → ℤ} {out : State} {ready : Set ℤ}
    (Y : LocLay lim m W tab act mat ctx)
    (hFill : P[pFill]? = some fillBody)
    (hInitCode : P[pInit]? = some (selectorInitVisitSubsetsBody pSuf pLoop))
    (hSuf : P[pSuf]? = some selectorSubsetSuffixBody)
    (hLoop : P[pLoop]? = some (selectorVisitSubsetsBody pVisit pStep))
    (hStepCode : P[pStep]? = some (selectorSubsetStepBody pPivot pSuf2))
    (hPivot : P[pPivot]? = some selectorSubsetPivotBody)
    (hSuf2 : P[pSuf2]? = some selectorSubsetSuffixBody)
    (hVisit : P[pVisit]? = some (locVisitBody pTest)) (L : LocTestLinks P pTest)
    (hDepth : d+8 < lim.depth)
    (hStart : start ≤ tab) (hEnd : ctx+7+m+m*m+m ≤ start+len) (hLen : start+len ≤ lim.space)
    (hA : flag = true → mat+m*W ≤ start ∧
      ∀ (i : Fin m) (q : Fin W), μ (mat+i.val*W+q.val) = ((A i q).val : ℤ))
    (hMat : oracleLightDenseSpan ready mat ((m*W : ℕ) : ℤ) ∨ (start ≤ mat ∧ mat+m*W ≤ start+len))
    (h : Exec lim P d (locMainBody pFill pInit)
      ⟨frame (locMainVals m W start len tab mat act ctx flag),μ⟩ out t) :
    ∃ final, OracleNativeInitializedExec lim P d (locMainBody pFill pInit)
      ⟨frame (locMainVals m W start len tab mat act ctx flag),μ⟩ out t ready final ∧
      oracleLightDenseSpan final start len := by
  have Y' := Y
  obtain ⟨hSpace,hOne,hmW,hWw,hMT,hTA,hAC,hRoom⟩ := Y'
  unfold locMainBody at h ⊢
  cases h with | seq hF h =>
  cases h with | seq hS0 h =>
  cases h with | seq hS1 h =>
  cases h with | seq hS2 h =>
  cases h with | seq hS3 h =>
  cases h with | seq hS4 h =>
  cases h with | seq hS5 h =>
  cases h with | seq hS6 h =>
  cases h with | seq hC h0 =>
  -- fill
  have hvF : [v 2,v 3,k 0].map (·.val ⟨frame (locMainVals m W start len tab mat act ctx flag),μ⟩) =
      [(start : ℤ),(len : ℤ),0] := by simp [Expr.val,frame]
  obtain ⟨-,hFF⟩ := pcCall_post hvF
    (fill_meets (d := d+1) (μ := μ) (dst := start) (n := len) (x := 0) hFill hSpace hLen) hF
  obtain ⟨r1,hT1,hSpan1⟩ := pcCall_init (R := fun r => oracleLightDenseSpan r start len) hvF hFill
    (by simp [OracleNativeExpressionReads]) hF (by
      intro out' t' hRun
      obtain ⟨r',hT,hW⟩ := oracleLightFill_initialized (r := ready) hRun
      exact ⟨r',hT,fun i hi hl => by simpa [frame] using hW i hi (by simpa [frame] using hl)⟩)
  cases hF with | call _ _ _ _ =>
  -- stores
  obtain ⟨r2,hT2⟩ := locStore_init hS0 rfl rfl r1
  cases hS0 with | store _ _ _ =>
  obtain ⟨r3,hT3⟩ := locStore_init hS1 rfl rfl r2
  cases hS1 with | store _ _ _ =>
  obtain ⟨r4,hT4⟩ := locStore_init hS2 rfl rfl r3
  cases hS2 with | store _ _ _ =>
  obtain ⟨r5,hT5⟩ := locStore_init hS3 rfl rfl r4
  cases hS3 with | store _ _ _ =>
  obtain ⟨r6,hT6⟩ := locStore_init hS4 rfl rfl r5
  cases hS4 with | store _ _ _ =>
  obtain ⟨r7,hT7⟩ := locStore_init hS5 rfl rfl r6
  cases hS5 with | store _ _ _ =>
  obtain ⟨r8,hT8⟩ := locStore_init hS6 rfl rfl r7
  cases hS6 with | store _ _ _ =>
  have hK18 := hT2.keeps.trans (hT3.keeps.trans (hT4.keeps.trans (hT5.keeps.trans
    (hT6.keeps.trans (hT7.keeps.trans hT8.keeps)))))
  have t1 : ((ctx : ℤ)+1).toNat = ctx+1 := by omega
  have t2 : ((ctx : ℤ)+2).toNat = ctx+2 := by omega
  have t3 : ((ctx : ℤ)+3).toNat = ctx+3 := by omega
  have t4 : ((ctx : ℤ)+4).toNat = ctx+4 := by omega
  have t5 : ((ctx : ℤ)+5).toNat = ctx+5 := by omega
  have t6 : ((ctx : ℤ)+6).toNat = ctx+6 := by omega
  -- the scan
  obtain ⟨r9,hT9,-⟩ := pcCall_init (R := fun _ => True)
    (vals := [(m : ℤ),(W : ℤ),((ctx+7 : ℕ) : ℤ),(ctx : ℤ)])
    (by simp [Expr.val,Op.eval,frame,Function.update_of_ne]) hInitCode
    (fun e _ => oracleNativeRegisterExpr_reads (by revert e; decide) _ _) hC (by
      intro out' t' hRun
      have hSpan := pcDenseSpan_mono hSpan1 hK18
      obtain ⟨fin,hf⟩ := locScan_initialized (A := A) Y hSuf hLoop hStepCode hPivot hSuf2 hVisit L
        (by omega) (fun hf i q => by
          obtain ⟨hle,hv⟩ := hA hf
          have hI := Nat.mul_le_mul_right W i.isLt
          rw [Nat.succ_mul] at hI
          have := q.isLt
          simp only [Expr.val,Op.eval,frame,List.map_cons,List.map_nil,Function.update_apply,t1,t2,t3,
            t4,t5,t6,List.getD_cons_zero,List.getD_cons_succ,Int.toNat_natCast,
            show (7 : ℕ) ≠ 9 by decide,show (0 : ℕ) ≠ 9 by decide,show (1 : ℕ) ≠ 9 by decide,
            show (8 : ℕ) ≠ 9 by decide,show (4 : ℕ) ≠ 9 by decide,show (5 : ℕ) ≠ 9 by decide,
            show (6 : ℕ) ≠ 9 by decide,ite_false]
          split_ifs <;> try omega
          rw [hFF _ (Or.inl (by omega))]; exact hv i q)
        (by simp [Expr.val,Op.eval,frame,Function.update_of_ne,t1,t2,t3,t4,t5,t6])
        (by simp [Expr.val,Op.eval,frame,Function.update_of_ne,t1,t2,t3,t4,t5,t6])
        (by simp [Expr.val,Op.eval,frame,Function.update_of_ne,t1,t2,t3,t4,t5,t6])
        (by simp [Expr.val,Op.eval,frame,Function.update_of_ne,t1,t2,t3,t4,t5,t6])
        (by simp [Expr.val,Op.eval,frame,Function.update_of_ne,t1,t2,t3,t4,t5,t6])
        (by simp [Expr.val,Op.eval,frame,Function.update_of_ne,t1,t2,t3,t4,t5,t6])
        (by simp [Expr.val,Op.eval,frame,Function.update_of_ne,t1,t2,t3,t4,t5,t6])
        (fun i hi => by
          have := hSpan (ctx-start+i) (by omega) (by omega)
          convert this using 1; push_cast; omega)
        (by
          rcases hMat with hM | ⟨h1,h2⟩
          · exact pcDenseSpan_mono hM (hT1.keeps.trans hK18)
          · exact pcDenseSpan_sub hSpan h1 h2)
        hRun
      exact ⟨fin,hf,trivial⟩)
  cases h0 with | set hs0 =>
  refine ⟨r9,.seq hT1 (.seq hT2 (.seq hT3 (.seq hT4 (.seq hT5 (.seq hT6 (.seq hT7 (.seq hT8
    (.seq hT9 (.set hs0 trivial))))))))),?_⟩
  exact pcDenseSpan_mono hSpan1 (hK18.trans hT9.keeps)

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a: the second-level sub-skeleton of `loc`, `band`, `fill` (formats, specs)

The
helpers live at `a1 … a4` of the address record `H2Q3K1a2Addr`, the driver at `top`. The driver
needs the helper specs.
Every helper is at most
~400 lines of Lean.

## Cost check (every input)

Write `M = mid`, `k = outer = ⌈10.107·M⌉ − M`, `L = M+k`, `S = sites = 2L`, `cnt = count`. Then:

* `k ≥ 9.107·M`, so `M ≤ L/10.107` and `2^M ≤ 2^(0.099·L) < 1.5^L`.
* `cnt ≥ 12^L` (`h2Q3KT_twelve_le`). The budget of every K1a sub-part is `c·(cnt+1)·(S+1)^4`.
* `PlanGood`, which the record carries through `StageInput`, gives `|shifts| ≤ 2^M` and
  `|regions| ≤ pairC`.

| piece | work | why it fits |
|---|---|---|
| loc: subset tables, two greedy passes, good table | `K·(L+1)^6·2^k·C(L,M) + C(L,M)·L^3 + 2^L ≤ K·(L+1)^6·4^L` | `(L+1)^2·4^L ≤ c·12^L` |
| band: catalog, sources, FWHT | `2^L·L + 850·B·4^L + 74·k·B·4^L ≤ c·L·8^L` | `B ≤ 2^L` |
| band: gate table (acceptance table, then first-accept by xor) | `B·2^M·(|shifts|+1)·(M+1) ≤ 2^L·4^M·(L+1)` | `≤ 2^(1.2L)·(L+1)` |
| band: translate and gate, `8^L` cells, `O(1)` each with translation tables | `c·8^L` | |
| fill: `12^L` words × (scan, three `GF(2)` addresses, crop) | `c·12^L·(L+1)^2·(pairC+1)` | `(S+1)^4 ≥ (L+1)^2` |

The router worry does not apply. The gate of a cell depends only on `(Q, h_side)`. Even per cell,
the cost is `8^L·2^M·poly ≤ 2^(3.1L)·poly < 12^L`. The gate table `bGate` (the proved L2
procedure `l2gOuter_imeets`) removes the factor anyway.

## What does not fit, and the fixes

* **The shift pair.** `h2Q3KOp … b …` depends on `b`, through `(i, j)`, but no record reachable
  from `[r₀, z, side, oc]` stores `b`. (The stage frame `[b, r, fr]` has it, but the
  obs/octx ABIs drop it.)
* **`n`-dependent work.** The band key `slab = q/n²`, `bandNo = pos/width` and `(q, ρ) = z ÷ runs`
  each need `Θ(log n)` divisions. The ops are `+, −, ×` only. Off the regular set, `n` is
  unbounded while `cnt` is fixed (`M = clog₄(s·p)` does not depend on `n`). So the octx clock
  `c·(cnt+1)·(S+1)^4` is too small on such inputs.
* **The K1a fix (done).** `H2Q3K1aBandSpec` now assumes the band key `[slab, bandNo, b]` at
  `oc+5` (`H2Q3K1aKeyAt`), which `top` writes. Band, loc and fill are then `n`-free.
* **The top-level fixes (for main).** The top still has to produce the key.
  * Put `b` in the tabs record (`[…, cut, b]`, ten words).
  * Add `c·(Nat.log 2 x.n+1)` to the octx and obs fuels and `(tags·cols+1)·(Nat.log 2 x.n+1)` to
    `h2Q3KFillWork`. On the regular set, `log n ≤ 12^L ≤ cnt`.

## Layout inside the octx work area `[h2q3k1aWk, oc+ColWs)` (≥ `32·(cnt+1)·(S+8)²` cells)

Each driver lays out its own helpers' regions from `w = h2q3k1aWk oc S cnt`. The helper specs
take explicit pointers, plus space and disjointness hypotheses. Every helper writes only its
stated output range.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false

noncomputable section

/-! ## Linking: four helpers and a driver -/

/-- Addresses of a second-level split: the driver `top` and helpers `a1 … a4`. -/
structure H2Q3K1a2Addr where
  top : ℕ
  a1 : ℕ
  a2 : ℕ
  a3 : ℕ
  a4 : ℕ

/-- A helper at `own A`, needing nothing. -/
abbrev H2Q3K1a2Help (own : H2Q3K1a2Addr → ℕ) (N : H2Q3K1a2Addr → Program → Prop) : Type :=
  H2Q3KSub H2Q3K1a2Addr 1 (fun A _ => own A) (fun _ _ => True) N

/-- The empty helper. -/
def h2q3k1a2Nil (own : H2Q3K1a2Addr → ℕ) : H2Q3K1a2Help own (fun _ _ => True) :=
  ⟨fun _ => [], 0, fun _ => rfl, ![0], fun _ _ _ _ _ _ => trivial⟩

/-- Four helpers and a driver, linked as one sub-part entered at the driver. The helper
addresses are computed from the entry `e`. -/
def h2q3k1a2Comp {N1 N2 N3 N4 G : H2Q3K1a2Addr → Program → Prop}
    (s1 : H2Q3K1a2Help (·.a1) N1) (s2 : H2Q3K1a2Help (·.a2) N2) (s3 : H2Q3K1a2Help (·.a3) N3)
    (s4 : H2Q3K1a2Help (·.a4) N4)
    (sT : H2Q3KSub H2Q3K1a2Addr 1 (fun A _ => A.top)
      (fun A P => N1 A P ∧ N2 A P ∧ N3 A P ∧ N4 A P) G) :
    H2Q3KSub ℕ 1 (fun e _ => e) (fun _ _ => True)
      (fun e P => ∃ B : H2Q3K1a2Addr, B.top = e ∧ G B P) :=
  let n := s1.len+s2.len+s3.len+s4.len
  let B := fun e : ℕ => (⟨e, e-(n+sT.ent 0)+s1.ent 0, e-(n+sT.ent 0)+s1.len+s2.ent 0,
    e-(n+sT.ent 0)+s1.len+s2.len+s3.ent 0, e-(n+sT.ent 0)+s1.len+s2.len+s3.len+s4.ent 0⟩ :
      H2Q3K1a2Addr)
  { lib := fun e => s1.lib (B e) ++ s2.lib (B e) ++ s3.lib (B e) ++ s4.lib (B e) ++ sT.lib (B e)
    len := n+sT.len
    hlen := fun e => by simp [n, s1.hlen, s2.hlen, s3.hlen, s4.hlen, sT.hlen]; omega
    ent := ![n+sT.ent 0]
    spec := fun e P b hown hinst _ => by
      have he : e = b+(n+sT.ent 0) := by simpa using hown 0
      have hb : e-(n+sT.ent 0) = b := by omega
      obtain ⟨h1234, h5⟩ := h2Q3K_installed_append hinst
      obtain ⟨h123, h4⟩ := h2Q3K_installed_append h1234
      obtain ⟨h12, h3⟩ := h2Q3K_installed_append h123
      obtain ⟨h1, h2⟩ := h2Q3K_installed_append h12
      simp only [List.length_append, s1.hlen, s2.hlen, s3.hlen, s4.hlen] at h2 h3 h4 h5
      have g1 := s1.spec (B e) P b (fun i => by fin_cases i; simp [B, hb]) h1 trivial
      have g2 := s2.spec (B e) P (b+s1.len) (fun i => by fin_cases i; simp [B, hb]) h2 trivial
      have g3 := s3.spec (B e) P (b+(s1.len+s2.len))
        (fun i => by fin_cases i; simp [B, hb]; omega) h3 trivial
      have g4 := s4.spec (B e) P (b+(s1.len+s2.len+s3.len))
        (fun i => by fin_cases i; simp [B, hb]; omega) h4 trivial
      have gT := sT.spec (B e) P (b+(s1.len+s2.len+s3.len+s4.len))
        (fun i => by fin_cases i; simp [B, he, n]; omega) h5 ⟨g1, g2, g3, g4⟩
      exact ⟨B e, rfl, gT⟩ }

/-- A linked split as a K1a sub-part at `sel A`. -/
def h2q3k1a2Sub {Gn : ℕ → Program → Prop} {Give : H2Q3K1aAddr → Program → Prop}
    (sel : H2Q3K1aAddr → ℕ) (S : H2Q3KSub ℕ 1 (fun e _ => e) (fun _ _ => True) Gn)
    (h : ∀ A P, Gn (sel A) P → Give A P) :
    H2Q3KSub H2Q3K1aAddr 1 (fun A _ => sel A) (fun _ _ => True) Give :=
  { lib := fun A => S.lib (sel A)
    len := S.len
    hlen := fun A => S.hlen _
    ent := S.ent
    spec := fun A P b hown hinst _ => h A P (S.spec (sel A) P b hown hinst trivial) }

/-! ## Shared formats -/

/-- The common hypotheses of a context helper: `H2Q3K1aPre` without the depth (helpers are
called one level down). -/
def H2Q3K1a2Pre (Q : H2MDictReq) (ps : PlanStage) (lim : Limits) {x : OracleInst} [NeZero x.p]
    {hp : 0 < x.p} (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem₀ mem : ℕ → ℤ) (live₀ live : Set ℤ)
    (o : H2Q3KObj x hp) (oc : ℕ) : Prop :=
  o.Rec Q ps lim hn source plan b hb mem₀ live₀ ∧ Std lim ∧ o.fr₀ ≤ oc ∧
  oc+h2Q3KColWs o.D ≤ lim.space ∧ ((h2Q3KW x : ℕ) : ℤ) ≤ lim.word ∧
  (∀ y < oc, mem y = mem₀ y) ∧ live₀ ⊆ live

/-- `H2Q3K1aPre` gives `H2Q3K1a2Pre` and the depth. -/
theorem h2q3k1a2_pre {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {d : ℕ} {x : OracleInst}
    [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem₀ mem : ℕ → ℤ} {live₀ live : Set ℤ}
    {o : H2Q3KObj x hp} {oc : ℕ}
    (h : H2Q3K1aPre Q ps lim d hn source plan b hb mem₀ mem live₀ live o oc) :
    H2Q3K1a2Pre Q ps lim hn source plan b hb mem₀ mem live₀ live o oc ∧ d+20 ≤ lim.depth :=
  ⟨⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩,
    h.2.2.1⟩

/-- An operand word at `st`: normal digits at `st+i`, opposite digits at `st+L+i`. -/
def H2Q3K1a2WordAt (mem : ℕ → ℤ) (live : Set ℤ) (L st : ℕ) (u : WalshOperandWords L) : Prop :=
  (∀ i : Fin L, mem (st+i.val) = ((u.1 i).val : ℤ) ∧ mem (st+L+i.val) = ((u.2 i).val : ℤ)) ∧
  oracleLightDenseSpan live st (2*L)

/-- Region rows at `rg`: row `r < nR` is `L+2` words, the site bits, `capN r`, `capO r`. -/
def H2Q3K1a2RowsAt (mem : ℕ → ℤ) (live : Set ℤ) (L nR rg : ℕ) (sites : ℕ → Finset (Fin L))
    (capN capO : ℕ → ℕ) : Prop :=
  (∀ r < nR, (∀ t : Fin L, mem (rg+r*(L+2)+t.val) = if t ∈ sites r then 1 else 0) ∧
    mem (rg+r*(L+2)+L) = (capN r : ℤ) ∧ mem (rg+r*(L+2)+L+1) = (capO r : ℤ)) ∧
  oracleLightDenseSpan live rg (nR*(L+2))

/-- The locator matrices at `lc` (the first two conjuncts of `H2Q3K1aLocAt`), live. -/
def H2Q3K1a2GammaAt (mem : ℕ → ℤ) (live : Set ℤ) (M k lc : ℕ) : Prop :=
  (∀ (i : Fin M) (j : Fin (M+k)), mem (lc+i.val*(M+k)+j.val) =
    (((APSP.PriceCertificate.deterministicBinaryLocatorMatrices M k Finset.univ).1 i j).val : ℤ)) ∧
  (∀ (i : Fin k) (j : Fin (M+k)), mem (lc+(M+i.val)*(M+k)+j.val) =
    (((APSP.PriceCertificate.deterministicBinaryLocatorMatrices M k Finset.univ).2 i j).val : ℤ)) ∧
  oracleLightDenseSpan live lc ((M+k)*(M+k))

/-! ## Fill (K1a-c): scan, addr, crop, prep, top -/

/-- The normal bits of the private block: `normal (e (inr j)) = 1` (`walshGlobalRead`), as a
number, or `0` if the private set is not an `M`-set. -/
def h2q3k1a2NBits {M k : ℕ} (N : Fin (M+k) → Fin 4) : ℕ :=
  if hc : (alignedNormalPrivate N).card = M then
    h2q3k1aBits (fun j : Fin k =>
      decide (N (binaryLocatorIndex M k ⟨alignedNormalPrivate N, hc⟩ (.inr j)) = 1))
  else 0

/-- The five scan words of a word: `[|private|, mask private, |rare N|, |rare O|, nbits]`. -/
def h2q3k1a2Scan {M k : ℕ} (u : WalshOperandWords (M+k)) : List ℤ :=
  [((alignedNormalPrivate u.1).card : ℤ), (h2q3k1aMask (alignedNormalPrivate u.1) : ℤ),
    ((alignedNormalRare u.1).card : ℤ), ((alignedOppositeRare u.2).card : ℤ),
    (h2q3k1a2NBits u.1 : ℤ)]

/-- (F-1, `a1`) `scan(M, k, st, pw, out)`: the scan words of the word at `st` into `out…out+4`.
`pw` holds `powList 2 (L+1)`. -/
def H2Q3K1a2ScanSpec (c : ℕ) (A : H2Q3K1a2Addr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d M k st pw out : ℕ) (u : WalshOperandWords (M+k)) (mem : ℕ → ℤ)
    (live : Set ℤ),
    Std lim → d+4 ≤ lim.depth → ((2^(M+k+1) : ℕ) : ℤ) ≤ lim.word →
    H2Q3K1a2WordAt mem live (M+k) st u → Seg mem pw (powList 2 (M+k+1)) →
    oracleLightDenseSpan live pw (M+k+1) →
    st+2*(M+k) ≤ lim.space → pw+(M+k+1) ≤ lim.space → out+5 ≤ lim.space →
    (out+5 ≤ st ∨ st+2*(M+k) ≤ out) → (out+5 ≤ pw ∨ pw+(M+k+1) ≤ out) →
    IMeets lim P A.a1 d [(M : ℤ),(k : ℤ),(st : ℤ),(pw : ℤ),(out : ℤ)] mem live (c*(M+k+1))
      (fun _ μ' r' => (∀ y, Outside out 5 y → μ' y = mem y) ∧ live ⊆ r' ∧
        Seg μ' out (h2q3k1a2Scan u) ∧ oracleLightDenseSpan r' out 5)

/-- (F-2, `a2`) `addr(mat, dd, L, st, letter, pw)`, read only: the `GF(2)` address
`walshRawAddress Mx w letter` as a number (`Γ·[N=3]`, `Γ·[O=2]`, `Ξ·[O=1]`). -/
def H2Q3K1a2AddrSpec (c : ℕ) (A : H2Q3K1a2Addr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d M k dd l mat st pw : ℕ) (Mx : Matrix (Fin dd) (Fin (M+k)) (ZMod 2))
    (w : Fin (M+k) → Fin l) (letter : Fin l) (mem : ℕ → ℤ) (live : Set ℤ),
    Std lim → d+4 ≤ lim.depth → ((2^(dd+1)*(M+k+1) : ℕ) : ℤ) ≤ lim.word →
    (∀ (i : Fin dd) (j : Fin (M+k)), mem (mat+i.val*(M+k)+j.val) = ((Mx i j).val : ℤ)) →
    oracleLightDenseSpan live mat (dd*(M+k)) →
    (∀ j : Fin (M+k), mem (st+j.val) = ((w j).val : ℤ)) → oracleLightDenseSpan live st (M+k) →
    Seg mem pw (powList 2 (dd+1)) → oracleLightDenseSpan live pw (dd+1) →
    mat+dd*(M+k) ≤ lim.space → st+(M+k) ≤ lim.space → pw+(dd+1) ≤ lim.space →
    IMeets lim P A.a2 d [(mat : ℤ),(dd : ℤ),((M+k : ℕ) : ℤ),(st : ℤ),((letter.val : ℕ) : ℤ),(pw : ℤ)]
      mem live (c*((dd+1)*(M+k+1)))
      (fun ret μ' r' => ret = (h2q3k1aBits (walshRawAddress Mx w letter) : ℤ) ∧ μ' = mem ∧
        r' = live)

/-- The regional crop test of `walshRegionalCrop` with `nR` regions. -/
def h2q3k1a2CropOk {L : ℕ} (nR : ℕ) (sites : ℕ → Finset (Fin L)) (capN capO : ℕ → ℕ)
    (u : WalshOperandWords L) : Bool :=
  decide (∀ r < nR, (alignedNormalRare u.1 ∩ sites r).card ≤ capN r ∧
    (alignedOppositeRare u.2 ∩ sites r).card ≤ capO r)

/-- (F-3, `a3`) `crop(rg, nR, L, st)`, read only: `1` iff the word at `st` passes every row. -/
def H2Q3K1a2CropSpec (c : ℕ) (A : H2Q3K1a2Addr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d L nR rg st : ℕ) (sites : ℕ → Finset (Fin L)) (capN capO : ℕ → ℕ)
    (u : WalshOperandWords L) (mem : ℕ → ℤ) (live : Set ℤ),
    Std lim → d+4 ≤ lim.depth → ((L+2 : ℕ) : ℤ) ≤ lim.word →
    H2Q3K1a2RowsAt mem live L nR rg sites capN capO → H2Q3K1a2WordAt mem live L st u →
    rg+nR*(L+2) ≤ lim.space → st+2*L ≤ lim.space →
    IMeets lim P A.a3 d [(rg : ℤ),(nR : ℤ),(L : ℤ),(st : ℤ)] mem live (c*((nR+1)*(L+1)))
      (fun ret μ' r' => ret = (if h2q3k1a2CropOk nR sites capN capO u then 1 else 0) ∧
        μ' = mem ∧ r' = live)

/-- The fill context length. -/
def h2q3k1a2FLen (L pairC : ℕ) : ℕ := 5+(L+1)+pairC*(L+2)

/-- The fill context at `pr`: `[M, k, nR, rg, pw]`, `powList 2 (L+1)` at `pw = pr+5`, and the region
rows of side `right` at `rg = pw+L+1` (normal caps `capR` on the right, as `walshRegionalCrop` in
`h2q3k1a_op_eq`). -/
def H2Q3K1a2FCtxAt {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (plan : Plan x hp) (right : Bool)
    (mem : ℕ → ℤ) (live : Set ℤ) (pr : ℕ) : Prop :=
  ∃ nR : ℕ, Seg mem pr [(mid x hp : ℤ),(outer x hp : ℤ),(nR : ℤ),
      ((pr+5+(mid x hp+outer x hp+1) : ℕ) : ℤ),((pr+5 : ℕ) : ℤ)] ∧
    oracleLightDenseSpan live pr 5 ∧
    Seg mem (pr+5) (powList 2 (mid x hp+outer x hp+1)) ∧
    oracleLightDenseSpan live (pr+5) (mid x hp+outer x hp+1) ∧
    plan.regions = Finset.range nR ∧
    H2Q3K1a2RowsAt mem live (mid x hp+outer x hp) nR (pr+5+(mid x hp+outer x hp+1)) plan.sites
      (if right then plan.capR else plan.capL) (if right then plan.capL else plan.capR)

/-- (F-4, `a4`) `prep(r₀, side, pr)`: the fill context, from `mid` at `r₀+7` and the plan reached
through `r₀ → rw → r₁ → ctx → freeBase` (`PlanStored`; `nR ≤ pairC` by `PlanGood`). -/
def H2Q3K1a2FPrepSpec (Q : H2MDictReq) (ps : PlanStage) (c : ℕ) (A : H2Q3K1a2Addr) (P : Program) :
    Prop :=
  ∀ (lim : Limits) (d : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (mem₀ mem : ℕ → ℤ) (live₀ live : Set ℤ) (o : H2Q3KObj x hp) (oc pr : ℕ) (right : Bool),
    H2Q3K1a2Pre Q ps lim hn source plan b hb mem₀ mem live₀ live o oc → d+8 ≤ lim.depth →
    h2q3k1aWk oc (h2QSites x hp) o.D.count ≤ pr →
    pr+h2q3k1a2FLen (mid x hp+outer x hp) ps.pairC ≤ oc+h2Q3KColWs o.D →
    IMeets lim P A.a4 d [(o.r₀ : ℤ),(if right then 1 else 0),(pr : ℤ)] mem live
      (c*(h2QSites x hp+1)^2)
      (fun _ μ' r' => (∀ y, Outside pr (h2q3k1a2FLen (mid x hp+outer x hp) ps.pairC) y →
          μ' y = mem y) ∧ live ⊆ r' ∧ H2Q3K1a2FCtxAt plan right μ' r' pr)

/-- (F-top) The fill driver meets `H2Q3K1aFillSpec` at `top`. -/
def H2Q3K1a2FillGive (Q : H2MDictReq) (ps : PlanStage) (c : ℕ) (B : H2Q3K1a2Addr) (P : Program) :
    Prop :=
  ∀ A : H2Q3K1aAddr, A.fill = B.top → H2Q3K1aFillSpec Q ps c A P

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, second level: the band and locator helper specs

The
cost table and layout notes are in that module doc.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false

noncomputable section

/-! ## Band (K1a-b): cat, src, fwht, gate, top -/

/-- The good masks in increasing order (`l2wSorted` for general `M, k`). -/
def h2q3k1a2Sorted (M k : ℕ) : List ℕ :=
  ((selectorPhysicalGoodCatalog M k).map selectorPhysicalGoodMask).sort

/-- The catalog length: `[B]`, `2^L` sorted-mask slots, the `2^L` rank table. -/
def h2q3k1a2CatLen (L : ℕ) : ℕ := 1+2*2^L

/-- The catalog at `out`: `B`, the sorted masks at `out+1`, and the rank table at
`out+1+2^L` (`rank` of a good mask, `-1` otherwise). -/
def H2Q3K1a2CatAt (mem : ℕ → ℤ) (live : Set ℤ) (M k out : ℕ) : Prop :=
  mem out = ((h2q3k1a2Sorted M k).length : ℤ) ∧
  (∀ ρ < (h2q3k1a2Sorted M k).length,
    mem (out+1+ρ) = (((h2q3k1a2Sorted M k)[ρ]?).getD 0 : ℤ)) ∧
  (∀ m < 2^(M+k), mem (out+1+2^(M+k)+m) =
    if m ∈ h2q3k1a2Sorted M k then ((h2q3k1a2Sorted M k).idxOf m : ℤ) else -1) ∧
  oracleLightDenseSpan live out (h2q3k1a2CatLen (M+k))

/-- (B-1, `a1`) `cat(M, k, g, pw, out)`: the catalog from the good table at `g` (defined on
`M`-sets only, so the scan tests the popcount). -/
def H2Q3K1a2CatSpec (c : ℕ) (A : H2Q3K1a2Addr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d M k g pw out : ℕ) (mem : ℕ → ℤ) (live : Set ℤ),
    Std lim → d+4 ≤ lim.depth → ((2^(M+k+1) : ℕ) : ℤ) ≤ lim.word →
    (∀ Q : WalshBandBlock M k, mem (g+h2q3k1aMask Q.1) =
      if Q ∈ selectorPhysicalGoodCatalog M k then 1 else 0) →
    oracleLightDenseSpan live g (2^(M+k)) → Seg mem pw (powList 2 (M+k+1)) →
    oracleLightDenseSpan live pw (M+k+1) →
    g+2^(M+k) ≤ out → pw+(M+k+1) ≤ out → out+h2q3k1a2CatLen (M+k) ≤ lim.space →
    IMeets lim P A.a1 d [(M : ℤ),(k : ℤ),(g : ℤ),(pw : ℤ),(out : ℤ)] mem live
      (c*((M+k+1)*2^(M+k)))
      (fun _ μ' r' => (∀ y, Outside out (h2q3k1a2CatLen (M+k)) y → μ' y = mem y) ∧ live ⊆ r' ∧
        H2Q3K1a2CatAt μ' r' M k out)

/-- The rank-ordered band index (`l2wbvBandIdx`): rank, normal bits, axis `a`, the middle pair. -/
def h2q3k1a2RIdx {M k : ℕ} (ρ : ℕ) (nb a : Fin k → Bool) (h : (Fin M → Bool) × (Fin M → Bool)) :
    ℕ :=
  ((ρ*2^k+h2q3k1aBits nb)*2^k+h2q3k1aBits a)*4^M+(h2q3k1aBits h.1+2^M*h2q3k1aBits h.2)

/-- A rank-ordered band table at `g`: the row of rank `ρ` holds `v Q` for the good block `Q` of
rank `ρ`; all `B·4^L` cells are bounded by `bd` and live. -/
def H2Q3K1a2RTabAt (mem : ℕ → ℤ) (live : Set ℤ) (M k B : ℕ) (v : WalshBandTransform ℤ M k)
    (bd g : ℕ) : Prop :=
  (∀ Q ∈ selectorPhysicalGoodCatalog M k, ∀ ρ,
    (h2q3k1a2Sorted M k)[ρ]? = some (h2q3k1aMask Q.1) →
    ∀ nb a h, mem (g+h2q3k1a2RIdx ρ nb a h) = v Q nb a h) ∧
  (∀ t < B*4^(M+k), |mem (g+t)| ≤ (bd : ℤ)) ∧ oracleLightDenseSpan live g (B*4^(M+k))

/-- The physical band of slab `slab` and band number `bandNo` (`l2bkBand`). -/
def h2q3k1a2Phys {x : OracleInst} [NeZero x.p] (hp : 0 < x.p) (source : ℕ → ℤ)
    (slab bandNo : ℕ) (right : Bool) : WalshBandTransform ℤ (mid x hp) (outer x hp) :=
  let layout := oracleUnitPackedLayout x (slab*(x.n*x.n)) hp
  let good := selectorPhysicalGoodCatalog layout.middleBits (outer x hp)
  layout.physicalWalshBand right source good (selectorPhysicalSortedSuffixRank good) bandNo

/-- The source scratch beyond the table (the clobber of `l2wbv_src_run`). -/
def h2q3k1a2SrcLen (M k B : ℕ) : ℕ := 3+2*(B*4^(M+k))+8*4^M+64

/-- (B-2, `a2`) `src(r₀, side, slab, bandNo, B, g)`: the 0/1 source table by rank at `g+3`. The
residues come from `red` (rows `bc`, `ac` at `red+n²`), and `n, s, p` from the pass context.
The key is that of a request `z` (out-of-range band numbers are not needed). -/
def H2Q3K1a2SrcSpec (Q : H2MDictReq) (ps : PlanStage) (c : ℕ) (A : H2Q3K1a2Addr) (P : Program) :
    Prop :=
  ∀ (lim : Limits) (d : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (mem₀ mem : ℕ → ℤ) (live₀ live : Set ℤ) (o : H2Q3KObj x hp) (oc : ℕ) (right : Bool)
    (z : Fin (h2QReqs x hp)) (slab bandNo g : ℕ),
    H2Q3K1a2Pre Q ps lim hn source plan b hb mem₀ mem live₀ live o oc → d+8 ≤ lim.depth →
    slab = h2q3k1aSlab z → bandNo = h2q3k1aBandNo hn source z right →
    h2q3k1aWk oc (h2QSites x hp) o.D.count ≤ g →
    g+h2q3k1a2SrcLen (mid x hp) (outer x hp) (h2q3k1a2Sorted (mid x hp) (outer x hp)).length ≤
      oc+h2Q3KColWs o.D →
    IMeets lim P A.a2 d [(o.r₀ : ℤ),(if right then 1 else 0),(slab : ℤ),(bandNo : ℤ),
        ((h2q3k1a2Sorted (mid x hp) (outer x hp)).length : ℤ),(g : ℤ)] mem live
      (c*((o.D.count+1)*(h2QSites x hp+1)^4))
      (fun _ μ' r' => (∀ y, Outside g (h2q3k1a2SrcLen (mid x hp) (outer x hp)
          (h2q3k1a2Sorted (mid x hp) (outer x hp)).length) y → μ' y = mem y) ∧ live ⊆ r' ∧
        H2Q3K1a2RTabAt μ' r' (mid x hp) (outer x hp) (h2q3k1a2Sorted (mid x hp) (outer x hp)).length
          (h2q3k1a2Phys hp source slab bandNo right) 1 (g+3))

/-- (B-3, `a3`) `fwht(M, k, B, g)`, in place over the `a` axis (stride `4^M`, `k` stages). -/
def H2Q3K1a2FwhtSpec (c : ℕ) (A : H2Q3K1a2Addr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d M k B g : ℕ) (v : WalshBandTransform ℤ M k) (mem : ℕ → ℤ) (live : Set ℤ),
    Std lim → d+4 ≤ lim.depth → ((2^k*(B*4^(M+k)+1) : ℕ) : ℤ) ≤ lim.word →
    B = (h2q3k1a2Sorted M k).length → H2Q3K1a2RTabAt mem live M k B v 1 g →
    g+B*4^(M+k) ≤ lim.space →
    IMeets lim P A.a3 d [(M : ℤ),(k : ℤ),(B : ℤ),(g : ℤ)] mem live (c*((k+1)*(B*4^(M+k)+1)))
      (fun _ μ' r' => (∀ y, Outside g (B*4^(M+k)) y → μ' y = mem y) ∧ live ⊆ r' ∧
        H2Q3K1a2RTabAt μ' r' M k B (walshTransformBand v) (2^k) g)

/-- The source-local first-accept gate of `walshRegionalSourceGatedBand` at shift index `ti`. -/
def h2q3k1a2Gate {M k : ℕ} (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (regions : Finset ℕ)
    (sites : ℕ → Finset (Fin (M+k))) (cap : ℕ → ℕ) (shifts : List (Fin M → ZMod 2)) (ti : ℕ)
    (Q : WalshBandBlock M k) (h : Fin M → Bool) : Bool :=
  decide (routeTranslation shifts
    (fun q s => walshRegionalTranslationGood Γ Q regions sites cap (walshVectorEquiv M q) s)
    ((walshMiddleShift (shifts.getD ti 0)).symm h) = some ti)

/-- The gate region: the table (`B·2^M ≤ B·2^L`) and the scratch of `l2gOuter_imeets`. -/
def h2q3k1a2GateLen (L B pairC : ℕ) : ℕ := B*2^L+2^L+(pairC+8)*(L+2)+64

/-- (B-4, `a4`) `gate(r₀, side, ti, lc, sc, out)`: the gate table by rank at `out` (`ρ·2^M + bits h`),
for side `right` (shifts, caps of that side), from `Γ.1` at `lc` and the sorted masks at `sc`, whose count `B` sits just below them at
`sc-1` (the catalog's layout: count at `out`, masks from `out+1`). -/
def H2Q3K1a2GateSpec (Q : H2MDictReq) (ps : PlanStage) (c : ℕ) (A : H2Q3K1a2Addr) (P : Program) :
    Prop :=
  ∀ (lim : Limits) (d : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (mem₀ mem : ℕ → ℤ) (live₀ live : Set ℤ) (o : H2Q3KObj x hp) (oc : ℕ) (right : Bool)
    (ti sc out : ℕ),
    H2Q3K1a2Pre Q ps lim hn source plan b hb mem₀ mem live₀ live o oc → d+8 ≤ lim.depth →
    H2Q3K1a2GammaAt mem live (mid x hp) (outer x hp) (h2q3k1aLc oc (h2QSites x hp)) →
    (∀ ρ < (h2q3k1a2Sorted (mid x hp) (outer x hp)).length,
      mem (sc+ρ) = (((h2q3k1a2Sorted (mid x hp) (outer x hp))[ρ]?).getD 0 : ℤ)) →
    oracleLightDenseSpan live sc (h2q3k1a2Sorted (mid x hp) (outer x hp)).length →
    1 ≤ sc → sc+(h2q3k1a2Sorted (mid x hp) (outer x hp)).length ≤ lim.space → mem (sc-1) = ((h2q3k1a2Sorted (mid x hp) (outer x hp)).length : ℤ) →
    ((sc-1 : ℕ) : ℤ) ∈ live →
    ti < (if right then plan.shiftsR else plan.shiftsL).length →
    h2q3k1aWk oc (h2QSites x hp) o.D.count ≤ out →
    out+h2q3k1a2GateLen (mid x hp+outer x hp) (h2q3k1a2Sorted (mid x hp) (outer x hp)).length
      ps.pairC ≤ oc+h2Q3KColWs o.D →
    (sc+(h2q3k1a2Sorted (mid x hp) (outer x hp)).length ≤ out ∨
      out+h2q3k1a2GateLen (mid x hp+outer x hp) (h2q3k1a2Sorted (mid x hp) (outer x hp)).length
        ps.pairC ≤ sc) →
    IMeets lim P A.a4 d [(o.r₀ : ℤ),(if right then 1 else 0),(ti : ℤ),
        (h2q3k1aLc oc (h2QSites x hp) : ℤ),(sc : ℤ),(out : ℤ)] mem live
      (c*((o.D.count+1)*(h2QSites x hp+1)^4))
      (fun _ μ' r' => (∀ y, Outside out (h2q3k1a2GateLen (mid x hp+outer x hp)
          (h2q3k1a2Sorted (mid x hp) (outer x hp)).length ps.pairC) y → μ' y = mem y) ∧
        live ⊆ r' ∧
        (∀ Q ∈ selectorPhysicalGoodCatalog (mid x hp) (outer x hp), ∀ ρ,
          (h2q3k1a2Sorted (mid x hp) (outer x hp))[ρ]? = some (h2q3k1aMask Q.1) →
          ∀ h : Fin (mid x hp) → Bool,
            μ' (out+ρ*2^mid x hp+h2q3k1aBits h) =
              if h2q3k1a2Gate (APSP.PriceCertificate.deterministicBinaryLocatorMatrices (mid x hp)
                  (outer x hp) Finset.univ).1 plan.regions plan.sites
                  (if right then plan.capR else plan.capL)
                  (if right then plan.shiftsR else plan.shiftsL) ti Q h
              then 1 else 0) ∧
        oracleLightDenseSpan r' out ((h2q3k1a2Sorted (mid x hp) (outer x hp)).length*2^mid x hp))

/-- (B-top) The band driver meets `H2Q3K1aBandSpec` at `top`. -/
def H2Q3K1a2BandGive (Q : H2MDictReq) (ps : PlanStage) (c : ℕ) (B : H2Q3K1a2Addr) (P : Program) :
    Prop :=
  ∀ A : H2Q3K1aAddr, A.band = B.top → H2Q3K1aBandSpec Q ps c A P

/-! ## Loc (K1a-a): tab, pass, good, top -/

/-- (L-1, `a1`) The legacy subset-table / survivor-flag procedure `locMainBody` (library
`locProcs`), ABI `[m, W, start, len, tab, mat, act, ctx, flag]`: `locMain_meets` and
`locMain_initialized` in `IMeets` form. -/
def H2Q3K1a2LTabSpec (c : ℕ) (A : H2Q3K1a2Addr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d m W start len tab act mat ctx : ℕ) (flag : Bool)
    (Am : Matrix (Fin m) (Fin W) (ZMod 2)) (μ : ℕ → ℤ) (live : Set ℤ)
    (Y : LocLay lim m W tab act mat ctx),
    d+8 < lim.depth → start ≤ tab → ctx+7+m+m*m+m ≤ start+len → start+len ≤ lim.space →
    (flag = true → mat+m*W ≤ start ∧
      ∀ (i : Fin m) (q : Fin W), μ (mat+i.val*W+q.val) = ((Am i q).val : ℤ)) →
    (oracleLightDenseSpan live mat ((m*W : ℕ) : ℤ) ∨ (start ≤ mat ∧ mat+m*W ≤ start+len)) →
    IMeets lim P A.a1 d (locMainVals m W start len tab mat act ctx flag) μ live
      (c*locMainTime m W len)
      (fun _ μ' r' => (∀ i < W.choose m, ∀ q < W, μ' (tab+i*W+q) = locRow Y.mW i q) ∧
        (∀ i < W.choose m, μ' (act+i) = locActAt flag Am Y.mW i) ∧ (∀ z < start, μ' z = μ z) ∧
        live ⊆ r' ∧ oracleLightDenseSpan r' start len)

/-- (L-2, `a2`) The generic greedy pass (`LpMainSpec`, library `locPassLib`). -/
def H2Q3K1a2LPassSpec (c : ℕ) (A : H2Q3K1a2Addr) (P : Program) : Prop :=
  ∀ (lim : Limits) (dep d W F tab act dst scr : ℕ) (useAct comp : Bool)
    (S : Fin F → Finset (Fin W)) (Af : Fin F → Bool) (mem : ℕ → ℤ) (live : Set ℤ),
    dep+11 < lim.depth → (lim.space : ℤ) ≤ lim.word →
    ((2^(W+1)*((W+1)^3*(F+1)) : ℕ) : ℤ) ≤ lim.word →
    scr+lpScratchLen d W ≤ lim.space →
    d ≤ W → dst+d*W ≤ tab → tab+W*F ≤ act → act+F ≤ scr →
    TabHolds mem tab S → oracleLightDenseSpan live tab (W*F) →
    (useAct = true → (∀ i : Fin F, mem (act+i.val) = if Af i then 1 else 0) ∧
      oracleLightDenseSpan live act F) →
    (useAct = false → ∀ i, Af i = true) →
    IMeets lim P A.a2 dep [(d : ℤ), W, F, tab, act, (useAct.toNat : ℤ), (comp.toNat : ℤ), dst, scr]
      mem live (c*((W+1)^6*(2^d*(F+1)))) fun _ μ' live' =>
        (∀ (i : Fin d) (q : Fin W), μ' (dst+i.val*W+q.val) =
          (((locPassMatrix d W F (locPassSubsets S comp) Af) i q).val : ℤ)) ∧
        oracleLightDenseSpan live' dst (d*W) ∧
        ∀ z, (z < dst ∨ (dst+d*W ≤ z ∧ z < scr)) → μ' z = mem z

/-- The scratch of `good`. -/
def h2q3k1a2GoodScr (L : ℕ) : ℕ := 16*(L+8)^2*(2^L+1)

/-- (L-3, `a3`) `good(M, k, lc, scr)`: the good table at `lc+L·L` from `Γ, Ξ` at `lc` (the catalog
scan `pcCatalogMain_meets` and a scatter of its masks into a zeroed `2^L` table). -/
def H2Q3K1a2LGoodSpec (c : ℕ) (A : H2Q3K1a2Addr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d M k lc scr : ℕ) (mem : ℕ → ℤ) (live : Set ℤ),
    Std lim → d+14 ≤ lim.depth → ((2^(4*(M+k)+4) : ℕ) : ℤ) ≤ lim.word →
    H2Q3K1a2GammaAt mem live M k lc → lc+(M+k)*(M+k)+2^(M+k) ≤ scr →
    scr+h2q3k1a2GoodScr (M+k) ≤ lim.space →
    IMeets lim P A.a3 d [(M : ℤ),(k : ℤ),(lc : ℤ),(scr : ℤ)] mem live (c*((M+k+1)^6*4^(M+k)))
      (fun _ μ' r' => (∀ y, y < lc+(M+k)*(M+k) → μ' y = mem y) ∧
        (∀ y, lc+(M+k)*(M+k)+2^(M+k) ≤ y → y < scr → μ' y = mem y) ∧
        (∀ y, scr+h2q3k1a2GoodScr (M+k) ≤ y → μ' y = mem y) ∧ live ⊆ r' ∧
        H2Q3K1aLocAt μ' r' M k lc)

/-- (L-top) The locator driver meets `H2Q3K1aLocSpec` at `top`. -/
def H2Q3K1a2LocGive (Q : H2MDictReq) (ps : PlanStage) (c : ℕ) (B : H2Q3K1a2Addr) (P : Program) :
    Prop :=
  ∀ A : H2Q3K1aAddr, A.loc = B.top → H2Q3K1aLocSpec Q ps c A P

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
|---|---|---|
| `h2Q3K_iexec_restrict` | S | induction on `OracleNativeInitializedExec`. A store is `Addr`-checked under the small limits, so it is below `top`. `Expr.Safe`/`Cond.Safe` only grow with the space. |
| `h2Q3KT_count` | M | template `h2q3m2_rank_formula`. Use `h2q3m2_maskCode_val`/`h2q3m2_ordered_eq`: the mask codes and block sizes agree under the order isomorphism `e`. |
| `h2Q3KT_offsets` | S | from the block sizes agreeing code by code (same proof as `h2Q3KT_count`) |
| `h2Q3KT_leaf` | M | the rank formula on both sides: the rank of `β` over `D.I` is the rank of `β ∘ e.symm` |
| `h2Q3KT_links` | M | from `h2Q3KT_leaf`, the lookup (rank) transport, and `schedule[k] = e (scheduleI[k])` (`StrictMono e`) |

The corollary `h2Q3K_imeets_restrict` is proved here.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem h2q3kl_safe {l l' : Limits} (hw : l'.word = l.word) (hs : l'.space ≤ l.space)
    (σ : State) : ∀ e : Expr, e.Safe l' σ → e.Safe l σ := by
  intro e
  induction e with
  | const c => simp [Expr.Safe, hw]
  | var v => simp [Expr.Safe]
  | load a ih =>
    simp only [Expr.Safe, Limits.Addr]
    rintro ⟨h1, h2, h3⟩
    exact ⟨ih h1, h2, lt_of_lt_of_le h3 (by exact_mod_cast hs)⟩
  | op o a b iha ihb =>
    simp only [Expr.Safe]
    rintro ⟨h1, h2, h3⟩
    exact ⟨iha h1, ihb h2, by rw [← hw]; exact h3⟩

theorem h2q3kl_csafe {l l' : Limits} (hw : l'.word = l.word) (hs : l'.space ≤ l.space)
    (σ : State) : ∀ c : Cond, c.Safe l' σ → c.Safe l σ := by
  intro c
  cases c <;> (rintro ⟨h1, h2⟩; exact ⟨h2q3kl_safe hw hs σ _ h1, h2q3kl_safe hw hs σ _ h2⟩)

/-- (tool, S) **Restricted limits.** A run under `⟨lim.word, top, lim.depth⟩` is a run under
`lim` (`top ≤ lim.space`) and leaves every cell at or above `top` unchanged. -/
theorem h2Q3K_iexec_restrict {lim : Limits} {top : ℕ} (htop : top ≤ lim.space) {P : Program}
    {d t : ℕ} {s : Stmt} {σ σ' : State} {r r' : Set ℤ}
    (h : OracleNativeInitializedExec (h2Q3KLim lim top) P d s σ σ' t r r') :
    OracleNativeInitializedExec lim P d s σ σ' t r r' ∧ ∀ z, top ≤ z → σ'.mem z = σ.mem z := by
  have hw : (h2Q3KLim lim top).word = lim.word := rfl
  have hs : (h2Q3KLim lim top).space ≤ lim.space := htop
  induction h with
  | skip => exact ⟨.skip, fun _ _ => rfl⟩
  | set hs' hr =>
    exact ⟨.set (h2q3kl_safe hw hs _ _ hs') hr, fun _ _ => rfl⟩
  | store ha he haddr hra hre =>
    rename_i d σ a e r
    refine ⟨.store (h2q3kl_safe hw hs _ _ ha) (h2q3kl_safe hw hs _ _ he)
      ⟨haddr.1, lt_of_lt_of_le haddr.2 (by exact_mod_cast hs)⟩ hra hre, ?_⟩
    intro z hz
    show Function.update σ.mem (a.val σ).toNat (e.val σ) z = σ.mem z
    apply Function.update_of_ne
    have h1 : (a.val σ) < top := haddr.2
    have h2 := haddr.1
    omega
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨h1, f1⟩ := ih₁
    obtain ⟨h2, f2⟩ := ih₂
    exact ⟨.seq h1 h2, fun z hz => (f2 z hz).trans (f1 z hz)⟩
  | iteTrue hsf hc hr _ ih =>
    exact ⟨.iteTrue (h2q3kl_csafe hw hs _ _ hsf) hc hr ih.1, ih.2⟩
  | iteFalse hsf hc hr _ ih =>
    exact ⟨.iteFalse (h2q3kl_csafe hw hs _ _ hsf) hc hr ih.1, ih.2⟩
  | whileFalse hsf hc hr =>
    exact ⟨.whileFalse (h2q3kl_csafe hw hs _ _ hsf) hc hr, fun _ _ => rfl⟩
  | whileTrue hsf hc hr _ _ ih₁ ih₂ =>
    exact ⟨.whileTrue (h2q3kl_csafe hw hs _ _ hsf) hc hr ih₁.1 ih₂.1,
      fun z hz => (ih₂.2 z hz).trans (ih₁.2 z hz)⟩
  | call hsf hr hp hd _ ih =>
    exact ⟨.call (fun e he => h2q3kl_safe hw hs _ _ (hsf e he)) hr hp hd ih.1, ih.2⟩

/-- `IMeets` under the restricted limits gives `IMeets` under `lim` with the upper
frame. -/
theorem h2Q3K_imeets_restrict {lim : Limits} {top : ℕ} (htop : top ≤ lim.space) {P : Program}
    {p d : ℕ} {vals : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {T : ℕ}
    {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop} (h : IMeets (h2Q3KLim lim top) P p d vals μ r T R) :
    IMeets lim P p d vals μ r T (fun ret μ' r' => R ret μ' r' ∧ ∀ z, top ≤ z → μ' z = μ z) := by
  obtain ⟨body, hb, σ', c, r', he, hc, hq⟩ := h
  obtain ⟨he', hup⟩ := h2Q3K_iexec_restrict htop he
  exact ⟨body, hb, σ', c, r', he', hc, hq, hup⟩

section Transport

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

set_option linter.unusedVariables false in
/-- (math, S) The capped count covers the raw rows: `12^L ≤ count` (`L = mid+outer`). It is
`selectorHighDictionaryRawRows_le_cappedCount` (unconditional) over the transported sites, then
`h2Q3KT_count` and `StrictMono e` from the record. Used for the F1a tables (`12^L`, `8^L`, `2^L`
cells) and the F1b clock. -/
def h2Q3KT_twelve_le.stmt {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} {o : H2Q3KObj x hp}
    (h : o.Rec Q ps lim hn source plan b hb mem live) (_ :
    12^(mid x hp+outer x hp) ≤ o.D.count) :
    Prop := True

set_option linter.unusedVariables false in
/-- (transport, M) The capped-base counts agree. -/
def h2Q3KT_count.stmt (D : H2ADict x hp) (e : D.I ≃ Fin (h2QSites x hp))
    (he : letI := D.ord; StrictMono e) (_ :
    h2Q3KTCount D e = D.count) :
    Prop := True

open Classical in
set_option linter.unusedVariables false in
/-- (transport, S) The mask-block offset tables agree (as lists; the code ranges have the same
length `2^sites+1`). -/
def h2Q3KT_offsets.stmt (D : H2ADict x hp) (e : D.I ≃ Fin (h2QSites x hp))
    (he : letI := D.ord; StrictMono e) (m : ℕ) (_ :
    (letI := D.fin; letI := D.ord;
      (alignedBlockOffsets (alignedMaskBlockSize D.sites D.cap)).toList.getD m 0) =
      (alignedBlockOffsets (alignedMaskBlockSize (h2Q3KTSites D e) D.cap)).toList.getD m 0) :
    Prop := True


set_option linter.unusedVariables false in
/-- (transport, M) The link tables agree. -/
def h2Q3KT_links.stmt (D : H2ADict x hp) (e : D.I ≃ Fin (h2QSites x hp))
    (he : letI := D.ord; StrictMono e) {mem : ℕ → ℤ} {links dst zc : ℕ}
    (h : H2Q3KTLinksAt D e mem links dst zc) (_ : H2Q3KLinksAt D mem links dst zc) :
    Prop := True

end Transport

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
| part | size | notes |
|---|---|---|
| `h2Q3K_k1a_octx` | L | two entries: `octx` and the operand reader `oper` (`H2Q3KOperOK`); see the cost risk in `H2Q3KOctxSpec` |
| `h2Q3K_k1b_dict` | L | the relocated 48-word seeded dictionary; the reader contract is a hypothesis of the spec |
| `h2Q3K_k1c_obs` | M | `octx` twice, `dict` twice, one product loop; values by `h2Q3K_obs_eq` |
| `h2Q3K_k2_links` | M | `oracleLightHighCappedZetaLinkSchedule_produces` installed |
| `h2Q3K_k3_szeta` | M | `oracleLightLCMCappedSeedZeta_meets`/`_initialized` re-proved with index parameters |
| `h2Q3K_k4_store` | S | `selectorHighZetaColumnStore_meets`/`_initialized` |
| `h2Q3K_caps` | M | math: work, cells and `h2Q3KW` are `polyBound s k pars` on every input |

The driver's proof also needs these, which its prover states and proves:
* the value bounds `h2Q3K_words`: the seeds (`|seed| ≤ B`, `5^sites·B ≤ h2Q3KW`), the operand bound
  of `H2Q3KDictSpec` (`(B+1)·16^(sites+1) ≤ h2Q3KW`), `(2n)^132 ≤ h2Q3KW`, and
  `lcmUpto(2·mid)·|obs| ≤ h2Q3KW`. These follow from `h2Q3K_guard` and the template of
  `h2Q3K_cellCap`.
* the query counts `h2Q3K_queryCounts`: the query of a request has `2·mid` private and `2·outer`
  ordinary sites. This is the shared-count lemma of `highWalshQuery`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## Native parts -/

set_option linter.unusedVariables false in
/-- (F1a, L) `octx` and the operand reader (entries `![octx, oper]`). -/
def h2Q3K_k1a_octx.stmt (Q : H2MDictReq) (ps : PlanStage) (hpc : ps.pairC ≤ planPairC) (_ : ∃ c : ℕ,
    Nonempty (H2Q3KPart 2 (fun A => ![A.octx, A.oper]) (fun _ _ => True)
      (H2Q3KOctxSpec Q ps c))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (F1b, L) One capped dictionary. -/
def h2Q3K_k1b_dict.stmt (Q : H2MDictReq) (ps : PlanStage) (_ : ∃ c : ℕ,
    Nonempty (H2Q3KPart 1 (fun A _ => A.dict) (fun _ _ => True) (H2Q3KDictSpec Q ps c))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (F1c, M) The observations of one request, from `octx` and `dict`. -/
def h2Q3K_k1c_obs.stmt (Q : H2MDictReq) (ps : PlanStage) (ca cb : ℕ) (_ : ∃ c : ℕ,
    Nonempty (H2Q3KPart 1 (fun A _ => A.obs)
      (fun A P => H2Q3KOctxSpec Q ps ca A P ∧ H2Q3KDictSpec Q ps cb A P)
      (H2Q3KObsSpec Q ps c))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (F2, M) The capped zeta link table. -/
def h2Q3K_k2_links.stmt (Q : H2MDictReq) (ps : PlanStage) (_ : ∃ c : ℕ,
    Nonempty (H2Q3KPart 1 (fun A _ => A.links) (fun _ _ => True) (H2Q3KLinksSpec Q ps c))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (F3, M) The LCM seed and the capped zeta passes, relocatable. -/
def h2Q3K_k3_szeta.stmt (_ : ∃ c : ℕ,
    Nonempty (H2Q3KPart 1 (fun A _ => A.szeta) (fun _ _ => True) (H2Q3KSzetaSpec c))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (F4, S) The column store. -/
def h2Q3K_k4_store.stmt (_ : ∃ c : ℕ,
    Nonempty (H2Q3KPart 1 (fun A _ => A.store) (fun _ _ => True) (H2Q3KStoreSpec c))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (F5, M) The driver. -/
def h2Q3K_k5_driver.stmt (Q : H2MDictReq) (ps : PlanStage) (c1 c2 c3 c4 : ℕ) (_ : ∃ c : ℕ,
    Nonempty (H2Q3KPart 1 (fun A _ => A.driver)
      (fun A P => H2Q3KObsSpec Q ps c1 A P ∧ H2Q3KLinksSpec Q ps c2 A P ∧ H2Q3KSzetaSpec c3 A P ∧
        H2Q3KStoreSpec c4 A P)
      (H2Q3KDriverSpec Q ps c))) :
    Prop := True

/-! ## Math parts -/

set_option linter.unusedVariables false in
/-- (caps, math M) **Every-input caps.** The fill work, the fill cells and the word bound
`h2Q3KW` are at most `polyBound s k pars`.

Proof sketch:
* The guard `h2Q3K_guard` (from the words record's `H2QCtxOk`) gives `(s·p)^4 ≤ n`. Then
  `mid, outer, sites = O(log n)`, so `(sites+8)^4 ≤ n^{O(1)}`.
* `count ≤ 5^sites ≤ n^{O(1)}` (`count = Σ` over masks of `4^|mask|`).
* `tags·cols ≤ 2·reqs` (`H2MDictPack`, in the words record) and `reqs ≤ n^{O(1)}`.
* `h2Q3KW = polyBound h2Q3ValK h2Q3ValK [n]` lifts by `h2Q3_polyBound_n_le`. -/
def h2Q3K_caps.stmt (Q : H2MDictReq) (ps : PlanStage) (_ : ∃ s k : ℕ,
    ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
      (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
      (o : H2Q3KObj x hp), o.Rec Q ps lim hn source plan b hb mem live →
      h2Q3KFillWork o.D ≤ polyBound s k (foldedScratchOracleTask.pars x) ∧
      h2Q3KFillCells o.D ≤ polyBound s k (foldedScratchOracleTask.pars x) ∧
      h2Q3KW x ≤ polyBound s k (foldedScratchOracleTask.pars x)) :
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
|---|---|---|---|
| `h2Q3K1a_reader` | S | the loop pattern of `h2q3k1cLoop_iends` | straight-line plus one `for` loop. Index bound `idx u < 12^L` (digits `< 4`, `< 3`). No writes outside the locals, so the frame holds on both sides of `[fr, fr+ReadWs)`. |
Split `Γ` (`singleBinaryLocatorMatrix`) from `Ξ` (survivors) if it runs long. |
Split into `src`, `fwt` and `gate` sub-parts if it is too long. |
| `h2Q3K1a_top` | M | `h2q3sDivBody`/`h2q3bDiv_imeets` (the request split `z ↦ (q, ρ)`), `powTable_meets`, the K1c composition pattern | writes `[oc+2, ρ-L]`, the reader record and the place tables, then calls `loc`, `band`, `fill`. The reader contract comes from `H2Q3K1aReaderSpec` at `top = oc+ColWs`, with the fuel raised by `IMeets.mono`. The table sizes come from `h2Q3KT_twelve_le`. |

`h2Q3K_k1a_octx_of_parts : type_of% @h2Q3K_k1a_octx` is proved here.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

set_option linter.unusedVariables false in
/-- (K1a-r, S) The fixed reader meets the reader contract. -/
def h2Q3K1a_reader.stmt (_ : ∃ cr : ℕ, ∀ (P : Program) (pOper : ℕ),
    P[pOper]? = some h2q3k1aReaderBody → H2Q3K1aReaderSpec cr pOper P) :
    Prop := True

set_option linter.unusedVariables false in
/-- (K1a-a, L) The locator sub-part. -/
def h2Q3K1a_loc.stmt (Q : H2MDictReq) (ps : PlanStage) (_ : ∃ c : ℕ,
    Nonempty (H2Q3KSub H2Q3K1aAddr 1 (fun A _ => A.loc) (fun _ _ => True)
      (H2Q3K1aLocSpec Q ps c))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (K1a-b, L) The band sub-part. -/
def h2Q3K1a_band.stmt (Q : H2MDictReq) (ps : PlanStage) (_ : ∃ c : ℕ,
    Nonempty (H2Q3KSub H2Q3K1aAddr 1 (fun A _ => A.band) (fun _ _ => True)
      (H2Q3K1aBandSpec Q ps c))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (K1a-c, M) The operand-table sub-part. -/
def h2Q3K1a_fill.stmt (Q : H2MDictReq) (ps : PlanStage) (_ : ∃ c : ℕ,
    Nonempty (H2Q3KSub H2Q3K1aAddr 1 (fun A _ => A.fill) (fun _ _ => True)
      (H2Q3K1aFillSpec Q ps c))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (K1a-t, M) The top `octx` sub-part. -/
def h2Q3K1a_top.stmt (Q : H2MDictReq) (ps : PlanStage) (hpc : ps.pairC ≤ planPairC)
    (cl cb cf cr : ℕ) (_ : ∃ c : ℕ,
    Nonempty (H2Q3KSub H2Q3K1aAddr 1 (fun A _ => A.octx)
      (fun A P => H2Q3K1aLocSpec Q ps cl A P ∧ H2Q3K1aBandSpec Q ps cb A P ∧
        H2Q3K1aFillSpec Q ps cf A P ∧ H2Q3K1aReaderSpec cr A.oper P)
      (H2Q3K1aTopSpec Q ps c))) :
    Prop := True

/-! ## Composition -/

/-- The F1a part from the sub-parts. -/
def h2q3k1aPart (Q : H2MDictReq) (ps : PlanStage) (cl cb cf cr c : ℕ)
    (sL : H2Q3KSub H2Q3K1aAddr 1 (fun A _ => A.loc) (fun _ _ => True) (H2Q3K1aLocSpec Q ps cl))
    (sB : H2Q3KSub H2Q3K1aAddr 1 (fun A _ => A.band) (fun _ _ => True) (H2Q3K1aBandSpec Q ps cb))
    (sF : H2Q3KSub H2Q3K1aAddr 1 (fun A _ => A.fill) (fun _ _ => True) (H2Q3K1aFillSpec Q ps cf))
    (sT : H2Q3KSub H2Q3K1aAddr 1 (fun A _ => A.octx)
      (fun A P => H2Q3K1aLocSpec Q ps cl A P ∧ H2Q3K1aBandSpec Q ps cb A P ∧
        H2Q3K1aFillSpec Q ps cf A P ∧ H2Q3K1aReaderSpec cr A.oper P)
      (H2Q3K1aTopSpec Q ps c))
    (hR : ∀ (P : Program) (pOper : ℕ), P[pOper]? = some h2q3k1aReaderBody →
      H2Q3K1aReaderSpec cr pOper P) :
    H2Q3KPart 2 (fun A => ![A.octx, A.oper]) (fun _ _ => True) (H2Q3KOctxSpec Q ps c) :=
  let n := sL.len+sB.len+sF.len+sT.len
  let base := fun A : H2Q3KAddr => A.oper-n
  let A1 := fun A : H2Q3KAddr => (⟨A.octx, A.oper, base A+sL.ent 0, base A+sL.len+sB.ent 0,
    base A+sL.len+sB.len+sF.ent 0⟩ : H2Q3K1aAddr)
  { lib := fun A => sL.lib (A1 A) ++ sB.lib (A1 A) ++ sF.lib (A1 A) ++ sT.lib (A1 A) ++
      [h2q3k1aReaderBody]
    len := n+1
    hlen := fun A => by simp [n, sL.hlen, sB.hlen, sF.hlen, sT.hlen]; omega
    ent := ![sL.len+sB.len+sF.len+sT.ent 0, n]
    spec := fun A P b hown hinst _ => by
      have hT : A.octx = b+(sL.len+sB.len+sF.len+sT.ent 0) := by simpa using hown 0
      have hO : A.oper = b+n := by simpa using hown 1
      have hb : base A = b := by simp only [base]; omega
      obtain ⟨h1234, h5⟩ := h2Q3K_installed_append hinst
      obtain ⟨h123, h4⟩ := h2Q3K_installed_append h1234
      obtain ⟨h12, h3⟩ := h2Q3K_installed_append h123
      obtain ⟨h1, h2⟩ := h2Q3K_installed_append h12
      simp only [List.length_append, sL.hlen, sB.hlen, sF.hlen, sT.hlen] at h2 h3 h4 h5
      have gL := sL.spec (A1 A) P b (fun i => by fin_cases i; simp [A1, hb]) h1 trivial
      have gB := sB.spec (A1 A) P (b+sL.len) (fun i => by fin_cases i; simp [A1, hb]) h2 trivial
      have gF := sF.spec (A1 A) P (b+(sL.len+sB.len))
        (fun i => by fin_cases i; simp [A1, hb]; omega) h3 trivial
      have hRd : P[A.oper]? = some h2q3k1aReaderBody := by
        rw [hO]; simpa [n, Nat.add_assoc] using h5 0 (by simp)
      have gT := sT.spec (A1 A) P (b+(sL.len+sB.len+sF.len))
        (fun i => by fin_cases i; simp [A1, hT]; omega) h4 ⟨gL, gB, gF, hR P _ hRd⟩
      exact gT A rfl rfl }


end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
|---|---|---|
| `h2Q3K1a2_fScan` | M | one `for` over `L` digits. The private card and mask come from the digit `0`/`1` tests, the rare counts from digit `3`/`2`. For `nbits`, `binaryLocatorIndex … (.inr j)` lists the complement of the private set in reverse order (`retainedIndices`), so the scan runs from `L-1` down and adds `pw[j]` for the `j`-th outer site with digit `1`. Math: `binaryLocatorIndex` (GoodLocators). |
| `h2Q3K1a2_fAddr` | S | two nested `for` loops. The row parity is reduced mod 2 by a `while ≥ 2` subtract, or by `h2q3sDivBody`. Then `ret += pw[i]·bit`. |
| `h2Q3K1a2_fCrop` | S | two nested `for` loops with counters.
`powTable_meets` writes the powers. Each region row is unpacked from `siteMask` by long division (`h2q3sDivBody`) on `pw`. `nR ≤ pairC` comes from `PlanGood`. `outer = (10107·M+999)/1000 − M` by `pcCeil`. |
Per word: scan, good-table test, three `addr` calls, one band read at `h2q3k1aCell`, the run test, `2^rareN = pw[rareN]`, then `crop`. Math: `h2q3k1a_op_eq`. |
| `h2Q3K1a2_bCat` | S | a scan `m < 2^L` with a counter. `sorted[ρ] = m` and `rank[m] = ρ` for good `m`, `-1` otherwise. The popcount test uses `pw`. Math: `Finset.sort` equals the increasing filter. |
| `h2Q3K1a2_bSrc` | L | a shim writes the fake layout `lay` for `l2wbv_src_run`: `lay+10 → stop`, with `n, s, p` at `stop, stop+5, stop+6`, read from the pass context (`ctx` = `slabArgVals ++ [stop]`). The residues come from `red+n²` (check `h2Q3Mat`: `bc = 1`, `ac = 2`). Math: `l2wbv_bandSrc_eq`, `l2wbvSrcVal_eq_leaf`, `l2bk_physicalWalshBand_congr`. |
| `h2Q3K1a2_bFwht` | S | `l2wbv_fwht_loop` with the stride, plus `frontierL2WBV_bandFwht_done`. |
| `h2Q3K1a2_bGate` | M | `l2gOuter_imeets`, `l2gTab_imeets`, `l2gGate_imeets`, `l2gTable_math`: the gate by sorted rank and the xor-shift route. The rows and caps come from `PlanStored`. |
| `h2Q3K1a2_bTop` | L | reads the key at `oc+5`. Splits `b ↦ (b / #R, b % #R)` by `h2q3sDivBody` (`O(M)`). The pointers are `cat` in the work area, `src` at `g`, then `fwht` and `gate`. Then a loop over the `8^L` cells `(m, nb, a, h)`: zero unless `rank[m] ≥ 0`. Otherwise read `g+3+RIdx(rank, nb, a, h ⊕ shifts)` (the translation `walshTranslatedBand`, xor by digit) and the gate at `rank·2^M + h_side`. Math: `walshRegionalSourceGatedBand` unfolds to mask ∘ translate ∘ transform. |
| `h2Q3K1a2_lTab` | M | relocate `locProcs`, with `locMain_meets` and `locMain_initialized`. |
| `h2Q3K1a2_lGood` | M | `pcCatalogMain_meets`, or the direct test of `selectorPhysicalGoodCatalog` per `M`-set, scattered into a zeroed `2^L` table at `lc+L·L`. |
| `h2Q3K1a2_lTop` | M | `M` comes from `r₀+7` and `k` from `pcCeil`. Layout in the work area. `lTab(flag=false)` then `lPass(d=M)` gives `Γ` at `lc`. `lTab(flag=true, mat=Γ)` then `lPass(d=k, comp, useAct)` gives `Ξ` at `lc+M·L`. Then `lGood`. Math: `pcΓ_fst_eq_pass`, `pcΓ_snd_eq_pass`. |
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false

noncomputable section

/-! ## Fill -/

set_option linter.unusedVariables false in
/-- (F-1, M) -/
def h2Q3K1a2_fScan.stmt (_ : ∃ c : ℕ, Nonempty (H2Q3K1a2Help (·.a1) (H2Q3K1a2ScanSpec c))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (F-2, S) -/
def h2Q3K1a2_fAddr.stmt (_ : ∃ c : ℕ, Nonempty (H2Q3K1a2Help (·.a2) (H2Q3K1a2AddrSpec c))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (F-3, S) -/
def h2Q3K1a2_fCrop.stmt (_ : ∃ c : ℕ, Nonempty (H2Q3K1a2Help (·.a3) (H2Q3K1a2CropSpec c))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (F-4, M) -/
def h2Q3K1a2_fPrep.stmt (Q : H2MDictReq) (ps : PlanStage) (_ : ∃ c : ℕ,
    Nonempty (H2Q3K1a2Help (·.a4) (H2Q3K1a2FPrepSpec Q ps c))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (F-top, M) -/
def h2Q3K1a2_fTop.stmt (Q : H2MDictReq) (ps : PlanStage) (c1 c2 c3 c4 : ℕ) (_ : ∃ c : ℕ,
    Nonempty (H2Q3KSub H2Q3K1a2Addr 1 (fun A _ => A.top)
      (fun A P => H2Q3K1a2ScanSpec c1 A P ∧ H2Q3K1a2AddrSpec c2 A P ∧ H2Q3K1a2CropSpec c3 A P ∧
        H2Q3K1a2FPrepSpec Q ps c4 A P)
      (H2Q3K1a2FillGive Q ps c))) :
    Prop := True

/-! ## Band -/

set_option linter.unusedVariables false in
/-- (B-1, S) -/
def h2Q3K1a2_bCat.stmt (_ : ∃ c : ℕ, Nonempty (H2Q3K1a2Help (·.a1) (H2Q3K1a2CatSpec c))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (B-2, L) -/
def h2Q3K1a2_bSrc.stmt (Q : H2MDictReq) (ps : PlanStage) (_ : ∃ c : ℕ,
    Nonempty (H2Q3K1a2Help (·.a2) (H2Q3K1a2SrcSpec Q ps c))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (B-3, S) -/
def h2Q3K1a2_bFwht.stmt (_ : ∃ c : ℕ, Nonempty (H2Q3K1a2Help (·.a3) (H2Q3K1a2FwhtSpec c))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (B-4, M) -/
def h2Q3K1a2_bGate.stmt (Q : H2MDictReq) (ps : PlanStage) (_ : ∃ c : ℕ,
    Nonempty (H2Q3K1a2Help (·.a4) (H2Q3K1a2GateSpec Q ps c))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (B-top, L) -/
def h2Q3K1a2_bTop.stmt (Q : H2MDictReq) (ps : PlanStage) (c1 c2 c3 c4 : ℕ) (_ : ∃ c : ℕ,
    Nonempty (H2Q3KSub H2Q3K1a2Addr 1 (fun A _ => A.top)
      (fun A P => H2Q3K1a2CatSpec c1 A P ∧ H2Q3K1a2SrcSpec Q ps c2 A P ∧
        H2Q3K1a2FwhtSpec c3 A P ∧ H2Q3K1a2GateSpec Q ps c4 A P)
      (H2Q3K1a2BandGive Q ps c))) :
    Prop := True

/-! ## Loc -/

set_option linter.unusedVariables false in
/-- (L-1, M) -/
def h2Q3K1a2_lTab.stmt (_ : ∃ c : ℕ, Nonempty (H2Q3K1a2Help (·.a1) (H2Q3K1a2LTabSpec c))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (L-2, S) -/
def h2Q3K1a2_lPass.stmt (_ : ∃ c : ℕ, Nonempty (H2Q3K1a2Help (·.a2) (H2Q3K1a2LPassSpec c))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (L-3, M) -/
def h2Q3K1a2_lGood.stmt (_ : ∃ c : ℕ, Nonempty (H2Q3K1a2Help (·.a3) (H2Q3K1a2LGoodSpec c))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (L-top, M) -/
def h2Q3K1a2_lTop.stmt (Q : H2MDictReq) (ps : PlanStage) (c1 c2 c3 : ℕ) (_ : ∃ c : ℕ,
    Nonempty (H2Q3KSub H2Q3K1a2Addr 1 (fun A _ => A.top)
      (fun A P => H2Q3K1a2LTabSpec c1 A P ∧ H2Q3K1a2LPassSpec c2 A P ∧
        H2Q3K1a2LGoodSpec c3 A P ∧ True)
      (H2Q3K1a2LocGive Q ps c))) :
    Prop := True

/-! ## Compositions -/




end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true


/-!
# H1: the high slab stage from a shift-pair pass

The high stage is

```
emit [v 0, …, v 13] at stop          -- the 14-word pass context, ctx := stop
call sweep [stop, #L*#R, hi]         -- oracleLightHighNativeShiftSweepBody over the pass
```

The incoming high slab is already zero (`HighStage.spec` assumes it), so no zeroing pass is run:
the clock is `O(1) + Σ_{b < pairs} (13 + passTime b)`, charged by `pass.charge` plus Q.

The proof is generic in the extra plan premise of the pass (`PairPassGen`), so it covers both the
skeleton's `PairPass` (no premise; `frontier_highStage_of_pairPass_done`) and H2's
`PairPassFixed` (region bound; `frontier_highStage_of_pairPassFixed`). The prefix-sum premise of
`PairPassFixed` is threaded through the sweep invariant `h1Pre`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate

noncomputable section

/-! ## Generic program lemmas -/

theorem h1_emit_loc {lim : Limits} {P : Program} {d a : ℕ} :
    ∀ {off : ℕ} {es : List Expr} {σ σ' : State} {t : ℕ},
      Exec lim P d (selectorArenaEmit (v a) off es) σ σ' t → σ'.loc = Function.update σ.loc 0 0
  | off, [], σ, σ', t, h => by
    simp only [selectorArenaEmit] at h
    cases h
    simp [Expr.val]
  | off, e::es, σ, σ', t, h => by
    simp only [selectorArenaEmit] at h
    cases h with
    | seq h₁ h₂ =>
      cases h₁
      have h := h1_emit_loc h₂
      exact h

theorem h1_emit_initialized {lim : Limits} {P : Program} {d a : ℕ} {es : List Expr} :
    ∀ {t start : ℕ} {σ σ' : State} {r : Set ℤ},
    Exec lim P d (selectorArenaEmit (v a) start es) σ σ' t →
    (∀ e ∈ es, oracleNativeRegisterExpr e = true) →
    ∃ r', OracleNativeInitializedExec lim P d (selectorArenaEmit (v a) start es) σ σ' t r r' ∧
      oracleLightDenseSpan r' (σ.loc a+start) es.length := by
  induction es with
  | nil =>
    intro t start σ σ' r h _
    simp only [selectorArenaEmit] at h ⊢
    cases h with
    | set hs => exact ⟨r,.set hs trivial,by intro i hi he; simp at he; omega⟩
  | cons e es ih =>
    intro t start σ σ' r h hTerms
    simp only [selectorArenaEmit] at h ⊢
    cases h with
    | seq hStore hTail =>
      cases hStore with
      | store ha he hAddr =>
        obtain ⟨r',hTail',hSpan⟩ := ih (r := insert (σ.loc a+start) r) hTail
          (fun f hf => hTerms f (List.mem_cons_of_mem _ hf))
        have hRead : OracleNativeExpressionReads σ r e := by
          have ht := hTerms e List.mem_cons_self
          clear hTerms he hTail hTail' hSpan ih
          induction e <;> simp_all [oracleNativeRegisterExpr,OracleNativeExpressionReads]
        refine ⟨r',.seq (.store ha he hAddr ⟨trivial,trivial⟩ hRead) hTail',?_⟩
        intro i hi hEnd
        by_cases hZero : i = 0
        · subst i
          apply hTail'.keeps
          simp
        · have h := hSpan (i-1) (by omega) (by simp at hEnd; omega)
          convert h using 1
          simp
          omega

/-- Existence and clock of the native shift sweep, built pass by pass. -/
theorem h1_sweep_exists {lim : Limits} {P : Program} {d pPass ctx passes hi : ℕ} {μ : ℕ → ℤ}
    (Ready : ℕ → (ℕ → ℤ) → Prop) (fuel : ℕ → ℕ)
    (hDepth : d < lim.depth) (hWord : (passes : ℤ) ≤ lim.word) (hOne : (1 : ℤ) ≤ lim.word)
    (hReady : Ready 0 μ)
    (hStep : ∀ j < passes, ∀ mem, Ready j mem → ∃ body after work, P[pPass]? = some body ∧
      Exec lim P (d+1) body ⟨frame [(ctx : ℤ),(j : ℤ),(hi : ℤ)],mem⟩ after work ∧ work ≤ fuel j ∧
      Ready (j+1) after.mem) :
    ∃ out t, Exec lim P d (oracleLightHighNativeShiftSweepBody pPass)
      ⟨frame [(ctx : ℤ),(passes : ℤ),(hi : ℤ)],μ⟩ out t ∧
      t ≤ 6+∑ j ∈ Finset.range passes, (13+fuel j) := by
  let F (j : ℕ) := ∑ b ∈ Finset.range j, (13+fuel b)
  have loop : ∀ m j (σ : State), j+m = passes → σ.loc 0 = ctx → σ.loc 1 = passes →
      σ.loc 2 = hi → σ.loc 3 = j → Ready j σ.mem →
      ∃ σ' t, Exec lim P d (.while (v 3 <' v 1) (.call pPass [v 0,v 3,v 2] 4 ;; .set 3 (v 3 +' k 1)))
        σ σ' t ∧ t+F j ≤ 4+F passes := by
    intro m
    induction m with
    | zero =>
      intro j σ hj h0 h1 h2 h3 hR
      have hjp : j = passes := by omega
      subst hjp
      refine ⟨σ,_,.whileFalse ⟨trivial,trivial⟩ ?_,?_⟩
      · simp [Cond.Holds,Expr.val,h1,h3]
      · simp [Cond.cost,Expr.cost]
    | succ m ih =>
      intro j σ hj h0 h1 h2 h3 hR
      obtain ⟨body,after,work,hP,hRun,hFuel,hNext⟩ := hStep j (by omega) σ.mem hR
      have hArgs : ([v 0,v 3,v 2].map (·.val σ)) = [(ctx : ℤ),(j : ℤ),(hi : ℤ)] := by
        simp [Expr.val,h0,h2,h3]
      let σc : State := ⟨Function.update σ.loc 4 (after.loc 0),after.mem⟩
      have hCall : Exec lim P d (.call pPass [v 0,v 3,v 2] 4) σ σc
          (([v 0,v 3,v 2].map Expr.cost).sum+2+work) :=
        .call (by simp [Expr.Safe]) hP hDepth (by rw [hArgs]; exact hRun)
      have hc3 : σc.loc 3 = j := by simp [σc,Function.update_of_ne,h3]
      have hSafe : (v 3 +' k 1).Safe lim σc := by
        refine ⟨trivial,?_,?_⟩
        · change ((1 : ℕ) : ℤ) ≤ lim.word
          simpa using hOne
        · change |σc.loc 3+((1 : ℕ) : ℤ)| ≤ lim.word
          rw [hc3,abs_of_nonneg (by positivity)]
          push_cast
          omega
      obtain ⟨σ',t',hRest,ht'⟩ := ih (j+1)
        {σc with loc := Function.update σc.loc 3 ((v 3 +' k 1).val σc)} (by omega)
        (by simp [σc,Function.update_of_ne,h0]) (by simp [σc,Function.update_of_ne,h1])
        (by simp [σc,Function.update_of_ne,h2]) (by simp [Expr.val,Op.eval,hc3]) hNext
      refine ⟨σ',_,.whileTrue ⟨trivial,trivial⟩ ?_ (.seq hCall (.set hSafe)) hRest,?_⟩
      · simp [Cond.Holds,Expr.val,h1,h3]
        omega
      · have hAdd : F (j+1) = F j+(13+fuel j) := Finset.sum_range_succ _ _
        simp only [Cond.cost,Expr.cost,List.map,List.sum_cons,List.sum_nil] at ht' ⊢
        omega
  unfold oracleLightHighNativeShiftSweepBody
  let σ0 : State := ⟨frame [(ctx : ℤ),(passes : ℤ),(hi : ℤ)],μ⟩
  have h0w : (0 : ℤ) ≤ lim.word := by omega
  obtain ⟨σ',t,hRun,ht⟩ := loop passes 0
    {σ0 with loc := Function.update σ0.loc 3 ((k 0).val σ0)} (by omega)
    (by simp [σ0,frame,Function.update_of_ne]) (by simp [σ0,frame,Function.update_of_ne])
    (by simp [σ0,frame,Function.update_of_ne]) (by simp [Expr.val]) hReady
  refine ⟨σ',_,.seq (.set (by simpa [Expr.Safe] using h0w)) hRun,?_⟩
  have hF : F 0 = 0 := by simp [F]
  have hFp : F passes = ∑ j ∈ Finset.range passes, (13+fuel j) := rfl
  simp only [Expr.cost] at ht ⊢
  omega

/-! ## Stage input transport -/

theorem h1_layout (x : OracleInst) (hp : 0 < x.p) (fr : ℕ) :
    hiBase x hp fr+slabWidth x hp+Nat.size x.s+8 = freeBase x hp fr ∧
      loBase x fr+slabWidth x hp = hiBase x hp fr ∧
      hiBase x hp fr+slabWidth x hp = powersBase x hp fr := by
  refine ⟨?_,?_,?_⟩ <;> simp only [freeBase,descBase,powersBase,hiBase] <;> ring

theorem h1_stageInput_transport {ps : PlanStage} {x : OracleInst} {hp : 0 < x.p} {lim : Limits}
    {source mem mem' : ℕ → ℤ} {live live' : Set ℤ} {fr : ℕ} {plan : Plan x hp} {stop : ℕ}
    (h : StageInput ps x hp lim source mem live fr plan stop)
    (hMem : ∀ z < stop, Outside (hiBase x hp fr) (slabWidth x hp) z → mem' z = mem z)
    (hLive : live ⊆ live') : StageInput ps x hp lim source mem' live' fr plan stop := by
  obtain ⟨hI,hPlan,hGood,hFree⟩ := h
  obtain ⟨hL1,hL2,hL3⟩ := h1_layout x hp fr
  have hSpan {b n : ℤ} (hs : oracleLightDenseSpan live b n) : oracleLightDenseSpan live' b n :=
    fun i h1 h2 => hLive (hs i h1 h2)
  refine ⟨⟨hI.pre,hI.guard,hI.input_live.trans hLive,?_,hI.word,hI.space,?_,hSpan hI.powers_live,
    hSpan hI.desc_live,hSpan hI.hi_live⟩,?_,hGood,hFree⟩
  · intro b hb
    have hb' : b < loBase x fr := hb
    rw [hMem b (by omega) (Or.inl (by omega))]
    exact hI.kept b hb
  · intro i hi
    have hi' : i < Nat.size x.s := by simpa using hi
    rw [hMem _ (by omega) (Or.inr (by omega))]
    exact hI.powers i hi
  · obtain ⟨lp,rp,rc,rg,hHdr,hLeft,hRight,hReg,hRegSeg,h6,h7,h8,h9,hSp⟩ := hPlan
    have hOut {z : ℕ} (h1 : freeBase x hp fr ≤ z) (h2 : z < stop) : mem' z = mem z :=
      hMem z h2 (Or.inr (by omega))
    refine ⟨lp,rp,rc,rg,?_,?_,?_,hReg,?_,h6,h7,h8,h9,hSpan hSp⟩
    · intro i hi
      have : i < 6 := by simpa using hi
      rw [hOut (by omega) (by omega)]
      exact hHdr i hi
    · intro i
      have := i.isLt
      rw [hOut (by omega) (by omega)]
      exact hLeft i
    · intro i
      have := i.isLt
      rw [hOut (by omega) (by omega)]
      exact hRight i
    · intro r hr i hi
      have : i < 3 := by simpa using hi
      rw [hOut (by omega) (by omega)]
      exact hRegSeg r hr i hi

/-! ## Arithmetic facts -/

theorem h1_pairs_le (x : OracleInst) (hp : 0 < x.p) (hn : 0 < x.n) (plan : Plan x hp)
    (hGuard : oracleLightPhysicalTrialFits 4 x.n x.s x.p)
    (hL : plan.shiftsL.length ≤ 2^mid x hp) (hR : plan.shiftsR.length ≤ 2^mid x hp) :
    plan.shiftsL.length*plan.shiftsR.length ≤ 2*x.n := by
  have hMid : 3*mid x hp ≤ Nat.log 2 x.n+1 := oracleLightPhysicalTrialFits_middle le_rfl hGuard
  calc _ ≤ 2^mid x hp*2^mid x hp := Nat.mul_le_mul hL hR
    _ = 2^(2*mid x hp) := by rw [← pow_add]; ring_nf
    _ ≤ 2^(Nat.log 2 x.n+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = 2*2^(Nat.log 2 x.n) := by rw [pow_succ]; ring
    _ ≤ 2*x.n := Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hn.ne')

theorem h1_cell_lt {len R : ℕ} (q : Fin len) (r : Fin R) : q.val*R+r.val < len*R := calc
  q.val*R+r.val < q.val*R+R := Nat.add_lt_add_left r.isLt _
  _ = (q.val+1)*R := by rw [Nat.succ_mul]
  _ ≤ len*R := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt q.isLt)

theorem h1_sum_pairTerm (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (q : Fin x.len) (r : Fin (runs x hp)) :
    ∑ b ∈ Finset.range (plan.shiftsL.length*plan.shiftsR.length),
      pairTerm x hp hn source plan b q r = highValue x hp hn source plan q r := by
  rw [← Fin.sum_univ_eq_sum_range]
  have hT : ∀ b : Fin (plan.shiftsL.length*plan.shiftsR.length),
      pairTerm x hp hn source plan b.val q r =
        highTerm x hp hn source plan q (finProdFinEquiv.symm b).1 (finProdFinEquiv.symm b).2 r := by
    intro b
    simp [pairTerm,b.isLt]
  rw [Finset.sum_congr rfl (fun b _ => hT b)]
  rw [Equiv.sum_comp finProdFinEquiv.symm (fun p => highTerm x hp hn source plan q p.1 p.2 r)]
  unfold highValue highTerm
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]

/-! ## The program -/

/-- The 14 context words `[v 0, …, v 13]`. -/
def h1Ctx : List Expr := (List.range 14).map v

/-- Write the pass context at `stop` (register 13) and sweep all shift pairs. The pair count
`#L*#R` is read from the stored plan header at the free cursor (register 12). -/
def h1StageBody (pSweep : ℕ) : Stmt :=
  selectorArenaEmit (v 13) 0 h1Ctx ;;
  .call pSweep [v 13,M (v 12) *' M (v 12 +' k 1),v 10] 0

/-- Stage body at `base`, the sweep at `base+1`, the pass library from `base+2`. -/
def h1Lib (pEntry : ℕ) (passLib : ℕ → Program) (base : ℕ) : Program :=
  [h1StageBody (base+1),oracleLightHighNativeShiftSweepBody (base+2+pEntry)] ++ passLib (base+2)

def h1Time (ps : PlanStage) (passTime : List ℕ → ℕ → ℕ) (pars : List ℕ) : ℕ :=
  100+∑ b ∈ Finset.range (ps.pairC*(Nat.log 2 (parN pars)+1)^2), (passTime pars b+100)

def h1Need (need : List ℕ → Need) (pars : List ℕ) : Need :=
  { word := (need pars).word, cells := 14+(need pars).cells, depth := (need pars).depth+2 }

theorem h1Need_poly {need : List ℕ → Need} (h : PolyNeedN need) : PolyNeedN (h1Need need) := by
  obtain ⟨s,k,h⟩ := h
  refine ⟨s+4,k,fun pars => ?_⟩
  have hb : 1 ≤ polyBound s k pars := one_le_polyBound s k pars
  have hdouble : polyBound (s+4) k pars = 16*polyBound s k pars := by
    rw [Nat.add_comm s 4,← polyBound_mul s 4 k pars]; norm_num
  obtain ⟨a1,a2,a3⟩ := h pars
  rw [hdouble]
  refine ⟨?_,?_,?_⟩ <;> simp only [h1Need] <;> omega

theorem h1_charge (ps : PlanStage) (passTime : List ℕ → ℕ → ℕ)
    (h : HighProductCharge (fun pars =>
      ∑ b ∈ Finset.range (ps.pairC*(Nat.log 2 (parN pars)+1)^2), (passTime pars b+100))) :
    HighProductCharge (h1Time ps passTime) :=
  ((frontier_cheapCharge_done 100).add h).mono (fun pars => by
    have : 100 ≤ cheapTime 100 pars := by
      unfold cheapTime
      exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    unfold h1Time
    omega)

/-! ## The sweep invariant and one pass -/

/-- Before pass `j`: memory below `stop+14` outside the high slab is as after the context
write (`mem1`), and the slab holds the prefix sum over the ordinals `< j`. -/
def h1Pre (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)
    (plan : Plan x hp) (fr stop : ℕ) (mem1 : ℕ → ℤ) (j : ℕ) (m : ℕ → ℤ) : Prop :=
  (∀ z < stop+14, Outside (hiBase x hp fr) (slabWidth x hp) z → m z = mem1 z) ∧
  ∀ (q : Fin x.len) (r : Fin (runs x hp)), m (hiBase x hp fr+q.val*runs x hp+r.val) =
    ∑ b' ∈ Finset.range j, pairTerm x hp hn source plan b' q r

theorem h1_passAt {ps : PlanStage} (pass : PairPass ps) {base : ℕ} {P : Program}
    (hPassInst : Installed P (base+2) (pass.lib (base+2)))
    {lim : Limits} {d : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source mem mem1 : ℕ → ℤ} {live r1 : Set ℤ} {fr : ℕ} {plan : Plan x hp} {stop : ℕ}
    (hIn : StageInput ps x hp lim source mem live fr plan stop)
    (hMem1 : ∀ z < stop, mem1 z = mem z)
    (hSeg1 : Seg mem1 stop (passContext x hp fr stop))
    (hSpan1 : oracleLightDenseSpan r1 stop 14) (hr1 : live ⊆ r1)
    (hNeed : (pass.need (foldedScratchOracleTask.pars x)).Ok lim (stop+14) (d+2))
    (j : ℕ) (hj : j < plan.shiftsL.length*plan.shiftsR.length) (m : ℕ → ℤ) (l : Set ℤ)
    (hPre : h1Pre x hp hn source plan fr stop mem1 j m) (hl : r1 ⊆ l) :
    ∃ body, P[base+2+pass.entry]? = some body ∧
      ∃ (out : State) (t : ℕ) (live' : Set ℤ),
        t ≤ pass.passTime (foldedScratchOracleTask.pars x) j ∧
        OracleNativeInitializedExec lim P (d+2) body
          ⟨frame [(stop : ℤ),(j : ℤ),(hiBase x hp fr : ℤ)],m⟩ out t l live' ∧
        h1Pre x hp hn source plan fr stop mem1 (j+1) out.mem := by
  obtain ⟨hF,hP⟩ := hPre
  obtain ⟨hL1,hL2,hL3⟩ := h1_layout x hp fr
  have hFree := hIn.2.2.2
  have hIn' : StageInput ps x hp lim source m l fr plan stop :=
    h1_stageInput_transport hIn (fun z hz hO => (hF z (by omega) hO).trans (hMem1 z hz))
      (hr1.trans hl)
  have hSegCtx : Seg m stop (passContext x hp fr stop) := by
    intro i hi
    have hi' : i < 14 := by simpa [passContext,slabArgVals,foldedScratchOracleTask] using hi
    rw [hF (stop+i) (by omega) (Or.inr (by omega))]
    exact hSeg1 i hi
  obtain ⟨body,hBody,out,t,live',ht,hExec,hFr,hVal⟩ :=
    pass.spec (base+2) P hPassInst lim (d+2) x hp hn source m l fr plan stop stop j hj hIn' hP le_rfl
      hSegCtx (fun i a b => hl (hSpan1 i a b)) (fun i a b => hl (hr1 (hIn.1.hi_live i a b))) hNeed
  refine ⟨body,hBody,out,t,live',ht,hExec,?_,?_⟩
  · intro z hz hO
    exact (hFr z hz hO).trans (hF z hz hO)
  · intro q r
    rw [hVal q r]
    exact pairTerm_prefix_succ x hp hn source plan j hj q r _ (hP q r)

/-! ## The stage -/

theorem h1_spec {ps : PlanStage} (pass : PairPass ps) :
    ∀ (base : ℕ) (P : Program), Installed P base (h1Lib pass.entry pass.lib base) →
    ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source mem : ℕ → ℤ) (live : Set ℤ) (fr : ℕ) (plan : Plan x hp) (stop : ℕ),
    StageInput ps x hp lim source mem live fr plan stop →
    Seg mem (hiBase x hp fr) (List.replicate (slabWidth x hp) 0) →
    (h1Need pass.need (foldedScratchOracleTask.pars x)).Ok lim stop d →
    ∃ body, P[base+0]? = some body ∧
      ∃ (out : State) (t : ℕ) (live' : Set ℤ),
        t ≤ h1Time ps pass.passTime (foldedScratchOracleTask.pars x) ∧
        OracleNativeInitializedExec lim P d body
          ⟨frame (slabArgVals x hp fr ++ [(stop : ℤ)]),mem⟩ out t live live' ∧
        (∀ z < stop, Outside (hiBase x hp fr) (slabWidth x hp) z → out.mem z = mem z) ∧
        ∀ q r, out.mem (hiBase x hp fr+q.val*runs x hp+r.val) =
          highValue x hp hn source plan q r := by
  intro base P hInst lim d x _ hp hn source mem live fr plan stop hIn hZero hNeed
  -- installation
  have hStageCode : P[base+0]? = some (h1StageBody (base+1)) := by
    have h := hInst 0 (by simp [h1Lib])
    simpa [h1Lib] using h
  have hSweepCode : P[base+1]? = some (oracleLightHighNativeShiftSweepBody (base+2+pass.entry)) := by
    have h := hInst 1 (by simp [h1Lib])
    simpa [h1Lib] using h
  have hPassInst : Installed P (base+2) (pass.lib (base+2)) := by
    intro i hi
    have h := hInst (i+2) (by simp [h1Lib]; omega)
    rw [show base+(i+2) = base+2+i by omega] at h
    simpa [h1Lib] using h
  -- facts from the input
  obtain ⟨hI,hPlan,hGood,hFree⟩ := id hIn
  obtain ⟨hL,hR,hPairsC,_⟩ := hGood
  obtain ⟨lp,rp,rc,rg,hHdr,-,-,-,-,h6,h7,h8,h9,hSpP⟩ := hPlan
  obtain ⟨hL1,hL2,hL3⟩ := h1_layout x hp fr
  have hNc : stop+(14+(pass.need (foldedScratchOracleTask.pars x)).cells) ≤ lim.space := hNeed.cells
  have hNd : d+((pass.need (foldedScratchOracleTask.pars x)).depth+2) ≤ lim.depth := hNeed.depth
  have hNs : (lim.space : ℤ) ≤ lim.word := hNeed.space
  have hPassNeed : (pass.need (foldedScratchOracleTask.pars x)).Ok lim (stop+14) (d+2) :=
    hNeed.mono le_rfl (by simp only [h1Need]; omega) (by simp only [h1Need]; omega)
  -- word facts
  have hPairs2 := h1_pairs_le x hp hn plan hI.guard.2 hL hR
  have h2n : (2*x.n : ℕ) ≤ (2*x.n)^132 := Nat.le_self_pow (by norm_num) _
  have hWordN := hI.word
  have hPW : ((plan.shiftsL.length*plan.shiftsR.length : ℕ) : ℤ) ≤ lim.word := by
    have : ((plan.shiftsL.length*plan.shiftsR.length : ℕ) : ℤ) ≤ (((2*x.n)^132 : ℕ) : ℤ) := by
      exact_mod_cast hPairs2.trans h2n
    push_cast at this ⊢
    linarith
  have hOne : (1 : ℤ) ≤ lim.word := by
    have : ((1 : ℕ) : ℤ) ≤ (((2*x.n)^132 : ℕ) : ℤ) := by
      exact_mod_cast (show 1 ≤ 2*x.n by omega).trans h2n
    push_cast at this ⊢
    linarith
  -- the context write
  have hLen : (slabArgVals x hp fr ++ [(stop : ℤ)]).length = 14 := by
    simp [slabArgVals,foldedScratchOracleTask]
  have hLoc13 : frame (slabArgVals x hp fr ++ [(stop : ℤ)]) 13 = (stop : ℤ) := by
    simp [frame,slabArgVals,foldedScratchOracleTask]
  have hLoc12 : frame (slabArgVals x hp fr ++ [(stop : ℤ)]) 12 = (freeBase x hp fr : ℤ) := by
    simp [frame,slabArgVals,foldedScratchOracleTask]
  have hLoc10 : frame (slabArgVals x hp fr ++ [(stop : ℤ)]) 10 = (hiBase x hp fr : ℤ) := by
    simp [frame,slabArgVals,foldedScratchOracleTask]
  have hEnds := selectorArenaEmit_ends (P := P) (d := d) (slabArgVals x hp fr ++ [(stop : ℤ)])
    (v 13) stop 0 h1Ctx (slabArgVals x hp fr ++ [(stop : ℤ)]) mem (by rw [hLen]; rfl)
    (by simp [h1Ctx]; omega) hNs (fun m => ⟨trivial,hLoc13⟩) (by
      intro i hi m
      have hi' : i < 14 := by simpa [h1Ctx] using hi
      simp only [h1Ctx,List.getElem_map,List.getElem_range]
      refine ⟨trivial,?_⟩
      change List.getD _ i 0 = _
      rw [List.getD_eq_getElem _ _ (by omega)]
      rfl)
  obtain ⟨σ1,c1,hE1,hc1,hSeg1,hSame1⟩ := hEnds
  obtain ⟨r1,hI1,hSpan1⟩ := h1_emit_initialized (r := live) hE1
    (by simp [h1Ctx,oracleNativeRegisterExpr])
  have hr1 : live ⊆ r1 := hI1.keeps
  have hσ1 := h1_emit_loc hE1
  have hc1' : c1 ≤ 72 := hc1.trans (by rfl)
  have hSpan1' : oracleLightDenseSpan r1 stop 14 := by
    intro i a b
    have h := hSpan1 i a (by simpa [h1Ctx] using b)
    change frame (slabArgVals x hp fr ++ [(stop : ℤ)]) 13+((0 : ℕ) : ℤ)+i ∈ r1 at h
    rw [hLoc13] at h
    simpa using h
  have hMem1 : ∀ z < stop, σ1.mem z = mem z := fun z hz => hSame1 z (Or.inl hz)
  have hSeg1' : Seg σ1.mem stop (passContext x hp fr stop) := by
    intro i hi
    have h := hSeg1 i hi
    rw [Nat.add_zero] at h
    exact h
  have hHdr0 : mem (freeBase x hp fr) = (plan.shiftsL.length : ℤ) := by
    have h := hHdr 0 (by simp)
    simpa using h
  have hHdr1 : mem (freeBase x hp fr+1) = (plan.shiftsR.length : ℤ) := by
    have h := hHdr 1 (by simp)
    simpa using h
  have hW : slabWidth x hp = x.len*runs x hp := rfl
  have hPre0 : h1Pre x hp hn source plan fr stop σ1.mem 0 σ1.mem := by
    refine ⟨fun _ _ _ => rfl,fun q r => ?_⟩
    have hlt := h1_cell_lt q r
    rw [Finset.sum_range_zero,Nat.add_assoc,hMem1 _ (by omega)]
    have h := hZero (q.val*runs x hp+r.val) (by simpa [hW] using hlt)
    simpa using h
  -- the sweep run
  obtain ⟨out,t2,hSw,ht2⟩ := h1_sweep_exists (P := P) (d := d+1) (pPass := base+2+pass.entry)
    (ctx := stop) (passes := plan.shiftsL.length*plan.shiftsR.length) (hi := hiBase x hp fr)
    (μ := σ1.mem) (h1Pre x hp hn source plan fr stop σ1.mem)
    (pass.passTime (foldedScratchOracleTask.pars x)) (by omega) hPW hOne hPre0 (by
      intro j hj m hm
      obtain ⟨body,hB,o,t,l',ht,hE,hN⟩ := h1_passAt pass hPassInst hIn hMem1 hSeg1' hSpan1' hr1
        hPassNeed j hj m r1 hm subset_rfl
      exact ⟨body,o,t,hB,hE.exec,ht,hN⟩)
  have hSwInit : ∃ ready, OracleNativeInitializedExec lim P (d+1)
      (oracleLightHighNativeShiftSweepBody (base+2+pass.entry))
      ⟨frame [(stop : ℤ),((plan.shiftsL.length*plan.shiftsR.length : ℕ) : ℤ),(hiBase x hp fr : ℤ)],
        σ1.mem⟩ out t2 r1 ready ∧
      h1Pre x hp hn source plan fr stop σ1.mem (plan.shiftsL.length*plan.shiftsR.length) out.mem := by
    unfold oracleLightHighNativeShiftSweepBody at hSw ⊢
    let Inv : ℕ → State → Set ℤ → Prop := fun j σ l => σ.loc 0 = stop ∧
        σ.loc 1 = ((plan.shiftsL.length*plan.shiftsR.length : ℕ) : ℤ) ∧
        σ.loc 2 = hiBase x hp fr ∧ σ.loc 3 = j ∧
        h1Pre x hp hn source plan fr stop σ1.mem j σ.mem ∧ r1 ⊆ l
    have hInit : Inv 0 ⟨Function.update (frame [(stop : ℤ),
        ((plan.shiftsL.length*plan.shiftsR.length : ℕ) : ℤ),(hiBase x hp fr : ℤ)]) 3 0,σ1.mem⟩ r1 :=
      ⟨by simp [frame,Function.update_of_ne],by simp [frame,Function.update_of_ne],
        by simp [frame,Function.update_of_ne],by simp,hPre0,subset_rfl⟩
    have hShape : ∀ i state l, Inv i state l → state.loc 3 = (i : ℤ) ∧
        (v 1).val state = ((plan.shiftsL.length*plan.shiftsR.length : ℕ) : ℤ) ∧
        OracleNativeExpressionReads state l (v 1) := by
      intro i state l h
      exact ⟨h.2.2.2.1,by simpa [Expr.val] using h.2.1,trivial⟩
    have hNext : ∀ j < plan.shiftsL.length*plan.shiftsR.length, ∀ a b work l, Inv j a l →
        Exec lim P (d+1) (.call (base+2+pass.entry) [v 0,v 3,v 2] 4) a b work →
        ∃ ready, OracleNativeInitializedExec lim P (d+1) (.call (base+2+pass.entry) [v 0,v 3,v 2] 4)
          a b work l ready ∧
          Inv (j+1) ⟨Function.update b.loc 3 ((v 3 +' k 1).val b),b.mem⟩ ready := by
      intro j hj a b work l hInv hCall
      obtain ⟨h0,h1,h2,h3,hPre,hl⟩ := hInv
      cases hCall with
      | @call _ _ after _ _ _ _ subWork hArgs hCode hDepth hSub =>
      have hAv : ([v 0,v 3,v 2].map (·.val a)) = [(stop : ℤ),(j : ℤ),(hiBase x hp fr : ℤ)] := by
        simp [Expr.val,h0,h2,h3]
      rw [hAv] at hSub
      obtain ⟨body,hB,o,t,l',ht,hE,hN⟩ := h1_passAt pass hPassInst hIn hMem1 hSeg1' hSpan1' hr1
        hPassNeed j hj a.mem l hPre hl
      rw [hB,Option.some.injEq] at hCode
      subst hCode
      obtain ⟨rfl,rfl⟩ := oracleNativeExec_unique hSub hE.exec
      refine ⟨l',.call hArgs (by simp [OracleNativeExpressionReads]) hB hDepth (by rw [hAv]; exact hE),
        ?_,?_,?_,?_,hN,hl.trans hE.keeps⟩
      · simp [Function.update_of_ne,h0]
      · simp [Function.update_of_ne,h1]
      · simp [Function.update_of_ne,h2]
      · simp [Expr.val,Op.eval,h3]
    obtain ⟨ready,hTr,hInv⟩ := oracleNativeFor_initialized
      (m := plan.shiftsL.length*plan.shiftsR.length) (v 1) (.call (base+2+pass.entry) [v 0,v 3,v 2] 4)
      Inv hSw hInit hShape hNext
    exact ⟨ready,hTr,hInv.2.2.2.2.1⟩
  obtain ⟨ready,hSwI,hPreF⟩ := hSwInit
  -- the call
  have hv (i : ℕ) (hi : i ≠ 0) : σ1.loc i = frame (slabArgVals x hp fr ++ [(stop : ℤ)]) i := by
    rw [hσ1,Function.update_of_ne hi]
  have hv13 : σ1.loc 13 = stop := (hv 13 (by norm_num)).trans hLoc13
  have hv12 : σ1.loc 12 = freeBase x hp fr := (hv 12 (by norm_num)).trans hLoc12
  have hv10 : σ1.loc 10 = hiBase x hp fr := (hv 10 (by norm_num)).trans hLoc10
  have hFB0 : σ1.mem (freeBase x hp fr) = plan.shiftsL.length := (hMem1 _ (by omega)).trans hHdr0
  have hFB1 : σ1.mem (freeBase x hp fr+1) = plan.shiftsR.length := (hMem1 _ (by omega)).trans hHdr1
  have hT0 : ((freeBase x hp fr : ℤ)).toNat = freeBase x hp fr := by omega
  have hT1 : ((freeBase x hp fr : ℤ)+((1 : ℕ) : ℤ)).toNat = freeBase x hp fr+1 := by omega
  have hT1' : ((freeBase x hp fr : ℤ)+1).toNat = freeBase x hp fr+1 := by omega
  have hArgsV : ([v 13,M (v 12) *' M (v 12 +' k 1),v 10].map (·.val σ1)) =
      [(stop : ℤ),((plan.shiftsL.length*plan.shiftsR.length : ℕ) : ℤ),(hiBase x hp fr : ℤ)] := by
    simp only [List.map_cons,List.map_nil,Expr.val,Op.eval,hv13,hv12,hv10]
    rw [hT0,hT1,hFB0,hFB1,Nat.cast_mul]
  have hSafe : ∀ e ∈ [v 13,M (v 12) *' M (v 12 +' k 1),v 10], e.Safe lim σ1 := by
    intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl
    · trivial
    · have hPW' : ((plan.shiftsL.length : ℤ)*(plan.shiftsR.length : ℤ)) ≤ lim.word := by
        simpa using hPW
      simp only [Expr.Safe,Expr.val,Op.eval,Limits.Addr,hv12]
      rw [hT0,hT1,hFB0,hFB1]
      have hFBs : freeBase x hp fr+1 < lim.space := by omega
      have hFBw : ((freeBase x hp fr : ℕ) : ℤ)+1 ≤ lim.word := by
        have : ((freeBase x hp fr+1 : ℕ) : ℤ) ≤ (lim.space : ℤ) := by exact_mod_cast hFBs.le
        rw [Nat.cast_add,Nat.cast_one] at this
        linarith
      have hAbs : |((plan.shiftsL.length : ℤ)*(plan.shiftsR.length : ℤ))| ≤ lim.word := by
        rw [abs_of_nonneg (by positivity)]
        exact hPW'
      refine ⟨⟨trivial,by positivity,by exact_mod_cast (show freeBase x hp fr < lim.space by omega)⟩,
        ⟨⟨trivial,by simpa using hOne,?_⟩,by positivity,?_⟩,hAbs⟩
      · rw [abs_of_nonneg (by positivity)]
        simpa using hFBw
      · have : ((freeBase x hp fr+1 : ℕ) : ℤ) < (lim.space : ℤ) := by exact_mod_cast hFBs
        simpa using this
    · trivial
  have hReads : ∀ e ∈ [v 13,M (v 12) *' M (v 12 +' k 1),v 10],
      OracleNativeExpressionReads σ1 r1 e := by
    have hS0 := hr1 (hSpP 0 (by omega) (by omega))
    have hS1 := hr1 (hSpP 1 (by omega) (by omega))
    intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl
    · trivial
    · simp [OracleNativeExpressionReads,Expr.val,Op.eval,hv12]
      exact ⟨by simpa using hS0,by simpa using hS1⟩
    · trivial
  have hCost : ([v 13,M (v 12) *' M (v 12 +' k 1),v 10].map Expr.cost).sum = 9 := by
    simp [Expr.cost]
  refine ⟨h1StageBody (base+1),hStageCode,⟨Function.update σ1.loc 0 (out.loc 0),out.mem⟩,
    c1+(([v 13,M (v 12) *' M (v 12 +' k 1),v 10].map Expr.cost).sum+2+t2),ready,?_,?_,?_,?_⟩
  · have hSum : ∑ j ∈ Finset.range (plan.shiftsL.length*plan.shiftsR.length),
        (13+pass.passTime (foldedScratchOracleTask.pars x) j) ≤
        ∑ b ∈ Finset.range (ps.pairC*(Nat.log 2 x.n+1)^2),
          (pass.passTime (foldedScratchOracleTask.pars x) b+100) :=
      (Finset.sum_le_sum (fun j _ => by omega)).trans
        (Finset.sum_le_sum_of_subset (Finset.range_mono hPairsC))
    have hN : parN (foldedScratchOracleTask.pars x) = x.n := rfl
    unfold h1Time
    rw [hCost,hN]
    omega
  · unfold h1StageBody
    exact .seq hI1 (.call hSafe hReads hSweepCode (by omega) (by rw [hArgsV]; exact hSwI))
  · intro z hz hO
    rw [hPreF.1 z (by omega) hO]
    exact hMem1 z hz
  · intro q r
    rw [hPreF.2 q r]
    exact h1_sum_pairTerm x hp hn source plan q r

/-- The high stage built from a pair pass. -/
def h1HighStage {ps : PlanStage} (pass : PairPass ps) : HighStage ps where
  lib := h1Lib pass.entry pass.lib
  entry := 0
  time := h1Time ps pass.passTime
  need := h1Need pass.need
  need_poly := h1Need_poly pass.need_poly
  charge := h1_charge ps pass.passTime pass.charge
  spec := h1_spec pass

theorem frontier_highStage_of_pairPass_done :
    stub_pi% @APSPResearch.Frontier.frontier_highStage_of_pairPass.stmt :=
  fun _ pass => ⟨h1HighStage pass⟩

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

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

private def wLoop : Stmt :=
  .while (v 3 <' v 1)
    (.store (v 2 +' M (v 0 +' v 3 +' v 3)) (M (v 0 +' v 3 +' v 3 +' k 1)) ;;
     .set 3 (v 3 +' k 1))

private theorem seg_img {mem : ℕ → ℤ} : ∀ (img : List (ℕ × ℤ)) (ip : ℕ),
    Seg mem ip (h2ImageWords img) → ∀ c (h : c < img.length),
      mem (ip+2*c) = ((img[c]).1 : ℤ) ∧ mem (ip+2*c+1) = (img[c]).2 := by
  intro img
  induction img with
  | nil => intro ip _ c h; simp at h
  | cons p img ih =>
    intro ip hS c h
    cases c with
    | zero =>
      have h0 := hS 0 (by simp [h2ImageWords])
      have h1 := hS 1 (by simp [h2ImageWords])
      simp [h2ImageWords] at h0 h1 ⊢
      exact ⟨h0, h1⟩
    | succ c =>
      have := ih (ip+2) (fun i hi => by
        have := hS (i+2) (by simp [h2ImageWords] at hi ⊢; omega)
        simp only [h2ImageWords, List.flatMap_cons] at this
        rw [show ip + 2 + i = ip + (i+2) by omega]
        simpa [h2ImageWords] using this) c (by simpa using h)
      rw [show ip + 2*(c+1) = ip+2+2*c by omega]
      simpa using this

private theorem w_loop {lim : Limits} {P : Program} {d ip bias : ℕ} {mem : ℕ → ℤ}
    {img : List (ℕ × ℤ)} (hSeg : Seg mem ip (h2ImageWords img))
    (hBelow : ip+2*img.length ≤ bias)
    (hFit : ∀ p ∈ img, bias+p.1 < lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hVal : ∀ p ∈ img, |p.2| ≤ lim.word) :
    ∀ n c : ℕ, c + n = img.length → ∀ r : Set ℤ,
      oracleLightDenseSpan r ip (2*img.length) →
      (∀ p ∈ img.take c, ((bias+p.1 : ℕ) : ℤ) ∈ r) →
      ∃ r' t, t ≤ 40*n+10 ∧ OracleNativeInitializedExec lim P d wLoop
        ⟨Function.update (frame [(ip : ℤ),(img.length : ℤ),(bias : ℤ)]) 3 (c : ℤ),
          h2ImageMem bias (img.take c) mem⟩
        ⟨Function.update (frame [(ip : ℤ),(img.length : ℤ),(bias : ℤ)]) 3 (img.length : ℤ),
          h2ImageMem bias img mem⟩ t r r' ∧
        ∀ p ∈ img, ((bias+p.1 : ℕ) : ℤ) ∈ r' := by
  intro n
  induction n with
  | zero =>
    intro c hc r h1 h2
    have : c = img.length := by omega
    subst this
    rw [List.take_length] at h2 ⊢
    have hE := OracleNativeInitializedExec.whileFalse (lim := lim) (P := P) (d := d)
      (σ := ⟨Function.update (frame [(ip : ℤ),(img.length : ℤ),(bias : ℤ)]) 3 (img.length : ℤ),
        h2ImageMem bias img mem⟩) (c := v 3 <' v 1)
      (s := (.store (v 2 +' M (v 0 +' v 3 +' v 3)) (M (v 0 +' v 3 +' v 3 +' k 1)) ;;
     .set 3 (v 3 +' k 1))) (r := r)
      (by simp [Cond.Safe, Expr.Safe]) (by simp [Cond.Holds, Expr.val, frame, Function.update])
      (by simp [OracleNativeConditionReads, OracleNativeExpressionReads])
    refine ⟨r, _, ?_, hE, h2⟩
    simp [Cond.cost, Expr.cost]
  | succ n ih =>
    intro c hc r h1 h2
    have hcl : c < img.length := by omega
    set p := img[c] with hp
    have hpm : p ∈ img := List.getElem_mem hcl
    have hF := hFit p hpm
    have hVp := hVal p hpm
    have hseg := seg_img img ip hSeg c hcl
    rw [← hp] at hseg
    obtain ⟨hs0, hs1⟩ := hseg
    have hip2 : ip + 2*c + 1 < bias := by omega
    have hw0 : (0:ℤ) ≤ lim.space := by positivity
    set σ : State := ⟨Function.update (frame [(ip : ℤ),(img.length : ℤ),(bias : ℤ)]) 3 (c : ℤ),
          h2ImageMem bias (img.take c) mem⟩ with hσ
    have e0 : σ.loc 0 = ip := by simp [σ, frame, Function.update]
    have e1 : σ.loc 1 = img.length := by simp [σ, frame, Function.update]
    have e2 : σ.loc 2 = bias := by simp [σ, frame, Function.update]
    have e3 : σ.loc 3 = c := by simp [σ, frame, Function.update]
    have mem0 : σ.mem (ip+2*c) = p.1 := by
      show h2ImageMem bias (img.take c) mem _ = _
      rw [h2ImageMem_of_not (fun q hq => by
        have := List.mem_of_mem_take hq
        have := List.mem_iff_getElem.mp this
        omega), hs0]
    have mem1 : σ.mem (ip+2*c+1) = p.2 := by
      show h2ImageMem bias (img.take c) mem _ = _
      rw [h2ImageMem_of_not (fun q hq => by
        have := List.mem_of_mem_take hq
        have := List.mem_iff_getElem.mp this
        omega), hs1]
    have vI : (v 0 +' v 3 +' v 3).val σ = ((ip+2*c : ℕ) : ℤ) := by
      simp [Expr.val, Op.eval, e0, e3]; ring
    have vI1 : (v 0 +' v 3 +' v 3 +' k 1).val σ = ((ip+2*c+1 : ℕ) : ℤ) := by
      simp [Expr.val, Op.eval, e0, e3]; ring
    have vA : (v 2 +' M (v 0 +' v 3 +' v 3)).val σ = ((bias+p.1 : ℕ) : ℤ) := by
      simp only [Expr.val, Op.eval]
      change σ.loc 2 + σ.mem (((v 0 +' v 3 +' v 3).val σ).toNat) = _
      rw [vI, e2]
      simp only [Int.toNat_natCast, mem0]
      push_cast; ring
    have vE : (M (v 0 +' v 3 +' v 3 +' k 1)).val σ = p.2 := by
      change σ.mem (((v 0 +' v 3 +' v 3 +' k 1).val σ).toNat) = _
      rw [vI1]; simp only [Int.toNat_natCast, mem1]
    have hspNN : ip + 2*c + 1 < lim.space := by omega
    have wI : |((ip+2*c : ℕ) : ℤ)| ≤ lim.word := by
      rw [abs_of_nonneg (by positivity)]; have : ((ip+2*c : ℕ) : ℤ) < lim.space := by exact_mod_cast (by omega)
      omega
    have wI1 : |((ip+2*c+1 : ℕ) : ℤ)| ≤ lim.word := by
      rw [abs_of_nonneg (by positivity)]; have : ((ip+2*c+1 : ℕ) : ℤ) < lim.space := by exact_mod_cast hspNN
      omega
    have wA : |((bias+p.1 : ℕ) : ℤ)| ≤ lim.word := by
      rw [abs_of_nonneg (by positivity)]; have : ((bias+p.1 : ℕ) : ℤ) < lim.space := by exact_mod_cast hF
      omega
    have sI : (v 0 +' v 3 +' v 3).Safe lim σ := by
      refine ⟨⟨trivial, trivial, ?_⟩, trivial, ?_⟩
      · simp only [Expr.val, Op.eval, e0, e3]
        rw [abs_of_nonneg (by positivity)]
        have : ((ip+2*c : ℕ) : ℤ) < lim.space := by exact_mod_cast (by omega)
        push_cast at this; omega
      · change |(v 0 +' v 3 +' v 3).val σ| ≤ lim.word
        rw [vI]; exact wI
    have sI1 : (v 0 +' v 3 +' v 3 +' k 1).Safe lim σ := by
      refine ⟨sI, ?_, ?_⟩
      · show ((1 : ℕ) : ℤ) ≤ lim.word
        have : (0:ℤ) ≤ lim.space := hw0
        have : ((ip+2*c+1 : ℕ) : ℤ) < lim.space := by exact_mod_cast hspNN
        push_cast at this; omega
      · change |(v 0 +' v 3 +' v 3 +' k 1).val σ| ≤ lim.word
        rw [vI1]; exact wI1
    have addrI : lim.Addr ((v 0 +' v 3 +' v 3).val σ) := by
      rw [vI]; constructor
      · positivity
      · exact_mod_cast (by omega)
    have addrI1 : lim.Addr ((v 0 +' v 3 +' v 3 +' k 1).val σ) := by
      rw [vI1]; constructor
      · positivity
      · exact_mod_cast hspNN
    have addrA : lim.Addr ((v 2 +' M (v 0 +' v 3 +' v 3)).val σ) := by
      rw [vA]; constructor
      · positivity
      · exact_mod_cast hF
    have sA : (v 2 +' M (v 0 +' v 3 +' v 3)).Safe lim σ := by
      refine ⟨trivial, ⟨sI, addrI⟩, ?_⟩
      simp only [Expr.val, Op.eval] at vA ⊢
      change |σ.loc 2 + σ.mem (((v 0 +' v 3 +' v 3).val σ).toNat)| ≤ lim.word
      have := vA
      change σ.loc 2 + σ.mem (((v 0 +' v 3 +' v 3).val σ).toNat) = _ at this
      rw [this]; exact wA
    have sE : (M (v 0 +' v 3 +' v 3 +' k 1)).Safe lim σ := ⟨sI1, addrI1⟩
    have rI : ((ip+2*c : ℕ) : ℤ) ∈ r := by
      simpa using h1 (2*c) (by omega) (by omega)
    have rI1 : ((ip+2*c+1 : ℕ) : ℤ) ∈ r := by
      have := h1 (2*c+1) (by omega) (by omega)
      push_cast at this ⊢
      rw [show (ip:ℤ)+2*c+1 = ip + (2*c+1) by ring]; exact this
    have hStore := OracleNativeInitializedExec.store (P := P) (d := d) (r := r) (σ := σ)
      (a := v 2 +' M (v 0 +' v 3 +' v 3)) (e := M (v 0 +' v 3 +' v 3 +' k 1)) sA sE addrA
      (by
        refine ⟨trivial, ⟨?_, ?_⟩⟩
        · simp [OracleNativeExpressionReads]
        · show _ ∈ r; rw [vI]; exact rI)
      (by
        refine ⟨by simp [OracleNativeExpressionReads], ?_⟩
        show _ ∈ r; rw [vI1]; exact rI1)
    set σ1 : State := ⟨σ.loc, Function.update σ.mem ((v 2 +' M (v 0 +' v 3 +' v 3)).val σ).toNat
      ((M (v 0 +' v 3 +' v 3 +' k 1)).val σ)⟩ with hσ1
    have e31 : σ1.loc 3 = c := e3
    have sInc : (v 3 +' k 1).Safe lim σ1 := by
      refine ⟨trivial, ?_, ?_⟩
      · show ((1 : ℕ) : ℤ) ≤ lim.word
        have : ((ip+2*c+1 : ℕ) : ℤ) < lim.space := by exact_mod_cast hspNN
        push_cast at this; omega
      · simp only [Expr.val, Op.eval]
        change |σ1.loc 3 + ((1:ℕ):ℤ)| ≤ lim.word
        rw [e31, abs_of_nonneg (by positivity)]
        have : ((ip+2*c+1 : ℕ) : ℤ) < lim.space := by exact_mod_cast hspNN
        push_cast at this ⊢; omega
    have hInc := OracleNativeInitializedExec.set (P := P) (d := d) (σ := σ1) (x := 3)
      (e := v 3 +' k 1) (r := insert ((v 2 +' M (v 0 +' v 3 +' v 3)).val σ) r) sInc (by trivial)
    have hAddrNat : ((v 2 +' M (v 0 +' v 3 +' v 3)).val σ).toNat = bias + p.1 := by
      rw [vA]; simp
    have hMem : σ1.mem = h2ImageMem bias (img.take (c+1)) mem := by
      show Function.update σ.mem _ _ = _
      rw [hAddrNat, vE, List.take_add_one, List.getElem?_eq_getElem hcl]
      simp only [Option.toList_some, h2ImageMem, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rfl
    have hEq : ({ σ1 with loc := Function.update σ1.loc 3 ((v 3 +' k 1).val σ1) } : State) =
        ⟨Function.update (frame [(ip : ℤ),(img.length : ℤ),(bias : ℤ)]) 3 ((c+1 : ℕ) : ℤ),
          h2ImageMem bias (img.take (c+1)) mem⟩ := by
      have hv : (v 3 +' k 1).val σ1 = ((c + 1 : ℕ) : ℤ) := by
        simp [Expr.val, Op.eval, e31]
      rw [hv]
      show State.mk (Function.update (Function.update (frame [(ip : ℤ),(img.length : ℤ),(bias : ℤ)]) 3 (c : ℤ)) 3 _) σ1.mem = _
      rw [hMem, Function.update_idem]
    have hTake : ∀ q ∈ img.take (c+1), ((bias+q.1 : ℕ) : ℤ) ∈ insert ((v 2 +' M (v 0 +' v 3 +' v 3)).val σ) r := by
      intro q hq
      rw [List.take_add_one, List.getElem?_eq_getElem hcl] at hq
      simp only [Option.toList_some, List.mem_append, List.mem_singleton] at hq
      rcases hq with hq | hq
      · exact Set.mem_insert_of_mem _ (h2 q hq)
      · rw [hq, vA]; exact Set.mem_insert _ _
    obtain ⟨r'', t', ht', hRest, hAll⟩ := ih (c+1) (by omega) (insert ((v 2 +' M (v 0 +' v 3 +' v 3)).val σ) r)
      (fun i hi0 hi1 => Set.mem_insert_of_mem _ (h1 i hi0 hi1)) hTake
    rw [← hEq] at hRest
    have hCondS : (v 3 <' v 1).Safe lim σ := ⟨trivial, trivial⟩
    have hCondH : (v 3 <' v 1).Holds σ := by
      simp only [Cond.Holds, Expr.val, e3, e1]; exact_mod_cast hcl
    have h := OracleNativeInitializedExec.whileTrue (P := P) (d := d) hCondS hCondH
      (by simp [OracleNativeConditionReads, OracleNativeExpressionReads])
      (OracleNativeInitializedExec.seq hStore hInc) hRest
    refine ⟨r'', _, ?_, h, hAll⟩
    simp [Cond.cost, Expr.cost]
    omega

theorem frontierH2C5P_write_done : stub_pi% @APSPResearch.Frontier.frontierH2C5P_write.stmt := by
  intro lim P d ip bias mem live img hSeg hLive hBelow hFit hSpace hVal
  have hw0 : (0 : ℤ) ≤ lim.word := by
    have : (0:ℤ) ≤ lim.space := by positivity
    omega
  have hs : (Expr.const 0).Safe lim ⟨frame [(ip : ℤ),(img.length : ℤ),(bias : ℤ)],mem⟩ := by
    show ((0 : ℕ) : ℤ) ≤ lim.word
    simpa using hw0
  obtain ⟨r', t, ht, hL, hAll⟩ := w_loop (P := P) (d := d) hSeg hBelow hFit hSpace hVal
    img.length 0 (by omega) live hLive (by simp)
  have h0 : (⟨Function.update (frame [(ip : ℤ),(img.length : ℤ),(bias : ℤ)]) 3 (((0:ℕ)) : ℤ),
      h2ImageMem bias (img.take 0) mem⟩ : State) =
      { (⟨frame [(ip : ℤ),(img.length : ℤ),(bias : ℤ)],mem⟩ : State) with
        loc := Function.update (frame [(ip : ℤ),(img.length : ℤ),(bias : ℤ)]) 3
          ((Expr.const 0).val ⟨frame [(ip : ℤ),(img.length : ℤ),(bias : ℤ)],mem⟩) } := by
    simp [Expr.val, h2ImageMem]
  have hSet0 := OracleNativeInitializedExec.set (lim := lim) (P := P) (d := d) (x := 3)
    (σ := ⟨frame [(ip : ℤ),(img.length : ℤ),(bias : ℤ)],mem⟩) (e := Expr.const 0) (r := live) hs trivial
  rw [← h0] at hSet0
  have hs2 : (Expr.const 0).Safe lim
      (⟨Function.update (frame [(ip : ℤ),(img.length : ℤ),(bias : ℤ)]) 3 (img.length : ℤ),
        h2ImageMem bias img mem⟩ : State) := by
    show ((0 : ℕ) : ℤ) ≤ lim.word
    simpa using hw0
  have hSet2 := OracleNativeInitializedExec.set (lim := lim) (P := P) (d := d) (x := 0)
    (σ := ⟨Function.update (frame [(ip : ℤ),(img.length : ℤ),(bias : ℤ)]) 3 (img.length : ℤ),
        h2ImageMem bias img mem⟩) (e := Expr.const 0) (r := r') hs2 trivial
  have hExec := OracleNativeInitializedExec.seq hSet0 (OracleNativeInitializedExec.seq hL hSet2)
  refine ⟨_, _, r', ?_, hExec, rfl, hAll⟩
  simp only [h2ImageWriteTime, Expr.cost]; omega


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

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

theorem h2Finish_fillStep {lim : Limits} {P : Program} {d pFill dst n y : ℕ}
    (hFill : P[pFill]? = some fillBody) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hFit : dst+n ≤ lim.space) (hd : d < lim.depth) {σ : State} {args : List Expr}
    (hSafe : ∀ e ∈ args, Expr.Safe lim σ e)
    (hvals : args.map (fun e => Expr.val σ e) = [(dst : ℤ),(n : ℤ),0]) :
    ∃ (σ' : State) (c : ℕ), Exec lim P d (.call pFill args y) σ σ' c ∧
      c ≤ (args.map Expr.cost).sum+2+fillTime n ∧
      (∀ i < n, σ'.mem (dst+i) = 0) ∧ (∀ a, Outside dst n a → σ'.mem a = σ.mem a) ∧
      (∀ i, i ≠ y → σ'.loc i = σ.loc i) := by
  obtain ⟨body,hp,σ1,c,hE,hc,hQ⟩ := fill_meets (d := d+1) (μ := σ.mem) (x := 0) hFill hSpace hFit
  have hE' : Exec lim P (d+1) body ⟨frame (args.map (fun e => Expr.val σ e)),σ.mem⟩ σ1 c := by
    rw [hvals]; exact hE
  refine ⟨_,_,Exec.call hSafe hp hd hE',?_,?_,?_,?_⟩
  · omega
  · intro i hi
    have := hQ.1 i (by simpa using hi)
    simpa using this
  · intro a ha; exact hQ.2 a ha
  · intro i hi; simp [Function.update_of_ne hi]


theorem h2Finish_main {lim : Limits} {P : Program} {d pFill hdr bias stageL width : ℕ}
    {mem : ℕ → ℤ} {live : Set ℤ} (hFill : P[pFill]? = some fillBody) (hd : d+1 < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (h0 : mem hdr = bias) (h4 : mem (hdr+4) = stageL) (h5 : mem (hdr+5) = width)
    (hLive : oracleLightDenseSpan live hdr 6) (hHdr : hdr+6 ≤ bias) (hStage : bias+128 ≤ stageL)
    (hFit : stageL+width ≤ lim.space) :
    ∃ (out : State) (t : ℕ) (live' : Set ℤ), t ≤ h2FinishTime width ∧
      OracleNativeInitializedExec lim P d (h2FinishBody pFill) ⟨frame [(hdr : ℤ)],mem⟩ out t live live' ∧
      out.loc 0 = hdr ∧
      (∀ i < 128, i ≠ 100 → i ≠ 101 → out.mem (bias+i) = 0 ∧ ((bias+i : ℕ) : ℤ) ∈ live') ∧
      (∀ c < width, out.mem (stageL+c) = 0 ∧ ((stageL+c : ℕ) : ℤ) ∈ live') ∧
      (∀ a, (a < bias ∨ a = bias+100 ∨ a = bias+101 ∨ (bias+128 ≤ a ∧ a < stageL) ∨
        stageL+width ≤ a) → out.mem a = mem a) := by
  have hd0 : d < lim.depth := by omega
  set σ0 : State := ⟨frame [(hdr : ℤ)],mem⟩ with hσ0
  have hH : (hdr : ℤ) ∈ live := by simpa using hLive 0 (by norm_num) (by norm_num)
  have hH4 : ((hdr+4 : ℕ) : ℤ) ∈ live := by simpa using hLive 4 (by norm_num) (by norm_num)
  have hH5 : ((hdr+5 : ℕ) : ℤ) ∈ live := by simpa using hLive 5 (by norm_num) (by norm_num)
  have hW : (128 : ℤ) ≤ lim.word := by
    have : (128 : ℤ) ≤ lim.space := by omega
    omega
  have hSp : (bias : ℤ) + 128 ≤ lim.space := by omega
  -- first fill
  obtain ⟨σ1,c1,hE1,hc1,hz1,ho1,hl1⟩ := h2Finish_fillStep (pFill := pFill) (dst := bias) (n := 100)
    (y := 1) hFill hSpace (by omega) hd0 (σ := σ0) (args := [M (v 0),k 100,k 0]) (by
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;>
        simp [Expr.Safe, Expr.val, σ0, frame, Limits.Addr] <;> omega) (by
      simp [Expr.val, σ0, frame, h0])
  have hL1 : σ1.loc 0 = hdr := by rw [hl1 0 (by norm_num)]; simp [σ0, frame]
  have hM1 : ∀ a, a < bias → σ1.mem a = mem a := fun a ha => ho1 a (Or.inl ha)
  obtain ⟨σ2,c2,hE2,hc2,hz2,ho2,hl2⟩ := h2Finish_fillStep (pFill := pFill) (dst := bias+102)
    (n := 26) (y := 1) hFill hSpace (by omega) hd0 (σ := σ1) (args := [M (v 0) +' k 102,k 26,k 0]) (by
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;>
        simp [Expr.Safe, Expr.val, hL1, frame, Limits.Addr, abs_le, hM1 hdr (by omega), h0] <;> omega) (by
      simp [Expr.val, hL1, frame, hM1 hdr (by omega), h0])
  have hL2 : σ2.loc 0 = hdr := by rw [hl2 0 (by norm_num)]; exact hL1
  have hM2 : ∀ a, a < bias → σ2.mem a = mem a := fun a ha => by
    rw [ho2 a (Or.inl (by omega))]; exact hM1 a ha
  have hT4 : ((hdr : ℤ)+4).toNat = hdr+4 := by omega
  have hT5 : ((hdr : ℤ)+5).toNat = hdr+5 := by omega
  obtain ⟨σ3,c3,hE3,hc3,hz3,ho3,hl3⟩ := h2Finish_fillStep (pFill := pFill) (dst := stageL)
    (n := width) (y := 1) hFill hSpace hFit hd0 (σ := σ2)
    (args := [M (v 0 +' k 4),M (v 0 +' k 5),k 0]) (by
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;>
        simp [Expr.Safe, Expr.val, hL2, frame, Limits.Addr, abs_le, hT4, hT5, hM2 (hdr+4) (by omega),
          hM2 (hdr+5) (by omega), h4, h5] <;> omega) (by
      simp [Expr.val, hL2, frame, hT4, hT5, hM2 (hdr+4) (by omega), hM2 (hdr+5) (by omega), h4, h5])
  have hL3 : σ3.loc 0 = hdr := by rw [hl3 0 (by norm_num)]; exact hL2
  have hM3 : ∀ a, a < bias → σ3.mem a = mem a := fun a ha => by
    rw [ho3 a (Or.inl (by omega))]; exact hM2 a ha
  obtain ⟨r1,hI1,hW1⟩ := oracleLightFillCall_initialized (r := live) hFill hE1
    (by intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl <;> simp [OracleNativeExpressionReads, Expr.val, σ0, frame, hH])
  have hk1 := hI1.keeps
  have hH4' : (hdr : ℤ)+4 ∈ live := by exact_mod_cast hH4
  have hH5' : (hdr : ℤ)+5 ∈ live := by exact_mod_cast hH5
  obtain ⟨r2,hI2,hW2⟩ := oracleLightFillCall_initialized (r := r1) hFill hE2
    (by intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl <;>
          simp [OracleNativeExpressionReads, Expr.val, hL1, frame, hk1 hH])
  have hk2 := hI2.keeps
  obtain ⟨r3,hI3,hW3⟩ := oracleLightFillCall_initialized (r := r2) hFill hE3
    (by intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl <;>
          simp [OracleNativeExpressionReads, Expr.val, hL2, frame, hT4, hT5,
            hk2 (hk1 hH4'), hk2 (hk1 hH5')])
  have hk3 := hI3.keeps
  have hv1 : ([M (v 0),k 100,k 0].map (fun e => Expr.val σ0 e)) = [(bias : ℤ),100,0] := by
    simp [Expr.val, σ0, frame, h0]
  have hv2 : ([M (v 0) +' k 102,k 26,k 0].map (fun e => Expr.val σ1 e)) =
      [((bias+102 : ℕ) : ℤ),26,0] := by
    simp [Expr.val, hL1, frame, hM1 hdr (by omega), h0]
  have hv3 : ([M (v 0 +' k 4),M (v 0 +' k 5),k 0].map (fun e => Expr.val σ2 e)) =
      [(stageL : ℤ),(width : ℤ),0] := by
    simp [Expr.val, hL2, frame, hT4, hT5, hM2 (hdr+4) (by omega), hM2 (hdr+5) (by omega), h4, h5]
  rw [hv1] at hW1
  rw [hv2] at hW2
  rw [hv3] at hW3
  refine ⟨⟨Function.update σ3.loc 0 (Expr.val σ3 (v 0)),σ3.mem⟩,
    c1+(c2+(c3+((v 0).cost+1))),r3,?_,?_,?_,?_,?_,?_⟩
  · simp [fillTime, h2FinishTime, Expr.cost] at hc1 hc2 hc3 ⊢
    omega
  · exact .seq hI1 (.seq hI2 (.seq hI3 (.set trivial trivial)))
  · simp [Expr.val, hL3]
  · intro i hi h100 h101
    have hm : σ3.mem (bias+i) = (if i < 100 then σ1.mem (bias+i) else σ2.mem (bias+i)) := by
      rw [ho3 _ (by omega)]
      split_ifs with h
      · rw [ho2 _ (by omega)]
      · rfl
    by_cases h : i < 100
    · refine ⟨?_,?_⟩
      · rw [hm, if_pos h]; exact hz1 i h
      · exact hk3 (hk2 (by simpa [frame] using hW1 i (by omega) (by simpa [frame] using h)))
    · refine ⟨?_,?_⟩
      · rw [hm, if_neg h]
        have := hz2 (i-102) (by omega)
        rwa [show bias+102+(i-102) = bias+i by omega] at this
      · have := hW2 (i-102) (by omega) (by simp only [frame]; norm_num; omega)
        have e : (((bias+102 : ℕ) : ℤ)+(((i-102 : ℕ)) : ℤ)) = ((bias+i : ℕ) : ℤ) := by
          push_cast [Nat.cast_sub (by omega : 102 ≤ i)]; ring
        simp only [frame] at this
        exact hk3 (by simpa [e] using this)
  · intro c hc
    refine ⟨hz3 c hc,?_⟩
    simpa [frame] using hW3 c (by omega) (by simpa [frame] using hc)
  · intro a ha
    simp only
    rw [ho3 a (by omega), ho2 a (by omega), ho1 a (by omega)]

theorem frontierH2C5B_finish_done : stub_pi% @APSPResearch.Frontier.frontierH2C5B_finish.stmt :=
  @h2Finish_main

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2-bank builder: sub-skeleton of `frontierL2P_build`

The generic H2 pieces are reused as they are: the staging step
`H2QS.frontierH2Q2_stage_done` (format E2 → C), the tile stage `frontierH2C5Q_tiles_done`
(format C → D), the image writer `frontierH2C5P_write_done` and the zero fill
`frontierH2C5B_finish_done`.

## Code shape

The builder body, with frame `slabArgVals x hp fr₀ ++ [stop]` (register 13 is `stop`):

```
emit [v 0, …, v 13] at stop              -- the 14-word pass context (as in H1)
.call pLay  [k 0, v 13, v 13 +' k 14] 14  -- B1: returns the layout record `lay`
.call pRest [k 0, v 14, M (v 14)] 15      -- B2/B3 ⋙ stage ⋙ tiles: returns the tile record r'
.call pFin  [v 15 +' k 1, v 14 +' k 3] 16 -- image write, zero fill, copy the tile header
.set 0 (v 14 +' k 1)                      -- rec = lay+1
```

The record `lay` of B1 (11 words, all live):
`[fr₁, hdr, ragged, ·,·,·,·,·,·, lengths, stop]`. So `rec = lay+1` holds `[hdr,ragged]`, and the six
cells `rec+2 … rec+7` receive the copy of the first six tile header words at the end.

## Stages

`L2Stage Pre Post` is `H2QStage` without the ordinal: frame `[0,r,fr]`, the record `r'` with
`mem r' = fr'`, cells below `fr` kept, allocation in `[fr,fr+need.cells)`, clock `h2Clock K N g`.
The predicates take ghost data `L2Ghost` (the slab free pointer `fr₀`, the plan end `stop` and the
layout record `lay`), which no register carries. `L2Stage.seq` is proved.

## Parts

* `frontierL2Bd_lay` (B1 code, M/L): `l2Start ps → L2Laid ps`. Writes the low workspace header
  (`oracleLightLowWorkspaceHeader_ends`) at `hdr`, the lengths array `l2Active`, zero-fills the ragged
  region, picks a layout satisfying `L2BLayout`, and writes the record. Clock: `jobs+packed` work,
  inside `h2Clock` by `frontierL2Bd_widthEnv`.
  It decides the tile jobs `T`, writes format E2
  (`H2QDenseIn2`: dense `A`/`B` panels, requests and offsets, spec words), and proves `L2Facts`
  (contributions sum to `l2RaggedValue`, layout, word bounds, budget).
* `frontierL2Bd_widthEnv` (B4 math, S/M): `l2WidthMax ≤ C·(h2Env+1)` on `h2Regular` parameters.
  Used by B1 (and by B2/B3); not used by the composition.
* `frontierL2Bd_laidTransport` (S): `L2LaidAt` only reads cells below `lay+11` and grows with `live`.
* `frontierL2Bd_fin` (glue, M): the final body: image write, zero fill, header copy give `L2BBuilt`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## Stages with ghost data -/

/-- Ghost data of one builder call: the slab free pointer `fr₀`, the plan end `stop` (the pass
context is at `stop`) and the record `lay` of the layout stage. -/
structure L2Ghost where
  fr₀ : ℕ
  stop : ℕ
  lay : ℕ

abbrev L2Pred : Type :=
  ∀ (_lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (_hn : 0 < x.n)
    (_source : ℕ → ℤ) (_plan : Plan x hp) (_gh : L2Ghost), (ℕ → ℤ) → Set ℤ → ℕ → ℕ → Prop

/-- A stage with frame `[0,r,fr]`: `H2QStage` without the ordinal, with ghost data. -/
structure L2Stage (Pre Post : L2Pred) where
  lib : ℕ → Program
  entry : ℕ
  K : ℕ
  N : ℕ
  g : List ℕ → ℕ
  need : List ℕ → Need
  need_poly : PolyNeedN need
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (gh : L2Ghost) (mem : ℕ → ℤ) (live : Set ℤ) (r fr : ℕ),
    Pre lim x hp hn source plan gh mem live r fr →
    (need (foldedScratchOracleTask.pars x)).Ok lim fr d →
    ∃ body, P[base+entry]? = some body ∧
      ∃ (out : State) (t : ℕ) (live' : Set ℤ) (r' fr' : ℕ),
        t ≤ h2Clock K N g (foldedScratchOracleTask.pars x) ∧
        OracleNativeInitializedExec lim P d body ⟨frame [0,(r : ℤ),(fr : ℤ)],mem⟩ out t live live' ∧
        out.loc 0 = (r' : ℤ) ∧ fr ≤ r' ∧ r' < fr' ∧
        fr' ≤ fr+(need (foldedScratchOracleTask.pars x)).cells ∧
        out.mem r' = (fr' : ℤ) ∧ ((r' : ℕ) : ℤ) ∈ live' ∧ (∀ z < fr, out.mem z = mem z) ∧
        Post lim x hp hn source plan gh out.mem live' r' fr'

section Seq

variable {Pre Mid Post : L2Pred}

def L2Stage.seqLib (S : L2Stage Pre Mid) (T : L2Stage Mid Post) (base : ℕ) : Program :=
  [h2QSeqBody (base+1+S.entry) (base+1+(S.lib (base+1)).length+T.entry)] ++ S.lib (base+1) ++
    T.lib (base+1+(S.lib (base+1)).length)

def L2Stage.seqNeed (S : L2Stage Pre Mid) (T : L2Stage Mid Post) (pars : List ℕ) : Need :=
  { word := max (S.need pars).word (T.need pars).word,
    cells := (S.need pars).cells+(T.need pars).cells,
    depth := max (S.need pars).depth (T.need pars).depth+1 }

theorem L2Stage.seqNeed_poly (S : L2Stage Pre Mid) (T : L2Stage Mid Post) :
    PolyNeedN (S.seqNeed T) := by
  obtain ⟨s₁,k₁,h₁⟩ := S.need_poly
  obtain ⟨s₂,k₂,h₂⟩ := T.need_poly
  refine ⟨max s₁ s₂+1,max k₁ k₂,fun pars => ?_⟩
  have m₁ := polyBound_mono (le_max_left s₁ s₂) (le_max_left k₁ k₂) pars
  have m₂ := polyBound_mono (le_max_right s₁ s₂) (le_max_right k₁ k₂) pars
  have hs := h2Q_polyBound_succ (max s₁ s₂) (max k₁ k₂) pars
  have hp := h2Q_polyBound_pos (max s₁ s₂) (max k₁ k₂) pars
  obtain ⟨a₁,b₁,c₁⟩ := h₁ pars
  obtain ⟨a₂,b₂,c₂⟩ := h₂ pars
  refine ⟨?_,?_,?_⟩ <;> simp only [L2Stage.seqNeed] <;> omega

theorem L2Stage.seqLib_installed (S : L2Stage Pre Mid) (T : L2Stage Mid Post) {P : Program}
    {base : ℕ} (h : Installed P base (S.seqLib T base)) :
    P[base+0]? = some (h2QSeqBody (base+1+S.entry) (base+1+(S.lib (base+1)).length+T.entry)) ∧
    Installed P (base+1) (S.lib (base+1)) ∧
    Installed P (base+1+(S.lib (base+1)).length) (T.lib (base+1+(S.lib (base+1)).length)) := by
  refine ⟨?_,?_,?_⟩
  · have := h 0 (by simp [L2Stage.seqLib])
    rw [this]; simp [L2Stage.seqLib]
  · intro i hi
    have := h (1+i) (by simp [L2Stage.seqLib]; omega)
    rw [← Nat.add_assoc] at this
    rw [this,L2Stage.seqLib,List.append_assoc,List.getElem?_append_right (by simp)]
    simp only [List.length_singleton,Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left hi]
  · intro i hi
    have := h (1+(S.lib (base+1)).length+i) (by simp [L2Stage.seqLib]; omega)
    rw [show base+(1+(S.lib (base+1)).length+i) = base+1+(S.lib (base+1)).length+i by omega] at this
    rw [this,L2Stage.seqLib,List.getElem?_append_right (by simp; omega)]
    simp only [List.length_append,List.length_singleton]
    congr 1
    omega

set_option maxHeartbeats 1000000 in
/-- (glue) Sequential composition of two stages. -/
def L2Stage.seq (S : L2Stage Pre Mid) (T : L2Stage Mid Post) : L2Stage Pre Post where
  lib := S.seqLib T
  entry := 0
  K := S.K+T.K+20
  N := max S.N T.N
  g pars := h2Clock S.K S.N S.g pars+h2Clock T.K T.N T.g pars+20
  need := S.seqNeed T
  need_poly := S.seqNeed_poly T
  spec base P hInst lim d x _ hp hn source plan gh mem live r fr hPre hNeed := by
    obtain ⟨hBodyP,hInstS,hInstT⟩ := S.seqLib_installed T hInst
    have hW := hNeed.word
    have hC := hNeed.cells
    have hSp := hNeed.space
    have hD := hNeed.depth
    simp only [L2Stage.seqNeed] at hW hC hD
    have hSNeed : (S.need (foldedScratchOracleTask.pars x)).Ok lim fr (d+1) :=
      ⟨le_trans (by exact_mod_cast le_max_left _ _) hW,by omega,hSp,by omega⟩
    obtain ⟨body₁,hBody₁,out₁,t₁,live₁,r₁,fr₁,ht₁,hExec₁,hRet₁,hFr₁,hR₁,hFr₁',hRec₁,hLive₁,hKeep₁,
      hPost₁⟩ := S.spec (base+1) P hInstS lim (d+1) x hp hn source plan gh mem live r fr hPre hSNeed
    have hTNeed : (T.need (foldedScratchOracleTask.pars x)).Ok lim fr₁ (d+1) :=
      ⟨le_trans (by exact_mod_cast le_max_right _ _) hW,by omega,hSp,by omega⟩
    obtain ⟨body₂,hBody₂,out₂,t₂,live₂,r₂,fr₂,ht₂,hExec₂,hRet₂,hFr₂,hR₂,hFr₂',hRec₂,hLive₂,hKeep₂,
      hPost₂⟩ := T.spec _ P hInstT lim (d+1) x hp hn source plan gh out₁.mem live₁ r₁ fr₁ hPost₁
        hTNeed
    let σ₀ : State := ⟨frame [0,(r : ℤ),(fr : ℤ)],mem⟩
    let σ₁ : State := ⟨Function.update σ₀.loc 3 (out₁.loc 0),out₁.mem⟩
    let σ₂ : State := ⟨Function.update σ₁.loc 4 (out₂.loc 0),out₂.mem⟩
    have hE1 : OracleNativeInitializedExec lim P d (.call (base+1+S.entry) [v 0,v 1,v 2] 3) σ₀ σ₁
        (3+2+t₁) live live₁ := by
      refine .call (by simp [Expr.Safe]) (by simp [OracleNativeExpressionReads]) hBody₁ (by omega) ?_
      exact hExec₁
    have hLoc3 : σ₁.loc 3 = r₁ := by simp [σ₁,hRet₁]
    have hLoc0 : σ₁.loc 0 = 0 := by simp [σ₁,σ₀]
    have hE2 : OracleNativeInitializedExec lim P d
        (.call (base+1+(S.lib (base+1)).length+T.entry) [v 0,v 3,M (v 3)] 4) σ₁ σ₂
        ((([v 0,v 3,M (v 3)] : List Expr).map Expr.cost).sum+2+t₂) live₁ live₂ := by
      refine .call ?_ ?_ hBody₂ (show d < lim.depth by omega) ?_
      · intro e he
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
        rcases he with rfl|rfl|rfl <;>
          simp [Expr.Safe,Expr.val,Limits.Addr,hLoc3] <;> omega
      · intro e he
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
        rcases he with rfl|rfl|rfl <;>
          simp [OracleNativeExpressionReads,Expr.val,hLoc3]
        exact hLive₁
      · have hArgs : ([v 0,v 3,M (v 3)] : List Expr).map (·.val σ₁) =
            [0,(r₁ : ℤ),(fr₁ : ℤ)] := by
          simp only [List.map_cons,List.map_nil,Expr.val,hLoc3,hLoc0]
          change [0,(r₁ : ℤ),out₁.mem (r₁ : ℤ).toNat] = _
          rw [Int.toNat_natCast,hRec₁]
        rw [hArgs]
        exact hExec₂
    have hE3 : OracleNativeInitializedExec lim P d (.set 0 (v 4)) σ₂
        { σ₂ with loc := Function.update σ₂.loc 0 ((v 4).val σ₂) } (1+1) live₂ live₂ :=
      .set (by simp [Expr.Safe]) (by simp [OracleNativeExpressionReads])
    refine ⟨_,hBodyP,_,_,live₂,r₂,fr₂,?_,.seq hE1 (.seq hE2 hE3),?_,by omega,hR₂,
      by simp only [L2Stage.seqNeed]; omega,hRec₂,hLive₂,?_,hPost₂⟩
    · have hc : (([v 0,v 3,M (v 3)] : List Expr).map Expr.cost).sum ≤ 10 := by simp [Expr.cost]
      have := h2Clock_add S.K S.N T.K T.N 20 S.g T.g (foldedScratchOracleTask.pars x)
      change _ ≤ h2Clock (S.K+T.K+20) (max S.N T.N)
        (fun pars => h2Clock S.K S.N S.g pars+h2Clock T.K T.N T.g pars+20) (foldedScratchOracleTask.pars x)
      omega
    · simp [σ₂,σ₁,hRet₂,Expr.val]
    · intro z hz
      change out₂.mem z = mem z
      rw [hKeep₂ z (by omega)]
      exact hKeep₁ z hz

end Seq

/-! ## The layout record (B1) -/

/-- The facts of B1 at the layout record `lay`: the stage input and the pass context at `stop`,
the record `[·,hdr,ragged,·,·,·,·,·,·,lengths,stop]` (live), the zeroed ragged region and the
layout facts `L2BLayout` with `rec = lay+1`. Every cell it reads is below `lay+11`. -/
def L2LaidAt (ps : PlanStage) (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)
    (source : ℕ → ℤ) (plan : Plan x hp) (gh : L2Ghost) (mem : ℕ → ℤ) (live : Set ℤ) (lay : ℕ) :
    Prop :=
  StageInput ps x hp lim source mem live gh.fr₀ plan gh.stop ∧
  Seg mem gh.stop (passContext x hp gh.fr₀ gh.stop) ∧ oracleLightDenseSpan live gh.stop 14 ∧
  gh.stop+14 ≤ lay ∧ oracleLightDenseSpan live lay 11 ∧
  ∃ hdr ragged lengths : ℕ,
    mem (lay+1) = hdr ∧ mem (lay+2) = ragged ∧ mem (lay+9) = lengths ∧ mem (lay+10) = gh.stop ∧
    gh.stop+14 ≤ hdr ∧ gh.stop+14 ≤ ragged ∧ gh.stop+14 ≤ lengths ∧
    ragged+l2Packed x hp plan ≤ lay+1 ∧
    (∀ c < l2Packed x hp plan, mem (ragged+c) = 0) ∧
    L2BLayout x hp plan lim mem live hdr ragged lengths (lay+1)

/-- `L2LaidAt` does not read the six reserved cells `lay+3 … lay+8`. -/
theorem l2LaidAt_transport' {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p]
    {hp : 0 < x.p} {source : ℕ → ℤ} {plan : Plan x hp} {gh : L2Ghost} {mem mem' : ℕ → ℤ}
    {live live' : Set ℤ} {lay : ℕ} (h : L2LaidAt ps lim x hp source plan gh mem live lay)
    (hSame : ∀ z < lay+11, (z < lay+3 ∨ lay+9 ≤ z) → mem' z = mem z) (hLive : live ⊆ live') :
    L2LaidAt ps lim x hp source plan gh mem' live' lay := by
  obtain ⟨hIn,hCtx,hCtxL,hStopLay,hLayL,hdr,ragged,lengths,h1,h2,h9,h10,hs1,hs2,hs3,hRag,hZero,hL⟩ := h
  have hSpan {b n : ℤ} (hs : oracleLightDenseSpan live b n) : oracleLightDenseSpan live' b n :=
    fun i h1 h2 => hLive (hs i h1 h2)
  have hS (z : ℕ) (hz : z < lay+11) (hz' : z < lay+3 ∨ lay+9 ≤ z) : mem' z = mem z := hSame z hz hz'
  dsimp only [L2BLayout] at hL
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14⟩ := hL
  refine ⟨h1_stageInput_transport hIn (fun z hz _ => hS z (by omega) (by omega)) hLive,?_,hSpan hCtxL,hStopLay,
    hSpan hLayL,hdr,ragged,lengths,by rw [hS _ (by omega) (by omega)]; exact h1,by rw [hS _ (by omega) (by omega)]; exact h2,
    by rw [hS _ (by omega) (by omega)]; exact h9,by rw [hS _ (by omega) (by omega)]; exact h10,hs1,hs2,hs3,hRag,
    fun c hc => by rw [hS _ (by omega) (by omega)]; exact hZero c hc,?_⟩
  · intro i hi
    have : i < 14 := by simpa [passContext,slabArgVals,foldedScratchOracleTask] using hi
    rw [hS _ (by omega) (by omega)]
    exact hCtx i hi
  · dsimp only [L2BLayout]
    refine ⟨a1,a2,a3,a4,a5,fun i hi => ?_,hSpan a7,hSpan a8,hSpan a9,fun j hj => ?_,a11,a12,a13,a14⟩
    · have : i < 7 := by simpa [oracleLightLowWorkspaceHeader] using hi
      rw [hS _ (by omega) (by omega)]
      exact a6 i hi
    · rw [hS _ (by omega) (by omega)]
      exact a10 j hj


/-- (S) `L2LaidAt` only reads cells below `lay+11` and grows with `live`. -/
theorem frontierL2Bd_laidTransport {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p]
    {hp : 0 < x.p} {source : ℕ → ℤ} {plan : Plan x hp} {gh : L2Ghost} {mem mem' : ℕ → ℤ}
    {live live' : Set ℤ} {lay : ℕ} (h : L2LaidAt ps lim x hp source plan gh mem live lay)
    (hSame : ∀ z < lay+11, mem' z = mem z) (hLive : live ⊆ live') :
    L2LaidAt ps lim x hp source plan gh mem' live' lay :=
  l2LaidAt_transport' h (fun z hz _ => hSame z hz) hLive

/-! ## Stage predicates -/

/-- Precondition of B1: frame `[0,stop,stop+14]`, the pass context at `stop`. -/
def l2Start (ps : PlanStage) : L2Pred := fun lim x _ hp _ source plan gh mem live r fr =>
  r = gh.stop ∧ fr = r+14 ∧ StageInput ps x hp lim source mem live gh.fr₀ plan gh.stop ∧
  Seg mem gh.stop (passContext x hp gh.fr₀ gh.stop) ∧ oracleLightDenseSpan live gh.stop 14

/-- Postcondition of B1: the layout facts at its own record. -/
def L2Laid (ps : PlanStage) : L2Pred := fun lim x _ hp _ source plan gh mem live r fr =>
  L2LaidAt ps lim x hp source plan gh mem live r ∧ r+11 ≤ fr

/-- Precondition of B2/B3: the layout record is the ghost `lay`. -/
def L2DPre (ps : PlanStage) : L2Pred := fun lim x _ hp _ source plan gh mem live r fr =>
  r = gh.lay ∧ L2LaidAt ps lim x hp source plan gh mem live r ∧ r+11 ≤ fr

/-- The memory-free facts that B2/B3 prove about the jobs `T` (the analogue of `H2QFacts2`): the
staging array of width `l2Packed` at `stage`, the raw cells that the dispatcher tracks, the
contribution identity (every ragged value is the sum of the job contributions at its cell), the
target word bound and the budget. -/
def L2Facts (B : H2QBudget) (T : H2QTiles) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)
    (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) : Prop :=
  12 ≤ T.w ∧ T.w ≤ h2WMax B.W (foldedScratchOracleTask.pars x) ∧ T.width = l2Packed x hp plan ∧
  128 ≤ T.stage ∧ (T.stage : ℤ)+T.width < (2 : ℤ)^(T.w-1) ∧
  (∀ z ∈ h2JobCells T.jobs T.total T.base, 128 ≤ z ∧ z ∉ h2Tracked T.stage T.width) ∧
  (∀ j < T.total, ∀ z ∈ h2PreparedCells (T.jobs j) (T.base+11*j),
    128 ≤ z ∧ (z : ℤ) ∉ h2Tracked T.stage T.width) ∧
  (∀ j < T.total, ∀ i < (T.jobs j).b.count,
    (T.jobs j).scatter.base+(T.jobs j).request i ∈ h2Tracked T.stage T.width) ∧
  SelectorTileScheduledLayout T.jobs T.base T.total (h2Tracked T.stage T.width) ∧
  (∀ c < T.width, ∑ j ∈ Finset.range T.total, (T.jobs j).contribution ((T.stage : ℤ)+c) =
    l2RaggedValue x hp hn source plan c) ∧
  (∀ c < T.width, h2QSigned T.w (l2RaggedValue x hp hn source plan c)) ∧
  7+(∑ j ∈ Finset.range T.total, selectorBatchDispatchCharge (T.jobs j).b.count (T.jobs j).fuel) ≤
    h2Clock B.KB B.NB B.gB (foldedScratchOracleTask.pars x) ∧
  h2QTileTime T ≤ h2Clock B.KB B.NB B.gB (foldedScratchOracleTask.pars x) ∧
  T.width ≤ h2Clock B.KB B.NB B.gB (foldedScratchOracleTask.pars x) ∧
  h2QTileCells T ≤ B.R (foldedScratchOracleTask.pars x)

/-- Postcondition of B2/B3: format E2 for jobs `T` with the L2 facts, the clock and space of the
staging step, and the layout facts carried at `lay`. -/
def L2Densed (ps : PlanStage) (B : H2QBudget) : L2Pred := fun lim x _ hp hn source plan gh mem live r fr =>
  L2LaidAt ps lim x hp source plan gh mem live gh.lay ∧ gh.lay+11 ≤ r ∧
  ∃ T : H2QTiles, H2QDenseIn2 B.menu T lim mem live r fr ∧ L2Facts B T x hp hn source plan ∧
    h2QDenseTime T ≤ h2Clock B.KB B.NB B.gB (foldedScratchOracleTask.pars x) ∧
    T.org+T.hi ≤ fr+B.R (foldedScratchOracleTask.pars x)

/-- After the staging step: format C. -/
def L2Routed (ps : PlanStage) (B : H2QBudget) : L2Pred := fun lim x _ hp hn source plan gh mem live r fr =>
  L2LaidAt ps lim x hp source plan gh mem live gh.lay ∧ gh.lay+11 ≤ r ∧
  ∃ T : H2QTiles, H2QTileIn B.menu T lim mem live r fr ∧ L2Facts B T x hp hn source plan

/-- After the tile stage: format D. -/
def L2Imaged (ps : PlanStage) (B : H2QBudget) : L2Pred := fun lim x _ hp hn source plan gh mem live r _ =>
  L2LaidAt ps lim x hp source plan gh mem live gh.lay ∧ gh.lay+11 ≤ r ∧
  ∃ T : H2QTiles, H2QTileOut T lim mem live r ∧ L2Facts B T x hp hn source plan

/-! ## The parts -/

set_option linter.unusedVariables false in
/-- (B1 code, M/L) The layout stage. -/
def frontierL2Bd_lay.stmt (ps : PlanStage) (_ : Nonempty (L2Stage (l2Start ps) (L2Laid ps))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (B2+B3, XL) The jobs and format E2. -/
def frontierL2Bd_dense.stmt (ps : PlanStage) (_ :
    ∃ B : H2QBudget, Nonempty (L2Stage (L2DPre ps) (L2Densed ps B))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (B4 math, S/M) The ragged width bound inside the H2 envelope (compare
`frontierH2C5B_widthEnv`). Not used by the composition. -/
def frontierL2Bd_widthEnv.stmt (pairC : ℕ) (_ : ∃ C N : ℕ, ∀ pars, h2Regular N pars →
    l2WidthMax pairC pars ≤ C*(h2Env pars+1)) :
    Prop := True

/-! ## The final body -/

/-- Arguments `[hdrD,dst]`: the tile header `hdrD = r'+1` (format D) and `dst = rec+2`. Writes the
image, zero-fills the raw control cells and the staging array, and copies the first six header
words to `dst`. -/
def l2FinBody (pWrite pFinish : ℕ) : Stmt :=
  .call pWrite [M (v 0 +' k 6),M (v 0 +' k 7),M (v 0)] 2 ;;
  .call pFinish [v 0] 2 ;;
  .store (v 1) (M (v 0)) ;;
  .store (v 1 +' k 1) (M (v 0 +' k 1)) ;;
  .store (v 1 +' k 2) (M (v 0 +' k 2)) ;;
  .store (v 1 +' k 3) (M (v 0 +' k 3)) ;;
  .store (v 1 +' k 4) (M (v 0 +' k 4)) ;;
  .store (v 1 +' k 5) (M (v 0 +' k 5)) ;;
  .set 0 (k 0)

/-- Clock of the final body for jobs `T`. -/
def l2FinTime (T : H2QTiles) : ℕ := h2ImageWriteTime (T.hi-T.lo+2)+h2FinishTime T.width+200

/-- `L2BBuilt` is monotone in the width bound and the dispatcher steps. -/
theorem L2BBuilt.mono {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {lim : Limits} {mem : ℕ → ℤ} {live : Set ℤ}
    {stop rec wMax steps wMax' steps' : ℕ}
    (h : L2BBuilt x hp hn source plan lim mem live stop rec wMax steps)
    (hw : wMax ≤ wMax') (hs : steps ≤ steps') :
    L2BBuilt x hp hn source plan lim mem live stop rec wMax' steps' := by
  obtain ⟨hdr,ragged,lengths,h1,h2,h3,h4,h5,h6,h7,hT⟩ := h
  obtain ⟨w,V,bias,lower,bound,total,jobs,base,stage,init,hw1,hw12,hwMax,hT'⟩ := hT
  refine ⟨hdr,ragged,lengths,h1,h2,h3,h4,h5,h6,h7,w,V,bias,lower,bound,total,jobs,base,stage,init,
    hw1,hw12,hwMax.trans hw,?_⟩
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20⟩ := hT'
  exact ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20.trans hs⟩

/-- Memory after copying the first `k` header words from `src` to `dst`. -/
def l2CopyMem (μ : ℕ → ℤ) (src dst k : ℕ) : ℕ → ℤ :=
  fun z => if dst ≤ z ∧ z < dst+k then μ (src+(z-dst)) else μ z

theorem l2CopyMem_zero (μ : ℕ → ℤ) (src dst : ℕ) : l2CopyMem μ src dst 0 = μ := by
  funext z; simp [l2CopyMem]

theorem l2CopyMem_succ (μ : ℕ → ℤ) {src dst k : ℕ} (h : dst+6 ≤ src) (hk : k < 6) :
    Function.update (l2CopyMem μ src dst k) (dst+k) (l2CopyMem μ src dst k (src+k)) =
      l2CopyMem μ src dst (k+1) := by
  funext z
  by_cases hz : z = dst+k
  · subst hz
    simp only [Function.update_self,l2CopyMem]
    rw [if_neg (by omega),if_pos (by omega)]
    congr 1; omega
  · rw [Function.update_of_ne hz]
    simp only [l2CopyMem]
    by_cases h1 : dst ≤ z ∧ z < dst+k
    · rw [if_pos h1,if_pos (by omega)]
    · rw [if_neg h1,if_neg (by omega)]

/-- One copy store. -/
theorem l2CopyStep {lim : Limits} {P : Program} {d : ℕ} {σ : State} {r : Set ℤ}
    {μ : ℕ → ℤ} {src dst k : ℕ} (a e : Expr) (h : dst+6 ≤ src) (hk : k < 6)
    (hMem : σ.mem = l2CopyMem μ src dst k)
    (ha : a.Safe lim σ) (haV : a.val σ = ((dst+k : ℕ) : ℤ)) (hRa : OracleNativeExpressionReads σ r a)
    (he : e.Safe lim σ) (heV : e.val σ = σ.mem (src+k)) (hRe : OracleNativeExpressionReads σ r e)
    (hDst : dst+k < lim.space) :
    OracleNativeInitializedExec lim P d (.store a e) σ ⟨σ.loc,l2CopyMem μ src dst (k+1)⟩
      (a.cost+e.cost+1) r (insert ((dst+k : ℕ) : ℤ) r) := by
  have hA : lim.Addr (a.val σ) := by
    rw [haV]; exact ⟨by omega,by exact_mod_cast hDst⟩
  have hE := OracleNativeInitializedExec.store (P := P) (d := d) (r := r) ha he hA hRa hRe
  rw [haV] at hE
  convert hE using 2
  rw [heV,hMem,Int.toNat_natCast,l2CopyMem_succ μ h hk]

/-- The copy store `mem[v1+i] := mem[v0+i]`. -/
theorem l2CopyStoreK {lim : Limits} {P : Program} {d : ℕ} {σ : State} {r : Set ℤ}
    {μ : ℕ → ℤ} {src dst i : ℕ} (h : dst+6 ≤ src) (hi : i < 6) (hMem : σ.mem = l2CopyMem μ src dst i)
    (h0 : σ.loc 0 = src) (h1 : σ.loc 1 = dst) (hR : ((src+i : ℕ) : ℤ) ∈ r)
    (hFit : src+6 ≤ lim.space) (hW : (lim.space : ℤ) ≤ lim.word) :
    OracleNativeInitializedExec lim P d (.store (v 1 +' k i) (M (v 0 +' k i))) σ
      ⟨σ.loc,l2CopyMem μ src dst (i+1)⟩ ((v 1 +' k i).cost+(M (v 0 +' k i)).cost+1) r
      (insert ((dst+i : ℕ) : ℤ) r) := by
  refine l2CopyStep _ _ h hi hMem ?_ ?_ (by simp [OracleNativeExpressionReads]) ?_ ?_ ?_ (by omega)
  · simp [Expr.Safe,Expr.val,Op.eval,h1]
    rw [abs_of_nonneg (by omega)]; omega
  · simp [Expr.val,Op.eval,h1]
  · simp [Expr.Safe,Expr.val,Op.eval,Limits.Addr,h0]
    refine ⟨by rw [abs_of_nonneg (by omega)]; omega,by omega,by omega⟩
  · simp only [Expr.val,Op.eval,h0]
    congr 1
  · simp only [OracleNativeExpressionReads,Expr.val,Op.eval,h0]
    exact ⟨⟨trivial,trivial⟩,by exact_mod_cast hR⟩

/-- The copy store `mem[v1] := mem[v0]`. -/
theorem l2CopyStore0 {lim : Limits} {P : Program} {d : ℕ} {σ : State} {r : Set ℤ}
    {μ : ℕ → ℤ} {src dst : ℕ} (h : dst+6 ≤ src) (hMem : σ.mem = l2CopyMem μ src dst 0)
    (h0 : σ.loc 0 = src) (h1 : σ.loc 1 = dst) (hR : ((src : ℕ) : ℤ) ∈ r)
    (hFit : src+6 ≤ lim.space) :
    OracleNativeInitializedExec lim P d (.store (v 1) (M (v 0))) σ
      ⟨σ.loc,l2CopyMem μ src dst 1⟩ ((v 1).cost+(M (v 0)).cost+1) r
      (insert ((dst+0 : ℕ) : ℤ) r) := by
  refine l2CopyStep _ _ h (by norm_num) hMem ?_ ?_ (by simp [OracleNativeExpressionReads]) ?_ ?_ ?_
    (by omega)
  · simp [Expr.Safe]
  · simp [Expr.val,h1]
  · simp [Expr.Safe,Expr.val,Limits.Addr,h0]
    omega
  · simp [Expr.val,h0]
  · simp only [OracleNativeExpressionReads,Expr.val,h0]
    exact ⟨trivial,hR⟩

/-- (glue, M) The final body turns format D (with the L2 facts and the carried layout) into
`L2BBuilt` at `rec = lay+1`. -/
theorem frontierL2Bd_fin {ps : PlanStage} {B : H2QBudget} {lim : Limits} {P : Program}
    {d pWrite pFinish pFill : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {gh : L2Ghost} {mem : ℕ → ℤ} {live : Set ℤ} {r fr : ℕ}
    (hWrite : P[pWrite]? = some h2ImageWriteBody) (hFinish : P[pFinish]? = some (h2FinishBody pFill))
    (hFill : P[pFill]? = some fillBody) (hd : d+2 < lim.depth)
    (h : L2Imaged ps B lim x hp hn source plan gh mem live r fr) :
    ∃ (T : H2QTiles) (out : State) (t : ℕ) (live' : Set ℤ),
      L2Facts B T x hp hn source plan ∧ t ≤ l2FinTime T ∧
      OracleNativeInitializedExec lim P d (l2FinBody pWrite pFinish)
        ⟨frame [((r+1 : ℕ) : ℤ),((gh.lay+3 : ℕ) : ℤ)],mem⟩ out t live live' ∧
      (∀ z < gh.lay, out.mem z = mem z) ∧
      L2BBuilt x hp hn source plan lim out.mem live' gh.stop (gh.lay+1)
        (h2WMax B.W (foldedScratchOracleTask.pars x)) (h2Clock B.KB B.NB B.gB (foldedScratchOracleTask.pars x)) := by
  obtain ⟨hLaid,hLayR,T,hOut,hFacts⟩ := h
  obtain ⟨hw12,hwMax,hWidthEq,hStage128,hStageTop,hJobCells,hPrepCells,hScat,hLayout,hSum,hTarget,
    hCharge,hTile,hWidthClk,hCellsB⟩ := id hFacts
  obtain ⟨V,bias,lower,bound,ip,img,hPre,hV,hRIp,hIpLower,hLowerBias,hBiasBound,hSeg,hHdrLive,
    hImgSeg,hImgLive,hNodup,hImgRange,hReal,hJobImg,h100,h101,hLen⟩ := hOut
  have hSpaceWord : (lim.space : ℤ) ≤ lim.word := hPre.space
  have hBoundSpace : bound ≤ lim.space := by have := hPre.free; omega
  have hWordPre : (4*V+4*2^T.w+16 : ℤ) ≤ lim.word := by exact_mod_cast hPre.word
  have hHalf : 2^(T.w-1) ≤ 2^T.w := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hHalfZ : (2 : ℤ)^(T.w-1) ≤ lim.word := by
    have : ((2^(T.w-1) : ℕ) : ℤ) ≤ ((2^T.w : ℕ) : ℤ) := by exact_mod_cast hHalf
    push_cast at this; omega
  have hPowZ : (2 : ℤ)^(T.w-1) = ((2^(T.w-1) : ℕ) : ℤ) := by push_cast; rfl
  have hStageTopN : T.stage+T.width < 2^(T.w-1) := by
    have : ((T.stage+T.width : ℕ) : ℤ) < ((2^(T.w-1) : ℕ) : ℤ) := by
      push_cast at hStageTop ⊢; exact hStageTop
    exact_mod_cast this
  have hSegAt (i : ℕ) (hi : i < 8) := hSeg i (by simp; omega)
  -- the image write
  obtain ⟨out₁,t₁,live₁,ht₁,hExec₁,hMem₁,hLive₁⟩ :=
    frontierH2C5P_write_done (P := P) (d := d+1) (mem := mem) (live := live) (ip := ip)
      (bias := bias) (img := img) hImgSeg hImgLive (by omega)
      (fun p hp' => by have := (hImgRange p hp').1; omega) hSpaceWord
      (fun p hp' => by
        obtain ⟨-,h1,h2⟩ := hImgRange p hp'
        rw [abs_le]; constructor <;> linarith)
  have hOut₁ (a : ℕ) (ha : a < bias) : out₁.mem a = mem a := by
    rw [hMem₁]; exact h2ImageMem_of_not (fun p _ => by omega)
  have hImgVal (p : ℕ × ℤ) (hp' : p ∈ img) : out₁.mem (bias+p.1) = p.2 := by
    rw [hMem₁]; exact h2ImageMem_of_mem hNodup hp'
  let σ₀ : State := ⟨frame [((r+1 : ℕ) : ℤ),((gh.lay+3 : ℕ) : ℤ)],mem⟩
  let σ₁ : State := ⟨Function.update σ₀.loc 2 (out₁.loc 0),out₁.mem⟩
  have hLoc0 : σ₀.loc 0 = ((r+1 : ℕ) : ℤ) := by simp [σ₀,frame]
  have hH0 : mem (r+1) = bias := by simpa using hSegAt 0 (by omega)
  have hH6 : mem (r+1+6) = ip := hSegAt 6 (by omega)
  have hH7 : mem (r+1+7) = img.length := hSegAt 7 (by omega)
  have hHdrLive' (i : ℕ) (hi8 : i < 8) : ((r+1 : ℕ) : ℤ)+i ∈ live :=
    hHdrLive i (by omega) (by exact_mod_cast hi8)
  have hE1 : OracleNativeInitializedExec lim P d
      (.call pWrite [M (v 0 +' k 6),M (v 0 +' k 7),M (v 0)] 2) σ₀ σ₁
      ((([M (v 0 +' k 6),M (v 0 +' k 7),M (v 0)] : List Expr).map Expr.cost).sum+2+t₁) live live₁ := by
    refine .call ?_ ?_ hWrite (show d < lim.depth by omega) ?_
    · intro e he
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
      rcases he with rfl|rfl|rfl <;>
        simp [Expr.Safe,Expr.val,Op.eval,Limits.Addr,hLoc0] <;> (try omega) <;>
        exact ⟨⟨by omega,by rw [abs_of_nonneg (by omega)]; omega⟩,by omega,by omega⟩
    · intro e he
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
      rcases he with rfl|rfl|rfl <;>
        simp [OracleNativeExpressionReads,Expr.val,Op.eval,hLoc0]
      · exact_mod_cast hHdrLive' 6 (by omega)
      · exact_mod_cast hHdrLive' 7 (by omega)
      · simpa using hHdrLive' 0 (by omega)
    · have hArgs : ([M (v 0 +' k 6),M (v 0 +' k 7),M (v 0)] : List Expr).map (·.val σ₀) =
          [(ip : ℤ),(img.length : ℤ),(bias : ℤ)] := by
        simp only [List.map_cons,List.map_nil,Expr.val,Op.eval,hLoc0]
        have e6 : (((r+1 : ℕ) : ℤ)+(6 : ℕ)).toNat = r+1+6 := by omega
        have e7 : (((r+1 : ℕ) : ℤ)+(7 : ℕ)).toNat = r+1+7 := by omega
        change [mem (((r+1 : ℕ) : ℤ)+(6 : ℕ)).toNat,mem (((r+1 : ℕ) : ℤ)+(7 : ℕ)).toNat,
          mem (((r+1 : ℕ) : ℤ)).toNat] = _
        rw [e6,e7,hH6,hH7,Int.toNat_natCast,hH0]
      rw [hArgs]
      exact hExec₁
  -- the zero fill
  have hBias : r+1+8 ≤ bias := by omega
  have hF0 : out₁.mem (r+1) = bias := by rw [hOut₁ _ (by omega)]; exact hH0
  have hF4 : out₁.mem (r+1+4) = ((bias+T.stage : ℕ) : ℤ) := by
    rw [hOut₁ _ (by omega)]; exact hSegAt 4 (by omega)
  have hF5 : out₁.mem (r+1+5) = (T.width : ℤ) := by
    rw [hOut₁ _ (by omega)]; exact hSegAt 5 (by omega)
  obtain ⟨out₂,t₂,live₂,ht₂,hExec₂,hRet₂,hCtl,hStg,hSame⟩ :=
    frontierH2C5B_finish_done (P := P) (d := d+1) (mem := out₁.mem) (live := live₁) (hdr := r+1)
      (bias := bias) (stageL := bias+T.stage) (width := T.width) hFill (by omega) hSpaceWord hF0
      hF4 hF5 (fun i h0 h1 => hExec₁.keeps (hHdrLive i h0 (lt_trans h1 (by norm_num)))) (by omega)
      (by omega) (by omega)
  let σ₂ : State := ⟨Function.update σ₁.loc 2 (out₂.loc 0),out₂.mem⟩
  have hLoc0₁ : σ₁.loc 0 = ((r+1 : ℕ) : ℤ) := by simp [σ₁,hLoc0]
  have hE2 : OracleNativeInitializedExec lim P d (.call pFinish [v 0] 2) σ₁ σ₂ (1+2+t₂) live₁ live₂ := by
    refine .call (by simp [Expr.Safe]) (by simp [OracleNativeExpressionReads]) hFinish (by omega) ?_
    have hArgs : ([v 0] : List Expr).map (·.val σ₁) = [((r+1 : ℕ) : ℤ)] := by
      simp [Expr.val,hLoc0₁]
    rw [hArgs]
    exact hExec₂
  -- the header copy
  have hLayR' : gh.lay+11 ≤ r := hLayR
  have hCopyLo : gh.lay+3+6 ≤ r+1 := by omega
  have hSrcFit : r+1+6 ≤ lim.space := by omega
  have hLoc0₂ : σ₂.loc 0 = ((r+1 : ℕ) : ℤ) := by simp [σ₂,σ₁,hLoc0]
  have hLoc1₂ : σ₂.loc 1 = ((gh.lay+3 : ℕ) : ℤ) := by simp [σ₂,σ₁,σ₀,frame]
  have hHdr₂ (i : ℕ) (hi : i < 8) : (((r+1+i : ℕ)) : ℤ) ∈ live₂ := by
    have := hExec₂.keeps (hExec₁.keeps (hHdrLive' i hi)); push_cast at this ⊢; exact this
  let μ := out₂.mem
  let st (i : ℕ) : State := ⟨σ₂.loc,l2CopyMem μ (r+1) (gh.lay+3) i⟩
  have hSt0 : σ₂ = st 0 := by
    simp only [st,l2CopyMem_zero]; rfl
  let L : ℕ → Set ℤ := fun i => {z | ∃ c < i, z = ((gh.lay+3+c : ℕ) : ℤ)} ∪ live₂
  have hL0 : L 0 = live₂ := by simp [L]
  have hLs (i : ℕ) : insert ((gh.lay+3+i : ℕ) : ℤ) (L i) = L (i+1) := by
    ext z; simp only [L,Set.mem_insert_iff,Set.mem_union,Set.mem_setOf_eq]
    constructor
    · rintro (h|⟨c,hc,h⟩|h)
      · exact Or.inl ⟨i,by omega,h⟩
      · exact Or.inl ⟨c,by omega,h⟩
      · exact Or.inr h
    · rintro (⟨c,hc,h⟩|h)
      · by_cases hci : c = i
        · subst hci; exact Or.inl h
        · exact Or.inr (Or.inl ⟨c,by omega,h⟩)
      · exact Or.inr (Or.inr h)
  have hLsub (i : ℕ) : live₂ ⊆ L i := Set.subset_union_right
  have hStore (i : ℕ) (hi : 1 ≤ i) (hi6 : i < 6) :
      OracleNativeInitializedExec lim P d (.store (v 1 +' k i) (M (v 0 +' k i))) (st i) (st (i+1))
        ((v 1 +' k i).cost+(M (v 0 +' k i)).cost+1) (L i) (L (i+1)) := by
    rw [← hLs]
    exact l2CopyStoreK (σ := st i) (μ := μ) hCopyLo hi6 rfl hLoc0₂ hLoc1₂ (hLsub i (hHdr₂ i (by omega))) hSrcFit
      hSpaceWord
  have hStore0 : OracleNativeInitializedExec lim P d (.store (v 1) (M (v 0))) σ₂ (st 1)
      ((v 1).cost+(M (v 0)).cost+1) live₂ (L 1) := by
    rw [← hLs,hL0,hSt0]
    exact l2CopyStore0 (σ := st 0) (μ := μ) hCopyLo rfl hLoc0₂ hLoc1₂ (by simpa using hHdr₂ 0 (by omega)) hSrcFit
  have hSet : OracleNativeInitializedExec lim P d (.set 0 (k 0)) (st 6)
      { st 6 with loc := Function.update (st 6).loc 0 ((k 0).val (st 6)) } ((k 0).cost+1) (L 6) (L 6) :=
    .set (by simp [Expr.Safe]; omega) (by simp [OracleNativeExpressionReads])
  have hExec : OracleNativeInitializedExec lim P d (l2FinBody pWrite pFinish) σ₀
      { st 6 with loc := Function.update (st 6).loc 0 ((k 0).val (st 6)) } _ live (L 6) :=
    .seq hE1 (.seq hE2 (.seq hStore0 (.seq (hStore 1 le_rfl (by norm_num))
      (.seq (hStore 2 (by norm_num) (by norm_num)) (.seq (hStore 3 (by norm_num) (by norm_num))
      (.seq (hStore 4 (by norm_num) (by norm_num)) (.seq (hStore 5 (by norm_num) (by norm_num)) hSet)))))))
  -- memory facts
  have hMfar (a : ℕ) (ha : a < gh.lay+3 ∨ gh.lay+9 ≤ a) :
      l2CopyMem μ (r+1) (gh.lay+3) 6 a = out₂.mem a := by
    simp only [l2CopyMem]; rw [if_neg (by omega)]
  have hMcopy (i : ℕ) (hi : i < 6) : l2CopyMem μ (r+1) (gh.lay+3) 6 (gh.lay+3+i) = mem (r+1+i) := by
    simp only [l2CopyMem]; rw [if_pos (by omega)]
    rw [show r+1+(gh.lay+3+i-(gh.lay+3)) = r+1+i by omega]
    show out₂.mem (r+1+i) = mem (r+1+i)
    rw [hSame _ (Or.inl (by omega)),hOut₁ _ (by omega)]
  have hBelow (a : ℕ) (ha : a < bias) (ha' : a < gh.lay+3 ∨ gh.lay+9 ≤ a) :
      l2CopyMem μ (r+1) (gh.lay+3) 6 a = mem a := by
    rw [hMfar a ha',hSame a (Or.inl ha),hOut₁ a ha]
  have hLiveSub : live ⊆ L 6 := fun z hz => hLsub 6 (hExec₂.keeps (hExec₁.keeps hz))
  have hLaid' := l2LaidAt_transport' (mem' := l2CopyMem μ (r+1) (gh.lay+3) 6) hLaid
    (fun z hz hz' => hBelow z (by omega) hz') hLiveSub
  -- the image facts after the write and the fill
  have hAddrN (a : ℕ) : oracleWordAddress bias (a : ℤ) = bias+a := by
    simp only [oracleWordAddress]; omega
  have hAddr (z : ℤ) (hz : 0 ≤ z) : oracleWordAddress bias z = bias+z.toNat := by
    simp only [oracleWordAddress]; omega
  obtain ⟨hPrep₁,hB100,hB101⟩ := hReal out₁.mem hImgVal
  have hMhi (a : ℕ) (ha : bias ≤ a) : l2CopyMem μ (r+1) (gh.lay+3) 6 a = out₂.mem a :=
    hMfar a (Or.inr (by omega))
  have hFar (z : ℤ) (h128 : 128 ≤ z) (hT : z ∉ h2Tracked (T.stage : ℤ) T.width) :
      l2CopyMem μ (r+1) (gh.lay+3) 6 (oracleWordAddress bias z) = out₁.mem (oracleWordAddress bias z) := by
    obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ z by omega)
    rw [hAddrN,hMhi _ (by omega)]
    apply hSame
    have h128' : 128 ≤ n := by exact_mod_cast h128
    by_cases hlt : n < T.stage
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩)))
    · by_cases hge : T.stage+T.width ≤ n
      · exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))
      · exact absurd ⟨n-T.stage,by omega,by push_cast [Nat.cast_sub (show T.stage ≤ n by omega)]; ring⟩ hT
  have hPos : (0 : ℤ) < (2 : ℤ)^(T.w-1) := pow_pos (by norm_num) _
  have hTrackedInit (z : ℤ) (hz : z ∈ h2Tracked (T.stage : ℤ) T.width) :
      ((oracleWordAddress bias z : ℕ) : ℤ) ∈ L 6 ∧
        -(2 : ℤ)^(T.w-1) ≤ l2CopyMem μ (r+1) (gh.lay+3) 6 (oracleWordAddress bias z) ∧
        l2CopyMem μ (r+1) (gh.lay+3) 6 (oracleWordAddress bias z) < (2 : ℤ)^(T.w-1) := by
    obtain ⟨c,hc,rfl⟩ := hz
    have hA : oracleWordAddress bias ((T.stage : ℤ)+(c : ℤ)) = bias+T.stage+c := by
      rw [show (T.stage : ℤ)+(c : ℤ) = ((T.stage+c : ℕ) : ℤ) by push_cast; rfl,hAddrN]; omega
    rw [hA,hMhi _ (by omega),(hStg c hc).1]
    exact ⟨hLsub 6 (hStg c hc).2,by omega,hPos⟩
  have hJobInit (z : ℤ) (hz : z ∈ h2JobCells T.jobs T.total (T.base : ℤ)) :
      ((oracleWordAddress bias z : ℕ) : ℤ) ∈ L 6 ∧
        -(2 : ℤ)^(T.w-1) ≤ l2CopyMem μ (r+1) (gh.lay+3) 6 (oracleWordAddress bias z) ∧
        l2CopyMem μ (r+1) (gh.lay+3) 6 (oracleWordAddress bias z) < (2 : ℤ)^(T.w-1) := by
    obtain ⟨h128,hT⟩ := hJobCells z hz
    obtain ⟨xv,hxv⟩ := hJobImg z hz
    rw [hFar z h128 hT,hAddr z (by omega),hImgVal _ hxv]
    obtain ⟨-,h1,h2⟩ := hImgRange _ hxv
    exact ⟨hLsub 6 (hExec₂.keeps (hLive₁ _ hxv)),h1,h2⟩
  have hInit : ∀ z ∈ h2Footprint T.jobs T.total (T.base : ℤ) (h2Tracked (T.stage : ℤ) T.width),
      ((oracleWordAddress bias z : ℕ) : ℤ) ∈ L 6 ∧
        -(2 : ℤ)^(T.w-1) ≤ l2CopyMem μ (r+1) (gh.lay+3) 6 (oracleWordAddress bias z) ∧
        l2CopyMem μ (r+1) (gh.lay+3) 6 (oracleWordAddress bias z) < (2 : ℤ)^(T.w-1) := by
    have hTop := hLayout.tableTop
    have hBaseLow := hLayout.baseLower
    have hCtlInit (z : ℤ) (h0 : 0 ≤ z) (h1 : z < 128) :
        ((oracleWordAddress bias z : ℕ) : ℤ) ∈ L 6 ∧
          -(2 : ℤ)^(T.w-1) ≤ l2CopyMem μ (r+1) (gh.lay+3) 6 (oracleWordAddress bias z) ∧
          l2CopyMem μ (r+1) (gh.lay+3) 6 (oracleWordAddress bias z) < (2 : ℤ)^(T.w-1) := by
      obtain ⟨i,rfl⟩ := Int.eq_ofNat_of_zero_le h0
      have hi : i < 128 := by exact_mod_cast h1
      rw [hAddrN,hMhi _ (by omega)]
      by_cases h100' : i = 100
      · subst h100'
        rw [hSame _ (Or.inr (Or.inl rfl)),hB100]
        obtain ⟨xv,hxv⟩ := h100
        exact ⟨hLsub 6 (hExec₂.keeps (hLive₁ _ hxv)),by omega,by omega⟩
      · by_cases h101' : i = 101
        · subst h101'
          rw [hSame _ (Or.inr (Or.inr (Or.inl rfl))),hB101]
          obtain ⟨xv,hxv⟩ := h101
          exact ⟨hLsub 6 (hExec₂.keeps (hLive₁ _ hxv)),by omega,by omega⟩
        · rw [(hCtl i hi h100' h101').1]
          exact ⟨hLsub 6 (hCtl i hi h100' h101').2,by omega,hPos⟩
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
        · have := (T.jobs j).b.stateLower
          exact hCtlInit z (by omega) h128
        · exact hJobInit z (Or.inr ⟨j,hj,Or.inr (Or.inr (Or.inl ⟨hc.1,by omega,hc.2⟩))⟩)
      · exact hJobInit z (Or.inr ⟨j,hj,Or.inr (Or.inr (Or.inr (Or.inl hc)))⟩)
      · exact hJobInit z (Or.inr ⟨j,hj,Or.inr (Or.inr (Or.inr (Or.inr ⟨i,hi,hc⟩)))⟩)
      · subst hc; exact hTrackedInit _ (hScat j hj i hi)
  have hPrepM (j : ℕ) (hj : j < T.total) :
      H2VirtualPrepared (T.jobs j) bias (l2CopyMem μ (r+1) (gh.lay+3) 6) (T.base+11*j) := by
    refine (hPrep₁ j hj).transport (fun z hz => ?_)
    obtain ⟨h128,hT⟩ := hPrepCells j hj z hz
    have := hFar (z : ℤ) (by exact_mod_cast h128) hT
    rwa [hAddrN] at this
  refine ⟨T,_,_,L 6,hFacts,?_,hExec,fun z hz => hBelow z (by omega) (Or.inl (by omega)),?_⟩
  · have ht₁' : t₁ ≤ 40*img.length+40 := ht₁
    have ht₂' : t₂ ≤ 13*T.width+2000 := ht₂
    simp only [l2FinTime,h2ImageWriteTime,h2FinishTime,Expr.cost,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil]
    omega
  obtain ⟨-,-,-,-,hLayL',hdr,ragged,lengths,h1,h2,-,-,hs1,hs2,-,hRag,hZero,hL⟩ := hLaid'
  refine ⟨hdr,ragged,lengths,by omega,by omega,hRag,?_,?_,hZero,hL,?_⟩
  · intro i hi
    simp only [List.length_cons,List.length_nil] at hi
    interval_cases i
    · simpa using h1
    · simpa using h2
  · intro i h0 h1'
    have := hLayL' (i+1) (by omega) (by omega)
    push_cast at this ⊢
    convert this using 1; ring
  rw [← hWidthEq]
  refine ⟨T.w,V,bias,lower,bound,T.total,T.jobs,T.base,T.stage,
    h2Footprint T.jobs T.total (T.base : ℤ) (h2Tracked (T.stage : ℤ) T.width),by omega,hw12,hwMax,
    hPre,hV,le_rfl,by omega,hLowerBias,hBiasBound,?_,?_,by omega,hStageTop,hInit,subset_rfl,hLayout,
    ?_,?_,hPrepM,?_,hSum,fun c hc => hTarget c hc,hCharge⟩
  · intro i hi
    simp only [List.length_cons,List.length_nil] at hi
    change l2CopyMem μ (r+1) (gh.lay+3) 6 (gh.lay+1+2+i) = _
    rw [show gh.lay+1+2+i = gh.lay+3+i by omega,hMcopy i (by omega),hSeg i (by simp; omega)]
    interval_cases i <;> rfl
  · intro i h0 h1'
    have := hLayL' (i+3) (by omega) (by omega)
    push_cast at this ⊢
    convert this using 1; ring
  · change l2CopyMem μ (r+1) (gh.lay+3) 6 (bias+100) = _
    rw [hMhi _ (by omega),hSame _ (Or.inr (Or.inl rfl)),hB100]
  · change l2CopyMem μ (r+1) (gh.lay+3) 6 (bias+101) = _
    rw [hMhi _ (by omega),hSame _ (Or.inr (Or.inr (Or.inl rfl))),hB101]
  · intro c hc
    change l2CopyMem μ (r+1) (gh.lay+3) 6 (bias+(T.stage+c)) = _
    rw [hMhi _ (by omega),← Nat.add_assoc]
    exact (hStg c hc).1

/-! ## Glue: the generic steps as L2 stages -/

/-- (glue) The staging step (format E2 → C) as an L2 stage. -/
def H2QDenseLib2.toL2 (ps : PlanStage) (B : H2QBudget) (L : H2QDenseLib2 B.menu) :
    L2Stage (L2Densed ps B) (L2Routed ps B) where
  lib := L.lib
  entry := L.entry
  K := L.C*B.KB+L.C
  N := B.NB
  g pars := L.C*h2Clock B.KB B.NB B.gB pars+L.C
  need := L.need B
  need_poly := L.need_poly B
  spec base P hInst lim d x _ hp hn source plan gh mem live r fr hPre hNeed := by
    obtain ⟨hLaid,hLay,T,hIn,hFacts,hTime,hHi⟩ := hPre
    have hC := hNeed.cells
    have hD := hNeed.depth
    simp only [H2QDenseLib2.need] at hC hD
    obtain ⟨src,spc,aPtr,bPtr,reqPtr,offPtr,-,-,hRF,hSpec,hLo,hPure,-⟩ := id hIn
    have hLoHi := hPure.2.1
    obtain ⟨body,hBody,out,t,live',ht,hExec,hRet,hRec,hLive,hKeep,hOut⟩ :=
      L.spec base P hInst lim d T mem live 0 r fr hIn (by omega) (by omega) hNeed.space
    refine ⟨body,hBody,out,t,live',fr,T.org+T.lo,?_,hExec,hRet,le_rfl,by omega,?_,hRec,hLive,hKeep,
      frontierL2Bd_laidTransport hLaid (fun z hz => hKeep z (by omega)) hExec.keeps,by omega,
      T,hOut,hFacts⟩
    · have h1 : L.C*h2QDenseTime T+L.C ≤
          L.C*h2Clock B.KB B.NB B.gB (foldedScratchOracleTask.pars x)+L.C :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ hTime) _
      exact ht.trans (h1.trans (h2Clock_affine L.C L.C B.KB B.NB B.gB _))
    · simp only [H2QDenseLib2.need]; omega

/-- (glue) The tile stage (format C → D) as an L2 stage. -/
def H2QTileLib.toL2 (ps : PlanStage) (B : H2QBudget) (L : H2QTileLib B.menu) :
    L2Stage (L2Routed ps B) (L2Imaged ps B) where
  lib := L.lib
  entry := L.entry
  K := L.C*B.KB+L.C
  N := B.NB
  g pars := L.C*h2Clock B.KB B.NB B.gB pars+L.C
  need := L.need B
  need_poly := L.need_poly B
  spec base P hInst lim d x _ hp hn source plan gh mem live r fr hPre hNeed := by
    obtain ⟨hLaid,hLay,T,hIn,hFacts⟩ := hPre
    have hTime := hFacts.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hCells := hFacts.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hC := hNeed.cells
    have hD := hNeed.depth
    simp only [H2QTileLib.need] at hC hD
    have hRF : r+9 ≤ T.spec := hIn.2.2.1
    have hSL : T.spec+20*T.total ≤ fr := hIn.2.2.2.1
    have hLoFr : T.org+T.lo = fr := hIn.2.2.2.2.1
    obtain ⟨body,hBody,out,t,live',r',fr',ht,hExec,hRet,hFr,hR,hFr',hRec,hLive,hKeep,hOut⟩ :=
      L.spec base P hInst lim d T mem live 0 r fr hIn (by omega) (by omega) hNeed.space
    refine ⟨body,hBody,out,t,live',r',fr',?_,hExec,hRet,hFr,hR,?_,hRec,hLive,hKeep,
      frontierL2Bd_laidTransport hLaid (fun z hz => hKeep z (by omega)) hExec.keeps,by omega,
      T,hOut,hFacts⟩
    · have h1 : L.C*h2QTileTime T+L.C ≤ L.C*h2Clock B.KB B.NB B.gB (foldedScratchOracleTask.pars x)+L.C :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ hTime) _
      exact ht.trans (h1.trans (h2Clock_affine L.C L.C B.KB B.NB B.gB _))
    · simp only [H2QTileLib.need]; omega

/-! ## Composition -/

/-- The builder body, frame `slabArgVals x hp fr₀ ++ [stop]`. -/
def l2BuildBody (pLay pRest pFin : ℕ) : Stmt :=
  selectorArenaEmit (v 13) 0 h1Ctx ;;
  .call pLay [k 0,v 13,v 13 +' k 14] 14 ;;
  .call pRest [k 0,v 14,M (v 14)] 15 ;;
  .call pFin [v 15 +' k 1,v 14 +' k 3] 16 ;;
  .set 0 (v 14 +' k 1)

section Build

variable {ps : PlanStage} {B : H2QBudget}

def l2BuildLib (Lay : L2Stage (l2Start ps) (L2Laid ps)) (Rest : L2Stage (L2DPre ps) (L2Imaged ps B))
    (base : ℕ) : Program :=
  [l2BuildBody (base+5+Lay.entry) (base+5+(Lay.lib (base+5)).length+Rest.entry) (base+1),
    l2FinBody (base+2) (base+3),h2ImageWriteBody,h2FinishBody (base+4),fillBody] ++
    Lay.lib (base+5) ++ Rest.lib (base+5+(Lay.lib (base+5)).length)

def l2BuildNeed (Lay : L2Stage (l2Start ps) (L2Laid ps)) (Rest : L2Stage (L2DPre ps) (L2Imaged ps B))
    (pars : List ℕ) : Need :=
  { word := max (Lay.need pars).word (Rest.need pars).word,
    cells := 14+(Lay.need pars).cells+(Rest.need pars).cells,
    depth := max (Lay.need pars).depth (Rest.need pars).depth+4 }

theorem l2BuildNeed_poly (Lay : L2Stage (l2Start ps) (L2Laid ps))
    (Rest : L2Stage (L2DPre ps) (L2Imaged ps B)) : PolyNeedN (l2BuildNeed Lay Rest) := by
  obtain ⟨s₁,k₁,h₁⟩ := Lay.need_poly
  obtain ⟨s₂,k₂,h₂⟩ := Rest.need_poly
  refine ⟨max s₁ s₂+5,max k₁ k₂,fun pars => ?_⟩
  have m₁ := polyBound_mono (le_max_left s₁ s₂) (le_max_left k₁ k₂) pars
  have m₂ := polyBound_mono (le_max_right s₁ s₂) (le_max_right k₁ k₂) pars
  have hs' : polyBound (max s₁ s₂+5) (max k₁ k₂) pars = 32*polyBound (max s₁ s₂) (max k₁ k₂) pars := by
    unfold polyBound; rw [pow_add]; ring
  have hp := h2Q_polyBound_pos (max s₁ s₂) (max k₁ k₂) pars
  obtain ⟨a₁,b₁,c₁⟩ := h₁ pars
  obtain ⟨a₂,b₂,c₂⟩ := h₂ pars
  refine ⟨?_,?_,?_⟩ <;> simp only [l2BuildNeed] <;> omega

theorem l2BuildLib_get {Lay : L2Stage (l2Start ps) (L2Laid ps)} {Rest : L2Stage (L2DPre ps) (L2Imaged ps B)}
    {P : Program} {base : ℕ} (h : Installed P base (l2BuildLib Lay Rest base)) (i : ℕ) (hi : i < 5) :
    P[base+i]? = (l2BuildLib Lay Rest base)[i]? :=
  h i (by simp [l2BuildLib]; omega)

theorem l2BuildLib_lay {Lay : L2Stage (l2Start ps) (L2Laid ps)} {Rest : L2Stage (L2DPre ps) (L2Imaged ps B)}
    {P : Program} {base : ℕ} (h : Installed P base (l2BuildLib Lay Rest base)) :
    Installed P (base+5) (Lay.lib (base+5)) := by
  intro i hi
  have := h (5+i) (by simp [l2BuildLib]; omega)
  rw [← Nat.add_assoc] at this
  rw [this,l2BuildLib,List.append_assoc,List.getElem?_append_right (by simp)]
  simp only [List.length_cons,List.length_nil]
  rw [show 5+i-5 = i by omega,List.getElem?_append_left hi]

theorem l2BuildLib_rest {Lay : L2Stage (l2Start ps) (L2Laid ps)} {Rest : L2Stage (L2DPre ps) (L2Imaged ps B)}
    {P : Program} {base : ℕ} (h : Installed P base (l2BuildLib Lay Rest base)) :
    Installed P (base+5+(Lay.lib (base+5)).length) (Rest.lib (base+5+(Lay.lib (base+5)).length)) := by
  intro i hi
  have := h (5+(Lay.lib (base+5)).length+i) (by simp [l2BuildLib]; omega)
  rw [show base+(5+(Lay.lib (base+5)).length+i) = base+5+(Lay.lib (base+5)).length+i by omega] at this
  rw [this,l2BuildLib,List.getElem?_append_right (by simp; omega)]
  simp only [List.length_append,List.length_cons,List.length_nil]
  congr 1
  omega

theorem l2Clock_build (K₁ N₁ K₂ N₂ K₃ N₃ c : ℕ) (g₁ g₂ g₃ : List ℕ → ℕ) (pars : List ℕ) :
    h2Clock K₁ N₁ g₁ pars+h2Clock K₂ N₂ g₂ pars+53*h2Clock K₃ N₃ g₃ pars+c ≤
      h2Clock (K₁+K₂+53*K₃+c) (max (max N₁ N₂) N₃)
        (fun pars => h2Clock K₁ N₁ g₁ pars+h2Clock K₂ N₂ g₂ pars+53*h2Clock K₃ N₃ g₃ pars+c) pars := by
  classical
  by_cases hR : h2Regular (max (max N₁ N₂) N₃) pars
  · have h1 := h2Regular_mono (le_trans (le_max_left N₁ N₂) (le_max_left _ N₃)) hR
    have h2 := h2Regular_mono (le_trans (le_max_right N₁ N₂) (le_max_left _ N₃)) hR
    have h3 := h2Regular_mono (le_max_right (max N₁ N₂) N₃) hR
    simp only [h2Clock,hR,h1,h2,h3,ite_true,Nat.add_zero]
    have hpos : 1 ≤ h2Env pars+1 := by omega
    generalize h2Env pars+1 = e at *
    have : (K₁+K₂+53*K₃+c)*e = K₁*e+K₂*e+53*(K₃*e)+c*e := by ring
    rw [this]
    have : c ≤ c*e := Nat.le_mul_of_pos_right _ hpos
    omega
  · have h := Nat.le_add_left
      (h2Clock K₁ N₁ g₁ pars+h2Clock K₂ N₂ g₂ pars+53*h2Clock K₃ N₃ g₃ pars+c)
      ((K₁+K₂+53*K₃+c)*(h2Env pars+1))
    refine h.trans (le_of_eq ?_)
    simp only [h2Clock,hR,ite_false]

def l2BuildG (Lay : L2Stage (l2Start ps) (L2Laid ps)) (Rest : L2Stage (L2DPre ps) (L2Imaged ps B))
    (pars : List ℕ) : ℕ :=
  h2Clock Lay.K Lay.N Lay.g pars+h2Clock Rest.K Rest.N Rest.g pars+53*h2Clock B.KB B.NB B.gB pars+3000

set_option maxRecDepth 100000 in
theorem l2FinTime_arith {a b c e : ℕ} (h : a ≤ 40*(b+2)+40+(13*c+2000)+200) (hb : b ≤ e)
    (hc : c ≤ e) : a ≤ 53*e+2400 := by omega

set_option maxRecDepth 100000 in
theorem l2Build_arith {c1 a1 a2 a3 a4 t₁ t₂ t₃ A R E : ℕ} (hc1 : c1 ≤ 72) (h1 : a1 ≤ 10)
    (h2 : a2 ≤ 10) (h3 : a3 ≤ 10) (h4 : a4 ≤ 10) (ht₁ : t₁ ≤ A) (ht₂ : t₂ ≤ R)
    (ht₃ : t₃ ≤ 53*E+2400) :
    c1+((a1+2+t₁)+((a2+2+t₂)+((a3+2+t₃)+(a4+1)))) ≤ A+R+53*E+3000 := by omega

set_option maxHeartbeats 4000000 in
/-- (glue) The builder from the layout stage and the rest of the chain. -/
def l2Builder (Lay : L2Stage (l2Start ps) (L2Laid ps)) (Rest : L2Stage (L2DPre ps) (L2Imaged ps B)) :
    L2BBuilder ps where
  lib := l2BuildLib Lay Rest
  entry := 0
  K := Lay.K+Rest.K+53*B.KB+3000
  W := B.W
  N := max (max Lay.N Rest.N) B.NB
  g := l2BuildG Lay Rest
  need := l2BuildNeed Lay Rest
  need_poly := l2BuildNeed_poly Lay Rest
  spec base P hInst lim d x _ hp hn source mem live fr plan stop hIn hNeed := by
    set pars := foldedScratchOracleTask.pars x with hpars
    have hNW := hNeed.word
    have hNC := hNeed.cells
    have hNS := hNeed.space
    have hND := hNeed.depth
    simp only [l2BuildNeed] at hNW hNC hND
    -- code
    have hBodyP : P[base+0]? = some (l2BuildBody (base+5+Lay.entry)
        (base+5+(Lay.lib (base+5)).length+Rest.entry) (base+1)) := by
      simpa [l2BuildLib] using l2BuildLib_get hInst 0 (by omega)
    have hFinP : P[base+1]? = some (l2FinBody (base+2) (base+3)) := by
      simpa [l2BuildLib] using l2BuildLib_get hInst 1 (by omega)
    have hWriteP : P[base+2]? = some h2ImageWriteBody := by
      simpa [l2BuildLib] using l2BuildLib_get hInst 2 (by omega)
    have hFinishP : P[base+3]? = some (h2FinishBody (base+4)) := by
      simpa [l2BuildLib] using l2BuildLib_get hInst 3 (by omega)
    have hFillP : P[base+4]? = some fillBody := by
      simpa [l2BuildLib] using l2BuildLib_get hInst 4 (by omega)
    have hInstLay := l2BuildLib_lay hInst
    have hInstRest := l2BuildLib_rest hInst
    -- the context write (as in H1)
    have hLen : (slabArgVals x hp fr ++ [(stop : ℤ)]).length = 14 := by
      simp [slabArgVals,foldedScratchOracleTask]
    have hLoc13 : frame (slabArgVals x hp fr ++ [(stop : ℤ)]) 13 = (stop : ℤ) := by
      simp [frame,slabArgVals,foldedScratchOracleTask]
    have hEnds := selectorArenaEmit_ends (P := P) (d := d) (slabArgVals x hp fr ++ [(stop : ℤ)])
      (v 13) stop 0 h1Ctx (slabArgVals x hp fr ++ [(stop : ℤ)]) mem (by rw [hLen]; rfl)
      (by simp [h1Ctx]; omega) hNS (fun m => ⟨trivial,hLoc13⟩) (by
        intro i hi m
        have hi' : i < 14 := by simpa [h1Ctx] using hi
        simp only [h1Ctx,List.getElem_map,List.getElem_range]
        refine ⟨trivial,?_⟩
        change List.getD _ i 0 = _
        rw [List.getD_eq_getElem _ _ (by omega)]
        rfl)
    obtain ⟨σ1,c1,hE1,hc1,hSeg1,hSame1⟩ := hEnds
    obtain ⟨r1,hI1,hSpan1⟩ := h1_emit_initialized (r := live) hE1
      (by simp [h1Ctx,oracleNativeRegisterExpr])
    have hr1 : live ⊆ r1 := hI1.keeps
    have hσ1 := h1_emit_loc hE1
    have hc1' : c1 ≤ 72 := hc1.trans (by rfl)
    have hSpan1' : oracleLightDenseSpan r1 stop 14 := by
      intro i a b
      have h := hSpan1 i a (by simpa [h1Ctx] using b)
      change frame (slabArgVals x hp fr ++ [(stop : ℤ)]) 13+((0 : ℕ) : ℤ)+i ∈ r1 at h
      rw [hLoc13] at h
      simpa using h
    have hMem1 : ∀ z < stop, σ1.mem z = mem z := fun z hz => hSame1 z (Or.inl hz)
    have hSeg1' : Seg σ1.mem stop (passContext x hp fr stop) := by
      intro i hi
      have h := hSeg1 i hi
      rw [Nat.add_zero] at h
      exact h
    have hIn1 : StageInput ps x hp lim source σ1.mem r1 fr plan stop :=
      h1_stageInput_transport hIn (fun z hz _ => hMem1 z hz) hr1
    have hv13 : σ1.loc 13 = stop := by rw [hσ1,Function.update_of_ne (by norm_num)]; exact hLoc13
    -- B1
    let gh0 : L2Ghost := ⟨fr,stop,0⟩
    have hPre0 : l2Start ps lim x hp hn source plan gh0 σ1.mem r1 stop (stop+14) :=
      ⟨rfl,rfl,hIn1,hSeg1',hSpan1'⟩
    have hLayNeed : (Lay.need pars).Ok lim (stop+14) (d+1) :=
      ⟨le_trans (by exact_mod_cast le_max_left _ _) hNW,by omega,hNS,by omega⟩
    obtain ⟨body₁,hBody₁,out₁,t₁,live₁,r₁,fr₁,ht₁,hExec₁,hRet₁,hFr₁,hR₁,hFr₁',hRec₁,hLive₁,hKeep₁,
      hPost₁⟩ := Lay.spec (base+5) P hInstLay lim (d+1) x hp hn source plan gh0 σ1.mem r1 stop
        (stop+14) hPre0 hLayNeed
    have hFr₁'' : fr₁ ≤ stop+14+(Lay.need pars).cells := hFr₁'
    have hLay11 : r₁+11 ≤ fr₁ := hPost₁.2
    let σ2 : State := ⟨Function.update σ1.loc 14 (out₁.loc 0),out₁.mem⟩
    have hStopW : ((stop+14 : ℕ) : ℤ) ≤ lim.word := by
      have : ((stop+14 : ℕ) : ℤ) ≤ (lim.space : ℤ) := by exact_mod_cast (show stop+14 ≤ lim.space by omega)
      linarith
    have hCall1 : OracleNativeInitializedExec lim P d (.call (base+5+Lay.entry) [k 0,v 13,v 13 +' k 14] 14)
        σ1 σ2 ((([k 0,v 13,v 13 +' k 14] : List Expr).map Expr.cost).sum+2+t₁) r1 live₁ := by
      refine .call ?_ (by simp [OracleNativeExpressionReads]) hBody₁ (by omega) ?_
      · intro e he
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
        rcases he with rfl|rfl|rfl <;> simp [Expr.Safe,Expr.val,Op.eval,hv13]
        · omega
        · constructor
          · omega
          · rw [abs_of_nonneg (by omega)]; push_cast at hStopW; omega
      · have hArgs : ([k 0,v 13,v 13 +' k 14] : List Expr).map (·.val σ1) =
            [0,(stop : ℤ),((stop+14 : ℕ) : ℤ)] := by
          simp [Expr.val,Op.eval,hv13]
        rw [hArgs]
        exact hExec₁
    -- B2/B3 ⋙ stage ⋙ tiles
    let gh1 : L2Ghost := ⟨fr,stop,r₁⟩
    have hPre1 : L2DPre ps lim x hp hn source plan gh1 out₁.mem live₁ r₁ fr₁ :=
      ⟨rfl,hPost₁.1,hPost₁.2⟩
    have hRestNeed : (Rest.need pars).Ok lim fr₁ (d+1) :=
      ⟨le_trans (by exact_mod_cast le_max_right _ _) hNW,by omega,hNS,by omega⟩
    obtain ⟨body₂,hBody₂,out₂,t₂,live₂,r₂,fr₂,ht₂,hExec₂,hRet₂,hFr₂,hR₂,hFr₂',hRec₂,hLive₂,hKeep₂,
      hPost₂⟩ := Rest.spec _ P hInstRest lim (d+1) x hp hn source plan gh1 out₁.mem live₁ r₁ fr₁
        hPre1 hRestNeed
    have hFr₂'' : fr₂ ≤ fr₁+(Rest.need pars).cells := hFr₂'
    let σ3 : State := ⟨Function.update σ2.loc 15 (out₂.loc 0),out₂.mem⟩
    have hLoc14 : σ2.loc 14 = r₁ := by simp [σ2,hRet₁]
    have hCall2 : OracleNativeInitializedExec lim P d
        (.call (base+5+(Lay.lib (base+5)).length+Rest.entry) [k 0,v 14,M (v 14)] 15)
        σ2 σ3 ((([k 0,v 14,M (v 14)] : List Expr).map Expr.cost).sum+2+t₂) live₁ live₂ := by
      refine .call ?_ ?_ hBody₂ (by omega) ?_
      · intro e he
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
        rcases he with rfl|rfl|rfl <;> simp [Expr.Safe,Expr.val,Limits.Addr,hLoc14] <;> omega
      · intro e he
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
        rcases he with rfl|rfl|rfl <;> simp [OracleNativeExpressionReads,Expr.val,hLoc14]
        exact hLive₁
      · have hArgs : ([k 0,v 14,M (v 14)] : List Expr).map (·.val σ2) = [0,(r₁ : ℤ),(fr₁ : ℤ)] := by
          simp only [List.map_cons,List.map_nil,Expr.val,hLoc14]
          change [((0 : ℕ) : ℤ),(r₁ : ℤ),out₁.mem (r₁ : ℤ).toNat] = _
          rw [Int.toNat_natCast,hRec₁]
          rfl
        rw [hArgs]
        exact hExec₂
    -- the final body
    obtain ⟨T,out₃,t₃,live₃,hFacts,ht₃,hExec₃,hKeep₃,hBuilt⟩ :=
      frontierL2Bd_fin (d := d+1) hWriteP hFinishP hFillP (by omega) hPost₂
    let σ4 : State := ⟨Function.update σ3.loc 16 (out₃.loc 0),out₃.mem⟩
    have hLoc14' : σ3.loc 14 = r₁ := by simp [σ3,hLoc14]
    have hLoc15 : σ3.loc 15 = r₂ := by simp [σ3,hRet₂]
    have hCall3 : OracleNativeInitializedExec lim P d (.call (base+1) [v 15 +' k 1,v 14 +' k 3] 16)
        σ3 σ4 ((([v 15 +' k 1,v 14 +' k 3] : List Expr).map Expr.cost).sum+2+t₃) live₂ live₃ := by
      refine .call ?_ (by simp [OracleNativeExpressionReads]) hFinP (by omega) ?_
      · intro e he
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
        rcases he with rfl|rfl <;> simp [Expr.Safe,Expr.val,Op.eval,hLoc14',hLoc15] <;>
          (refine ⟨by omega,?_⟩; rw [abs_of_nonneg (by omega)]; omega)
      · have hArgs : ([v 15 +' k 1,v 14 +' k 3] : List Expr).map (·.val σ3) =
            [((r₂+1 : ℕ) : ℤ),((r₁+3 : ℕ) : ℤ)] := by
          simp [Expr.val,Op.eval,hLoc14',hLoc15]
        rw [hArgs]
        exact hExec₃
    have hLoc14'' : σ4.loc 14 = r₁ := by simp [σ4,hLoc14']
    have hCall4 : OracleNativeInitializedExec lim P d (.set 0 (v 14 +' k 1)) σ4
        { σ4 with loc := Function.update σ4.loc 0 ((v 14 +' k 1).val σ4) } ((v 14 +' k 1).cost+1)
        live₃ live₃ := by
      refine .set ?_ (by simp [OracleNativeExpressionReads])
      simp [Expr.Safe,Expr.val,Op.eval,hLoc14'']
      refine ⟨by omega,?_⟩
      rw [abs_of_nonneg (by omega)]
      omega
    -- clock facts
    have hTile : h2QTileTime T ≤ h2Clock B.KB B.NB B.gB pars := hFacts.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hWidth : T.width ≤ h2Clock B.KB B.NB B.gB pars := hFacts.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hHiLo : T.hi-T.lo ≤ h2QTileTime T := by unfold h2QTileTime; omega
    have ht₃' : t₃ ≤ 53*h2Clock B.KB B.NB B.gB pars+2400 := by
      have h3 : t₃ ≤ 40*(T.hi-T.lo+2)+40+(13*T.width+2000)+200 := ht₃
      exact l2FinTime_arith h3 (hHiLo.trans hTile) hWidth
    have hClk := l2Clock_build Lay.K Lay.N Rest.K Rest.N B.KB B.NB 3000 Lay.g Rest.g B.gB pars
    refine ⟨l2BuildBody (base+5+Lay.entry) (base+5+(Lay.lib (base+5)).length+Rest.entry) (base+1),
      hBodyP,_,_,live₃,r₁+1,?_,.seq hI1 (.seq hCall1 (.seq hCall2 (.seq hCall3 hCall4))),?_,?_,?_⟩
    · have h1c : (([k 0,v 13,v 13 +' k 14] : List Expr).map Expr.cost).sum ≤ 10 := by simp [Expr.cost]
      have h2c : (([k 0,v 14,M (v 14)] : List Expr).map Expr.cost).sum ≤ 10 := by simp [Expr.cost]
      have h3c : (([v 15 +' k 1,v 14 +' k 3] : List Expr).map Expr.cost).sum ≤ 10 := by
        simp [Expr.cost]
      have h4c : (v 14 +' k 1).cost ≤ 10 := by simp [Expr.cost]
      have ht₁' : t₁ ≤ h2Clock Lay.K Lay.N Lay.g pars := ht₁
      have ht₂' : t₂ ≤ h2Clock Rest.K Rest.N Rest.g pars := ht₂
      refine le_trans ?_ hClk
      exact l2Build_arith hc1' h1c h2c h3c h4c ht₁' ht₂' ht₃'
    · simp [Expr.val,Op.eval,hLoc14'']
    · intro z hz
      change out₃.mem z = mem z
      rw [hKeep₃ z (show z < r₁ by omega),hKeep₂ z (by omega),hKeep₁ z (by omega)]
      exact hMem1 z hz
    · refine hBuilt.mono le_rfl (h2Clock_mono (by omega)
        (le_trans (le_max_right _ _) le_rfl) ?_)
      show h2Clock B.KB B.NB B.gB pars ≤ l2BuildG Lay Rest pars
      unfold l2BuildG
      omega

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
# L2 builder, part `dense` (B2 + B3): sub-skeleton

`frontierL2Bd_dense ps : ∃ B, Nonempty (L2Stage (L2DPre ps) (L2Densed ps B))` writes format E2
for jobs `T`. It proves `L2Facts B T`. The only non-generic clause of `L2Facts` is the sum
identity `Σ_j contribution(stage+c) = l2RaggedValue c`. This file splits that identity off
through a cover certificate:

* **pieces** (definitions): for a valid ragged request `ρ = (job,side,degree)` and a cyclic
  start `s`, `l2Piece ρ s` is the right-hand side summand of `frontierL2P_cyclicSplit`
  instantiated at the request's endpoint operands. These are exactly the lets of
  `physicalFullFoldRunFactors` (source-gated) and `selectorLowSourceGatedRegionalFoldFactors`.
  The window width is `l2Win = ⌊(36M+24)/25⌋` (the B4 decision). Each piece is the degree-`i`
  coefficient of one restricted read `lowWindowRestrictedMixedRead (l2Inside ρ s) (l2Cap ρ)
  (l2Labels ρ) (l2Comp ρ s)`. `selectorLowGroupedPaddedTile_coeff` evaluates exactly this as a
  tile entry, with A = degree selector (rows: labels) and B = degree-stored panel (cols: the
  components `l2Comp`, the B2 bank).
* `L2Cover`: the scheduled entries `(t,a)` map to valid requests. Entry targets are the
  ragged slots, and the entries of each request sum to `l2Read ρ`.
* `L2DFacts`: `L2Facts` with the sum clause replaced by `L2Cover`. The bridge
  `L2DFacts.toFacts` is proved from `frontierL2D_cover`.

## Parts

| part | content | size |
|---|---|---|
| `frontierL2D_split` | `l2Read ρ = Σ_s l2Piece ρ s` (for `0 < k`, `W ≤ k`): unfold the endpoint factors, then `frontierL2P_cyclicSplit` with the `PlanRegional` facts of `PlanGood` | M |
| `frontierL2D_cover` | `L2Cover ⇒ Σ_t contribution(stage+c) = l2RaggedValue c` (regroup by request) | S/M |
| `frontierL2D_pieceTile` | a padded selector/stored tile entry whose row labels/column component are those of `(ρ,s)` has value `l2Piece ρ s` (instantiation of `selectorLowGroupedPaddedTile_coeff`) | S |
| `frontierL2D_write` | code + cost: an `L2Stage (L2DPre ps) (L2DDensed ps B)` | XL |

`frontierL2D_write` needs the concrete job family, and only then a finer split. The recommended
internal split is:
1. B2 bank stage: for every operand class (endpoints with equal bands, blocks, run and shifts
   share `l2Comp`), side, cyclic start and group key, the stored column vectors over the
   window coordinates.
2. B3: selectors (rows = endpoints of the class with that group key), request/offset lists
   (target `stage + selectorLowRaggedTarget`), and the job decision. This step writes E2 and
   proves `L2Cover` from `frontierL2D_split` and `frontierL2D_pieceTile`.
3. Cost math: `frontierL2P_levelStartup`, `frontierH2C5B_prodClock`, `frontierL2Bd_widthEnv`.

Degenerate case: if `outer = 0` (that is, `mid = 0`) there are no cyclic starts, and the requests
(`cutoff 0 = 1`) must be served by jobs that are not split.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open scoped Matrix Polynomial

noncomputable section

/-! ## Pieces -/

section Pieces

variable (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)
  (plan : Plan x hp)

/-- The window width of the B4 decision. -/
def l2Win : ℕ := (36*mid x hp+24)/25

/-- A valid ragged request `(job,side,degree)`. -/
def L2Req : Type := {ρ : ℕ × Bool × ℕ // ρ.1 < l2Jobs x hp plan ∧ ρ.2.2 < l2Active x hp plan ρ.1}

variable {x hp plan}

omit [NeZero x.p] in
theorem L2Req.copies_pos (ρ : L2Req x hp plan) : 0 < l2Copies x hp plan := by
  rcases Nat.eq_zero_or_pos (l2Copies x hp plan) with h|h
  · have := ρ.2.1; simp [l2Jobs,h] at this
  · exact h

theorem L2Req.mod_lt (ρ : L2Req x hp plan) : ρ.1.1%l2Copies x hp plan < l2Copies x hp plan :=
  Nat.mod_lt _ ρ.copies_pos

theorem L2Req.div_lt (ρ : L2Req x hp plan) : ρ.1.1/l2Copies x hp plan < slabWidth x hp :=
  (Nat.div_lt_iff_lt_mul ρ.copies_pos).2 ρ.2.1

/-- The copy `(channel,i,j)` of a request. -/
def L2Req.copy (ρ : L2Req x hp plan) :=
  (l2Rank x hp plan).symm ⟨ρ.1.1%l2Copies x hp plan,ρ.mod_lt⟩

/-- The endpoint of a request. -/
def L2Req.endpoint (ρ : L2Req x hp plan) : Fin (x.len*(2*(mid x hp+outer x hp)+1)) :=
  ⟨ρ.1.1/l2Copies x hp plan,ρ.div_lt⟩

variable (x hp plan)

/-- The operand data of the request's endpoint factor (the lets of
`physicalFullFoldRunFactors` with `sourceGates`, and of
`selectorLowSourceGatedRegionalFoldFactors`): the cropped raw operand pair, the two blocks, the
normal vectors and the signs. -/
def l2Ops (ρ : L2Req x hp plan) :
    ((WalshOperandWords (mid x hp+outer x hp) → ℤ) × (WalshOperandWords (mid x hp+outer x hp) → ℤ)) ×
    (WalshBandBlock (mid x hp) (outer x hp) × WalshBandBlock (mid x hp) (outer x hp)) ×
    ((Fin (outer x hp) → Bool) × (Fin (outer x hp) → Bool)) ×
    ((Fin (outer x hp) → Bool) × (Fin (outer x hp) → Bool)) :=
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
  let raw := walshRegionalSourceGatedOperands good pair.1 pair.2
    (layout.physicalWalshBand false source good order (l/width))
    (layout.physicalWalshBand true source good order (r/width))
    plan.shiftsL plan.shiftsR plan.regions plan.sites plan.capL plan.capR ρ.copy.2.1 ρ.copy.2.2 run
  ⟨raw,(QL.1.val,QR.1.val),(QL.2.1,QR.2.1),(signsL,signsR)⟩

/-- The side's raw half (the `raw` let of `frontierL2P_cyclicSplit`). -/
def l2Raw (ρ : L2Req x hp plan) : AlignedRawHalf (mid x hp) (outer x hp) → ℤ :=
  let o := l2Ops x hp hn source plan ρ
  let eL := (binaryLocatorIndex (mid x hp) (outer x hp) o.2.1.1).symm
  let eR := (binaryLocatorIndex (mid x hp) (outer x hp) o.2.1.2).symm
  if ρ.1.2.1 then fun a => o.1.2 (a.1 ∘ eR,a.2 ∘ eL) else fun a => o.1.1 (a.1 ∘ eL,a.2 ∘ eR)

/-- The labels of the request (rows of the selector). -/
def l2Labels (ρ : L2Req x hp plan) : Fin (outer x hp) ⊕ Fin (outer x hp) → Bool × Bool :=
  let o := l2Ops x hp hn source plan ρ
  let labelsL : Fin (outer x hp) → Bool × Bool := fun j => (o.2.2.1.1 j,o.2.2.2.1 j)
  let labelsR : Fin (outer x hp) → Bool × Bool := fun j => (o.2.2.1.2 j,o.2.2.2.2 j)
  if ρ.1.2.1 then Sum.elim labelsR labelsL else Sum.elim labelsL labelsR

/-- The opposite axis of the request's channel. -/
def l2Opp (ρ : L2Req x hp plan) : Bool := selectorLowCyclicChannelAxis ρ.1.2.1 ρ.copy.1.val

/-- The leftover budget `M/2 - used` of the request's channel. -/
def l2Rem (ρ : L2Req x hp plan) : ℕ :=
  mid x hp/2-selectorLowChannelAxisUsed ρ.1.2.1 (l2Opp x hp plan ρ) ρ.copy.1.val

/-- The window cap of the request. -/
def l2Cap (ρ : L2Req x hp plan) : ℕ := l2Rem x hp plan ρ*l2Win x hp/outer x hp

variable [NeZero (outer x hp)] (hW : l2Win x hp ≤ outer x hp)

/-- The window sites of cyclic start `s`. -/
def l2Inside (ρ : L2Req x hp plan) (s : Fin (outer x hp)) : Fin (outer x hp) ⊕ Fin (outer x hp) → Prop :=
  fun i => i ∈ selectorLowMixedCyclicSites hW (l2Opp x hp plan ρ) s

instance (ρ : L2Req x hp plan) (s : Fin (outer x hp)) : DecidablePred (l2Inside x hp plan hW ρ s) :=
  fun i => inferInstanceAs (Decidable (i ∈ selectorLowMixedCyclicSites hW (l2Opp x hp plan ρ) s))

/-- The cyclic component of the channel root at start `s` (a column of the B2 bank). -/
def l2Comp (ρ : L2Req x hp plan) (s : Fin (outer x hp)) : LowRunOuterLetters (outer x hp) → ℤ[X] :=
  selectorLowCyclicComponent (budget := l2Rem x hp plan ρ) hW (l2Opp x hp plan ρ) s
    (lowRunChannelRoot ρ.1.2.1 (l2Raw x hp hn source plan ρ) ρ.copy.1.val)

/-- The piece of request `ρ` at cyclic start `s`. -/
def l2Piece (ρ : L2Req x hp plan) (s : Fin (outer x hp)) : ℤ :=
  (lowWindowRestrictedMixedRead (l2Inside x hp plan hW ρ s) (l2Cap x hp plan ρ)
    (l2Labels x hp hn source plan ρ) (l2Comp x hp hn source plan hW ρ s)).coeff ρ.1.2.2

end Pieces

/-! ## The math parts -/

set_option linter.unusedVariables false in
/-- (split, M) Each ragged read is the sum of its `k` pieces. Proof: unfold `l2Read`,
`oracleLightPhysicalLowEndpointFactors`, `physicalFullFoldRunFactors` (source-gated) and
`selectorLowSourceGatedRegionalFoldFactors`; the raw operands are `walshRegionalCrop`s
(`walshRegionalSourceGatedOperands`), so `frontierL2P_cyclicSplit` applies with the disjoint
cover and the half caps of `PlanRegional` (the last conjunct of `PlanGood`). -/
def frontierL2D_split.stmt {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (source : ℕ → ℤ) {plan : Plan x hp} {pairC : ℕ} (hGood : PlanGood x hp plan pairC)
    [NeZero (outer x hp)] (hW : l2Win x hp ≤ outer x hp) (ρ : L2Req x hp plan) (_ :
    l2Read x hp hn source plan ρ.1.1 ρ.1.2.1 ρ.1.2.2 =
      ∑ s : Fin (outer x hp), l2Piece x hp hn source plan hW ρ s) :
    Prop := True

/-- The scheduled entries `(t,a)`, `a < count` of job `t`. -/
abbrev L2Entry {w : ℕ} (jobs : ℕ → SelectorTileScheduledJob w) (total : ℕ) : Type :=
  Σ t : Fin total, Fin (jobs t.val).b.count

/-- The value of a scheduled entry. -/
def l2EntryValue {w : ℕ} {jobs : ℕ → SelectorTileScheduledJob w} {total : ℕ}
    (e : L2Entry jobs total) : ℤ :=
  ((jobs e.1.val).A*(jobs e.1.val).B) ((jobs e.1.val).rows e.2.val) ((jobs e.1.val).cols e.2.val)

open Classical in
/-- The cover certificate: every scheduled entry serves one valid request, scatters to its
ragged slot, and the entries of each request sum to its read. -/
def L2Cover (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)
    (plan : Plan x hp) {w : ℕ} (jobs : ℕ → SelectorTileScheduledJob w) (total stage : ℕ) : Prop :=
  ∃ req : L2Entry jobs total → L2Req x hp plan,
    (∀ e, (jobs e.1.val).scatter.base+(jobs e.1.val).request e.2.val =
      (stage : ℤ)+(selectorLowRaggedTarget (l2Active x hp plan) (req e).1.1 (req e).1.2.1
        (req e).1.2.2 : ℕ)) ∧
    ∀ ρ, ∑ e ∈ Finset.univ.filter (fun e => req e = ρ), l2EntryValue e =
      l2Read x hp hn source plan ρ.1.1 ρ.1.2.1 ρ.1.2.2

set_option linter.unusedVariables false in
/-- (cover, S/M) The cover certificate gives the staging sums. Proof: write
`contribution (stage+c)` as the sum over entries with target `c`, group by request
(`Finset.sum_fiberwise`), and compare with the definition of `l2RaggedValue` (its triple sum
runs over exactly the valid requests). -/
def frontierL2D_cover.stmt {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {w : ℕ} {jobs : ℕ → SelectorTileScheduledJob w}
    {total stage : ℕ} (h : L2Cover x hp hn source plan jobs total stage) (c : ℕ) (_ :
    ∑ j ∈ Finset.range total, (jobs j).contribution ((stage : ℤ)+c) =
      l2RaggedValue x hp hn source plan c) :
    Prop := True


/-! ## The facts with the cover certificate, and the bridge -/

/-- `L2Facts` with the sum clause replaced by the cover certificate. -/
def L2DFacts (B : H2QBudget) (T : H2QTiles) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)
    (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) : Prop :=
  12 ≤ T.w ∧ T.w ≤ h2WMax B.W (foldedScratchOracleTask.pars x) ∧ T.width = l2Packed x hp plan ∧
  128 ≤ T.stage ∧ (T.stage : ℤ)+T.width < (2 : ℤ)^(T.w-1) ∧
  (∀ z ∈ h2JobCells T.jobs T.total T.base, 128 ≤ z ∧ z ∉ h2Tracked T.stage T.width) ∧
  (∀ j < T.total, ∀ z ∈ h2PreparedCells (T.jobs j) (T.base+11*j),
    128 ≤ z ∧ (z : ℤ) ∉ h2Tracked T.stage T.width) ∧
  (∀ j < T.total, ∀ i < (T.jobs j).b.count,
    (T.jobs j).scatter.base+(T.jobs j).request i ∈ h2Tracked T.stage T.width) ∧
  SelectorTileScheduledLayout T.jobs T.base T.total (h2Tracked T.stage T.width) ∧
  L2Cover x hp hn source plan T.jobs T.total T.stage ∧
  (∀ c < T.width, h2QSigned T.w (l2RaggedValue x hp hn source plan c)) ∧
  7+(∑ j ∈ Finset.range T.total, selectorBatchDispatchCharge (T.jobs j).b.count (T.jobs j).fuel) ≤
    h2Clock B.KB B.NB B.gB (foldedScratchOracleTask.pars x) ∧
  h2QTileTime T ≤ h2Clock B.KB B.NB B.gB (foldedScratchOracleTask.pars x) ∧
  T.width ≤ h2Clock B.KB B.NB B.gB (foldedScratchOracleTask.pars x) ∧
  h2QTileCells T ≤ B.R (foldedScratchOracleTask.pars x)


/-- Postcondition of the dense writer, with the cover certificate. -/
def L2DDensed (ps : PlanStage) (B : H2QBudget) : L2Pred := fun lim x _ hp hn source plan gh mem live r fr =>
  L2LaidAt ps lim x hp source plan gh mem live gh.lay ∧ gh.lay+11 ≤ r ∧
  ∃ T : H2QTiles, H2QDenseIn2 B.menu T lim mem live r fr ∧ L2DFacts B T x hp hn source plan ∧
    h2QDenseTime T ≤ h2Clock B.KB B.NB B.gB (foldedScratchOracleTask.pars x) ∧
    T.org+T.hi ≤ fr+B.R (foldedScratchOracleTask.pars x)

/-- Weaken the postcondition of an L2 stage. -/
def L2Stage.mapPost {Pre Post Post' : L2Pred} (S : L2Stage Pre Post)
    (f : ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (gh : L2Ghost) (mem : ℕ → ℤ) (live : Set ℤ) (r fr : ℕ),
      Post lim x hp hn source plan gh mem live r fr → Post' lim x hp hn source plan gh mem live r fr) :
    L2Stage Pre Post' where
  lib := S.lib
  entry := S.entry
  K := S.K
  N := S.N
  g := S.g
  need := S.need
  need_poly := S.need_poly
  spec base P hInst lim d x _ hp hn source plan gh mem live r fr hPre hNeed := by
    obtain ⟨body,hBody,out,t,live',r',fr',ht,hExec,hRet,hFr,hR,hFr',hRec,hLive,hKeep,hPost⟩ :=
      S.spec base P hInst lim d x hp hn source plan gh mem live r fr hPre hNeed
    exact ⟨body,hBody,out,t,live',r',fr',ht,hExec,hRet,hFr,hR,hFr',hRec,hLive,hKeep,
      f lim x hp hn source plan gh out.mem live' r' fr' hPost⟩

/-! ## The code part -/

set_option linter.unusedVariables false in
/-- (write, XL) B2 + B3 code and the cost: the bank of components, selectors, requests, job
decision, format E2, the cover certificate (from `frontierL2D_split`, `frontierL2D_pieceTile`)
and the budget. See the module doc for the recommended internal split. -/
def frontierL2D_write.stmt (ps : PlanStage) (_ :
    ∃ B : H2QBudget, Nonempty (L2Stage (L2DPre ps) (L2DDensed ps B))) :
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
# L2 writer, pure part: the menu and the job family (definitions only)

## The job family

A *group* (`L2WGroup`) is
* the slab-free operand class: the two bands, the two blocks `QL.1`, `QR.1`, and the run;
* the side, the opposite axis, the remaining budget `rem` and the cyclic start;
* the window key, stored as its anchor labels.

Endpoints `q = slab·n²+pair` with the same `pair` have the same positions. So their bands,
blocks, labels and keys agree across slabs. Only the raw operand, and with it the component,
depends on the slab. A job is a chunk of one group:
* **rows** are slab-free position codes `pair < n²` (the A side, selectors of the labels);
* **cols** are triples `(slab, copy rank, degree)` (the B side, stored component coefficients);
* **inner** is the window coordinates `LowWindowCoordinate (sites opp start) (rem·W/k)`.

Every row × col entry of a job is a requested piece (`l2wReqOf`). The tile shape is the single
menu action `l2wAction`, of shape `(11/10,1,11)`. The slabs supply the `I^{11}` columns,
because `n/s ≥ I^{11}` with a large margin.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open scoped Matrix Polynomial

noncomputable section

/-! ## 1. The menu -/

/-- The tensor-loss allowance of the low action. The read slot's margin is
`(b+phase)·7.7·10⁻⁸`, and `I^{ε} = (4^M)^{ε/5}` uses `ε/5 = 2·10⁻¹²` of it. -/
def l2wEps : ℝ := 1/10^11

/-- The fixed low action of shape `(11/10,1,11)` with rank
`≤ inner^{121/10+ε}`, from `lowIntegerSelector_exists`. -/
theorem frontierL2W_action_exists : ∃ (t : ℕ) (a : SelectorArenaMenuAction), 0 < t ∧
    a.rows = (2^11)^t ∧ a.inner = (2^10)^t ∧ a.cols = (2^110)^t ∧
    (a.rank : ℝ) ≤ ((a.inner : ℕ) : ℝ)^(121/10+l2wEps) ∧
    a.rows*a.inner ≤ a.rank ∧ a.inner*a.cols ≤ a.rank ∧ a.rows*a.cols ≤ a.rank := by
  obtain ⟨t,r,ht,hr,h1,h2,h3,⟨F⟩⟩ := lowIntegerSelector_exists l2wEps (by norm_num [l2wEps])
  exact ⟨t,⟨(2^11)^t,(2^10)^t,(2^110)^t,r,F⟩,ht,rfl,rfl,rfl,hr,h1,h2,h3⟩

/-- The low action (one fixed shape for every job; only the tensor depth varies). -/
def l2wAction : SelectorArenaMenuAction :=
  Classical.choose (Classical.choose_spec frontierL2W_action_exists)

/-- The menu of the L2 budget: one action. Every job has `action = 0`. -/
def l2wMenu : List SelectorArenaMenuAction := [l2wAction]

theorem l2wAction_spec : ∃ t : ℕ, 0 < t ∧
    l2wAction.rows = (2^11)^t ∧ l2wAction.inner = (2^10)^t ∧ l2wAction.cols = (2^110)^t ∧
    (l2wAction.rank : ℝ) ≤ ((l2wAction.inner : ℕ) : ℝ)^(121/10+l2wEps) ∧
    l2wAction.rows*l2wAction.inner ≤ l2wAction.rank ∧
    l2wAction.inner*l2wAction.cols ≤ l2wAction.rank ∧ l2wAction.rows*l2wAction.cols ≤ l2wAction.rank :=
  ⟨Classical.choose frontierL2W_action_exists,
    Classical.choose_spec (Classical.choose_spec frontierL2W_action_exists)⟩

/-! ## 2. Groups, jobs and the decoding of an entry -/

/-- A row group. `start < k`. `key` is the anchor of the window key
(`lowWindowMixedGroupAnchor`), a canonical label vector. -/
structure L2WGroup (M k : ℕ) where
  bandL : ℕ
  bandR : ℕ
  blockL : Finset (Fin (M+k))
  blockR : Finset (Fin (M+k))
  run : ℕ
  side : Bool
  opp : Bool
  rem : ℕ
  start : ℕ
  key : Fin k ⊕ Fin k → Bool × Bool

/-- One job: a chunk of a group. `rows` are position codes `< n²`, `cols` are
`(slab, copy rank, degree)`. -/
structure L2WJob (M k : ℕ) where
  grp : L2WGroup M k
  depth : ℕ
  rows : List ℕ
  cols : List (ℕ × ℕ × ℕ)

/-! ### Choice-free enumeration of the window coordinates -/

/-- Public copy of the private `selectorLowMixedCyclicEmbed` (SelectorLowCyclicWindowRead): the
`j`-th window site is `start+j` on the selected axis. -/
def l2wSiteEmbed {k width : ℕ} [NeZero k] (hWidth : width ≤ k) (opposite : Bool) (start : Fin k) :
    Fin width ↪ (Fin k ⊕ Fin k) where
  toFun j := selectorLowCyclicAxis opposite (selectorLowCyclicWindowIndex hWidth start j)
  inj' := by
    intro i j h
    have hidx := selectorLowCyclicAxis_injective opposite h
    change start+(⟨i.val,i.isLt.trans_le hWidth⟩ : Fin k) =
      start+⟨j.val,j.isLt.trans_le hWidth⟩ at hidx
    have hv := congrArg Fin.val (add_left_cancel hidx)
    exact Fin.ext hv

theorem l2wSiteEmbed_mem {k width : ℕ} [NeZero k] (hWidth : width ≤ k) (opposite : Bool)
    (start : Fin k) (j : Fin width) :
    l2wSiteEmbed hWidth opposite start j ∈ selectorLowMixedCyclicSites hWidth opposite start :=
  Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩

/-- The axis coordinate of a mixed site. -/
def l2wSiteIndex {k : ℕ} : Fin k ⊕ Fin k → Fin k
  | .inl i => i
  | .inr i => i

theorem l2wSiteIndex_axis {k : ℕ} (opposite : Bool) (i : Fin k) :
    l2wSiteIndex (selectorLowCyclicAxis opposite i) = i := by
  cases opposite <;> rfl

/-- The offset of a window site from the start. -/
theorem l2wSiteOffset_lt {k width : ℕ} [NeZero k] (hWidth : width ≤ k) (opposite : Bool)
    (start : Fin k) {u : Fin k ⊕ Fin k} (hu : u ∈ selectorLowMixedCyclicSites hWidth opposite start) :
    (l2wSiteIndex u-start).val < width := by
  obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hu
  change (l2wSiteIndex (selectorLowCyclicAxis opposite (start+(⟨j.val,j.isLt.trans_le hWidth⟩ : Fin k)))-start).val < width
  rw [l2wSiteIndex_axis,add_sub_cancel_left]
  exact j.isLt

/-- The window sites in cyclic order, with an explicit inverse (no choice). -/
def l2wSiteDecode {k width : ℕ} [NeZero k] (hWidth : width ≤ k) (opposite : Bool) (start : Fin k) :
    Fin width ≃ ↥(Finset.univ : Finset {u // u ∈ selectorLowMixedCyclicSites hWidth opposite start}) where
  toFun j := ⟨⟨l2wSiteEmbed hWidth opposite start j,l2wSiteEmbed_mem hWidth opposite start j⟩,
    Finset.mem_univ _⟩
  invFun u := ⟨(l2wSiteIndex u.val.val-start).val,l2wSiteOffset_lt hWidth opposite start u.val.prop⟩
  left_inv j := by
    apply Fin.ext
    change (l2wSiteIndex (selectorLowCyclicAxis opposite (start+(⟨j.val,j.isLt.trans_le hWidth⟩ : Fin k)))-start).val = j.val
    rw [l2wSiteIndex_axis,add_sub_cancel_left]
  right_inv u := by
    obtain ⟨⟨u,hu⟩,hu'⟩ := u
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hu
    apply Subtype.ext; apply Subtype.ext
    change selectorLowCyclicAxis opposite (start+(⟨(l2wSiteIndex (selectorLowCyclicAxis opposite
      (start+(⟨j.val,j.isLt.trans_le hWidth⟩ : Fin k)))-start).val,by omega⟩ : Fin k)) =
        selectorLowCyclicAxis opposite (start+(⟨j.val,j.isLt.trans_le hWidth⟩ : Fin k))
    congr 2
    apply Fin.ext
    simp only [l2wSiteIndex_axis,add_sub_cancel_left]

/-- Size-graded enumeration of the subsets of size `≤ cap` of a finite site type, through a
site decoding: size `j` first, then the fixed-size visitor's order (cf.
`selectorLowGradedChannel`). -/
def l2wGraded {I : Type*} [Fintype I] [DecidableEq I] {W : ℕ} (decode : Fin W ≃ ↥(Finset.univ : Finset I))
    (cap : ℕ) : (Σ j : Fin (cap+1), Fin (W.choose j.val)) ≃ LowWindowCoordinate I cap := by
  let e (j : Fin (cap+1)) := selectorSubsetPackedRoute decode j.val
  refine (Equiv.sigmaCongrRight e).trans ?_
  refine
    { toFun := fun x => ⟨x.2.val,?_⟩
      invFun := fun x => ?_
      left_inv := ?_
      right_inv := ?_ }
  · have hx := (Finset.mem_powersetCard.mp x.2.property).2
    have := x.1.isLt
    omega
  · exact ⟨⟨x.val.card,Nat.lt_succ_of_le x.property⟩,
      ⟨x.val,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,rfl⟩⟩⟩
  · rintro ⟨j,s⟩
    have h : (⟨s.val.card,Nat.lt_succ_of_le (by
        have hs := (Finset.mem_powersetCard.mp s.property).2
        have := j.isLt
        omega)⟩ : Fin (cap+1)) = j :=
      Fin.ext ((Finset.mem_powersetCard.mp s.property).2)
    exact Sigma.subtype_ext h rfl
  · intro x
    exact Subtype.ext rfl


section Decode

variable (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)
  (plan : Plan x hp)

/-- The request `(job, side, degree)` of the entry `(row, col)` of group `g`. The endpoint is
`(slab·n²+row)·runs+run`. -/
def l2wReqOf (g : L2WGroup (mid x hp) (outer x hp)) (row : ℕ) (col : ℕ × ℕ × ℕ) : ℕ × Bool × ℕ :=
  (((col.1*(x.n*x.n)+row)*runs x hp+g.run)*l2Copies x hp plan+col.2.1,g.side,col.2.2)

/-- Decode an entry to a valid request (`none` for junk). -/
def l2wDec (g : L2WGroup (mid x hp) (outer x hp)) (row : ℕ) (col : ℕ × ℕ × ℕ) :
    Option (L2Req x hp plan) :=
  let ρ := l2wReqOf x hp plan g row col
  if h : ρ.1 < l2Jobs x hp plan ∧ ρ.2.2 < l2Active x hp plan ρ.1 then some ⟨ρ,h⟩ else none

variable {x hp plan}

/-- The slab-free position code of a request. -/
def L2Req.pair (ρ : L2Req x hp plan) : ℕ :=
  ((finProdFinEquiv (m := x.len) (n := runs x hp)).symm ρ.endpoint).1.val%(x.n*x.n)

/-- The column `(slab, copy rank, degree)` of a request. -/
def L2Req.col (ρ : L2Req x hp plan) : ℕ × ℕ × ℕ :=
  (((finProdFinEquiv (m := x.len) (n := runs x hp)).symm ρ.endpoint).1.val/(x.n*x.n),
    ρ.1.1%l2Copies x hp plan,ρ.1.2.2)

variable (x hp plan)

/-- Bands and blocks of a request's endpoint (the lets of `l2Ops`). -/
def l2wGeom (ρ : L2Req x hp plan) :
    ℕ × ℕ × Finset (Fin (mid x hp+outer x hp)) × Finset (Fin (mid x hp+outer x hp)) :=
  let M := mid x hp
  let k := outer x hp
  let p := (finProdFinEquiv (m := x.len) (n := 2*(M+k)+1)).symm ρ.endpoint
  let layout := oracleUnitPackedLayout x p.1.val hp
  let good := selectorPhysicalGoodCatalog M k
  let order := selectorPhysicalSortedSuffixRank good
  let width := selectorPhysicalBandWidth good
  let hw := selectorPhysicalBandWidth_pos good (selectorPhysicalGoodCatalog_density M k)
  let pos := layout.positions source hn
  let l := (finProdFinEquiv pos.1).val
  let r := (finProdFinEquiv pos.2).val
  let QL := order.symm ⟨l%width,Nat.mod_lt _ hw⟩
  let QR := order.symm ⟨r%width,Nat.mod_lt _ hw⟩
  (l/width,r/width,QL.1.val,QR.1.val)

variable [NeZero (outer x hp)] (hW : l2Win x hp ≤ outer x hp)

/-- The start of a group as an element of `Fin k`. -/
def l2wStart (g : L2WGroup (mid x hp) (outer x hp)) : Fin (outer x hp) :=
  ⟨g.start%outer x hp,Nat.mod_lt _ (NeZero.pos _)⟩

/-- The window sites of a group. -/
def l2wInside (g : L2WGroup (mid x hp) (outer x hp)) : Fin (outer x hp) ⊕ Fin (outer x hp) → Prop :=
  fun i => i ∈ selectorLowMixedCyclicSites hW g.opp (l2wStart x hp g)

instance (g : L2WGroup (mid x hp) (outer x hp)) : DecidablePred (l2wInside x hp hW g) :=
  fun i => inferInstanceAs (Decidable (i ∈ selectorLowMixedCyclicSites hW g.opp (l2wStart x hp g)))

/-- The window cap of a remaining budget. -/
def l2wCapOf (rem : ℕ) : ℕ := rem*l2Win x hp/outer x hp

/-- The inner dimension of a group: the window coordinates, counted by size
`Σ_{j ≤ cap} C(W,j)`. -/
def l2wInner (_hW : l2Win x hp ≤ outer x hp) (g : L2WGroup (mid x hp) (outer x hp)) : ℕ :=
  ∑ j : Fin (l2wCapOf x hp g.rem+1), (l2Win x hp).choose j.val

/-- The fixed, choice-free enumeration of the window coordinates: graded by size
(`finSigmaFinEquiv`), the subsets of one size in the order of the fixed-size visitor
(`selectorSubsetPackedRoute`), the sites in cyclic order from the start (`l2wSiteDecode`). -/
def l2wCoord (g : L2WGroup (mid x hp) (outer x hp)) :
    Fin (l2wInner x hp hW g) ≃ LowWindowCoordinate {u // l2wInside x hp hW g u} (l2wCapOf x hp g.rem) :=
  finSigmaFinEquiv.symm.trans
    (@l2wGraded {u // l2wInside x hp hW g u} (Finset.Subtype.fintype _) _ _
      (l2wSiteDecode hW g.opp (l2wStart x hp g)) (l2wCapOf x hp g.rem))

/-- The tensor depth of a group: the least `d ≥ 1` with `inner ≤ action.inner^d` (at least `1`,
as the tile fuel bound `runtimeBatchScatterFuel_logRate` needs `depth = log+1`). -/
def l2wDepth (g : L2WGroup (mid x hp) (outer x hp)) : ℕ :=
  max 1 (Nat.clog l2wAction.inner (l2wInner x hp hW g))

/-- The group of request `ρ` at start `s`. -/
def l2wGroupOf (ρ : L2Req x hp plan) (s : Fin (outer x hp)) : L2WGroup (mid x hp) (outer x hp) :=
  let geom := l2wGeom x hp hn source plan ρ
  { bandL := geom.1
    bandR := geom.2.1
    blockL := geom.2.2.1
    blockR := geom.2.2.2
    run := ((finProdFinEquiv (m := x.len) (n := runs x hp)).symm ρ.endpoint).2.val
    side := ρ.1.2.1
    opp := l2Opp x hp plan ρ
    rem := l2Rem x hp plan ρ
    start := s.val
    key := lowWindowMixedGroupAnchor (l2Inside x hp plan hW ρ s)
      (lowWindowMixedGroupKey (l2Inside x hp plan hW ρ s) (l2Labels x hp hn source plan ρ)) }

/-- The labels of entry `(row, col)` (zero for junk). -/
def l2wLabelsOf (g : L2WGroup (mid x hp) (outer x hp)) (row : ℕ) (col : ℕ × ℕ × ℕ) :
    Fin (outer x hp) ⊕ Fin (outer x hp) → Bool × Bool :=
  (l2wDec x hp plan g row col).elim (fun _ => (false,false)) (fun ρ => l2Labels x hp hn source plan ρ)

/-- The component of entry `(row, col)` at the group's start (zero for junk). -/
def l2wCompOf (g : L2WGroup (mid x hp) (outer x hp)) (row : ℕ) (col : ℕ × ℕ × ℕ) :
    LowRunOuterLetters (outer x hp) → ℤ[X] :=
  (l2wDec x hp plan g row col).elim 0 (fun ρ => l2Comp x hp hn source plan hW ρ (l2wStart x hp g))

/-- Entry `(r, c)` of the job's selector panel, padded by zero (ℕ indices, so that it does not
depend on the arena's types). Row `r` takes the labels of `(rows[r], cols[0])`. -/
def l2wAEntry (J : L2WJob (mid x hp) (outer x hp)) (r c : ℕ) : ℤ :=
  if h : r < J.rows.length ∧ c < l2wInner x hp hW J.grp then
    selectorLowGroupedDegreeSelector (l2wInside x hp hW J.grp) (l2wCapOf x hp J.grp.rem)
      (l2wCoord x hp hW J.grp)
      (fun a : Fin J.rows.length => l2wLabelsOf x hp hn source plan J.grp J.rows[a] (J.cols.headD (0,0,0)))
      ⟨r,h.1⟩ ⟨c,h.2⟩
  else 0

/-- Entry `(c, v)` of the job's stored panel, padded by zero. Column `v` stores the component
of `(rows[0], cols[v])` at degree `cols[v].2.2`. -/
def l2wBEntry (J : L2WJob (mid x hp) (outer x hp)) (c v : ℕ) : ℤ :=
  if h : c < l2wInner x hp hW J.grp ∧ v < J.cols.length then
    selectorLowGroupedDegreeStored (l2wInside x hp hW J.grp) (l2wCapOf x hp J.grp.rem)
      (l2wCoord x hp hW J.grp) (lowWindowMixedGroupKey (l2wInside x hp hW J.grp) J.grp.key)
      (fun b : Fin J.cols.length => l2wCompOf x hp hn source plan hW J.grp (J.rows.headD 0) J.cols[b])
      (fun b : Fin J.cols.length => J.cols[b].2.2) ⟨c,h.1⟩ ⟨v,h.2⟩
  else 0

/-! ## 3. Good plans and their realization -/

/-- An entry of a plan: job, row, column. -/
abbrev L2WSlot (D : List (L2WJob (mid x hp) (outer x hp))) : Type :=
  Σ j : Fin D.length, Fin D[j].rows.length × Fin D[j].cols.length

/-- (pure) A good plan:
* **exact cover**: every request and start has exactly one slot in its group, at its row and column;
* **no junk**: every slot decodes to a valid request whose group is the job's group;
* **shape**: depth `l2wDepth`, chunks no larger than the tile, nonempty;
* **grid chunking**: within a group, two row lists are equal or disjoint, and so are two column
  lists. At most one row chunk and at most one column chunk is partial. With exact cover, the
  jobs of a group are (row chunks) × (column chunks), which bounds the padding
  (`frontierL2W_panelFits`). -/
def L2WPlanGood (D : List (L2WJob (mid x hp) (outer x hp))) : Prop :=
  (∀ (ρ : L2Req x hp plan) (s : Fin (outer x hp)), ∃! e : L2WSlot x hp D,
    D[e.1].grp = l2wGroupOf x hp hn source plan hW ρ s ∧ D[e.1].rows[e.2.1] = ρ.pair ∧
      D[e.1].cols[e.2.2] = ρ.col) ∧
  (∀ e : L2WSlot x hp D, ∃ (ρ : L2Req x hp plan) (s : Fin (outer x hp)),
    ρ.1 = l2wReqOf x hp plan D[e.1].grp D[e.1].rows[e.2.1] D[e.1].cols[e.2.2] ∧
    D[e.1].grp = l2wGroupOf x hp hn source plan hW ρ s ∧ D[e.1].rows[e.2.1] = ρ.pair ∧
    D[e.1].cols[e.2.2] = ρ.col) ∧
  (∀ j : Fin D.length, D[j].depth = l2wDepth x hp hW D[j].grp ∧
    0 < D[j].rows.length ∧ D[j].rows.length ≤ l2wAction.rows^D[j].depth ∧
    0 < D[j].cols.length ∧ D[j].cols.length ≤ l2wAction.cols^D[j].depth) ∧
  (∀ i j : Fin D.length, D[i].grp = D[j].grp →
    (D[i].rows = D[j].rows ∨ D[i].rows.Disjoint D[j].rows) ∧
    (D[i].cols = D[j].cols ∨ D[i].cols.Disjoint D[j].cols) ∧
    (D[i].rows.length < l2wAction.rows^D[i].depth → D[j].rows.length < l2wAction.rows^D[j].depth →
      D[i].rows = D[j].rows) ∧
    (D[i].cols.length < l2wAction.cols^D[i].depth → D[j].cols.length < l2wAction.cols^D[j].depth →
      D[i].cols = D[j].cols))

/-- (pure) The tiles `T` realize the plan `D`: one job per plan entry, the fixed action, the
plan's depth, the dense row-major entry order `t = a·|cols|+b`, the scatter targets, and the
padded panels `l2wAEntry`/`l2wBEntry`. -/
def L2WRealizes (D : List (L2WJob (mid x hp) (outer x hp))) (T : H2QTiles) : Prop :=
  T.total = D.length ∧ ∀ j : Fin D.length,
    T.action j = 0 ∧ (T.jobs j).p.rows = l2wAction.rows ∧ (T.jobs j).p.inner = l2wAction.inner ∧
    (T.jobs j).p.cols = l2wAction.cols ∧ (T.jobs j).p.rank = l2wAction.rank ∧
    (T.jobs j).p.depth = D[j].depth ∧
    (T.jobs j).b.count = D[j].rows.length*D[j].cols.length ∧
    (∀ a b (ha : a < D[j].rows.length) (hb : b < D[j].cols.length),
      (finFunctionFinEquiv ((T.jobs j).rows (a*D[j].cols.length+b))).val = a ∧
      (finFunctionFinEquiv ((T.jobs j).cols (a*D[j].cols.length+b))).val = b ∧
        (T.jobs j).scatter.base+(T.jobs j).request (a*D[j].cols.length+b) =
          (T.stage : ℤ)+(selectorLowRaggedTarget (l2Active x hp plan)
            (l2wReqOf x hp plan D[j].grp D[j].rows[a] D[j].cols[b]).1
            (l2wReqOf x hp plan D[j].grp D[j].rows[a] D[j].cols[b]).2.1
            (l2wReqOf x hp plan D[j].grp D[j].rows[a] D[j].cols[b]).2.2 : ℕ)) ∧
    (∀ u c, (T.jobs j).A u c =
      l2wAEntry x hp hn source plan hW D[j] (finFunctionFinEquiv u).val (finFunctionFinEquiv c).val) ∧
    (∀ c v, (T.jobs j).B c v =
      l2wBEntry x hp hn source plan hW D[j] (finFunctionFinEquiv c).val (finFunctionFinEquiv v).val)

end Decode

/-- (pure) The output of the writer for one instance: either the degenerate case `k = 0` with no
jobs, or a good plan realized by `T`. -/
def L2WOut (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)
    (plan : Plan x hp) (T : H2QTiles) : Prop :=
  (outer x hp = 0 ∧ T.total = 0) ∨
  ∃ (_ : NeZero (outer x hp)) (hW : l2Win x hp ≤ outer x hp) (D : List (L2WJob (mid x hp) (outer x hp))),
    L2WPlanGood x hp hn source plan hW D ∧ L2WRealizes x hp hn source plan hW D T

/-- (pure) The plan-level output, before any tile exists (used by the native index/bank stages). -/
def L2WPlanOut (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)
    (plan : Plan x hp) (D : List (L2WJob (mid x hp) (outer x hp))) : Prop :=
  (outer x hp = 0 ∧ D = []) ∨
  ∃ (_ : NeZero (outer x hp)) (hW : l2Win x hp ≤ outer x hp), L2WPlanGood x hp hn source plan hW D

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, index stage: slab invariance of the groups

A request's group `l2wGroupOf ρ s` depends on `ρ` only through its slab-free position code
`ρ.pair`, its run, its side and its copy rank. The slab and the degree do not enter. This is the
product structure that makes every group a rectangle `rows × cols` (used by the plan of
`frontierL2W_index` and by `frontierL2W_cover`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open scoped Matrix Polynomial

noncomputable section

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
  {plan : Plan x hp}

omit [NeZero x.p] in
theorem l2w_oracleFoldRows_congr {q q' : ℕ} (h : q%(x.n*x.n) = q'%(x.n*x.n)) :
    oracleFoldRows x hn q = oracleFoldRows x hn q' := by
  simp only [oracleFoldRows,oracleFoldPair,h]

/-- The position codes of an endpoint depend only on its pair. -/
theorem l2w_positions_congr {q q' : ℕ} (h : q%(x.n*x.n) = q'%(x.n*x.n)) :
    (finProdFinEquiv ((oracleUnitPackedLayout x q hp).positions source hn).1).val =
        (finProdFinEquiv ((oracleUnitPackedLayout x q' hp).positions source hn).1).val ∧
    (finProdFinEquiv ((oracleUnitPackedLayout x q hp).positions source hn).2).val =
        (finProdFinEquiv ((oracleUnitPackedLayout x q' hp).positions source hn).2).val := by
  have hr := l2w_oracleFoldRows_congr (hn := hn) h
  simp only [OraclePackedLayout.positions,oracleUnitPackedLayout,hr]
  exact ⟨rfl,rfl⟩

/-- The endpoint index `q` of a request (its slab-major position, without the run). -/
abbrev L2Req.q (ρ : L2Req x hp plan) : ℕ :=
  ((finProdFinEquiv (m := x.len) (n := runs x hp)).symm ρ.endpoint).1.val

/-- The run of a request. -/
abbrev L2Req.run (ρ : L2Req x hp plan) : ℕ :=
  ((finProdFinEquiv (m := x.len) (n := runs x hp)).symm ρ.endpoint).2.val

theorem L2Req.copy_congr {ρ ρ' : L2Req x hp plan}
    (h : ρ.1.1%l2Copies x hp plan = ρ'.1.1%l2Copies x hp plan) : ρ.copy = ρ'.copy := by
  simp only [L2Req.copy,h]

theorem l2wGeom_congr {ρ ρ' : L2Req x hp plan} (h : ρ.q%(x.n*x.n) = ρ'.q%(x.n*x.n)) :
    l2wGeom x hp hn source plan ρ = l2wGeom x hp hn source plan ρ' := by
  obtain ⟨h1,h2⟩ := l2w_positions_congr (hp := hp) (hn := hn) (source := source) h
  simp only [l2wGeom]
  rw [h1,h2]

theorem l2Labels_congr {ρ ρ' : L2Req x hp plan} (h : ρ.q%(x.n*x.n) = ρ'.q%(x.n*x.n))
    (hs : ρ.1.2.1 = ρ'.1.2.1) :
    l2Labels x hp hn source plan ρ = l2Labels x hp hn source plan ρ' := by
  obtain ⟨h1,h2⟩ := l2w_positions_congr (hp := hp) (hn := hn) (source := source) h
  simp only [l2Labels,l2Ops,hs]
  rw [h1,h2]

theorem l2Opp_congr {ρ ρ' : L2Req x hp plan} (hs : ρ.1.2.1 = ρ'.1.2.1)
    (hc : ρ.1.1%l2Copies x hp plan = ρ'.1.1%l2Copies x hp plan) :
    l2Opp x hp plan ρ = l2Opp x hp plan ρ' := by
  simp only [l2Opp,hs,L2Req.copy_congr hc]

theorem l2Rem_congr {ρ ρ' : L2Req x hp plan} (hs : ρ.1.2.1 = ρ'.1.2.1)
    (hc : ρ.1.1%l2Copies x hp plan = ρ'.1.1%l2Copies x hp plan) :
    l2Rem x hp plan ρ = l2Rem x hp plan ρ' := by
  simp only [l2Rem,l2Opp_congr hs hc,hs,L2Req.copy_congr hc]

/-- (slab invariance) The group of a request at a start depends only on its pair, run, side
and copy rank. -/
theorem l2wGroupOf_congr [NeZero (outer x hp)] (hW : l2Win x hp ≤ outer x hp)
    {ρ ρ' : L2Req x hp plan} (h : ρ.q%(x.n*x.n) = ρ'.q%(x.n*x.n)) (hr : ρ.run = ρ'.run)
    (hs : ρ.1.2.1 = ρ'.1.2.1) (hc : ρ.1.1%l2Copies x hp plan = ρ'.1.1%l2Copies x hp plan)
    (s : Fin (outer x hp)) :
    l2wGroupOf x hp hn source plan hW ρ s = l2wGroupOf x hp hn source plan hW ρ' s := by
  have hg := l2wGeom_congr (hn := hn) (source := source) h
  have hl := l2Labels_congr (hn := hn) (source := source) h hs
  have ho := l2Opp_congr hs hc
  have hm := l2Rem_congr hs hc
  have hi : l2Inside x hp plan hW ρ s = l2Inside x hp plan hW ρ' s := by
    funext i; simp only [l2Inside,ho]
  simp only [l2wGroupOf,hg,hs,ho,hm,hl]
  have hk : ∀ (P Q : Fin (outer x hp) ⊕ Fin (outer x hp) → Prop) [DecidablePred P] [DecidablePred Q],
      P = Q → lowWindowMixedGroupAnchor P (lowWindowMixedGroupKey P (l2Labels x hp hn source plan ρ')) =
        lowWindowMixedGroupAnchor Q (lowWindowMixedGroupKey Q (l2Labels x hp hn source plan ρ')) := by
    intro P Q _ _ hPQ
    subst hPQ
    congr
  rw [hk _ _ hi]
  congr 1

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer: sub-skeleton of `frontierL2D_write`

## Native stages (code), in order

| part | stage | size |
|---|---|---|
| `frontierL2W_index` | `L2DPre → L2WIndexed`: positions, bands, blocks, labels and keys of every slab-free endpoint `(pair, run)`; bucket by group (CSR); chunk; write the plan `D` | M/L |
| `frontierL2W_bank` | `L2WIndexed → L2WBanked`: B2. For each cell (bands, blocks, slab, run, pair, side): the raw operand, channel roots (Yates over the `2M` inner half-sites), cyclic components, then the outer Yates transform to every key; scatter into every job's padded `B` panel | XL |
| `frontierL2W_emit` | `L2WBanked → L2WEmitted`: B3. The `A` panels (degree selectors), request/offset lists, spec words, the E2 header, `T.w`, `T.stage` | L |

## Math parts (pure)

| part | content | size |
|---|---|---|
| `frontierL2W_cover` | `L2WOut ⇒ L2Cover` (exact cover + `frontierL2D_pieceTile` + `frontierL2D_split`; group invariance of labels and components across slabs; degenerate case) | M |
| `frontierL2W_bankFits` | the B2 operation count `l2wBankWork` fits `h2Clock` (root line: exponent `3-b+φ-0.0974(b+φ)` against the read slot `3-b+0.40305(b+φ)`) | L (most uncertain) |
| `frontierL2W_panelFits` | padded `A`/`B` panels and plan words `Σ_j l2wPanelWork D[j]` fit `h2Clock` (hypothesis of bank and emit) | M/L |
| `frontierL2W_cost` | dispatch charge, dense time, tile time, width ≤ `h2Clock` (`frontierH2C5B_prodClock_done`, `frontierL2P_levelStartup_done`, the key inventory `Σ_κ 4^{2k} ≤ (n·side)²`, `slabs ≥ inner^{11}`) | L |
| `frontierL2W_signed` | ragged values fit `l2wWLow` bits | M |
| `frontierL2W_cells` | polynomial space `R` | S/M |
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open scoped Matrix Polynomial

noncomputable section

/-! ## Design constants -/

/-- The former fixed `W` of the budget. The width constant is now chosen by the emit stage
(`frontierL2W_emit : ∃ W, …`): the fixed action has size `2^{Θ(t)}` with an opaque `t`, so no fixed
constant is provably enough. Kept for the stated helpers that still mention it. -/
def l2wWc : ℕ := 66

/-- The word width that the emit stage uses at least (`frontierL2W_signed` needs it). It is far
below the `Emod` ceiling `65·log₂(2n)`. -/
def l2wWLow (pars : List ℕ) : ℕ := 9*(Nat.log 2 (parN pars)+2)+64

/-- The space of one job in the region: the whole arena `[start,endAddress]` (coefficients,
metadata, both packed operands, the trace workspaces, products and reserves), the division table,
`5·count` for the request/result arrays, the ids, the offsets and the tracked accumulator, and
`39` for the descriptor row and the scatter words. The offsets are banked by start (cell
`O+s·width+c`): every ragged slot is requested by exactly `outer` entries (`l2Packed` is the
number of requests), so the banks use `outer·width = Σ count` cells in all, and the tracked
region `[stage, stage+width)` (inside `[lo, hi)`, between the batch arrays and the arenas) uses
`width ≤ Σ count` more. -/
def l2wJobCells {w : ℕ} (J : SelectorTileScheduledJob w) : ℕ :=
  (J.p.endAddress+1-J.p.start)+J.d.bits+5*J.b.count+39

/-- The region bound of the emitted tiles. -/
def l2wRegion (T : H2QTiles) : ℕ := ∑ j ∈ Finset.range T.total, l2wJobCells (T.jobs j)

/-- (code-level facts) The parts of `L2DFacts` that the emit stage establishes by construction. -/
def L2WLay (W : ℕ) (T : H2QTiles) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (plan : Plan x hp) : Prop :=
  12 ≤ T.w ∧ T.w ≤ h2WMax W (foldedScratchOracleTask.pars x) ∧
  l2wWLow (foldedScratchOracleTask.pars x) ≤ T.w ∧ T.width = l2Packed x hp plan ∧
  128 ≤ T.stage ∧ (T.stage : ℤ)+T.width < (2 : ℤ)^(T.w-1) ∧
  (∀ z ∈ h2JobCells T.jobs T.total T.base, 128 ≤ z ∧ z ∉ h2Tracked T.stage T.width) ∧
  (∀ j < T.total, ∀ z ∈ h2PreparedCells (T.jobs j) (T.base+11*j),
    128 ≤ z ∧ (z : ℤ) ∉ h2Tracked T.stage T.width) ∧
  (∀ j < T.total, ∀ i < (T.jobs j).b.count,
    (T.jobs j).scatter.base+(T.jobs j).request i ∈ h2Tracked T.stage T.width) ∧
  SelectorTileScheduledLayout T.jobs T.base T.total (h2Tracked T.stage T.width) ∧
  T.hi-T.lo ≤ l2wRegion T ∧ (∀ j < T.total, (T.jobs j).d.bits ≤ T.w)

/-! ## The B2 operation count -/

/-- The B2 operation count (data-independent), per cell
`(bandL, bandR, blockL, blockR, slab, run, pair, side)`:
* `root`: the raw table on `12^{M+k}` words and the channel roots (Yates over the inner half-sites);
* `yates`: for each start, opposite axis and channel level `a`, the outer transform to every key
  (`4^{2k}/2^W` keys, `ball(W, rem·W/k)` coordinates with `2·rem ≤ M-a`), every degree, a
  `2k+1` factor for the transform depth. -/
def l2wBankWork (x : OracleInst) (hp : 0 < x.p) (plan : Plan x hp) : ℕ :=
  let M := mid x hp
  let k := outer x hp
  let W := l2Win x hp
  let good := (selectorPhysicalGoodCatalog M k).card
  let bands := x.n*oracleUnitSide x.p/selectorPhysicalBandWidth (selectorPhysicalGoodCatalog M k)+1
  let cells := bands^2*((x.n+x.s-1)/x.s)*runs x hp*(plan.shiftsL.length*plan.shiftsR.length)*2*good^2
  let root := 12^(M+k)*(2*(M+k)+1)
  let yates := k*2*(4^(2*k)/2^W+1)*
    (∑ a ∈ Finset.range (selectorLowFullFoldCutoff M),
      (2*M).choose a*binaryBallVolume W ((M-a)/2*W/k))*selectorLowFullFoldCutoff M*(2*k+1)
  cells*(root+yates)

/-- A work count fits the H2 clock for every good plan. -/
def L2WWorkFits (pairC : ℕ) (work : ∀ (x : OracleInst) (hp : 0 < x.p), Plan x hp → ℕ) : Prop :=
  ∃ (K N : ℕ) (g : List ℕ → ℕ), ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (plan : Plan x hp),
    PlanGood x hp plan pairC → work x hp plan ≤ h2Clock K N g (foldedScratchOracleTask.pars x)

/-- Padded panel cells and plan words of one job: the padded `A` panel `(rows·inner)^d`, the
padded `B` panel `(inner·cols)^d`, and the row and column lists. -/
def l2wPanelWork {M k : ℕ} (J : L2WJob M k) : ℕ :=
  (l2wAction.rows*l2wAction.inner)^J.depth+(l2wAction.inner*l2wAction.cols)^J.depth+
    J.rows.length+J.cols.length

/-- The padded panels and the plan scan of every good plan fit the H2 clock. The bank
(`B` panels, scan of `D`) and the emit stage (`A` panels) consume it. -/
def L2WPanelFits (pairC : ℕ) : Prop :=
  ∃ (K N : ℕ) (g : List ℕ → ℕ), ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) [NeZero (outer x hp)] (hW : l2Win x hp ≤ outer x hp)
    (D : List (L2WJob (mid x hp) (outer x hp))),
    PlanGood x hp plan pairC → L2WPlanGood x hp hn source plan hW D →
    (D.map l2wPanelWork).sum ≤ h2Clock K N g (foldedScratchOracleTask.pars x)

/-! ## Memory formats of the intermediate stages -/

/-- Code of a key (base 4, sites in `finSumFinEquiv` order). -/
def l2wKeyCode {k : ℕ} (key : Fin k ⊕ Fin k → Bool × Bool) : ℕ :=
  ∑ i : Fin (k+k), ((if (key (finSumFinEquiv.symm i)).1 then 1 else 0)+
    (if (key (finSumFinEquiv.symm i)).2 then 2 else 0))*4^i.val

/-- The ten words of a group. -/
def l2wGroupWords {M k : ℕ} (g : L2WGroup M k) : List ℤ :=
  [(g.bandL : ℤ),(g.bandR : ℤ),(siteMask g.blockL : ℤ),(siteMask g.blockR : ℤ),(g.run : ℤ),
    (if g.side then 1 else 0),(if g.opp then 1 else 0),(g.rem : ℤ),(g.start : ℤ),(l2wKeyCode g.key : ℤ)]

/-- The plan `D` in memory at record `r` (`[fr, tab, #jobs, lay, B]`): per job an 8-word row
`[rowPtr, #rows, colPtr, #cols, depth, groupPtr, 0, 0]`, the row codes, the column triples and the
group words. Everything is live and below `fr`. `lay` is the layout record of the pass (`gh.lay`,
from which `stop = mem (lay+10)` gives the pass context) and `B` the good count `pcB x hp`, so a
later stage reaches all its inputs from its record alone. -/
def L2WPlanAt {M k : ℕ} (D : List (L2WJob M k)) (lay B : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) (r fr : ℕ) :
    Prop :=
  ∃ tab : ℕ, Seg mem r [(fr : ℤ),(tab : ℤ),(D.length : ℤ),(lay : ℤ),(B : ℤ)] ∧
    oracleLightDenseSpan live r 5 ∧ r+5 ≤ tab ∧ tab+8*D.length ≤ fr ∧ oracleLightDenseSpan live tab (8*D.length) ∧
    ∀ j : Fin D.length, ∃ rp cp gp : ℕ,
      Seg mem (tab+8*j.val) [(rp : ℤ),(D[j].rows.length : ℤ),(cp : ℤ),(D[j].cols.length : ℤ),
        (D[j].depth : ℤ),(gp : ℤ),0,0] ∧
      (∀ a : Fin D[j].rows.length, mem (rp+a.val) = D[j].rows[a]) ∧
      (∀ b : Fin D[j].cols.length, Seg mem (cp+3*b.val)
        [(D[j].cols[b].1 : ℤ),(D[j].cols[b].2.1 : ℤ),(D[j].cols[b].2.2 : ℤ)]) ∧
      Seg mem gp (l2wGroupWords D[j].grp) ∧
      rp+D[j].rows.length ≤ fr ∧ cp+3*D[j].cols.length ≤ fr ∧ gp+10 ≤ fr ∧
      oracleLightDenseSpan live rp D[j].rows.length ∧ oracleLightDenseSpan live cp (3*D[j].cols.length) ∧
      oracleLightDenseSpan live gp 10

/-- After the index stage: the layout carried at `lay`, and a plan `D` at the record. -/
def L2WIndexed (ps : PlanStage) : L2Pred := fun lim x _ hp hn source plan gh mem live r fr =>
  L2LaidAt ps lim x hp source plan gh mem live gh.lay ∧ gh.lay+11 ≤ r ∧
  ∃ D : List (L2WJob (mid x hp) (outer x hp)),
    L2WPlanOut x hp hn source plan D ∧ L2WPlanAt D gh.lay (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card mem live r fr

/-- The `B` panels of a good plan in dense padded layout: panel `j` at `mem (bt+j)`. -/
def L2WPanelsAt (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)
    (plan : Plan x hp) (D : List (L2WJob (mid x hp) (outer x hp))) (mem : ℕ → ℤ) (live : Set ℤ)
    (bt fr : ℕ) : Prop :=
  (outer x hp = 0 ∧ D = []) ∨
  ∃ (_ : NeZero (outer x hp)) (hW : l2Win x hp ≤ outer x hp),
    L2WPlanGood x hp hn source plan hW D ∧ bt+D.length ≤ fr ∧ oracleLightDenseSpan live bt D.length ∧
    ∀ j : Fin D.length, ∃ b : ℕ, mem (bt+j.val) = b ∧
      b+(l2wAction.inner*l2wAction.cols)^D[j].depth ≤ fr ∧
      oracleLightDenseSpan live b ((l2wAction.inner*l2wAction.cols)^D[j].depth) ∧
      ∀ (c : Fin D[j].depth → Fin l2wAction.inner) (v : Fin D[j].depth → Fin l2wAction.cols),
        mem (b+h2QDenseIndex c v) =
          l2wBEntry x hp hn source plan hW D[j] (finFunctionFinEquiv c).val (finFunctionFinEquiv v).val

/-- After the bank stage: record `[fr, planRec, bt, lay, B]` (`lay = gh.lay`, `B = pcB x hp`, the good count, written out), the
plan (kept) and the `B` panels. -/
def L2WBanked (ps : PlanStage) : L2Pred := fun lim x _ hp hn source plan gh mem live r fr =>
  L2LaidAt ps lim x hp source plan gh mem live gh.lay ∧ gh.lay+11 ≤ r ∧
  ∃ (pr bt : ℕ) (D : List (L2WJob (mid x hp) (outer x hp))),
    Seg mem r [(fr : ℤ),(pr : ℤ),(bt : ℤ),(gh.lay : ℤ),((selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card : ℤ)] ∧ oracleLightDenseSpan live r 5 ∧
    r+5 ≤ fr ∧ gh.lay+11 ≤ pr ∧ pr < r ∧ L2WPlanAt D gh.lay (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card mem live pr r ∧
    L2WPanelsAt x hp hn source plan D mem live bt r

/-- After the emit stage: format E2 for tiles `T` realizing the plan, with the code-level facts
(width constant `W`). -/
def L2WEmitted (ps : PlanStage) (W : ℕ) : L2Pred := fun lim x _ hp hn source plan gh mem live r fr =>
  L2LaidAt ps lim x hp source plan gh mem live gh.lay ∧ gh.lay+11 ≤ r ∧
  ∃ T : H2QTiles, H2QDenseIn2 l2wMenu T lim mem live r fr ∧ L2WOut x hp hn source plan T ∧
    L2WLay W T x hp plan

/-! ## Math parts -/

set_option linter.unusedVariables false in
/-- (cover, M) A realized good plan gives the cover certificate. Proof: `req e` is the
decoded request of the slot of `e` (`t = a·|cols|+b`). Then:
* targets come from `L2WRealizes`;
* the entry value is `l2wAEntry*l2wBEntry`, which is `selectorLowGroupedPaddedMatrix` of the
  selector/stored panels;
* the labels and components of the representative `(rows[a], cols[0])` and `(rows[0], cols[b])`
  equal those of `(rows[a], cols[b])`, since bands, blocks, labels and keys are slab-free and
  the key anchor determines the key (`lowWindowMixedGroupAnchor_key`);
* so `frontierL2D_pieceTile_done` gives `l2Piece ρ s`;
* exact cover makes the fiber of `ρ` biject with the `k` starts, and `frontierL2D_split` sums.

When `outer = 0` there are no requests: `1 < p` makes `mid = 0` force `s = 0`, hence
`x.len = 0` and `l2Jobs = 0`. -/
def frontierL2W_cover.stmt {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {pairC : ℕ} (hP : 1 < x.p)
    (hGood : PlanGood x hp plan pairC) {T : H2QTiles} (h : L2WOut x hp hn source plan T) (_ :
    L2Cover x hp hn source plan T.jobs T.total T.stage) :
    Prop := True

set_option linter.unusedVariables false in
/-- (bankFits, L; the most uncertain part) The B2 work fits the clock. Exponents (log_n,
`e = b+φ`, `4^M ≍ sp`):
* cells·good² ≈ `(n·side/4^k)²·(n/s)`, since `bands·|good|·4^k ≈ n·side`;
* `12^{M+k} ≈ (4^M)^{c·log₄12}` with `c = 10.107`;
* so root ≈ `n^{3-b+φ+e(c·log₄12-2(c-1))} = n^{3-b+φ-0.09740e}`, against the read slot
  `3-b+e·reads`, `reads = 0.403054777`. This holds iff `φ ≤ 1.0020·b`, and h2Regular gives
  `φ ≤ b+10⁻¹⁴`. At `φ = b` the margin is `4·10⁻⁵`;
* yates ≤ (startup of `frontierL2W_cost`)·`inner^{-1/10}`.

Off the regular set, `g` bounds the count via `shiftsL.length, shiftsR.length ≤ 2^M`. -/
def frontierL2W_bankFits.stmt (pairC : ℕ) (_ : L2WWorkFits pairC l2wBankWork) :
    Prop := True

set_option linter.unusedVariables false in
/-- (panelFits, M/L) The padded panels and the plan words fit the clock. Proof: as the dense
time of `frontierL2W_cost`. `depth = clog_{a.inner} inner(g)` gives `a.inner^d ≤ a.inner·inner(g)`;
every column chunk of a group but the last is full (`cols(group) ≥ slabs ≥ a.cols^d`), and the
chunking conjunct of `L2WPlanGood` bounds the partial row chunks. So the sum is at most
`O(1)·Σ_groups (rows+a.inner^{0.1·d}·inner)·(inner·cols)·inner^{ε}`, which the
`frontierL2P_levelStartup_done` inventory fits. -/
def frontierL2W_panelFits.stmt (pairC : ℕ) (_ : L2WPanelFits pairC) :
    Prop := True

set_option linter.unusedVariables false in
/-- (cost, L) The clocks of `L2DFacts`/`L2DDensed`.
* dispatch: `frontierH2C5B_prodClock_done` with `qBits ≤ degree·log²`, rows = entries
  `= k·#requests ≤ k·l2WidthMax` at local rate `ψ < reads`;
* core fuel per job: `rank^d·poly(d) ≤ (inner_d)^{121/10+ε}`. Chunking gives
  `Σ ≤ entries·inner^{ε'} + Σ_{group,colchunk} cols·inner^{11/10+ε'}`;
* the second sum runs over all possible groups. Use `Σ_κ #keys·2^W = Σ_κ 4^{2k} ≤ (n·side)²·runs`,
  then `frontierL2P_levelStartup_done` (`C(2M,a)·(4^M)^{1/2}·ball^{11/10} ≤ #ch·2^W`), giving
  `n^{3-b}·#ch·(p/s)^{1/2}·polylog`;
* every column chunk but the last is full, because `cols(group) ≥ slabs = ⌈n/s⌉ ≥ action.cols^d`
  for `n ≥ N` (`(4^M)^{2.44} ≤ n^{0.22} ≪ n^{1-b}`);
* dense time: `Σ (rows·inner)^d+(inner·cols)^d ≤` the same two sums;
* tile time: `Σ h2QJobDescTime ≤ #jobs·(menu words + poly d)`;
* width: `frontierL2P_packed` and `frontierL2Bd_widthEnv`. -/
def frontierL2W_cost.stmt (pairC W : ℕ) (_ : ∃ (KB NB : ℕ) (gB : List ℕ → ℕ),
    ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)
      (plan : Plan x hp) (T : H2QTiles), 1 < x.p → PlanGood x hp plan pairC →
      L2WOut x hp hn source plan T → L2WLay W T x hp plan →
      7+(∑ j ∈ Finset.range T.total, selectorBatchDispatchCharge (T.jobs j).b.count (T.jobs j).fuel) ≤
        h2Clock KB NB gB (foldedScratchOracleTask.pars x) ∧
      h2QTileTime T ≤ h2Clock KB NB gB (foldedScratchOracleTask.pars x) ∧
      T.width ≤ h2Clock KB NB gB (foldedScratchOracleTask.pars x) ∧
      h2QDenseTime T ≤ h2Clock KB NB gB (foldedScratchOracleTask.pars x)) :
    Prop := True

set_option linter.unusedVariables false in
/-- (signed, M) Every ragged value fits `l2wWLow` bits:
`|l2Read| ≤ 12^{M+k}·2^{2M}·(entry bound)` (`physicalFullFoldRunFactors_channel_abs_le`),
and `M ≤ log₂n/8+1` from `(sp)^4 ≤ n`. -/
def frontierL2W_signed.stmt {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {pairC : ℕ} (hGood : PlanGood x hp plan pairC)
    (hFit : (x.s*x.p)^4 ≤ x.n) {w : ℕ}
    (hw : l2wWLow (foldedScratchOracleTask.pars x) ≤ w) (_ :
    ∀ c < l2Packed x hp plan, h2QSigned w (l2RaggedValue x hp hn source plan c)) :
    Prop := True

set_option linter.unusedVariables false in
/-- (cells, S/M) A polynomial space bound for the region, the spec table and the tile stage.
Proof: `T.total ≤ entries ≤ k·l2WidthMax`, `depth ≤ log`, `count ≤ entries`, `2^w ≤ (4n)^{66}`. -/
def frontierL2W_cells.stmt (pairC W : ℕ) (_ : ∃ (s k : ℕ) (R : List ℕ → ℕ) (_ : ∀ pars, R pars ≤ polyBound s k pars),
    ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)
      (plan : Plan x hp) (T : H2QTiles), PlanGood x hp plan pairC →
      L2WOut x hp hn source plan T → L2WLay W T x hp plan →
      h2QTileCells T ≤ R (foldedScratchOracleTask.pars x) ∧
      9+20*T.total+l2wRegion T ≤ R (foldedScratchOracleTask.pars x)) :
    Prop := True

/-! ## Native parts -/

set_option linter.unusedVariables false in
/-- (index, native M/L) Positions, classes, labels and keys of the `n²·runs` slab-free endpoints,
for both sides, both axes and all `k` starts. Then a counting sort by group, chunking, and the
plan table. Work `n²·polylog`. `l2Win ≤ outer` and the degenerate `outer = 0 ⇒ D = []` are
decided here. -/
def frontierL2W_index.stmt (ps : PlanStage) (_ : Nonempty (L2Stage (L2DPre ps) (L2WIndexed ps))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (bank, native XL) B2 under the work bound. Per cell: raw table, channel roots, cyclic
components, outer transform, scatter into the padded `B` panels of the cell's jobs.
`hFit` pays the per-cell arithmetic. The root term allows only `O(M+k)` steps per raw word
(`2(M+k)+1`), so `walshRawAddress` must be updated incrementally (packed XOR / Gray code), not
recomputed. `hPanel` pays zeroing the padded `B` panels and scanning `D`. -/
def frontierL2W_bank.stmt (ps : PlanStage) (hFit : L2WWorkFits ps.pairC l2wBankWork)
    (hPanel : L2WPanelFits ps.pairC) (_ :
    Nonempty (L2Stage (L2WIndexed ps) (L2WBanked ps))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (emit, native L) B3: selectors into the `A` panels, request lists `a·|cols|+b ↦` ragged
targets, offsets, spec words with `action = 0`, the E2 header. `T.w := l2wWLow pars` and
`T.stage` above the region. Relocation: every address inside `T` (`base`, `lo`, `hi`, `stage`, job
cells, scatter targets) is raw. Emit takes raw `lo := 128` and `T.org := fr+9+20·total-128` (E2),
where `fr` is emit's output free pointer. Emit pads it, `fr ≥ 119` (e.g. `fr := max(fr₀,119)`, with
the skipped cells inside its frame), so the subtraction is exact. `L2WOut` states no address
and needs no change. The A/B panels, request and offset lists stay at Light addresses below `fr` (`aPtr`, `bPtr`,
…). `L2WRealizes` and `L2WLay` only state raw addresses and values, so they need no shift. -/
def frontierL2W_emit.stmt (ps : PlanStage) (hPanel : L2WPanelFits ps.pairC) (_ :
    ∃ W : ℕ, Nonempty (L2Stage (L2WBanked ps) (L2WEmitted ps W))) :
    Prop := True

/-! ## Composition -/

/-- The budget from the cost and cells constants. -/
def l2wBudget (KB NB : ℕ) (gB : List ℕ → ℕ) (W s k : ℕ) (R : List ℕ → ℕ)
    (hR : ∀ pars, R pars ≤ polyBound s k pars) : H2QBudget :=
  ⟨l2wMenu,KB,NB,gB,W,R,s,k,hR⟩



end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-! `omega_lite`: `omega` after discarding every hypothesis that is not a plain ℕ/ℤ
(in)equality free of "state-like" variables, so that `omega` is not slowed by huge contexts. -/

open Lean Elab Tactic Meta

namespace OmegaLite

def isNumTy (e : Expr) : Bool := e.isConstOf ``Nat || e.isConstOf ``Int

partial def keepHyp (bad : Array FVarId) (ty : Expr) : MetaM Bool := do
  let ty ← whnfR (← instantiateMVars ty)
  if ty.isAppOf ``And && ty.getAppNumArgs == 2 then
    return !(ty.hasAnyFVar (fun f => bad.contains f)) &&
      ((← keepHyp bad ty.appFn!.appArg!) || (← keepHyp bad ty.appArg!))
  let okHead :=
    (ty.isAppOf ``LE.le || ty.isAppOf ``LT.lt || ty.isAppOf ``GE.ge || ty.isAppOf ``GT.gt ||
      ty.isAppOf ``Eq || ty.isAppOf ``Ne) && ty.getAppNumArgs ≥ 3 && isNumTy ty.getAppArgs[0]!
  if !okHead then return false
  return !(ty.hasAnyFVar (fun f => bad.contains f))

elab "omega_lite" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let lctx ← getLCtx
    let mut bad : Array FVarId := #[]
    for d in lctx do
      if d.isImplementationDetail then continue
      let ty ← whnfR (← instantiateMVars d.type)
      if (ty.getAppFn.constName?.map (·.toString.endsWith "State")).getD false || ty.isAppOf ``Set then bad := bad.push d.fvarId
    let mut toClear : Array FVarId := #[]
    for d in lctx do
      if d.isImplementationDetail then continue
      if !(← isProp d.type) then continue
      if !(← keepHyp bad d.type) then toClear := toClear.push d.fvarId
    let mut g' := g
    for f in toClear.reverse do
      g' ← g'.tryClear f
    replaceMainGoal [g']
  evalTactic (← `(tactic| omega))

elab "pos_lite" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let mut g' := g
    let mut ds : Array LocalDecl := #[]
    for d in (← getLCtx) do
      ds := ds.push d
    for d in ds.reverse do
      if d.isImplementationDetail then continue
      if ← isProp d.type then g' ← g'.tryClear d.fvarId
    replaceMainGoal [g']
  evalTactic (← `(tactic| positivity))

def isNumTy' (e : Expr) : Bool :=
  e.isConstOf ``Nat || e.isConstOf ``Int || e.isConstOf ``Real || e.isConstOf ``Rat

def keepNl (bad : Array FVarId) (ty : Expr) : MetaM Bool := do
  let ty ← whnfR (← instantiateMVars ty)
  let okHead :=
    (ty.isAppOf ``LE.le || ty.isAppOf ``LT.lt || ty.isAppOf ``GE.ge || ty.isAppOf ``GT.gt ||
      ty.isAppOf ``Eq) && ty.getAppNumArgs ≥ 3 && isNumTy' ty.getAppArgs[0]!
  if !okHead then return false
  if ty.approxDepth.toNat > 14 then return false
  return !(ty.hasAnyFVar (fun f => bad.contains f))

elab "prune_ctx" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let mut ds : Array LocalDecl := #[]
    for d in (← getLCtx) do
      ds := ds.push d
    let mut bad : Array FVarId := #[]
    for d in ds do
      if d.isImplementationDetail then continue
      let ty ← whnfR (← instantiateMVars d.type)
      if (ty.getAppFn.constName?.map (·.toString.endsWith "State")).getD false || ty.isAppOf ``Set then bad := bad.push d.fvarId
    let mut g' := g
    for d in ds.reverse do
      if d.isImplementationDetail then continue
      if !(← isProp d.type) then continue
      if !(← keepNl bad d.type) then g' ← g'.tryClear d.fvarId
    replaceMainGoal [g']

macro "nl_lite" : tactic => `(tactic| first | (prune_ctx; nlinarith) | nlinarith)
macro "nl_lite" " [" ts:term,* "]" : tactic =>
  `(tactic| first | (prune_ctx; nlinarith [$ts,*]) | nlinarith [$ts,*])

end OmegaLite

end
