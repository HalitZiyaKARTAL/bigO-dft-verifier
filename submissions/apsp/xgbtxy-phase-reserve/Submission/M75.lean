import Submission.M4
import Submission.M6
import Submission.M62
import Submission.M69
import Submission.M70
import Submission.M71
import Submission.M72
import Submission.M73

set_option autoImplicit true
set_option maxHeartbeats 800000

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, index stage: sub-skeleton of `frontierL2W_index`

## Design

Write `M = mid`, `k = outer`, `W = l2Win`, `B = |good|`, `width = B·4^k`. An endpoint is
`q = slab·n²+pair`; positions, bands, blocks, labels and keys depend on `pair` only
. A request's group (`l2wGroupOf`) is the **pair group**
`l2wPairGroup pair run side opp rem start`, where `(opp, rem)` is the *class* of the copy rank
(`l2wOppOf`, `l2wRemOf`). So every group is a rectangle:

* rows = the pairs `< n²` with the group's **signature** `l2wPairSig` (bands, block masks, key code)
  at `(side, opp, start)`;
* cols = `l2wColsOf side opp rem`, the explicit list `(slab, copy, degree)` of the class
  (slab-major, then copy, then degree).

The plan is the grid chunking `l2wGridJobs` of every group, with rows chunked by
`action.rows^d` and cols by `action.cols^d` (`l2wIxPlan`). A job's row list is a slice of the
bucket of its group, and its column list is a slice of its class list. No list is copied; the plan
table only holds pointers into these arrays.

Everything native-facing is explicit: `l2wGeomAt`, `l2wLabelsAt`, `l2wAnchorAt`, `l2wKeyAt`
mirror the lets of `l2Ops`/`l2wGeom` at a pair, with the window test `l2wInsideAt` written as
`(i+k-start) mod k < W` (no `Fin`-valued embedding). The catalog is the ascending list
`l2wSorted` of good masks (`Finset.sort`, not `equivFin`). Every stored value (bands `≤ n²`,
masks `< 2^{M+k}`, key codes `< 16^k`, copy ranks, degrees) is a function of `x`, `source` and
`plan`, hence independent of `fr`.

## Native stages (`L2Stage`s, frame `[0,r,fr]`)

| part | stage | content | size |
|---|---|---|---|
| `frontierL2WI_setup` | `L2DPre → L2WISetup` | read the pass context; call the proved locator and catalog phases (`frontierP_coverWriter_closed` parts, frame `coverArgVals fr₀ fr`) at `ptr = fr`; copy `Γ.2`; sort the `B` catalog masks (rank counting, `O(B²)`) | M |
| `frontierL2WI_pairs` | `L2WISetup → L2WIPairs` | for every pair `< n²`: the residue `μ(ab+pair) mod p`, positions `l, r`, bands `l/width`, sorted rank `(l mod width)/4^k` → mask, label bits, the GF(2) signs `(Γ.2|_{Qᶜ})ᵀ·bits`, and the key code for each `(side, opp, start)` | L |
| `frontierL2WI_cols` | `L2WIPairs → L2WICols` | per copy rank `c`: decode the channel (graded visitor), `(opp, rem)` per side, `active c` from the lengths array; the class lists `l2wColsOf` | M/L |
| `frontierL2WI_buckets` | `L2WICols → L2WIBuckets` | per `(side, opp, start)`: LSD radix sort of `[0,n²)` by the signature (`radixPass`/`countSort`, base `n²`, `O(1)` digits), then bucket offsets | L |
| `frontierL2WI_jobs` | `L2WIBuckets → L2WIOut` | decide `k = 0` / `W ≤ k`; per `(side, opp, start, bucket, run, rem)` with a nonempty class: depth `clog_{a.inner} inner(rem)`, chunk, write the group words and the 8-word job rows, then the record `[fr, tab, #jobs]` | L |

`need.word` of the jobs stage must cover the menu constants `l2wAction.rows/inner/cols`
(their exponent `t` is not explicit); `PolyNeedN` allows any constant factor.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open scoped Matrix Polynomial

noncomputable section

/-! ## 1. Explicit pair-level data -/

section PairData

variable (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)

/-- The ascending list of the good masks (the order of `selectorPhysicalSortedSuffixRank`). -/
def l2wSorted : List ℕ :=
  ((selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).map selectorPhysicalGoodMask).sort

/-- The two physical suffixes of the endpoint `q` (the `QL, QR` lets of `l2Ops`). -/
def l2wSuffixAt (q : ℕ) :
    SelectorPhysicalSuffix (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)) ×
      SelectorPhysicalSuffix (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)) :=
  let M := mid x hp
  let k := outer x hp
  let layout := oracleUnitPackedLayout x q hp
  let good := selectorPhysicalGoodCatalog M k
  let order := selectorPhysicalSortedSuffixRank good
  let width := selectorPhysicalBandWidth good
  let hw := selectorPhysicalBandWidth_pos good (selectorPhysicalGoodCatalog_density M k)
  let pos := layout.positions source hn
  let l := (finProdFinEquiv pos.1).val
  let r := (finProdFinEquiv pos.2).val
  (order.symm ⟨l%width,Nat.mod_lt _ hw⟩,order.symm ⟨r%width,Nat.mod_lt _ hw⟩)

/-- Bands and blocks of the endpoint `q` (`l2wGeom` at an index). -/
def l2wGeomAt (q : ℕ) :
    ℕ × ℕ × Finset (Fin (mid x hp+outer x hp)) × Finset (Fin (mid x hp+outer x hp)) :=
  let M := mid x hp
  let k := outer x hp
  let p := q
  let layout := oracleUnitPackedLayout x p hp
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

/-- The four slab-free words of the endpoint `q`: bands and block masks. -/
def l2wPairWords (q : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let g := l2wGeomAt x hp hn source q
  (g.1,g.2.1,siteMask g.2.2.1,siteMask g.2.2.2)

/-- The labels of the endpoint `q` on side `side` (`l2Labels` at an index). -/
def l2wLabelsAt (q : ℕ) (side : Bool) : Fin (outer x hp) ⊕ Fin (outer x hp) → Bool × Bool :=
  let k := outer x hp
  let QL := (l2wSuffixAt x hp hn source q).1
  let QR := (l2wSuffixAt x hp hn source q).2
  let pair := deterministicBinaryLocatorMatrices (mid x hp) k Finset.univ
  let signsL := (walshVectorEquiv k).symm ((walshOuterRestriction pair.2 QL.1.val)ᵀ *ᵥ
    walshVectorEquiv k QR.2.2)
  let signsR := (walshVectorEquiv k).symm ((walshOuterRestriction pair.2 QR.1.val)ᵀ *ᵥ
    walshVectorEquiv k QL.2.2)
  let labelsL : Fin k → Bool × Bool := fun j => (QL.2.1 j,signsL j)
  let labelsR : Fin k → Bool × Bool := fun j => (QR.2.1 j,signsR j)
  if side then Sum.elim labelsR labelsL else Sum.elim labelsL labelsR

/-- The window test without `Fin` arithmetic: site `i` of the selected axis is inside iff
`(i+k-start mod k) mod k < W`. -/
def l2wInsideAt (opp : Bool) (start : ℕ) : Fin (outer x hp) ⊕ Fin (outer x hp) → Bool
  | .inl i => !opp && decide ((i.val+outer x hp-start%outer x hp)%outer x hp < l2Win x hp)
  | .inr i => opp && decide ((i.val+outer x hp-start%outer x hp)%outer x hp < l2Win x hp)

/-- The anchor labels (`lowWindowMixedGroupAnchor` written out): inside the window only the
pair bit is kept, outside both labels. -/
def l2wAnchorAt (labels : Fin (outer x hp) ⊕ Fin (outer x hp) → Bool × Bool) (opp : Bool)
    (start : ℕ) : Fin (outer x hp) ⊕ Fin (outer x hp) → Bool × Bool := fun u =>
  if l2wInsideAt x hp opp start u then
    (match u with
      | .inl _ => ((labels u).1,false)
      | .inr _ => (false,(labels u).2))
  else labels u

/-- The key code of the endpoint `q` at `(side, opp, start)`. -/
def l2wKeyAt (q : ℕ) (side opp : Bool) (start : ℕ) : ℕ :=
  l2wKeyCode (l2wAnchorAt x hp (l2wLabelsAt x hp hn source q side) opp start)

/-- The bucket signature of a pair at `(side, opp, start)`. -/
def l2wPairSig (q : ℕ) (side opp : Bool) (start : ℕ) : (ℕ × ℕ × ℕ × ℕ) × ℕ :=
  (l2wPairWords x hp hn source q,l2wKeyAt x hp hn source q side opp start)

/-- The group of pair `q` with run, side, class `(opp, rem)` and start. -/
def l2wPairGroup (q run : ℕ) (side opp : Bool) (rem start : ℕ) : L2WGroup (mid x hp) (outer x hp) :=
  let geom := l2wGeomAt x hp hn source q
  { bandL := geom.1
    bandR := geom.2.1
    blockL := geom.2.2.1
    blockR := geom.2.2.2
    run := run
    side := side
    opp := opp
    rem := rem
    start := start
    key := l2wAnchorAt x hp (l2wLabelsAt x hp hn source q side) opp start }

end PairData

/-! ## 2. Copy classes and column lists -/

section Classes

variable (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (plan : Plan x hp)

/-- Number of slabs `⌈n/s⌉` (`x.len = slabs·n²`). -/
def l2wSlabs : ℕ := (x.n+x.s-1)/x.s

/-- The opposite axis of copy rank `c` on side `side` (`l2Opp`). -/
def l2wOppOf (side : Bool) (c : ℕ) : Bool :=
  if h : c < l2Copies x hp plan then
    selectorLowCyclicChannelAxis side ((l2Rank x hp plan).symm ⟨c,h⟩).1.val
  else false

/-- The remaining budget of copy rank `c` on side `side` (`l2Rem`). -/
def l2wRemOf (side : Bool) (c : ℕ) : ℕ :=
  if h : c < l2Copies x hp plan then
    mid x hp/2-selectorLowChannelAxisUsed side (l2wOppOf x hp plan side c)
      ((l2Rank x hp plan).symm ⟨c,h⟩).1.val
  else 0

/-- The column list of the class `(side, opp, rem)`: slab-major, then copy rank, then degree. -/
def l2wColsOf (side opp : Bool) (rem : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (l2wSlabs x)).flatMap fun slab =>
    ((List.range (l2Copies x hp plan)).filter fun c =>
        l2wOppOf x hp plan side c == opp && l2wRemOf x hp plan side c == rem).flatMap fun c =>
      (List.range (l2Active x hp plan c)).map fun deg => (slab,c,deg)

/-- Class index `rem+(M/2+1)·(opp+2·side)`, below `4·(M/2+1)`. -/
def l2wKappa (side opp : Bool) (rem : ℕ) : ℕ :=
  rem+(mid x hp/2+1)*((if opp then 1 else 0)+2*(if side then 1 else 0))

end Classes

/-- Index `start+k·(opp+2·side)` of `(side, opp, start)`, below `4k`. -/
def l2wTau (k : ℕ) (side opp : Bool) (start : ℕ) : ℕ :=
  start+k*((if opp then 1 else 0)+2*(if side then 1 else 0))

/-! ## 3. The plan: items and grid chunking -/

/-- One group, as the index stage finds it: the class, the start, the run, and the bucket
`rows` (its pairs). The columns are `l2wColsOf side opp rem`. -/
structure L2WIItem where
  side : Bool
  opp : Bool
  start : ℕ
  run : ℕ
  rem : ℕ
  rows : List ℕ

/-- The `c`-chunks of a list (the last one may be shorter). -/
def l2wChunks {α : Type*} (c : ℕ) (l : List α) : List (List α) :=
  (List.range ((l.length+c-1)/c)).map fun i => (l.drop (i*c)).take c

section Plan

variable (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)
  (plan : Plan x hp)

/-- The identity of an item: class, start, run and the signature of its rows. -/
def l2wIKey (it : L2WIItem) : Bool × Bool × ℕ × ℕ × ℕ × ((ℕ × ℕ × ℕ × ℕ) × ℕ) :=
  (it.side,it.opp,it.start,it.run,it.rem,l2wPairSig x hp hn source (it.rows.headD 0) it.side it.opp it.start)

/-- (pure, choice-free) What the index stage establishes about its items:
* each item is a nonempty duplicate-free bucket: exactly the pairs `< n²` with its signature;
  its class list is nonempty, its start `< k` and its run `< runs`;
* distinct items have distinct identities;
* every `(side, opp, start, run, rem, pair)` with a nonempty class list is in some item. -/
def L2WIGrid (items : List L2WIItem) : Prop :=
  (∀ it ∈ items, it.start < outer x hp ∧ it.run < runs x hp ∧ it.rows ≠ [] ∧ it.rows.Nodup ∧
    l2wColsOf x hp plan it.side it.opp it.rem ≠ [] ∧
    ∀ q, q ∈ it.rows ↔ (q < x.n*x.n ∧
      l2wPairSig x hp hn source q it.side it.opp it.start =
        l2wPairSig x hp hn source (it.rows.headD 0) it.side it.opp it.start)) ∧
  (items.map (l2wIKey x hp hn source)).Nodup ∧
  ∀ (side opp : Bool) (start run rem q : ℕ), start < outer x hp → run < runs x hp → q < x.n*x.n →
    l2wColsOf x hp plan side opp rem ≠ [] →
    ∃ it ∈ items, it.side = side ∧ it.opp = opp ∧ it.start = start ∧ it.run = run ∧
      it.rem = rem ∧ q ∈ it.rows

variable [NeZero (outer x hp)] (hW : l2Win x hp ≤ outer x hp)

/-- The grid chunking of one group. -/
def l2wGridJobs (g : L2WGroup (mid x hp) (outer x hp)) (rows : List ℕ) (cols : List (ℕ × ℕ × ℕ)) :
    List (L2WJob (mid x hp) (outer x hp)) :=
  let d := l2wDepth x hp hW g
  (l2wChunks (l2wAction.rows^d) rows).flatMap fun R =>
    (l2wChunks (l2wAction.cols^d) cols).map fun C => ⟨g,d,R,C⟩

/-- The plan of a list of items: item by item, row chunk by row chunk, column chunk by column
chunk. The group of an item is the pair group of its first row. -/
def l2wIxPlan (items : List L2WIItem) : List (L2WJob (mid x hp) (outer x hp)) :=
  items.flatMap fun it =>
    l2wGridJobs x hp hW
      (l2wPairGroup x hp hn source (it.rows.headD 0) it.run it.side it.opp it.rem it.start) it.rows
      (l2wColsOf x hp plan it.side it.opp it.rem)

end Plan

/-! ## 4. Memory formats of the internal stages -/

section Formats

variable (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)
  (plan : Plan x hp)

/-- The sorted good masks at `srt`, below `top`. -/
def L2WSortedAt (mem : ℕ → ℤ) (live : Set ℤ) (srt top : ℕ) : Prop :=
  (l2wSorted x hp).length = pcB x hp ∧
  (∀ j < pcB x hp, mem (srt+j) = (((l2wSorted x hp)[j]?.getD 0 : ℕ) : ℤ)) ∧
  srt+pcB x hp ≤ top ∧ oracleLightDenseSpan live srt (pcB x hp)

/-- The outer locator matrix `Γ.2` (row-major, `k × (M+k)`) at `xi`, below `top`. -/
def L2WGammaAt (mem : ℕ → ℤ) (live : Set ℤ) (xi top : ℕ) : Prop :=
  (∀ (i : Fin (outer x hp)) (q : Fin (pcW x hp)),
    mem (xi+i.val*pcW x hp+q.val) = (((pcΓ x hp).2 i q).val : ℤ)) ∧
  xi+outer x hp*pcW x hp ≤ top ∧ oracleLightDenseSpan live xi (outer x hp*pcW x hp)

/-- Row stride of the pair table: four words and `4k` key codes. -/
def l2wPairStride : ℕ := 4+4*outer x hp

/-- The pair table at `pt`, below `top`: row `q < n²` holds `l2wPairWords q` and the key codes
`l2wKeyAt q side opp start` at offset `4+l2wTau k side opp start`. -/
def L2WPairTabAt (mem : ℕ → ℤ) (live : Set ℤ) (pt top : ℕ) : Prop :=
  (∀ q < x.n*x.n,
    Seg mem (pt+q*l2wPairStride x hp)
      [((l2wPairWords x hp hn source q).1 : ℤ),((l2wPairWords x hp hn source q).2.1 : ℤ),
        ((l2wPairWords x hp hn source q).2.2.1 : ℤ),((l2wPairWords x hp hn source q).2.2.2 : ℤ)] ∧
    ∀ (side opp : Bool) (start : ℕ), start < outer x hp →
      mem (pt+q*l2wPairStride x hp+4+l2wTau (outer x hp) side opp start) =
        (l2wKeyAt x hp hn source q side opp start : ℤ)) ∧
  pt+x.n*x.n*l2wPairStride x hp ≤ top ∧ oracleLightDenseSpan live pt (x.n*x.n*l2wPairStride x hp)

/-- The class lists at `ct`, below `top`: class `κ = l2wKappa side opp rem` has the header
`[cp, len]` at `ct+2κ` and the triples of `l2wColsOf side opp rem` at `cp`. -/
def L2WColsAt (mem : ℕ → ℤ) (live : Set ℤ) (ct top : ℕ) : Prop :=
  ct+2*(4*(mid x hp/2+1)) ≤ top ∧ oracleLightDenseSpan live ct (2*(4*(mid x hp/2+1))) ∧
  ∀ (side opp : Bool) (rem : ℕ), rem ≤ mid x hp/2 → ∃ cp : ℕ,
    Seg mem (ct+2*l2wKappa x hp side opp rem)
      [(cp : ℤ),((l2wColsOf x hp plan side opp rem).length : ℤ)] ∧
    (∀ b : Fin (l2wColsOf x hp plan side opp rem).length, Seg mem (cp+3*b.val)
      [((l2wColsOf x hp plan side opp rem)[b].1 : ℤ),((l2wColsOf x hp plan side opp rem)[b].2.1 : ℤ),
        ((l2wColsOf x hp plan side opp rem)[b].2.2 : ℤ)]) ∧
    cp+3*(l2wColsOf x hp plan side opp rem).length ≤ top ∧
    oracleLightDenseSpan live cp (3*(l2wColsOf x hp plan side opp rem).length)

/-- The buckets at `bt`, below `top`: for each `(side, opp, start)` the header `[πp, nb, op]` at
`bt+3τ`, a permutation `π` of `[0,n²)` at `πp` and offsets `off 0 = 0 < … < off nb = n²` at
`op`; the pairs of one bucket `[off b, off (b+1))` share their signature, and different
buckets have different signatures. -/
def L2WBucketsAt (mem : ℕ → ℤ) (live : Set ℤ) (bt top : ℕ) : Prop :=
  bt+3*(4*outer x hp) ≤ top ∧ oracleLightDenseSpan live bt (3*(4*outer x hp)) ∧
  ∀ (side opp : Bool) (start : ℕ), start < outer x hp →
    ∃ (πp nb op : ℕ) (π off : ℕ → ℕ),
      Seg mem (bt+3*l2wTau (outer x hp) side opp start) [(πp : ℤ),(nb : ℤ),(op : ℤ)] ∧
      (∀ i < x.n*x.n, mem (πp+i) = (π i : ℤ) ∧ π i < x.n*x.n) ∧
      (∀ i < x.n*x.n, ∀ j < x.n*x.n, π i = π j → i = j) ∧
      (∀ b ≤ nb, mem (op+b) = (off b : ℤ)) ∧
      off 0 = 0 ∧ off nb = x.n*x.n ∧ (∀ b < nb, off b < off (b+1)) ∧
      (∀ b < nb, ∀ i, off b ≤ i → i < off (b+1) →
        l2wPairSig x hp hn source (π i) side opp start =
          l2wPairSig x hp hn source (π (off b)) side opp start) ∧
      (∀ b < nb, ∀ b' < nb, b ≠ b' →
        l2wPairSig x hp hn source (π (off b)) side opp start ≠
          l2wPairSig x hp hn source (π (off b')) side opp start) ∧
      πp+x.n*x.n ≤ top ∧ op+nb+1 ≤ top ∧
      oracleLightDenseSpan live πp (x.n*x.n) ∧ oracleLightDenseSpan live op (nb+1)

end Formats

/-! ## 5. Stage predicates -/

/-- After setup: record `[fr, srt, xi, lay, B]` (`lay = gh.lay` reaches the pass context through
`stop = mem (lay+10)`; `B = pcB`), the sorted catalog and `Γ.2`. -/
def L2WISetup (ps : PlanStage) : L2Pred := fun lim x _ hp _ source plan gh mem live r fr =>
  L2LaidAt ps lim x hp source plan gh mem live gh.lay ∧ gh.lay+11 ≤ r ∧
  ∃ srt xi : ℕ, Seg mem r [(fr : ℤ),(srt : ℤ),(xi : ℤ),(gh.lay : ℤ),(pcB x hp : ℤ)] ∧
    oracleLightDenseSpan live r 5 ∧ r+5 ≤ fr ∧ gh.lay+11 ≤ srt ∧ gh.lay+11 ≤ xi ∧
    L2WSortedAt x hp mem live srt r ∧ L2WGammaAt x hp mem live xi r

/-- After the pair table: record `[fr, srt, xi, lay, B, pt]`. -/
def L2WIPairs (ps : PlanStage) : L2Pred := fun lim x _ hp hn source plan gh mem live r fr =>
  L2LaidAt ps lim x hp source plan gh mem live gh.lay ∧ gh.lay+11 ≤ r ∧
  ∃ srt xi pt : ℕ, Seg mem r [(fr : ℤ),(srt : ℤ),(xi : ℤ),(gh.lay : ℤ),(pcB x hp : ℤ),(pt : ℤ)] ∧
    oracleLightDenseSpan live r 6 ∧ r+6 ≤ fr ∧ gh.lay+11 ≤ srt ∧ gh.lay+11 ≤ xi ∧ gh.lay+11 ≤ pt ∧
    L2WSortedAt x hp mem live srt r ∧ L2WGammaAt x hp mem live xi r ∧
    L2WPairTabAt x hp hn source mem live pt r

/-- After the class lists: record `[fr, srt, xi, lay, B, pt, ct]`. -/
def L2WICols (ps : PlanStage) : L2Pred := fun lim x _ hp hn source plan gh mem live r fr =>
  L2LaidAt ps lim x hp source plan gh mem live gh.lay ∧ gh.lay+11 ≤ r ∧
  ∃ srt xi pt ct : ℕ,
    Seg mem r [(fr : ℤ),(srt : ℤ),(xi : ℤ),(gh.lay : ℤ),(pcB x hp : ℤ),(pt : ℤ),(ct : ℤ)] ∧
    oracleLightDenseSpan live r 7 ∧ r+7 ≤ fr ∧ gh.lay+11 ≤ srt ∧ gh.lay+11 ≤ xi ∧
    gh.lay+11 ≤ pt ∧ gh.lay+11 ≤ ct ∧
    L2WSortedAt x hp mem live srt r ∧ L2WGammaAt x hp mem live xi r ∧
    L2WPairTabAt x hp hn source mem live pt r ∧ L2WColsAt x hp plan mem live ct r

/-- After the buckets: record `[fr, srt, xi, lay, B, pt, ct, bt]`. -/
def L2WIBuckets (ps : PlanStage) : L2Pred := fun lim x _ hp hn source plan gh mem live r fr =>
  L2LaidAt ps lim x hp source plan gh mem live gh.lay ∧ gh.lay+11 ≤ r ∧
  ∃ srt xi pt ct bt : ℕ,
    Seg mem r [(fr : ℤ),(srt : ℤ),(xi : ℤ),(gh.lay : ℤ),(pcB x hp : ℤ),(pt : ℤ),(ct : ℤ),(bt : ℤ)] ∧
    oracleLightDenseSpan live r 8 ∧ r+8 ≤ fr ∧ gh.lay+11 ≤ srt ∧ gh.lay+11 ≤ xi ∧
    gh.lay+11 ≤ pt ∧ gh.lay+11 ≤ ct ∧ gh.lay+11 ≤ bt ∧
    L2WSortedAt x hp mem live srt r ∧ L2WGammaAt x hp mem live xi r ∧
    L2WPairTabAt x hp hn source mem live pt r ∧ L2WColsAt x hp plan mem live ct r ∧
    L2WBucketsAt x hp hn source mem live bt r

/-- The native output of the index stage: the plan of a grid of items (or no job when
`k = 0`) at the record. -/
def L2WIOut (ps : PlanStage) : L2Pred := fun lim x _ hp hn source plan gh mem live r fr =>
  L2LaidAt ps lim x hp source plan gh mem live gh.lay ∧ gh.lay+11 ≤ r ∧
  ((outer x hp = 0 ∧ L2WPlanAt ([] : List (L2WJob (mid x hp) (outer x hp))) gh.lay (pcB x hp) mem live r fr) ∨
    ∃ (_ : NeZero (outer x hp)) (hW : l2Win x hp ≤ outer x hp) (items : List L2WIItem),
      L2WIGrid x hp hn source plan items ∧
      L2WPlanAt (l2wIxPlan x hp hn source plan hW items) gh.lay (pcB x hp) mem live r fr)

end

end Frontier
end APSPResearch

/-! ## 6a. Proofs of the math parts -/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open scoped Matrix Polynomial

noncomputable section

theorem l2wWin_le_proof {x : OracleInst} {hp : 0 < x.p} (hk : 0 < outer x hp) :
    l2Win x hp ≤ outer x hp := by
  have hM : 1 ≤ mid x hp := by
    by_contra h
    have h0 : mid x hp = 0 := by omega
    simp [outer, h0] at hk
  have hc : 10*mid x hp ≤ ⌈(10107/1000 : ℝ)*((mid x hp : ℕ) : ℝ)⌉₊ := by
    have h1 : ((10*mid x hp : ℕ) : ℝ) ≤ (10107/1000 : ℝ)*((mid x hp : ℕ) : ℝ) := by
      push_cast; nlinarith [(Nat.cast_nonneg (mid x hp) : (0:ℝ) ≤ _)]
    exact_mod_cast h1.trans (Nat.le_ceil _)
  show (36*mid x hp+24)/25 ≤ ⌈(10107/1000 : ℝ)*((mid x hp : ℕ) : ℝ)⌉₊ - mid x hp
  omega

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
  {plan : Plan x hp}

theorem l2w_inside_val {k : ℕ} (i s : Fin k) : (i.val+k-s.val%k)%k = (i-s).val := by
  rw [Fin.sub_def]
  simp only
  rw [Nat.mod_eq_of_lt s.isLt]
  congr 1
  omega

theorem l2w_mem_sites_iff [NeZero (outer x hp)] (hW : l2Win x hp ≤ outer x hp) (opp : Bool)
    (s : Fin (outer x hp)) (u : Fin (outer x hp) ⊕ Fin (outer x hp)) :
    u ∈ selectorLowMixedCyclicSites hW opp s ↔ l2wInsideAt x hp opp s.val u = true := by
  constructor
  · intro hu
    have hex : ∃ i, u = selectorLowCyclicAxis opp i ∧ (i-s).val < l2Win x hp := by
      obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hu
      refine ⟨s+⟨j.val,j.isLt.trans_le hW⟩,rfl,?_⟩
      rw [add_sub_cancel_left]
      exact j.isLt
    obtain ⟨i,rfl,hi⟩ := hex
    cases opp <;>
      simpa only [selectorLowCyclicAxis, l2wInsideAt, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
        Bool.true_and, decide_eq_true_eq, l2w_inside_val] using hi
  · intro hu
    have key : ∀ (i : Fin (outer x hp)), (i-s).val < l2Win x hp →
        selectorLowCyclicAxis opp i ∈ selectorLowMixedCyclicSites hW opp s := by
      intro i hi
      have hm := l2wSiteEmbed_mem hW opp s ⟨(i-s).val,hi⟩
      have he : l2wSiteEmbed hW opp s ⟨(i-s).val,hi⟩ = selectorLowCyclicAxis opp i := by
        change selectorLowCyclicAxis opp (s+(⟨(i-s).val,_⟩ : Fin _)) = _
        congr 1
        rw [show (⟨(i-s).val,_⟩ : Fin (outer x hp)) = i-s from Fin.ext rfl]
        exact add_sub_cancel s i
      rwa [he] at hm
    cases u with
    | inl i =>
      cases opp
      · simp only [l2wInsideAt, Bool.not_false, Bool.true_and, decide_eq_true_eq, l2w_inside_val] at hu
        exact key i hu
      · simp [l2wInsideAt] at hu
    | inr i =>
      cases opp
      · simp [l2wInsideAt] at hu
      · simp only [l2wInsideAt, Bool.true_and, decide_eq_true_eq, l2w_inside_val] at hu
        exact key i hu

end

end Frontier
end APSPResearch

namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open scoped Matrix Polynomial
noncomputable section
variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
  {plan : Plan x hp}

theorem l2w_anchor_eq {inside : Fin (outer x hp) ⊕ Fin (outer x hp) → Prop} [DecidablePred inside]
    (opp : Bool) (start : ℕ) (labels : Fin (outer x hp) ⊕ Fin (outer x hp) → Bool × Bool)
    (h : ∀ u, inside u ↔ l2wInsideAt x hp opp start u = true) :
    lowWindowMixedGroupAnchor inside (lowWindowMixedGroupKey inside labels) =
      l2wAnchorAt x hp labels opp start := by
  funext u
  simp only [lowWindowMixedGroupAnchor, lowWindowMixedGroupKey, lowWindowSplit,
    Equiv.coe_fn_symm_mk, l2wAnchorAt]
  by_cases hu : inside u
  · rw [dif_pos hu, if_pos ((h u).1 hu)]
    cases u <;> rfl
  · rw [dif_neg hu, if_neg (fun h' => hu ((h u).2 h'))]

theorem l2wGeomAt_congr {q q' : ℕ} (h : q%(x.n*x.n) = q'%(x.n*x.n)) :
    l2wGeomAt x hp hn source q = l2wGeomAt x hp hn source q' := by
  obtain ⟨h1,h2⟩ := l2w_positions_congr (hp := hp) (hn := hn) (source := source) h
  simp only [l2wGeomAt]
  rw [h1,h2]

theorem l2wSuffixAt_congr {q q' : ℕ} (h : q%(x.n*x.n) = q'%(x.n*x.n)) :
    l2wSuffixAt x hp hn source q = l2wSuffixAt x hp hn source q' := by
  obtain ⟨h1,h2⟩ := l2w_positions_congr (hp := hp) (hn := hn) (source := source) h
  simp only [l2wSuffixAt]
  rw [h1,h2]

theorem l2wGeom_eq_at (ρ : L2Req x hp plan) :
    l2wGeom x hp hn source plan ρ = l2wGeomAt x hp hn source ρ.pair :=
  (show l2wGeom x hp hn source plan ρ = l2wGeomAt x hp hn source ρ.q from rfl).trans
    (l2wGeomAt_congr (by show ρ.q%(x.n*x.n) = ρ.q%(x.n*x.n)%(x.n*x.n); rw [Nat.mod_mod]))

theorem l2Labels_eq_at (ρ : L2Req x hp plan) :
    l2Labels x hp hn source plan ρ = l2wLabelsAt x hp hn source ρ.pair ρ.1.2.1 := by
  have h0 : l2Labels x hp hn source plan ρ = l2wLabelsAt x hp hn source ρ.q ρ.1.2.1 := rfl
  have h1 : ρ.q%(x.n*x.n) = ρ.pair%(x.n*x.n) := by
    show ρ.q%(x.n*x.n) = ρ.q%(x.n*x.n)%(x.n*x.n); rw [Nat.mod_mod]
  rw [h0]
  unfold l2wLabelsAt
  rw [l2wSuffixAt_congr h1]

theorem l2wGroupOf_pair_proof [NeZero (outer x hp)] (hW : l2Win x hp ≤ outer x hp)
    (ρ : L2Req x hp plan) (s : Fin (outer x hp)) :
    l2wGroupOf x hp hn source plan hW ρ s =
      l2wPairGroup x hp hn source ρ.pair ρ.run ρ.1.2.1 (l2Opp x hp plan ρ) (l2Rem x hp plan ρ) s.val := by
  have hg := l2wGeom_eq_at (hn := hn) (source := source) ρ
  have hl := l2Labels_eq_at (hn := hn) (source := source) ρ
  have hk := l2w_anchor_eq (x := x) (hp := hp) (inside := l2Inside x hp plan hW ρ s) (l2Opp x hp plan ρ) s.val
    (l2Labels x hp hn source plan ρ) (fun u => l2w_mem_sites_iff hW _ s u)
  simp only [l2wGroupOf, l2wPairGroup, hg]
  rw [hk, hl]

end
end Frontier
end APSPResearch

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem l2w_digits_inj {b : ℕ} (hb : 0 < b) : ∀ (m : ℕ) (d d' : Fin m → ℕ), (∀ i, d i < b) →
    (∀ i, d' i < b) → ∑ i, d i*b^i.val = ∑ i, d' i*b^i.val → d = d' := by
  intro m
  induction m with
  | zero => intro d d' _ _ _; funext i; exact i.elim0
  | succ m ih =>
    intro d d' hd hd' h
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ] at h
    simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ] at h
    have e1 : ∀ f : Fin (m+1) → ℕ, ∑ i : Fin m, f i.succ*(b^i.val*b) = b*∑ i : Fin m, f i.succ*b^i.val := by
      intro f; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1,e1] at h
    have h0 : d 0 = d' 0 := by
      have := congrArg (· % b) h
      simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hd 0),Nat.mod_eq_of_lt (hd' 0)] at this
      exact this
    have hr : ∑ i : Fin m, d i.succ*b^i.val = ∑ i : Fin m, d' i.succ*b^i.val := by
      rw [h0] at h
      exact Nat.eq_of_mul_eq_mul_left hb (Nat.add_left_cancel h)
    have := ih (fun i => d i.succ) (fun i => d' i.succ) (fun i => hd _) (fun i => hd' _) hr
    funext i
    refine Fin.cases h0 (fun j => ?_) i
    exact congrFun this j

theorem l2wKeyCode_inj {k : ℕ} {a b : Fin k ⊕ Fin k → Bool × Bool} (h : l2wKeyCode a = l2wKeyCode b) :
    a = b := by
  let dg : Bool × Bool → ℕ := fun p => (if p.1 then 1 else 0)+(if p.2 then 2 else 0)
  have hlt : ∀ p, dg p < 4 := by intro p; rcases p with ⟨_|_,_|_⟩ <;> simp [dg]
  have hinj : ∀ p q, dg p = dg q → p = q := by
    intro p q; rcases p with ⟨_|_,_|_⟩ <;> rcases q with ⟨_|_,_|_⟩ <;> simp [dg]
  have := l2w_digits_inj (by norm_num : 0 < 4) (k+k) (fun i => dg (a (finSumFinEquiv.symm i)))
    (fun i => dg (b (finSumFinEquiv.symm i))) (fun _ => hlt _) (fun _ => hlt _) h
  funext u
  have hu := congrFun this (finSumFinEquiv u)
  simp only [Equiv.symm_apply_apply] at hu
  exact hinj _ _ hu

theorem siteMask_inj {N : ℕ} {s t : Finset (Fin N)} (h : siteMask s = siteMask t) : s = t := by
  have e : ∀ u : Finset (Fin N), siteMask u = ∑ i : Fin N, (if i ∈ u then 1 else 0)*2^i.val := by
    intro u
    simp only [siteMask,ite_mul,one_mul,zero_mul]
    rw [Finset.sum_ite_mem,Finset.univ_inter]
  rw [e,e] at h
  have := l2w_digits_inj (by norm_num : 0 < 2) N (fun i => if i ∈ s then 1 else 0)
    (fun i => if i ∈ t then 1 else 0) (fun i => by split_ifs <;> norm_num)
    (fun i => by split_ifs <;> norm_num) h
  ext i
  have hi := congrFun this i
  by_cases h1 : i ∈ s <;> by_cases h2 : i ∈ t <;> simp_all

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}

theorem l2wPairGroup_eq_iff_proof (q q' run : ℕ) (side opp : Bool) (rem start : ℕ) :
    l2wPairGroup x hp hn source q run side opp rem start =
        l2wPairGroup x hp hn source q' run side opp rem start ↔
      l2wPairSig x hp hn source q side opp start = l2wPairSig x hp hn source q' side opp start := by
  constructor
  · intro h
    have h1 := congrArg L2WGroup.bandL h
    have h2 := congrArg L2WGroup.bandR h
    have h3 := congrArg L2WGroup.blockL h
    have h4 := congrArg L2WGroup.blockR h
    have h5 := congrArg L2WGroup.key h
    simp only [l2wPairGroup] at h1 h2 h3 h4 h5
    simp only [l2wPairSig,l2wPairWords,l2wKeyAt,h1,h2,h3,h4,h5]
  · intro h
    simp only [l2wPairSig,l2wPairWords,l2wKeyAt,Prod.mk.injEq] at h
    obtain ⟨⟨h1,h2,h3,h4⟩,h5⟩ := h
    simp only [l2wPairGroup,h1,h2,siteMask_inj h3,siteMask_inj h4,l2wKeyCode_inj h5]

end

end Frontier
end APSPResearch

namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
noncomputable section

/-! ### Chunks -/

section Chunks
variable {α : Type*}

theorem l2wChunks_mem_iff {c : ℕ} (hc : 0 < c) {l R : List α} :
    R ∈ l2wChunks c l ↔ ∃ i, i*c < l.length ∧ R = (l.drop (i*c)).take c := by
  simp only [l2wChunks,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨i,hi,rfl⟩
    refine ⟨i,?_,rfl⟩
    have h := (Nat.le_div_iff_mul_le hc).1 (Nat.succ_le_of_lt hi)
    rw [Nat.succ_mul] at h
    omega
  · rintro ⟨i,hi,rfl⟩
    refine ⟨i,?_,rfl⟩
    apply Nat.lt_of_succ_le
    apply (Nat.le_div_iff_mul_le hc).2
    rw [Nat.succ_mul]
    omega

theorem l2w_chunk_mem {c i : ℕ} {l : List α} {a : α} :
    a ∈ (l.drop (i*c)).take c ↔ ∃ m, i*c ≤ m ∧ m < i*c+c ∧ ∃ h : m < l.length, l[m] = a := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨t,ht,rfl⟩
    simp only [List.length_take,List.length_drop] at ht
    refine ⟨i*c+t,by omega,by omega,by omega,?_⟩
    simp [List.getElem_take,List.getElem_drop]
  · rintro ⟨m,h1,h2,h3,rfl⟩
    refine ⟨m-i*c,by simp only [List.length_take,List.length_drop]; omega,?_⟩
    simp only [List.getElem_take,List.getElem_drop]
    congr 1
    omega

theorem l2w_chunk_ne_nil {c i : ℕ} (hc : 0 < c) {l : List α} (h : i*c < l.length) :
    (l.drop (i*c)).take c ≠ [] := by
  intro h0
  have := congrArg List.length h0
  simp only [List.length_take,List.length_drop,List.length_nil] at this
  omega

theorem l2w_chunk_length_le {c i : ℕ} {l : List α} : ((l.drop (i*c)).take c).length ≤ c := by
  simp only [List.length_take]; omega

theorem l2w_chunk_full {c i : ℕ} {l : List α} (h : i*c+c ≤ l.length) :
    ((l.drop (i*c)).take c).length = c := by
  simp only [List.length_take,List.length_drop]; omega

theorem l2w_chunk_nodup {c i : ℕ} {l : List α} (h : l.Nodup) : ((l.drop (i*c)).take c).Nodup :=
  (h.sublist (List.drop_sublist _ _)).sublist (List.take_sublist _ _)

theorem l2w_chunk_unique {c i j : ℕ} (hc : 0 < c) {l : List α} (h : l.Nodup) {a : α}
    (hi : a ∈ (l.drop (i*c)).take c) (hj : a ∈ (l.drop (j*c)).take c) : i = j := by
  obtain ⟨m,m1,m2,m3,rfl⟩ := l2w_chunk_mem.1 hi
  obtain ⟨m',m1',m2',m3',he⟩ := l2w_chunk_mem.1 hj
  have hm : m' = m := (List.Nodup.getElem_inj_iff h).1 he
  subst hm
  rcases lt_trichotomy i j with hij|hij|hij
  · have := Nat.mul_le_mul_right c (Nat.succ_le_of_lt hij); rw [Nat.succ_mul] at this; omega
  · exact hij
  · have := Nat.mul_le_mul_right c (Nat.succ_le_of_lt hij); rw [Nat.succ_mul] at this; omega

theorem l2w_chunk_cover {c : ℕ} (hc : 0 < c) {l : List α} {a : α} (h : a ∈ l) :
    ∃ i, i*c < l.length ∧ a ∈ (l.drop (i*c)).take c := by
  obtain ⟨m,hm,rfl⟩ := List.mem_iff_getElem.1 h
  have h1 := Nat.div_mul_le_self m c
  have h2 := Nat.lt_div_mul_add (a := m) hc
  exact ⟨m/c,by omega,l2w_chunk_mem.2 ⟨m,h1,by omega,hm,rfl⟩⟩

theorem l2w_chunk_inj {c i j : ℕ} (hc : 0 < c) {l : List α} (h : l.Nodup) (hi : i*c < l.length)
    (he : (l.drop (i*c)).take c = (l.drop (j*c)).take c) : i = j := by
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ (l2w_chunk_ne_nil hc hi)
  exact l2w_chunk_unique hc h ha (he ▸ ha)

theorem l2w_chunk_last {c i j : ℕ} {l : List α} (hi : i*c < l.length) (hj : j*c < l.length)
    (hij : i ≠ j) : i*c+c ≤ l.length ∨ j*c+c ≤ l.length := by
  rcases lt_or_gt_of_ne hij with h|h
  · have := Nat.mul_le_mul_right c (Nat.succ_le_of_lt h); rw [Nat.succ_mul] at this; omega
  · have := Nat.mul_le_mul_right c (Nat.succ_le_of_lt h); rw [Nat.succ_mul] at this; omega

end Chunks

end
end Frontier
end APSPResearch

namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
noncomputable section

section Rect
variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
  {plan : Plan x hp}

theorem l2w_divmod {A c C : ℕ} (hc : c < C) : (A*C+c)/C = A ∧ (A*C+c)%C = c := by
  have hC : 0 < C := by omega
  constructor
  · rw [Nat.add_comm,Nat.add_mul_div_right _ _ hC,Nat.div_eq_of_lt hc,zero_add]
  · rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hc]

omit [NeZero x.p] in
theorem l2Active_mod (j : ℕ) : l2Active x hp plan (j%l2Copies x hp plan) = l2Active x hp plan j := by
  simp only [l2Active,Nat.mod_mod]

theorem l2wOpp_eq (ρ : L2Req x hp plan) :
    l2Opp x hp plan ρ = l2wOppOf x hp plan ρ.1.2.1 (ρ.1.1%l2Copies x hp plan) := by
  simp only [l2Opp,L2Req.copy,l2wOppOf,dif_pos ρ.mod_lt]

theorem l2wRem_eq (ρ : L2Req x hp plan) :
    l2Rem x hp plan ρ = l2wRemOf x hp plan ρ.1.2.1 (ρ.1.1%l2Copies x hp plan) := by
  simp only [l2Rem,l2wRemOf,dif_pos ρ.mod_lt,l2wOpp_eq,L2Req.copy]

theorem l2w_ep_val (ρ : L2Req x hp plan) :
    ρ.q = ρ.1.1/l2Copies x hp plan/runs x hp ∧ ρ.run = ρ.1.1/l2Copies x hp plan%runs x hp := by
  simp [L2Req.q,L2Req.run,L2Req.endpoint,finProdFinEquiv_symm_apply,Fin.coe_divNat,Fin.coe_modNat]

theorem l2w_col_mem (ρ : L2Req x hp plan) :
    ρ.col ∈ l2wColsOf x hp plan ρ.1.2.1 (l2Opp x hp plan ρ) (l2Rem x hp plan ρ) := by
  have hq : ρ.q < (x.n*x.n)*l2wSlabs x := by
    have := (((finProdFinEquiv (m := x.len) (n := runs x hp)).symm ρ.endpoint).1).isLt
    change ρ.q < x.len at this
    rw [mul_comm]; exact this
  have hc : ρ.col = (ρ.q/(x.n*x.n),ρ.1.1%l2Copies x hp plan,ρ.1.2.2) := rfl
  rw [hc]
  simp only [l2wColsOf,List.mem_flatMap,List.mem_range,List.mem_filter,List.mem_map]
  refine ⟨ρ.q/(x.n*x.n),Nat.div_lt_of_lt_mul hq,ρ.1.1%l2Copies x hp plan,⟨ρ.mod_lt,?_⟩,ρ.1.2.2,?_,rfl⟩
  · simp [l2wOpp_eq,l2wRem_eq]
  · rw [l2Active_mod]; exact ρ.2.2

theorem l2w_req_of {q run : ℕ} {side opp : Bool} {rem : ℕ} {col : ℕ × ℕ × ℕ}
    (hq : q < x.n*x.n) (hr : run < runs x hp) (hc : col ∈ l2wColsOf x hp plan side opp rem) :
    ∃ ρ : L2Req x hp plan,
      ρ.1 = (((col.1*(x.n*x.n)+q)*runs x hp+run)*l2Copies x hp plan+col.2.1,side,col.2.2) ∧
      ρ.pair = q ∧ ρ.col = col ∧ ρ.run = run ∧ ρ.1.2.1 = side ∧
      l2Opp x hp plan ρ = opp ∧ l2Rem x hp plan ρ = rem := by
  simp only [l2wColsOf,List.mem_flatMap,List.mem_range,List.mem_filter,List.mem_map] at hc
  obtain ⟨slab,hs,c,⟨hc1,hcf⟩,deg,hd,rfl⟩ := hc
  simp only [Bool.and_eq_true,beq_iff_eq] at hcf
  obtain ⟨ho,hm⟩ := hcf
  set N := x.n*x.n with hN
  set R := runs x hp with hR
  set C := l2Copies x hp plan with hCdef
  have hlen : x.len = l2wSlabs x*N := rfl
  have e1 : slab*N+q < x.len := by
    rw [hlen]
    calc slab*N+q < slab*N+N := by omega
      _ = (slab+1)*N := by ring
      _ ≤ l2wSlabs x*N := Nat.mul_le_mul_right _ hs
  have e2 : (slab*N+q)*R+run < x.len*R :=
    calc (slab*N+q)*R+run < (slab*N+q)*R+R := by omega
      _ = (slab*N+q+1)*R := by ring
      _ ≤ x.len*R := Nat.mul_le_mul_right _ e1
  have e3 : ((slab*N+q)*R+run)*C+c < l2Jobs x hp plan :=
    calc ((slab*N+q)*R+run)*C+c < ((slab*N+q)*R+run)*C+C := by omega
      _ = ((slab*N+q)*R+run+1)*C := by ring
      _ ≤ (x.len*R)*C := Nat.mul_le_mul_right _ e2
  obtain ⟨d1,m1⟩ := l2w_divmod (A := (slab*N+q)*R+run) hc1
  have hRp : run < R := hr
  obtain ⟨d2,m2⟩ := l2w_divmod (A := slab*N+q) (C := R) hRp
  obtain ⟨d3,m3⟩ := l2w_divmod (A := slab) (C := N) hq
  have hact : deg < l2Active x hp plan (((slab*N+q)*R+run)*C+c) := by
    rw [← l2Active_mod, m1]; exact hd
  let ρ : L2Req x hp plan := ⟨(((slab*N+q)*R+run)*C+c,side,deg),e3,hact⟩
  obtain ⟨hq',hr'⟩ := l2w_ep_val ρ
  refine ⟨ρ,rfl,?_,?_,?_,rfl,?_,?_⟩
  · show ρ.q%N = q
    rw [hq']; simp only [ρ]; rw [d1,d2,m3]
  · show (ρ.q/N,ρ.1.1%C,deg) = (slab,c,deg)
    rw [hq']; simp only [ρ]; rw [d1,d2,d3,m1]
  · rw [hr']; simp only [ρ]; rw [d1,m2]
  · rw [l2wOpp_eq]; simp only [ρ]; rw [m1,ho]
  · rw [l2wRem_eq]; simp only [ρ]; rw [m1,hm]

end Rect

end
end Frontier
end APSPResearch

namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
noncomputable section

theorem l2wColsOf_nodup {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {plan : Plan x hp}
    (side opp : Bool) (rem : ℕ) : (l2wColsOf x hp plan side opp rem).Nodup := by
  unfold l2wColsOf
  rw [List.nodup_flatMap]
  refine ⟨fun slab _ => ?_,?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun c _ => List.nodup_range.map (fun a b h => by simpa using h),?_⟩
    refine (List.nodup_iff_pairwise_ne.1 (List.nodup_range.filter _)).imp ?_
    intro c c' hne t h1 h2
    simp only [List.mem_map] at h1 h2
    obtain ⟨_,_,rfl⟩ := h1
    obtain ⟨_,_,h⟩ := h2
    exact hne (congrArg (fun t => t.2.1) h).symm
  · refine (List.nodup_iff_pairwise_ne.1 List.nodup_range).imp ?_
    intro s s' hne t h1 h2
    simp only [List.mem_flatMap,List.mem_map] at h1 h2
    obtain ⟨_,_,_,_,rfl⟩ := h1
    obtain ⟨_,_,_,_,h⟩ := h2
    exact hne (congrArg (fun t => t.1) h).symm

end
end Frontier
end APSPResearch

namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
noncomputable section

section Grid
variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
  {plan : Plan x hp}

theorem l2wAction_rows_pow_pos (d : ℕ) : 0 < l2wAction.rows^d := by
  obtain ⟨t,_,hr,-⟩ := l2wAction_spec
  rw [hr]; positivity

theorem l2wAction_cols_pow_pos (d : ℕ) : 0 < l2wAction.cols^d := by
  obtain ⟨t,_,-,-,hc,-⟩ := l2wAction_spec
  rw [hc]; positivity

variable [NeZero (outer x hp)] (hW : l2Win x hp ≤ outer x hp)

theorem l2wGridJobs_mem {g : L2WGroup (mid x hp) (outer x hp)} {rows : List ℕ}
    {cols : List (ℕ × ℕ × ℕ)} {J : L2WJob (mid x hp) (outer x hp)} :
    J ∈ l2wGridJobs x hp hW g rows cols ↔ ∃ i i',
      i*l2wAction.rows^(l2wDepth x hp hW g) < rows.length ∧
      i'*l2wAction.cols^(l2wDepth x hp hW g) < cols.length ∧
      J = ⟨g,l2wDepth x hp hW g,
        (rows.drop (i*l2wAction.rows^(l2wDepth x hp hW g))).take (l2wAction.rows^(l2wDepth x hp hW g)),
        (cols.drop (i'*l2wAction.cols^(l2wDepth x hp hW g))).take (l2wAction.cols^(l2wDepth x hp hW g))⟩ := by
  simp only [l2wGridJobs,List.mem_flatMap,List.mem_map,l2wChunks_mem_iff (l2wAction_rows_pow_pos _),
    l2wChunks_mem_iff (l2wAction_cols_pow_pos _)]
  constructor
  · rintro ⟨R,⟨i,hi,rfl⟩,C,⟨i',hi',rfl⟩,rfl⟩
    exact ⟨i,i',hi,hi',rfl⟩
  · rintro ⟨i,i',hi,hi',rfl⟩
    exact ⟨_,⟨i,hi,rfl⟩,_,⟨i',hi',rfl⟩,rfl⟩

theorem l2wGridJobs_nodup {g : L2WGroup (mid x hp) (outer x hp)} {rows : List ℕ}
    {cols : List (ℕ × ℕ × ℕ)} (hr : rows.Nodup) (hc : cols.Nodup) :
    (l2wGridJobs x hp hW g rows cols).Nodup := by
  have hR := l2wAction_rows_pow_pos (l2wDepth x hp hW g)
  have hC := l2wAction_cols_pow_pos (l2wDepth x hp hW g)
  have hch : ∀ {α : Type} (c : ℕ) (l : List α), 0 < c → l.Nodup → (l2wChunks c l).Nodup := by
    intro α c l hc0 hl
    unfold l2wChunks
    apply List.Nodup.map_on _ List.nodup_range
    intro i hi j hj he
    rw [List.mem_range] at hi hj
    have hi₁ : i*c < l.length := by
      have := (Nat.le_div_iff_mul_le hc0).1 (Nat.succ_le_of_lt hi); rw [Nat.succ_mul] at this; omega
    have hj₁ : j*c < l.length := by
      have := (Nat.le_div_iff_mul_le hc0).1 (Nat.succ_le_of_lt hj); rw [Nat.succ_mul] at this; omega
    exact l2w_chunk_inj hc0 hl hi₁ he
  unfold l2wGridJobs
  simp only
  rw [List.nodup_flatMap]
  refine ⟨fun R _ => (hch _ cols hC hc).map (fun C C' h => by cases h; rfl),?_⟩
  refine List.Pairwise.imp_of_mem ?_ (List.nodup_iff_pairwise_ne.1 (hch _ rows hR hr))
  intro R R' _ _ hne J h1 h2
  obtain ⟨C,_,rfl⟩ := List.mem_map.1 h1
  obtain ⟨C',_,h⟩ := List.mem_map.1 h2
  exact hne (congrArg L2WJob.rows h).symm

end Grid

end
end Frontier
end APSPResearch

namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
noncomputable section

section Main
variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
  {plan : Plan x hp} [NeZero (outer x hp)] (hW : l2Win x hp ≤ outer x hp)

/-- The group of an item. -/
abbrev l2wItemGroup (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)
    (it : L2WIItem) : L2WGroup (mid x hp) (outer x hp) :=
  l2wPairGroup x hp hn source (it.rows.headD 0) it.run it.side it.opp it.rem it.start

theorem l2wIxPlan_mem {items : List L2WIItem} {J : L2WJob (mid x hp) (outer x hp)} :
    J ∈ l2wIxPlan x hp hn source plan hW items ↔ ∃ it ∈ items,
      J ∈ l2wGridJobs x hp hW (l2wItemGroup x hp hn source it) it.rows
        (l2wColsOf x hp plan it.side it.opp it.rem) := by
  simp only [l2wIxPlan,List.mem_flatMap]

theorem l2wItem_group {items : List L2WIItem} (h : L2WIGrid x hp hn source plan items)
    {it : L2WIItem} (hit : it ∈ items) {q : ℕ} (hq : q ∈ it.rows) :
    l2wPairGroup x hp hn source q it.run it.side it.opp it.rem it.start = l2wItemGroup x hp hn source it :=
  (l2wPairGroup_eq_iff_proof _ _ _ _ _ _ _).2 (((h.1 it hit).2.2.2.2.2 q).1 hq).2

theorem l2wItem_inj {items : List L2WIItem} (h : L2WIGrid x hp hn source plan items)
    {it it' : L2WIItem} (hit : it ∈ items) (hit' : it' ∈ items)
    (he : l2wItemGroup x hp hn source it = l2wItemGroup x hp hn source it') : it = it' := by
  have h1 := congrArg L2WGroup.run he
  have h2 := congrArg L2WGroup.side he
  have h3 := congrArg L2WGroup.opp he
  have h4 := congrArg L2WGroup.rem he
  have h5 := congrArg L2WGroup.start he
  simp only [l2wItemGroup,l2wPairGroup] at h1 h2 h3 h4 h5
  unfold l2wItemGroup at he
  rw [← h1,← h2,← h3,← h4,← h5] at he
  have hs := (l2wPairGroup_eq_iff_proof _ _ _ _ _ _ _).1 he
  refine List.inj_on_of_nodup_map h.2.1 hit hit' ?_
  simp only [l2wIKey,hs]
  rw [h1,h2,h3,h4,h5]

set_option maxHeartbeats 1000000 in
theorem l2wIxGrid_good_proof {items : List L2WIItem} (h : L2WIGrid x hp hn source plan items) :
    L2WPlanGood x hp hn source plan hW (l2wIxPlan x hp hn source plan hW items) := by
  set D := l2wIxPlan x hp hn source plan hW items with hD
  -- jobs of the plan
  have hmem : ∀ J, J ∈ D ↔ ∃ it ∈ items, ∃ i i',
      i*l2wAction.rows^(l2wDepth x hp hW (l2wItemGroup x hp hn source it)) < it.rows.length ∧
      i'*l2wAction.cols^(l2wDepth x hp hW (l2wItemGroup x hp hn source it)) <
        (l2wColsOf x hp plan it.side it.opp it.rem).length ∧
      J = ⟨l2wItemGroup x hp hn source it,l2wDepth x hp hW (l2wItemGroup x hp hn source it),
        (it.rows.drop (i*l2wAction.rows^(l2wDepth x hp hW (l2wItemGroup x hp hn source it)))).take
          (l2wAction.rows^(l2wDepth x hp hW (l2wItemGroup x hp hn source it))),
        ((l2wColsOf x hp plan it.side it.opp it.rem).drop
          (i'*l2wAction.cols^(l2wDepth x hp hW (l2wItemGroup x hp hn source it)))).take
          (l2wAction.cols^(l2wDepth x hp hW (l2wItemGroup x hp hn source it)))⟩ := by
    intro J
    rw [hD,l2wIxPlan_mem]
    simp only [l2wGridJobs_mem]
  -- the plan has no duplicate job
  have hnodup : D.Nodup := by
    rw [hD]
    unfold l2wIxPlan
    rw [List.nodup_flatMap]
    have hcolsNodup : ∀ it ∈ items, (l2wColsOf x hp plan it.side it.opp it.rem).Nodup := by
      intro it _
      exact l2wColsOf_nodup _ _ _
    refine ⟨fun it hit => l2wGridJobs_nodup hW (h.1 it hit).2.2.2.1 (hcolsNodup it hit),?_⟩
    have hp' := List.pairwise_map.1 (List.nodup_iff_pairwise_ne.1 h.2.1)
    refine List.Pairwise.imp_of_mem ?_ hp'
    intro it it' hit hit' hne J h1 h2
    obtain ⟨i,i',-,-,rfl⟩ := (l2wGridJobs_mem hW).1 h1
    obtain ⟨j,j',-,-,he⟩ := (l2wGridJobs_mem hW).1 h2
    have := l2wItem_inj h hit hit' (congrArg L2WJob.grp he)
    exact hne (congrArg _ this)
  have hNN : 0 < x.n*x.n := Nat.mul_pos hn hn
  refine ⟨?_,?_,?_,?_⟩
  · -- exact cover
    intro ρ s
    have hg := l2wGroupOf_pair_proof (hn := hn) (source := source) hW ρ s
    have hcol := l2w_col_mem ρ
    have hpq : ρ.pair < x.n*x.n := Nat.mod_lt _ hNN
    obtain ⟨it,hit,hs,ho,hst,hr,hm,hq⟩ := h.2.2 ρ.1.2.1 (l2Opp x hp plan ρ) s.val ρ.run
      (l2Rem x hp plan ρ) ρ.pair s.isLt (((finProdFinEquiv (m := x.len) (n := runs x hp)).symm ρ.endpoint).2).isLt
      hpq (List.ne_nil_of_mem hcol)
    have hG : l2wGroupOf x hp hn source plan hW ρ s = l2wItemGroup x hp hn source it := by
      rw [hg]
      have := l2wItem_group h hit hq
      rw [hs,ho,hst,hr,hm] at this
      exact this
    rw [← hs,← ho,← hm] at hcol
    set d := l2wDepth x hp hW (l2wItemGroup x hp hn source it)
    obtain ⟨i,hi,hiq⟩ := l2w_chunk_cover (l2wAction_rows_pow_pos d) hq
    obtain ⟨i',hi',hic⟩ := l2w_chunk_cover (l2wAction_cols_pow_pos d) hcol
    have hJ := (hmem _).2 ⟨it,hit,i,i',hi,hi',rfl⟩
    obtain ⟨j,hj,hDj⟩ := List.mem_iff_getElem.1 hJ
    have hra : ρ.pair ∈ D[j].rows := by rw [hDj]; exact hiq
    have hcb : ρ.col ∈ D[j].cols := by rw [hDj]; exact hic
    obtain ⟨a,ha,hDa⟩ := List.mem_iff_getElem.1 hra
    obtain ⟨b,hb,hDb⟩ := List.mem_iff_getElem.1 hcb
    refine ⟨⟨⟨j,hj⟩,⟨a,ha⟩,⟨b,hb⟩⟩,⟨?_,hDa,hDb⟩,?_⟩
    · show D[j].grp = _
      rw [hDj,hG]
    · rintro ⟨⟨j',hj'⟩,⟨a',ha'⟩,⟨b',hb'⟩⟩ ⟨h1,h2,h3⟩
      change D[j'].grp = _ at h1
      change D[j'].rows[a'] = _ at h2
      change D[j'].cols[b'] = _ at h3
      obtain ⟨it₂,hit₂,i₂,i₂',hi₂,hi₂',hD₂⟩ := (hmem _).1 (List.getElem_mem hj')
      have hit : it₂ = it := l2wItem_inj h hit₂ hit
        ((congrArg L2WJob.grp hD₂).symm.trans (h1.trans hG))
      subst hit
      have hr₂ : ρ.pair ∈ D[j'].rows := h2 ▸ List.getElem_mem ha'
      have hc₂ : ρ.col ∈ D[j'].cols := h3 ▸ List.getElem_mem hb'
      rw [hD₂] at hr₂ hc₂
      have e1 := l2w_chunk_unique (l2wAction_rows_pow_pos d) (h.1 it₂ hit₂).2.2.2.1 hr₂ hiq
      have e2 := l2w_chunk_unique (l2wAction_cols_pow_pos d) (l2wColsOf_nodup _ _ _) hc₂ hic
      subst e1 e2
      have hjj : j' = j := (List.Nodup.getElem_inj_iff hnodup).1 (hD₂.trans hDj.symm)
      subst hjj
      have hrn : D[j'].rows.Nodup := by
        rw [hD₂]; exact l2w_chunk_nodup (h.1 it₂ hit₂).2.2.2.1
      have hcn : D[j'].cols.Nodup := by
        rw [hD₂]; exact l2w_chunk_nodup (l2wColsOf_nodup _ _ _)
      have haa : a' = a := (List.Nodup.getElem_inj_iff hrn).1 (h2.trans hDa.symm)
      have hbb : b' = b := (List.Nodup.getElem_inj_iff hcn).1 (h3.trans hDb.symm)
      subst haa hbb
      rfl
  · -- no junk
    have key : ∀ J ∈ D, ∀ (a : Fin J.rows.length) (b : Fin J.cols.length),
        ∃ (ρ : L2Req x hp plan) (s : Fin (outer x hp)),
          ρ.1 = l2wReqOf x hp plan J.grp J.rows[a] J.cols[b] ∧
          J.grp = l2wGroupOf x hp hn source plan hW ρ s ∧ J.rows[a] = ρ.pair ∧ J.cols[b] = ρ.col := by
      intro J hJ a b
      obtain ⟨it,hit,i,i',hi,hi',rfl⟩ := (hmem _).1 hJ
      have hq : _ ∈ it.rows := List.mem_of_mem_drop (List.mem_of_mem_take (List.getElem_mem a.isLt))
      have hc : _ ∈ l2wColsOf x hp plan it.side it.opp it.rem :=
        List.mem_of_mem_drop (List.mem_of_mem_take (List.getElem_mem b.isLt))
      have hqlt := (((h.1 it hit).2.2.2.2.2 _).1 hq).1
      obtain ⟨ρ,h1,h2,h3,h4,h5,h6,h7⟩ := l2w_req_of (plan := plan) hqlt (h.1 it hit).2.1 hc
      refine ⟨ρ,⟨it.start,(h.1 it hit).1⟩,?_,?_,h2.symm,h3.symm⟩
      · rw [h1]; rfl
      · rw [l2wGroupOf_pair_proof hW,h2,h4,h5,h6,h7]
        exact (l2wItem_group h hit hq).symm
    exact fun e => key _ (List.getElem_mem _) e.2.1 e.2.2
  · -- shape
    have key : ∀ J ∈ D, J.depth = l2wDepth x hp hW J.grp ∧
        0 < J.rows.length ∧ J.rows.length ≤ l2wAction.rows^J.depth ∧
        0 < J.cols.length ∧ J.cols.length ≤ l2wAction.cols^J.depth := by
      intro J hJ
      obtain ⟨it,hit,i,i',hi,hi',rfl⟩ := (hmem _).1 hJ
      exact ⟨rfl,List.length_pos_of_ne_nil (l2w_chunk_ne_nil (l2wAction_rows_pow_pos _) hi),
        l2w_chunk_length_le,List.length_pos_of_ne_nil (l2w_chunk_ne_nil (l2wAction_cols_pow_pos _) hi'),
        l2w_chunk_length_le⟩
    exact fun j => key _ (List.getElem_mem _)
  · -- grid chunking
    have key : ∀ J ∈ D, ∀ J' ∈ D, J.grp = J'.grp →
        (J.rows = J'.rows ∨ J.rows.Disjoint J'.rows) ∧
        (J.cols = J'.cols ∨ J.cols.Disjoint J'.cols) ∧
        (J.rows.length < l2wAction.rows^J.depth → J'.rows.length < l2wAction.rows^J'.depth →
          J.rows = J'.rows) ∧
        (J.cols.length < l2wAction.cols^J.depth → J'.cols.length < l2wAction.cols^J'.depth →
          J.cols = J'.cols) := by
      intro J hJ J' hJ' hg
      obtain ⟨it,hit,i,i',hi,hi',rfl⟩ := (hmem _).1 hJ
      obtain ⟨it₂,hit₂,j,j',hj,hj',rfl⟩ := (hmem _).1 hJ'
      have e := l2wItem_inj h hit hit₂ hg
      subst e
      have hRn := (h.1 it hit).2.2.2.1
      have hCn := l2wColsOf_nodup (hp := hp) (plan := plan) it.side it.opp it.rem
      refine ⟨?_,?_,?_,?_⟩
      · by_cases hij : i = j
        · exact Or.inl (by rw [hij])
        · exact Or.inr (fun z h1 h2 => hij (l2w_chunk_unique (l2wAction_rows_pow_pos _) hRn h1 h2))
      · by_cases hij : i' = j'
        · exact Or.inl (by rw [hij])
        · exact Or.inr (fun z h1 h2 => hij (l2w_chunk_unique (l2wAction_cols_pow_pos _) hCn h1 h2))
      · intro p1 p2
        by_cases hij : i = j
        · rw [hij]
        · rcases l2w_chunk_last hi hj hij with h'|h'
          · exact absurd (l2w_chunk_full h') (Nat.ne_of_lt p1)
          · exact absurd (l2w_chunk_full h') (Nat.ne_of_lt p2)
      · intro p1 p2
        by_cases hij : i' = j'
        · rw [hij]
        · rcases l2w_chunk_last hi' hj' hij with h'|h'
          · exact absurd (l2w_chunk_full h') (Nat.ne_of_lt p1)
          · exact absurd (l2w_chunk_full h') (Nat.ne_of_lt p2)
    exact fun i j hg => key _ (List.getElem_mem _) _ (List.getElem_mem _) hg

end Main

end
end Frontier
end APSPResearch


namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open scoped Matrix Polynomial

noncomputable section

/-! ## 6. Math parts -/




/-- (M/L) A grid of items gives a good plan. Proof:
* rectangle: for an item `it` with group `g` (`l2wPairGroup` of its first row),
  `(∃ ρ s, l2wGroupOf ρ s = g ∧ ρ.pair = a ∧ ρ.col = b) ↔ a ∈ it.rows ∧ b ∈ l2wColsOf …`:
  `l2wGroupOf_pair`, `l2wPairGroup_eq_iff`, and the request
  `(((slab·n²+a)·runs+run)·copies+c, side, deg)` of `b = (slab, c, deg)` (valid iff
  `b ∈ l2wColsOf`, since `x.len = slabs·n²` and `l2Active` depends on `job mod copies`);
* exact cover: the item is unique by `l2wIKey` nodup + `l2wPairGroup_eq_iff`; the slot is the chunk
  of the row index and of the column index (both lists `Nodup`);
* no junk: the decoded request of a slot is valid and has the item's group;
* shape: chunks are nonempty and of length `≤ action.rows^d` / `action.cols^d`;
* chunking: within an item, equal column chunks have equal column index, and only the last row
  chunk is partial (dually for rows). -/
theorem l2wIxGrid_good {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} [NeZero (outer x hp)] (hW : l2Win x hp ≤ outer x hp)
    {items : List L2WIItem} (h : L2WIGrid x hp hn source plan items) :
    L2WPlanGood x hp hn source plan hW (l2wIxPlan x hp hn source plan hW items) := by
  exact l2wIxGrid_good_proof hW h

/-! ## 7. Native parts -/

set_option linter.unusedVariables false in
/-- (setup, native M) Read the pass context at `stop = mem (lay+10)`; call the proved locator
and catalog phases (`frontierPC_locators_done`, `pcCatalogPhase`; frame
`coverArgVals x hp fr₀ fr`, `InputFacts` from `L2LaidAt`) at `ptr = fr`. They leave `Γ` at
`pcMatBase` (`PCLocatorsReady`) and the masks in some order at `pcCatBase+1`
(`PCCatalogReady`); copy `Γ.2` to `xi`, sort the `B` masks by rank counting into `srt`
(`l2wSorted` is the ascending list of the catalog's masks), write the record. Clock
`cheapTime` of the two phases plus `O(B²+k(M+k))`; inside `h2Clock` through `l2LayEnv_le`. -/
def frontierL2WI_setup.stmt (ps : PlanStage) (_ : Nonempty (L2Stage (L2DPre ps) (L2WISetup ps))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (pairs, native L) For every pair `q < n²`: the residue `μ(ab+q) mod p` (`oraclePackedTarget`,
`cyclicRequestPosition`; the source is `Kept` below `loBase`), the positions `l, r`, the bands
`l/width`, the sorted ranks `(l mod width)/4^k` and the masks `srt[·]`, the label bits
`(l mod 4^k)/2^k`, `l mod 2^k`, the GF(2) signs (restricted column `j` is the column of `Γ.2` at the `j`-th
**largest** element of the block's complement, since `binaryLocatorIndex` uses the descending
`retainedIndices`; dotted with the other side's opposite bits), then for each `(side, opp, start)` the
key code `l2wKeyAt`. Work `O(n²·k·(M+k))`. -/
def frontierL2WI_pairs.stmt (ps : PlanStage) (_ : Nonempty (L2Stage (L2WISetup ps) (L2WIPairs ps))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (cols, native M/L) For every copy rank `c < copies`: channel index `c / (|shiftsL|·|shiftsR|)`,
its size group and the visitor subset (`selectorLowGradedChannel`: lexicographic subsets of
`Fin 2M`), the axis counts, hence `l2wOppOf side c` and `l2wRemOf side c`; `l2Active c` from the
lengths array of `L2BLayout`. Then the class headers and the class lists `l2wColsOf`
(slab-major). Work `O(copies·M + Σ_classes |cols|)`. -/
def frontierL2WI_cols.stmt (ps : PlanStage) (_ : Nonempty (L2Stage (L2WIPairs ps) (L2WICols ps))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (buckets, native L) For each `(side, opp, start)`: an LSD radix sort of `[0,n²)` by the
signature (five words; digits in base `n²`, a fixed number of passes since every word is
`≤ (2n)^{O(1)}`; `radixPass`/`countSort` with `oracleLightCountSort_initialized`), then one scan
for the bucket offsets. Work `O(k·n²)`. -/
def frontierL2WI_buckets.stmt (ps : PlanStage) (_ :
    Nonempty (L2Stage (L2WICols ps) (L2WIBuckets ps))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (jobs, native L) Decide `k = 0` (no job: record `[fr, tab, 0]`) or `W ≤ k` (`l2wWin_le`).
For `(side, opp, start)`, bucket `b`, run `< runs`, `rem ≤ M/2` with a nonempty class list (in
this order), emit the item `⟨side, opp, start, run, rem, π[off b, off (b+1))⟩`: the depth
`clog_{a.inner} inner(rem)` (`inner = Σ_{j ≤ rem·W/k} C(W,j)`), the ten group words of the first
row (`l2wGroupWords (l2wPairGroup …) = [words, run, side, opp, rem, start, key]`, read from the pair
table), and one 8-word row per (row chunk, column chunk) pointing into `π` and into the class
list. `L2WIGrid` holds by the bucket facts. Work `O(#groups + #jobs) ≤ O(k·l2Packed+n²·polylog)`. -/
def frontierL2WI_jobs.stmt (ps : PlanStage) (_ : Nonempty (L2Stage (L2WIBuckets ps) (L2WIOut ps))) :
    Prop := True

/-! ## 8. Composition -/

/-- (glue) The native output and the grid lemma give the indexed postcondition. -/
theorem l2wIOut_indexed {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p]
    {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {gh : L2Ghost}
    {mem : ℕ → ℤ} {live : Set ℤ} {r fr : ℕ}
    (h : L2WIOut ps lim x hp hn source plan gh mem live r fr) :
    L2WIndexed ps lim x hp hn source plan gh mem live r fr := by
  obtain ⟨hLaid,hLay,h⟩ := h
  refine ⟨hLaid,hLay,?_⟩
  rcases h with ⟨hk,hAt⟩|⟨hk,hW,items,hGrid,hAt⟩
  · exact ⟨[],Or.inl ⟨hk,rfl⟩,hAt⟩
  · exact ⟨_,Or.inr ⟨hk,hW,l2wIxGrid_good hW hGrid⟩,hAt⟩



end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 index stage, buckets: the pure part

* the signature code `l2wSigCode R s = (((w₀R+w₁)R+w₂)R+w₃)R+w₄` is injective on words `< R`;
* the break list `l2wBrk f j` of a function (the places `i ≤ j` where `f` changes) and the
  bucket facts of the offsets it gives when `f` is monotone.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## Signature codes -/

/-- The base-`R` code of a signature. -/
def l2wSigCode (R : ℕ) (s : (ℕ × ℕ × ℕ × ℕ) × ℕ) : ℕ :=
  (((s.1.1*R+s.1.2.1)*R+s.1.2.2.1)*R+s.1.2.2.2)*R+s.2

/-- All five words of a signature are below `R`. -/
def L2wSigLt (R : ℕ) (s : (ℕ × ℕ × ℕ × ℕ) × ℕ) : Prop :=
  s.1.1 < R ∧ s.1.2.1 < R ∧ s.1.2.2.1 < R ∧ s.1.2.2.2 < R ∧ s.2 < R

theorem l2w_dm {A c R : ℕ} (hc : c < R) : (A*R+c)/R = A ∧ (A*R+c)%R = c := by
  have hR : 0 < R := by omega
  constructor
  · rw [Nat.add_comm,Nat.add_mul_div_right _ _ hR,Nat.div_eq_of_lt hc,zero_add]
  · rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hc]

theorem l2wSigCode_inj {R : ℕ} {s t : (ℕ × ℕ × ℕ × ℕ) × ℕ} (hs : L2wSigLt R s) (ht : L2wSigLt R t)
    (h : l2wSigCode R s = l2wSigCode R t) : s = t := by
  obtain ⟨⟨a0,a1,a2,a3⟩,a4⟩ := s
  obtain ⟨⟨b0,b1,b2,b3⟩,b4⟩ := t
  obtain ⟨s0,s1,s2,s3,s4⟩ := hs
  obtain ⟨t0,t1,t2,t3,t4⟩ := ht
  simp only [l2wSigCode] at h s0 s1 s2 s3 s4 t0 t1 t2 t3 t4 ⊢
  have e4 := congrArg (· % R) h
  have f4 := congrArg (· / R) h
  simp only [(l2w_dm s4).1,(l2w_dm s4).2,(l2w_dm t4).1,(l2w_dm t4).2] at e4 f4
  have e3 := congrArg (· % R) f4
  have f3 := congrArg (· / R) f4
  simp only [(l2w_dm s3).1,(l2w_dm s3).2,(l2w_dm t3).1,(l2w_dm t3).2] at e3 f3
  have e2 := congrArg (· % R) f3
  have f2 := congrArg (· / R) f3
  simp only [(l2w_dm s2).1,(l2w_dm s2).2,(l2w_dm t2).1,(l2w_dm t2).2] at e2 f2
  have e1 := congrArg (· % R) f2
  have f1 := congrArg (· / R) f2
  simp only [(l2w_dm s1).1,(l2w_dm s1).2,(l2w_dm t1).1,(l2w_dm t1).2] at e1 f1
  subst e4 e3 e2 e1 f1
  rfl

theorem l2wSigCode_lt {R : ℕ} {s : (ℕ × ℕ × ℕ × ℕ) × ℕ} (hs : L2wSigLt R s) :
    l2wSigCode R s < R^5 := by
  obtain ⟨⟨a0,a1,a2,a3⟩,a4⟩ := s
  obtain ⟨s0,s1,s2,s3,s4⟩ := hs
  simp only [l2wSigCode] at s0 s1 s2 s3 s4 ⊢
  have step : ∀ {A c m : ℕ}, A < R^m → c < R → A*R+c < R^(m+1) := by
    intro A c m hA hc
    rw [pow_succ]
    calc A*R+c < A*R+R := by omega
      _ = (A+1)*R := by ring
      _ ≤ R^m*R := Nat.mul_le_mul_right _ hA
  have h1 : a0 < R^1 := by simpa using s0
  exact step (step (step (step h1 s1) s2) s3) s4

/-! ## Word bounds -/

theorem siteMask_lt' {N : ℕ} (s : Finset (Fin N)) : siteMask s < 2^N := by
  have e : siteMask s = ∑ i : Fin N, (if i ∈ s then 1 else 0)*2^i.val := by
    simp only [siteMask,ite_mul,one_mul,zero_mul]
    rw [Finset.sum_ite_mem,Finset.univ_inter]
  rw [e]
  calc ∑ i : Fin N, (if i ∈ s then 1 else 0)*2^i.val ≤ ∑ i : Fin N, 2^i.val :=
        Finset.sum_le_sum fun i _ => by split_ifs <;> simp
    _ = ∑ i ∈ Finset.range N, 2^i := Fin.sum_univ_eq_sum_range (fun i => 2^i) N
    _ < 2^N := by
      have := Nat.geomSum_eq (le_refl 2) N
      have h2 : ∑ i ∈ Finset.range N, 2^i = 2^N-1 := by
        rw [this]; simp
      rw [h2]
      have : 0 < 2^N := by positivity
      omega

theorem l2wKeyCode_lt' {k : ℕ} (key : Fin k ⊕ Fin k → Bool × Bool) : l2wKeyCode key < 4^(k+k) := by
  unfold l2wKeyCode
  have hd : ∀ i : Fin (k+k), ((if (key (finSumFinEquiv.symm i)).1 then 1 else 0)+
      (if (key (finSumFinEquiv.symm i)).2 then 2 else 0)) ≤ 3 := by
    intro i; split_ifs <;> simp
  calc ∑ i : Fin (k+k), ((if (key (finSumFinEquiv.symm i)).1 then 1 else 0)+
        (if (key (finSumFinEquiv.symm i)).2 then 2 else 0))*4^i.val
      ≤ ∑ i : Fin (k+k), 3*4^i.val := Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (hd i)
    _ = ∑ i ∈ Finset.range (k+k), 3*4^i := Fin.sum_univ_eq_sum_range (fun i => 3*4^i) (k+k)
    _ < 4^(k+k) := by
      have h : ∀ m, ∑ i ∈ Finset.range m, 3*4^i = 4^m-1 := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ,ih,pow_succ]
          have : 1 ≤ 4^m := Nat.one_le_pow _ _ (by norm_num)
          omega
      rw [h]
      have : 0 < 4^(k+k) := by positivity
      omega

section Words
variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}

theorem l2wGeomAt_band_lt (q : ℕ) :
    (l2wGeomAt x hp hn source q).1 < x.n*x.p ∧ (l2wGeomAt x hp hn source q).2.1 < x.n*x.p := by
  have hside : oracleUnitSide x.p ≤ x.p := (oracleUnitSide_bounds hp).2.1
  have key : ∀ a : Fin x.n × Fin (oracleUnitPackedLayout x q hp).side,
      (finProdFinEquiv a).val < x.n*x.p := by
    intro a
    have h1 := (finProdFinEquiv a).isLt
    have h2 : (oracleUnitPackedLayout x q hp).side = oracleUnitSide x.p := rfl
    exact lt_of_lt_of_le h1 (Nat.mul_le_mul_left _ (by rw [h2]; exact hside))
  simp only [l2wGeomAt]
  exact ⟨lt_of_le_of_lt (Nat.div_le_self _ _) (key _),lt_of_le_of_lt (Nat.div_le_self _ _) (key _)⟩

/-- Every word of a pair signature is below `R` once `n·p`, `2^{M+k}` and `4^{2k}` are. -/
theorem l2wPairSig_lt {R : ℕ} (hR1 : x.n*x.p ≤ R) (hR2 : 2^(mid x hp+outer x hp) ≤ R)
    (hR3 : 4^(outer x hp+outer x hp) ≤ R) (q : ℕ) (side opp : Bool) (start : ℕ) :
    L2wSigLt R (l2wPairSig x hp hn source q side opp start) := by
  obtain ⟨h1,h2⟩ := l2wGeomAt_band_lt (hn := hn) (source := source) (hp := hp) q
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact lt_of_lt_of_le h1 hR1
  · exact lt_of_lt_of_le h2 hR1
  · exact lt_of_lt_of_le (siteMask_lt' _) hR2
  · exact lt_of_lt_of_le (siteMask_lt' _) hR2
  · exact lt_of_lt_of_le (l2wKeyCode_lt' _) hR3

end Words

/-! ## Breaks -/

section Brk

/-- The break list: `0` and the places `i ≤ j` with `f i ≠ f (i-1)`. -/
def l2wBrk (f : ℕ → ℕ) : ℕ → List ℕ
  | 0 => [0]
  | j+1 => l2wBrk f j ++ (if f (j+1) = f j then [] else [j+1])

variable {f : ℕ → ℕ}

theorem l2wBrk_succ (j : ℕ) :
    l2wBrk f (j+1) = l2wBrk f j ++ (if f (j+1) = f j then [] else [j+1]) := rfl

theorem l2wBrk_mem {j i : ℕ} : i ∈ l2wBrk f j ↔ i = 0 ∨ (1 ≤ i ∧ i ≤ j ∧ f i ≠ f (i-1)) := by
  induction j with
  | zero => simp [l2wBrk]; omega
  | succ j ih =>
    rw [l2wBrk_succ,List.mem_append,ih]
    by_cases h : f (j+1) = f j
    · simp only [h,↓reduceIte,List.not_mem_nil,or_false]
      constructor
      · rintro (h0|⟨a,b,c⟩)
        · exact Or.inl h0
        · exact Or.inr ⟨a,by omega,c⟩
      · rintro (h0|⟨a,b,c⟩)
        · exact Or.inl h0
        · refine Or.inr ⟨a,?_,c⟩
          by_contra hb
          have : i = j+1 := by omega
          subst this
          exact c (by simpa using h)
    · simp only [h,↓reduceIte,List.mem_singleton]
      constructor
      · rintro ((h0|⟨a,b,c⟩)|rfl)
        · exact Or.inl h0
        · exact Or.inr ⟨a,by omega,c⟩
        · exact Or.inr ⟨by omega,le_rfl,by simpa using h⟩
      · rintro (h0|⟨a,b,c⟩)
        · exact Or.inl (Or.inl h0)
        · by_cases hb : i ≤ j
          · exact Or.inl (Or.inr ⟨a,hb,c⟩)
          · exact Or.inr (by omega)

theorem l2wBrk_sorted (j : ℕ) : (l2wBrk f j).Pairwise (· < ·) := by
  induction j with
  | zero => simp [l2wBrk]
  | succ j ih =>
    rw [l2wBrk_succ,List.pairwise_append]
    refine ⟨ih,?_,?_⟩
    · split_ifs <;> simp
    · intro a ha b hb
      split_ifs at hb
      · simp at hb
      · simp only [List.mem_singleton] at hb
        subst hb
        rcases l2wBrk_mem.1 ha with h|⟨_,h,_⟩ <;> omega

theorem l2wBrk_le {j i : ℕ} (h : i ∈ l2wBrk f j) : i ≤ j := by
  rcases l2wBrk_mem.1 h with h|⟨_,h,_⟩ <;> omega

theorem l2wBrk_ne_nil (j : ℕ) : l2wBrk f j ≠ [] :=
  List.ne_nil_of_mem (l2wBrk_mem.2 (Or.inl rfl))

theorem l2wBrk_length_pos (j : ℕ) : 0 < (l2wBrk f j).length :=
  List.length_pos_of_ne_nil (l2wBrk_ne_nil j)

theorem l2wBrk_length_le (j : ℕ) : (l2wBrk f j).length ≤ j+1 := by
  induction j with
  | zero => simp [l2wBrk]
  | succ j ih => rw [l2wBrk_succ,List.length_append]; split_ifs <;> simp <;> omega

theorem l2wBrk_zero (j : ℕ) : (l2wBrk f j)[0]'(l2wBrk_length_pos j) = 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [l2wBrk_succ]
    rw [List.getElem_append_left (l2wBrk_length_pos j)]
    exact ih

theorem l2w_sorted_lt_iff {L : List ℕ} (hL : L.Pairwise (· < ·)) {a b : ℕ} (ha : a < L.length)
    (hb : b < L.length) : L[a] < L[b] ↔ a < b := by
  constructor
  · intro h
    by_contra hab
    rcases lt_or_eq_of_le (not_lt.mp hab) with h'|h'
    · exact absurd (List.pairwise_iff_getElem.1 hL b a hb ha h') (by omega)
    · subst h'; exact lt_irrefl _ h
  · intro h
    exact List.pairwise_iff_getElem.1 hL a b ha hb h

/-- The offsets of a break list `L` with end `N`. -/
def l2wOff (L : List ℕ) (N b : ℕ) : ℕ := L.getD b N

theorem l2wOff_lt_of {L : List ℕ} {N b : ℕ} (hb : b < L.length) : l2wOff L N b = L[b] := by
  unfold l2wOff; rw [List.getD_eq_getElem _ _ hb]

theorem l2wOff_len {L : List ℕ} {N : ℕ} : l2wOff L N L.length = N := by
  simp [l2wOff]

/-- The bucket facts of the breaks of a function on `[0,N)`. -/
theorem l2wBrk_facts {N : ℕ} (hN : 0 < N) :
    let L := l2wBrk f (N-1)
    l2wOff L N 0 = 0 ∧ l2wOff L N L.length = N ∧
    (∀ b < L.length, l2wOff L N b < l2wOff L N (b+1)) ∧
    (∀ b < L.length, ∀ i, l2wOff L N b ≤ i → i < l2wOff L N (b+1) → f i = f (l2wOff L N b)) := by
  intro L
  have hS : L.Pairwise (· < ·) := l2wBrk_sorted _
  have hlt : ∀ c (hc : c < L.length), L[c] < N := fun c hc =>
    lt_of_le_of_lt (l2wBrk_le (List.getElem_mem hc)) (by omega)
  have hnext : ∀ b < L.length, l2wOff L N b < l2wOff L N (b+1) := by
    intro b hb
    rw [l2wOff_lt_of hb]
    by_cases hb1 : b+1 < L.length
    · rw [l2wOff_lt_of hb1]
      exact (l2w_sorted_lt_iff hS hb hb1).2 (by omega)
    · have : b+1 = L.length := by omega
      rw [this,l2wOff_len]
      exact hlt b hb
  refine ⟨?_,l2wOff_len,hnext,?_⟩
  · rw [l2wOff_lt_of (l2wBrk_length_pos _)]
    exact l2wBrk_zero _
  · intro b hb
    -- no break strictly inside a bucket
    have hno : ∀ i, l2wOff L N b < i → i < l2wOff L N (b+1) → i ∉ L := by
      intro i h1 h2 hi
      obtain ⟨c,hc,rfl⟩ := List.mem_iff_getElem.1 hi
      rw [l2wOff_lt_of hb] at h1
      have hbc : b < c := (l2w_sorted_lt_iff hS hb hc).1 h1
      by_cases hb1 : b+1 < L.length
      · rw [l2wOff_lt_of hb1] at h2
        have := (l2w_sorted_lt_iff hS hc hb1).1 h2
        omega
      · omega
    have hend : l2wOff L N (b+1) ≤ N := by
      by_cases hb1 : b+1 < L.length
      · rw [l2wOff_lt_of hb1]; exact (hlt _ hb1).le
      · have : b+1 = L.length := by omega
        rw [this,l2wOff_len]
    intro i h1 h2
    induction i with
    | zero =>
      have : l2wOff L N b = 0 := by omega
      rw [this]
    | succ i ih =>
      by_cases he : l2wOff L N b = i+1
      · rw [he]
      · have hmem := hno (i+1) (by omega) h2
        have hfi : f (i+1) = f i := by
          by_contra hne
          exact hmem (l2wBrk_mem.2 (Or.inr ⟨by omega,by omega,by simpa using hne⟩))
        rw [hfi]
        exact ih (by omega) (by omega)

/-- With `f` monotone on `[0,N)`, different buckets have different values. -/
theorem l2wBrk_distinct {N : ℕ} (hN : 0 < N) (hmono : ∀ i j, i ≤ j → j < N → f i ≤ f j)
    {b b' : ℕ} (hb : b < (l2wBrk f (N-1)).length) (hb' : b' < (l2wBrk f (N-1)).length)
    (hne : b ≠ b') :
    f (l2wOff (l2wBrk f (N-1)) N b) ≠ f (l2wOff (l2wBrk f (N-1)) N b') := by
  set L := l2wBrk f (N-1)
  have hS : L.Pairwise (· < ·) := l2wBrk_sorted _
  have hlt : ∀ c (hc : c < L.length), L[c] < N := fun c hc =>
    lt_of_le_of_lt (l2wBrk_le (List.getElem_mem hc)) (by omega)
  have key : ∀ b b', b < b' → (hb' : b' < L.length) → (hb : b < L.length) → f L[b] < f L[b'] := by
    intro b b' h hb' hb
    have hlt' : L[b] < L[b'] := (l2w_sorted_lt_iff hS hb hb').2 h
    rcases l2wBrk_mem.1 (List.getElem_mem hb') with h0|⟨h1,_,h3⟩
    · omega
    · have m1 := hmono L[b] (L[b']-1) (by omega) (by have := hlt b' hb'; omega)
      have m2 := hmono (L[b']-1) L[b'] (by omega) (hlt b' hb')
      omega
  rw [l2wOff_lt_of hb,l2wOff_lt_of hb']
  rcases lt_or_gt_of_ne hne with h|h
  · exact (key b b' h hb' hb).ne
  · exact (key b' b h hb hb').ne'

end Brk

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true
set_option linter.unusedSectionVars false

/-!
# L2 index stage: transport of the index formats

Every index format only reads cells below its `top`, and grows with the live set and with
`top`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
  {plan : Plan x hp} {mem mem' : ℕ → ℤ} {live live' : Set ℤ} {top top' : ℕ}

theorem l2wSpan_mono {live live' : Set ℤ} {b n : ℤ} (h : oracleLightDenseSpan live b n)
    (hl : live ⊆ live') : oracleLightDenseSpan live' b n :=
  fun i h1 h2 => hl (h i h1 h2)

theorem L2WSortedAt.transport {srt : ℕ} (h : L2WSortedAt x hp mem live srt top)
    (hm : ∀ z < top, mem' z = mem z) (hl : live ⊆ live') (ht : top ≤ top') :
    L2WSortedAt x hp mem' live' srt top' := by
  obtain ⟨h1,h2,h3,h4⟩ := h
  exact ⟨h1,fun j hj => by rw [hm _ (by omega)]; exact h2 j hj,by omega,l2wSpan_mono h4 hl⟩

theorem L2WGammaAt.transport {xi : ℕ} (h : L2WGammaAt x hp mem live xi top)
    (hm : ∀ z < top, mem' z = mem z) (hl : live ⊆ live') (ht : top ≤ top') :
    L2WGammaAt x hp mem' live' xi top' := by
  obtain ⟨h1,h2,h3⟩ := h
  refine ⟨fun i q => ?_,by omega,l2wSpan_mono h3 hl⟩
  have hi : i.val*pcW x hp+q.val < outer x hp*pcW x hp := by
    have := Nat.mul_le_mul_right (pcW x hp) (Nat.succ_le_of_lt i.isLt)
    rw [Nat.succ_mul] at this
    have := q.isLt
    omega
  rw [show xi+i.val*pcW x hp+q.val = xi+(i.val*pcW x hp+q.val) by omega,hm _ (by omega),
    ← show xi+i.val*pcW x hp+q.val = xi+(i.val*pcW x hp+q.val) by omega]
  exact h1 i q

theorem l2wPairRow_lt {q c : ℕ} (hq : q < x.n*x.n) (hc : c < l2wPairStride x hp) :
    q*l2wPairStride x hp+c < x.n*x.n*l2wPairStride x hp := by
  have := Nat.mul_le_mul_right (l2wPairStride x hp) (Nat.succ_le_of_lt hq)
  rw [Nat.succ_mul] at this
  omega

theorem l2wTau_lt {k start : ℕ} (side opp : Bool) (hs : start < k) :
    l2wTau k side opp start < 4*k := by
  unfold l2wTau
  cases side <;> cases opp <;> simp <;> omega

theorem L2WPairTabAt.transport {pt : ℕ} (h : L2WPairTabAt x hp hn source mem live pt top)
    (hm : ∀ z < top, mem' z = mem z) (hl : live ⊆ live') (ht : top ≤ top') :
    L2WPairTabAt x hp hn source mem' live' pt top' := by
  obtain ⟨h1,h2,h3⟩ := h
  have hS : l2wPairStride x hp = 4+4*outer x hp := rfl
  refine ⟨fun q hq => ⟨fun i hi => ?_,fun side opp start hs => ?_⟩,by omega,l2wSpan_mono h3 hl⟩
  · have hi' : i < 4 := by simpa using hi
    have := l2wPairRow_lt (x := x) (hp := hp) hq (c := i) (by omega)
    rw [hm _ (by omega)]
    exact (h1 q hq).1 i hi
  · have ht := l2wTau_lt side opp hs
    have := l2wPairRow_lt (x := x) (hp := hp) hq (c := 4+l2wTau (outer x hp) side opp start)
      (by omega)
    rw [hm _ (by omega)]
    exact (h1 q hq).2 side opp start hs

theorem l2wKappa_lt {side opp : Bool} {rem : ℕ} (h : rem ≤ mid x hp/2) :
    l2wKappa x hp side opp rem < 4*(mid x hp/2+1) := by
  unfold l2wKappa
  cases side <;> cases opp <;> simp <;> omega

theorem L2WColsAt.transport {ct : ℕ} (h : L2WColsAt x hp plan mem live ct top)
    (hm : ∀ z < top, mem' z = mem z) (hl : live ⊆ live') (ht : top ≤ top') :
    L2WColsAt x hp plan mem' live' ct top' := by
  obtain ⟨h1,h2,h3⟩ := h
  refine ⟨by omega,l2wSpan_mono h2 hl,fun side opp rem hr => ?_⟩
  obtain ⟨cp,a1,a2,a3,a4⟩ := h3 side opp rem hr
  have hk := l2wKappa_lt (x := x) (hp := hp) (side := side) (opp := opp) hr
  refine ⟨cp,fun i hi => ?_,fun b i hi => ?_,by omega,l2wSpan_mono a4 hl⟩
  · have hi' : i < 2 := by simpa using hi
    rw [hm _ (by omega)]; exact a1 i hi
  · have hi' : i < 3 := by simpa using hi
    have := b.isLt
    rw [hm _ (by omega)]; exact a2 b i hi


end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 index stage, buckets: code and callee bridges

The body `l2wbkBody b` runs from `[0,r,fr]` (record `[fr,srt,xi,lay,B,pt,ct]` at `r`):

* prelude: `lay`, `stop = M(lay+10)`, `n = M(stop)`, `N = n²`, `pt`, `M = clog₄(s·p)`,
  `k = ⌈10.107M⌉-M`, `S = 4+4k`, `b = clog₂(2n)` (doubling), `T = 80b`, the layout
  `pow = fr | bt = pow+T | dig = bt+12k | P0 = dig+N·T | regions of Z = 3N+4 cells`, the powers
  `pow[j] = 2^j` for `j < T`, and `R = 2^{16b}`;
* for each `τ < 4k`: the bits of the code `c(q) = l2wSigCode R (words q, key q τ)` of every pair
  into `dig`, the binary radix sort into `perm τ = P0+τ·Z`, the breaks of `i ↦ c(π i)` into
  `off τ = perm τ+2N+3`, and the header `[perm τ, nb, off τ]` at `bt+3τ`;
* the record `[r'+8, srt, xi, lay, B, pt, ct, bt]` at `r' = P0+4k·Z`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! ## Code -/

/-- The row base of pair `q`: `pt+q·S`. -/
def l2wbkRow (qe : Expr) : Expr := v 7 +' qe *' v 10

/-- The code of pair `q` at `τ = v 17`, with `R = v 16`. -/
def l2wbkCE (qe : Expr) : Expr :=
  ((((M (l2wbkRow qe +' k 0) *' v 16 +' M (l2wbkRow qe +' k 1)) *' v 16 +' M (l2wbkRow qe +' k 2)) *' v 16 +'
    M (l2wbkRow qe +' k 3)) *' v 16 +' M (l2wbkRow qe +' k 4 +' v 17))

/-- The prelude. -/
def l2wbkPre (b : ℕ) : Stmt :=
  .set 3 (M (v 1 +' k 3)) ;;
  .set 4 (M (v 3 +' k 10)) ;;
  .set 5 (M (v 4)) ;;
  .set 6 (v 5 *' v 5) ;;
  .set 7 (M (v 1 +' k 5)) ;;
  .call (b+1) [M (v 4 +' k 5),M (v 4 +' k 6)] 8 ;;
  .call (b+2) [v 8] 9 ;;
  .set 9 (v 9 -' v 8) ;;
  .set 10 (k 4 +' k 4 *' v 9) ;;
  .set 11 (k 1) ;;
  .set 12 (k 0) ;;
  .while (v 11 <' v 5 +' v 5) (.set 11 (v 11 +' v 11) ;; .set 12 (v 12 +' k 1)) ;;
  .set 13 (k 80 *' v 12) ;;
  .set 26 (v 2 +' v 13) ;;
  .set 27 (v 26 +' k 12 *' v 9) ;;
  .set 21 (v 27 +' v 6 *' v 13) ;;
  .set 22 (k 3 *' v 6 +' k 4) ;;
  .set 14 (k 1) ;;
  Stmt.for 15 (v 13) (.store (v 2 +' v 15) (v 14) ;; .set 14 (v 14 +' v 14)) ;;
  .set 16 (M (v 2 +' k 16 *' v 12))

/-- The code loop: the bits of `c(q)` for every pair. -/
def l2wbkCodes (b : ℕ) : Stmt :=
  Stmt.for 18 (v 6) (.call (b+3) [l2wbkCE (v 18),v 2,v 27 +' v 18 *' v 13,v 13] 19)

/-- The break scan over the sorted list at `v 20`, offsets at `v 23`, count in `v 24`. -/
def l2wbkScanStep : Stmt :=
  .ite (l2wbkCE (M (v 20 +' v 25 +' k 1)) =' l2wbkCE (M (v 20 +' v 25))) .skip
    (.store (v 23 +' v 24) (v 25 +' k 1) ;; .set 24 (v 24 +' k 1))

def l2wbkScan : Stmt :=
  .store (v 23) (k 0) ;;
  .set 24 (k 1) ;;
  Stmt.for 25 (v 6 -' k 1) l2wbkScanStep ;;
  .store (v 23 +' v 24) (v 6)

/-- The header of round `τ = v 17`. -/
def l2wbkHdr : Stmt :=
  .store (v 26 +' k 3 *' v 17) (v 20) ;;
  .store (v 26 +' k 3 *' v 17 +' k 1) (v 24) ;;
  .store (v 26 +' k 3 *' v 17 +' k 2) (v 23)

/-- One round `τ = v 17`. -/
def l2wbkRound (b : ℕ) : Stmt :=
  l2wbkCodes b ;;
  .set 20 (v 21 +' v 17 *' v 22) ;;
  .call (b+4) [v 6,v 27,v 13,v 20 +' v 6 +' v 6,k 0,v 20] 19 ;;
  .set 23 (v 20 +' v 6 +' v 6 +' k 3) ;;
  l2wbkScan ;;
  l2wbkHdr

/-- The record. -/
def l2wbkPost : Stmt :=
  .set 28 (v 21 +' k 4 *' v 9 *' v 22) ;;
  .store (v 28) (v 28 +' k 8) ;;
  .store (v 28 +' k 1) (M (v 1 +' k 1)) ;;
  .store (v 28 +' k 2) (M (v 1 +' k 2)) ;;
  .store (v 28 +' k 3) (v 3) ;;
  .store (v 28 +' k 4) (M (v 1 +' k 4)) ;;
  .store (v 28 +' k 5) (v 7) ;;
  .store (v 28 +' k 6) (M (v 1 +' k 6)) ;;
  .store (v 28 +' k 7) (v 26) ;;
  .set 0 (v 28)

def l2wbkBody (b : ℕ) : Stmt :=
  l2wbkPre b ;; Stmt.for 17 (k 4 *' v 9) (l2wbkRound b) ;; l2wbkPost

def l2wbkLib (b : ℕ) : Program :=
  [l2wbkBody b,pcClog4Body,pcCeilBody,walshPackedSelectorBitsBody,
    selectorGoodCatalogRadixBody (b+5) (b+6),countSortBody,copyBody]

theorem l2wbkLib_get {P : Program} {b : ℕ} (h : Installed P b (l2wbkLib b)) :
    P[b+0]? = some (l2wbkBody b) ∧ P[b+1]? = some pcClog4Body ∧ P[b+2]? = some pcCeilBody ∧
    P[b+3]? = some walshPackedSelectorBitsBody ∧
    P[b+4]? = some (selectorGoodCatalogRadixBody (b+5) (b+6)) ∧
    P[b+5]? = some countSortBody ∧ P[b+6]? = some copyBody := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;>
  · rw [h _ (by simp [l2wbkLib])]; rfl

/-! ## Callee bridges -/

section Bridges

variable {lim : Limits} {P : Program} {d : ℕ}

theorem l2wbk_ceil_imeets {p M T B : ℕ} {μ : ℕ → ℤ} {r : Set ℤ} (hP : P[p]? = some pcCeilBody)
    (hB : (B : ℤ) ≤ lim.word) (hT : ∀ j, j < T ↔ 1000*j < 10107*M)
    (hBT : 1000*T+1000 ≤ B) (hBN : 10107*M ≤ B) (hB1 : 10107 ≤ B) :
    IMeets lim P p d [(M : ℤ)] μ r (10*T+20)
      (fun ret μ' r' => ret = (T : ℤ) ∧ μ' = μ ∧ r ⊆ r') := by
  have hM : Meets lim P p d [(M : ℤ)] μ (10*T+20) (fun ret μ' => ret = (T : ℤ) ∧ μ' = μ) :=
    ⟨_,hP,pcCeil_ends hB hT hBT hBN hB1⟩
  refine (IMeets.of_meets (Rl := fun _ r' => r ⊆ r') hM ?_).mono le_rfl
    (fun _ _ _ h => ⟨h.1.1,h.1.2,h.2⟩)
  intro body out t hb he
  rw [hP,Option.some.injEq] at hb
  subst hb
  obtain ⟨r',h⟩ := oracleNativeInitializedExec_of_noHeapReads (allowed := fun _ => false) he
    (by intro p b h; simp at h) pcLayout_noHeap.2.1 r
  exact ⟨r',h,h.keeps⟩

theorem l2wbk_bits_imeets {p powers dst T : ℕ} {μ : ℕ → ℤ} {r : Set ℤ} (w : Fin T → Bool)
    (hP : P[p]? = some walshPackedSelectorBitsBody)
    (hPowers : ∀ i < T, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hPowLive : OracleWalshInitializedRange r powers T)
    (hRegion : powers+T ≤ lim.space) (hDst : dst+T ≤ lim.space)
    (hApart : Apart powers T dst T) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hOne : 1 ≤ lim.word) (hBound : ((2^T : ℕ) : ℤ) ≤ lim.word) :
    IMeets lim P p d [((walshWordIndex T w).val : ℤ),(powers : ℤ),(dst : ℤ),(T : ℤ)] μ r
      (walshPackedSelectorBitsTime T) (fun _ μ' r' =>
        (∀ i : Fin T, μ' (dst+i.val) = walshLocatorBitWord (w i)) ∧ SameOutside μ μ' dst T ∧
        r ⊆ r' ∧ OracleWalshInitializedRange r' dst T) := by
  have hM := walshPackedSelectorBits_meets (d := d) w hP hPowers hRegion hDst hApart hSpace hOne hBound
  refine (IMeets.of_meets (Rl := fun _ r' => r ⊆ r' ∧ OracleWalshInitializedRange r' dst T)
    hM ?_).mono le_rfl (fun _ _ _ h => ⟨h.1.2.1,h.1.2.2,h.2.1,h.2.2⟩)
  intro body out t hb he
  rw [hP,Option.some.injEq] at hb
  subst hb
  obtain ⟨r',h,hl⟩ := oracleLightWalshPackedSelectorBits_initialized (r := r) he
    (by simpa [frame] using hPowLive)
  exact ⟨r',h,h.keeps,by simpa [frame] using hl⟩

theorem l2wbk_radix_imeets {p pCount pCopy n digits bits cnt perm : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    (word : ℕ → Fin bits → Bool)
    (he : P[p]? = some (selectorGoodCatalogRadixBody pCount pCopy))
    (hc : P[pCount]? = some countSortBody) (hp : P[pCopy]? = some copyBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hTwo : 2 ≤ lim.word) (hBits : (bits : ℤ) ≤ lim.word)
    (hDigits : digits+n*bits ≤ perm) (hCnt : perm+2*n ≤ cnt)
    (hRoom : cnt+3 ≤ lim.space)
    (hData : ∀ i < n, ∀ j : Fin bits, μ (digits+i*bits+j.val) = if word i j then 1 else 0)
    (hLive : ∀ i < n, ∀ j : Fin bits, ((digits+i*bits+j.val : ℕ) : ℤ) ∈ r) :
    IMeets lim P p d [(n : ℤ),(digits : ℤ),(bits : ℤ),(cnt : ℤ),0,(perm : ℤ)] μ r
      (selectorGoodCatalogRadixTime n bits) (fun _ μ' r' =>
        (∃ π : List ℕ, π.Perm (List.range n) ∧ SegN μ' perm π ∧
          (π.map (fun i => (walshWordIndex bits (word i)).val)).Pairwise (· ≤ ·)) ∧
        (∀ z < perm, μ' z = μ z) ∧ r ⊆ r' ∧ OracleWalshInitializedRange r' perm n) := by
  have hM := selectorGoodCatalogRadix_meets (cnt := cnt) (perm := perm) word he hc hp hDepth hSpace
    hTwo hBits hDigits hCnt hRoom hData
  refine (IMeets.of_meets (Rl := fun _ r' => r ⊆ r' ∧ OracleWalshInitializedRange r' perm n)
    hM ?_).mono le_rfl ?_
  · intro body out t hb hex
    rw [he,Option.some.injEq] at hb
    subst hb
    obtain ⟨final,h,hl,-⟩ := oracleLightGoodCatalogRadix_initialized (ready := r) word hc hp hRoom
      hSpace hDigits hCnt hBits hLive hData hex
    exact ⟨final,h,h.keeps,hl⟩
  · rintro _ μ' r' ⟨⟨-,π,h1,h2,h3,h4⟩,h5,h6⟩
    exact ⟨⟨π,h1,h2,h3⟩,h4,h5,h6⟩

end Bridges

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 index stage, buckets: expressions

`ESR lim σ r e z`: the expression `e` is safe in `σ`, has value `z` and reads only live cells.
Compositional rules, and the code expression `l2wbkCE`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-- Safe, with value `z`, reading live cells. -/
def ESR (lim : Limits) (σ : State) (r : Set ℤ) (e : Expr) (z : ℤ) : Prop :=
  e.Safe lim σ ∧ e.val σ = z ∧ OracleNativeExpressionReads σ r e

section ESR

variable {lim : Limits} {σ : State} {r : Set ℤ}

theorem ESR.var {x : ℕ} {z : ℤ} (h : σ.loc x = z) : ESR lim σ r (v x) z :=
  ⟨trivial,h,trivial⟩

theorem ESR.const {n : ℕ} (h : (n : ℤ) ≤ lim.word) : ESR lim σ r (k n) n :=
  ⟨h,rfl,trivial⟩

theorem ESR.add {a b : Expr} {za zb : ℤ} (ha : ESR lim σ r a za) (hb : ESR lim σ r b zb)
    (h : |za+zb| ≤ lim.word) : ESR lim σ r (a +' b) (za+zb) := by
  obtain ⟨a1,a2,a3⟩ := ha
  obtain ⟨b1,b2,b3⟩ := hb
  refine ⟨⟨a1,b1,?_⟩,?_,⟨a3,b3⟩⟩
  · simp only [Op.eval,a2,b2]; exact h
  · simp only [Expr.val,Op.eval,a2,b2]

theorem ESR.sub {a b : Expr} {za zb : ℤ} (ha : ESR lim σ r a za) (hb : ESR lim σ r b zb)
    (h : |za-zb| ≤ lim.word) : ESR lim σ r (a -' b) (za-zb) := by
  obtain ⟨a1,a2,a3⟩ := ha
  obtain ⟨b1,b2,b3⟩ := hb
  refine ⟨⟨a1,b1,?_⟩,?_,⟨a3,b3⟩⟩
  · simp only [Op.eval,a2,b2]; exact h
  · simp only [Expr.val,Op.eval,a2,b2]

theorem ESR.mul {a b : Expr} {za zb : ℤ} (ha : ESR lim σ r a za) (hb : ESR lim σ r b zb)
    (h : |za*zb| ≤ lim.word) : ESR lim σ r (a *' b) (za*zb) := by
  obtain ⟨a1,a2,a3⟩ := ha
  obtain ⟨b1,b2,b3⟩ := hb
  refine ⟨⟨a1,b1,?_⟩,?_,⟨a3,b3⟩⟩
  · simp only [Op.eval,a2,b2]; exact h
  · simp only [Expr.val,Op.eval,a2,b2]

/-- Natural-number forms. -/
theorem ESR.addN {a b : Expr} {za zb : ℕ} (ha : ESR lim σ r a za) (hb : ESR lim σ r b zb)
    (h : ((za+zb : ℕ) : ℤ) ≤ lim.word) : ESR lim σ r (a +' b) ((za+zb : ℕ) : ℤ) := by
  have := ESR.add ha hb (by rw [abs_of_nonneg (by positivity)]; push_cast at h; exact h)
  push_cast; exact this

theorem ESR.mulN {a b : Expr} {za zb : ℕ} (ha : ESR lim σ r a za) (hb : ESR lim σ r b zb)
    (h : ((za*zb : ℕ) : ℤ) ≤ lim.word) : ESR lim σ r (a *' b) ((za*zb : ℕ) : ℤ) := by
  have := ESR.mul ha hb (by rw [abs_of_nonneg (by positivity)]; push_cast at h; exact h)
  push_cast; exact this

theorem ESR.subN {a b : Expr} {za zb : ℕ} (ha : ESR lim σ r a za) (hb : ESR lim σ r b zb)
    (hle : zb ≤ za) (h : (za : ℤ) ≤ lim.word) : ESR lim σ r (a -' b) ((za-zb : ℕ) : ℤ) := by
  have := ESR.sub ha hb (by rw [abs_of_nonneg (by omega)]; omega)
  rw [Nat.cast_sub hle]; exact this

theorem ESR.load {a : Expr} {z : ℕ} {w : ℤ} (ha : ESR lim σ r a z) (hz : z < lim.space)
    (hm : σ.mem z = w) (hl : (z : ℤ) ∈ r) : ESR lim σ r (M a) w := by
  obtain ⟨a1,a2,a3⟩ := ha
  refine ⟨⟨a1,?_⟩,?_,⟨a3,?_⟩⟩
  · rw [a2]; exact ⟨by positivity,by exact_mod_cast hz⟩
  · simp only [Expr.val,a2,Int.toNat_natCast,hm]
  · rw [a2]; exact hl

theorem ESR.mono {e : Expr} {z : ℤ} {r' : Set ℤ} (h : ESR lim σ r e z) (hr : r ⊆ r') :
    ESR lim σ r' e z :=
  ⟨h.1,h.2.1,h.2.2.mono hr⟩

end ESR

/-! ## The configuration of a run -/

/-- The scalars of a run of the buckets body. -/
structure L2wbkCfg where
  r : ℕ
  fr : ℕ
  lay : ℕ
  stop : ℕ
  n : ℕ
  pt : ℕ
  M : ℕ
  k : ℕ
  b : ℕ

namespace L2wbkCfg

variable (c : L2wbkCfg)

def N : ℕ := c.n*c.n
def S : ℕ := 4+4*c.k
def T : ℕ := 80*c.b
def R : ℕ := 2^(16*c.b)
def bt : ℕ := c.fr+c.T
def dig : ℕ := c.bt+12*c.k
def P0 : ℕ := c.dig+c.N*c.T
def Z : ℕ := 3*c.N+4
def perm (τ : ℕ) : ℕ := c.P0+τ*c.Z
def off (τ : ℕ) : ℕ := c.perm τ+2*c.N+3
def top : ℕ := c.P0+4*c.k*c.Z

/-- The registers that hold the scalars. -/
def Regs (σ : State) : Prop :=
  σ.loc 1 = c.r ∧ σ.loc 2 = c.fr ∧ σ.loc 3 = c.lay ∧ σ.loc 4 = c.stop ∧ σ.loc 5 = c.n ∧
  σ.loc 6 = c.N ∧ σ.loc 7 = c.pt ∧ σ.loc 8 = c.M ∧ σ.loc 9 = c.k ∧ σ.loc 10 = c.S ∧
  σ.loc 12 = c.b ∧ σ.loc 13 = c.T ∧ σ.loc 16 = c.R ∧ σ.loc 21 = c.P0 ∧ σ.loc 22 = c.Z ∧
  σ.loc 26 = c.bt ∧ σ.loc 27 = c.dig

/-- The scalar registers. -/
def regSet : List ℕ := [1,2,3,4,5,6,7,8,9,10,12,13,16,21,22,26,27]

theorem Regs.update {c : L2wbkCfg} {σ : State} (h : c.Regs σ) {x : ℕ} (hx : x ∉ regSet) (z : ℤ) :
    c.Regs { σ with loc := Function.update σ.loc x z } := by
  simp only [regSet,List.mem_cons,List.not_mem_nil,or_false,not_or] at hx
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h12,h13,h16,h21,h22,h26,h27⟩ := h
  simp only [Regs,Function.update_apply]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    (rw [if_neg (by omega)]; assumption)


theorem Regs.of_loc {c : L2wbkCfg} {σ σ' : State} (h : c.Regs σ)
    (hl : ∀ y ∈ regSet, σ'.loc y = σ.loc y) : c.Regs σ' := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h12,h13,h16,h21,h22,h26,h27⟩ := h
  simp only [regSet,List.mem_cons,List.not_mem_nil,or_false] at hl
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    (rw [hl _ (by simp)]; assumption)

/-- Size facts of a run. -/
structure Ok (lim : Limits) : Prop where
  space : (lim.space : ℤ) ≤ lim.word
  room : c.top+8 ≤ lim.space
  pow : ((2^c.T : ℕ) : ℤ) ≤ lim.word
  n1 : 1 ≤ c.n
  b1 : 1 ≤ c.b
  tab : c.pt+c.N*c.S ≤ c.fr
  big : (10000 : ℤ) ≤ lim.word

/-- The pair table: every used cell is live, nonnegative and below `R`. -/
def TabOk (μ : ℕ → ℤ) (live : Set ℤ) : Prop :=
  ∀ q < c.N, ∀ j < c.S, 0 ≤ μ (c.pt+q*c.S+j) ∧ μ (c.pt+q*c.S+j) < c.R ∧
    ((c.pt+q*c.S+j : ℕ) : ℤ) ∈ live

/-- The table word `j` of pair `q`. -/
def wd (μ : ℕ → ℤ) (q j : ℕ) : ℕ := (μ (c.pt+q*c.S+j)).toNat

/-- The code of pair `q` in round `τ`. -/
def cd (μ : ℕ → ℤ) (τ q : ℕ) : ℕ :=
  l2wSigCode c.R ((c.wd μ q 0,c.wd μ q 1,c.wd μ q 2,c.wd μ q 3),c.wd μ q (4+τ))

theorem T_eq : c.T = 5*(16*c.b) := by unfold T; ring

theorem R_pow5 : c.R^5 = 2^c.T := by
  unfold R; rw [← pow_mul,T_eq]; ring_nf

theorem R_pos : 0 < c.R := by unfold R; positivity


theorem cd_lt {μ : ℕ → ℤ} {live : Set ℤ} (h : c.TabOk μ live) {τ q : ℕ} (hτ : τ < 4*c.k)
    (hq : q < c.N) : c.cd μ τ q < 2^c.T := by
  rw [← R_pow5]
  apply l2wSigCode_lt
  have hw : ∀ j < c.S, c.wd μ q j < c.R := by
    intro j hj
    obtain ⟨h1,h2,_⟩ := h q hq j hj
    unfold wd
    have := c.R_pos
    omega
  have hS : c.S = 4+4*c.k := rfl
  exact ⟨hw 0 (by omega),hw 1 (by omega),hw 2 (by omega),hw 3 (by omega),hw _ (by omega)⟩

end L2wbkCfg

/-! ## The code expression -/

section CE

variable {lim : Limits} {σ : State} {r : Set ℤ} {c : L2wbkCfg} {μ : ℕ → ℤ} {live : Set ℤ}

theorem l2wbk_row_esr {qe : Expr} {q j : ℕ} (hR : c.Regs σ) (hq : ESR lim σ r qe q)
    (hqN : q < c.N) (hj : j < c.S) (ok : c.Ok lim) :
    ESR lim σ r (l2wbkRow qe +' k j) ((c.pt+q*c.S+j : ℕ) : ℤ) := by
  have hrow := Nat.mul_le_mul_right c.S (Nat.succ_le_of_lt hqN)
  rw [Nat.succ_mul] at hrow
  have hsp := ok.space
  have hroom := ok.room
  have htab := ok.tab
  have hfr : c.fr ≤ c.top := by
    simp only [L2wbkCfg.top,L2wbkCfg.P0,L2wbkCfg.dig,L2wbkCfg.bt]; omega
  have hle : ((c.pt+q*c.S+j : ℕ) : ℤ) ≤ lim.word := by
    have : c.pt+q*c.S+j ≤ lim.space := by omega
    have : ((c.pt+q*c.S+j : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast this
    omega
  have h1 : ESR lim σ r (qe *' v 10) ((q*c.S : ℕ) : ℤ) :=
    ESR.mulN hq (ESR.var hR.2.2.2.2.2.2.2.2.2.1) (by
      have : ((q*c.S : ℕ) : ℤ) ≤ ((c.pt+q*c.S+j : ℕ) : ℤ) := by exact_mod_cast (by omega)
      omega)
  have h2 : ESR lim σ r (l2wbkRow qe) ((c.pt+q*c.S : ℕ) : ℤ) :=
    ESR.addN (ESR.var hR.2.2.2.2.2.2.1) h1 (by
      have : ((c.pt+q*c.S : ℕ) : ℤ) ≤ ((c.pt+q*c.S+j : ℕ) : ℤ) := by exact_mod_cast (by omega)
      omega)
  have hjw : (j : ℤ) ≤ lim.word := by
    have : ((j : ℕ) : ℤ) ≤ ((c.pt+q*c.S+j : ℕ) : ℤ) := by exact_mod_cast (by omega)
    omega
  exact ESR.addN h2 (ESR.const hjw) hle

theorem l2wbk_load_esr {qe : Expr} {q j : ℕ} (hR : c.Regs σ) (hq : ESR lim σ r qe q)
    (hqN : q < c.N) (hj : j < c.S) (ok : c.Ok lim) (tab : c.TabOk μ live)
    (hmem : ∀ z < c.fr, σ.mem z = μ z) (hlive : live ⊆ r) :
    ESR lim σ r (M (l2wbkRow qe +' k j)) (c.wd μ q j : ℤ) := by
  have hrow := Nat.mul_le_mul_right c.S (Nat.succ_le_of_lt hqN)
  rw [Nat.succ_mul] at hrow
  have htab := ok.tab
  have hroom := ok.room
  have hfr : c.fr ≤ c.top := by
    simp only [L2wbkCfg.top,L2wbkCfg.P0,L2wbkCfg.dig,L2wbkCfg.bt]; omega
  obtain ⟨t1,_,t3⟩ := tab q hqN j hj
  refine ESR.load (l2wbk_row_esr hR hq hqN hj ok) (by omega) ?_ (hlive t3)
  rw [hmem _ (by omega)]
  unfold L2wbkCfg.wd
  omega

theorem l2wbk_key_esr {qe : Expr} {q τ : ℕ} (hR : c.Regs σ) (h17 : σ.loc 17 = τ)
    (hτ : τ < 4*c.k) (hq : ESR lim σ r qe q)
    (hqN : q < c.N) (ok : c.Ok lim) (tab : c.TabOk μ live)
    (hmem : ∀ z < c.fr, σ.mem z = μ z) (hlive : live ⊆ r) :
    ESR lim σ r (M (l2wbkRow qe +' k 4 +' v 17)) (c.wd μ q (4+τ) : ℤ) := by
  have hrow := Nat.mul_le_mul_right c.S (Nat.succ_le_of_lt hqN)
  rw [Nat.succ_mul] at hrow
  have htab := ok.tab
  have hroom := ok.room
  have hsp := ok.space
  have hS : c.S = 4+4*c.k := rfl
  have hfr : c.fr ≤ c.top := by
    simp only [L2wbkCfg.top,L2wbkCfg.P0,L2wbkCfg.dig,L2wbkCfg.bt]; omega
  obtain ⟨t1,_,t3⟩ := tab q hqN (4+τ) (by omega)
  have h4 := l2wbk_row_esr (j := 4) hR hq hqN (by omega) ok
  have hle : ((c.pt+q*c.S+(4+τ) : ℕ) : ℤ) ≤ lim.word := by
    have : c.pt+q*c.S+(4+τ) ≤ lim.space := by omega
    have : ((c.pt+q*c.S+(4+τ) : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast this
    omega
  have h5 : ESR lim σ r (l2wbkRow qe +' k 4 +' v 17) ((c.pt+q*c.S+(4+τ) : ℕ) : ℤ) := by
    have := ESR.addN h4 (ESR.var (r := r) (lim := lim) h17) (by
      rw [show c.pt+q*c.S+4+τ = c.pt+q*c.S+(4+τ) by omega]; exact hle)
    rwa [show c.pt+q*c.S+4+τ = c.pt+q*c.S+(4+τ) by omega] at this
  refine ESR.load h5 (by omega) ?_ (hlive t3)
  rw [hmem _ (by omega)]
  unfold L2wbkCfg.wd
  omega

/-- The code expression of pair `q` in round `τ`. -/
theorem l2wbkCE_esr {qe : Expr} {q τ : ℕ} (hR : c.Regs σ) (h17 : σ.loc 17 = τ)
    (hτ : τ < 4*c.k) (hq : ESR lim σ r qe q)
    (hqN : q < c.N) (ok : c.Ok lim) (tab : c.TabOk μ live)
    (hmem : ∀ z < c.fr, σ.mem z = μ z) (hlive : live ⊆ r) :
    ESR lim σ r (l2wbkCE qe) (c.cd μ τ q : ℤ) := by
  have hS : c.S = 4+4*c.k := rfl
  have hw : ∀ j < c.S, c.wd μ q j < c.R := by
    intro j hj
    obtain ⟨h1,h2,_⟩ := tab q hqN j hj
    unfold L2wbkCfg.wd
    have := c.R_pos
    omega
  have hR5 : ((c.R^5 : ℕ) : ℤ) ≤ lim.word := by rw [c.R_pow5]; exact ok.pow
  have hRv : ESR lim σ r (v 16) (c.R : ℤ) := ESR.var hR.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hRp := c.R_pos
  -- bounds: A·R+w < R^(m+1)
  have step : ∀ {A w m : ℕ}, A < c.R^m → w < c.R → A*c.R+w < c.R^(m+1) := by
    intro A w m hA hw'
    rw [pow_succ]
    calc A*c.R+w < A*c.R+c.R := by omega
      _ = (A+1)*c.R := by ring
      _ ≤ c.R^m*c.R := Nat.mul_le_mul_right _ hA
  have hle5 : ∀ m ≤ 5, ((c.R^m : ℕ) : ℤ) ≤ lim.word := fun m hm =>
    le_trans (by exact_mod_cast Nat.pow_le_pow_right hRp hm) hR5
  have L0 := l2wbk_load_esr (j := 0) hR hq hqN (by omega) ok tab hmem hlive
  have L1 := l2wbk_load_esr (j := 1) hR hq hqN (by omega) ok tab hmem hlive
  have L2 := l2wbk_load_esr (j := 2) hR hq hqN (by omega) ok tab hmem hlive
  have L3 := l2wbk_load_esr (j := 3) hR hq hqN (by omega) ok tab hmem hlive
  have L4 := l2wbk_key_esr hR h17 hτ hq hqN ok tab hmem hlive
  set w0 := c.wd μ q 0
  set w1 := c.wd μ q 1
  set w2 := c.wd μ q 2
  set w3 := c.wd μ q 3
  set w4 := c.wd μ q (4+τ)
  have b0 : w0 < c.R^1 := by simpa using hw 0 (by omega)
  have b1 := step b0 (hw 1 (by omega))
  have b2 := step b1 (hw 2 (by omega))
  have b3 := step b2 (hw 3 (by omega))
  have b4 := step b3 (hw (4+τ) (by omega))
  have hlt : ∀ {a m : ℕ}, a < c.R^m → m ≤ 5 → ((a : ℕ) : ℤ) ≤ lim.word := fun {a m} ha hm =>
    le_trans (by exact_mod_cast ha.le) (hle5 m hm)
  have E1 := ESR.mulN L0 hRv (hlt (lt_of_le_of_lt (Nat.le_add_right _ 0) (step b0 hRp)) (by norm_num))
  have E2 := ESR.addN E1 L1 (hlt b1 (by norm_num))
  have E3 := ESR.mulN E2 hRv (hlt (lt_of_le_of_lt (Nat.le_add_right _ 0) (step b1 hRp)) (by norm_num))
  have E4 := ESR.addN E3 L2 (hlt b2 (by norm_num))
  have E5 := ESR.mulN E4 hRv (hlt (lt_of_le_of_lt (Nat.le_add_right _ 0) (step b2 hRp)) (by norm_num))
  have E6 := ESR.addN E5 L3 (hlt b3 (by norm_num))
  have E7 := ESR.mulN E6 hRv (hlt (lt_of_le_of_lt (Nat.le_add_right _ 0) (step b3 hRp)) (by norm_num))
  have E8 := ESR.addN E7 L4 (hlt b4 (by norm_num))
  exact E8

end CE

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JC (`layout`): straight-line blocks

A small framework that turns straight-line code (`set`, `ld`, `st`, `call`) into one lemma
`h2q3cjlSl_iends`: the registers are tracked as a function `ρ : ℕ → ℕ` (all registers hold naturals),
the memory `μ`, the live set `r`; `slRun` is the semantic run, `slOk` the side conditions (word
bounds `≤ B`, addresses, live cells, the calls' contracts), `slCost` the time. Calls are described
by an oracle `O p vals` (the result) and `Tc p vals` (the time); the callee is assumed to neither
change the memory nor the live set.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The natural value of a register-only expression. -/
def slEv (ρ : ℕ → ℕ) : Expr → ℕ
  | .const n => n
  | .var x => ρ x
  | .op .add a b => slEv ρ a + slEv ρ b
  | .op .sub a b => slEv ρ a - slEv ρ b
  | .op .mul a b => slEv ρ a * slEv ρ b
  | .load _ => 0

/-- The side conditions of a register-only expression: every operation's result is `≤ B`
(subtraction does not truncate). -/
def slRok (ρ : ℕ → ℕ) (B : ℕ) : Expr → Prop
  | .const n => n ≤ B
  | .var _ => True
  | .op .add a b => slRok ρ B a ∧ slRok ρ B b ∧ slEv ρ a + slEv ρ b ≤ B
  | .op .sub a b => slRok ρ B a ∧ slRok ρ B b ∧ slEv ρ b ≤ slEv ρ a ∧
      slEv ρ a - slEv ρ b ≤ B
  | .op .mul a b => slRok ρ B a ∧ slRok ρ B b ∧ slEv ρ a * slEv ρ b ≤ B
  | .load _ => False

theorem slRok_reg (ρ : ℕ → ℕ) (B : ℕ) : ∀ e : Expr, slRok ρ B e → oracleNativeRegisterExpr e = true
  | .const _, _ => rfl
  | .var _, _ => rfl
  | .op .add a b, h => by
      simp only [oracleNativeRegisterExpr, Bool.and_eq_true]
      exact ⟨slRok_reg ρ B a h.1, slRok_reg ρ B b h.2.1⟩
  | .op .sub a b, h => by
      simp only [oracleNativeRegisterExpr, Bool.and_eq_true]
      exact ⟨slRok_reg ρ B a h.1, slRok_reg ρ B b h.2.1⟩
  | .op .mul a b, h => by
      simp only [oracleNativeRegisterExpr, Bool.and_eq_true]
      exact ⟨slRok_reg ρ B a h.1, slRok_reg ρ B b h.2.1⟩
  | .load _, h => h.elim

theorem slEsr {lim : Limits} {σ : State} {r : Set ℤ} {ρ : ℕ → ℕ} {B : ℕ}
    (hσ : ∀ x, σ.loc x = (ρ x : ℤ)) (hB : (B : ℤ) ≤ lim.word) :
    ∀ e : Expr, slRok ρ B e → ESR lim σ r e (slEv ρ e : ℕ)
  | .const n, h => by
      have := ESR.const (lim := lim) (σ := σ) (r := r) (n := n) (le_trans (by exact_mod_cast h) hB)
      simpa [slEv] using this
  | .var x, _ => by simpa [slEv] using ESR.var (lim := lim) (r := r) (hσ x)
  | .op .add a b, h => by
      have := ESR.addN (slEsr (r := r) hσ hB a h.1) (slEsr (r := r) hσ hB b h.2.1)
        (le_trans (by exact_mod_cast h.2.2) hB)
      simpa [slEv] using this
  | .op .sub a b, h => by
      have ha := slEsr (r := r) hσ hB a h.1
      have hb := slEsr (r := r) hσ hB b h.2.1
      have := ESR.sub ha hb (by
        rw [← Nat.cast_sub h.2.2.1, abs_of_nonneg (by positivity)]
        exact le_trans (by exact_mod_cast h.2.2.2) hB)
      rw [← Nat.cast_sub h.2.2.1] at this
      simpa [slEv] using this
  | .op .mul a b, h => by
      have := ESR.mulN (slEsr (r := r) hσ hB a h.1) (slEsr (r := r) hσ hB b h.2.1)
        (le_trans (by exact_mod_cast h.2.2) hB)
      simpa [slEv] using this
  | .load _, h => h.elim

/-- The configuration of a straight-line run. -/
structure SlSt where
  ρ : ℕ → ℕ
  μ : ℕ → ℤ
  r : Set ℤ

def SlSt.σ (s : SlSt) : State := ⟨fun x => (s.ρ x : ℤ), s.μ⟩

/-- Straight-line steps. -/
inductive Sl
  | set (x : ℕ) (e : Expr)
  | ld (x : ℕ) (a : Expr)
  | st (a e : Expr)
  | call (p : ℕ) (args : List Expr) (x : ℕ)

def Sl.stmt : Sl → Stmt
  | .set x e => .set x e
  | .ld x a => .set x (M a)
  | .st a e => .store a e
  | .call p args x => .call p args x

/-- The block `l` as a statement. -/
def slStmt : List Sl → Stmt
  | [] => .skip
  | s :: l => s.stmt ;; slStmt l

section Sem

variable (O : ℕ → List ℕ → ℕ) (Tc : ℕ → List ℕ → ℕ)

def Sl.step : Sl → SlSt → SlSt
  | .set x e, s => ⟨Function.update s.ρ x (slEv s.ρ e), s.μ, s.r⟩
  | .ld x a, s => ⟨Function.update s.ρ x (s.μ (slEv s.ρ a)).toNat, s.μ, s.r⟩
  | .st a e, s => ⟨s.ρ, Function.update s.μ (slEv s.ρ a) (slEv s.ρ e), insert ((slEv s.ρ a : ℕ) : ℤ) s.r⟩
  | .call p args x, s => ⟨Function.update s.ρ x (O p (args.map (slEv s.ρ))), s.μ, s.r⟩

def Sl.ok (lim : Limits) (P : Program) (d B : ℕ) : Sl → SlSt → Prop
  | .set _ e, s => slRok s.ρ B e
  | .ld _ a, s => slRok s.ρ B a ∧ slEv s.ρ a < lim.space ∧ ((slEv s.ρ a : ℕ) : ℤ) ∈ s.r ∧ 0 ≤ s.μ (slEv s.ρ a)
  | .st a e, s => slRok s.ρ B a ∧ slRok s.ρ B e ∧ slEv s.ρ a < lim.space
  | .call p args _, s => (∀ e ∈ args, slRok s.ρ B e) ∧ d < lim.depth ∧
      IMeets lim P p (d+1) ((args.map (slEv s.ρ)).map (fun z : ℕ => (z : ℤ))) s.μ s.r
        (Tc p (args.map (slEv s.ρ)))
        fun ret μ' r' => ret = ((O p (args.map (slEv s.ρ)) : ℕ) : ℤ) ∧ μ' = s.μ ∧ r' = s.r

def Sl.cost : Sl → SlSt → ℕ
  | .set _ e, _ => e.cost+1
  | .ld _ a, _ => a.cost+2
  | .st a e, _ => a.cost+e.cost+1
  | .call p args _, s => (args.map Expr.cost).sum+2+Tc p (args.map (slEv s.ρ))

def slRun : List Sl → SlSt → SlSt
  | [], s => s
  | a :: l, s => slRun l (a.step O s)

def slOk (lim : Limits) (P : Program) (d B : ℕ) : List Sl → SlSt → Prop
  | [], _ => True
  | a :: l, s => a.ok O Tc lim P d B s ∧ slOk lim P d B l (a.step O s)

def slCost : List Sl → SlSt → ℕ
  | [], _ => 0
  | a :: l, s => a.cost Tc s+slCost l (a.step O s)

end Sem

section Lemmas

variable {lim : Limits} {P : Program} {d B : ℕ} (O : ℕ → List ℕ → ℕ) (Tc : ℕ → List ℕ → ℕ)

theorem SlSt.σ_loc (s : SlSt) (x : ℕ) : s.σ.loc x = (s.ρ x : ℤ) := rfl

theorem update_σ_loc (s : SlSt) (x : ℕ) (z : ℕ) :
    Function.update s.σ.loc x (z : ℤ) = fun y => ((Function.update s.ρ x z y : ℕ) : ℤ) := by
  funext y; by_cases h : y = x <;> simp [Function.update_apply, h, SlSt.σ]

theorem Sl.iends (hB : (B : ℤ) ≤ lim.word) (a : Sl) (s : SlSt) (h : a.ok O Tc lim P d B s) :
    IEnds lim P d a.stmt s.σ s.r (a.cost Tc s) fun σ' r' => σ' = (a.step O s).σ ∧ r' = (a.step O s).r := by
  have hσ : ∀ x, s.σ.loc x = (s.ρ x : ℤ) := fun x => rfl
  cases a with
  | set x e =>
    have he := slEsr (r := s.r) hσ hB e h
    refine IEnds.set he.1 he.2.2 (by simp [Sl.cost]) ?_
    rw [he.2.1]
    refine ⟨?_, rfl⟩
    simp only [Sl.step, SlSt.σ, State.mk.injEq, and_true]
    exact update_σ_loc s x _
  | ld x a =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    have ha := slEsr (r := s.r) hσ hB a h1
    have hreg := slRok_reg _ _ a h1
    refine IEnds.set (e := M a) ⟨ha.1, ?_⟩ ?_ (by simp [Sl.cost]) ?_
    · rw [ha.2.1]; exact ⟨by positivity, by exact_mod_cast h2⟩
    · exact ⟨ha.2.2, by rw [ha.2.1]; exact h3⟩
    · have hv : (M a).val s.σ = s.μ (slEv s.ρ a) := by
        simp only [Expr.val, ha.2.1, Int.toNat_natCast]; rfl
      rw [hv]
      refine ⟨?_, rfl⟩
      simp only [Sl.step, SlSt.σ, State.mk.injEq, and_true]
      funext y
      by_cases hy : y = x
      · subst hy; simp [Function.update_apply]; omega
      · simp [Function.update_apply, hy]
  | st a e =>
    obtain ⟨h1, h2, h3⟩ := h
    have ha := slEsr (r := s.r) hσ hB a h1
    have he := slEsr (r := s.r) hσ hB e h2
    refine IEnds.store ha.1 he.1 ?_ ha.2.2 he.2.2 (by simp [Sl.cost]) ?_
    · rw [ha.2.1]; exact ⟨by positivity, by exact_mod_cast h3⟩
    · rw [ha.2.1, he.2.1, Int.toNat_natCast]
      exact ⟨rfl, rfl⟩
  | call p args x =>
    obtain ⟨h1, h2, h3⟩ := h
    refine IEnds.call (args := args) (vals := (args.map (slEv s.ρ)).map (fun z : ℕ => (z : ℤ)))
      (T' := Tc p (args.map (slEv s.ρ))) h3 (fun e he => (slEsr (r := s.r) hσ hB e (h1 e he)).1) ?_
      (fun e he => (slEsr (r := s.r) hσ hB e (h1 e he)).2.2) h2 (by simp [Sl.cost]) ?_
    · rw [List.map_map]
      refine List.map_congr_left fun e he => ?_
      simp only [Function.comp]
      exact (slEsr (r := s.r) hσ hB e (h1 e he)).2.1
    · rintro ret μ' r' ⟨rfl, rfl, rfl⟩
      refine ⟨?_, rfl⟩
      simp only [Sl.step, SlSt.σ, State.mk.injEq, and_true]
      exact update_σ_loc s x _

theorem slIEnds (hB : (B : ℤ) ≤ lim.word) : ∀ (l : List Sl) (s : SlSt), slOk O Tc lim P d B l s →
    IEnds lim P d (slStmt l) s.σ s.r (slCost O Tc l s) fun σ' r' =>
      σ' = (slRun O l s).σ ∧ r' = (slRun O l s).r
  | [], s, _ => IEnds.skip ⟨rfl, rfl⟩
  | a :: l, s, ⟨h1, h2⟩ => by
      refine IEnds.seq _ (Sl.iends O Tc hB a s h1) ?_ (by simp [slCost])
      rintro σ' r' ⟨rfl, rfl⟩
      refine (slIEnds hB l (a.step O s) h2).mono (by simp [slCost]) ?_
      exact fun σ' r' h => h

end Lemmas

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JC (`layout`): counting loops over straight-line blocks
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The register a step writes. -/
def Sl.dest : Sl → Option ℕ
  | .set x _ => some x
  | .ld x _ => some x
  | .st _ _ => none
  | .call _ _ x => some x

section Loops

variable {lim : Limits} {P : Program} {d B : ℕ} (O : ℕ → List ℕ → ℕ) (Tc : ℕ → List ℕ → ℕ)

theorem Sl.step_ρ_ne (a : Sl) (s : SlSt) {x : ℕ} (h : a.dest ≠ some x) :
    (a.step O s).ρ x = s.ρ x := by
  cases a <;> simp_all [Sl.dest, Sl.step, Function.update_apply, Ne.symm]

theorem slRun_ρ_ne : ∀ (l : List Sl) (s : SlSt) {x : ℕ}, (∀ a ∈ l, a.dest ≠ some x) →
    (slRun O l s).ρ x = s.ρ x
  | [], s, x, _ => rfl
  | a :: l, s, x, h => by
      rw [slRun, slRun_ρ_ne l _ (fun b hb => h b (by simp [hb])), Sl.step_ρ_ne O a s (h a (by simp))]

/-- The state after `j` rounds of the loop over `body` with counter `i`, before the increment of
round `j` (counter `= j`). -/
def slIter (body : List Sl) (i : ℕ) (s0 : SlSt) : ℕ → SlSt
  | 0 => { s0 with ρ := Function.update s0.ρ i 0 }
  | j+1 =>
    let s1 := slRun O body (slIter body i s0 j)
    { s1 with ρ := Function.update s1.ρ i (j+1) }

theorem slIter_counter (body : List Sl) (i : ℕ) (s0 : SlSt) (hb : ∀ a ∈ body, a.dest ≠ some i) :
    ∀ j, (slIter O body i s0 j).ρ i = j
  | 0 => by simp [slIter]
  | j+1 => by simp [slIter]

theorem slFor_iends (hB : (B : ℤ) ≤ lim.word) (i : ℕ) (hi : Expr) (n : ℕ) (body : List Sl)
    (s0 : SlSt) (hbody : ∀ a ∈ body, a.dest ≠ some i)
    (hhi : ∀ j ≤ n, slRok (slIter O body i s0 j).ρ B hi ∧ slEv (slIter O body i s0 j).ρ hi = n)
    (hok : ∀ j < n, slOk O Tc lim P d B body (slIter O body i s0 j)) (hn : (n : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for i hi (slStmt body)) s0.σ s0.r
      ((∑ j ∈ Finset.range n, (hi.cost+slCost O Tc body (slIter O body i s0 j)+7))+hi.cost+5)
      fun σ' r' => σ' = (slIter O body i s0 n).σ ∧ r' = (slIter O body i s0 n).r := by
  refine IEnds.forVar (fun j σ r => σ = (slIter O body i s0 j).σ ∧ r = (slIter O body i s0 j).r) n
    (fun j => slCost O Tc body (slIter O body i s0 j)) ?_ ?_ ?_ ?_ hn le_rfl
  · refine ⟨?_, rfl⟩
    simp only [slIter, SlSt.σ, State.mk.injEq, and_true]
    exact (update_σ_loc s0 i 0)
  · rintro j σ r hj hc ⟨rfl, rfl⟩
    refine (slIEnds O Tc hB body _ (hok j hj)).mono le_rfl ?_
    rintro σ' r' ⟨rfl, rfl⟩
    have hc' : (slRun O body (slIter O body i s0 j)).ρ i = j := by
      rw [slRun_ρ_ne O body _ hbody]; exact slIter_counter O body i s0 hbody j
    refine ⟨?_, ?_, rfl⟩
    · simpa [SlSt.σ] using congrArg (fun z : ℕ => (z : ℤ)) hc'
    · simp only [slIter, SlSt.σ, State.mk.injEq, and_true]
      exact (update_σ_loc (slRun O body (slIter O body i s0 j)) i (j+1))
  · rintro σ r _ ⟨h1, h2⟩; exact ⟨h1, h2⟩
  · rintro j σ r hj hc ⟨rfl, rfl⟩
    have := slEsr (r := (slIter O body i s0 j).r) (lim := lim) (σ := (slIter O body i s0 j).σ)
      (fun x => rfl) hB hi (hhi j hj).1
    rw [(hhi j hj).2] at this
    exact ⟨this.1, this.2.1, this.2.2⟩

end Loops

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
`balancedPartitions_exists` is **false as stated** at `N = 0`, `F ≥ 2`: the bound
`parts.length ≤ 0^(F-1) = 0` forces an empty family, but the empty query (`m = 0`) still needs a
balanced partition (`balancedPartitions_exists_false`).

The corrected statement adds `0 < N` (`balancedPartitions_exists_of_pos`); equivalently the bound
`max 1 N ^ (F-1)` holds for every `N` (`balancedPartitions_exists_max`).

The family is **explicit and computable**: `balFam F (List.finRange N)` (recursive cyclic-window
splitting). For a part `l` (a duplicate-free list) of length `n`, the window side of start
`s < max 1 n` is `(l.rotate s).take ⌊n⌊F/2⌋/F⌋` and gets units `< ⌊F/2⌋`; the rest gets the
others. The facts are `balFam_length_le`, `balFam_sizes` and `balFam_balanced`.
-/

namespace APSPResearch.Mix

open scoped BigOperators

section Window

variable {α : Type*}

theorem countP_take_rotate (p : α → Bool) (l : List α) (hn : 0 < l.length) (s : ℕ) :
    ∀ w, w ≤ l.length → ((l.rotate s).take w).countP p =
      ∑ j ∈ Finset.range w, if p (l[(s + j) % l.length]'(Nat.mod_lt _ hn)) then 1 else 0 := by
  intro w
  induction w with
  | zero => intro _; simp
  | succ w ih =>
    intro hw
    have hw' : w < (l.rotate s).length := by rw [List.length_rotate]; omega
    rw [List.take_add_one, List.getElem?_eq_getElem hw', Option.toList_some, List.countP_append,
      ih (by omega), Finset.sum_range_succ, List.getElem_rotate]
    simp only [Nat.add_comm w s, List.countP_cons, List.countP_nil, Nat.zero_add]

theorem sum_range_shift (n : ℕ) (H : ℕ → ℕ) (hH : ∀ i, H (i % n) = H i) (j : ℕ) :
    ∑ s ∈ Finset.range n, H (s + j) = ∑ s ∈ Finset.range n, H s := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← ih]
    have h1 := Finset.sum_range_succ (fun s => H (s + j)) n
    have h2 := Finset.sum_range_succ' (fun s => H (s + j)) n
    have h3 : H (n + j) = H (0 + j) := by rw [← hH (n+j), ← hH (0+j)]; simp
    have h4 : ∑ s ∈ Finset.range n, H (s + (j+1)) = ∑ s ∈ Finset.range n, H (s + 1 + j) :=
      Finset.sum_congr rfl fun s _ => by rw [Nat.add_right_comm, Nat.add_assoc]
    omega

theorem ivt_step (c : ℕ → ℕ) (hc : ∀ s, c (s+1) ≤ c s + 1 ∧ c s ≤ c (s+1) + 1) (t i : ℕ) :
    ∀ d, (c i ≤ t ∧ t ≤ c (i+d)) ∨ (t ≤ c i ∧ c (i+d) ≤ t) → ∃ s, i ≤ s ∧ s ≤ i+d ∧ c s = t := by
  intro d
  induction d with
  | zero => intro h; simp only [Nat.add_zero] at h; exact ⟨i, le_rfl, le_rfl, by omega⟩
  | succ d ih =>
    intro h
    have := hc (i+d)
    by_cases h' : (c i ≤ t ∧ t ≤ c (i+d)) ∨ (t ≤ c i ∧ c (i+d) ≤ t)
    · obtain ⟨s, h1, h2, h3⟩ := ih h'
      exact ⟨s, h1, by omega, h3⟩
    · exact ⟨i+(d+1), by omega, le_rfl, by rw [← Nat.add_assoc] at h ⊢; omega⟩

theorem window_arith_lo (n k a F : ℕ) (hF : 0 < F) (hk : k ≤ n) (ht : 1 ≤ k * a / F) :
    n * (k * a / F - 1) < k * (n * a / F) := by
  have e1 := Nat.div_add_mod (n*a) F
  have e2 := Nat.div_add_mod (k*a) F
  have r1 := Nat.mod_lt (n*a) hF
  have r2 := Nat.mod_lt (k*a) hF
  set w := n * a / F
  set t := k * a / F
  set q1 := n*a % F
  set q2 := k*a % F
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp [t] at ht
    · exact h
  have hsub : n * (t - 1) + n = n * t := by
    rw [← Nat.mul_succ]; congr 1; omega
  -- F*(n*t) = n*(k*a) - n*q2 and F*(k*w) = k*(n*a) - k*q1
  have key : F * (n * t) < F * (k * w + n) := by
    have a1 : F * (n * t) + n * q2 = n * (k * a) := by rw [← e2]; ring
    have a2 : F * (k * w) + k * q1 = k * (n * a) := by rw [← e1]; ring
    have a3 : k * q1 < k * F := Nat.mul_lt_mul_of_pos_left r1 hk1
    have a4 : k * F ≤ n * F := Nat.mul_le_mul_right F hk
    nlinarith
  have := Nat.lt_of_mul_lt_mul_left key
  omega

theorem window_arith_hi (n k a F : ℕ) (hF : 0 < F) (hn : 0 < n) :
    k * (n * a / F) < n * (k * a / F + 1) := by
  have e1 := Nat.div_add_mod (n*a) F
  have e2 := Nat.div_add_mod (k*a) F
  have r2 := Nat.mod_lt (k*a) hF
  set w := n * a / F
  set t := k * a / F
  set q1 := n*a % F
  set q2 := k*a % F
  have key : F * (k * w) < F * (n * (t + 1)) := by
    have a1 : F * (n * (t+1)) + n * q2 = n * (k * a) + n * F := by rw [← e2]; ring
    have a2 : F * (k * w) + k * q1 = k * (n * a) := by rw [← e1]; ring
    have a3 : n * q2 < n * F := Nat.mul_lt_mul_of_pos_left r2 hn
    nlinarith
  exact Nat.lt_of_mul_lt_mul_left key

/-- **Discrete intermediate value.** Some cyclic window of length `⌊n a/F⌋` of a list of length
`n` holds exactly `⌊k a/F⌋` of its `k` elements satisfying `p`. -/
theorem window_exists (p : α → Bool) (l : List α) (a F : ℕ) (haF : a ≤ F) (hF : 0 < F) :
    ∃ s < max 1 l.length,
      ((l.rotate s).take (l.length * a / F)).countP p = l.countP p * a / F := by
  rcases Nat.eq_zero_or_pos l.length with hn | hn
  · have : l = [] := List.length_eq_zero_iff.mp hn
    subst this; exact ⟨0, by simp, by simp⟩
  set n := l.length with hn_def
  set w := n * a / F with hw_def
  set k := l.countP p with hk_def
  set t := k * a / F with ht_def
  have hwn : w ≤ n := Nat.div_le_of_le_mul (by rw [Nat.mul_comm n a]; exact Nat.mul_le_mul_right n haF)
  have hkn : k ≤ n := List.countP_le_length
  let G : ℕ → ℕ := fun i => if p (l[i % n]'(Nat.mod_lt _ hn)) then 1 else 0
  have hGper : ∀ i, G (i % n) = G i := by intro i; simp only [G, Nat.mod_mod]
  have hG1 : ∀ i, G i ≤ 1 := by intro i; simp only [G]; split_ifs <;> omega
  let c : ℕ → ℕ := fun s => ((l.rotate s).take w).countP p
  have hc : ∀ s, c s = ∑ j ∈ Finset.range w, G (s + j) := fun s =>
    countP_take_rotate p l hn s w hwn
  have hk : k = ∑ i ∈ Finset.range n, G i := by
    have := countP_take_rotate p l hn 0 n le_rfl
    simp only [List.rotate_zero, Nat.zero_add] at this
    rw [hk_def, ← this, hn_def, List.take_length]
  have hsum : ∑ s ∈ Finset.range n, c s = w * k := by
    simp only [hc]
    rw [Finset.sum_comm]
    have : ∀ j ∈ Finset.range w, ∑ s ∈ Finset.range n, G (s + j) = k := fun j _ => by
      rw [sum_range_shift n G hGper j, hk]
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hstep : ∀ s, c (s+1) ≤ c s + 1 ∧ c s ≤ c (s+1) + 1 := by
    intro s
    have h1 := Finset.sum_range_succ (fun j => G (s + j)) w
    have h2 := Finset.sum_range_succ' (fun j => G (s + j)) w
    have h3 : c (s+1) = ∑ j ∈ Finset.range w, G (s + (j+1)) := by
      rw [hc]; exact Finset.sum_congr rfl fun j _ => by rw [Nat.add_assoc, Nat.add_comm 1 j]
    have h4 := hc s
    have := hG1 s
    have := hG1 (s + w)
    simp only [Nat.add_zero] at h1 h2
    omega
  -- some window has at least `t`
  have hhi : ∃ i < n, t ≤ c i := by
    by_contra hcon
    push Not at hcon
    rcases Nat.eq_zero_or_pos t with ht0 | ht0
    · obtain := hcon 0 hn; omega
    have hle : ∑ s ∈ Finset.range n, c s ≤ ∑ _s ∈ Finset.range n, (t - 1) :=
      Finset.sum_le_sum fun s hs => by have := hcon s (Finset.mem_range.mp hs); omega
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul, hsum] at hle
    have := window_arith_lo n k a F hF hkn ht0
    rw [← hw_def, ← ht_def] at this
    rw [Nat.mul_comm w k] at hle
    omega
  have hlo : ∃ j < n, c j ≤ t := by
    by_contra hcon
    push Not at hcon
    have hle : ∑ _s ∈ Finset.range n, (t + 1) ≤ ∑ s ∈ Finset.range n, c s :=
      Finset.sum_le_sum fun s hs => hcon s (Finset.mem_range.mp hs)
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul, hsum] at hle
    have := window_arith_hi n k a F hF hn
    rw [← hw_def, ← ht_def] at this
    rw [Nat.mul_comm w k] at hle
    omega
  obtain ⟨i, hi, hci⟩ := hhi
  obtain ⟨j, hj, hcj⟩ := hlo
  have hmax : max 1 n = n := by omega
  rcases le_total i j with hij | hij
  · obtain ⟨s, h1, h2, h3⟩ := ivt_step c hstep t i (j - i)
      (Or.inr ⟨hci, by rw [Nat.add_sub_cancel' hij]; exact hcj⟩)
    exact ⟨s, by omega, h3⟩
  · obtain ⟨s, h1, h2, h3⟩ := ivt_step c hstep t j (i - j)
      (Or.inl ⟨hcj, by rw [Nat.add_sub_cancel' hij]; exact hci⟩)
    exact ⟨s, by omega, h3⟩

end Window

section Family

variable {α : Type*} [DecidableEq α]

/-- Join two partitions: the window `W` gets units `< F/2` (from `τ1`), the rest gets units
`≥ F/2` (from `τ2`). -/
def joinPart {F : ℕ} (W : List α) (τ1 : α → Fin (F/2)) (τ2 : α → Fin (F - F/2)) : α → Fin F :=
  fun x => if x ∈ W then ⟨(τ1 x).val, by have := (τ1 x).isLt; omega⟩
    else ⟨F/2 + (τ2 x).val, by have := (τ2 x).isLt; omega⟩

/-- **The explicit partition family** of a part `l` into `F` units: recursive cyclic-window
splitting. Computable. -/
def balFam (F : ℕ) (l : List α) : List (α → Fin F) :=
  if h1 : F ≤ 1 then
    if h0 : F = 0 then [] else [fun _ => ⟨0, by omega⟩]
  else
    (List.range (max 1 l.length)).flatMap fun s =>
      (balFam (F/2) ((l.rotate s).take (l.length*(F/2)/F))).flatMap fun τ1 =>
        (balFam (F - F/2) ((l.rotate s).drop (l.length*(F/2)/F))).map fun τ2 =>
          joinPart ((l.rotate s).take (l.length*(F/2)/F)) τ1 τ2
termination_by F
decreasing_by all_goals omega

theorem balFam_one (l : List α) : balFam 1 l = [fun _ => ⟨0, by omega⟩] := by
  rw [balFam]; simp

theorem balFam_ge_two {F : ℕ} (hF : 2 ≤ F) (l : List α) : balFam F l =
    (List.range (max 1 l.length)).flatMap fun s =>
      (balFam (F/2) ((l.rotate s).take (l.length*(F/2)/F))).flatMap fun τ1 =>
        (balFam (F - F/2) ((l.rotate s).drop (l.length*(F/2)/F))).map fun τ2 =>
          joinPart ((l.rotate s).take (l.length*(F/2)/F)) τ1 τ2 := by
  rw [balFam, dif_neg (by omega)]

theorem propShare_one (m f : ℕ) : propShare m 1 f = m := by
  rw [propShare]; simp

theorem propShare_ge_two {F : ℕ} (hF : 2 ≤ F) (m f : ℕ) : propShare m F f =
    if f < F/2 then propShare (m*(F/2)/F) (F/2) f
    else propShare (m-m*(F/2)/F) (F-F/2) (f-F/2) := by
  rw [propShare, dif_neg (by omega)]

theorem countP_joinPart {F : ℕ} (hF : 2 ≤ F) (l : List α) (hl : l.Nodup) (s w : ℕ)
    (p : α → Bool) (τ1 : α → Fin (F/2)) (τ2 : α → Fin (F - F/2)) (f : Fin F) :
    l.countP (fun x => p x && decide (joinPart ((l.rotate s).take w) τ1 τ2 x = f)) =
      if h : f.val < F/2 then
        ((l.rotate s).take w).countP (fun x => p x && decide (τ1 x = ⟨f.val, h⟩))
      else ((l.rotate s).drop w).countP
        (fun x => p x && decide (τ2 x = ⟨f.val - F/2, by have := f.isLt; omega⟩)) := by
  have hnd : ((l.rotate s).take w ++ (l.rotate s).drop w).Nodup := by
    rw [List.take_append_drop]; exact (List.rotate_perm l s).nodup_iff.mpr hl
  have hdisj : ∀ x ∈ (l.rotate s).drop w, x ∉ (l.rotate s).take w := by
    intro x hx hx'
    exact List.disjoint_of_nodup_append hnd hx' hx
  rw [← (List.rotate_perm l s).countP_eq, ← List.take_append_drop w (l.rotate s),
    List.countP_append]
  simp only [List.take_append_drop]
  split_ifs with h
  · have hz : ∀ x ∈ (l.rotate s).drop w,
        ¬ (p x && decide (joinPart ((l.rotate s).take w) τ1 τ2 x = f)) = true := by
      intro x hx
      simp only [joinPart, if_neg (hdisj x hx), Bool.and_eq_true, decide_eq_true_eq,
        Fin.ext_iff, not_and]
      intro _; omega
    rw [List.countP_eq_zero.mpr hz, Nat.add_zero]
    apply List.countP_congr
    intro x hx
    simp only [joinPart, if_pos hx, Bool.and_eq_true, decide_eq_true_eq, Fin.ext_iff]
  · have hz : ∀ x ∈ (l.rotate s).take w,
        ¬ (p x && decide (joinPart ((l.rotate s).take w) τ1 τ2 x = f)) = true := by
      intro x hx
      simp only [joinPart, if_pos hx, Bool.and_eq_true, decide_eq_true_eq, Fin.ext_iff, not_and]
      intro _; have := (τ1 x).isLt; omega
    rw [List.countP_eq_zero.mpr hz, Nat.zero_add]
    apply List.countP_congr
    intro x hx
    simp only [joinPart, if_neg (hdisj x hx), Bool.and_eq_true, decide_eq_true_eq, Fin.ext_iff]
    exact and_congr_right fun _ => by omega

theorem mem_balFam {F : ℕ} (hF : 2 ≤ F) (l : List α) {s : ℕ} (hs : s < max 1 l.length)
    {τ1 τ2} (h1 : τ1 ∈ balFam (F/2) ((l.rotate s).take (l.length*(F/2)/F)))
    (h2 : τ2 ∈ balFam (F - F/2) ((l.rotate s).drop (l.length*(F/2)/F))) :
    joinPart ((l.rotate s).take (l.length*(F/2)/F)) τ1 τ2 ∈ balFam F l := by
  rw [balFam_ge_two hF, List.mem_flatMap]
  exact ⟨s, List.mem_range.mpr hs, List.mem_flatMap.mpr ⟨τ1, h1, List.mem_map.mpr ⟨τ2, h2, rfl⟩⟩⟩

theorem mem_balFam_iff {F : ℕ} (hF : 2 ≤ F) (l : List α) (τ : α → Fin F) :
    τ ∈ balFam F l ↔ ∃ s < max 1 l.length, ∃ τ1 ∈ balFam (F/2) ((l.rotate s).take (l.length*(F/2)/F)),
      ∃ τ2 ∈ balFam (F - F/2) ((l.rotate s).drop (l.length*(F/2)/F)),
        joinPart ((l.rotate s).take (l.length*(F/2)/F)) τ1 τ2 = τ := by
  rw [balFam_ge_two hF]
  simp only [List.mem_flatMap, List.mem_range, List.mem_map]

omit [DecidableEq α] in
theorem take_rotate_length (l : List α) (s : ℕ) {F : ℕ} (hF : 0 < F) :
    ((l.rotate s).take (l.length*(F/2)/F)).length = l.length*(F/2)/F := by
  rw [List.length_take, List.length_rotate]
  apply min_eq_left
  exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (Nat.div_le_self _ _))

omit [DecidableEq α] in
theorem drop_rotate_length (l : List α) (s w : ℕ) :
    ((l.rotate s).drop w).length = l.length - w := by
  rw [List.length_drop, List.length_rotate]

/-- Unit sizes of every member of the family. -/
theorem balFam_sizes (F : ℕ) (hF : 0 < F) : ∀ (l : List α), l.Nodup → ∀ τ ∈ balFam F l,
    ∀ f : Fin F, l.countP (fun x => decide (τ x = f)) = propShare l.length F f.val := by
  induction F using Nat.strong_induction_on with
  | _ F ih =>
  intro l hl τ hτ f
  rcases Nat.lt_or_ge F 2 with hF2 | hF2
  · obtain rfl : F = 1 := by omega
    rw [balFam_one, List.mem_singleton] at hτ
    subst hτ
    rw [propShare_one, ← show l.countP (fun _ => true) = l.length from congrFun List.countP_true l]
    apply List.countP_congr; intro x _; simp [Fin.ext_iff]
  obtain ⟨s, hs, τ1, h1, τ2, h2, rfl⟩ := (mem_balFam_iff hF2 l τ).mp hτ
  have e := countP_joinPart hF2 l hl s (l.length*(F/2)/F) (fun _ => true) τ1 τ2 f
  simp only [Bool.true_and] at e
  rw [e, propShare_ge_two hF2]
  have hr := (List.rotate_perm l s).nodup_iff.mpr hl
  split_ifs with h
  · rw [ih (F/2) (by omega) (by omega) _ (hr.sublist (List.take_sublist _ _)) τ1 h1,
      take_rotate_length l s (by omega)]
  · rw [ih (F - F/2) (by omega) (by omega) _ (hr.sublist (List.drop_sublist _ _)) τ2 h2,
      drop_rotate_length]

/-- Every query is exactly balanced in some member of the family. -/
theorem balFam_balanced (F : ℕ) (hF : 0 < F) : ∀ (l : List α), l.Nodup → ∀ p : α → Bool,
    ∃ τ ∈ balFam F l, ∀ f : Fin F,
      l.countP (fun x => p x && decide (τ x = f)) = propShare (l.countP p) F f.val := by
  induction F using Nat.strong_induction_on with
  | _ F ih =>
  intro l hl p
  rcases Nat.lt_or_ge F 2 with hF2 | hF2
  · obtain rfl : F = 1 := by omega
    refine ⟨_, by rw [balFam_one]; exact List.mem_singleton_self _, fun f => ?_⟩
    rw [propShare_one]
    apply List.countP_congr; intro x _; simp [Fin.ext_iff]
  obtain ⟨s, hs, hwin⟩ := window_exists p l (F/2) F (Nat.div_le_self _ _) (by omega)
  have hr := (List.rotate_perm l s).nodup_iff.mpr hl
  obtain ⟨τ1, h1, hb1⟩ := ih (F/2) (by omega) (by omega) _
    (hr.sublist (List.take_sublist (l.length*(F/2)/F) _)) p
  obtain ⟨τ2, h2, hb2⟩ := ih (F - F/2) (by omega) (by omega) _
    (hr.sublist (List.drop_sublist (l.length*(F/2)/F) _)) p
  refine ⟨_, mem_balFam hF2 l hs h1 h2, fun f => ?_⟩
  rw [countP_joinPart hF2 l hl, propShare_ge_two hF2]
  have hsplit : l.countP p = ((l.rotate s).take (l.length*(F/2)/F)).countP p +
      ((l.rotate s).drop (l.length*(F/2)/F)).countP p := by
    rw [← List.countP_append, List.take_append_drop, (List.rotate_perm l s).countP_eq]
  split_ifs with h
  · rw [hb1, hwin]
  · rw [hb2]; congr 1; omega

/-- Size of the family. -/
theorem balFam_length_le (F : ℕ) (hF : 0 < F) : ∀ (l : List α),
    (balFam F l).length ≤ max 1 l.length ^ (F-1) := by
  induction F using Nat.strong_induction_on with
  | _ F ih =>
  intro l
  rcases Nat.lt_or_ge F 2 with hF2 | hF2
  · obtain rfl : F = 1 := by omega
    simp [balFam_one]
  set M := max 1 l.length
  have hM : 1 ≤ M := le_max_left _ _
  have hbound : ∀ s ∈ List.range M,
      ((balFam (F/2) ((l.rotate s).take (l.length*(F/2)/F))).flatMap fun τ1 =>
        (balFam (F - F/2) ((l.rotate s).drop (l.length*(F/2)/F))).map fun τ2 =>
          joinPart ((l.rotate s).take (l.length*(F/2)/F)) τ1 τ2).length ≤
        M ^ (F/2 - 1) * M ^ (F - F/2 - 1) := by
    intro s _
    rw [List.length_flatMap]
    simp only [List.length_map, List.map_const', List.sum_replicate, smul_eq_mul]
    apply Nat.mul_le_mul
    · refine (ih (F/2) (by omega) (by omega) _).trans (Nat.pow_le_pow_left ?_ _)
      rw [take_rotate_length l s (by omega)]
      exact max_le_max le_rfl
        (Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (Nat.div_le_self _ _)))
    · refine (ih (F - F/2) (by omega) (by omega) _).trans (Nat.pow_le_pow_left ?_ _)
      rw [drop_rotate_length]
      exact max_le_max le_rfl (Nat.sub_le _ _)
  rw [balFam_ge_two hF2, List.length_flatMap]
  have := List.sum_le_card_nsmul _ (M ^ (F/2 - 1) * M ^ (F - F/2 - 1)) (by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
    exact hbound s hs)
  rw [List.length_map, List.length_range, smul_eq_mul] at this
  refine this.trans (le_of_eq ?_)
  rw [← pow_add, ← pow_succ']
  congr 1; omega

end Family

section Stub

theorem card_filter_univ_eq_countP {N : ℕ} (P : Fin N → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card = (List.finRange N).countP (fun x => decide (P x)) := by
  rw [List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange N).filter _)]
  congr 1; ext x; simp

/-- **The explicit family on `N` sites** has the three properties, for every `N`. -/
theorem balFam_finRange_spec (N F : ℕ) (hF : 0 < F) :
    ((balFam F (List.finRange N)).length : ℝ) ≤ (max 1 N : ℝ)^(F-1) ∧
      (∀ τ ∈ balFam F (List.finRange N), ∀ f : Fin F,
        (Finset.univ.filter fun i => τ i = f).card = propShare N F f.val) ∧
      ∀ Q : Finset (Fin N), ∃ τ ∈ balFam F (List.finRange N), ∀ f : Fin F,
        (Q.filter fun i => τ i = f).card = propShare Q.card F f.val := by
  refine ⟨?_, fun τ hτ f => ?_, fun Q => ?_⟩
  · have h := balFam_length_le F hF (List.finRange N)
    rw [List.length_finRange] at h
    have : ((max 1 N : ℕ) : ℝ) = max 1 (N : ℝ) := by push_cast; rfl
    rw [← this]; exact_mod_cast h
  · rw [card_filter_univ_eq_countP, balFam_sizes F hF _ (List.nodup_finRange N) τ hτ f,
      List.length_finRange]
  · obtain ⟨τ, hτ, hb⟩ := balFam_balanced F hF (List.finRange N) (List.nodup_finRange N)
      (fun x => decide (x ∈ Q))
    refine ⟨τ, hτ, fun f => ?_⟩
    have e1 : Q.filter (fun i => τ i = f) = Finset.univ.filter (fun i => i ∈ Q ∧ τ i = f) := by
      ext; simp
    have e2 : Q = Finset.univ.filter (fun i => i ∈ Q) := by ext; simp
    rw [e1, card_filter_univ_eq_countP, e2, card_filter_univ_eq_countP, ← hb f]
    apply List.countP_congr; intro x _; simp




end Stub

end APSPResearch.Mix


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch.Frontier
open APSPResearch.Mix
open scoped BigOperators

/-- `propShare` is within `F-1` of `m/F`, scaled by `F` (any `f`). -/
theorem umfix_propShare_dev : ∀ (F m f : ℕ), 1 ≤ F →
    |(F : ℤ)*(propShare m F f : ℤ)-(m : ℤ)| ≤ (F : ℤ)-1 := by
  intro F
  induction F using Nat.strong_induction_on with
  | _ F ih =>
  intro m f hF
  rcases Nat.lt_or_ge F 2 with h1 | h2
  · have hF1 : F = 1 := by omega
    subst hF1; rw [propShare_one]; simp
  · rw [propShare_ge_two h2]
    set a := F/2 with ha
    have ha1 : 1 ≤ a := by omega
    have hb1 : 1 ≤ F-a := by omega
    have hdiv := Nat.div_add_mod (m*a) F
    have hmod := Nat.mod_lt (m*a) (show 0 < F by omega)
    set q := m*a/F with hq
    set r := m*a % F with hr
    have hqm : q ≤ m := by
      have : m*a ≤ m*F := Nat.mul_le_mul_left _ (by omega)
      exact Nat.div_le_of_le_mul (by linarith)
    split_ifs with hf
    · have h := ih a (by omega) q f ha1
      rw [abs_le] at h ⊢
      obtain ⟨h3, h4⟩ := h
      -- F p - m with a p - q ∈ [-(a-1), a-1], F q = m a - r
      set p := (propShare q a f : ℤ)
      have e : (F : ℤ)*q = (m : ℤ)*a-r := by
        have := congrArg (Nat.cast : ℕ → ℤ) hdiv
        push_cast at this; linarith
      have hFa : (F : ℤ) ≤ 2*a+1 := by omega
      have hFa' : 2*(a : ℤ) ≤ F := by omega
      have hr0 : (0 : ℤ) ≤ r := by positivity
      have hrF : (r : ℤ) ≤ F-1 := by omega
      -- a*(F p - m) = F (a p - q) + (F q - m a) = F(a p - q) - r
      have key : (a : ℤ)*((F : ℤ)*p-m) = (F : ℤ)*((a : ℤ)*p-q)-r := by linear_combination e
      constructor
      · -- a(Fp - m) ≥ -F(a-1) - (F-1) > -a F  ⇒ Fp - m > -F
        by_contra hc
        push Not at hc
        have : (F : ℤ)*p-m ≤ -(F : ℤ) := by omega
        have h5 : (a : ℤ)*((F : ℤ)*p-m) ≤ (a : ℤ)*(-(F : ℤ)) :=
          mul_le_mul_of_nonneg_left this (by positivity)
        have h6 : (F : ℤ)*(-((a : ℤ)-1)) ≤ (F : ℤ)*((a : ℤ)*p-q) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
        nlinarith
      · have h6 : (F : ℤ)*((a : ℤ)*p-q) ≤ (F : ℤ)*((a : ℤ)-1) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
        by_contra hc
        push Not at hc
        have : (F : ℤ) ≤ (F : ℤ)*p-m := by omega
        have h5 : (a : ℤ)*(F : ℤ) ≤ (a : ℤ)*((F : ℤ)*p-m) :=
          mul_le_mul_of_nonneg_left this (by positivity)
        nlinarith
    · set b := F-a with hb
      have h := ih b (by omega) (m-q) (f-a) hb1
      rw [abs_le] at h ⊢
      obtain ⟨h3, h4⟩ := h
      set p := (propShare (m-q) b (f-a) : ℤ)
      have hmq : ((m-q : ℕ) : ℤ) = (m : ℤ)-q := by push_cast [Nat.cast_sub hqm]; ring
      rw [hmq] at h3 h4
      have e : (F : ℤ)*q = (m : ℤ)*a-r := by
        have := congrArg (Nat.cast : ℕ → ℤ) hdiv
        push_cast at this; linarith
      have hab : (a : ℤ)+b = F := by omega
      have hr0 : (0 : ℤ) ≤ r := by positivity
      have hrF : (r : ℤ) ≤ F-1 := by omega
      -- b (F p - m) = F (b p - (m-q)) + (F (m - q) - m b) = F(b p - (m-q)) + r
      have key : (b : ℤ)*((F : ℤ)*p-m) = (F : ℤ)*((b : ℤ)*p-((m : ℤ)-q))+r := by
        linear_combination (-1 : ℤ)*e - (m : ℤ)*hab
      constructor
      · have h6 : (F : ℤ)*(-((b : ℤ)-1)) ≤ (F : ℤ)*((b : ℤ)*p-((m : ℤ)-q)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
        by_contra hc
        push Not at hc
        have : (F : ℤ)*p-m ≤ -(F : ℤ) := by omega
        have h5 : (b : ℤ)*((F : ℤ)*p-m) ≤ (b : ℤ)*(-(F : ℤ)) :=
          mul_le_mul_of_nonneg_left this (by positivity)
        nlinarith
      · have h6 : (F : ℤ)*((b : ℤ)*p-((m : ℤ)-q)) ≤ (F : ℤ)*((b : ℤ)-1) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
        by_contra hc
        push Not at hc
        have : (F : ℤ) ≤ (F : ℤ)*p-m := by omega
        have h5 : (b : ℤ)*(F : ℤ) ≤ (b : ℤ)*((F : ℤ)*p-m) :=
          mul_le_mul_of_nonneg_left this (by positivity)
        nlinarith

/-- Real form: `|p - m/F| ≤ 1 - 1/F`. -/
theorem umfix_propShare_dev_real (F m f : ℕ) (hF : 1 ≤ F) :
    |(propShare m F f : ℝ)-(m : ℝ)/F| ≤ 1-1/(F : ℝ) := by
  have h := umfix_propShare_dev F m f hF
  have hFr : (0 : ℝ) < F := by exact_mod_cast hF
  have h' : |(F : ℝ)*(propShare m F f : ℝ)-(m : ℝ)| ≤ (F : ℝ)-1 := by
    have := (Int.cast_le (R := ℝ)).2 h
    push_cast at this
    simpa using this
  have e : (propShare m F f : ℝ)-(m : ℝ)/F = ((F : ℝ)*(propShare m F f : ℝ)-(m : ℝ))/F := by
    field_simp
  rw [e, abs_div, abs_of_pos hFr, div_le_iff₀ hFr]
  have : (1-1/(F : ℝ))*F = F-1 := by field_simp
  rw [this]; exact h'

/-- The new site clause holds for the geometry: `S = 2⌈c·mid⌉`, `n_f = propShare S F f`,
`mass = 2·mid`: `|n_f - c·mass/F| ≤ 2` (in fact `< 1+1/F`). -/
theorem umfix_sites_clause (c : ℝ) (hc : 0 ≤ c) (mid F f : ℕ) (hF : 1 ≤ F) :
    |((propShare (2*⌈c*(mid : ℝ)⌉₊) F f : ℕ) : ℝ)-c*((2*mid : ℕ) : ℝ)/F| ≤ 2 := by
  set S := 2*⌈c*(mid : ℝ)⌉₊ with hS
  have hFr : (0 : ℝ) < F := by exact_mod_cast hF
  have hFr1 : (1 : ℝ) ≤ F := by exact_mod_cast hF
  have h1 := umfix_propShare_dev_real F S f hF
  have hcm : 0 ≤ c*(mid : ℝ) := mul_nonneg hc (Nat.cast_nonneg _)
  have hc1 : c*(mid : ℝ) ≤ ⌈c*(mid : ℝ)⌉₊ := Nat.le_ceil _
  have hc2 : (⌈c*(mid : ℝ)⌉₊ : ℝ) < c*(mid : ℝ)+1 := Nat.ceil_lt_add_one hcm
  have hSr : (S : ℝ) = 2*(⌈c*(mid : ℝ)⌉₊ : ℝ) := by rw [hS]; push_cast; ring
  have hd : |(S : ℝ)/F-c*((2*mid : ℕ) : ℝ)/F| ≤ 2/F := by
    rw [show (S : ℝ)/F-c*((2*mid : ℕ) : ℝ)/F = ((S : ℝ)-c*((2*mid : ℕ) : ℝ))/F by ring,
      abs_div, abs_of_pos hFr]
    refine div_le_div_of_nonneg_right ?_ hFr.le
    rw [abs_le]; push_cast; constructor <;> nlinarith
  have h2F : 2/(F : ℝ) ≤ 1+1/F := by
    rw [div_le_iff₀ hFr, add_mul, div_mul_cancel₀ _ hFr.ne']; nlinarith
  calc _ ≤ |(propShare S F f : ℝ)-(S : ℝ)/F|+|(S : ℝ)/F-c*((2*mid : ℕ) : ℝ)/F| := abs_sub_le _ _ _
    _ ≤ (1-1/(F : ℝ))+(1+1/F) := add_le_add h1 (hd.trans h2F)
    _ = 2 := by ring

/-- Consumer side: from the new clause and the spread clause, `|n_f - c·h_f| ≤ c+2`. -/
theorem umfix_unit_dev {F : ℕ} (fam : Mix.UnitFam F) (c : ℝ) (hc : 0 ≤ c)
    (hn : ∀ f, |((fam.U f).n : ℝ)-c*(fam.mass : ℝ)/F| ≤ 2)
    (hh : ∀ f f', (fam.U f).h ≤ (fam.U f').h+1) (f : Fin F) :
    |((fam.U f).n : ℝ)-c*(fam.U f).h| ≤ c+2 := by
  have hF : (0 : ℝ) < F := by exact_mod_cast Nat.zero_lt_of_lt f.isLt
  have hm : (fam.mass : ℝ) = ∑ f', ((fam.U f').h : ℝ) := by
    unfold Mix.UnitFam.mass; push_cast; rfl
  have hdev : |((fam.U f).h : ℝ)-(fam.mass : ℝ)/F| ≤ 1 := by
    have hlo : (fam.mass : ℝ) ≤ F*(((fam.U f).h : ℝ)+1) := by
      rw [hm]
      calc ∑ f', ((fam.U f').h : ℝ) ≤ ∑ _f' : Fin F, (((fam.U f).h : ℝ)+1) :=
            Finset.sum_le_sum fun f' _ => by exact_mod_cast hh f' f
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hhi : F*(((fam.U f).h : ℝ)-1) ≤ (fam.mass : ℝ) := by
      rw [hm]
      calc F*(((fam.U f).h : ℝ)-1) = ∑ _f' : Fin F, (((fam.U f).h : ℝ)-1) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun f' _ => by
            have := hh f f'
            have : ((fam.U f).h : ℝ) ≤ (fam.U f').h+1 := by exact_mod_cast this
            linarith
    have a1 : (fam.mass : ℝ)/F ≤ (fam.U f).h+1 := by rw [div_le_iff₀ hF]; linarith
    have a2 : ((fam.U f).h : ℝ)-1 ≤ (fam.mass : ℝ)/F := by rw [le_div_iff₀ hF]; linarith
    rw [abs_le]; constructor <;> linarith
  have h1 := hn f
  calc |((fam.U f).n : ℝ)-c*(fam.U f).h|
      ≤ |((fam.U f).n : ℝ)-c*(fam.mass : ℝ)/F|+|c*(fam.mass : ℝ)/F-c*(fam.U f).h| := abs_sub_le _ _ _
    _ ≤ 2+c*1 := by
        refine add_le_add h1 ?_
        rw [show c*(fam.mass : ℝ)/F-c*(fam.U f).h = -(c*(((fam.U f).h : ℝ)-(fam.mass : ℝ)/F)) by ring,
          abs_neg, abs_mul, abs_of_nonneg hc]
        exact mul_le_mul_of_nonneg_left hdev hc
    _ = c+2 := by ring

/-- Consumer side (Q3 cost lemmas): the old upper bound `n ≤ |c|+2+2m|c|/F` follows from the new
clause and `mass = 2m`, so `h2Q3_cat_le`, `h2Q3_margW_le`, `h2Q3S_n_real` keep their statements. -/
theorem umfix_n_upper (n c mass m F : ℝ) (hF : 0 < F) (hm : 0 ≤ m) (hmass : mass = 2*m)
    (hN : |n-c*mass/F| ≤ 2) : n ≤ |c|+2+2*m*(|c|/F) := by
  have h3 := (abs_le.mp hN).2
  rw [hmass] at h3
  have h4 : c*(2*m)/F ≤ 2*m*(|c|/F) := by
    rw [show c*(2*m)/F = 2*m*(c/F) by ring]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (le_abs_self c) hF.le) (by positivity)
  have := abs_nonneg c
  linarith

end APSPResearch.Frontier

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Proof of `h2Mix_policy`

The nearby-assignment lemma `PriceTreeReplay.checkDecoded_nearby_assignment` is applied with
dimension `ℓ+1` (`ℓ = C.g.sizes.length`). Coordinate `0` is the unit coordinate, and
coordinate `j+1` holds the per-unit shell fraction `c f j / h_f`. The domain is the box
`[-1,1]^{ℓ+1}`, and the ideal profile is the `cappedProfiles_repair` of the mean. The mean is
within `(3ℓ+2)/h` of the ideal (`mixPolicy_mass_est` and the floor bounds of
`UnitMatches`). The policy of a class is the assignment it returns, decoded to menu actions.
`F` is the `F` of the lemma.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open scoped BigOperators

noncomputable section

/-- Averaging estimate: near-equal unit sizes and the anchor count put the mean resolved mass
near `v`. -/
theorem mixPolicy_mass_est {F : ℕ} (hF : 0 < F) (h a : Fin F → ℝ) (N0 ℓ v : ℝ) (hN0 : 0 < N0)
    (hℓ : 0 ≤ ℓ) (hh : ∀ f, N0 ≤ h f) (hspread : ∀ f f', h f ≤ h f' + 1)
    (ha0 : ∀ f, 0 ≤ a f) (haℓ : ∀ f, a f ≤ ℓ * h f)
    (hmass : |(∑ f, a f) - v * ∑ f, h f| ≤ 2) :
    |v - (∑ f, a f / h f)/F| ≤ (ℓ+2)/N0 := by
  have hFr : (0:ℝ) < F := by exact_mod_cast hF
  have hF1 : (1:ℝ) ≤ F := by exact_mod_cast hF
  have hhpos : ∀ f, 0 < h f := fun f => hN0.trans_le (hh f)
  set S := ∑ f, h f with hSdef
  set A := ∑ f, a f with hAdef
  have hS : (F:ℝ)*N0 ≤ S := by
    have := Finset.sum_le_sum (s := Finset.univ) (fun f _ => hh f)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    exact this
  have hSN : N0 ≤ S := le_trans (by nlinarith) hS
  have hSpos : 0 < S := hN0.trans_le hSN
  set m := S/F with hm
  have hmN : N0 ≤ m := by rw [hm, le_div_iff₀ hFr]; linarith [hS]
  have hmpos : 0 < m := hN0.trans_le hmN
  have hdev : ∀ f, |m - h f| ≤ 1 := by
    intro f
    have hup : S ≤ ∑ _f' : Fin F, (h f + 1) := Finset.sum_le_sum (fun f' _ => hspread f' f)
    have hlo : ∑ _f' : Fin F, (h f - 1) ≤ S :=
      Finset.sum_le_sum (fun f' _ => by linarith [hspread f f'])
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hup hlo
    rw [abs_le]
    constructor
    · rw [hm, le_sub_iff_add_le, le_div_iff₀ hFr]; linarith
    · rw [hm, sub_le_iff_le_add, div_le_iff₀ hFr]; linarith
  have hterm : ∀ f, |a f / h f - a f / m| ≤ ℓ/N0 := by
    intro f
    have e : a f / h f - a f / m = (a f / h f) * ((m - h f)/m) := by
      have := (hhpos f).ne'
      have := hmpos.ne'
      field_simp
    rw [e, abs_mul, abs_of_nonneg (div_nonneg (ha0 f) (hhpos f).le), abs_div, abs_of_pos hmpos]
    have h1 : a f / h f ≤ ℓ := by rw [div_le_iff₀ (hhpos f)]; exact haℓ f
    have h2 : |m - h f| / m ≤ 1/N0 := by
      rw [div_le_div_iff₀ hmpos hN0]
      nlinarith [hdev f, abs_nonneg (m - h f)]
    calc a f / h f * (|m - h f| / m) ≤ ℓ * (1/N0) :=
          mul_le_mul h1 h2 (div_nonneg (abs_nonneg _) hmpos.le) hℓ
      _ = ℓ/N0 := by ring
  have hA : A / S = (∑ f, a f / m)/F := by
    rw [← Finset.sum_div, hm, ← hAdef]
    field_simp
  have havg : |(∑ f, a f / h f)/F - A/S| ≤ ℓ/N0 := by
    rw [hA, ← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hFr, div_le_iff₀ hFr]
    calc |∑ f, (a f / h f - a f / m)| ≤ ∑ f, |a f / h f - a f / m| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _f : Fin F, ℓ/N0 := Finset.sum_le_sum fun f _ => hterm f
      _ = ℓ/N0 * F := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hvA : |v - A/S| ≤ 2/N0 := by
    have e : v - A/S = (v*S - A)/S := by field_simp
    rw [e, abs_div, abs_of_pos hSpos, abs_sub_comm, div_le_div_iff₀ hSpos hN0]
    nlinarith [hmass, abs_nonneg (A - v*S)]
  have htri := abs_sub_le v (A/S) ((∑ f, a f / h f)/F)
  rw [abs_sub_comm (A/S)] at htri
  calc _ ≤ _ := htri
    _ ≤ 2/N0 + ℓ/N0 := add_le_add hvA havg
    _ = (ℓ+2)/N0 := by ring

/-- A shell never exceeds the private set. -/
theorem mixPolicy_shellSize_le (U : Mix.UnitSpec) (d : Fin (U.L+1)) : U.shellSize d ≤ U.h := by
  unfold Mix.UnitSpec.shellSize
  split_ifs with hd
  · exact (Nat.sub_le _ _).trans ((U.hmono (by omega : d.val+1 ≤ U.L)).trans U.hsize)
  · exact Nat.sub_le _ _

/-- Floor bound of a shell of a matching unit: `shellSize ≤ s_j·h + 1`. -/
theorem mixPolicy_shellSize_cap (C : MixCert) {F : ℕ} (fam : Mix.UnitFam F) (anchor : ℕ)
    (hM : UnitMatches C fam anchor) (f : Fin F) (j : Fin C.g.sizes.length) :
    ((fam.U f).shellSize (fam.sh f (Fin.cast hM.1.symm j)) : ℝ) ≤
      (C.g.sizes.get j : ℝ) * (fam.U f).h + 1 := by
  obtain ⟨hL, hsz, -, -, -⟩ := hM
  have hUL : (fam.U f).L = fam.L := fam.hL f
  let P : ℕ → ℝ := fun t => (((C.g.sizes.take t).sum : ℚ) : ℝ)
  have hP0 : ∀ t, 0 ≤ P t := by
    intro t
    have : (0:ℚ) ≤ (C.g.sizes.take t).sum := List.sum_nonneg (fun x hx => by
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp (List.mem_of_mem_take hx)
      exact C.nonneg i)
    show (0:ℝ) ≤ (((C.g.sizes.take t).sum : ℚ) : ℝ)
    exact_mod_cast this
  have hstep : ∀ t (ht : t < C.g.sizes.length), P (t+1) = P t + (C.g.sizes[t] : ℝ) := by
    intro t ht
    simp only [P]
    rw [List.sum_take_succ _ _ ht]
    push_cast
    rfl
  have hfl : ∀ t ≤ fam.L, ((fam.U f).sizes t : ℝ) ≤ P t * (fam.U f).h ∧
      P t * (fam.U f).h < (fam.U f).sizes t + 1 := by
    intro t ht
    rw [hsz f t ht]
    exact ⟨Nat.floor_le (mul_nonneg (hP0 t) (Nat.cast_nonneg _)), Nat.lt_floor_add_one _⟩
  rw [List.get_eq_getElem]
  unfold Mix.UnitSpec.shellSize
  change ((if j.val < (fam.U f).L then (fam.U f).sizes (j.val+1) - (fam.U f).sizes j.val
    else (fam.U f).h - (fam.U f).sizes (fam.U f).L : ℕ) : ℝ) ≤ _
  split_ifs with hj
  · rw [Nat.cast_sub ((fam.U f).hmono (Nat.le_succ _))]
    have h1 := (hfl (j.val+1) (by omega)).1
    have h2 := (hfl j.val (by omega)).2
    rw [hstep j.val j.isLt, add_mul] at h1
    linarith
  · have hjv : j.val = (fam.U f).L := by omega
    rw [Nat.cast_sub (fam.U f).hsize, ← hjv]
    have h2 := (hfl j.val (by omega)).2
    have hfull : P (j.val+1) = 1 := by
      simp only [P]
      rw [show j.val+1 = C.g.sizes.length by omega, List.take_length, C.hs]
      simp
    rw [hstep j.val j.isLt] at hfull
    have e : (C.g.sizes[j.val] : ℝ) = 1 - P j.val := by linarith
    rw [e]
    nlinarith


end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Basic lemmas for `h2Mix_menu`

* the curve on `ShapeDom` is `k+1+φ(a,k)`, with `φ` nondecreasing in `a`, nonincreasing in `k`,
  and `0 ≤ φ ≤ 1/4`;
* the negativity bound `binomialEntropy (m+w) w ≥ -2(t(1+M)+2√t)` for `w ≥ -t`, `0 ≤ m ≤ M`;
* list bounds for the `x` and `w` sums of `mixRates`.
-/

namespace APSPResearch.Mix

open APSP.PriceCertificate
open scoped BigOperators

noncomputable section

/-- The excess of the curve over `k+1` on the shape domain. -/
def mixPhi (a k : ℝ) : ℝ := (max 0 ((k+1)*a-k*1))^2/(4*k*1*a)

theorem menu_curve_eq (a k : ℝ) (h : (a,k) ∈ ShapeDom) : matrixCurve a 1 k = k+1+mixPhi a k := by
  rw [shapeCurve_eq a k h]
  rfl

theorem mixPhi_nonneg (a k : ℝ) (ha : 0 < a) (hk : 1 ≤ k) : 0 ≤ mixPhi a k := by
  unfold mixPhi
  have : 0 < 4*k*1*a := by positivity
  positivity

theorem mixPhi_le (a k : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (hk : 1 ≤ k) : mixPhi a k ≤ 1/4 := by
  unfold mixPhi
  have hk0 : 0 < k := by linarith
  have hm : max 0 ((k+1)*a-k*1) ≤ a := max_le ha.le (by nlinarith)
  have hm0 : 0 ≤ max 0 ((k+1)*a-k*1) := le_max_left _ _
  rw [div_le_iff₀ (by positivity)]
  have : (max 0 ((k+1)*a-k*1))^2 ≤ a^2 := pow_le_pow_left₀ hm0 hm 2
  nlinarith

/-- `φ` is nonincreasing in `k`. -/
theorem mixPhi_anti_k (a k k' : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (hk : 1 ≤ k) (hkk : k ≤ k') :
    mixPhi a k' ≤ mixPhi a k := by
  unfold mixPhi
  have hk0 : 0 < k := by linarith
  have hk'0 : 0 < k' := by linarith
  have hm0 : 0 ≤ max 0 ((k'+1)*a-k'*1) := le_max_left _ _
  have hm : max 0 ((k'+1)*a-k'*1) ≤ max 0 ((k+1)*a-k*1) :=
    max_le_max le_rfl (by nlinarith)
  have hsq : (max 0 ((k'+1)*a-k'*1))^2 ≤ (max 0 ((k+1)*a-k*1))^2 := pow_le_pow_left₀ hm0 hm 2
  calc (max 0 ((k'+1)*a-k'*1))^2/(4*k'*1*a) ≤ (max 0 ((k+1)*a-k*1))^2/(4*k'*1*a) :=
        div_le_div_of_nonneg_right hsq (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith)

/-- `φ` is nondecreasing in `a`. -/
theorem mixPhi_mono_a (a a' k : ℝ) (ha : 0 < a) (haa : a ≤ a') (hk : 1 ≤ k) :
    mixPhi a k ≤ mixPhi a' k := by
  unfold mixPhi
  have hk0 : 0 < k := by linarith
  have ha' : 0 < a' := ha.trans_le haa
  by_cases h : (k+1)*a-k*1 ≤ 0
  · rw [max_eq_left h]
    have : 0 < 4*k*1*a' := by positivity
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
    positivity
  · push Not at h
    have h' : 0 < (k+1)*a'-k*1 := by nlinarith
    rw [max_eq_right h.le, max_eq_right h'.le,
      div_le_div_iff₀ (by positivity) (by positivity)]
    -- ((k+1)a-k)²·a' ≤ ((k+1)a'-k)²·a  ⟸  (a'-a)(k² - (k+1)² a a') ≤ 0
    have hprod : k^2 ≤ ((k+1)*a)*((k+1)*a') := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr haa) (sub_nonneg.mpr hprod)]

/-! ## Negativity of the group entropy -/

theorem menu_xlogx_superadd (m s : ℝ) (hm : 0 ≤ m) (hs : 0 ≤ s) :
    m*Real.log m+s*Real.log s ≤ (m+s)*Real.log (m+s) := by
  have h1 : m*Real.log m ≤ m*Real.log (m+s) := by
    rcases hm.eq_or_lt with h | h
    · subst h; simp
    · exact mul_le_mul_of_nonneg_left (Real.log_le_log h (by linarith)) hm
  have h2 : s*Real.log s ≤ s*Real.log (m+s) := by
    rcases hs.eq_or_lt with h | h
    · subst h; simp
    · exact mul_le_mul_of_nonneg_left (Real.log_le_log h (by linarith)) hs
  linarith

theorem menu_neg_log_le (s : ℝ) (hs : 0 < s) : -(s*Real.log s) ≤ 2*Real.sqrt s := by
  have hq : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hsq : Real.sqrt s ^2 = s := Real.sq_sqrt hs.le
  have hl : Real.log s = 2*Real.log (Real.sqrt s) := by
    rw [← hsq, Real.log_pow]; push_cast; ring_nf; rw [hsq]
  have hb : -Real.log (Real.sqrt s) ≤ 1/Real.sqrt s := by
    have := Real.log_le_sub_one_of_pos (inv_pos.mpr hq)
    rw [Real.log_inv] at this
    rw [one_div]; linarith [inv_pos.mpr hq]
  rw [hl]
  have : s*(1/Real.sqrt s) = Real.sqrt s := by
    rw [mul_one_div, div_eq_iff hq.ne', ← sq, hsq]
  nlinarith

/-- **Negativity bound.** With `n = m+w`, `n-w = m ∈ [0,M]` and `w ≥ -t`. -/
theorem menu_entropy_ge (m w t M : ℝ) (hm : 0 ≤ m) (hmM : m ≤ M) (ht : 0 ≤ t) (hw : -t ≤ w) :
    -(2*(t*(1+M)+2*Real.sqrt t)) ≤ binomialEntropy (m+w) w := by
  have hl2 : (1/2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hl2p : 0 < Real.log 2 := by linarith
  have hκ : 0 ≤ t*(1+M)+2*Real.sqrt t := by
    have : 0 ≤ M := hm.trans hmM
    positivity
  rw [binomialEntropy_mul_log, show m+w-w = m by ring, le_div_iff₀ hl2p]
  -- reduce to `-(t(1+M)+2√t) ≤ ψ(m+w) - ψ(w) - ψ(m)`
  suffices h : -(t*(1+M)+2*Real.sqrt t) ≤ (m+w)*Real.log (m+w)-w*Real.log w-m*Real.log m by
    nlinarith
  rcases le_or_gt 0 w with hw0 | hw0
  · have := menu_xlogx_superadd m w hm hw0
    linarith
  set s := -w with hsdef
  have hs : 0 < s := by linarith
  have hwlog : w*Real.log w = -(s*Real.log s) := by
    rw [hsdef, Real.log_neg_eq_log]; ring
  rcases le_or_gt m s with hms | hms
  · -- `m+w ≤ 0`
    have hsup := menu_xlogx_superadd (s-m) m (by linarith) hm
    have e1 : (m+w)*Real.log (m+w) = -((s-m)*Real.log (s-m)) := by
      rw [show m+w = -(s-m) by rw [hsdef]; ring, Real.log_neg_eq_log]; ring
    rw [e1, hwlog]
    rw [show s-m+m = s by ring] at hsup
    linarith
  · -- `a := m-s > 0`
    set a := m-s with hadef
    have ha : 0 < a := by linarith
    have hmpos : 0 < m := by linarith
    have e1 : m+w = a := by rw [hadef, hsdef]; ring
    rw [e1, hwlog]
    -- ψ(m) - ψ(a) - ψ(s) = a log(m/a) + s log m - s log s
    have hA : a*Real.log (m/a) ≤ s := by
      have := Real.log_le_sub_one_of_pos (div_pos hmpos ha)
      have e : a*(m/a-1) = s := by field_simp; rw [hadef]; ring
      nlinarith
    have hlogm : Real.log m ≤ M := (Real.log_le_sub_one_of_pos hmpos).trans (by linarith)
    have hB : s*Real.log m ≤ s*M := mul_le_mul_of_nonneg_left hlogm hs.le
    have hC := menu_neg_log_le s hs
    have hsq : Real.sqrt s ≤ Real.sqrt t := Real.sqrt_le_sqrt (by linarith)
    have hst : s ≤ t := by linarith
    have eA : a*Real.log (m/a) = a*Real.log m-a*Real.log a := by
      rw [Real.log_div hmpos.ne' ha.ne']; ring
    have em : m = a+s := by rw [hadef]; ring
    have hM0 : 0 ≤ 1+M := by linarith [hm.trans hmM]
    have : s*(1+M) ≤ t*(1+M) := mul_le_mul_of_nonneg_right hst hM0
    -- m log m = a log m + s log m
    have e2 : m*Real.log m = a*Real.log m+s*Real.log m := by rw [em]; ring
    nlinarith

/-! ## List bounds for `mixRates` -/

theorem menu_x_bounds : ∀ (mu : List (ℚ × ℚ)) (p : List ℝ),
    (∀ q ∈ mu, 0 ≤ q.1 ∧ q.1 ≤ 1) → (∀ r ∈ p, 0 ≤ r ∧ r ≤ 1) →
    0 ≤ (mu.zipWith (fun q r => ((q.1 : ℚ) : ℝ)*r) p).sum ∧
      (mu.zipWith (fun q r => ((q.1 : ℚ) : ℝ)*r) p).sum ≤ p.length
  | [], p, _, _ => by simp
  | _ :: _, [], _, _ => by simp
  | q :: mu, r :: p, hq, hr => by
    have ih := menu_x_bounds mu p (fun q' h => hq q' (List.mem_cons_of_mem _ h))
      (fun r' h => hr r' (List.mem_cons_of_mem _ h))
    obtain ⟨hq0, hq1⟩ := hq q List.mem_cons_self
    obtain ⟨hr0, hr1⟩ := hr r List.mem_cons_self
    have hq0' : (0:ℝ) ≤ q.1 := by exact_mod_cast hq0
    have hq1' : (q.1:ℝ) ≤ 1 := by exact_mod_cast hq1
    simp only [List.zipWith_cons_cons, List.sum_cons, List.length_cons]
    push_cast
    constructor <;> nlinarith [ih.1, ih.2]

theorem menu_w_bound (η : ℝ) (hη : 0 ≤ η) : ∀ (s : List ℚ) (mu : List (ℚ × ℚ)) (p : List ℝ),
    (∀ q ∈ mu, 0 ≤ q.2 ∧ q.2 ≤ 1) → List.Forall₂ (fun (a : ℚ) (b : ℝ) => b ≤ a+η) s p →
    -((p.length : ℝ)*η) ≤ ((((s.zip (mu.map Prod.snd)).map fun x => x.1*x.2).sum : ℚ) : ℝ) -
      (mu.zipWith (fun q r => ((q.2 : ℚ) : ℝ)*r) p).sum
  | [], mu, p, _, h => by
    cases h; cases mu <;> simp
  | _ :: _, [], p, _, h => by
    simp only [List.map_nil, List.zip_nil_right, List.map_nil, List.sum_nil, Rat.cast_zero,
      List.zipWith_nil_left, sub_zero, neg_nonpos]
    positivity
  | a :: s, q :: mu, p, hq, h => by
    cases h with
    | cons hab hrest =>
      rename_i b p'
      have ih := menu_w_bound η hη s mu p' (fun q' h => hq q' (List.mem_cons_of_mem _ h)) hrest
      obtain ⟨hq0, hq1⟩ := hq q List.mem_cons_self
      have hq0' : (0:ℝ) ≤ q.2 := by exact_mod_cast hq0
      have hq1' : (q.2:ℝ) ≤ 1 := by exact_mod_cast hq1
      simp only [List.map_cons, List.zip_cons_cons, List.sum_cons, List.zipWith_cons_cons,
        List.length_cons]
      push_cast at ih ⊢
      have : -η ≤ (a:ℝ)*q.2-q.2*b := by nlinarith
      nlinarith

end

end APSPResearch.Mix


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Class-level facts for `h2Mix_menu`

`menu_class_abstract`: for weights `λ ≥ 0` with `Σλ ≤ 1`, actions in `ShapeDom` on the curve
(`W = curve+ξ`), groups `z ≥ -κ`, and the three goodness inequalities, the clamped sums
`S₁ = Σλ(W-k-1)z⁺`, `S₂ = Σλ(W-k-a)z⁺`, `S₃ = Σλkz⁺` and `Z = Σλz⁺` satisfy the budgets up
to `κ`, and for `Z > 0` the z⁺-weighted shape lies in `ShapeDom` above the curve (Jensen).
-/

namespace APSPResearch.Mix

open APSP.PriceCertificate
open scoped BigOperators

noncomputable section

theorem menu_class_abstract {ι : Type*} [Fintype ι] (lam z tab rou aa kk WW : ι → ℝ)
    (ξ κ ε Bt Bq Bk kmax amin : ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (hΛ : ∑ i, lam i ≤ 1) (hBt : 0 ≤ Bt) (hBq : 0 ≤ Bq) (hBk : 0 ≤ Bk)
    (hξ : 0 ≤ ξ) (hκ : 0 ≤ κ) (hkmax : 0 ≤ kmax)
    (hdom : ∀ i, (aa i, kk i) ∈ ShapeDom) (hW : ∀ i, WW i = matrixCurve (aa i) 1 (kk i)+ξ)
    (hk : ∀ i, kk i ≤ kmax) (ha : ∀ i, amin ≤ aa i) (hz : ∀ i, -κ ≤ z i)
    (G0 : ∑ i, lam i*((tab i+(WW i-kk i-1)*z i)-Bt) ≤ ε)
    (G1 : ∑ i, lam i*((rou i+(WW i-kk i-aa i)*z i)-Bq) ≤ ε)
    (G2 : ∑ i, lam i*(kk i*z i-Bk) ≤ ε) :
    let zp := fun i => max 0 (z i)
    let Z := mixZBar Finset.univ lam zp
    let S1 := ∑ i, lam i*((WW i-kk i-1)*zp i)
    let S2 := ∑ i, lam i*((WW i-kk i-aa i)*zp i)
    let S3 := ∑ i, lam i*(kk i*zp i)
    0 ≤ Z ∧ 0 ≤ S1 ∧ 0 ≤ S2 ∧ Z ≤ S3 ∧
    (∑ i, lam i*tab i)+S1 ≤ Bt+ε+(1/4+ξ)*κ ∧ (∑ i, lam i*rou i)+S2 ≤ Bq+ε+(5/4+ξ)*κ ∧
    S3 ≤ Bk+ε+kmax*κ ∧
    (0 < Z →
      let as := mixAvg Finset.univ lam zp aa
      let ks := mixAvg Finset.univ lam zp kk
      let Ws := mixAvg Finset.univ lam zp WW
      (as, ks) ∈ ShapeDom ∧ ks+1+mixPhi as ks+ξ ≤ Ws ∧ S1 = (Ws-ks-1)*Z ∧
        S2 = (Ws-ks-as)*Z ∧ S3 = ks*Z ∧ amin ≤ as ∧ ks ≤ kmax) := by
  intro zp Z S1 S2 S3
  have hzp0 (i) : 0 ≤ zp i := le_max_left _ _
  have hzpz (i) : zp i - κ ≤ z i := by
    show max 0 (z i) - κ ≤ z i
    rcases le_total 0 (z i) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith [hz i]
  -- per-action coefficient facts
  have hφ (i) : WW i-kk i-1 = mixPhi (aa i) (kk i)+ξ := by
    rw [hW i, menu_curve_eq _ _ (hdom i)]; ring
  have hc1 (i) : 0 ≤ WW i-kk i-1 ∧ WW i-kk i-1 ≤ 1/4+ξ := by
    obtain ⟨h0, h1, h2⟩ := hdom i
    rw [hφ i]
    exact ⟨by linarith [mixPhi_nonneg _ _ h0 h2], by linarith [mixPhi_le _ _ h0 h1 h2]⟩
  have hc2 (i) : 0 ≤ WW i-kk i-aa i ∧ WW i-kk i-aa i ≤ 5/4+ξ := by
    obtain ⟨h0, h1, h2⟩ := hdom i
    have e : WW i-kk i-aa i = (WW i-kk i-1)+(1-aa i) := by ring
    rw [e]
    constructor <;> linarith [hc1 i]
  have hk1 (i) : 1 ≤ kk i := (hdom i).2.2
  have hS1 : 0 ≤ S1 := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hlam i) (mul_nonneg (hc1 i).1 (hzp0 i))
  have hS2 : 0 ≤ S2 := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hlam i) (mul_nonneg (hc2 i).1 (hzp0 i))
  have hZ0 : 0 ≤ Z := Finset.sum_nonneg fun i _ => mul_nonneg (hlam i) (hzp0 i)
  have hZS3 : Z ≤ S3 := Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (hzp0 i) (hk1 i)) (hlam i)
  have hΛ0 : 0 ≤ ∑ i, lam i := Finset.sum_nonneg fun i _ => hlam i
  -- goodness with clamped groups
  have key0 : (∑ i, lam i*tab i)+S1-(∑ i, lam i)*Bt-(∑ i, lam i)*((1/4+ξ)*κ) ≤ ε := by
    calc _ = ∑ i, (lam i*tab i+lam i*((WW i-kk i-1)*zp i)-lam i*Bt-lam i*((1/4+ξ)*κ)) := by
          simp only [S1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ => by
          have h1 : (WW i-kk i-1)*(zp i-κ) ≤ (WW i-kk i-1)*z i :=
            mul_le_mul_of_nonneg_left (hzpz i) (hc1 i).1
          have h2 : (WW i-kk i-1)*κ ≤ (1/4+ξ)*κ := mul_le_mul_of_nonneg_right (hc1 i).2 hκ
          have := hlam i
          nlinarith
      _ ≤ ε := G0
  have key1 : (∑ i, lam i*rou i)+S2-(∑ i, lam i)*Bq-(∑ i, lam i)*((5/4+ξ)*κ) ≤ ε := by
    calc _ = ∑ i, (lam i*rou i+lam i*((WW i-kk i-aa i)*zp i)-lam i*Bq-lam i*((5/4+ξ)*κ)) := by
          simp only [S2, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ => by
          have h1 : (WW i-kk i-aa i)*(zp i-κ) ≤ (WW i-kk i-aa i)*z i :=
            mul_le_mul_of_nonneg_left (hzpz i) (hc2 i).1
          have h2 : (WW i-kk i-aa i)*κ ≤ (5/4+ξ)*κ := mul_le_mul_of_nonneg_right (hc2 i).2 hκ
          have := hlam i
          nlinarith
      _ ≤ ε := G1
  have key2 : S3-(∑ i, lam i)*Bk-(∑ i, lam i)*(kmax*κ) ≤ ε := by
    calc _ = ∑ i, (lam i*(kk i*zp i)-lam i*Bk-lam i*(kmax*κ)) := by
          simp only [S3, Finset.sum_sub_distrib, Finset.sum_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ => by
          have hk0 : 0 ≤ kk i := by linarith [hk1 i]
          have h1 : kk i*(zp i-κ) ≤ kk i*z i := mul_le_mul_of_nonneg_left (hzpz i) hk0
          have h2 : kk i*κ ≤ kmax*κ := mul_le_mul_of_nonneg_right (hk i) hκ
          have := hlam i
          nlinarith
      _ ≤ ε := G2
  have hb0 : (∑ i, lam i)*Bt ≤ Bt := mul_le_of_le_one_left hBt hΛ
  have hb1 : (∑ i, lam i)*Bq ≤ Bq := mul_le_of_le_one_left hBq hΛ
  have hb2 : (∑ i, lam i)*Bk ≤ Bk := mul_le_of_le_one_left hBk hΛ
  have hκ0 : (∑ i, lam i)*((1/4+ξ)*κ) ≤ (1/4+ξ)*κ := mul_le_of_le_one_left (by positivity) hΛ
  have hκ1 : (∑ i, lam i)*((5/4+ξ)*κ) ≤ (5/4+ξ)*κ := mul_le_of_le_one_left (by positivity) hΛ
  have hkm : (∑ i, lam i)*(kmax*κ) ≤ kmax*κ := mul_le_of_le_one_left (by positivity) hΛ
  refine ⟨hZ0, hS1, hS2, hZS3, by linarith, by linarith, ?_, ?_⟩
  · linarith
  · intro hZpos as ks Ws
    obtain ⟨hD, hC⟩ := mixShape_curve_le_done Finset.univ lam zp aa kk WW ξ (fun i _ => hlam i)
      (fun i _ => hzp0 i) hZpos (fun i _ => hdom i) (fun i _ => (hW i).ge)
    have hZne : Z ≠ 0 := hZpos.ne'
    have eZ : Z = ∑ i, lam i*zp i := rfl
    have pa : as*Z = ∑ i, lam i*aa i*zp i := by
      show mixAvg Finset.univ lam zp aa*mixZBar Finset.univ lam zp = _
      unfold mixAvg; exact div_mul_cancel₀ _ hZne
    have pk : ks*Z = ∑ i, lam i*kk i*zp i := by
      show mixAvg Finset.univ lam zp kk*mixZBar Finset.univ lam zp = _
      unfold mixAvg; exact div_mul_cancel₀ _ hZne
    have pW : Ws*Z = ∑ i, lam i*WW i*zp i := by
      show mixAvg Finset.univ lam zp WW*mixZBar Finset.univ lam zp = _
      unfold mixAvg; exact div_mul_cancel₀ _ hZne
    refine ⟨hD, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [menu_curve_eq _ _ hD] at hC; linarith
    · show ∑ i, lam i*((WW i-kk i-1)*zp i) = _
      rw [sub_mul, sub_mul, pW, pk, one_mul, eZ, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    · show ∑ i, lam i*((WW i-kk i-aa i)*zp i) = _
      rw [sub_mul, sub_mul, pW, pk, pa, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    · show ∑ i, lam i*(kk i*zp i) = _
      rw [pk]
      exact Finset.sum_congr rfl fun i _ => by ring
    · refine le_of_mul_le_mul_right ?_ hZpos
      rw [pa, eZ, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by nlinarith [ha i, mul_nonneg (hlam i) (hzp0 i)]
    · refine le_of_mul_le_mul_right ?_ hZpos
      rw [pk, eZ, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by nlinarith [hk i, mul_nonneg (hlam i) (hzp0 i)]

end

end APSPResearch.Mix


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# The class facts of `h2Mix_menu` for an actual class

`menu_class_concrete` instantiates `Mix.menu_class_abstract` at the actions of the certificate
menu, the weights `partWeight sel`, the profiles `meanProf`, and the groups of `actionRates`.
Goodness gives the three budget inequalities (`menu_excess`). The profiles exceed the shell
sizes by at most `1/Nm` (`UnitMatches`, `ValidCls`), so every group is `≥ -κ` with
`κ = menuKappa C Nm → 0` (`Mix.menu_entropy_ge`).
-/

namespace APSPResearch.Frontier
open APSP.PriceCertificate
open scoped BigOperators
open Classical
noncomputable section
def menuBk : ℝ := ((Mix.savedMixBudgets[2]?.getD 0 : ℚ) : ℝ)
theorem menu_excess (g : PriceTreeReplay.Geometry) (hb : g.budgets = Mix.savedMixBudgets)
    (prof : List ℝ) (act : PriceTreeReplay.Action) :
    PriceTreeReplay.actionBudgetExcess g prof act 0 = (Mix.actionRates g act prof).table +
      (((Mix.actionRates g act prof).W : ℝ)-act.k-1)*(Mix.actionRates g act prof).group -
      savedHighProductStartupBudget ∧
    PriceTreeReplay.actionBudgetExcess g prof act 1 = (Mix.actionRates g act prof).route +
      (((Mix.actionRates g act prof).W : ℝ)-act.k-act.a)*(Mix.actionRates g act prof).group -
      savedHighSparseReadBudget ∧
    PriceTreeReplay.actionBudgetExcess g prof act 2 =
      (act.k : ℝ)*(Mix.actionRates g act prof).group - menuBk := by
  have eb : Mix.savedMixBudgets = [Mix.savedMixBudgets[0]?.getD 0,
      Mix.savedMixBudgets[1]?.getD 0, Mix.savedMixBudgets[2]?.getD 0] := rfl
  have ec : Mix.mixCosts g.sizes g.sizes g.c g.v act.depth act.owners act.a act.k g.xi prof =
      [(Mix.actionRates g act prof).table + (((Mix.actionRates g act prof).W-act.k-1 : ℚ) : ℝ)*
        (Mix.actionRates g act prof).group,
       (Mix.actionRates g act prof).route + (((Mix.actionRates g act prof).W-act.k-act.a : ℚ) : ℝ)*
        (Mix.actionRates g act prof).group,
       (act.k : ℝ)*(Mix.actionRates g act prof).group] := rfl
  obtain ⟨h0, h1, h2⟩ := Mix.mixExcess_three (Mix.savedMixBudgets[0]?.getD 0)
    (Mix.savedMixBudgets[1]?.getD 0) (Mix.savedMixBudgets[2]?.getD 0)
    ((Mix.actionRates g act prof).table + (((Mix.actionRates g act prof).W-act.k-1 : ℚ) : ℝ)*
      (Mix.actionRates g act prof).group)
    ((Mix.actionRates g act prof).route + (((Mix.actionRates g act prof).W-act.k-act.a : ℚ) : ℝ)*
      (Mix.actionRates g act prof).group)
    ((act.k : ℝ)*(Mix.actionRates g act prof).group)
  have hs0 : ((Mix.savedMixBudgets[0]?.getD 0 : ℚ) : ℝ) = savedHighProductStartupBudget := rfl
  have hs1 : ((Mix.savedMixBudgets[1]?.getD 0 : ℚ) : ℝ) = savedHighSparseReadBudget := rfl
  rw [Mix.actionBudgetExcess_eq, Mix.actionBudgetExcess_eq, Mix.actionBudgetExcess_eq, hb, ec, eb]
  rw [h0, h1, h2, hs0, hs1]
  refine ⟨?_, ?_, rfl⟩ <;> push_cast <;> ring

theorem menu_budgets_nonneg :
    0 ≤ savedHighProductStartupBudget ∧ 0 ≤ savedHighSparseReadBudget ∧ 0 ≤ menuBk := by
  refine ⟨?_, ?_, ?_⟩
  · unfold savedHighProductStartupBudget
    exact_mod_cast (by decide +kernel : (0 : ℚ) ≤ _)
  · unfold savedHighSparseReadBudget
    exact_mod_cast (by decide +kernel : (0 : ℚ) ≤ _)
  · unfold menuBk
    exact_mod_cast (by decide +kernel : (0 : ℚ) ≤ _)

/-- The largest inner exponent of the menu (a crude bound). -/
def menuKmax (C : MixCert) : ℝ := ∑ b : PriceTreeReplay.MenuAction C.g C.tree, (b.action.k : ℝ)

/-- A positive lower bound on the row exponents of the menu. -/
def menuAmin (C : MixCert) : ℝ :=
  1/(1+∑ b : PriceTreeReplay.MenuAction C.g C.tree, 1/(b.action.a : ℝ))

/-- The negativity allowance of the groups at unit size `Nm`. -/
def menuKappa (C : MixCert) (Nm : ℕ) : ℝ :=
  let t : ℝ := (C.g.sizes.length : ℝ)/Nm
  2*(t*(1+((C.g.c : ℝ)-1+C.g.sizes.length))+2*Real.sqrt t)

theorem menuKmax_spec (C : MixCert) :
    0 ≤ menuKmax C ∧ ∀ b : PriceTreeReplay.MenuAction C.g C.tree, (b.action.k : ℝ) ≤ menuKmax C := by
  have hk (b : PriceTreeReplay.MenuAction C.g C.tree) : (0:ℝ) ≤ b.action.k := by
    have := (C.hshape b).2.2.1
    have : (1:ℝ) ≤ b.action.k := by exact_mod_cast this
    linarith
  exact ⟨Finset.sum_nonneg fun b _ => hk b,
    fun b => Finset.single_le_sum (fun b _ => hk b) (Finset.mem_univ b)⟩

theorem menuAmin_spec (C : MixCert) :
    0 < menuAmin C ∧ ∀ b : PriceTreeReplay.MenuAction C.g C.tree, menuAmin C ≤ (b.action.a : ℝ) := by
  have ha (b : PriceTreeReplay.MenuAction C.g C.tree) : (0:ℝ) < b.action.a := by
    exact_mod_cast (C.hshape b).1
  have hS : 0 ≤ ∑ b : PriceTreeReplay.MenuAction C.g C.tree, 1/(b.action.a : ℝ) :=
    Finset.sum_nonneg fun b _ => (one_div_pos.mpr (ha b)).le
  refine ⟨by unfold menuAmin; positivity, fun b => ?_⟩
  have h1 : 1/(b.action.a : ℝ) ≤ ∑ b : PriceTreeReplay.MenuAction C.g C.tree, 1/(b.action.a : ℝ) :=
    Finset.single_le_sum (fun b _ => (one_div_pos.mpr (ha b)).le) (Finset.mem_univ b)
  unfold menuAmin
  rw [div_le_iff₀ (by positivity)]
  have := ha b
  rw [div_le_iff₀ this] at h1
  nlinarith

theorem menu_avg_le {F : ℕ} (S : Finset (Fin F)) (t : Fin F → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ f ∈ S, t f ≤ B) : (∑ f ∈ S, t f)/S.card ≤ B := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · subst hS; simpa using hB
  · have hc : (0:ℝ) < S.card := by exact_mod_cast hS.card_pos
    rw [div_le_iff₀ hc]
    calc ∑ f ∈ S, t f ≤ ∑ _f ∈ S, B := Finset.sum_le_sum h
      _ = B*S.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- The mean profiles are fractions, and exceed the shell sizes by at most `1/Nm`. -/
theorem menu_profile (C : MixCert) {F : ℕ} (fam : Mix.UnitFam F) (anchor Nm : ℕ) (hNm0 : 0 < Nm)
    (sel : Fin F → PriceTreeReplay.MenuAction C.g C.tree) (c : fam.Cls)
    (hNm : ∀ f, Nm ≤ (fam.U f).h) (hM : UnitMatches C fam anchor) (hc : fam.ValidCls anchor c)
    (b : PriceTreeReplay.MenuAction C.g C.tree) :
    (meanProf fam sel c b).length = C.g.sizes.length ∧
    (∀ r ∈ meanProf fam sel c b, 0 ≤ r ∧ r ≤ 1) ∧
    List.Forall₂ (fun (s : ℚ) (r : ℝ) => r ≤ s+1/Nm) C.g.sizes (meanProf fam sel c b) := by
  have hL : fam.L+1 = C.g.sizes.length := hM.1
  have hNr : (0:ℝ) < Nm := by exact_mod_cast hNm0
  have hh (f) : (0:ℝ) < (fam.U f).h := by exact_mod_cast hNm0.trans_le (hNm f)
  have hterm0 (f) (d : Fin (fam.L+1)) : 0 ≤ ((c f d : ℕ) : ℝ)/(fam.U f).h := by positivity
  have hterm1 (f) (d : Fin (fam.L+1)) : ((c f d : ℕ) : ℝ)/(fam.U f).h ≤ 1 := by
    rw [div_le_one (hh f)]
    have h1 : ((c f d : ℕ)) ≤ (fam.U f).shellSize (fam.sh f d) := hc.2 f (fam.sh f d)
    have h2 := mixPolicy_shellSize_le (fam.U f) (fam.sh f d)
    exact_mod_cast h1.trans h2
  have hterm2 (f) (j : Fin C.g.sizes.length) :
      ((c f (Fin.cast hL.symm j) : ℕ) : ℝ)/(fam.U f).h ≤ (C.g.sizes.get j : ℝ)+1/Nm := by
    have h1 : ((c f (Fin.cast hL.symm j) : ℕ)) ≤
        (fam.U f).shellSize (fam.sh f (Fin.cast hL.symm j)) := hc.2 f (fam.sh f (Fin.cast hL.symm j))
    have h1' : ((c f (Fin.cast hL.symm j) : ℕ) : ℝ) ≤
        (fam.U f).shellSize (fam.sh f (Fin.cast hL.symm j)) := by exact_mod_cast h1
    have h2 : ((fam.U f).shellSize (fam.sh f (Fin.cast hL.symm j)) : ℝ) ≤
        (C.g.sizes.get j : ℝ)*(fam.U f).h+1 := mixPolicy_shellSize_cap C fam anchor hM f j
    have h3 : (1:ℝ) ≤ 1/Nm*(fam.U f).h := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hNr, one_mul]
      exact_mod_cast hNm f
    rw [div_le_iff₀ (hh f), add_mul]
    linarith
  refine ⟨?_, ?_, ?_⟩
  · simp [meanProf, hL]
  · intro r hr
    obtain ⟨d, rfl⟩ := List.mem_ofFn.mp hr
    exact ⟨div_nonneg (Finset.sum_nonneg fun f _ => hterm0 f d) (Nat.cast_nonneg _),
      menu_avg_le _ _ 1 zero_le_one fun f _ => hterm1 f d⟩
  · rw [List.forall₂_iff_get]
    refine ⟨by simp [meanProf, hL], fun i h1 h2 => ?_⟩
    simp only [meanProf, List.get_ofFn]
    refine menu_avg_le _ _ _ (by have := C.nonneg ⟨i, h1⟩; positivity) fun f _ => ?_
    exact hterm2 f ⟨i, h1⟩

/-- Every group of an action at a mean profile is at least `-κ`. -/
theorem menu_group_ge (C : MixCert) (Nm : ℕ) (hNm0 : 0 < Nm) (act : PriceTreeReplay.Action)
    (hown : ∀ u ∈ act.owners, 0 ≤ u ∧ u ≤ 1) (p : List ℝ) (hlen : p.length = C.g.sizes.length)
    (hp : ∀ r ∈ p, 0 ≤ r ∧ r ≤ 1)
    (hcap : List.Forall₂ (fun (s : ℚ) (r : ℝ) => r ≤ s+1/Nm) C.g.sizes p) :
    -menuKappa C Nm ≤ (Mix.actionRates C.g act p).group := by
  have hNr : (0:ℝ) < Nm := by exact_mod_cast hNm0
  have hu : ∀ q ∈ (List.replicate act.depth (0:ℚ) ++ List.replicate act.owners.length 1).zip
      (List.replicate act.depth (0:ℚ) ++ act.owners), (0 ≤ q.1 ∧ q.1 ≤ 1) ∧ (0 ≤ q.2 ∧ q.2 ≤ 1) := by
    intro q hq
    obtain ⟨h1, h2⟩ := List.of_mem_zip hq
    refine ⟨?_, ?_⟩
    · rcases List.mem_append.mp h1 with h | h <;> rw [List.eq_of_mem_replicate h] <;> norm_num
    · rcases List.mem_append.mp h2 with h | h
      · rw [List.eq_of_mem_replicate h]; norm_num
      · exact hown _ h
  have hmu : ((List.replicate act.depth (0:ℚ) ++ List.replicate act.owners.length 1).zip
      (List.replicate act.depth (0:ℚ) ++ act.owners)).map Prod.snd =
      List.replicate act.depth (0:ℚ) ++ act.owners := List.map_snd_zip (by simp)
  have hX := Mix.menu_x_bounds _ p (fun q h => (hu q h).1) hp
  have hW := Mix.menu_w_bound (1/Nm) (by positivity) C.g.sizes _ p (fun q h => (hu q h).2) hcap
  rw [hmu, hlen] at hW
  rw [hlen] at hX
  have hc1 : (1:ℝ) ≤ C.g.c := by exact_mod_cast C.hc
  have hX0 : 0 ≤ Mix.mixProfileDot ((List.replicate act.depth (0:ℚ) ++
      List.replicate act.owners.length 1).zip (List.replicate act.depth (0:ℚ) ++ act.owners))
      Prod.fst p := hX.1
  have hX1 : Mix.mixProfileDot ((List.replicate act.depth (0:ℚ) ++
      List.replicate act.owners.length 1).zip (List.replicate act.depth (0:ℚ) ++ act.owners))
      Prod.fst p ≤ C.g.sizes.length := hX.2
  have hW' : -((C.g.sizes.length : ℝ)*(1/Nm)) ≤
      ((Mix.mixDot C.g.sizes (List.replicate act.depth (0:ℚ) ++ act.owners) : ℚ) : ℝ) -
      Mix.mixProfileDot ((List.replicate act.depth (0:ℚ) ++
        List.replicate act.owners.length 1).zip (List.replicate act.depth (0:ℚ) ++ act.owners))
        Prod.snd p := hW
  have hκ : menuKappa C Nm = 2*(((C.g.sizes.length : ℝ)/Nm)*(1+((C.g.c : ℝ)-1+C.g.sizes.length))+
      2*Real.sqrt ((C.g.sizes.length : ℝ)/Nm)) := rfl
  rw [hκ]
  refine Mix.menu_entropy_ge _ _ ((C.g.sizes.length : ℝ)/Nm) ((C.g.c : ℝ)-1+C.g.sizes.length)
    ?_ ?_ (by positivity) ?_
  · show 0 ≤ (C.g.c : ℝ)-1+Mix.mixProfileDot ((List.replicate act.depth (0:ℚ) ++
      List.replicate act.owners.length 1).zip (List.replicate act.depth (0:ℚ) ++ act.owners))
      Prod.fst p
    linarith
  · show (C.g.c : ℝ)-1+Mix.mixProfileDot ((List.replicate act.depth (0:ℚ) ++
      List.replicate act.owners.length 1).zip (List.replicate act.depth (0:ℚ) ++ act.owners))
      Prod.fst p ≤ _
    linarith
  · show _ ≤ ((Mix.mixDot C.g.sizes (List.replicate act.depth (0:ℚ) ++ act.owners) : ℚ) : ℝ) -
      Mix.mixProfileDot ((List.replicate act.depth (0:ℚ) ++
        List.replicate act.owners.length 1).zip (List.replicate act.depth (0:ℚ) ++ act.owners))
        Prod.snd p
    rw [div_eq_mul_one_div]; linarith

theorem menuKappa_nonneg (C : MixCert) (Nm : ℕ) : 0 ≤ menuKappa C Nm := by
  have hc1 : (1:ℝ) ≤ C.g.c := by exact_mod_cast C.hc
  have : 0 ≤ 1+((C.g.c : ℝ)-1+C.g.sizes.length) := by positivity
  show 0 ≤ 2*(((C.g.sizes.length : ℝ)/Nm)*(1+((C.g.c : ℝ)-1+C.g.sizes.length))+
      2*Real.sqrt ((C.g.sizes.length : ℝ)/Nm))
  positivity

/-- **Class facts.** The clamped sums of an actual good class. -/
theorem menu_class_concrete (C : MixCert) {F : ℕ} (fam : Mix.UnitFam F) (anchor Nm : ℕ)
    (hNm0 : 0 < Nm) (sel : Fin F → PriceTreeReplay.MenuAction C.g C.tree) (c : fam.Cls) (ε : ℝ)
    (hNm : ∀ f, Nm ≤ (fam.U f).h) (hM : UnitMatches C fam anchor) (hc : fam.ValidCls anchor c)
    (hgood : PolicyGood C fam sel c ε) :
    ∃ S1 S2 S3 : ℝ, 0 ≤ (classRate C fam sel c).Z ∧ 0 ≤ S1 ∧ 0 ≤ S2 ∧
      (classRate C fam sel c).Z ≤ S3 ∧
      (classRate C fam sel c).table+S1 ≤
        savedHighProductStartupBudget+ε+(1/4+(C.g.xi : ℝ))*menuKappa C Nm ∧
      (classRate C fam sel c).route+S2 ≤
        savedHighSparseReadBudget+ε+(5/4+(C.g.xi : ℝ))*menuKappa C Nm ∧
      S3 ≤ menuBk+ε+menuKmax C*menuKappa C Nm ∧
      (0 < (classRate C fam sel c).Z →
        ((classRate C fam sel c).a, (classRate C fam sel c).k) ∈ Mix.ShapeDom ∧
        (classRate C fam sel c).k+1+Mix.mixPhi (classRate C fam sel c).a (classRate C fam sel c).k+
          (C.g.xi : ℝ) ≤ (classRate C fam sel c).W ∧
        S1 = ((classRate C fam sel c).W-(classRate C fam sel c).k-1)*(classRate C fam sel c).Z ∧
        S2 = ((classRate C fam sel c).W-(classRate C fam sel c).k-(classRate C fam sel c).a)*
          (classRate C fam sel c).Z ∧
        S3 = (classRate C fam sel c).k*(classRate C fam sel c).Z ∧
        menuAmin C ≤ (classRate C fam sel c).a ∧ (classRate C fam sel c).k ≤ menuKmax C) := by
  obtain ⟨hBt, hBq, hBk⟩ := menu_budgets_nonneg
  have hξ : (0:ℝ) ≤ C.g.xi := by exact_mod_cast C.hxi
  have hlam (b : PriceTreeReplay.MenuAction C.g C.tree) : 0 ≤ partWeight sel b :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hΛ : ∑ b, partWeight sel b ≤ 1 := by
    unfold partWeight
    rw [← Finset.sum_div, ← Nat.cast_sum]
    have h := (Finset.card_eq_sum_card_fiberwise (f := sel) (s := Finset.univ)
      (t := Finset.univ) (fun x _ => Finset.mem_univ (sel x))).symm
    rw [Finset.card_univ, Fintype.card_fin] at h
    have h' : (∑ b, (Finset.univ.filter fun f => sel f = b).card) = F := by
      convert h
    rw [h']
    exact div_self_le_one _
  have hdom (b : PriceTreeReplay.MenuAction C.g C.tree) :
      ((b.action.a : ℝ), (b.action.k : ℝ)) ∈ Mix.ShapeDom := by
    obtain ⟨h1, h2, h3, -⟩ := C.hshape b
    exact ⟨(by exact_mod_cast h1 : (0:ℝ) < b.action.a), (by exact_mod_cast h2 : (b.action.a:ℝ) ≤ 1),
      (by exact_mod_cast h3 : (1:ℝ) ≤ b.action.k)⟩
  have hW (b : PriceTreeReplay.MenuAction C.g C.tree) :
      (((Mix.actionRates C.g b.action (meanProf fam sel c b)).W : ℚ) : ℝ) =
        matrixCurve (b.action.a : ℝ) 1 (b.action.k : ℝ)+(C.g.xi : ℝ) := by
    obtain ⟨h1, -, h3, -⟩ := C.hshape b
    show (((Mix.mixOmega b.action.a b.action.k+C.g.xi : ℚ)) : ℝ) = _
    push_cast
    rw [Mix.mixOmega_eq_matrixCurve_done _ _ h1 (by linarith)]
  have hz (b : PriceTreeReplay.MenuAction C.g C.tree) :
      -menuKappa C Nm ≤ (Mix.actionRates C.g b.action (meanProf fam sel c b)).group := by
    obtain ⟨hl, hp, hcap⟩ := menu_profile C fam anchor Nm hNm0 sel c hNm hM hc b
    exact menu_group_ge C Nm hNm0 b.action (C.hshape b).2.2.2 _ hl hp hcap
  have G (i : Fin 3) := hgood i
  have G0 : ∑ b, partWeight sel b*(((Mix.actionRates C.g b.action (meanProf fam sel c b)).table+
      ((((Mix.actionRates C.g b.action (meanProf fam sel c b)).W : ℚ) : ℝ)-(b.action.k : ℝ)-1)*
        (Mix.actionRates C.g b.action (meanProf fam sel c b)).group)-
      savedHighProductStartupBudget) ≤ ε := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun b _ => ?_)) (G 0)
    rw [(menu_excess C.g C.hbudgets (meanProf fam sel c b) b.action).1]
  have G1 : ∑ b, partWeight sel b*(((Mix.actionRates C.g b.action (meanProf fam sel c b)).route+
      ((((Mix.actionRates C.g b.action (meanProf fam sel c b)).W : ℚ) : ℝ)-(b.action.k : ℝ)-
        (b.action.a : ℝ))*(Mix.actionRates C.g b.action (meanProf fam sel c b)).group)-
      savedHighSparseReadBudget) ≤ ε := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun b _ => ?_)) (G 1)
    rw [(menu_excess C.g C.hbudgets (meanProf fam sel c b) b.action).2.1]
  have G2 : ∑ b, partWeight sel b*((b.action.k : ℝ)*
      (Mix.actionRates C.g b.action (meanProf fam sel c b)).group-menuBk) ≤ ε := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun b _ => ?_)) (G 2)
    rw [(menu_excess C.g C.hbudgets (meanProf fam sel c b) b.action).2.2]
  have A := Mix.menu_class_abstract (partWeight sel)
    (fun b => (Mix.actionRates C.g b.action (meanProf fam sel c b)).group)
    (fun b => (Mix.actionRates C.g b.action (meanProf fam sel c b)).table)
    (fun b => (Mix.actionRates C.g b.action (meanProf fam sel c b)).route)
    (fun b => (b.action.a : ℝ)) (fun b => (b.action.k : ℝ))
    (fun b => (((Mix.actionRates C.g b.action (meanProf fam sel c b)).W : ℚ) : ℝ))
    (C.g.xi : ℝ) (menuKappa C Nm) ε savedHighProductStartupBudget savedHighSparseReadBudget menuBk
    (menuKmax C) (menuAmin C) hlam hΛ hBt hBq hBk hξ (menuKappa_nonneg C Nm) (menuKmax_spec C).1
    hdom hW (menuKmax_spec C).2 (menuAmin_spec C).2 hz G0 G1 G2
  dsimp only at A
  exact ⟨_, _, _, A⟩

end
end APSPResearch.Frontier



end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `h2Mix_menu`: the honest finite menu

The menu is a grid of entries with mesh `1/N`:
* row exponent `a = i/N ∈ (0,1]`, rounded down;
* inner exponent `b = j/N ≥ 1`, rounded up;
* key exponent `Z = l/N`, rounded up from `Z+2ε`.

Each entry carries the tile of `Mix.mixTile_exists` at `(a,b)` with exponent
`W = curve(a,1,b)+ε`. Its table and route reserves are the budgets minus the tile costs.
All entries share the column exponent `U = (1-b₀)/(2b₀) - 1/10^11` (the dictionary cap).

A good class lies in `ShapeDom` above the curve by Jensen (`menu_class_concrete`), and the
curve excess `φ` is monotone. So the rounded entry dominates the class, up to `O(1/N+ε)`
plus the negativity allowance `κ(Nm)`, which `Nm` makes small.
-/

namespace APSPResearch.Frontier
open APSP.PriceCertificate
open scoped BigOperators
open Classical
noncomputable section

/-- The common column exponent: the dictionary cap `(1-b)/(2b) - 1/10^11`. -/
def menuCap : ℝ := (1-fullFoldWitnessBlockExponent)/(2*fullFoldWitnessBlockExponent)-1/10^11

theorem menu_cap_gap : menuBk+1/10^10 ≤ menuCap := by
  have e : (Mix.savedMixBudgets[2]?.getD 0 : ℚ) =
      (1-4460277595135337/10^17-3/10^10)/(2*(4460277595135337/10^17)) := by
    decide +kernel
  unfold menuBk menuCap fullFoldWitnessBlockExponent
  rw [e]
  push_cast
  norm_num

/-- `κ(Nm) → 0`. -/
theorem menuKappa_small (C : MixCert) (κ0 : ℝ) (hκ0 : 0 < κ0) :
    ∃ Nm : ℕ, 0 < Nm ∧ menuKappa C Nm ≤ κ0 := by
  have hc1 : (1:ℝ) ≤ C.g.c := by exact_mod_cast C.hc
  set Mx : ℝ := (C.g.c : ℝ)-1+C.g.sizes.length with hMx
  have hMx0 : 0 ≤ Mx := by positivity
  set q : ℝ := min 1 (κ0/(2*(3+Mx))) with hq
  have hq0 : 0 < q := lt_min one_pos (by positivity)
  have hq1 : q ≤ 1 := min_le_left _ _
  have hqk : q ≤ κ0/(2*(3+Mx)) := min_le_right _ _
  set ℓ : ℝ := (C.g.sizes.length : ℝ)
  refine ⟨⌈ℓ/q^2⌉₊+1, Nat.succ_pos _, ?_⟩
  have hNr : (0:ℝ) < ((⌈ℓ/q^2⌉₊+1 : ℕ) : ℝ) := by positivity
  have hℓ : 0 ≤ ℓ := Nat.cast_nonneg _
  have hτ : ℓ/((⌈ℓ/q^2⌉₊+1 : ℕ) : ℝ) ≤ q^2 := by
    rw [div_le_iff₀ hNr]
    have h1 : ℓ/q^2 ≤ ⌈ℓ/q^2⌉₊ := Nat.le_ceil _
    rw [div_le_iff₀ (by positivity)] at h1
    push_cast
    nlinarith [sq_nonneg q]
  have hτ0 : 0 ≤ ℓ/((⌈ℓ/q^2⌉₊+1 : ℕ) : ℝ) := by positivity
  have hsq : Real.sqrt (ℓ/((⌈ℓ/q^2⌉₊+1 : ℕ) : ℝ)) ≤ q := by
    calc _ ≤ Real.sqrt (q^2) := Real.sqrt_le_sqrt hτ
      _ = q := Real.sqrt_sq hq0.le
  have hτq : ℓ/((⌈ℓ/q^2⌉₊+1 : ℕ) : ℝ) ≤ q := hτ.trans (by nlinarith)
  show 2*((ℓ/((⌈ℓ/q^2⌉₊+1 : ℕ) : ℝ))*(1+Mx)+2*Real.sqrt (ℓ/((⌈ℓ/q^2⌉₊+1 : ℕ) : ℝ))) ≤ κ0
  have h1 : (ℓ/((⌈ℓ/q^2⌉₊+1 : ℕ) : ℝ))*(1+Mx) ≤ q*(1+Mx) :=
    mul_le_mul_of_nonneg_right hτq (by positivity)
  have h2 : q*(2*(3+Mx)) ≤ κ0 := by
    rwa [le_div_iff₀ (by positivity)] at hqk
  nlinarith

/-! ### Grid points and tiles -/

def menuA (N i : ℕ) : ℚ := ((max 1 (min i N) : ℕ) : ℚ)/N
def menuB (N j : ℕ) : ℚ := ((max N j : ℕ) : ℚ)/N

theorem menuA_pos {N : ℕ} (hN : 0 < N) (i : ℕ) : 0 < menuA N i := by
  unfold menuA
  have : (0:ℚ) < ((max 1 (min i N) : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < max 1 (min i N))
  positivity

theorem menuA_le_one {N : ℕ} (hN : 0 < N) (i : ℕ) : menuA N i ≤ 1 := by
  unfold menuA
  rw [div_le_one (by exact_mod_cast hN)]
  exact_mod_cast (by omega : max 1 (min i N) ≤ N)

theorem menuB_ge_one {N : ℕ} (hN : 0 < N) (j : ℕ) : 1 ≤ menuB N j := by
  unfold menuB
  rw [le_div_iff₀ (by exact_mod_cast hN), one_mul]
  exact_mod_cast (le_max_left N j)

theorem menu_shape {N : ℕ} (hN : 0 < N) (i j : ℕ) :
    (((menuA N i : ℚ) : ℝ), ((menuB N j : ℚ) : ℝ)) ∈ Mix.ShapeDom :=
  ⟨(by exact_mod_cast menuA_pos hN i : (0:ℝ) < (menuA N i : ℚ)),
    (by exact_mod_cast menuA_le_one hN i : ((menuA N i : ℚ) : ℝ) ≤ 1),
    (by exact_mod_cast menuB_ge_one hN j : (1:ℝ) ≤ (menuB N j : ℚ))⟩

theorem menuB_pos {N : ℕ} (hN : 0 < N) (j : ℕ) : 0 < menuB N j :=
  lt_of_lt_of_le one_pos (menuB_ge_one hN j)

/-- The tile of grid point `(i,j)`. -/
def menuTile {N : ℕ} (hN : 0 < N) (ε : ℝ) (hε : 0 < ε) (i j : ℕ) : SelectorArenaMenuAction :=
  Classical.choose (Mix.mixTile_exists (menuA N i) (menuB N j) (menuA_pos hN i) (menuB_pos hN j)
    _ le_rfl ε hε).2.2

theorem menuTile_spec {N : ℕ} (hN : 0 < N) (ε : ℝ) (hε : 0 < ε) (i j : ℕ) :
    let t := menuTile hN ε hε i j
    1 < t.inner ∧
    (t.rank : ℝ) ≤ (t.inner : ℝ)^(matrixCurve ((menuA N i : ℚ) : ℝ) 1 ((menuB N j : ℚ) : ℝ)+ε) ∧
    t.rows*t.inner ≤ t.rank ∧ t.inner*t.cols ≤ t.rank ∧ t.rows*t.cols ≤ t.rank ∧
    (t.rows : ℝ) = (t.inner : ℝ)^((menuA N i : ℚ) : ℝ) ∧
    (t.cols : ℝ) = (t.inner : ℝ)^((menuB N j : ℚ) : ℝ) := by
  intro t
  have H := Mix.mixTile_exists (menuA N i) (menuB N j) (menuA_pos hN i) (menuB_pos hN j)
    _ le_rfl ε hε
  have hR : (SelectorCurveShape.ofRational (menuA N i) (menuB N j)
      (matrixCurve ((menuA N i : ℚ) : ℝ) 1 ((menuB N j : ℚ) : ℝ))).Realizes ε t :=
    Classical.choose_spec H.2.2
  obtain ⟨hr, hc, -⟩ := H
  have hi : 0 < (SelectorCurveShape.ofRational (menuA N i) (menuB N j)
      (matrixCurve ((menuA N i : ℚ) : ℝ) 1 ((menuB N j : ℚ) : ℝ))).inner :=
    Nat.mul_pos (menuA N i).den_pos (menuB N j).den_pos
  have hi' : (0:ℝ) < (SelectorCurveShape.ofRational (menuA N i) (menuB N j)
      (matrixCurve ((menuA N i : ℚ) : ℝ) 1 ((menuB N j : ℚ) : ℝ))).inner := by exact_mod_cast hi
  obtain ⟨h1, h2, h3⟩ := SelectorCurveShape.Realizes.dims_rpow hR hi
  obtain ⟨n, hn, -, -, -, hrank, hl, hm, ho⟩ := hR
  refine ⟨h1, hrank, hl, hm, ho, ?_, ?_⟩
  · rw [h2, hr, mul_div_assoc, div_self hi'.ne', mul_one]
  · rw [h3, hc, mul_div_assoc, div_self hi'.ne', mul_one]

theorem menu_grid_facts {N : ℕ} (hN : 0 < N) (ε : ℝ) (_hε : 0 < ε) (i j : ℕ) :
    (0:ℝ) < (menuA N i : ℚ) ∧ ((menuA N i : ℚ) : ℝ) ≤ 1 ∧ (1:ℝ) ≤ (menuB N j : ℚ) ∧
    0 ≤ Mix.mixPhi (menuA N i : ℚ) (menuB N j : ℚ) ∧
    Mix.mixPhi (menuA N i : ℚ) (menuB N j : ℚ) ≤ 1/4 ∧
    matrixCurve ((menuA N i : ℚ) : ℝ) 1 ((menuB N j : ℚ) : ℝ)+ε-(menuB N j : ℚ)-1 =
      Mix.mixPhi (menuA N i : ℚ) (menuB N j : ℚ)+ε ∧
    matrixCurve ((menuA N i : ℚ) : ℝ) 1 ((menuB N j : ℚ) : ℝ)+ε-(menuB N j : ℚ)-(menuA N i : ℚ) =
      1-(menuA N i : ℚ)+Mix.mixPhi (menuA N i : ℚ) (menuB N j : ℚ)+ε := by
  obtain ⟨h0, h1, h2⟩ := menu_shape hN i j
  have e := Mix.menu_curve_eq _ _ (menu_shape hN i j)
  refine ⟨h0, h1, h2, Mix.mixPhi_nonneg _ _ h0 h2, Mix.mixPhi_le _ _ h0 h1 h2, ?_, ?_⟩ <;>
    rw [e] <;> ring

/-- The key exponent of grid point `(i,j,l)`, gated so that every entry's column range fits
the cap (`H2MMenu.hZb`); dominating entries are never gated. -/
def menuZ (N : ℕ) (ε : ℝ) (j l : ℕ) : ℝ :=
  if (l : ℝ)/N*((menuB N j : ℚ) : ℝ)+2*ε ≤ menuCap then (l : ℝ)/N else 0

theorem menuZ_nonneg (N : ℕ) (ε : ℝ) (j l : ℕ) : 0 ≤ menuZ N ε j l := by
  unfold menuZ; split_ifs <;> positivity

/-- Entry and tile at grid point `(i,j,l)`. -/
def menuCell (Cs : ℝ) (hCs : 0 ≤ Cs) {N : ℕ} (hN : 0 < N) (ε : ℝ) (hε : 0 < ε) (i j l : ℕ) :
    H2MRate × SelectorArenaMenuAction :=
  ({ base :=
      { i := (menuTile hN ε hε i j).rows, k := (menuTile hN ε hε i j).inner,
        j := (menuTile hN ε hε i j).cols, rank := (menuTile hN ε hε i j).rank,
        a := (menuA N i : ℚ), b := (menuB N j : ℚ),
        W := matrixCurve ((menuA N i : ℚ) : ℝ) 1 ((menuB N j : ℚ) : ℝ)+ε,
        Z := menuZ N ε j l,
        B := savedHighProductStartupBudget-menuZ N ε j l*
          (matrixCurve ((menuA N i : ℚ) : ℝ) 1 ((menuB N j : ℚ) : ℝ)+ε-(menuB N j : ℚ)-1)-menuCap,
        R := savedHighSparseReadBudget-menuZ N ε j l*
          (matrixCurve ((menuA N i : ℚ) : ℝ) 1 ((menuB N j : ℚ) : ℝ)+ε-(menuB N j : ℚ)-
            (menuA N i : ℚ))-menuCap,
        U := menuCap, δ := 1/10^11, Cs := Cs, rate := savedHighSparseReadBudget, rowC := 0, N := 0,
        hk := (menuTile_spec hN ε hε i j).1
        hZ := menuZ_nonneg N ε j l
        hδ := by norm_num
        hδcap := by norm_num
        ha := (menu_grid_facts hN ε hε i j).1.le
        hb := by linarith [(menu_grid_facts hN ε hε i j).2.2.1]
        hW := by
          obtain ⟨h0, -, h2, h3, -, h5, -⟩ := menu_grid_facts hN ε hε i j
          linarith
        hs := by
          obtain ⟨-, -, -, h3, -, h5, -⟩ := menu_grid_facts hN ε hε i j
          rw [h5]; linarith
        hr := by
          obtain ⟨-, h1, -, h3, -, -, h6⟩ := menu_grid_facts hN ε hε i j
          rw [h6]; linarith
        hLeft := (menuTile_spec hN ε hε i j).2.2.1
        hRight := (menuTile_spec hN ε hε i j).2.2.2.1
        hOut := (menuTile_spec hN ε hε i j).2.2.2.2.1
        hRank := (menuTile_spec hN ε hε i j).2.1
        hCs := hCs
        hRowC := le_rfl
        hRate := le_rfl
        hStartPos := by linarith [menu_budgets_nonneg.1]
        hReadPos := by linarith [menu_budgets_nonneg.2.1]
        hStart := by linarith
        hRead := by linarith }
     σ := 1/10^11, hσ := by norm_num, hcap := by norm_num }, menuTile hN ε hε i j)

theorem menuCell_dom (Cs : ℝ) (hCs : 0 ≤ Cs) {N : ℕ} (hN : 0 < N) (ε : ℝ) (hε : 0 < ε)
    (i j l : ℕ) :
    (menuCell Cs hCs hN ε hε i j l).1.base.Z = menuZ N ε j l ∧
    (menuCell Cs hCs hN ε hε i j l).1.base.b = (menuB N j : ℚ) ∧
    menuCap+(menuCell Cs hCs hN ε hε i j l).1.base.B+(menuCell Cs hCs hN ε hε i j l).1.σ =
      savedHighProductStartupBudget-menuZ N ε j l*(Mix.mixPhi (menuA N i : ℚ) (menuB N j : ℚ)+ε)+
        1/10^11 ∧
    menuCap+(menuCell Cs hCs hN ε hε i j l).1.base.R+(menuCell Cs hCs hN ε hε i j l).1.σ =
      savedHighSparseReadBudget-menuZ N ε j l*
        (1-(menuA N i : ℚ)+Mix.mixPhi (menuA N i : ℚ) (menuB N j : ℚ)+ε)+1/10^11 := by
  obtain ⟨-, -, -, -, -, h5, h6⟩ := menu_grid_facts hN ε hε i j
  refine ⟨rfl, rfl, ?_, ?_⟩
  · show menuCap+(savedHighProductStartupBudget-menuZ N ε j l*
      (matrixCurve ((menuA N i : ℚ) : ℝ) 1 ((menuB N j : ℚ) : ℝ)+ε-(menuB N j : ℚ)-1)-menuCap)+
      1/10^11 = _
    rw [h5]; ring
  · show menuCap+(savedHighSparseReadBudget-menuZ N ε j l*
      (matrixCurve ((menuA N i : ℚ) : ℝ) 1 ((menuB N j : ℚ) : ℝ)+ε-(menuB N j : ℚ)-
        (menuA N i : ℚ))-menuCap)+1/10^11 = _
    rw [h6]; ring

/-! ### The grid as a list -/

def menuIdx (N J i j l : ℕ) : ℕ := i+(N+1)*(j+(J+1)*l)

theorem menuIdx_dec (N J i j l : ℕ) (hi : i ≤ N) (hj : j ≤ J) :
    menuIdx N J i j l % (N+1) = i ∧ (menuIdx N J i j l/(N+1)) % (J+1) = j ∧
      menuIdx N J i j l/(N+1)/(J+1) = l := by
  unfold menuIdx
  have h1 : (i+(N+1)*(j+(J+1)*l))/(N+1) = j+(J+1)*l := by
    rw [Nat.add_mul_div_left _ _ (Nat.succ_pos N), Nat.div_eq_of_lt (by omega), zero_add]
  have h2 : (j+(J+1)*l)/(J+1) = l := by
    rw [Nat.add_mul_div_left _ _ (Nat.succ_pos J), Nat.div_eq_of_lt (by omega), zero_add]
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  · rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  · rw [h1, h2]

theorem menuIdx_lt (N J L i j l : ℕ) (hi : i ≤ N) (hj : j ≤ J) (hl : l ≤ L) :
    menuIdx N J i j l < (N+1)*((J+1)*(L+1)) := by
  unfold menuIdx
  have hl' : (J+1)*l ≤ (J+1)*L := Nat.mul_le_mul_left _ hl
  have h1 : j+(J+1)*l+1 ≤ (J+1)*(L+1) := by rw [Nat.mul_succ]; omega
  have hm : (N+1)*(j+(J+1)*l+1) ≤ (N+1)*((J+1)*(L+1)) := Nat.mul_le_mul_left _ h1
  rw [Nat.mul_succ] at hm
  omega

def menuCells (Cs : ℝ) (hCs : 0 ≤ Cs) {N : ℕ} (hN : 0 < N) (ε : ℝ) (hε : 0 < ε) (J L : ℕ) :
    List (H2MRate × SelectorArenaMenuAction) :=
  List.ofFn fun x : Fin ((N+1)*((J+1)*(L+1))) =>
    menuCell Cs hCs hN ε hε (x.1 % (N+1)) ((x.1/(N+1)) % (J+1)) (x.1/(N+1)/(J+1))

theorem menuCap_pos : 0 < menuCap :=
  lt_of_lt_of_le (by linarith [menu_budgets_nonneg.2.2] : (0:ℝ) < menuBk+1/10^10) menu_cap_gap

theorem menuZ_mul_lt {N : ℕ} (ε : ℝ) (hε : 0 < ε) (j l : ℕ) :
    menuZ N ε j l*((menuB N j : ℚ) : ℝ) < menuCap := by
  unfold menuZ
  split_ifs with h
  · linarith
  · simpa using menuCap_pos

/-- The menu. -/
def menuMenu (Cs : ℝ) (hCs : 0 ≤ Cs) {N : ℕ} (hN : 0 < N) (ε : ℝ) (hε : 0 < ε)
    (hε1 : ε ≤ 1/10^12) (J L : ℕ) : H2MMenu where
  entries := (menuCells Cs hCs hN ε hε J L).map Prod.fst
  U := menuCap
  N := 0
  rate := savedHighSparseReadBudget+4*ε
  rowC := 1
  hU := by
    intro e he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
    obtain ⟨y, rfl⟩ := List.mem_ofFn.1 hx
    rfl
  hRate := by linarith
  hReserve := by
    intro e he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
    obtain ⟨y, rfl⟩ := List.mem_ofFn.1 hx
    show (1:ℝ)/10^11+2*(1/10^11)+(savedHighSparseReadBudget+4*ε-savedHighSparseReadBudget) ≤ 1/10^10
    norm_num
    linarith
  hRowC := one_pos
  tiles := (menuCells Cs hCs hN ε hε J L).map Prod.snd
  hTiles := by
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro x hx
    obtain ⟨y, rfl⟩ := List.mem_ofFn.1 hx
    obtain ⟨-, -, -, -, -, h6, h7⟩ := menuTile_spec hN ε hε ((y : ℕ) % (N+1)) ((y/(N+1)) % (J+1))
    exact ⟨rfl, rfl, rfl, rfl, h6, h7⟩
  hUcap := le_rfl
  hZb := by
    intro e he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
    obtain ⟨y, rfl⟩ := List.mem_ofFn.1 hx
    exact menuZ_mul_lt ε hε _ _
  hJunk := by
    intro h
    simp only [List.get_eq_getElem, List.getElem_map, menuCells, List.getElem_ofFn,
      Nat.zero_mod, Nat.zero_div]
    rw [(menuCell_dom Cs hCs hN ε hε 0 0 0).2.2.1]
    have hz : menuZ N ε 0 0 = 0 := by unfold menuZ; split_ifs <;> simp
    rw [hz]
    have := menu_budgets_nonneg.1
    norm_num
    linarith
  hNonempty := by
    intro h
    have := congrArg List.length h
    simp [menuCells] at this
  hδmin := by
    intro e he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
    obtain ⟨y, rfl⟩ := List.mem_ofFn.1 hx
    show (1:ℝ)/10^11 ≤ 1/10^11
    exact le_rfl

theorem menuMenu_length (Cs : ℝ) (hCs : 0 ≤ Cs) {N : ℕ} (hN : 0 < N) (ε : ℝ) (hε : 0 < ε)
    (hε1 : ε ≤ 1/10^12) (J L : ℕ) :
    (menuMenu Cs hCs hN ε hε hε1 J L).entries.length = (N+1)*((J+1)*(L+1)) := by
  simp only [menuMenu, menuCells, List.length_map, List.length_ofFn]

theorem menuMenu_get (Cs : ℝ) (hCs : 0 ≤ Cs) {N : ℕ} (hN : 0 < N) (ε : ℝ) (hε : 0 < ε)
    (hε1 : ε ≤ 1/10^12) (J L n : ℕ) (h : n < (menuMenu Cs hCs hN ε hε hε1 J L).entries.length) :
    (menuMenu Cs hCs hN ε hε hε1 J L).entries.get ⟨n, h⟩ =
      (menuCell Cs hCs hN ε hε (n % (N+1)) ((n/(N+1)) % (J+1)) (n/(N+1)/(J+1))).1 := by
  simp only [menuMenu, menuCells, List.get_eq_getElem, List.getElem_map, List.getElem_ofFn]

/-- The entry index of a class: grid point below `a`, above `k`, above `Z+2ε`. -/
def menuEntryOf (N J L : ℕ) (ε : ℝ) (r : ClassRate) : ℕ :=
  menuIdx N J (min (if 0 < r.Z then ⌊r.a*N⌋₊ else N) N)
    (min (if 0 < r.Z then ⌈r.k*N⌉₊ else N) J) (min ⌈(r.Z+2*ε)*N⌉₊ L)

/-- The real arithmetic of domination. -/
theorem menu_dom_core (Z table route S1 S2 S3 ae be φe Ze ε ν Zmax kmax Bt Bq Bk σ cap : ℝ)
    (hZ0 : 0 ≤ Z) (hS2 : 0 ≤ S2)
    (hT : table+S1 ≤ Bt+2*ε) (hR : route+S2 ≤ Bq+2*ε) (hK : S3 ≤ Bk+2*ε)
    (hZe1 : Z+2*ε ≤ Ze) (hZe2 : Ze ≤ Z+2*ε+ν) (hν0 : 0 ≤ ν) (hν : ν ≤ ε) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) (hφ0 : 0 ≤ φe) (hφ1 : φe ≤ 1/4) (ha0 : 0 < ae) (ha1 : ae ≤ 1) (hb1 : 1 ≤ be)
    (F4 : Z*φe ≤ S1) (F5 : Z*(1-ae+φe) ≤ S2+Z*ν) (F6 : Z*be ≤ S3+Z*ν) (F7 : be ≤ kmax+1)
    (F8 : Z ≤ Zmax) (hσ : (2*Zmax+11)*ε ≤ σ) (hcap : Bk+(Zmax+3*kmax+10)*ε ≤ cap) :
    Ze*(φe+ε)+table+2*ε ≤ Bt+σ ∧ Ze*(1-ae+φe+ε)+route+2*ε ≤ Bq+σ ∧ Ze*be+2*ε ≤ cap ∧
      route+2*ε ≤ Bq+4*ε := by
  have hd0 : 0 ≤ Ze-Z := by linarith
  have hd1 : Ze-Z ≤ 3*ε := by linarith
  have hZm : 0 ≤ Zmax := hZ0.trans F8
  have p1 : (Ze-Z)*(φe+ε) ≤ (3*ε)*(5/4) :=
    mul_le_mul hd1 (by linarith) (by linarith) (by linarith)
  have p2 : Z*ε ≤ Zmax*ε := mul_le_mul_of_nonneg_right F8 hε0.le
  have p3 : (Ze-Z)*(1-ae+φe+ε) ≤ (3*ε)*(9/4) :=
    mul_le_mul hd1 (by linarith) (by linarith) (by linarith)
  have p4 : Z*ν ≤ Zmax*ε := mul_le_mul F8 hν hν0 hZm
  have p5 : (Ze-Z)*be ≤ (3*ε)*(kmax+1) := mul_le_mul hd1 F7 (by linarith) (by linarith)
  have e1 : Ze*(φe+ε) = Z*φe+Z*ε+(Ze-Z)*(φe+ε) := by ring
  have e2 : Ze*(1-ae+φe+ε) = Z*(1-ae+φe)+Z*ε+(Ze-Z)*(1-ae+φe+ε) := by ring
  have e3 : Ze*be = Z*be+(Ze-Z)*be := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e1]; nlinarith
  · rw [e2]; nlinarith
  · rw [e3]; nlinarith
  · linarith



end
end APSPResearch.Frontier


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / C6: the pass charge

On charged parameter lists `[n,U,s,p]`, `walshHostTrialModulus_bounds` (with `ε = 10^-14`) gives
`n^phase ≤ p ≤ n^(phase+ε)` and `p ≤ n`, so the list is eventually `h2Regular` (the `g` term
vanishes) and `phase ≤ h2Phase ≤ phase+ε`. Both saved exponents are affine in the phase with
slope at most `2` (`c6_startup_slope`, `c6_read_slope`), so the envelope costs at most
`n^(e(phase)+1/(4·10^12)+2ε)`. The width term is `⌈n/s⌉n²·runs ≤ 2n^(3-b₀)·25(ℓ+1)` with
`3-b₀ ≤ e_read` (`savedHighSparseRowsExponent_le_read`). The `(ℓ+1)³` polylog factor costs
`n^(3ε)`. Total slack used: `1/(4·10^12)+5·10^-14 < 1/(2·10^12)`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem c6_startup_slope (x y : ℝ) (hxy : x ≤ y) :
    savedHighProductPerTrialStartupExponent y ≤ savedHighProductPerTrialStartupExponent x+2*(y-x) := by
  have h := (PriceTreeReplay.replayBudgets_spec (4460277595135337/10^17) (10107/1000)
    (8024864471460624/10^17) (299135195/10^8) savedBudgetDecrease (by norm_num) (by norm_num)
    (by norm_num)).1
  simp only [savedHighProductPerTrialStartupExponent, savedFullFoldPhaseSavings, List.get_eq_getElem,
    List.getElem_cons_succ, List.getElem_cons_zero]
  set st := (((PriceTreeReplay.replayBudgets (4460277595135337/10^17) (10107/1000)
    (8024864471460624/10^17) (299135195/10^8) savedBudgetDecrease)[0]?.getD 0 : ℚ) : ℝ) with hst
  set g := PriceTreeReplay.realPrimeGain (10107/1000 : ℚ) (8024864471460624/10^17 : ℚ)
  have hd : (0 : ℝ) ≤ (3-((299135195/10^8 : ℚ) : ℝ)+3/10^10)/(2*((4460277595135337/10^17 : ℚ) : ℝ))+
      ((savedBudgetDecrease : ℚ) : ℝ) := by norm_num [savedBudgetDecrease]
  have hsg : st ≤ g := by push_cast at h hd ⊢; linarith
  nlinarith

theorem c6_read_slope (x y : ℝ) (hxy : x ≤ y) :
    savedHighSparsePerTrialReadExponent y ≤ savedHighSparsePerTrialReadExponent x+2*(y-x) := by
  simp only [savedHighSparsePerTrialReadExponent, savedFullFoldPhaseSavings, List.get_eq_getElem,
    List.getElem_cons_succ, List.getElem_cons_zero]
  have hr : (((PriceTreeReplay.replayBudgets (4460277595135337/10^17) (10107/1000)
      (8024864471460624/10^17) (299135195/10^8) savedBudgetDecrease)[1]?.getD 0 : ℚ) : ℝ) ≤ 1 := by
    norm_num [PriceTreeReplay.replayBudgets, savedBudgetDecrease]
  nlinarith

theorem c6_four_pow_clog_le (m : ℕ) (hm : 1 ≤ m) : 4^(Nat.clog 4 m) ≤ 4*m := by
  rcases Nat.lt_or_ge 1 m with h | h
  · have h1 := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 4) h
    have h2 : 1 ≤ Nat.clog 4 m := Nat.clog_pos (by norm_num) h
    have : 4^(Nat.clog 4 m) = 4*4^(Nat.clog 4 m).pred := by
      rw [← pow_succ']; congr 1; exact (Nat.succ_pred_eq_of_pos h2).symm
    omega
  · have : m = 1 := by omega
    subst this
    simp

theorem c6_natLog_succ_le_rpow {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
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

/-- The pass clock, in naturals: everything is `(ℓ+1)³` times a linear form in the clock and the
block count. -/
theorem c6_nat_bound (pairC K W ℓ E Q M : ℕ) (hM : M ≤ ℓ+1) :
    pairC*(ℓ+1)^2*(K*(E+1)+(K*(E+1)*(43*(W*(ℓ+2)+1)+143+4*1083)+4)+
        (30*(Q*(2*(M+(⌈(10107/1000 : ℝ)*((M : ℕ) : ℝ)⌉₊-M))+1))+30)+200) ≤
      pairC*(ℓ+1)^3*(K*(E+1)*(86*W+4519)+750*Q+234) := by
  have hc : ⌈(10107/1000 : ℝ)*((M : ℕ) : ℝ)⌉₊ ≤ 11*M := by
    apply Nat.ceil_le.mpr
    push_cast
    have : (0 : ℝ) ≤ M := by positivity
    linarith
  have hruns : 2*(M+(⌈(10107/1000 : ℝ)*((M : ℕ) : ℝ)⌉₊-M))+1 ≤ 25*(ℓ+1) := by omega
  have hwid : Q*(2*(M+(⌈(10107/1000 : ℝ)*((M : ℕ) : ℝ)⌉₊-M))+1) ≤ Q*(25*(ℓ+1)) :=
    Nat.mul_le_mul_left _ hruns
  generalize Q*(2*(M+(⌈(10107/1000 : ℝ)*((M : ℕ) : ℝ)⌉₊-M))+1) = wid at hwid
  generalize K*(E+1) = T
  have hW : W*(ℓ+2) ≤ 2*W*(ℓ+1) := by nlinarith
  have hin : T+(T*(43*(W*(ℓ+2)+1)+143+4*1083)+4)+(30*wid+30)+200 ≤
      (ℓ+1)*(T*(86*W+4519)+750*Q+234) := by
    have h1 : T*(43*(W*(ℓ+2)+1)+143+4*1083) ≤ T*(86*W*(ℓ+1)+4518) :=
      Nat.mul_le_mul_left _ (by nlinarith)
    have h2 : T*(86*W*(ℓ+1)+4518)+T ≤ (ℓ+1)*(T*(86*W+4519)) := by
      have : 4519 ≤ 4519*(ℓ+1) := by nlinarith
      have : T*4519 ≤ T*(4519*(ℓ+1)) := Nat.mul_le_mul_left _ this
      nlinarith
    have h3 : 30*wid ≤ (ℓ+1)*(750*Q) := by nlinarith
    have h4 : 234 ≤ (ℓ+1)*234 := by nlinarith
    nlinarith
  calc _ ≤ pairC*(ℓ+1)^2*((ℓ+1)*(T*(86*W+4519)+750*Q+234)) := Nat.mul_le_mul_left _ hin
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
theorem frontierH2_C6_charge_done : stub_pi% @APSPResearch.Frontier.frontierH2_C6_charge.stmt := by
  intro pairC K W N g threshold inflation degree hT hI
  let ε : ℝ := 1/10^14
  let A : ℝ := 2/ε+1
  let C2 : ℝ := (3+(degree : ℝ)*A)*((K : ℝ)*(86*(W : ℝ)+4519))+1734
  let K' : ℝ := (pairC : ℝ)*A^3*C2
  have hA : 0 ≤ A := by positivity
  have hK' : 0 ≤ K' := by positivity
  have hHost := walshHostTrialModulus_bounds threshold inflation degree hT hI (ε := ε)
    (by norm_num [ε]) (by norm_num [ε])
  refine ⟨K',hK',?_⟩
  filter_upwards [hHost,eventually_ge_atTop (max N 2)] with n hHost hn
  intro U hU hD s floor factors hLen hPool hRun phase
  obtain ⟨hlo,hhi,hpn⟩ := hHost U hU hD factors hLen hPool
  have hn1 : 1 ≤ n := le_trans (by omega) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hNn : N ≤ n := le_trans (le_max_left _ _) hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn1R : (1 : ℝ) < n := by exact_mod_cast hn2
  have hn0 : (0 : ℝ) < n := by linarith
  have hphase : 0 ≤ phase := by
    change 0 ≤ fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds*(factors.length : ℝ)
    unfold fullFoldWitnessBlockExponent; positivity
  have hphaseB : phase ≤ fullFoldWitnessBlockExponent := by
    change fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds*(factors.length : ℝ) ≤ _
    calc _ ≤ fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds*(fullFoldWitnessPrimeRounds : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hLen)
            (by norm_num [fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds])
      _ = _ := by norm_num [fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds]
  obtain ⟨_,_,hs1,hsn⟩ := fullFoldWitnessBlock_bounds hn1
  set p := factors.prod with hpdef
  have hp1 : 1 ≤ p := by
    have h1 : (1 : ℝ) ≤ (n : ℝ)^phase := Real.one_le_rpow hnR hphase
    exact_mod_cast h1.trans hlo
  have hp2 : 2 ≤ p := by omega
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  -- regularity
  have hReg : h2Regular N [n,U,s,p] := by
    refine ⟨hNn,?_,hp2,?_⟩
    · exact (rfl : s = s)
    change (p : ℝ) ≤ (n : ℝ)^(fullFoldWitnessBlockExponent+1/10^14)
    refine hhi.trans (Real.rpow_le_rpow_of_exponent_le hnR ?_)
    norm_num [ε] at hphaseB ⊢; linarith
  -- the real phase
  have hφlo : phase ≤ h2Phase [n,U,s,p] :=
    (Real.le_logb_iff_rpow_le hn1R hp0).mpr hlo
  have hφhi : h2Phase [n,U,s,p] ≤ phase+ε :=
    (Real.logb_le_iff_le_rpow hn1R hp0).mpr hhi
  set φ := h2Phase [n,U,s,p] with hφdef
  let es := savedHighProductPerTrialStartupExponent phase
  let er := savedHighSparsePerTrialReadExponent phase
  let η : ℝ := 1/(2*10^12)
  let Ys := (n : ℝ)^(es+η)
  let Yr := (n : ℝ)^(er+η)
  have hrows := savedHighSparseRowsExponent_le_read phase hphase
  have hbpos : (0 : ℝ) ≤ 3-fullFoldWitnessBlockExponent := by
    unfold fullFoldWitnessBlockExponent; norm_num
  -- the residue term
  have hUterm : (h2EnvU [n,U,s,p] : ℝ) ≤ (degree : ℝ)*A*(n : ℝ)^(er+(η-3/10^14)) := by
    have hdeg : 1 ≤ degree := by
      rcases Nat.eq_zero_or_pos degree with h | h
      · subst h; simp at hD; omega
      · exact h
    have hlog : Nat.log 2 (U+1)+1 ≤ (Nat.log 2 n+1)*degree := by
      have h1 : U+1 ≤ n^degree := by omega
      have h2 : n^degree < 2^((Nat.log 2 n+1)*degree) := by
        rw [pow_mul]
        exact Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by norm_num) n) (by omega)
      have := Nat.log_lt_of_lt_pow (by omega) (lt_of_le_of_lt h1 h2)
      omega
    have hlogR : ((Nat.log 2 (U+1) : ℕ) : ℝ)+1 ≤ (degree : ℝ)*(A*(n : ℝ)^ε) := by
      have h1 : ((Nat.log 2 (U+1) : ℕ) : ℝ)+1 ≤ (((Nat.log 2 n : ℕ) : ℝ)+1)*(degree : ℝ) := by
        exact_mod_cast hlog
      have h2 : ((Nat.log 2 n : ℕ) : ℝ)+1 ≤ A*(n : ℝ)^ε :=
        c6_natLog_succ_le_rpow hn1 (show (0 : ℝ) < ε by norm_num [ε])
      have h3 : (0 : ℝ) ≤ degree := by positivity
      have h4 := mul_le_mul_of_nonneg_right h2 h3
      linarith
    have hpow : (n : ℝ)^(2 : ℝ)*(n : ℝ)^ε ≤ (n : ℝ)^(er+(η-3/10^14)) := by
      rw [← Real.rpow_add hn0]
      apply Real.rpow_le_rpow_of_exponent_le hnR
      simp only [er,η,ε]; norm_num [fullFoldWitnessBlockExponent] at hrows ⊢; linarith
    have hU' : (h2EnvU [n,U,s,p] : ℝ) = (n : ℝ)^(2 : ℝ)*(((Nat.log 2 (U+1) : ℕ) : ℝ)+1) := by
      rw [Real.rpow_two]
      simp only [h2EnvU, parN, parU]
      push_cast
      simp
    rw [hU']
    have hn2R : (0 : ℝ) ≤ (n : ℝ)^(2 : ℝ) := by positivity
    calc (n : ℝ)^(2 : ℝ)*(((Nat.log 2 (U+1) : ℕ) : ℝ)+1) ≤ (n : ℝ)^(2 : ℝ)*((degree : ℝ)*(A*(n : ℝ)^ε)) :=
          mul_le_mul_of_nonneg_left hlogR hn2R
      _ = (degree : ℝ)*A*((n : ℝ)^(2 : ℝ)*(n : ℝ)^ε) := by ring
      _ ≤ (degree : ℝ)*A*(n : ℝ)^(er+(η-3/10^14)) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
  -- the envelope
  have hEnv : (h2Env [n,U,s,p] : ℝ) ≤ (n : ℝ)^(es+(η-3/10^14))+(1+(degree : ℝ)*A)*(n : ℝ)^(er+(η-3/10^14))+1 := by
    have hs' := c6_startup_slope phase φ hφlo
    have hr' := c6_read_slope phase φ hφlo
    have h1 : (n : ℝ)^(savedHighProductPerTrialStartupExponent φ+h2EnvSlack) ≤
        (n : ℝ)^(es+(η-3/10^14)) := by
      apply Real.rpow_le_rpow_of_exponent_le hnR
      simp only [es,η,h2EnvSlack]; norm_num [ε] at hφhi ⊢; linarith
    have h2 : (n : ℝ)^(savedHighSparsePerTrialReadExponent φ+h2EnvSlack) ≤
        (n : ℝ)^(er+(η-3/10^14)) := by
      apply Real.rpow_le_rpow_of_exponent_le hnR
      simp only [er,η,h2EnvSlack]; norm_num [ε] at hφhi ⊢; linarith
    have hc := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (n : ℝ)^(savedHighProductPerTrialStartupExponent φ+h2EnvSlack)+
      (n : ℝ)^(savedHighSparsePerTrialReadExponent φ+h2EnvSlack) by positivity)
    have hpN : parN [n,U,s,p] = n := rfl
    unfold h2Env
    rw [← hφdef, hpN]
    push_cast
    linarith [hUterm]
  -- the block count
  have hQ : (((n+s-1)/s*(n*n) : ℕ) : ℝ) ≤ 2*(n : ℝ)^(er+(η-3/10^14)) := by
    have h := selectorWitnessBlockMajorRequests_le hn1
    have he : (n+s-1)/s*(n*n) = walshNativeBlockCount n (fullFoldWitnessBlock n)*n*n := by
      unfold walshNativeBlockCount; ring
    rw [he]
    have h' := Real.rpow_le_rpow_of_exponent_le hnR
      (show 3-fullFoldWitnessBlockExponent ≤ er+(η-3/10^14) by
        simp only [er,η]; norm_num at hrows ⊢; linarith)
    linarith
  have hY1 : (1 : ℝ) ≤ (n : ℝ)^(er+(η-3/10^14)) := by
    apply Real.one_le_rpow hnR
    simp only [er,η]; norm_num at hrows hbpos ⊢; linarith
  -- the mid bound
  let ℓ := Nat.log 2 n
  have hMl : h2Mid [n,U,s,p] ≤ ℓ+1 := by
    change Nat.clog 4 (s*p) ≤ ℓ+1
    have hsp : 1 ≤ s*p := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    have hM4 := c6_four_pow_clog_le _ hsp
    have h1 : n < 2^(ℓ+1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have h2 : n*n < 4^(ℓ+1) := by
      calc n*n < 2^(ℓ+1)*2^(ℓ+1) := Nat.mul_lt_mul'' h1 h1
        _ = 4^(ℓ+1) := by rw [← mul_pow]; norm_num
    have h3 : 4^(Nat.clog 4 (s*p)) < 4^(ℓ+2) := by
      calc 4^(Nat.clog 4 (s*p)) ≤ 4*(s*p) := hM4
        _ ≤ 4*(n*n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hsn hpn)
        _ < 4*4^(ℓ+1) := by omega
        _ = 4^(ℓ+2) := by ring
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 4)).mp h3
    omega
  -- the natural-number shape
  have hshape := c6_nat_bound pairC K W ℓ (h2Env [n,U,s,p]) ((n+s-1)/s*(n*n)) (h2Mid [n,U,s,p]) hMl
  have hclock : h2Clock K N g [n,U,s,p] = K*(h2Env [n,U,s,p]+1) := by
    simp only [h2Clock, hReg, ↓reduceIte, add_zero]
  have hsum : (∑ b ∈ Finset.range (pairC*(Nat.log 2 (parN [n,U,s,p])+1)^2),
      (h2Clock K N g [n,U,s,p]+h2RunTime (h2WMax W [n,U,s,p]) (h2Clock K N g [n,U,s,p])+
        h2BackTime (h2WidthMax [n,U,s,p])+200)) ≤
      pairC*(ℓ+1)^3*(K*(h2Env [n,U,s,p]+1)*(86*W+4519)+750*((n+s-1)/s*(n*n))+234) := by
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul, hclock]
    exact hshape
  -- to the reals
  have hL : ((ℓ : ℕ) : ℝ)+1 ≤ A*(n : ℝ)^ε := c6_natLog_succ_le_rpow hn1 (by norm_num [ε])
  have hL3 : (((ℓ : ℕ) : ℝ)+1)^3 ≤ A^3*(n : ℝ)^(3/10^14 : ℝ) := by
    calc (((ℓ : ℕ) : ℝ)+1)^3 ≤ (A*(n : ℝ)^ε)^3 := pow_le_pow_left₀ (by positivity) hL 3
      _ = A^3*(n : ℝ)^(3/10^14 : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ)^ε), ← Real.rpow_mul hn0.le]
        norm_num [ε]
  generalize h2Env [n,U,s,p] = En at hsum hEnv
  generalize (n+s-1)/s*(n*n) = Qn at hsum hQ
  have hcast := (Nat.cast_le (α := ℝ)).mpr hsum
  refine hcast.trans ?_
  push_cast
  set E : ℝ := (En : ℝ)
  set Q : ℝ := (Qn : ℝ)
  set Zs := (n : ℝ)^(es+(η-3/10^14))
  set Zr := (n : ℝ)^(er+(η-3/10^14))
  have hZs : 0 ≤ Zs := by positivity
  have hE0 : 0 ≤ E := by positivity
  have hQ0 : 0 ≤ Q := by positivity
  have hbr : (K : ℝ)*(E+1)*(86*(W : ℝ)+4519)+750*Q+234 ≤ C2*(Zs+Zr) := by
    have hKc : (0 : ℝ) ≤ (K : ℝ)*(86*(W : ℝ)+4519) := by positivity
    have hdA : (0 : ℝ) ≤ (degree : ℝ)*A := by positivity
    have hE1 : E+1 ≤ Zs+(3+(degree : ℝ)*A)*Zr := by nlinarith
    have h1 : (K : ℝ)*(E+1)*(86*(W : ℝ)+4519) ≤
        (K : ℝ)*(86*(W : ℝ)+4519)*(Zs+(3+(degree : ℝ)*A)*Zr) := by
      have := mul_le_mul_of_nonneg_left hE1 hKc
      linarith
    have h2 : 0 ≤ (2+(degree : ℝ)*A)*((K : ℝ)*(86*(W : ℝ)+4519))*Zs := by positivity
    simp only [C2]
    nlinarith
  have hsplit : (n : ℝ)^(3/10^14 : ℝ)*Zs = Ys ∧ (n : ℝ)^(3/10^14 : ℝ)*Zr = Yr := by
    constructor <;>
    · rw [← Real.rpow_add hn0]; congr 1; ring
  have hStart : 0 ≤ K'*Ys := by positivity
  have hLpos : (0 : ℝ) ≤ (((ℓ : ℕ) : ℝ)+1)^3 := by positivity
  calc (pairC : ℝ)*(((ℓ : ℕ) : ℝ)+1)^3*((K : ℝ)*(E+1)*(86*(W : ℝ)+4519)+750*Q+234) ≤
      (pairC : ℝ)*(A^3*(n : ℝ)^(3/10^14 : ℝ))*(C2*(Zs+Zr)) := by gcongr
    _ = K'*((n : ℝ)^(3/10^14 : ℝ)*Zs)+K'*((n : ℝ)^(3/10^14 : ℝ)*Zr) := by simp only [K']; ring
    _ = K'*Ys+K'*Yr := by rw [hsplit.1,hsplit.2]

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2-bank prep: the small parts

Discharged here: `frontierL2P_crop` (B2), `frontierL2P_cyclicSplit` (B2), `frontierL2P_packed` (B1),
`frontierL2P_charge`
(B4-ledger) and `frontierL2P_transfer` (B1).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## P-crop -/

theorem l2_card_le_sum_inter {L : ℕ} {Region : Type*} [DecidableEq Region]
    (regions : Finset Region) (sites : Region → Finset (Fin L))
    (hCover : ∀ i : Fin L, ∃ r ∈ regions, i ∈ sites r) (S : Finset (Fin L)) :
    S.card ≤ ∑ r ∈ regions, (S ∩ sites r).card := by
  have hsub : S ⊆ regions.biUnion (fun r => S ∩ sites r) := by
    intro i hi
    obtain ⟨r,hr,hir⟩ := hCover i
    exact Finset.mem_biUnion.mpr ⟨r,hr,Finset.mem_inter.mpr ⟨hi,hir⟩⟩
  exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

theorem frontierL2P_crop_done : stub_pi% @frontierL2P_crop.stmt := by
  intro R _ L Region _ regions sites capN capO cN cO _hDisj hCover hN hO operand
  funext word
  unfold highWalshCrop walshRegionalCrop
  by_cases h : ∀ r ∈ regions, (alignedNormalRare word.1 ∩ sites r).card ≤ capN r ∧
      (alignedOppositeRare word.2 ∩ sites r).card ≤ capO r
  · have h1 : (alignedNormalRare word.1).card ≤ cN :=
      (l2_card_le_sum_inter regions sites hCover _).trans
        ((Finset.sum_le_sum fun r hr => (h r hr).1).trans hN)
    have h2 : (alignedOppositeRare word.2).card ≤ cO :=
      (l2_card_le_sum_inter regions sites hCover _).trans
        ((Finset.sum_le_sum fun r hr => (h r hr).2).trans hO)
    simp [h1,h2]
  · simp [h]


/-! ## P-cyclicSplit -/

theorem frontierL2P_cyclicSplit_done : stub_pi% @frontierL2P_cyclicSplit.stmt := by
  intro M k W _ hW Region _ regions sites capL capR hDisj hCover hL hR left right QL QR normalL normalR
    signsL signsR side channel
  have hCropL := frontierL2P_crop_done regions sites capL capR (M/2) (M/2) hDisj hCover hL hR left
  have hCropR := frontierL2P_crop_done regions sites capR capL (M/2) (M/2) hDisj hCover hR hL right
  cases side
  · have hRead := selectorLowCyclicCroppedChannel_read hW false (M/2)
      (walshRegionalCrop regions sites capL capR left)
      (binaryLocatorIndex M k QL) (binaryLocatorIndex M k QR) channel
      (Sum.elim (fun j => (normalL j,signsL j)) (fun j => (normalR j,signsR j)))
    rw [hCropL] at hRead
    dsimp only at hRead ⊢
    simp only [Bool.false_eq_true,↓reduceIte]
    rw [hRead,lowRunChannelRoot_contract]
    rfl
  · have hRead := selectorLowCyclicCroppedChannel_read hW true (M/2)
      (walshRegionalCrop regions sites capR capL right)
      (binaryLocatorIndex M k QR) (binaryLocatorIndex M k QL) channel
      (Sum.elim (fun j => (normalR j,signsR j)) (fun j => (normalL j,signsL j)))
    rw [hCropR] at hRead
    dsimp only at hRead ⊢
    simp only [↓reduceIte]
    rw [hRead,lowRunChannelRoot_contract]
    rfl

/-! ## P-packed -/

theorem frontierL2P_packed_done : stub_pi% @frontierL2P_packed.stmt := by
  intro pairC x _ hp plan hGood
  have hAct (j : ℕ) : l2Active x hp plan j ≤ selectorLowFullFoldCutoff (mid x hp) := by
    unfold l2Active; omega
  have hSum : l2Packed x hp plan ≤ 2*(l2Jobs x hp plan*selectorLowFullFoldCutoff (mid x hp)) := by
    unfold l2Packed selectorLowRaggedPrefix
    have := Finset.sum_le_sum (s := Finset.range (l2Jobs x hp plan)) (fun j _ => hAct j)
    simp only [Finset.sum_const,Finset.card_range,smul_eq_mul] at this
    omega
  have hT : plan.shiftsL.length*plan.shiftsR.length ≤ pairC*(Nat.log 2 x.n+1)^2 := hGood.2.2.1
  have hCopies : l2Copies x hp plan ≤ lowChannelCount (mid x hp)*(pairC*(Nat.log 2 x.n+1)^2) := by
    unfold l2Copies selectorLowChannelCardPrefix
    rw [lowRunSite_card]
    exact Nat.mul_le_mul_left _ hT
  refine hSum.trans ?_
  change 2*(slabWidth x hp*l2Copies x hp plan*selectorLowFullFoldCutoff (mid x hp)) ≤
    2*(slabWidth x hp*(lowChannelCount (mid x hp)*(pairC*(Nat.log 2 x.n+1)^2)))*
      selectorLowFullFoldCutoff (mid x hp)
  have := Nat.mul_le_mul_left (slabWidth x hp) hCopies
  have := Nat.mul_le_mul_right (selectorLowFullFoldCutoff (mid x hp)) this
  nlinarith

/-! ## P-charge -/

theorem l2WidthMax_le_env (pairC : ℕ) (pars : List ℕ) :
    h2BackTime (l2WidthMax pairC pars) ≤ lowEnvelope (1620*(pairC+1)+34) pars := by
  set M := h2Mid pars
  set u := (parN pars+parS pars-1)/parS pars*(parN pars*parN pars)
  set L := Nat.log 2 (parN pars)+M+1
  set chan := lowChannelCount M
  have hL : 1 ≤ L := by omega
  have hchan : 1 ≤ chan := lowChannelCount_pos M
  have hruns : 2*(M+(⌈(10107/1000 : ℝ)*((M : ℕ) : ℝ)⌉₊-M))+1 ≤ 27*L := by
    have := outer_le M; omega
  have hw : selectorLowFullFoldCutoff M ≤ L := (selectorLowFullFoldCutoff_le M).trans (by omega)
  have hlog : (Nat.log 2 (parN pars)+1)^2 ≤ L^2 := Nat.pow_le_pow_left (by omega) 2
  have hW : l2WidthMax pairC pars ≤ 54*(pairC+1)*(u*(L^4*chan)) := by
    unfold l2WidthMax h2WidthMax
    change 2*(u*(2*(M+(⌈(10107/1000 : ℝ)*((M : ℕ) : ℝ)⌉₊-M))+1)*(chan*(pairC*(Nat.log 2 (parN pars)+1)^2)))*
      selectorLowFullFoldCutoff M ≤ _
    calc 2*(u*(2*(M+(⌈(10107/1000 : ℝ)*((M : ℕ) : ℝ)⌉₊-M))+1)*(chan*(pairC*(Nat.log 2 (parN pars)+1)^2)))*
          selectorLowFullFoldCutoff M ≤ 2*(u*(27*L)*(chan*(pairC*L^2)))*L := by gcongr
      _ = 54*pairC*(u*(L^4*chan)) := by ring
      _ ≤ 54*(pairC+1)*(u*(L^4*chan)) := by gcongr; omega
  have hEnv : lowEnvelope (1620*(pairC+1)+34) pars =
      (1620*(pairC+1)+34)*((u+1)*(L^(1620*(pairC+1)+34)*chan)) := rfl
  rw [hEnv]
  unfold h2BackTime
  have hpow : L^4 ≤ L^(1620*(pairC+1)+34) := Nat.pow_le_pow_right hL (by omega)
  have h1 : u*(L^4*chan) ≤ (u+1)*(L^(1620*(pairC+1)+34)*chan) := by gcongr; omega
  have h2 : 1 ≤ (u+1)*(L^(1620*(pairC+1)+34)*chan) :=
    Nat.mul_pos (by omega) (Nat.mul_pos (Nat.pow_pos hL) hchan)
  nlinarith

theorem frontierL2P_charge_done : stub_pi% @frontierL2P_charge.stmt := by
  intro pairC K W N g
  have hC6 := frontierH2_C6_charge_done 1 K W N g
  refine (hC6.add (frontierL2_envelopeCharge_done (1620*(pairC+1)+34))).mono (fun pars => ?_)
  have hB := l2WidthMax_le_env pairC pars
  have hS : h2Clock K N g pars+h2RunTime (h2WMax W pars) (h2Clock K N g pars)+
    h2BackTime (h2WidthMax pars)+200 ≤ ∑ b ∈ Finset.range (1*(Nat.log 2 (parN pars)+1)^2),
      (h2Clock K N g pars+h2RunTime (h2WMax W pars) (h2Clock K N g pars)+
        h2BackTime (h2WidthMax pars)+200) := by
    rw [Finset.sum_const,Finset.card_range,smul_eq_mul]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  show _ ≤ _
  omega

/-! ## P-transfer -/

theorem l2RaggedValue_target (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) {j : ℕ} (hj : j < l2Jobs x hp plan) (side : Bool) {i : ℕ}
    (hi : i < l2Active x hp plan j) :
    l2RaggedValue x hp hn source plan (selectorLowRaggedTarget (l2Active x hp plan) j side i) =
      l2Read x hp hn source plan j side i := by
  classical
  set A := l2Active x hp plan
  set T := selectorLowRaggedTarget A
  set Rd := l2Read x hp hn source plan
  have key : ∀ j' ∈ Finset.range (l2Jobs x hp plan), ∀ side' : Bool, ∀ i' ∈ Finset.range (A j'),
      (if T j' side' i' = T j side i then Rd j' side' i' else 0) =
        if j' = j ∧ side' = side ∧ i' = i then Rd j side i else 0 := by
    intro j' _ side' i' hi'
    by_cases heq : T j' side' i' = T j side i
    · obtain ⟨rfl,rfl,rfl⟩ := selectorLowRaggedTarget_inj A (Finset.mem_range.mp hi') hi heq
      simp
    · simp only [heq,↓reduceIte]
      rw [eq_comm,ite_eq_right_iff]
      rintro ⟨rfl,rfl,rfl⟩
      exact (heq rfl).elim
  unfold l2RaggedValue
  rw [Finset.sum_congr rfl fun j' hj' => Finset.sum_congr rfl fun side' _ =>
    Finset.sum_congr rfl fun i' hi' => key j' hj' side' i' hi']
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj)]
  · rw [Fintype.sum_eq_single side]
    · rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)]
      · simp
      · intro i' _ hne; simp [hne]
    · intro side' hne; simp [hne]
  · intro j' _ hne; simp [hne]

theorem frontierL2P_transfer_done : stub_pi% @frontierL2P_transfer.stmt := by
  intro x _ hp hn source plan lim mem live hdr ragged lengths rec h mem' live' hLive hAgree hVal
  obtain ⟨h1,h2,h3,h4,h5,hSeg,hHdrLive,hRagLive,hLenLive,hLen,hHdrRec,hLenRec,hApH,hApL⟩ := h
  have hSame (z : ℕ) (hz : z < rec) (hout : Apart ragged (l2Packed x hp plan) z 1) : mem' z = mem z :=
    hAgree z hz (by rcases hout with h | h <;> omega)
  refine ⟨h1,h2,h3,h4,h5,?_,fun i a b => hLive (hHdrLive i a b),fun i a b => hLive (hRagLive i a b),
    fun i a b => hLive (hLenLive i a b),?_,?_⟩
  · intro i hi
    have hi7 : i < 7 := by simpa [oracleLightLowWorkspaceHeader] using hi
    rw [hSame (hdr+i) (by omega) (by rcases hApH with h | h <;> [left; right] <;> omega)]
    exact hSeg i hi
  · intro j hj
    have hj' : j < l2Jobs x hp plan := hj
    rw [hSame (lengths+j) (by omega) (by rcases hApL with h | h <;> [left; right] <;> omega)]
    exact hLen j hj
  · intro j hj side i hi
    have hj' : j < l2Jobs x hp plan := hj
    have hi' : i < l2Active x hp plan j := hi
    have hlt : selectorLowRaggedTarget (l2Active x hp plan) j side i < l2Packed x hp plan :=
      (selectorLowRaggedTarget_lt_end _ j side hi').trans_le
        (selectorLowRaggedPrefix_mono _ (show j+1 ≤ l2Jobs x hp plan by exact hj'))
    show mem' (ragged+selectorLowRaggedTarget (l2Active x hp plan) j side i) =
      l2Read x hp hn source plan j side i
    rw [hVal _ hlt,l2RaggedValue_target x hp hn source plan hj' side hi']

/-! ## Composition with the discharged parts -/

theorem L2BBuilt.ready' {pairC : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {lim : Limits} {mem : ℕ → ℤ} {live : Set ℤ}
    {stop rec wMax steps : ℕ} (hGood : PlanGood x hp plan pairC)
    (h : L2BBuilt x hp hn source plan lim mem live stop rec wMax steps) :
    L2BReady x hp hn source plan lim mem live stop rec wMax steps
      (l2WidthMax pairC (foldedScratchOracleTask.pars x)) := by
  obtain ⟨hdr,ragged,lengths,hStopHdr,hStopRag,hRagRec,hSeg,hRecLive,hZero,hLay,hTiles⟩ := h
  have hRagLive : oracleLightDenseSpan live ragged (l2Packed x hp plan) := hLay.2.2.2.2.2.2.2.1
  exact ⟨hdr,ragged,lengths,l2Packed x hp plan,l2RaggedValue x hp hn source plan,hStopHdr,hStopRag,
    hRagRec,frontierL2P_packed_done pairC x hp plan hGood,hSeg,hRecLive,hZero,hRagLive,
    frontierL2P_transfer_done hLay,hTiles.tileReady⟩

/-- (glue) The builder gives the preparation, with the discharged charge, packed and transfer. -/
def L2BBuilder.toPrep' {ps : PlanStage} (B : L2BBuilder ps) : L2BPrep ps where
  lib := B.lib
  entry := B.entry
  time := h2Clock B.K B.N B.g
  wMax := h2WMax B.W
  steps := h2Clock B.K B.N B.g
  widthMax := l2WidthMax ps.pairC
  need := B.need
  need_poly := B.need_poly
  charge := frontierL2P_charge_done ps.pairC B.K B.W B.N B.g
  spec base P hInst lim d x _ hp hn source mem live fr plan stop hIn hOk := by
    obtain ⟨body,hBody,out,t,live',rec,ht,hExec,hRet,hKeep,hBuilt⟩ :=
      B.spec base P hInst lim d x hp hn source mem live fr plan stop hIn hOk
    exact ⟨body,hBody,out,t,live',rec,ht,hExec,hRet,hKeep,hBuilt.ready' hIn.2.2.1⟩


end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 builder, B4 math: the ragged width bound inside the H2 envelope

`l2WidthMax = O(polylog)·h2WidthMax·lowChannelCount`, with `h2WidthMax ≤ n^{3-b}·polylog` and
`lowChannelCount M ≤ (M+1)·(4^M)^ψ ≤ polylog·n^{(b+phase)ψ}` (`lowChannelCount_le`). The read
slot has exponent `3-b+(b+phase)·reads+10⁻¹³ ≤ readExp` with `ψ ≤ reads`
(`lowEntropy_le_readBudget`), and the polylog costs `n^{5·10⁻¹⁴}`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

set_option maxHeartbeats 2000000 in
theorem l2Width_main (pairC : ℕ) : ∃ C N : ℕ, ∀ pars, h2Regular N pars →
    l2WidthMax pairC pars ≤ C*(h2Env pars+1) := by
  let ψ := binomialEntropy 1 (8024864471460624/10^17 : ℝ)
  let b := fullFoldWitnessBlockExponent
  let ε₁ : ℝ := 1/10^14
  let A : ℝ := 2*(2/ε₁+1)
  let K : ℝ := 54*((pairC : ℝ)+1)*2*A^5*8
  have hψ0 : 0 ≤ ψ := lowEntropy_nonneg
  have hψ1 : ψ ≤ 1 := lowEntropy_le_one
  have hε₁ : 0 < ε₁ := by norm_num [ε₁]
  have hA : 0 ≤ A := by positivity
  have hK : 0 ≤ K := by positivity
  refine ⟨⌈K⌉₊,2,fun pars hReg => ?_⟩
  obtain ⟨hN,hs,hp2,hpb⟩ := hReg
  set n := parN pars with hn
  set s := parS pars with hsdef
  set p := parP pars with hpdef
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn1R : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨_,hsHi,hs1,hsn⟩ := fullFoldWitnessBlock_bounds hn1
  rw [← hs] at hsHi hs1 hsn
  have hb : 0 ≤ b := by unfold b fullFoldWitnessBlockExponent; positivity
  have hb0 : fullFoldWitnessBlockExponent+1/10^14 ≤ 1 := by
    unfold fullFoldWitnessBlockExponent; norm_num
  have hpn : p ≤ n := by
    have h1 : (p : ℝ) ≤ n := hpb.trans (by
      calc (n : ℝ)^(fullFoldWitnessBlockExponent+1/10^14) ≤ (n : ℝ)^(1:ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hnR hb0
        _ = n := Real.rpow_one _)
    exact_mod_cast h1
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hφ : 0 ≤ h2Phase pars := by
    unfold h2Phase
    exact Real.logb_nonneg hn1R (by exact_mod_cast (show 1 ≤ p by omega))
  have hpφ : (p : ℝ) = (n : ℝ)^(h2Phase pars) := by
    unfold h2Phase
    exact (Real.rpow_logb hn0 hn1R.ne' hp0).symm
  set φ := h2Phase pars with hφdef
  set M := h2Mid pars with hMdef
  set u := (n+s-1)/s*(n*n) with hudef
  set ℓ := Nat.log 2 n with hℓ
  set L := ℓ+M+1 with hLdef
  set chan := lowChannelCount M with hchandef
  have hsp : 1 ≤ s*p := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hM4 : 4^M ≤ 4*(s*p) := four_pow_clog_le _ hsp
  have hMl : M ≤ ℓ+1 := by
    have h1 : n < 2^(ℓ+1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have h2 : n*n < 4^(ℓ+1) := by
      calc n*n < 2^(ℓ+1)*2^(ℓ+1) := Nat.mul_lt_mul'' h1 h1
        _ = 4^(ℓ+1) := by rw [← mul_pow]; norm_num
    have h3 : 4^M < 4^(ℓ+2) := by
      calc 4^M ≤ 4*(s*p) := hM4
        _ ≤ 4*(n*n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hsn hpn)
        _ < 4*4^(ℓ+1) := by omega
        _ = 4^(ℓ+2) := by ring
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 4)).mp h3
    omega
  -- the natural bound (as in `l2WidthMax_le_env`)
  have hruns : 2*(M+(⌈(10107/1000 : ℝ)*((M : ℕ) : ℝ)⌉₊-M))+1 ≤ 27*L := by
    have := outer_le M; omega
  have hw : selectorLowFullFoldCutoff M ≤ L := (selectorLowFullFoldCutoff_le M).trans (by omega)
  have hlog : (ℓ+1)^2 ≤ L^2 := Nat.pow_le_pow_left (by omega) 2
  have hW : l2WidthMax pairC pars ≤ 54*(pairC+1)*(u*(L^4*chan)) := by
    unfold l2WidthMax h2WidthMax
    change 2*(u*(2*(M+(⌈(10107/1000 : ℝ)*((M : ℕ) : ℝ)⌉₊-M))+1)*(chan*(pairC*(ℓ+1)^2)))*
      selectorLowFullFoldCutoff M ≤ _
    calc 2*(u*(2*(M+(⌈(10107/1000 : ℝ)*((M : ℕ) : ℝ)⌉₊-M))+1)*(chan*(pairC*(ℓ+1)^2)))*
          selectorLowFullFoldCutoff M ≤ 2*(u*(27*L)*(chan*(pairC*L^2)))*L := by gcongr
      _ = 54*pairC*(u*(L^4*chan)) := by ring
      _ ≤ 54*(pairC+1)*(u*(L^4*chan)) := by gcongr; omega
  -- real bounds on the three factors
  have hu : (u : ℝ) ≤ 2*(n : ℝ)^(3-b) := by
    have h := selectorWitnessBlockMajorRequests_le hn1
    have he : u = walshNativeBlockCount n (fullFoldWitnessBlock n)*n*n := by
      rw [hudef]; unfold walshNativeBlockCount; rw [hs]; ring
    rw [he]; exact h
  have hL : (L : ℝ) ≤ A*(n : ℝ)^ε₁ := by
    have h := natLog_succ_le_rpow hn1 hε₁
    have h2 : (L : ℝ) ≤ 2*(((ℓ : ℕ) : ℝ)+1) := by
      have : L ≤ 2*(ℓ+1) := by omega
      exact_mod_cast this
    calc _ ≤ 2*(((ℓ : ℕ) : ℝ)+1) := h2
      _ ≤ 2*((2/ε₁+1)*(n : ℝ)^ε₁) := by gcongr
      _ = _ := by ring
  have hVol : ((2 : ℝ)^(2*M))^ψ ≤ 8*(n : ℝ)^((b+φ)*ψ) := by
    have h1 : (2 : ℝ)^(2*M) ≤ 8*(n : ℝ)^(b+φ) := by
      have e1 : (2 : ℝ)^(2*M) = ((4^M : ℕ) : ℝ) := by push_cast; rw [pow_mul]; norm_num
      have h4 : ((4^M : ℕ) : ℝ) ≤ 4*((s : ℝ)*(p : ℝ)) := by exact_mod_cast hM4
      rw [e1]
      calc _ ≤ 4*((s : ℝ)*(p : ℝ)) := h4
        _ ≤ 4*((2*(n : ℝ)^b)*(n : ℝ)^φ) := by rw [hpφ]; gcongr
        _ = 8*(n : ℝ)^(b+φ) := by rw [Real.rpow_add hn0]; ring
    have h8 : (8 : ℝ)^ψ ≤ 8 := by
      calc (8 : ℝ)^ψ ≤ (8 : ℝ)^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hψ1
        _ = 8 := Real.rpow_one _
    calc ((2 : ℝ)^(2*M))^ψ ≤ (8*(n : ℝ)^(b+φ))^ψ := Real.rpow_le_rpow (by positivity) h1 hψ0
      _ = (8 : ℝ)^ψ*(n : ℝ)^((b+φ)*ψ) := by
          rw [Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_mul hn0.le]
      _ ≤ 8*(n : ℝ)^((b+φ)*ψ) := by gcongr
  have hChan : (chan : ℝ) ≤ (L : ℝ)*(8*(n : ℝ)^((b+φ)*ψ)) := by
    have h := lowChannelCount_le M
    have hw' : (selectorLowFullFoldCutoff M : ℝ) ≤ (L : ℝ) := by exact_mod_cast hw
    calc _ ≤ _ := h
      _ ≤ _ := by gcongr
  -- assemble
  let X := 3-b+(b+φ)*ψ+5*ε₁
  have hReal : (l2WidthMax pairC pars : ℝ) ≤ K*(n : ℝ)^X := by
    have hW' : (l2WidthMax pairC pars : ℝ) ≤ 54*((pairC : ℝ)+1)*((u : ℝ)*((L : ℝ)^4*(chan : ℝ))) := by
      exact_mod_cast hW
    have hL4 : (L : ℝ)^4 ≤ (A*(n : ℝ)^ε₁)^4 := pow_le_pow_left₀ (by positivity) hL 4
    calc (l2WidthMax pairC pars : ℝ) ≤ 54*((pairC : ℝ)+1)*((u : ℝ)*((L : ℝ)^4*(chan : ℝ))) := hW'
      _ ≤ 54*((pairC : ℝ)+1)*((2*(n : ℝ)^(3-b))*((A*(n : ℝ)^ε₁)^4*
            ((A*(n : ℝ)^ε₁)*(8*(n : ℝ)^((b+φ)*ψ))))) := by
          gcongr
          exact hChan.trans (by gcongr)
      _ = K*(n : ℝ)^X := by
          have e2 : (n : ℝ)^X = (n : ℝ)^(3-b)*(((n : ℝ)^ε₁)^(4+1)*(n : ℝ)^((b+φ)*ψ)) := by
            rw [← Real.rpow_mul_natCast hn0.le,← Real.rpow_add hn0,← Real.rpow_add hn0]
            congr 1
            simp only [X]; push_cast; ring
          rw [e2]
          simp only [K]
          ring
  have hExp : X ≤ savedHighSparsePerTrialReadExponent φ+h2EnvSlack := by
    have h := savedHighSparseIncidenceExponent_le_read φ ψ (1/10^13) hφ
      lowEntropy_le_readBudget le_rfl
    simp only [savedHighSparseIncidenceExponent] at h
    simp only [X,ε₁,h2EnvSlack,b]
    norm_num at h ⊢
    linarith
  have hEnv : (n : ℝ)^(savedHighSparsePerTrialReadExponent φ+h2EnvSlack) ≤ (h2Env pars : ℝ) := by
    refine le_trans ?_ (h2Env_ceil_le _)
    refine le_trans ?_ (Nat.le_ceil _)
    have : (0 : ℝ) ≤ (parN pars : ℝ)^(savedHighProductPerTrialStartupExponent (h2Phase pars)+h2EnvSlack) := by
      positivity
    linarith
  have hfin : (l2WidthMax pairC pars : ℝ) ≤ (⌈K⌉₊ : ℝ)*((h2Env pars : ℝ)+1) := by
    have h1 : (l2WidthMax pairC pars : ℝ) ≤ K*(h2Env pars : ℝ) :=
      hReal.trans (mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow_of_exponent_le hnR hExp).trans hEnv) hK)
    have h2 : K ≤ (⌈K⌉₊ : ℝ) := Nat.le_ceil K
    have h0 : (0 : ℝ) ≤ (h2Env pars : ℝ) := by positivity
    nlinarith
  exact_mod_cast hfin

theorem frontierL2Bd_widthEnv_done : stub_pi% @APSPResearch.Frontier.frontierL2Bd_widthEnv.stmt :=
  l2Width_main

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 builder, B1 clock: the polylog envelope

`l2LayEnv j pars = (u+1)·(L^j·#channels)` with `u = ⌈n/s⌉·n²`, `L = log₂ n+M+1`, is inside the H2
envelope for every fixed `j` (`l2LayEnv_le`). This is the bound of `frontierL2Bd_widthEnv_done`
with `j` log factors: each costs `n^{10⁻¹⁴/(j+1)}`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- Requests `⌈n/s⌉·n²` read off the parameters. -/
def l2Req (pars : List ℕ) : ℕ := (parN pars+parS pars-1)/parS pars*(parN pars*parN pars)

/-- The polylog `log₂ n+M+1`. -/
def l2Lg (pars : List ℕ) : ℕ := Nat.log 2 (parN pars)+h2Mid pars+1

/-- The envelope form `(u+1)·L^j·#channels`. -/
def l2LayEnv (j : ℕ) (pars : List ℕ) : ℕ :=
  (l2Req pars+1)*(l2Lg pars^j*lowChannelCount (h2Mid pars))

set_option maxHeartbeats 2000000 in
theorem l2LayEnv_le (j : ℕ) : ∃ C N : ℕ, ∀ pars, h2Regular N pars →
    l2LayEnv j pars ≤ C*(h2Env pars+1) := by
  let ψ := binomialEntropy 1 (8024864471460624/10^17 : ℝ)
  let b := fullFoldWitnessBlockExponent
  let ε₁ : ℝ := 1/(10^14*((j : ℝ)+1))
  let A : ℝ := 2*(2/ε₁+1)
  let K : ℝ := 3*A^(j+1)*8
  have hψ0 : 0 ≤ ψ := lowEntropy_nonneg
  have hψ1 : ψ ≤ 1 := lowEntropy_le_one
  have hε₁ : 0 < ε₁ := by positivity
  have hA : 0 ≤ A := by positivity
  have hK : 0 ≤ K := by positivity
  refine ⟨⌈K⌉₊,2,fun pars hReg => ?_⟩
  obtain ⟨hN,hs,hp2,hpb⟩ := hReg
  set n := parN pars with hn
  set s := parS pars with hsdef
  set p := parP pars with hpdef
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn1R : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨_,hsHi,hs1,hsn⟩ := fullFoldWitnessBlock_bounds hn1
  rw [← hs] at hsHi hs1 hsn
  have hb : 0 ≤ b := by unfold b fullFoldWitnessBlockExponent; positivity
  have hb0 : fullFoldWitnessBlockExponent+1/10^14 ≤ 1 := by
    unfold fullFoldWitnessBlockExponent; norm_num
  have hpn : p ≤ n := by
    have h1 : (p : ℝ) ≤ n := hpb.trans (by
      calc (n : ℝ)^(fullFoldWitnessBlockExponent+1/10^14) ≤ (n : ℝ)^(1:ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hnR hb0
        _ = n := Real.rpow_one _)
    exact_mod_cast h1
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hφ : 0 ≤ h2Phase pars := by
    unfold h2Phase
    exact Real.logb_nonneg hn1R (by exact_mod_cast (show 1 ≤ p by omega))
  have hpφ : (p : ℝ) = (n : ℝ)^(h2Phase pars) := by
    unfold h2Phase
    exact (Real.rpow_logb hn0 hn1R.ne' hp0).symm
  set φ := h2Phase pars with hφdef
  set M := h2Mid pars with hMdef
  set u := l2Req pars with hudef
  set ℓ := Nat.log 2 n with hℓ
  set L := l2Lg pars with hLdef
  have hLe : L = ℓ+M+1 := rfl
  set chan := lowChannelCount M with hchandef
  have hsp : 1 ≤ s*p := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hM4 : 4^M ≤ 4*(s*p) := four_pow_clog_le _ hsp
  have hMl : M ≤ ℓ+1 := by
    have h1 : n < 2^(ℓ+1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have h2 : n*n < 4^(ℓ+1) := by
      calc n*n < 2^(ℓ+1)*2^(ℓ+1) := Nat.mul_lt_mul'' h1 h1
        _ = 4^(ℓ+1) := by rw [← mul_pow]; norm_num
    have h3 : 4^M < 4^(ℓ+2) := by
      calc 4^M ≤ 4*(s*p) := hM4
        _ ≤ 4*(n*n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hsn hpn)
        _ < 4*4^(ℓ+1) := by omega
        _ = 4^(ℓ+2) := by ring
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 4)).mp h3
    omega
  have hw : selectorLowFullFoldCutoff M ≤ L := (selectorLowFullFoldCutoff_le M).trans (by omega)
  have hu : ((u+1 : ℕ) : ℝ) ≤ 3*(n : ℝ)^(3-b) := by
    have h := selectorWitnessBlockMajorRequests_le hn1
    have he : u = walshNativeBlockCount n (fullFoldWitnessBlock n)*n*n := by
      rw [hudef]; unfold l2Req walshNativeBlockCount; rw [← hn,← hsdef,hs]; ring
    have h1 : (1 : ℝ) ≤ (n : ℝ)^(3-b) := Real.one_le_rpow hnR (by unfold b fullFoldWitnessBlockExponent; norm_num)
    rw [Nat.cast_add,he,Nat.cast_one]
    linarith
  have hL : (L : ℝ) ≤ A*(n : ℝ)^ε₁ := by
    have h := natLog_succ_le_rpow hn1 hε₁
    have h2 : (L : ℝ) ≤ 2*(((ℓ : ℕ) : ℝ)+1) := by
      have : L ≤ 2*(ℓ+1) := by omega
      exact_mod_cast this
    calc _ ≤ 2*(((ℓ : ℕ) : ℝ)+1) := h2
      _ ≤ 2*((2/ε₁+1)*(n : ℝ)^ε₁) := by gcongr
      _ = _ := by ring
  have hVol : ((2 : ℝ)^(2*M))^ψ ≤ 8*(n : ℝ)^((b+φ)*ψ) := by
    have h1 : (2 : ℝ)^(2*M) ≤ 8*(n : ℝ)^(b+φ) := by
      have e1 : (2 : ℝ)^(2*M) = ((4^M : ℕ) : ℝ) := by push_cast; rw [pow_mul]; norm_num
      have h4 : ((4^M : ℕ) : ℝ) ≤ 4*((s : ℝ)*(p : ℝ)) := by exact_mod_cast hM4
      rw [e1]
      calc _ ≤ 4*((s : ℝ)*(p : ℝ)) := h4
        _ ≤ 4*((2*(n : ℝ)^b)*(n : ℝ)^φ) := by rw [hpφ]; gcongr
        _ = 8*(n : ℝ)^(b+φ) := by rw [Real.rpow_add hn0]; ring
    have h8 : (8 : ℝ)^ψ ≤ 8 := by
      calc (8 : ℝ)^ψ ≤ (8 : ℝ)^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hψ1
        _ = 8 := Real.rpow_one _
    calc ((2 : ℝ)^(2*M))^ψ ≤ (8*(n : ℝ)^(b+φ))^ψ := Real.rpow_le_rpow (by positivity) h1 hψ0
      _ = (8 : ℝ)^ψ*(n : ℝ)^((b+φ)*ψ) := by
          rw [Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_mul hn0.le]
      _ ≤ 8*(n : ℝ)^((b+φ)*ψ) := by gcongr
  have hChan : (chan : ℝ) ≤ (L : ℝ)*(8*(n : ℝ)^((b+φ)*ψ)) := by
    have h := lowChannelCount_le M
    have hw' : (selectorLowFullFoldCutoff M : ℝ) ≤ (L : ℝ) := by exact_mod_cast hw
    calc _ ≤ _ := h
      _ ≤ _ := by gcongr
  -- assemble
  let X := 3-b+(b+φ)*ψ+((j : ℝ)+1)*ε₁
  have hReal : (l2LayEnv j pars : ℝ) ≤ K*(n : ℝ)^X := by
    have e0 : l2LayEnv j pars = (u+1)*(L^j*chan) := rfl
    rw [e0]
    have hLj : (L : ℝ)^j ≤ (A*(n : ℝ)^ε₁)^j := pow_le_pow_left₀ (by positivity) hL j
    push_cast
    calc ((u : ℝ)+1)*((L : ℝ)^j*(chan : ℝ)) ≤ (3*(n : ℝ)^(3-b))*((A*(n : ℝ)^ε₁)^j*
            ((A*(n : ℝ)^ε₁)*(8*(n : ℝ)^((b+φ)*ψ)))) := by
          have hu' : (u : ℝ)+1 ≤ 3*(n : ℝ)^(3-b) := by exact_mod_cast hu
          gcongr
          exact hChan.trans (by gcongr)
      _ = K*(n : ℝ)^X := by
          have e2 : (n : ℝ)^X = (n : ℝ)^(3-b)*(((n : ℝ)^ε₁)^(j+1)*(n : ℝ)^((b+φ)*ψ)) := by
            rw [← Real.rpow_mul_natCast hn0.le,← Real.rpow_add hn0,← Real.rpow_add hn0]
            congr 1
            simp only [X]; push_cast; ring
          rw [e2]
          simp only [K]
          ring
  have hExp : X ≤ savedHighSparsePerTrialReadExponent φ+h2EnvSlack := by
    have h := savedHighSparseIncidenceExponent_le_read φ ψ (1/10^13) hφ
      lowEntropy_le_readBudget le_rfl
    simp only [savedHighSparseIncidenceExponent] at h
    have hjε : ((j : ℝ)+1)*ε₁ = 1/10^14 := by
      simp only [ε₁]; field_simp
    simp only [X,hjε,h2EnvSlack,b]
    norm_num at h ⊢
    linarith
  have hEnv : (n : ℝ)^(savedHighSparsePerTrialReadExponent φ+h2EnvSlack) ≤ (h2Env pars : ℝ) := by
    refine le_trans ?_ (h2Env_ceil_le _)
    refine le_trans ?_ (Nat.le_ceil _)
    have : (0 : ℝ) ≤ (parN pars : ℝ)^(savedHighProductPerTrialStartupExponent (h2Phase pars)+h2EnvSlack) := by
      positivity
    linarith
  have hfin : (l2LayEnv j pars : ℝ) ≤ (⌈K⌉₊ : ℝ)*((h2Env pars : ℝ)+1) := by
    have h1 : (l2LayEnv j pars : ℝ) ≤ K*(h2Env pars : ℝ) :=
      hReal.trans (mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow_of_exponent_le hnR hExp).trans hEnv) hK)
    have h2 : K ≤ (⌈K⌉₊ : ℝ) := Nat.le_ceil K
    have h0 : (0 : ℝ) ≤ (h2Env pars : ℝ) := by positivity
    nlinarith
  exact_mod_cast hfin

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, B2: sub-skeleton of `frontierL2W_bank`

`frontierL2W_bank_of` proves `frontierL2W_bank` from the parts below (taken as hypotheses).

## Memory map (from the input frame `[0,r,fr]`; `len = |D|`)

```
fr          : [r', fr+5, len, lay, B]   new plan record `pr = fr` (L2WPlanAt needs `pr+5 ≤ tab`)
fr+5        : copy of the 8·len job table (row pointers etc. still point below fr)
bt          = fr+5+8·len : the len panel pointers `l2wbPtr D bt j`
bt+len      : the padded B panels, one after the other (`l2wbSize = (inner·cols)^depth`)
l2wbEnd     : scratch of the fill, up to f
r' = f      : the bank record [f+5, fr, bt, lay, B]
```

The plan record of the input cannot be reused: `L2WBanked` needs `mem pr = r'` and every cell
below `fr` is kept, so the header and the job table are copied above `fr`.

## Body

```
v3 := M(r+2) ; v5 := M(r+3) ; v6 := M(r+4)        -- len, lay, B
v4 := fr+5+8·v3                                    -- bt
M(fr+1) := fr+5 ; M(fr+2) := v3 ; M(fr+3) := v5 ; M(fr+4) := v6
call copy [M(r+1), fr+5, 8·v3]                     -- the job table
v5 := call alloc [r, bt]              -- pointer table and zeroed panels; returns l2wbEnd
v6 := call fill [r, bt, v5]           -- the B2 bank; returns the free pointer f
M(fr) := f ; M(f) := f+5 ; M(f+1) := fr ; M(f+2) := bt ; M(f+3) := v5 ; M(f+4) := v6
return f
```

## Parts

| part | content | size |
|---|---|---|
| `frontierL2WB_alloc` | native: read the depths, write the panel pointers, zero the padded panels (`fill`) | S/M |
| `frontierL2WB_fill` | native: B2 proper (raw tables, channel roots, cyclic components, outer transform, scatter); time `C·(l2wBankWork+Σ l2wPanelWork+l2wEnvB+1)` | XL |
| `frontierL2WB_cells` | math: `9·len+Σ l2wbSize ≤ polyBound` for good plans | S/M |
| `frontierL2W_bank_of` | glue (this file) | **proved** |
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## Panel geometry -/

/-- The padded `B` panel of a job. -/
def l2wbSize {M k : ℕ} (J : L2WJob M k) : ℕ := (l2wAction.inner*l2wAction.cols)^J.depth

/-- Start of panel `j`: after the `len` pointers and the panels before it. -/
def l2wbPtr {M k : ℕ} (D : List (L2WJob M k)) (bt j : ℕ) : ℕ :=
  bt+D.length+((D.take j).map l2wbSize).sum

/-- End of the panel area. -/
def l2wbEnd {M k : ℕ} (D : List (L2WJob M k)) (bt : ℕ) : ℕ :=
  bt+D.length+(D.map l2wbSize).sum

/-- The pointer table at `bt` and the live panels (the output of alloc). -/
def L2WBTable {M k : ℕ} (D : List (L2WJob M k)) (mem : ℕ → ℤ) (live : Set ℤ) (bt : ℕ) : Prop :=
  oracleLightDenseSpan live bt D.length ∧
  ∀ j : Fin D.length, mem (bt+j.val) = l2wbPtr D bt j.val ∧
    oracleLightDenseSpan live (l2wbPtr D bt j.val) (l2wbSize D[j])

/-- The panels are zero. -/
def L2WBZero {M k : ℕ} (D : List (L2WJob M k)) (mem : ℕ → ℤ) (bt : ℕ) : Prop :=
  ∀ (j : Fin D.length), ∀ i < l2wbSize D[j], mem (l2wbPtr D bt j.val+i) = 0

/-- The panels hold the stored entries (for a good plan). -/
def L2WBFilled (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)
    (plan : Plan x hp) (D : List (L2WJob (mid x hp) (outer x hp))) (mem : ℕ → ℤ) (bt : ℕ) : Prop :=
  ∀ (_ : NeZero (outer x hp)) (hW : l2Win x hp ≤ outer x hp), L2WPlanGood x hp hn source plan hW D →
    ∀ (j : Fin D.length) (c : Fin D[j].depth → Fin l2wAction.inner)
      (v : Fin D[j].depth → Fin l2wAction.cols),
      mem (l2wbPtr D bt j.val+h2QDenseIndex c v) =
        l2wBEntry x hp hn source plan hW D[j] (finFunctionFinEquiv c).val (finFunctionFinEquiv v).val

/-! ## The procedures -/

/-- The allocation procedure, `[r, bt] ↦ l2wbEnd D bt`. It reads the plan at `r` (only the job
count and the depths), writes the pointer table and zeroes the panels. -/
structure L2WBAlloc where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : ℕ
  word : ℕ
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) {M k : ℕ} (D : List (L2WJob M k)) (mem : ℕ → ℤ) (live : Set ℤ)
      (lay B r fr bt : ℕ),
    L2WPlanAt D lay B mem live r fr → fr ≤ bt → d+depth ≤ lim.depth → l2wbEnd D bt ≤ lim.space →
    (lim.space : ℤ) ≤ lim.word → (word : ℤ) ≤ lim.word →
    IMeets lim P (base+entry) d [(r : ℤ),(bt : ℤ)] mem live (C*((D.map l2wPanelWork).sum+1))
      fun ret μ' live' => ret = (l2wbEnd D bt : ℤ) ∧ live ⊆ live' ∧ L2WBTable D μ' live' bt ∧
        L2WBZero D μ' bt ∧ ∀ z, (z < bt ∨ l2wbEnd D bt ≤ z) → μ' z = mem z

/-- The bank envelope: the residues (`h2EnvU`) and one setup-scale pass `n²(log₂ n+1)²` (the
bank prelude recomputes `Γ` and the good catalog with the setup procedures). -/
def l2wEnvB (pars : List ℕ) : ℕ :=
  h2EnvU pars+parN pars^2*(Nat.log 2 (parN pars)+1)^2

theorem l2wEnvB_cheap_le (pars : List ℕ) (hn : 1 ≤ parN pars) (hs : 1 ≤ parS pars) :
    parN pars^2*(Nat.log 2 (parN pars)+1)^2 ≤ l2LayEnv 2 pars := by
  have hu : parN pars*parN pars ≤ l2Req pars := by
    change parN pars*parN pars ≤ (parN pars+parS pars-1)/parS pars*(parN pars*parN pars)
    have : 1 ≤ (parN pars+parS pars-1)/parS pars := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    nlinarith
  have hL : Nat.log 2 (parN pars)+1 ≤ l2Lg pars := by
    unfold l2Lg; omega
  have hc := lowChannelCount_pos (h2Mid pars)
  unfold l2LayEnv
  calc parN pars^2*(Nat.log 2 (parN pars)+1)^2 ≤ (l2Req pars+1)*(l2Lg pars^2*1) := by
        rw [Nat.mul_one,sq]
        exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hL 2)
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)

/-- The bank envelope fits the pass clock. -/
theorem l2wEnvB_clock : ∃ K N : ℕ, ∀ pars,
    l2wEnvB pars ≤ h2Clock K N (fun pars => parN pars^2*(Nat.log 2 (parN pars)+1)^2) pars := by
  obtain ⟨C,N,hC⟩ := l2LayEnv_le 2
  refine ⟨C+1,max N 1,fun pars => ?_⟩
  have hU := h2EnvU_le pars
  unfold l2wEnvB h2Clock
  beta_reduce
  by_cases hr : h2Regular (max N 1) pars
  · rw [if_pos hr]
    have hr' : h2Regular N pars := ⟨le_trans (le_max_left _ _) hr.1,hr.2⟩
    have hn : 1 ≤ parN pars := le_trans (le_max_right _ _) hr.1
    have hs : 1 ≤ parS pars := by rw [hr.2.1]; exact (fullFoldWitnessBlock_bounds hn).2.2.1
    have h1 := l2wEnvB_cheap_le pars hn hs
    have h2 := hC pars hr'
    have : (C+1)*(h2Env pars+1) = C*(h2Env pars+1)+(h2Env pars+1) := by ring
    omega
  · rw [if_neg hr]
    have : (C+1)*(h2Env pars+1) = C*(h2Env pars+1)+(h2Env pars+1) := by ring
    omega

/-- The bank procedure, `[r, bt, e] ↦ f` with `e = l2wbEnd D bt`. Scratch `[e, f)`. -/
structure L2WBFill (ps : PlanStage) where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : List ℕ → ℕ
  depth_poly : ∃ s k : ℕ, ∀ pars, depth pars ≤ polyBound s k pars
  scratch : List ℕ → ℕ
  scratch_poly : ∃ s k : ℕ, ∀ pars, scratch pars ≤ polyBound s k pars
  word : List ℕ → ℕ
  word_poly : ∃ s k : ℕ, ∀ pars, word pars ≤ polyBound s k pars
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (gh : L2Ghost) (mem : ℕ → ℤ) (live : Set ℤ) (r fr bt : ℕ)
      (D : List (L2WJob (mid x hp) (outer x hp))),
    L2LaidAt ps lim x hp source plan gh mem live gh.lay → gh.lay+11 ≤ r →
    L2WPlanOut x hp hn source plan D → L2WPlanAt D gh.lay ((selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card) mem live r fr → fr ≤ bt →
    L2WBTable D mem live bt → L2WBZero D mem bt → d+depth (foldedScratchOracleTask.pars x) ≤ lim.depth →
    l2wbEnd D bt+scratch (foldedScratchOracleTask.pars x) ≤ lim.space →
    (lim.space : ℤ) ≤ lim.word → (word (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word →
    IMeets lim P (base+entry) d [(r : ℤ),(bt : ℤ),(l2wbEnd D bt : ℤ)] mem live
      (C*(l2wBankWork x hp plan+(D.map l2wPanelWork).sum+l2wEnvB (foldedScratchOracleTask.pars x)+1))
      fun ret μ' live' => ∃ f : ℕ, ret = (f : ℤ) ∧ l2wbEnd D bt ≤ f ∧
        f ≤ l2wbEnd D bt+scratch (foldedScratchOracleTask.pars x) ∧ live ⊆ live' ∧
        (∀ z < bt+D.length, μ' z = mem z) ∧
        L2WBFilled x hp hn source plan D μ' bt

/-! ## The parts -/


set_option linter.unusedVariables false in
/-- (fill, native XL) B2 proper. -/
def frontierL2WB_fill.stmt (ps : PlanStage) (_ : Nonempty (L2WBFill ps)) :
    Prop := True

/-- (cells, math S/M) The table copy, the pointers and the padded panels of a good plan take
polynomial space: `|D| ≤ k·#requests`, `depth = clog inner`, `inner ≤ 2^W ≤ poly`. -/
def L2WBCells (pairC : ℕ) : Prop := ∃ s k : ℕ, ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)
    (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (D : List (L2WJob (mid x hp) (outer x hp))),
    PlanGood x hp plan pairC → L2WPlanOut x hp hn source plan D →
    9*D.length+(D.map l2wbSize).sum ≤ polyBound s k (foldedScratchOracleTask.pars x)


/-! ## Geometry lemmas -/

theorem l2wbPtr_add_le {M k : ℕ} (D : List (L2WJob M k)) (bt : ℕ) (j : Fin D.length) :
    l2wbPtr D bt j.val+l2wbSize D[j] ≤ l2wbEnd D bt := by
  unfold l2wbPtr l2wbEnd
  have h : ((D.take (j.val+1)).map l2wbSize).sum ≤ (D.map l2wbSize).sum := by
    conv_rhs => rw [← List.take_append_drop (j.val+1) D]
    rw [List.map_append, List.sum_append]
    omega
  rw [List.take_add_one, List.map_append, List.sum_append, List.getElem?_eq_getElem j.isLt] at h
  simp only [Option.toList_some, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero] at h
  simp only [Fin.getElem_fin] at *
  omega

theorem l2wbPtr_ge {M k : ℕ} (D : List (L2WJob M k)) (bt j : ℕ) : bt+D.length ≤ l2wbPtr D bt j := by
  unfold l2wbPtr; omega

theorem h2QDenseIndex_lt' {a b n : ℕ} (u : Fin n → Fin a) (v : Fin n → Fin b) :
    h2QDenseIndex u v < (a*b)^n := by
  unfold h2QDenseIndex
  have hu := (finFunctionFinEquiv u).isLt
  have hv := (finFunctionFinEquiv v).isLt
  rw [mul_pow]
  calc (finFunctionFinEquiv u).val*b^n+(finFunctionFinEquiv v).val
      < (finFunctionFinEquiv u).val*b^n+b^n := by omega
    _ = ((finFunctionFinEquiv u).val+1)*b^n := by ring
    _ ≤ a^n*b^n := Nat.mul_le_mul_right _ hu

theorem l2wPanelWork_pos {M k : ℕ} (J : L2WJob M k) : 1 ≤ l2wPanelWork J := by
  unfold l2wPanelWork
  have : 1 ≤ (l2wAction.rows*l2wAction.inner)^J.depth := by
    obtain ⟨t,ht,h1,h2,-⟩ := l2wAction_spec
    rw [h1,h2]; exact Nat.one_le_pow _ _ (by positivity)
  omega

theorem l2wPanel_len_le {M k : ℕ} (D : List (L2WJob M k)) :
    D.length ≤ (D.map l2wPanelWork).sum := by
  induction D with
  | nil => simp
  | cons J D ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; have := l2wPanelWork_pos J; omega

/-! ## Transport of the plan -/

theorem l2wPlanAt_transport {M k : ℕ} {D : List (L2WJob M k)} {mem mem' : ℕ → ℤ}
    {live live' : Set ℤ} {lay B r fr : ℕ} (h : L2WPlanAt D lay B mem live r fr)
    (hSame : ∀ z < fr, mem' z = mem z) (hLive : live ⊆ live') :
    L2WPlanAt D lay B mem' live' r fr := by
  obtain ⟨tab,hSeg,hSp,h1,h2,hSpT,hJ⟩ := h
  have sp {a n : ℤ} (h : oracleLightDenseSpan live a n) : oracleLightDenseSpan live' a n :=
    fun i h1 h2 => hLive (h i h1 h2)
  have seg {a : ℕ} {l : List ℤ} (hs : Seg mem a l) (hb : a+l.length ≤ fr) : Seg mem' a l := by
    intro i hi
    rw [hSame _ (by omega)]
    exact hs i hi
  refine ⟨tab,seg hSeg (by simp; omega),sp hSp,h1,h2,sp hSpT,fun j => ?_⟩
  obtain ⟨rp,cp,gp,hS,hR,hC,hG,b1,b2,b3,s1,s2,s3⟩ := hJ j
  have hj := j.isLt
  refine ⟨rp,cp,gp,seg hS (by simp; omega),fun a => ?_,fun b => seg (hC b) ?_,
    seg hG (by simp [l2wGroupWords]; omega),b1,b2,b3,sp s1,sp s2,sp s3⟩
  · rw [hSame _ (by have := a.isLt; omega)]; exact hR a
  · have := b.isLt; simp; omega


/-! ## The body and the library -/

/-- Body, `copy`, the alloc library, the fill library. -/
def l2wbLib {ps : PlanStage} (A : L2WBAlloc) (F : L2WBFill ps) (base : ℕ) : Program :=
  [l2wbBody (base+1) (base+2+A.entry) (base+2+(A.lib (base+2)).length+F.entry), copyBody] ++
    A.lib (base+2) ++ F.lib (base+2+(A.lib (base+2)).length)

theorem l2wbLib_installed {ps : PlanStage} (A : L2WBAlloc) (F : L2WBFill ps) {P : Program}
    {base : ℕ} (h : Installed P base (l2wbLib A F base)) :
    P[base+0]? = some (l2wbBody (base+1) (base+2+A.entry) (base+2+(A.lib (base+2)).length+F.entry)) ∧
    P[base+1]? = some copyBody ∧ Installed P (base+2) (A.lib (base+2)) ∧
    Installed P (base+2+(A.lib (base+2)).length) (F.lib (base+2+(A.lib (base+2)).length)) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [h 0 (by simp [l2wbLib])]; simp [l2wbLib]
  · rw [h 1 (by simp [l2wbLib])]; simp [l2wbLib]
  · intro i hi
    have := h (2+i) (by simp [l2wbLib]; omega)
    rw [← Nat.add_assoc] at this
    rw [this,l2wbLib,List.append_assoc,List.getElem?_append_right (by simp)]
    simp only [List.length_cons,List.length_nil]
    rw [show 2+i-(0+1+1) = i by omega,List.getElem?_append_left hi]
  · intro i hi
    have := h (2+(A.lib (base+2)).length+i) (by simp [l2wbLib]; omega)
    rw [show base+(2+(A.lib (base+2)).length+i) = base+2+(A.lib (base+2)).length+i by omega] at this
    rw [this,l2wbLib,List.getElem?_append_right (by simp; omega)]
    simp only [List.length_append,List.length_cons,List.length_nil]
    congr 1
    omega

/-! ## Clock arithmetic -/

open Classical in
theorem l2wb_clock_combine (C K₁ N₁ K₂ N₂ : ℕ) (g₁ g₂ : List ℕ → ℕ) (pars : List ℕ) :
    C*(h2Clock K₁ N₁ g₁ pars+h2Clock K₂ N₂ g₂ pars+1) ≤
      h2Clock (C*(K₁+K₂+1)) (max N₁ N₂) (fun pars => C*(g₁ pars+g₂ pars+1)) pars := by
  unfold h2Clock
  set e := h2Env pars
  by_cases hr : h2Regular (max N₁ N₂) pars
  · have h1 : h2Regular N₁ pars := ⟨le_trans (le_max_left _ _) hr.1,hr.2⟩
    have h2 : h2Regular N₂ pars := ⟨le_trans (le_max_right _ _) hr.1,hr.2⟩
    rw [if_pos hr,if_pos h1,if_pos h2]
    have : C*(K₁*(e+1)+0+(K₂*(e+1)+0)+1) ≤ C*(K₁+K₂+1)*(e+1) := by
      have : K₁*(e+1)+0+(K₂*(e+1)+0)+1 ≤ (K₁+K₂+1)*(e+1) := by nlinarith
      calc C*(K₁*(e+1)+0+(K₂*(e+1)+0)+1) ≤ C*((K₁+K₂+1)*(e+1)) := Nat.mul_le_mul_left _ this
        _ = _ := by ring
    omega
  · rw [if_neg hr]
    have hg1 : (if h2Regular N₁ pars then 0 else g₁ pars) ≤ g₁ pars := by split <;> omega
    have hg2 : (if h2Regular N₂ pars then 0 else g₂ pars) ≤ g₂ pars := by split <;> omega
    have : K₁*(e+1)+(if h2Regular N₁ pars then 0 else g₁ pars)+
        (K₂*(e+1)+(if h2Regular N₂ pars then 0 else g₂ pars))+1 ≤
        (K₁+K₂+1)*(e+1)+(g₁ pars+g₂ pars+1) := by nlinarith
    calc C*(K₁*(e+1)+(if h2Regular N₁ pars then 0 else g₁ pars)+
          (K₂*(e+1)+(if h2Regular N₂ pars then 0 else g₂ pars))+1)
        ≤ C*((K₁+K₂+1)*(e+1)+(g₁ pars+g₂ pars+1)) := Nat.mul_le_mul_left _ this
      _ = C*(K₁+K₂+1)*(e+1)+C*(g₁ pars+g₂ pars+1) := by ring

theorem l2wb_depth_poly {f : List ℕ → ℕ} (c : ℕ) (h : ∃ s k : ℕ, ∀ pars, f pars ≤ polyBound s k pars) :
    ∃ s k : ℕ, ∀ pars, f pars+c ≤ polyBound s k pars := by
  obtain ⟨s,k,h⟩ := h
  refine ⟨s+c+1,k,fun pars => ?_⟩
  have a0 := polyBound_mono (show s ≤ s+c by omega) (le_refl k) pars
  have a1 := h2Q_polyBound_ge (s+c) k pars
  have e1 := h2Q_polyBound_succ (s+c) k pars
  have := h pars
  omega

theorem l2wb_clock_add (K₁ N₁ K₂ N₂ : ℕ) (g₁ g₂ : List ℕ → ℕ) (pars : List ℕ) :
    h2Clock K₁ N₁ g₁ pars+h2Clock K₂ N₂ g₂ pars ≤
      h2Clock (K₁+K₂) (max N₁ N₂) (fun pars => g₁ pars+g₂ pars) pars := by
  unfold h2Clock
  beta_reduce
  have e : (K₁+K₂)*(h2Env pars+1) = K₁*(h2Env pars+1)+K₂*(h2Env pars+1) := add_mul _ _ _
  by_cases hr : h2Regular (max N₁ N₂) pars
  · have h1 : h2Regular N₁ pars := ⟨le_trans (le_max_left _ _) hr.1,hr.2⟩
    have h2 : h2Regular N₂ pars := ⟨le_trans (le_max_right _ _) hr.1,hr.2⟩
    rw [if_pos hr,if_pos h1,if_pos h2]
    omega
  · rw [if_neg hr]
    split_ifs <;> omega


/-! ## Composition -/

theorem l2wb_time_le (AC FC B W len : ℕ) (hlen : len ≤ W) :
    150+128*len+AC*(W+1)+FC*(B+W+1) ≤ (AC+FC+300)*(B+W+1) := by
  have h1 : AC*(W+1) ≤ AC*(B+W+1) := Nat.mul_le_mul_left _ (by omega)
  have h2 : (AC+FC+300)*(B+W+1) = AC*(B+W+1)+FC*(B+W+1)+300*(B+W+1) := by ring
  omega

set_option maxHeartbeats 8000000 in
/-- (composition) `frontierL2W_bank` from the parts. -/
theorem frontierL2W_bank_of (ps : PlanStage) (hA : Nonempty L2WBAlloc) (hF : Nonempty (L2WBFill ps))
    (hCl : L2WBCells ps.pairC) (hFit : L2WWorkFits ps.pairC l2wBankWork)
    (hPanel : L2WPanelFits ps.pairC) : Nonempty (L2Stage (L2WIndexed ps) (L2WBanked ps)) := by
  obtain ⟨A⟩ := hA
  obtain ⟨F⟩ := hF
  obtain ⟨sC,kC,hCells⟩ := hCl
  obtain ⟨K₁,N₁,g₁,h₁⟩ := hFit
  obtain ⟨K₂,N₂,g₂,h₂⟩ := hPanel
  obtain ⟨Ke,Ne,hEnv⟩ := l2wEnvB_clock
  obtain ⟨sS,kS,hS⟩ := F.scratch_poly
  obtain ⟨sW,kW,hWd⟩ := F.word_poly
  obtain ⟨sD,kD,hDd⟩ := F.depth_poly
  refine ⟨{
    lib := l2wbLib A F
    entry := 0
    K := (A.C+F.C+300)*(K₁+Ke+K₂+1)
    N := max (max N₁ Ne) N₂
    g := fun pars => (A.C+F.C+300)*(g₁ pars+parN pars^2*(Nat.log 2 (parN pars)+1)^2+g₂ pars+1)
    need := fun pars => ⟨A.word+F.word pars+8,polyBound sC kC pars+F.scratch pars+10,A.depth+F.depth pars+1⟩
    need_poly := ?_
    spec := ?_ }⟩
  · refine ⟨sC+sS+sW+A.word+sD+A.depth+22,kC+kS+kW+kD,fun pars => ?_⟩
    have hP := h2Q_polyBound_ge (sC+sS+sW+A.word+sD+A.depth+20) (kC+kS+kW+kD) pars
    have e1 := h2Q_polyBound_succ (sC+sS+sW+A.word+sD+A.depth+20) (kC+kS+kW+kD) pars
    have e2 := h2Q_polyBound_succ (sC+sS+sW+A.word+sD+A.depth+20+1) (kC+kS+kW+kD) pars
    have mC := polyBound_mono (show sC ≤ sC+sS+sW+A.word+sD+A.depth+20 by omega)
      (show kC ≤ kC+kS+kW+kD by omega) pars
    have mS := polyBound_mono (show sS ≤ sC+sS+sW+A.word+sD+A.depth+20 by omega)
      (show kS ≤ kC+kS+kW+kD by omega) pars
    have mW := polyBound_mono (show sW ≤ sC+sS+sW+A.word+sD+A.depth+20 by omega)
      (show kW ≤ kC+kS+kW+kD by omega) pars
    have mD := polyBound_mono (show sD ≤ sC+sS+sW+A.word+sD+A.depth+20 by omega)
      (show kD ≤ kC+kS+kW+kD by omega) pars
    have h1 := hS pars
    have h3 := hDd pars
    have h2 := hWd pars
    rw [show sC+sS+sW+A.word+sD+A.depth+22 = sC+sS+sW+A.word+sD+A.depth+20+1+1 by omega]
    refine ⟨?_,?_,?_⟩ <;> dsimp only <;> omega
  intro base P hInst lim d x _ hp hn source plan gh mem live r fr hPre hOk
  obtain ⟨hb0,hb1,hIA,hIF⟩ := l2wbLib_installed A F hInst
  obtain ⟨hLaid,hLay,D,hOut,hPlan⟩ := hPre
  have hPG : PlanGood x hp plan ps.pairC := hLaid.1.2.2.1
  obtain ⟨tab,hSeg,hSpR,hrt,htf,hSpT,hJ⟩ := id hPlan
  have hWd' : ((A.word+F.word (foldedScratchOracleTask.pars x)+8 : ℕ) : ℤ) ≤ lim.word := hOk.word
  have hCl : fr+(polyBound sC kC (foldedScratchOracleTask.pars x)+
      F.scratch (foldedScratchOracleTask.pars x)+10) ≤ lim.space := hOk.cells
  have hsw : (lim.space : ℤ) ≤ lim.word := hOk.space
  have hDp : d+(A.depth+F.depth (foldedScratchOracleTask.pars x)+1) ≤ lim.depth := hOk.depth
  have hC := hCells x hp hn source plan D hPG hOut
  have hm1 : mem (r+1) = (tab : ℤ) := by simpa using hSeg 1 (by simp)
  have hm2 : mem (r+2) = (D.length : ℤ) := by simpa using hSeg 2 (by simp)
  have hl1 : ((r+1 : ℕ) : ℤ) ∈ live := by
    have := hSpR 1 (by norm_num) (by norm_num); push_cast; exact this
  have hl2 : ((r+2 : ℕ) : ℤ) ∈ live := by
    have := hSpR 2 (by norm_num) (by norm_num); push_cast; exact this
  have hm3 : mem (r+3) = (gh.lay : ℤ) := by simpa using hSeg 3 (by simp)
  have hm4 : mem (r+4) = ((selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card : ℤ) := by simpa using hSeg 4 (by simp)
  have hl3 : ((r+3 : ℕ) : ℤ) ∈ live := by
    have := hSpR 3 (by norm_num) (by norm_num); push_cast; exact this
  have hl4 : ((r+4 : ℕ) : ℤ) ∈ live := by
    have := hSpR 4 (by norm_num) (by norm_num); push_cast; exact this
  have hspT' : oracleLightDenseSpan live tab (8*D.length) := by exact_mod_cast hSpT
  have hE : l2wbEnd D (fr+5+8*D.length) = fr+5+8*D.length+D.length+(D.map l2wbSize).sum := rfl
  have hAW : (A.word : ℤ) ≤ lim.word := by push_cast at hWd'; omega
  have hFW : (F.word (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word := by push_cast at hWd'; omega
  have h8 : (8 : ℤ) ≤ lim.word := by push_cast at hWd'; omega
  have hRun := l2wbBody_iends (lim := lim) (P := P) (d := d) (pCopy := base+1)
    (pAlloc := base+2+A.entry) (pFill := base+2+(A.lib (base+2)).length+F.entry)
    (mem := mem) (live := live) (r := r) (fr := fr) (tab := tab) (len := D.length)
    (lay := gh.lay) (B := (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card)
    (e := l2wbEnd D (fr+5+8*D.length)) (keep := fr+5+8*D.length+D.length)
    (scr := F.scratch (foldedScratchOracleTask.pars x))
    (TA := A.C*((D.map l2wPanelWork).sum+1))
    (TF := F.C*(l2wBankWork x hp plan+(D.map l2wPanelWork).sum+l2wEnvB (foldedScratchOracleTask.pars x)+1))
    (RA := fun μ₃ live₃ => L2WBTable D μ₃ live₃ (fr+5+8*D.length) ∧ L2WBZero D μ₃ (fr+5+8*D.length))
    (RF := fun μ₄ _ => L2WBFilled x hp hn source plan D μ₄ (fr+5+8*D.length))
    hb1 (by omega) hsw h8 hm1 hm2 hm3 hm4 hl1 hl2 hl3 hl4 (by omega) htf hspT' (by rw [hE]; omega) (by rw [hE]; omega)
    (by rw [hE]; omega) ?_ ?_
  rotate_left
  · intro μ₂ live₂ hCop
    refine (A.spec (base+2) P hIA lim (d+1) D μ₂ live₂ gh.lay ((selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card) r fr (fr+5+8*D.length)
      (l2wPlanAt_transport hPlan (fun z hz => hCop.2.1 z (Or.inl hz)) hCop.1) (by omega) (by omega)
      (by rw [hE]; omega) hsw hAW).mono le_rfl ?_
    rintro ret μ₃ live₃ ⟨h1,h2,h3,h4,h5⟩
    exact ⟨h1,h2,h5,h3,h4⟩
  · rintro μ₂ live₂ μ₃ live₃ hCop h23 hfr3 ⟨hTab,hZero⟩
    have hlow : ∀ z < fr, μ₃ z = mem z := fun z hz => by
      rw [hfr3 z (Or.inl (by omega))]; exact hCop.2.1 z (Or.inl hz)
    refine (F.spec (base+2+(A.lib (base+2)).length) P hIF lim (d+1) x hp hn source plan gh μ₃ live₃
      r fr (fr+5+8*D.length) D
      (frontierL2Bd_laidTransport hLaid (fun z hz => hlow z (by omega)) (hCop.1.trans h23)) hLay
      hOut (l2wPlanAt_transport hPlan hlow (hCop.1.trans h23)) (by omega) hTab hZero (by omega)
      (by rw [hE]; omega) hsw hFW).mono le_rfl ?_
    rintro ret μ₄ live₄ ⟨f,h1,h2,h3,h4,h5,h6⟩
    exact ⟨f,h1,h2,h3,h4,h5,h6⟩
  obtain ⟨σ',t,live',hExec,ht,f,μ₂,μ₃,μ₄,live₂,live₃,live₄,hloc,hf1,hf2,hCop,h23,hfr3,⟨hTab,hZero⟩,
    h34,hf4,hFill,hmem,hlive⟩ := hRun
  obtain ⟨hl2a,hlow2,hc1,hc2,hc3,hc4,hcopy,hlf1,hlf2,hlf3,hlf4,hspc⟩ := hCop
  rw [hE] at hf1 hf2
  -- final memory
  have hfin : ∀ z, z ≠ fr → z ≠ f → z ≠ f+1 → z ≠ f+2 → z ≠ f+3 → z ≠ f+4 → σ'.mem z = μ₄ z := by
    intro z a1 a2 a3 a4 a5 a6
    rw [hmem,Function.update_of_ne a6,Function.update_of_ne a5,Function.update_of_ne a4,
      Function.update_of_ne a3,Function.update_of_ne a2,Function.update_of_ne a1]
  have hlow : ∀ z < fr, σ'.mem z = mem z := by
    intro z hz
    rw [hfin z (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      hf4 z (by omega),hfr3 z (Or.inl (by omega))]
    exact hlow2 z (Or.inl hz)
  have hmid : ∀ z, fr < z → z < fr+5+8*D.length → σ'.mem z = μ₂ z := by
    intro z h1 h2
    rw [hfin z (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      hf4 z (by omega),hfr3 z (Or.inl (by omega))]
  have v0 : σ'.mem f = ((f+5 : ℕ) : ℤ) := by
    rw [hmem]; simp only [Function.update_apply]; simp
  have v1 : σ'.mem (f+1) = (fr : ℤ) := by
    rw [hmem]; simp only [Function.update_apply]; simp
  have v2 : σ'.mem (f+2) = ((fr+5+8*D.length : ℕ) : ℤ) := by
    rw [hmem]; simp only [Function.update_apply]; simp
  have v3 : σ'.mem (f+3) = (gh.lay : ℤ) := by
    rw [hmem]; simp only [Function.update_apply]; simp
  have v4 : σ'.mem (f+4) = ((selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card : ℤ) := by
    rw [hmem]; simp only [Function.update_apply]; simp
  have vfr : σ'.mem fr = (f : ℤ) := by
    rw [hmem]; simp only [Function.update_apply]
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    simp
  have hl4 : live ⊆ live₄ := hl2a.trans (h23.trans h34)
  have hl' : live₄ ⊆ live' := by
    rw [hlive]; intro z hz; simp [hz]
  have hfl : (f : ℤ) ∈ live' := by rw [hlive]; simp
  have hrange : fr+5+8*D.length+D.length+(D.map l2wbSize).sum ≤ f := hf1
  refine ⟨_,hb0,σ',t,live',f,f+5,?_,hExec,hloc,by omega,by omega,?_,v0,hfl,hlow,?_⟩
  · -- the clock
    have hW : (D.map l2wPanelWork).sum ≤ h2Clock K₂ N₂ g₂ (foldedScratchOracleTask.pars x) := by
      rcases hOut with ⟨-,hD⟩|⟨inst,hW',hG⟩
      · subst hD; simp
      · exact h₂ x hp hn source plan hW' D hPG hG
    have hB := h₁ x hp plan hPG
    -- the residues and the prelude pass: `l2wEnvB` fits its own pass clock
    have hB' : l2wBankWork x hp plan+l2wEnvB (foldedScratchOracleTask.pars x) ≤
        h2Clock (K₁+Ke) (max N₁ Ne) (fun pars => g₁ pars+parN pars^2*(Nat.log 2 (parN pars)+1)^2)
          (foldedScratchOracleTask.pars x) :=
      le_trans (Nat.add_le_add hB (hEnv _)) (l2wb_clock_add _ _ _ _ _ _ _)
    have hT := l2wb_time_le A.C F.C (l2wBankWork x hp plan+l2wEnvB (foldedScratchOracleTask.pars x))
      ((D.map l2wPanelWork).sum) D.length (l2wPanel_len_le D)
    have hTF : F.C*(l2wBankWork x hp plan+(D.map l2wPanelWork).sum+l2wEnvB (foldedScratchOracleTask.pars x)+1) =
        F.C*(l2wBankWork x hp plan+l2wEnvB (foldedScratchOracleTask.pars x)+(D.map l2wPanelWork).sum+1) := by
      ring
    have hM : (A.C+F.C+300)*(l2wBankWork x hp plan+l2wEnvB (foldedScratchOracleTask.pars x)+
        (D.map l2wPanelWork).sum+1) ≤
        (A.C+F.C+300)*(h2Clock (K₁+Ke) (max N₁ Ne)
          (fun pars => g₁ pars+parN pars^2*(Nat.log 2 (parN pars)+1)^2) (foldedScratchOracleTask.pars x)+
          h2Clock K₂ N₂ g₂ (foldedScratchOracleTask.pars x)+1) :=
      Nat.mul_le_mul_left _ (by omega)
    have hK : (A.C+F.C+300)*(h2Clock (K₁+Ke) (max N₁ Ne)
          (fun pars => g₁ pars+parN pars^2*(Nat.log 2 (parN pars)+1)^2) (foldedScratchOracleTask.pars x)+
          h2Clock K₂ N₂ g₂ (foldedScratchOracleTask.pars x)+1) ≤
        h2Clock ((A.C+F.C+300)*(K₁+Ke+K₂+1)) (max (max N₁ Ne) N₂)
          (fun pars => (A.C+F.C+300)*(g₁ pars+parN pars^2*(Nat.log 2 (parN pars)+1)^2+g₂ pars+1))
          (foldedScratchOracleTask.pars x) :=
      l2wb_clock_combine (A.C+F.C+300) (K₁+Ke) (max N₁ Ne) K₂ N₂ _ g₂ (foldedScratchOracleTask.pars x)
    omega
  · show f+5 ≤ fr+(polyBound sC kC (foldedScratchOracleTask.pars x)+
      F.scratch (foldedScratchOracleTask.pars x)+10)
    omega
  -- the postcondition
  have hPlan' := l2wPlanAt_transport hPlan (fun z hz => hlow z hz) (hl4.trans hl')
  obtain ⟨tab',hSeg',-,hrt',htf',-,hJ'⟩ := hPlan'
  have htab' : tab' = tab := by
    have a := hSeg 1 (by simp); have b := hSeg' 1 (by simp)
    simp only [List.getElem_cons_succ,List.getElem_cons_zero] at a b
    rw [hlow _ (by omega),a] at b; exact_mod_cast b.symm
  subst tab'
  refine ⟨frontierL2Bd_laidTransport hLaid (fun z hz => hlow z (by omega)) (hl4.trans hl'),
    by omega,fr,fr+5+8*D.length,D,?_,?_,le_rfl,by omega,by omega,?_,?_⟩
  · intro i hi
    simp only [List.length_cons,List.length_nil] at hi
    match i,hi with
    | 0,_ => simpa using v0
    | 1,_ => simpa using v1
    | 2,_ => simpa using v2
    | 3,_ => simpa using v3
    | 4,_ => simpa using v4
  · intro i h1 h2
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rw [hlive]
    rcases this with rfl|rfl|rfl|rfl|rfl <;> simp
  · -- the plan, at the new header
    refine ⟨fr+5,?_,?_,le_rfl,by omega,?_,fun j => ?_⟩
    · intro i hi
      simp only [List.length_cons,List.length_nil] at hi
      match i,hi with
      | 0,_ => simpa using vfr
      | 1,_ => simp only [List.getElem_cons_succ,List.getElem_cons_zero]
               rw [hmid _ (by omega) (by omega)]; exact hc1
      | 2,_ => simp only [List.getElem_cons_succ,List.getElem_cons_zero]
               rw [hmid _ (by omega) (by omega)]; exact hc2
      | 3,_ => simp only [List.getElem_cons_succ,List.getElem_cons_zero]
               rw [hmid _ (by omega) (by omega)]; exact hc3
      | 4,_ => simp only [List.getElem_cons_succ,List.getElem_cons_zero]
               rw [hmid _ (by omega) (by omega)]; exact hc4
    · intro i h1 h2
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl
      · simpa using (show (fr : ℤ) ∈ live' by rw [hlive]; simp)
      · have := hl' (h34 (h23 hlf1)); push_cast at this; simpa using this
      · have := hl' (h34 (h23 hlf2)); push_cast at this; simpa using this
      · have := hl' (h34 (h23 hlf3)); push_cast at this; simpa using this
      · have := hl' (h34 (h23 hlf4)); push_cast at this; simpa using this
    · intro i h1 h2
      have := hl' (h34 (h23 (hspc i h1 h2)))
      push_cast; exact this
    · obtain ⟨rp,cp,gp,hS,hR,hCc,hG,b1,b2,b3,s1,s2,s3⟩ := hJ' j
      refine ⟨rp,cp,gp,?_,hR,hCc,hG,by omega,by omega,by omega,s1,s2,s3⟩
      intro i hi
      have hj := j.isLt
      have hi8 : i < 8 := by simpa using hi
      rw [show fr+5+8*j.val+i = fr+5+(8*j.val+i) by omega,hmid _ (by omega) (by omega),
        hcopy _ (by omega),show tab+(8*j.val+i) = tab+8*j.val+i by omega,← hlow _ (by omega)]
      exact hS i hi
  · -- the panels
    rcases hOut with ⟨h0,hD⟩|⟨inst,hW',hG⟩
    · exact Or.inl ⟨h0,hD⟩
    · refine Or.inr ⟨inst,hW',hG,by omega,fun i h1 h2 => hl' (h34 (hTab.1 i h1 h2)),fun j => ?_⟩
      have hp1 := l2wbPtr_add_le D (fr+5+8*D.length) j
      have hp2 := l2wbPtr_ge D (fr+5+8*D.length) j.val
      unfold l2wbEnd at hp1
      obtain ⟨hpt,hsp⟩ := hTab.2 j
      refine ⟨l2wbPtr D (fr+5+8*D.length) j.val,?_,
        by have : (l2wAction.inner*l2wAction.cols)^D[j].depth = l2wbSize D[j] := rfl
           omega,
        fun i h1 h2 => hl' (h34 (hsp i h1 h2)),fun c w => ?_⟩
      · have hj := j.isLt
        rw [hfin _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
          hf4 _ (by omega)]
        exact hpt
      · have hidx := h2QDenseIndex_lt' c w
        have hsz : (l2wAction.inner*l2wAction.cols)^D[j].depth = l2wbSize D[j] := rfl
        rw [hfin _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
        exact hFill inst hW' hG j c w


end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, B2: sub-skeleton of the fill part `L2WBFill`

`frontierL2WB_fill_of` builds `L2WBFill ps` from two procedures:

* **bank** `[r, lay, B, e] ↦ st` (`lay = gh.lay`, `B = pcB`, read from the plan record) (native XL): the B2 bank proper. Per cell
  `(bandL, bandR, blockL, blockR, slab, run, shifts, side)` it builds the raw table and the channel
  roots, then for each start, opposite axis and level the outer transform to every key and
  degree. Finally it writes the *column sources* `L2WBSrcAt` at `st`: for job `j`, the inner size
  `l2wInner` and, for each column `v`, a pointer `q` to the `l2wInner` stored coefficients
  `l2wBEntry J c v` (`c < inner`). All of this lives in `[e, f)` with `mem st = f`.
  Time `C·(l2wBankWork+Σ l2wPanelWork+l2wEnvB+1)` (`l2wEnvB` pays the mod-`p` reductions of the
  BC/AC entries).
* **scatter** `[r, bt, st]` (native M): for each job `j`, column `v` and `c < inner`, copy
  `mem (q+c)` to `ptr j + h2QDenseIndex c v` (dense index by two offset tables, `O(d)` per row
  and per column). The padding is already zero (`L2WBZero`). Time `C·(Σ l2wPanelWork+1)`.

Body (frame `[r, bt, e]`):
```
v3 := call bank [r, M(r+3), M(r+4), e] ; v4 := call scatter [r, bt, v3] ; return M(v3)
```

| part | content | size |
|---|---|---|
| `frontierL2WBF_bank` | native: raw tables, channel roots, outer transforms, column sources | XL |
| `frontierL2WBF_scatter` | native: the dense copy of the column sources into the panels | M |
| `frontierL2WB_fill_of` | glue (this file) | **proved** |
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The column sources at `st` inside `[e, f)` (for a good plan): per job `j` the words
`[sp, inner]` at `st+1+2j`; `sp` holds one pointer per column; the pointer of column `v` holds the
`inner` stored coefficients `l2wBEntry J c v`. -/
def L2WBSrcAt (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)
    (plan : Plan x hp) (D : List (L2WJob (mid x hp) (outer x hp))) (mem : ℕ → ℤ) (live : Set ℤ)
    (st e f : ℕ) : Prop :=
  ∀ (_ : NeZero (outer x hp)) (hW : l2Win x hp ≤ outer x hp), L2WPlanGood x hp hn source plan hW D →
    oracleLightDenseSpan live (st+1) (2*D.length) ∧ e ≤ st ∧ st+1+2*D.length ≤ f ∧
    ∀ j : Fin D.length, ∃ sp : ℕ, mem (st+1+2*j.val) = sp ∧
      mem (st+2+2*j.val) = l2wInner x hp hW D[j].grp ∧
      e ≤ sp ∧ sp+D[j].cols.length ≤ f ∧ oracleLightDenseSpan live sp D[j].cols.length ∧
      ∀ v : Fin D[j].cols.length, ∃ q : ℕ, mem (sp+v.val) = q ∧ e ≤ q ∧
        q+l2wInner x hp hW D[j].grp ≤ f ∧ oracleLightDenseSpan live q (l2wInner x hp hW D[j].grp) ∧
        ∀ c < l2wInner x hp hW D[j].grp, mem (q+c) = l2wBEntry x hp hn source plan hW D[j] c v.val

/-- The bank procedure, `[r, lay, B, e] ↦ st`, scratch `[e, f)` with `mem st = f`. -/
structure L2WBBank (ps : PlanStage) where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : List ℕ → ℕ
  depth_poly : ∃ s k : ℕ, ∀ pars, depth pars ≤ polyBound s k pars
  scratch : List ℕ → ℕ
  scratch_poly : ∃ s k : ℕ, ∀ pars, scratch pars ≤ polyBound s k pars
  word : List ℕ → ℕ
  word_poly : ∃ s k : ℕ, ∀ pars, word pars ≤ polyBound s k pars
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (gh : L2Ghost) (mem : ℕ → ℤ) (live : Set ℤ) (r fr e : ℕ)
      (D : List (L2WJob (mid x hp) (outer x hp))),
    L2LaidAt ps lim x hp source plan gh mem live gh.lay → gh.lay+11 ≤ r →
    L2WPlanOut x hp hn source plan D → L2WPlanAt D gh.lay (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card mem live r fr → fr ≤ e →
    d+depth (foldedScratchOracleTask.pars x) ≤ lim.depth → e+scratch (foldedScratchOracleTask.pars x) ≤ lim.space →
    (lim.space : ℤ) ≤ lim.word → (word (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word →
    IMeets lim P (base+entry) d [(r : ℤ),(gh.lay : ℤ),((selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card : ℤ),(e : ℤ)] mem live
      (C*(l2wBankWork x hp plan+(D.map l2wPanelWork).sum+l2wEnvB (foldedScratchOracleTask.pars x)+1))
      fun ret μ' live' => ∃ st f : ℕ, ret = (st : ℤ) ∧ e ≤ st ∧ st < f ∧
        f ≤ e+scratch (foldedScratchOracleTask.pars x) ∧ μ' st = (f : ℤ) ∧ ((st : ℕ) : ℤ) ∈ live' ∧
        live ⊆ live' ∧ (∀ z < e, μ' z = mem z) ∧
        L2WBSrcAt x hp hn source plan D μ' live' st e f

/-- The scatter procedure `[r, bt, st]`: writes the panels from the column sources. -/
structure L2WBScatter where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : ℕ
  word : ℕ
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (mem : ℕ → ℤ) (live : Set ℤ) (lay B r fr bt st f : ℕ)
      (D : List (L2WJob (mid x hp) (outer x hp))),
    L2WPlanOut x hp hn source plan D → L2WPlanAt D lay B mem live r fr → fr ≤ bt →
    L2WBTable D mem live bt → L2WBZero D mem bt →
    L2WBSrcAt x hp hn source plan D mem live st (l2wbEnd D bt) f → l2wbEnd D bt ≤ st → st < f →
    d+depth ≤ lim.depth → f ≤ lim.space → (lim.space : ℤ) ≤ lim.word → (word : ℤ) ≤ lim.word →
    IMeets lim P (base+entry) d [(r : ℤ),(bt : ℤ),(st : ℤ)] mem live
      (C*((D.map l2wPanelWork).sum+1))
      fun _ μ' live' => live ⊆ live' ∧
        (∀ z, (z < bt+D.length ∨ l2wbEnd D bt ≤ z) → μ' z = mem z) ∧
        L2WBFilled x hp hn source plan D μ' bt

/-! ## The parts -/



/-! ## Glue -/

/-- The fill body (frame `[r, bt, e]`). -/
def l2wbFillBody (pBank pScat : ℕ) : Stmt :=
  .call pBank [v 0, M (v 0 +' k 3), M (v 0 +' k 4), v 2] 3 ;; .call pScat [v 0, v 1, v 3] 4 ;;
  .set 0 (M (v 3))

def l2wbFillLib {ps : PlanStage} (B : L2WBBank ps) (S : L2WBScatter) (base : ℕ) : Program :=
  [l2wbFillBody (base+1+B.entry) (base+1+(B.lib (base+1)).length+S.entry)] ++ B.lib (base+1) ++
    S.lib (base+1+(B.lib (base+1)).length)

theorem l2wbFillLib_installed {ps : PlanStage} (B : L2WBBank ps) (S : L2WBScatter) {P : Program}
    {base : ℕ} (h : Installed P base (l2wbFillLib B S base)) :
    P[base+0]? = some (l2wbFillBody (base+1+B.entry) (base+1+(B.lib (base+1)).length+S.entry)) ∧
    Installed P (base+1) (B.lib (base+1)) ∧
    Installed P (base+1+(B.lib (base+1)).length) (S.lib (base+1+(B.lib (base+1)).length)) := by
  refine ⟨?_,?_,?_⟩
  · rw [h 0 (by simp [l2wbFillLib])]; simp [l2wbFillLib]
  · intro i hi
    have := h (1+i) (by simp [l2wbFillLib]; omega)
    rw [← Nat.add_assoc] at this
    rw [this,l2wbFillLib,List.append_assoc,List.getElem?_append_right (by simp)]
    simp only [List.length_cons,List.length_nil]
    rw [show 1+i-(0+1) = i by omega,List.getElem?_append_left hi]
  · intro i hi
    have := h (1+(B.lib (base+1)).length+i) (by simp [l2wbFillLib]; omega)
    rw [show base+(1+(B.lib (base+1)).length+i) = base+1+(B.lib (base+1)).length+i by omega] at this
    rw [this,l2wbFillLib,List.getElem?_append_right (by simp; omega)]
    simp only [List.length_append,List.length_cons,List.length_nil]
    congr 1
    omega

set_option maxHeartbeats 4000000 in
/-- (glue) The fill part from the bank and the scatter. -/
theorem frontierL2WB_fill_of (ps : PlanStage) (hB : Nonempty (L2WBBank ps))
    (hS : Nonempty L2WBScatter) : Nonempty (L2WBFill ps) := by
  obtain ⟨B⟩ := hB
  obtain ⟨S⟩ := hS
  obtain ⟨sS,kS,hSc⟩ := B.scratch_poly
  obtain ⟨sW,kW,hWd⟩ := B.word_poly
  refine ⟨{
    lib := l2wbFillLib B S
    entry := 0
    C := B.C+S.C+20
    depth := fun pars => B.depth pars+(S.depth+1)
    depth_poly := l2wb_depth_poly _ B.depth_poly
    scratch := B.scratch
    scratch_poly := ⟨sS,kS,hSc⟩
    word := fun pars => B.word pars+S.word
    word_poly := ?_
    spec := ?_ }⟩
  · refine ⟨sW+S.word+1,kW,fun pars => ?_⟩
    have h1 := hWd pars
    have h2 := polyBound_mono (show sW ≤ sW+S.word by omega) (show kW ≤ kW from le_rfl) pars
    have h3 := h2Q_polyBound_ge (sW+S.word) kW pars
    have h4 := h2Q_polyBound_succ (sW+S.word) kW pars
    omega
  intro base P hInst lim d x _ hp hn source plan gh mem live r fr bt D hLaid hLay hOut hPlan hfb
    hTab hZero hDep hSp hsw hWd'
  obtain ⟨hb0,hIB,hIS⟩ := l2wbFillLib_installed B S hInst
  have hWB : (B.word (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word := by
    have : ((B.word (foldedScratchOracleTask.pars x)+S.word : ℕ) : ℤ) ≤ lim.word := hWd'
    push_cast at this; omega
  have hWS : (S.word : ℤ) ≤ lim.word := by
    have : ((B.word (foldedScratchOracleTask.pars x)+S.word : ℕ) : ℤ) ≤ lim.word := hWd'
    push_cast at this; omega
  have hDep' : d+(B.depth (foldedScratchOracleTask.pars x)+(S.depth+1)) ≤ lim.depth := hDep
  have hd : d < lim.depth := by omega
  have hbe : bt+D.length ≤ l2wbEnd D bt := by unfold l2wbEnd; omega
  have hTX : (B.C+S.C+20)*(l2wBankWork x hp plan+(D.map l2wPanelWork).sum+
      l2wEnvB (foldedScratchOracleTask.pars x)+1) =
      B.C*(l2wBankWork x hp plan+(D.map l2wPanelWork).sum+l2wEnvB (foldedScratchOracleTask.pars x)+1)+
      S.C*((D.map l2wPanelWork).sum+1)+
      (S.C*l2wBankWork x hp plan+S.C*l2wEnvB (foldedScratchOracleTask.pars x)+
        20*(l2wBankWork x hp plan+(D.map l2wPanelWork).sum+l2wEnvB (foldedScratchOracleTask.pars x)+1)) := by ring
  have hBank := B.spec (base+1) P hIB lim (d+1) x hp hn source plan gh mem live r fr (l2wbEnd D bt) D
    hLaid hLay hOut hPlan (by omega) (by omega) hSp hsw hWB
  refine IMeets.of_body hb0 ?_
  unfold l2wbFillBody
  obtain ⟨tab,hSeg,hSpR,hrt,htf,-⟩ := id hPlan
  have hm3 : mem ((r : ℤ)+3).toNat = (gh.lay : ℤ) := by
    rw [show ((r : ℤ)+3).toNat = r+3 by omega]; simpa using hSeg 3 (by simp)
  have hm4 : mem ((r : ℤ)+4).toNat = ((selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card : ℤ) := by
    rw [show ((r : ℤ)+4).toNat = r+4 by omega]; simpa using hSeg 4 (by simp)
  have hl3 : (r : ℤ)+3 ∈ live := by simpa using hSpR 3 (by norm_num) (by norm_num)
  have hl4 : (r : ℤ)+4 ∈ live := by simpa using hSpR 4 (by norm_num) (by norm_num)
  refine IEnds.callToThen (l := [(r : ℤ),(bt : ℤ),(l2wbEnd D bt : ℤ)]) hBank ⟨?_,?_⟩ ?_ hd
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
  · intro x hx
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> lp_side []
  · simp [Expr.val,Op.eval,frame,hm3,hm4]
  · intro x hx
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> simp [OracleNativeExpressionReads,Expr.val,Op.eval,frame,hl3,hl4]
  rintro ret μ₁ live₁ ⟨st,f,rfl,hes,hsf,hfe,hmst,hlst,hL1,hF1,hSrc⟩
  have hFr : ∀ z < l2wbEnd D bt, μ₁ z = mem z := fun z hz => hF1 z hz
  have hPlan1 := l2wPlanAt_transport hPlan (fun z hz => hFr z (by omega)) hL1
  have hTab1 : L2WBTable D μ₁ live₁ bt := by
    obtain ⟨t1,t2⟩ := hTab
    refine ⟨fun i h1 h2 => hL1 (t1 i h1 h2),fun j => ?_⟩
    obtain ⟨a1,a2⟩ := t2 j
    have := l2wbPtr_ge D bt j.val
    have := j.isLt
    refine ⟨by rw [hFr _ (by omega)]; exact a1,fun i h1 h2 => hL1 (a2 i h1 h2)⟩
  have hZero1 : L2WBZero D μ₁ bt := by
    intro j i hi
    have := l2wbPtr_add_le D bt j
    rw [hFr _ (by omega)]
    exact hZero j i hi
  have hScat := S.spec (base+1+(B.lib (base+1)).length) P hIS lim (d+1) x hp hn source plan μ₁ live₁
    gh.lay _ r fr bt st f D hOut hPlan1 hfb hTab1 hZero1 hSrc hes hsf (by omega) (by omega) hsw hWS
  refine IEnds.callToThen hScat ⟨?_,?_⟩ ?_ hd
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
  · intro x hx
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl <;> lp_side []
  · simp [Expr.val,frame,setLocal]
  · intro x hx
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl <;> simp [OracleNativeExpressionReads]
  rintro ret₂ μ₂ live₂ ⟨hL2,hF2,hFill⟩
  have hst2 : μ₂ st = (f : ℤ) := by rw [hF2 st (Or.inr hes)]; exact hmst
  have hlst2 : (st : ℤ) ∈ live₂ := hL2 hlst
  refine IEnds.setTo (f : ℤ) ⟨?_,?_⟩ ?_
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
  · lp_side [setLocal]
  · simp [Expr.val,frame,setLocal,hst2]
  · simp [OracleNativeExpressionReads,Expr.val,frame,setLocal,hlst2]
  refine ⟨f,by simp [frame,setLocal],by omega,hfe,hL1.trans hL2,fun z hz => ?_,hFill⟩
  dsimp only
  rw [hF2 z (Or.inl hz),hF1 z (by omega)]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, B2: sub-skeleton of the bank part `L2WBBank`

The bank works on *column keys*. A job column `(j, v)` stores the column
`c ↦ l2wBEntry D[j] c v`. This column depends only on the group and the column triple
`(slab, copy rank, degree)`, not on the row chunk (`frontierL2WBK_rowFree`). Its key is
`l2wbColKey D[j] v = l2wGroupWords grp ++ [slab, copy rank, degree]` (13 words).

Procedures (frame `[r, lay, B, e]` of the bank):

* **dir** `[r, e] ↦ d₁` (native M/L): computes the key of every column, then sorts and
  deduplicates them. Record at `d₁`: `[f₁, m, dk, rk]`.
  * `dk`: the `m` distinct keys, 15 words each: the key and a witness `(j, v)`. They are sorted
    by key, so the columns of one cell are adjacent.
  * `rk`: per job a pointer to the ranks of its columns.
* **vec** `[r, lay, B, d₁] ↦ d₂` (native XL; B2 proper): computes the stored column of every
  distinct key at its witness. This is done cell by cell, sharing the raw table and the channel
  roots within a cell. Record at `d₂`: `[f₂, vt]`. `vt` holds `[q_i, len_i]` per key, with
  `len_i = l2wInner` and `mem (q_i+c) = l2wBEntry D[j_w] c v_w`.
* **src** `[r, d₁, d₂] ↦ st` (native S): writes the column sources `L2WBSrcAt`, pointing
  column `(j, v)` at `q_{rank(j,v)}`.

| part | content | size |
|---|---|---|
| `frontierL2WBK_rowFree` | math: equal column keys give equal stored columns (good plans) | M |
| `frontierL2WBK_dir` | native: keys, dedup, ranks (needs `PlanGood`) | M/L |
| `frontierL2WBK_vec` | native: raw tables, channel roots, cyclic components, outer transform | XL |
| `frontierL2WBK_src` | native: the column-source table | S |
| `frontierL2WBF_bank_of` | glue | **proved** |

The clocks of dir/vec are stated against `l2wBankWork+Σ l2wPanelWork`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The key of column `v` of a job: the group words and the column triple. -/
def l2wbColKey {M k : ℕ} (J : L2WJob M k) (v : ℕ) : List ℤ :=
  l2wGroupWords J.grp ++
    [((J.cols.getD v (0,0,0)).1 : ℤ),((J.cols.getD v (0,0,0)).2.1 : ℤ),((J.cols.getD v (0,0,0)).2.2 : ℤ)]

set_option linter.unusedVariables false in
/-- (rowFree, math M) For a good plan, the stored column depends only on its key. The group words
determine the group (`siteMask`, `l2wKeyCode` are injective). The component of
`(grp, row, col)` does not depend on the row of the group (same bands, blocks, run, slab,
shifts). -/
def frontierL2WBK_rowFree.stmt (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) [NeZero (outer x hp)] (hW : l2Win x hp ≤ outer x hp)
    (D : List (L2WJob (mid x hp) (outer x hp))) (hG : L2WPlanGood x hp hn source plan hW D)
    (j j' : Fin D.length) (v v' : ℕ) (hv : v < D[j].cols.length) (hv' : v' < D[j'].cols.length)
    (hk : l2wbColKey D[j] v = l2wbColKey D[j'] v') (_ :
    l2wInner x hp hW D[j].grp = l2wInner x hp hW D[j'].grp ∧
      ∀ c, l2wBEntry x hp hn source plan hW D[j] c v = l2wBEntry x hp hn source plan hW D[j'] c v') :
    Prop := True

/-- The directory at `d₁ = [f₁, m, dk, rk]` inside `[e, f₁)`. -/
def L2WBDirAt {M k : ℕ} (D : List (L2WJob M k)) (mem : ℕ → ℤ) (live : Set ℤ) (d₁ e f₁ : ℕ) : Prop :=
  ∃ m dk rk : ℕ, Seg mem d₁ [(f₁ : ℤ),(m : ℤ),(dk : ℤ),(rk : ℤ)] ∧ oracleLightDenseSpan live d₁ 4 ∧
    e ≤ d₁ ∧ d₁+4 ≤ f₁ ∧ e ≤ dk ∧ dk+15*m ≤ f₁ ∧ oracleLightDenseSpan live dk (15*m) ∧
    e ≤ rk ∧ rk+D.length ≤ f₁ ∧ oracleLightDenseSpan live rk D.length ∧
    (∀ i < m, ∃ (jw : Fin D.length) (vw : ℕ), vw < D[jw].cols.length ∧
      Seg mem (dk+15*i) (l2wbColKey D[jw] vw ++ [(jw.val : ℤ),(vw : ℤ)])) ∧
    (∀ i < m, ∀ i' < m, ∀ (jw jw' : Fin D.length) (vw vw' : ℕ),
      Seg mem (dk+15*i) (l2wbColKey D[jw] vw ++ [(jw.val : ℤ),(vw : ℤ)]) →
      Seg mem (dk+15*i') (l2wbColKey D[jw'] vw' ++ [(jw'.val : ℤ),(vw' : ℤ)]) →
      l2wbColKey D[jw] vw = l2wbColKey D[jw'] vw' → i = i') ∧
    ∀ j : Fin D.length, ∃ rp : ℕ, mem (rk+j.val) = rp ∧ e ≤ rp ∧ rp+D[j].cols.length ≤ f₁ ∧
      oracleLightDenseSpan live rp D[j].cols.length ∧
      ∀ v < D[j].cols.length, ∃ i < m, mem (rp+v) = (i : ℤ) ∧
        ∀ (jw : Fin D.length) (vw : ℕ), Seg mem (dk+15*i) (l2wbColKey D[jw] vw ++ [(jw.val : ℤ),(vw : ℤ)]) →
          l2wbColKey D[j] v = l2wbColKey D[jw] vw

/-- The vectors at `d₂ = [f₂, vt]` inside `[e₂, f₂)` (for a good plan): per distinct key `i` with
witness `(jw, vw)`, `[q_i, l2wInner]` at `vt+2i` and the stored column at `q_i`. -/
def L2WBVecAt (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)
    (plan : Plan x hp) (D : List (L2WJob (mid x hp) (outer x hp))) (mem : ℕ → ℤ) (live : Set ℤ)
    (dk m d₂ e₂ f₂ : ℕ) : Prop :=
  ∃ vt : ℕ, Seg mem d₂ [(f₂ : ℤ),(vt : ℤ)] ∧ oracleLightDenseSpan live d₂ 2 ∧ e₂ ≤ d₂ ∧ d₂+2 ≤ f₂ ∧
    e₂ ≤ vt ∧ vt+2*m ≤ f₂ ∧ oracleLightDenseSpan live vt (2*m) ∧
    ∀ (_ : NeZero (outer x hp)) (hW : l2Win x hp ≤ outer x hp), L2WPlanGood x hp hn source plan hW D →
      ∀ i < m, ∀ (jw : Fin D.length) (vw : ℕ),
        Seg mem (dk+15*i) (l2wbColKey D[jw] vw ++ [(jw.val : ℤ),(vw : ℤ)]) →
        ∃ q : ℕ, mem (vt+2*i) = q ∧ mem (vt+2*i+1) = l2wInner x hp hW D[jw].grp ∧ e₂ ≤ q ∧
          q+l2wInner x hp hW D[jw].grp ≤ f₂ ∧ oracleLightDenseSpan live q (l2wInner x hp hW D[jw].grp) ∧
          ∀ c < l2wInner x hp hW D[jw].grp, mem (q+c) = l2wBEntry x hp hn source plan hW D[jw] c vw

/-- The directory procedure `[r, e] ↦ d₁`. The keys are deduplicated (`m` = number of distinct
column keys); their order is free (`vec` buckets them by cell itself). -/
structure L2WBDir (ps : PlanStage) where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : ℕ
  scratch : List ℕ → ℕ
  scratch_poly : ∃ s k : ℕ, ∀ pars, scratch pars ≤ polyBound s k pars
  word : List ℕ → ℕ
  word_poly : ∃ s k : ℕ, ∀ pars, word pars ≤ polyBound s k pars
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (mem : ℕ → ℤ) (live : Set ℤ) (lay B r fr e : ℕ)
      (D : List (L2WJob (mid x hp) (outer x hp))),
    PlanGood x hp plan ps.pairC →
    L2WPlanOut x hp hn source plan D → L2WPlanAt D lay B mem live r fr → fr ≤ e →
    d+depth ≤ lim.depth → e+scratch (foldedScratchOracleTask.pars x) ≤ lim.space →
    (lim.space : ℤ) ≤ lim.word → (word (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word →
    IMeets lim P (base+entry) d [(r : ℤ),(e : ℤ)] mem live
      (C*(l2wBankWork x hp plan+(D.map l2wPanelWork).sum+1))
      fun ret μ' live' => ∃ d₁ f₁ : ℕ, ret = (d₁ : ℤ) ∧ f₁ ≤ e+scratch (foldedScratchOracleTask.pars x) ∧
        live ⊆ live' ∧ (∀ z, (z < e ∨ f₁ ≤ z) → μ' z = mem z) ∧ L2WBDirAt D μ' live' d₁ e f₁ ∧
        3*D.length+(D.map fun J => J.cols.length).sum+1 ≤ scratch (foldedScratchOracleTask.pars x)

/-- The vector procedure `[r, lay, B, d₁] ↦ d₂` (B2 proper). -/
structure L2WBVec (ps : PlanStage) where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : List ℕ → ℕ
  depth_poly : ∃ s k : ℕ, ∀ pars, depth pars ≤ polyBound s k pars
  scratch : List ℕ → ℕ
  scratch_poly : ∃ s k : ℕ, ∀ pars, scratch pars ≤ polyBound s k pars
  word : List ℕ → ℕ
  word_poly : ∃ s k : ℕ, ∀ pars, word pars ≤ polyBound s k pars
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (gh : L2Ghost) (mem : ℕ → ℤ) (live : Set ℤ)
      (r fr e d₁ f₁ : ℕ) (D : List (L2WJob (mid x hp) (outer x hp))),
    L2LaidAt ps lim x hp source plan gh mem live gh.lay → gh.lay+11 ≤ r →
    L2WPlanOut x hp hn source plan D →
    L2WPlanAt D gh.lay (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card mem live r fr →
    fr ≤ e → L2WBDirAt D mem live d₁ e f₁ →
    d+depth (foldedScratchOracleTask.pars x) ≤ lim.depth → f₁+scratch (foldedScratchOracleTask.pars x) ≤ lim.space →
    (lim.space : ℤ) ≤ lim.word → (word (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word →
    IMeets lim P (base+entry) d
      [(r : ℤ),(gh.lay : ℤ),((selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card : ℤ),(d₁ : ℤ)]
      mem live (C*(l2wBankWork x hp plan+(D.map l2wPanelWork).sum+l2wEnvB (foldedScratchOracleTask.pars x)+1))
      fun ret μ' live' => ∃ d₂ f₂ : ℕ, ret = (d₂ : ℤ) ∧ f₂ ≤ f₁+scratch (foldedScratchOracleTask.pars x) ∧
        live ⊆ live' ∧ (∀ z < f₁, μ' z = mem z) ∧
        ∀ m dk rk : ℕ, Seg mem d₁ [(f₁ : ℤ),(m : ℤ),(dk : ℤ),(rk : ℤ)] →
          L2WBVecAt x hp hn source plan D μ' live' dk m d₂ f₁ f₂

/-- The source procedure `[r, d₁, d₂] ↦ st`: column `(j,v)` gets the vector of its rank. -/
structure L2WBSrc where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : ℕ
  word : ℕ
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) {M k : ℕ} (D : List (L2WJob M k)) (mem : ℕ → ℤ) (live : Set ℤ)
      (lay B r fr e d₁ f₁ d₂ f₂ m dk rk vt : ℕ),
    L2WPlanAt D lay B mem live r fr → fr ≤ e →
    Seg mem d₁ [(f₁ : ℤ),(m : ℤ),(dk : ℤ),(rk : ℤ)] → Seg mem d₂ [(f₂ : ℤ),(vt : ℤ)] →
    oracleLightDenseSpan live d₁ 4 → oracleLightDenseSpan live d₂ 2 → e ≤ d₁ → d₁+4 ≤ f₁ →
    f₁ ≤ d₂ → d₂+2 ≤ f₂ → rk+D.length ≤ f₂ → vt+2*m ≤ f₂ →
    oracleLightDenseSpan live rk D.length → oracleLightDenseSpan live vt (2*m) →
    (∀ j : Fin D.length, ∃ rp : ℕ, mem (rk+j.val) = rp ∧ rp+D[j].cols.length ≤ f₂ ∧
      oracleLightDenseSpan live rp D[j].cols.length ∧ ∀ v < D[j].cols.length, ∃ i < m, mem (rp+v) = (i : ℤ)) →
    d+depth ≤ lim.depth → f₂+3*D.length+(D.map fun J => J.cols.length).sum+1 ≤ lim.space →
    (lim.space : ℤ) ≤ lim.word → (word : ℤ) ≤ lim.word →
    IMeets lim P (base+entry) d [(r : ℤ),(d₁ : ℤ),(d₂ : ℤ)] mem live
      (C*((D.map l2wPanelWork).sum+1))
      fun ret μ' live' => ∃ st f : ℕ, ret = (st : ℤ) ∧ f₂ ≤ st ∧ st < f ∧
        f ≤ f₂+3*D.length+(D.map fun J => J.cols.length).sum+1 ∧ μ' st = (f : ℤ) ∧
        ((st : ℕ) : ℤ) ∈ live' ∧ live ⊆ live' ∧ (∀ z, (z < f₂ ∨ f ≤ z) → μ' z = mem z) ∧
        oracleLightDenseSpan live' (st+1) (2*D.length) ∧ st+1+2*D.length ≤ f ∧
        ∀ j : Fin D.length, ∃ sp rp : ℕ, μ' (st+1+2*j.val) = sp ∧ mem (rk+j.val) = rp ∧
          f₂ ≤ sp ∧ sp+D[j].cols.length ≤ f ∧ oracleLightDenseSpan live' sp D[j].cols.length ∧
          (0 < D[j].cols.length → ∃ i0 : ℕ, mem rp = (i0 : ℤ) ∧ μ' (st+2+2*j.val) = mem (vt+2*i0+1)) ∧
          ∀ v < D[j].cols.length, ∃ i : ℕ, mem (rp+v) = (i : ℤ) ∧ μ' (sp+v) = mem (vt+2*i)

/-! ## The parts -/

set_option linter.unusedVariables false in
def frontierL2WBK_dir.stmt (ps : PlanStage) (_ : Nonempty (L2WBDir ps)) :
    Prop := True

set_option linter.unusedVariables false in
def frontierL2WBK_vec.stmt (ps : PlanStage) (_ : Nonempty (L2WBVec ps)) :
    Prop := True


/-- The bank body (frame `[r, lay, B, e]`). -/
def l2wbBankBody (pDir pVec pSrc : ℕ) : Stmt :=
  .call pDir [v 0, v 3] 4 ;; .call pVec [v 0, v 1, v 2, v 4] 5 ;; .call pSrc [v 0, v 4, v 5] 6 ;;
  .set 0 (v 6)

def l2wbBankLib {ps : PlanStage} (Dr : L2WBDir ps) (V : L2WBVec ps) (S : L2WBSrc) (base : ℕ) : Program :=
  [l2wbBankBody (base+1+Dr.entry) (base+1+(Dr.lib (base+1)).length+V.entry)
    (base+1+(Dr.lib (base+1)).length+(V.lib (base+1+(Dr.lib (base+1)).length)).length+S.entry)] ++
    Dr.lib (base+1) ++ V.lib (base+1+(Dr.lib (base+1)).length) ++
    S.lib (base+1+(Dr.lib (base+1)).length+(V.lib (base+1+(Dr.lib (base+1)).length)).length)

theorem l2wbBankLib_installed {ps : PlanStage} (Dr : L2WBDir ps) (V : L2WBVec ps) (S : L2WBSrc)
    {P : Program} {base : ℕ} (h : Installed P base (l2wbBankLib Dr V S base)) :
    P[base+0]? = some (l2wbBankBody (base+1+Dr.entry) (base+1+(Dr.lib (base+1)).length+V.entry)
      (base+1+(Dr.lib (base+1)).length+(V.lib (base+1+(Dr.lib (base+1)).length)).length+S.entry)) ∧
    Installed P (base+1) (Dr.lib (base+1)) ∧
    Installed P (base+1+(Dr.lib (base+1)).length) (V.lib (base+1+(Dr.lib (base+1)).length)) ∧
    Installed P (base+1+(Dr.lib (base+1)).length+(V.lib (base+1+(Dr.lib (base+1)).length)).length)
      (S.lib (base+1+(Dr.lib (base+1)).length+(V.lib (base+1+(Dr.lib (base+1)).length)).length)) := by
  refine ⟨by rw [h 0 (by simp [l2wbBankLib])]; simp [l2wbBankLib],?_⟩
  set a := (Dr.lib (base+1)).length
  set b := (V.lib (base+1+a)).length
  refine ⟨?_,?_,?_⟩
  · intro i hi
    have := h (1+i) (by simp [l2wbBankLib]; omega)
    rw [← Nat.add_assoc] at this
    rw [this,l2wbBankLib,List.append_assoc,List.append_assoc,List.getElem?_append_right (by simp)]
    simp only [List.length_cons,List.length_nil]
    rw [show 1+i-(0+1) = i by omega,List.getElem?_append_left hi]
  · intro i hi
    have := h (1+a+i) (by simp [l2wbBankLib,a,b] at hi ⊢; omega)
    rw [show base+(1+a+i) = base+1+a+i by omega] at this
    rw [this,l2wbBankLib,List.append_assoc,List.append_assoc,List.getElem?_append_right (by simp; omega)]
    simp only [List.length_cons,List.length_nil]
    rw [List.getElem?_append_right (by simp [a]; omega)]
    rw [show 1+a+i-(0+1)-(Dr.lib (base+1)).length = i by simp only [a]; omega,List.getElem?_append_left hi]
  · intro i hi
    have := h (1+a+b+i) (by simp [l2wbBankLib,a,b] at hi ⊢; omega)
    rw [show base+(1+a+b+i) = base+1+a+b+i by omega] at this
    rw [this,l2wbBankLib,List.getElem?_append_right (by simp [a,b]; omega)]
    simp only [List.length_append,List.length_cons,List.length_nil]
    congr 1
    simp [a,b] <;> omega


end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, B2 proper: sub-skeleton of the vector procedure `L2WBVec`

`frontierL2WBK_vec_of` proves `type_of% @frontierL2WBK_vec` from four procedures.

* **prelude** `[lay, e] ↦ pg` (native M). Recomputes `Γ.1`, `Γ.2` and the sorted good masks once per
  bank; the record at `pg` is `[f, g1, g2, sc]` (`L2WBVPreAt`). Time
  `C·(l2wbvPreWork+n²(log₂ n+1)²+1)`: the catalog part fits by `frontierL2WBV_preFits`, the setup
  pass by the `n²(log₂ n+1)²` term of `l2wEnvB`.

* **res** `[lay, e] ↦ rt` (native S/M). Reduces the `2n²` entries of `BC` and `AC` modulo `p`
  once, with `emod`, into a residue table `rt+1 …`. The free end is `mem rt`. Every later read of
  `source` goes through this table. Time `C·(h2EnvU+1)`. `stop = mem (lay+10)` gives the pass
  context `[n, U, ab, bc, ac, s, p, …]`.
* **sort** `[r, lay, d₁, e] ↦ so` (native M). Buckets the `m` distinct keys of the directory by
  their *cell* `l2wbvCellAt`: bands, block masks, slab, run, shift pair `copy rank % shifts`,
  side. The record at `so` is `[f, ns, ord, sb]`. `ord` lists the keys in bucket order, and `sb`
  holds the `ns+1` bucket boundaries. Keys of one bucket share the cell, and different buckets
  have different cells (`L2WBVSortAt`). Time `C·(l2wBankWork+Σ l2wPanelWork+1)`.
* **cells** `[r, lay, B, d₁, rt, so, pg] ↦ d₂` (native XL). For each bucket it builds the raw table
  from the residues, then the channel roots, then the outer transform. It writes `[q_i, inner]`
  at `vt+2i` and the stored column at `q_i` for every key `i` of the bucket. The record at `d₂`
  is `[f₂, vt]` (`L2WBVecAt`). Time `C·(l2wBankWork+Σ l2wPanelWork+1)`.

Body (frame `[r, lay, B, d₁]`):
```
v4 := call prelude [lay, M(d₁)] ; v5 := call res [lay, M(v4)] ; v6 := call sort [r, lay, d₁, M(v5)] ;
v7 := call cells [r, lay, B, d₁, v5, v6, v4] ; return v7
```

| part | content | size |
|---|---|---|
| `frontierL2WBV_prelude` | native: `Γ.1`, `Γ.2`, sorted good masks | M |
| `frontierL2WBV_preFits` | math: prelude work ≤ `C·(bank work + h2EnvU + 1)` | S |
| `frontierL2WBV_res` | native: the residue table (`emod` per entry) | S/M |
| `frontierL2WBV_sort` | native: bucket the keys by cell | M |
| `frontierL2WBV_cells` | native: raw tables, roots, outer transforms, columns | XL |
| `frontierL2WBK_vec_of` | glue (this file) | **proved** |
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## Memory formats -/

/-- The cell words of key `i` in the directory `dk`: bands, block masks, slab, run, shift pair
(`copy rank % sh`, with `sh = shiftsL·shiftsR`), side. -/
def l2wbvCellAt (sh : ℕ) (mem : ℕ → ℤ) (dk i : ℕ) : List ℤ :=
  [mem (dk+15*i),mem (dk+15*i+1),mem (dk+15*i+2),mem (dk+15*i+3),mem (dk+15*i+10),
    mem (dk+15*i+4),mem (dk+15*i+11)%(sh : ℤ),mem (dk+15*i+5)]

/-- The residue table at `rt` inside `[e, f)`: `mem rt = f`, then the residues of `BC` and of
`AC` modulo `p`, row-major. -/
def L2WBVResAt (x : OracleInst) (source mem : ℕ → ℤ) (live : Set ℤ) (rt e f : ℕ) : Prop :=
  e ≤ rt ∧ rt+1+2*(x.n*x.n) ≤ f ∧ mem rt = (f : ℤ) ∧ oracleLightDenseSpan live rt (1+2*(x.n*x.n)) ∧
  ∀ a < x.n, ∀ b < x.n, mem (rt+1+(a*x.n+b)) = source (x.bc+a*x.n+b)%(x.p : ℤ) ∧
    mem (rt+1+x.n*x.n+(a*x.n+b)) = source (x.ac+a*x.n+b)%(x.p : ℤ)

/-- The buckets at `so = [f, ns, ord, sb]` inside `[e, f)`, with explicit witnesses. `ord t = π t`
lists the keys (a permutation of `[0, m)`); bucket `s` is `[bd s, bd (s+1))`. -/
def L2WBVBuckets (sh : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) (dk m so e f ns ord sb : ℕ) (π bd : ℕ → ℕ) :
    Prop :=
  Seg mem so [(f : ℤ),(ns : ℤ),(ord : ℤ),(sb : ℤ)] ∧ oracleLightDenseSpan live so 4 ∧
    e ≤ so ∧ so+4 ≤ f ∧ e ≤ ord ∧ ord+m ≤ f ∧ oracleLightDenseSpan live ord m ∧
    e ≤ sb ∧ sb+ns+1 ≤ f ∧ oracleLightDenseSpan live sb (ns+1) ∧
    (∀ t < m, mem (ord+t) = (π t : ℤ) ∧ π t < m) ∧
    (∀ t < m, ∀ t' < m, π t = π t' → t = t') ∧
    (∀ s ≤ ns, mem (sb+s) = (bd s : ℤ)) ∧ bd 0 = 0 ∧ bd ns = m ∧ (∀ s < ns, bd s < bd (s+1)) ∧
    (∀ s < ns, ∀ t, bd s ≤ t → t < bd (s+1) →
      l2wbvCellAt sh mem dk (π t) = l2wbvCellAt sh mem dk (π (bd s))) ∧
    (∀ s < ns, ∀ s' < ns,
      l2wbvCellAt sh mem dk (π (bd s)) = l2wbvCellAt sh mem dk (π (bd s')) → s = s')

/-- The buckets at `so` inside `[e, f)`. -/
def L2WBVSortAt (sh : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) (dk m so e f : ℕ) : Prop :=
  ∃ (ns ord sb : ℕ) (π bd : ℕ → ℕ), L2WBVBuckets sh mem live dk m so e f ns ord sb π bd

/-- The inner locator matrix `Γ.1` (row-major, `M × (M+k)`) at `g1`, below `top`. -/
def L2WGamma1At (x : OracleInst) (hp : 0 < x.p) (mem : ℕ → ℤ) (live : Set ℤ) (g1 top : ℕ) : Prop :=
  (∀ (i : Fin (mid x hp)) (q : Fin (pcW x hp)),
    mem (g1+i.val*pcW x hp+q.val) = (((pcΓ x hp).1 i q).val : ℤ)) ∧
  g1+mid x hp*pcW x hp ≤ top ∧ oracleLightDenseSpan live g1 (mid x hp*pcW x hp)

/-- The bank prelude at `pg = [f, g1, g2, sc]` inside `[·, f)`: the locator matrices `Γ.1`,
`Γ.2` and the sorted good masks. -/
def L2WBVPreAt (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (mem : ℕ → ℤ) (live : Set ℤ)
    (pg f : ℕ) : Prop :=
  ∃ g1 g2 sc : ℕ, Seg mem pg [(f : ℤ),(g1 : ℤ),(g2 : ℤ),(sc : ℤ)] ∧ oracleLightDenseSpan live pg 4 ∧
    pg+4 ≤ f ∧ L2WGamma1At x hp mem live g1 f ∧ L2WGammaAt x hp mem live g2 f ∧
    L2WSortedAt x hp mem live sc f

theorem l2wbvPreAt_transport {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {mem mem' : ℕ → ℤ}
    {live live' : Set ℤ} {pg f : ℕ} (h : L2WBVPreAt x hp mem live pg f)
    (hSame : ∀ z < f, mem' z = mem z) (hLive : live ⊆ live') : L2WBVPreAt x hp mem' live' pg f := by
  obtain ⟨g1,g2,sc,h1,h2,h3,⟨a1,a2,a3⟩,⟨b1,b2,b3⟩,⟨c1,c2,c3,c4⟩⟩ := h
  have sp {a n : ℤ} (h : oracleLightDenseSpan live a n) : oracleLightDenseSpan live' a n :=
    fun i a b => hLive (h i a b)
  refine ⟨g1,g2,sc,fun t ht => ?_,sp h2,h3,⟨fun i q => ?_,a2,sp a3⟩,⟨fun i q => ?_,b2,sp b3⟩,
    ⟨c1,fun j hj => ?_,c3,sp c4⟩⟩
  · have : t < 4 := by simpa using ht
    rw [hSame _ (by omega)]; exact h1 t ht
  · have : i.val*pcW x hp+q.val < mid x hp*pcW x hp := by
      have := i.isLt; have := q.isLt; nlinarith
    rw [hSame _ (by omega)]; exact a1 i q
  · have : i.val*pcW x hp+q.val < outer x hp*pcW x hp := by
      have := i.isLt; have := q.isLt; nlinarith
    rw [hSame _ (by omega)]; exact b1 i q
  · rw [hSame _ (by omega)]; exact c2 j hj

theorem l2wbvResAt_mono {x : OracleInst} {source mem : ℕ → ℤ} {live : Set ℤ} {rt e e' f : ℕ}
    (h : L2WBVResAt x source mem live rt e f) (he : e' ≤ e) : L2WBVResAt x source mem live rt e' f := by
  obtain ⟨h1,h2⟩ := h
  exact ⟨by omega,h2⟩

/-- The work of the bank prelude: `(W+1)^6·2^k·C(W,M)`. -/
def l2wbvPreWork (x : OracleInst) (hp : 0 < x.p) : ℕ :=
  (pcW x hp+1)^6*2^(outer x hp)*(pcW x hp).choose (mid x hp)

/-! ## The procedures -/

/-- The bank prelude `[lay, e] ↦ pg`: `Γ.1`, `Γ.2` and the sorted good masks, recomputed once
per bank. -/
structure L2WBVPre (ps : PlanStage) where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : List ℕ → ℕ
  depth_poly : ∃ s k : ℕ, ∀ pars, depth pars ≤ polyBound s k pars
  scratch : List ℕ → ℕ
  scratch_poly : ∃ s k : ℕ, ∀ pars, scratch pars ≤ polyBound s k pars
  word : List ℕ → ℕ
  word_poly : ∃ s k : ℕ, ∀ pars, word pars ≤ polyBound s k pars
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)
      (source : ℕ → ℤ) (plan : Plan x hp) (gh : L2Ghost) (mem : ℕ → ℤ) (live : Set ℤ) (e : ℕ),
    L2LaidAt ps lim x hp source plan gh mem live gh.lay → gh.lay+11 ≤ e →
    d+depth (foldedScratchOracleTask.pars x) ≤ lim.depth → e+scratch (foldedScratchOracleTask.pars x) ≤ lim.space →
    (lim.space : ℤ) ≤ lim.word → (word (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word →
    IMeets lim P (base+entry) d [(gh.lay : ℤ),(e : ℤ)] mem live (C*(l2wbvPreWork x hp+x.n^2*(Nat.log 2 x.n+1)^2+1))
      fun ret μ' live' => ∃ pg f : ℕ, ret = (pg : ℤ) ∧ e ≤ pg ∧ e ≤ f ∧
        f ≤ e+scratch (foldedScratchOracleTask.pars x) ∧ live ⊆ live' ∧
        (∀ z < e, μ' z = mem z) ∧ L2WBVPreAt x hp μ' live' pg f

/-- The residue procedure `[lay, e] ↦ rt`. -/
structure L2WBVRes (ps : PlanStage) where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : ℕ
  scratch : List ℕ → ℕ
  scratch_poly : ∃ s k : ℕ, ∀ pars, scratch pars ≤ polyBound s k pars
  word : List ℕ → ℕ
  word_poly : ∃ s k : ℕ, ∀ pars, word pars ≤ polyBound s k pars
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)
      (source : ℕ → ℤ) (plan : Plan x hp) (gh : L2Ghost) (mem : ℕ → ℤ) (live : Set ℤ) (e : ℕ),
    L2LaidAt ps lim x hp source plan gh mem live gh.lay → gh.lay+11 ≤ e →
    d+depth ≤ lim.depth → e+scratch (foldedScratchOracleTask.pars x) ≤ lim.space →
    (lim.space : ℤ) ≤ lim.word → (word (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word →
    IMeets lim P (base+entry) d [(gh.lay : ℤ),(e : ℤ)] mem live
      (C*(h2EnvU (foldedScratchOracleTask.pars x)+1))
      fun ret μ' live' => ∃ rt f : ℕ, ret = (rt : ℤ) ∧ e ≤ f ∧
        f ≤ e+scratch (foldedScratchOracleTask.pars x) ∧ live ⊆ live' ∧
        (∀ z, (z < e ∨ f ≤ z) → μ' z = mem z) ∧ L2WBVResAt x source μ' live' rt e f

/-- The bucket procedure `[r, lay, d₁, e] ↦ so`. -/
structure L2WBVSort (ps : PlanStage) where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : ℕ
  scratch : List ℕ → ℕ
  scratch_poly : ∃ s k : ℕ, ∀ pars, scratch pars ≤ polyBound s k pars
  word : List ℕ → ℕ
  word_poly : ∃ s k : ℕ, ∀ pars, word pars ≤ polyBound s k pars
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (gh : L2Ghost) (mem : ℕ → ℤ) (live : Set ℤ)
      (r fr e₀ d₁ f₁ e : ℕ) (D : List (L2WJob (mid x hp) (outer x hp))),
    L2LaidAt ps lim x hp source plan gh mem live gh.lay → gh.lay+11 ≤ r →
    L2WPlanOut x hp hn source plan D →
    L2WPlanAt D gh.lay (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card mem live r fr →
    fr ≤ e₀ → L2WBDirAt D mem live d₁ e₀ f₁ → f₁ ≤ e →
    d+depth ≤ lim.depth → e+scratch (foldedScratchOracleTask.pars x) ≤ lim.space →
    (lim.space : ℤ) ≤ lim.word → (word (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word →
    IMeets lim P (base+entry) d [(r : ℤ),(gh.lay : ℤ),(d₁ : ℤ),(e : ℤ)] mem live
      (C*(l2wBankWork x hp plan+(D.map l2wPanelWork).sum+1))
      fun ret μ' live' => ∃ so f : ℕ, ret = (so : ℤ) ∧ e ≤ f ∧
        f ≤ e+scratch (foldedScratchOracleTask.pars x) ∧ live ⊆ live' ∧
        (∀ z, (z < e ∨ f ≤ z) → μ' z = mem z) ∧
        ∀ m dk rk : ℕ, Seg mem d₁ [(f₁ : ℤ),(m : ℤ),(dk : ℤ),(rk : ℤ)] →
          L2WBVSortAt (plan.shiftsL.length*plan.shiftsR.length) μ' live' dk m so e f

/-- The cell procedure `[r, lay, B, d₁, rt, so] ↦ d₂`. Its scratch starts at `e = mem so`. -/
structure L2WBVCells (ps : PlanStage) where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : ℕ
  scratch : List ℕ → ℕ
  scratch_poly : ∃ s k : ℕ, ∀ pars, scratch pars ≤ polyBound s k pars
  word : List ℕ → ℕ
  word_poly : ∃ s k : ℕ, ∀ pars, word pars ≤ polyBound s k pars
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (gh : L2Ghost) (mem : ℕ → ℤ) (live : Set ℤ)
      (r fr e₀ d₁ f₁ pg fp rt e₁ so e : ℕ) (D : List (L2WJob (mid x hp) (outer x hp))),
    L2LaidAt ps lim x hp source plan gh mem live gh.lay → gh.lay+11 ≤ r →
    L2WPlanOut x hp hn source plan D →
    L2WPlanAt D gh.lay (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card mem live r fr →
    fr ≤ e₀ → L2WBDirAt D mem live d₁ e₀ f₁ →
    L2WBVPreAt x hp mem live pg fp → f₁ ≤ pg → fp ≤ rt →
    L2WBVResAt x source mem live rt f₁ e₁ →
    (∀ m dk rk : ℕ, Seg mem d₁ [(f₁ : ℤ),(m : ℤ),(dk : ℤ),(rk : ℤ)] →
      L2WBVSortAt (plan.shiftsL.length*plan.shiftsR.length) mem live dk m so e₁ e) →
    d+depth ≤ lim.depth → e+scratch (foldedScratchOracleTask.pars x) ≤ lim.space →
    (lim.space : ℤ) ≤ lim.word → (word (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word →
    IMeets lim P (base+entry) d
      [(r : ℤ),(gh.lay : ℤ),((selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card : ℤ),(d₁ : ℤ),
        (rt : ℤ),(so : ℤ),(pg : ℤ)]
      mem live (C*(l2wBankWork x hp plan+(D.map l2wPanelWork).sum+1))
      fun ret μ' live' => ∃ d₂ f₂ : ℕ, ret = (d₂ : ℤ) ∧ e ≤ f₂ ∧
        f₂ ≤ e+scratch (foldedScratchOracleTask.pars x) ∧ live ⊆ live' ∧
        (∀ z, (z < e ∨ f₂ ≤ z) → μ' z = mem z) ∧
        ∀ m dk rk : ℕ, Seg mem d₁ [(f₁ : ℤ),(m : ℤ),(dk : ℤ),(rk : ℤ)] →
          L2WBVecAt x hp hn source plan D μ' live' dk m d₂ e f₂

/-! ## The parts -/

set_option linter.unusedVariables false in
/-- (prelude, native M) -/
def frontierL2WBV_prelude.stmt (ps : PlanStage) (_ : Nonempty (L2WBVPre ps)) :
    Prop := True

set_option linter.unusedVariables false in
/-- (preFits, math) The prelude work fits the bank clock up to a constant. Proof: the bank work
is at least the root line `12^W·(2W+1)`, since `good ≥ 1` (`l2bk_good_pos`), bands, runs and
slabs are `≥ 1` (`n ≥ 1`), and shifts are `≥ 1` (by `PlanGood`, since the catalog is nonempty).
Then `12^W ≥ 2^W·6^W ≥ 2^k·C(W,M)·(W+1)^6` for `W ≥ 30`, and small `W` go into `C`. -/
def frontierL2WBV_preFits.stmt (ps : PlanStage) (_ : ∃ C : ℕ, ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p),
    0 < x.n → ∀ (plan : Plan x hp), PlanGood x hp plan ps.pairC →
    l2wbvPreWork x hp ≤ C*(l2wBankWork x hp plan+h2EnvU (foldedScratchOracleTask.pars x)+1)) :
    Prop := True

set_option linter.unusedVariables false in
/-- (res, native S/M) The residue table. -/
def frontierL2WBV_res.stmt (ps : PlanStage) (_ : Nonempty (L2WBVRes ps)) :
    Prop := True

set_option linter.unusedVariables false in
/-- (sort, native M) The buckets by cell. -/
def frontierL2WBV_sort.stmt (ps : PlanStage) (_ : Nonempty (L2WBVSort ps)) :
    Prop := True

set_option linter.unusedVariables false in
/-- (cells, native XL) Raw tables, channel roots, outer transforms, columns. -/
def frontierL2WBV_cells.stmt (ps : PlanStage) (_ : Nonempty (L2WBVCells ps)) :
    Prop := True

/-! ## Transport lemmas -/

theorem l2wbDirAt_transport {M k : ℕ} {D : List (L2WJob M k)} {mem mem' : ℕ → ℤ} {live live' : Set ℤ}
    {d₁ e f₁ : ℕ} (h : L2WBDirAt D mem live d₁ e f₁) (hSame : ∀ z < f₁, mem' z = mem z)
    (hLive : live ⊆ live') : L2WBDirAt D mem' live' d₁ e f₁ := by
  obtain ⟨m,dk,rk,hSeg,hSp,h1,h2,h3,h4,hSpk,h5,h6,hSpr,hWit,hUniq,hRank⟩ := h
  have sp {a n : ℤ} (h : oracleLightDenseSpan live a n) : oracleLightDenseSpan live' a n :=
    fun i h1 h2 => hLive (h i h1 h2)
  have hkey : ∀ i < m, ∀ (jw : Fin D.length) (vw : ℕ),
      (Seg mem' (dk+15*i) (l2wbColKey D[jw] vw ++ [(jw.val : ℤ),(vw : ℤ)]) ↔
        Seg mem (dk+15*i) (l2wbColKey D[jw] vw ++ [(jw.val : ℤ),(vw : ℤ)])) := by
    intro i hi jw vw
    have hl : (l2wbColKey D[jw] vw ++ [(jw.val : ℤ),(vw : ℤ)]).length = 15 := by
      simp [l2wbColKey,l2wGroupWords]
    constructor
    · intro hs t ht
      rw [← hSame _ (by rw [hl] at ht; nlinarith)]; exact hs t ht
    · intro hs t ht
      rw [hSame _ (by rw [hl] at ht; nlinarith)]; exact hs t ht
  refine ⟨m,dk,rk,fun t ht => ?_,sp hSp,h1,h2,h3,h4,sp hSpk,h5,h6,sp hSpr,fun i hi => ?_,
    fun i hi i' hi' jw jw' vw vw' a b c => hUniq i hi i' hi' jw jw' vw vw'
      ((hkey i hi jw vw).1 a) ((hkey i' hi' jw' vw').1 b) c,fun j => ?_⟩
  · have : t < 4 := by simpa using ht
    rw [hSame _ (by omega)]; exact hSeg t ht
  · obtain ⟨jw,vw,hv,hs⟩ := hWit i hi
    exact ⟨jw,vw,hv,(hkey i hi jw vw).2 hs⟩
  · obtain ⟨rp,a1,a2,a3,a4,a5⟩ := hRank j
    have hj := j.isLt
    refine ⟨rp,by rw [hSame _ (by omega)]; exact a1,a2,a3,sp a4,fun v hv => ?_⟩
    obtain ⟨i,hi,b1,b2⟩ := a5 v hv
    exact ⟨i,hi,by rw [hSame _ (by omega)]; exact b1,fun jw vw hs => b2 jw vw ((hkey i hi jw vw).1 hs)⟩

theorem l2wbvResAt_transport {x : OracleInst} {source mem mem' : ℕ → ℤ} {live live' : Set ℤ}
    {rt e f : ℕ} (h : L2WBVResAt x source mem live rt e f) (hSame : ∀ z < f, mem' z = mem z)
    (hLive : live ⊆ live') : L2WBVResAt x source mem' live' rt e f := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := h
  refine ⟨h1,h2,by rw [hSame _ (by omega)]; exact h3,fun i a b => hLive (h4 i a b),fun a ha b hb => ?_⟩
  have hab : a*x.n+b < x.n*x.n := by nlinarith
  obtain ⟨c1,c2⟩ := h5 a ha b hb
  exact ⟨by rw [hSame _ (by omega)]; exact c1,by rw [hSame _ (by omega)]; exact c2⟩

theorem l2wbVecAt_mono {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
    {plan : Plan x hp} {D : List (L2WJob (mid x hp) (outer x hp))} {mem : ℕ → ℤ} {live : Set ℤ}
    {dk m d₂ e e' f₂ : ℕ} (h : L2WBVecAt x hp hn source plan D mem live dk m d₂ e f₂) (he : e' ≤ e) :
    L2WBVecAt x hp hn source plan D mem live dk m d₂ e' f₂ := by
  obtain ⟨vt,h1,h2,h3,h4,h5,h6,h7,h8⟩ := h
  refine ⟨vt,h1,h2,by omega,h4,by omega,h6,h7,fun inst hW hG i hi jw vw hs => ?_⟩
  obtain ⟨q,a1,a2,a3,a4,a5,a6⟩ := h8 inst hW hG i hi jw vw hs
  exact ⟨q,a1,a2,by omega,a4,a5,a6⟩

/-! ## Glue -/

/-- The vector body (frame `[r, lay, B, d₁]`). -/
def l2wbvBody (pPre pRes pSort pCells : ℕ) : Stmt :=
  .call pPre [v 1, M (v 3)] 4 ;; .call pRes [v 1, M (v 4)] 5 ;; .call pSort [v 0, v 1, v 3, M (v 5)] 6 ;;
  .call pCells [v 0, v 1, v 2, v 3, v 5, v 6, v 4] 7 ;; .set 0 (v 7)

def l2wbvLib {ps : PlanStage} (Q : L2WBVPre ps) (R : L2WBVRes ps) (S : L2WBVSort ps) (Cl : L2WBVCells ps)
    (base : ℕ) : Program :=
  let a := (Q.lib (base+1)).length
  let b := (R.lib (base+1+a)).length
  let c := (S.lib (base+1+a+b)).length
  [l2wbvBody (base+1+Q.entry) (base+1+a+R.entry) (base+1+a+b+S.entry) (base+1+a+b+c+Cl.entry)] ++
    Q.lib (base+1) ++ R.lib (base+1+a) ++ S.lib (base+1+a+b) ++ Cl.lib (base+1+a+b+c)

theorem l2wbvLib_installed {ps : PlanStage} (Q : L2WBVPre ps) (R : L2WBVRes ps) (S : L2WBVSort ps)
    (Cl : L2WBVCells ps) {P : Program} {base : ℕ} (h : Installed P base (l2wbvLib Q R S Cl base)) :
    let a := (Q.lib (base+1)).length
    let b := (R.lib (base+1+a)).length
    let c := (S.lib (base+1+a+b)).length
    P[base+0]? = some (l2wbvBody (base+1+Q.entry) (base+1+a+R.entry) (base+1+a+b+S.entry)
      (base+1+a+b+c+Cl.entry)) ∧
    Installed P (base+1) (Q.lib (base+1)) ∧ Installed P (base+1+a) (R.lib (base+1+a)) ∧
    Installed P (base+1+a+b) (S.lib (base+1+a+b)) ∧ Installed P (base+1+a+b+c) (Cl.lib (base+1+a+b+c)) := by
  intro a b c
  have hL : l2wbvLib Q R S Cl base = [l2wbvBody (base+1+Q.entry) (base+1+a+R.entry) (base+1+a+b+S.entry)
      (base+1+a+b+c+Cl.entry)] ++ (Q.lib (base+1) ++ (R.lib (base+1+a) ++ (S.lib (base+1+a+b) ++
        Cl.lib (base+1+a+b+c)))) := by simp [l2wbvLib,a,b,c]
  rw [hL] at h
  have hQ : (Q.lib (base+1)).length = a := rfl
  have hR : (R.lib (base+1+a)).length = b := rfl
  have hS : (S.lib (base+1+a+b)).length = c := rfl
  refine ⟨by rw [h 0 (by simp)]; simp,fun i hi => ?_,fun i hi => ?_,fun i hi => ?_,fun i hi => ?_⟩
  · have := h (1+i) (by simp; omega)
    rw [show base+(1+i) = base+1+i by omega] at this
    rw [this,List.getElem?_append_right (by simp <;> omega),List.getElem?_append_left (by simp; omega)]
    simp
  · have := h (1+a+i) (by simp; omega)
    rw [show base+(1+a+i) = base+1+a+i by omega] at this
    rw [this,List.getElem?_append_right (by simp <;> omega),List.getElem?_append_right (by simp; omega),
      List.getElem?_append_left (by simp; omega)]
    simp [hQ]
    try (congr 1; omega)
  · have := h (1+a+b+i) (by simp; omega)
    rw [show base+(1+a+b+i) = base+1+a+b+i by omega] at this
    rw [this,List.getElem?_append_right (by simp <;> omega),List.getElem?_append_right (by simp; omega),
      List.getElem?_append_right (by simp; omega),List.getElem?_append_left (by simp; omega)]
    simp [hQ,hR]
    congr 1; omega
  · have := h (1+a+b+c+i) (by simp; omega)
    rw [show base+(1+a+b+c+i) = base+1+a+b+c+i by omega] at this
    rw [this,List.getElem?_append_right (by simp <;> omega),List.getElem?_append_right (by simp; omega),
      List.getElem?_append_right (by simp; omega),List.getElem?_append_right (by simp; omega)]
    simp [hQ,hR,hS]
    congr 1; omega

theorem l2wbv_word_split (a b c e : ℕ) (lw : ℤ) (h : ((a+b+c+e : ℕ) : ℤ) ≤ lw) :
    (a : ℤ) ≤ lw ∧ (b : ℤ) ≤ lw ∧ (c : ℤ) ≤ lw ∧ (e : ℤ) ≤ lw := by
  push_cast at h; omega



end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, B2 proper: sub-skeleton of the cell procedure `L2WBVCells`

`frontierL2WBV_cells_of` proves `type_of% @frontierL2WBV_cells` from one native procedure and
three math facts.

* **cell** `[r, lay, B, d₁, rt, so, s, vt, g] ↦ g'` (native XL): the work of one bucket `s`. From the
  cell words of the bucket (bands, blocks, slab, run, shift pair, side) and the residue table
  it builds the raw table (`l2bkRawAt`, `12^{M+k}` words). Then it builds the channel roots and,
  for each start, opposite axis and channel, the cyclic component and the outer transform. For
  each key `i` of the bucket it writes the column `l2wBEntry D[jw] · vw` at a fresh `q_i ∈ [g, g')`
  and `[q_i, inner]` at `vt+2i`. Its own workspace also lies in `[g, g')`.
  Time `C·(l2wbvCellWork + Σ_{keys of s} (inner+1))`.
* **count** (math): the number of buckets is at most `l2wbvCellCount`. Buckets have pairwise
  distinct cells, and every cell lies in the box of `l2wBankWork`.
* **mass** (math): `Σ_{i<m} (inner_i+1) ≤ 2·Σ l2wPanelWork`.
* **space** (math): `m + Σ_{i<m} inner_i` is polynomial in `pars`.

Driver body (frame `[r, lay, B, d₁, rt, so]`):
```
v6 := M(so) ; v7 := v6 + 2·M(d₁+1)
for v8 < M(so+1): v7 := call cell [r, lay, B, d₁, rt, so, v8, v6, v7]
M(v7) := v7+2 ; M(v7+1) := v6 ; return v7
```
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## Counts -/

/-- The number of cells of `l2wBankWork`. -/
def l2wbvCellCount (x : OracleInst) (hp : 0 < x.p) (plan : Plan x hp) : ℕ :=
  (x.n*oracleUnitSide x.p/selectorPhysicalBandWidth (selectorPhysicalGoodCatalog (mid x hp) (outer x hp))+1)^2*
    ((x.n+x.s-1)/x.s)*runs x hp*(plan.shiftsL.length*plan.shiftsR.length)*2*
    (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card^2

/-- The work of one cell in `l2wBankWork`: the root line and the Yates line. -/
def l2wbvCellWork (x : OracleInst) (hp : 0 < x.p) : ℕ :=
  12^(mid x hp+outer x hp)*(2*(mid x hp+outer x hp)+1)+
    outer x hp*2*(4^(2*outer x hp)/2^l2Win x hp+1)*
      (∑ a ∈ Finset.range (selectorLowFullFoldCutoff (mid x hp)),
        (2*mid x hp).choose a*binaryBallVolume (l2Win x hp) ((mid x hp-a)/2*l2Win x hp/outer x hp))*
      selectorLowFullFoldCutoff (mid x hp)*(2*outer x hp+1)

theorem l2wBankWork_cells (x : OracleInst) (hp : 0 < x.p) (plan : Plan x hp) :
    l2wBankWork x hp plan = l2wbvCellCount x hp plan*l2wbvCellWork x hp := rfl

/-- The inner size of a remaining budget (`l2wInner` as a range sum). -/
def l2wbvInner (x : OracleInst) (hp : 0 < x.p) (rem : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (l2wCapOf x hp rem+1), (l2Win x hp).choose j

theorem l2wInner_eq_bv {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} [NeZero (outer x hp)]
    (hW : l2Win x hp ≤ outer x hp) (g : L2WGroup (mid x hp) (outer x hp)) :
    l2wInner x hp hW g = l2wbvInner x hp g.rem := by
  unfold l2wInner l2wbvInner
  exact Fin.sum_univ_eq_sum_range (fun j => (l2Win x hp).choose j) _

/-- The inner size of key `i`, read from its `rem` word. -/
def l2wbvInnerAt (x : OracleInst) (hp : 0 < x.p) (mem : ℕ → ℤ) (dk i : ℕ) : ℕ :=
  l2wbvInner x hp (mem (dk+15*i+7)).toNat

/-- Key `i` is done: its column lies in `[lo, hi)` and `[q, inner]` stands at `vt+2i`. -/
def L2WBVKeyDone (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)
    (plan : Plan x hp) (D : List (L2WJob (mid x hp) (outer x hp))) (mem : ℕ → ℤ) (live : Set ℤ)
    (dk vt i lo hi : ℕ) : Prop :=
  ∀ (_ : NeZero (outer x hp)) (hW : l2Win x hp ≤ outer x hp), L2WPlanGood x hp hn source plan hW D →
    ∀ (jw : Fin D.length) (vw : ℕ), Seg mem (dk+15*i) (l2wbColKey D[jw] vw ++ [(jw.val : ℤ),(vw : ℤ)]) →
      ∃ q : ℕ, mem (vt+2*i) = q ∧ mem (vt+2*i+1) = l2wInner x hp hW D[jw].grp ∧ lo ≤ q ∧
        q+l2wInner x hp hW D[jw].grp ≤ hi ∧ oracleLightDenseSpan live q (l2wInner x hp hW D[jw].grp) ∧
        ∀ c < l2wInner x hp hW D[jw].grp, mem (q+c) = l2wBEntry x hp hn source plan hW D[jw] c vw

/-! ## The cell procedure -/

/-- One bucket `s`, `[r, lay, B, d₁, rt, so, s, vt, g] ↦ g'`. -/
structure L2WBVCell (ps : PlanStage) where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : ℕ
  scratch : List ℕ → ℕ
  scratch_poly : ∃ s k : ℕ, ∀ pars, scratch pars ≤ polyBound s k pars
  word : List ℕ → ℕ
  word_poly : ∃ s k : ℕ, ∀ pars, word pars ≤ polyBound s k pars
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (gh : L2Ghost) (mem : ℕ → ℤ) (live : Set ℤ)
      (r fr e₀ d₁ f₁ pg fp rt e₁ so e m dk rk ns ord sb s vt g : ℕ) (π bd : ℕ → ℕ)
      (D : List (L2WJob (mid x hp) (outer x hp))),
    L2LaidAt ps lim x hp source plan gh mem live gh.lay → gh.lay+11 ≤ r →
    L2WPlanOut x hp hn source plan D →
    L2WPlanAt D gh.lay (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card mem live r fr →
    fr ≤ e₀ → L2WBDirAt D mem live d₁ e₀ f₁ → Seg mem d₁ [(f₁ : ℤ),(m : ℤ),(dk : ℤ),(rk : ℤ)] →
    L2WBVPreAt x hp mem live pg fp → f₁ ≤ pg → fp ≤ rt →
    L2WBVResAt x source mem live rt f₁ e₁ →
    L2WBVBuckets (plan.shiftsL.length*plan.shiftsR.length) mem live dk m so e₁ e ns ord sb π bd →
    s < ns → e ≤ vt → vt+2*m ≤ g →
    d+depth ≤ lim.depth →
    g+(∑ t ∈ Finset.Ico (bd s) (bd (s+1)), l2wbvInnerAt x hp mem dk (π t))+
      scratch (foldedScratchOracleTask.pars x) ≤ lim.space →
    (lim.space : ℤ) ≤ lim.word → (word (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word →
    IMeets lim P (base+entry) d
      [(r : ℤ),(gh.lay : ℤ),((selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card : ℤ),(d₁ : ℤ),
        (rt : ℤ),(so : ℤ),(s : ℤ),(vt : ℤ),(g : ℤ),(pg : ℤ)]
      mem live (C*(l2wbvCellWork x hp+
        ∑ t ∈ Finset.Ico (bd s) (bd (s+1)), (l2wbvInnerAt x hp mem dk (π t)+1)))
      fun ret μ' live' => ∃ g' : ℕ, ret = (g' : ℤ) ∧ g ≤ g' ∧
        g' ≤ g+(∑ t ∈ Finset.Ico (bd s) (bd (s+1)), l2wbvInnerAt x hp mem dk (π t))+
          scratch (foldedScratchOracleTask.pars x) ∧ live ⊆ live' ∧
        (∀ z, (z < g ∨ g' ≤ z) →
          (∀ t, bd s ≤ t → t < bd (s+1) → z ≠ vt+2*π t ∧ z ≠ vt+2*π t+1) → μ' z = mem z) ∧
        ∀ t, bd s ≤ t → t < bd (s+1) →
          ((vt+2*π t : ℕ) : ℤ) ∈ live' ∧ ((vt+2*π t+1 : ℕ) : ℤ) ∈ live' ∧
          L2WBVKeyDone x hp hn source plan D μ' live' dk vt (π t) g g'

/-! ## The math parts -/

set_option linter.unusedVariables false in
/-- (count, math M) For a good plan, the buckets are at most the cells of `l2wBankWork`. -/
def frontierL2WBV_count.stmt (ps : PlanStage) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {lim : Limits} {gh : L2Ghost} {mem : ℕ → ℤ} {live : Set ℤ}
    {e₀ d₁ f₁ m dk rk so e₁ e ns ord sb : ℕ} {π bd : ℕ → ℕ}
    {D : List (L2WJob (mid x hp) (outer x hp))}
    (hLaid : L2LaidAt ps lim x hp source plan gh mem live gh.lay)
    (hOut : L2WPlanOut x hp hn source plan D) (hDir : L2WBDirAt D mem live d₁ e₀ f₁)
    (hSeg : Seg mem d₁ [(f₁ : ℤ),(m : ℤ),(dk : ℤ),(rk : ℤ)])
    (hB : L2WBVBuckets (plan.shiftsL.length*plan.shiftsR.length) mem live dk m so e₁ e ns ord sb π bd) (_ :
    ns ≤ l2wbvCellCount x hp plan) :
    Prop := True

set_option linter.unusedVariables false in
/-- (mass, math M) The columns of the distinct keys fit the panel work. -/
def frontierL2WBV_mass.stmt {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {mem : ℕ → ℤ} {live : Set ℤ}
    {e₀ d₁ f₁ m dk rk : ℕ} {D : List (L2WJob (mid x hp) (outer x hp))}
    (hOut : L2WPlanOut x hp hn source plan D) (hDir : L2WBDirAt D mem live d₁ e₀ f₁)
    (hSeg : Seg mem d₁ [(f₁ : ℤ),(m : ℤ),(dk : ℤ),(rk : ℤ)]) (_ :
    ∑ i ∈ Finset.range m, (l2wbvInnerAt x hp mem dk i+1) ≤ 2*(D.map l2wPanelWork).sum) :
    Prop := True

set_option linter.unusedVariables false in
/-- (space, math S/M) The keys and their columns take polynomial space. -/
def frontierL2WBV_space.stmt (pairC : ℕ) (_ : ∃ s k : ℕ, ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)
    (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (mem : ℕ → ℤ) (live : Set ℤ)
    (e₀ d₁ f₁ m dk rk : ℕ) (D : List (L2WJob (mid x hp) (outer x hp))),
    PlanGood x hp plan pairC → L2WPlanOut x hp hn source plan D → L2WBDirAt D mem live d₁ e₀ f₁ →
    Seg mem d₁ [(f₁ : ℤ),(m : ℤ),(dk : ℤ),(rk : ℤ)] →
    m+∑ i ∈ Finset.range m, l2wbvInnerAt x hp mem dk i ≤ polyBound s k (foldedScratchOracleTask.pars x)) :
    Prop := True

set_option linter.unusedVariables false in
/-- (cell, native XL) One bucket. -/
def frontierL2WBV_cell.stmt (ps : PlanStage) (_ : Nonempty (L2WBVCell ps)) :
    Prop := True


/-! ## Helpers -/

theorem l2wbv_bd_mono {bd : ℕ → ℕ} {ns : ℕ} (h : ∀ s < ns, bd s < bd (s+1)) {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ ns) : bd a ≤ bd b := by
  induction b with
  | zero => obtain rfl : a = 0 := by omega
            exact le_rfl
  | succ b ih =>
    rcases Nat.lt_or_ge a (b+1) with h1|h1
    · exact (ih (by omega) (by omega)).trans (h b (by omega)).le
    · obtain rfl : a = b+1 := by omega
      exact le_rfl

theorem l2wbv_bd_ge {bd : ℕ → ℕ} {ns : ℕ} (h : ∀ s < ns, bd s < bd (s+1)) {a : ℕ} (ha : a ≤ ns) :
    a ≤ bd a := by
  induction a with
  | zero => omega
  | succ a ih => have := ih (by omega); have := h a (by omega); omega

theorem l2wbv_sum_buckets (f : ℕ → ℕ) {bd : ℕ → ℕ} {ns : ℕ} (h0 : bd 0 = 0)
    (h : ∀ s < ns, bd s < bd (s+1)) {n : ℕ} (hn : n ≤ ns) :
    ∑ j ∈ Finset.range n, ∑ t ∈ Finset.Ico (bd j) (bd (j+1)), f t = ∑ t ∈ Finset.range (bd n), f t := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih (by omega),Finset.sum_range_add_sum_Ico _ (h n (by omega)).le]

theorem l2wbvCellAt_congr {sh : ℕ} {mem mem' : ℕ → ℤ} {dk i : ℕ}
    (h : ∀ c < 15, mem' (dk+15*i+c) = mem (dk+15*i+c)) :
    l2wbvCellAt sh mem' dk i = l2wbvCellAt sh mem dk i := by
  have h0 := h 0 (by norm_num)
  simp only [Nat.add_zero] at h0
  unfold l2wbvCellAt
  rw [h0,h 1 (by norm_num),h 2 (by norm_num),h 3 (by norm_num),h 10 (by norm_num),h 4 (by norm_num),
    h 11 (by norm_num),h 5 (by norm_num)]

theorem l2wbvBuckets_transport {sh : ℕ} {mem mem' : ℕ → ℤ} {live live' : Set ℤ}
    {dk m so e f ns ord sb : ℕ} {π bd : ℕ → ℕ}
    (h : L2WBVBuckets sh mem live dk m so e f ns ord sb π bd) (hdk : dk+15*m ≤ f)
    (hSame : ∀ z < f, mem' z = mem z) (hLive : live ⊆ live') :
    L2WBVBuckets sh mem' live' dk m so e f ns ord sb π bd := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18⟩ := h
  have sp {a n : ℤ} (h : oracleLightDenseSpan live a n) : oracleLightDenseSpan live' a n :=
    fun i a b => hLive (h i a b)
  have hc : ∀ i < m, l2wbvCellAt sh mem' dk i = l2wbvCellAt sh mem dk i := fun i hi =>
    l2wbvCellAt_congr (fun c hc => hSame _ (by omega))
  have hbm : ∀ s < ns, bd (s+1) ≤ m := fun s hs => by
    rw [← h15]; exact l2wbv_bd_mono h16 (by omega) le_rfl
  refine ⟨fun t ht => ?_,sp h2,h3,h4,h5,h6,sp h7,h8,h9,sp h10,fun t ht => ?_,h12,fun s hs => ?_,h14,h15,
    h16,fun s hs t a b => ?_,fun s hs s' hs' hq => ?_⟩
  · have : t < 4 := by simpa using ht
    rw [hSame _ (by omega)]; exact h1 t ht
  · rw [hSame _ (by omega)]; exact h11 t ht
  · rw [hSame _ (by omega)]; exact h13 s hs
  · have := hbm s hs; have := h16 s hs
    rw [hc _ (h11 t (by omega)).2,hc _ (h11 (bd s) (by omega)).2]
    exact h17 s hs t a b
  · have := hbm s hs; have := h16 s hs; have := hbm s' hs'; have := h16 s' hs'
    rw [hc _ (h11 (bd s) (by omega)).2,hc _ (h11 (bd s') (by omega)).2] at hq
    exact h18 s hs s' hs' hq

theorem l2wbvKeyDone_mono {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {D : List (L2WJob (mid x hp) (outer x hp))}
    {μ μ' : ℕ → ℤ} {live live' : Set ℤ} {dk vt i lo hi lo' hi' : ℕ}
    (h : L2WBVKeyDone x hp hn source plan D μ live dk vt i lo hi) (hlo : lo' ≤ lo) (hhi : hi ≤ hi')
    (hLive : live ⊆ live')
    (hS : ∀ z, (lo ≤ z ∧ z < hi) ∨ z = vt+2*i ∨ z = vt+2*i+1 ∨ (dk+15*i ≤ z ∧ z < dk+15*i+15) →
      μ' z = μ z) :
    L2WBVKeyDone x hp hn source plan D μ' live' dk vt i lo' hi' := by
  intro inst hW hG jw vw hs
  have hs' : Seg μ (dk+15*i) (l2wbColKey D[jw] vw ++ [(jw.val : ℤ),(vw : ℤ)]) := fun t ht => by
    have : t < 15 := by simpa [l2wbColKey,l2wGroupWords] using ht
    rw [← hS _ (Or.inr (Or.inr (Or.inr ⟨by omega,by omega⟩)))]; exact hs t ht
  obtain ⟨q,a1,a2,a3,a4,a5,a6⟩ := h inst hW hG jw vw hs'
  refine ⟨q,by rw [hS _ (Or.inr (Or.inl rfl))]; exact a1,
    by rw [hS _ (Or.inr (Or.inr (Or.inl rfl)))]; exact a2,by omega,by omega,
    fun t a b => hLive (a5 t a b),fun c hc => ?_⟩
  rw [hS _ (Or.inl ⟨by omega,by omega⟩)]; exact a6 c hc

theorem l2wbv_polyBound_mul (s k s' k' : ℕ) (pars : List ℕ) :
    polyBound s k pars*polyBound s' k' pars = polyBound (s+s') (k+k') pars := by
  unfold polyBound; ring

theorem l2wbv_polyBound_pos (s k : ℕ) (pars : List ℕ) : 1 ≤ polyBound s k pars := by
  have := h2Q_polyBound_ge s k pars
  rcases Nat.eq_zero_or_pos s with rfl|h
  · unfold polyBound
    have : 1 ≤ ((pars.map (· + 1)).prod)^k := Nat.pow_pos (List.prod_pos (by simp))
    simpa using this
  · omega

/-- The image of the bucket order is all of `[0, m)`. -/
theorem l2wbv_perm_surj {m : ℕ} {π : ℕ → ℕ} (hlt : ∀ t < m, π t < m)
    (hinj : ∀ t < m, ∀ t' < m, π t = π t' → t = t') (i : ℕ) (hi : i < m) : ∃ t < m, π t = i := by
  have hsub : (Finset.range m).image π ⊆ Finset.range m := by
    intro y hy
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_range.mpr (hlt t (Finset.mem_range.mp ht))
  have hcard : (Finset.range m).card ≤ ((Finset.range m).image π).card := by
    rw [Finset.card_image_of_injOn (fun a ha b hb hab => hinj a (by simpa using ha) b (by simpa using hb) hab)]
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have : i ∈ (Finset.range m).image π := by rw [heq]; exact Finset.mem_range.mpr hi
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp this
  exact ⟨t,Finset.mem_range.mp ht,rfl⟩

theorem l2wbv_sum_perm_le (f : ℕ → ℕ) {m : ℕ} {π : ℕ → ℕ} (hlt : ∀ t < m, π t < m)
    (hinj : ∀ t < m, ∀ t' < m, π t = π t' → t = t') :
    ∑ t ∈ Finset.range m, f (π t) ≤ ∑ i ∈ Finset.range m, f i := by
  rw [← Finset.sum_image (g := π) (f := f)
    (fun a ha b hb hab => hinj a (by simpa using ha) b (by simpa using hb) hab)]
  apply Finset.sum_le_sum_of_subset
  intro y hy
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hy
  exact Finset.mem_range.mpr (hlt t (Finset.mem_range.mp ht))

/-! ## Glue -/

/-- The loop invariant before bucket `j`, with the cursor at `g`. -/
def L2WBVLoopInv (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)
    (plan : Plan x hp) (D : List (L2WJob (mid x hp) (outer x hp))) (mem : ℕ → ℤ) (live : Set ℤ)
    (dk m e S : ℕ) (π bd : ℕ → ℕ) (j g : ℕ) (μ : ℕ → ℤ) (live' : Set ℤ) : Prop :=
  e+2*m ≤ g ∧ g ≤ e+2*m+(∑ t ∈ Finset.range (bd j), l2wbvInnerAt x hp mem dk (π t))+j*S ∧
  live ⊆ live' ∧ (∀ z, (z < e ∨ g ≤ z) → μ z = mem z) ∧
  ∀ t < bd j, ((e+2*π t : ℕ) : ℤ) ∈ live' ∧ ((e+2*π t+1 : ℕ) : ℤ) ∈ live' ∧
    L2WBVKeyDone x hp hn source plan D μ live' dk e (π t) (e+2*m) g

/-- The driver body (frame `[r, lay, B, d₁, rt, so]`). -/
def l2wbvCellsBody (pCell : ℕ) : Stmt :=
  .set 7 (M (v 5)) ;; .set 8 (v 7 +' k 2 *' M (v 3 +' k 1)) ;;
  .for 9 (M (v 5 +' k 1)) (.call pCell [v 0, v 1, v 2, v 3, v 4, v 5, v 9, v 7, v 8, v 6] 8) ;;
  .store (v 8) (v 8 +' k 2) ;; .store (v 8 +' k 1) (v 7) ;; .set 0 (v 8)

def l2wbvCellsLib {ps : PlanStage} (Cl : L2WBVCell ps) (base : ℕ) : Program :=
  [l2wbvCellsBody (base+1+Cl.entry)] ++ Cl.lib (base+1)

theorem l2wbvCellsLib_installed {ps : PlanStage} (Cl : L2WBVCell ps) {P : Program} {base : ℕ}
    (h : Installed P base (l2wbvCellsLib Cl base)) :
    P[base+0]? = some (l2wbvCellsBody (base+1+Cl.entry)) ∧ Installed P (base+1) (Cl.lib (base+1)) := by
  refine ⟨by rw [h 0 (by simp [l2wbvCellsLib])]; simp [l2wbvCellsLib],fun i hi => ?_⟩
  have := h (1+i) (by simp [l2wbvCellsLib]; omega)
  rw [← Nat.add_assoc] at this
  rw [this,l2wbvCellsLib,List.getElem?_append_right (by simp)]
  simp only [List.length_cons,List.length_nil]
  rw [show 1+i-(0+1) = i by omega]




end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, bank keys: `frontierL2WBK_rowFree`

Equal column keys give equal stored columns in a good plan. The group words determine the group
(`l2bk_groupWords_inj`); the column of one key decodes, in either job, to requests with the same
side, copy rank, run, slab, bands and blocks, whose cyclic components agree
(`l2bk_entry_congr`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The physical band of a packed layout depends on the index only through its slab. -/
theorem l2bk_physicalWalshBand_congr {x : OracleInst} [NeZero x.p] (hp : 0 < x.p) {q q' : ℕ}
    (h : q/(x.n*x.n) = q'/(x.n*x.n)) (right : Bool) (μ : ℕ → ℤ) {k : ℕ}
    (good : Finset (WalshBandBlock (Nat.clog 4 (x.s*x.p)) k))
    (e : SelectorPhysicalSuffix good ≃ Fin (selectorPhysicalBandWidth good)) (band : ℕ) :
    (oracleUnitPackedLayout x q hp).physicalWalshBand right μ good e band =
      (oracleUnitPackedLayout x q' hp).physicalWalshBand right μ good e band := by
  funext Q normal a hh
  unfold OraclePackedLayout.physicalWalshBand OraclePackedLayout.physicalBandSource
    OraclePackedLayout.middleDecode OraclePackedLayout.middleRank FullFoldWalshRequest.blockIndices
    OraclePackedLayout.physicalBandDecode
  rw [h]
  rfl

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
  {plan : Plan x hp}

variable (x hp source) in
/-- The physical band of index `q` used by `l2Ops`. -/
def l2bkBand (q : ℕ) (right : Bool) (band : ℕ) : WalshBandTransform ℤ (mid x hp) (outer x hp) :=
  (oracleUnitPackedLayout x q hp).physicalWalshBand right source (selectorPhysicalGoodCatalog (mid x hp) (outer x hp))
    (selectorPhysicalSortedSuffixRank _) band

theorem l2bkBand_congr {q q' : ℕ} (h : q/(x.n*x.n) = q'/(x.n*x.n)) (right : Bool) (band : ℕ) :
    l2bkBand x hp source q right band = l2bkBand x hp source q' right band :=
  l2bk_physicalWalshBand_congr hp h right source _ _ band

variable (x hp source plan) in
/-- The raw half of `l2Raw`, as a function of side, endpoint index, run, shift pair, bands and
blocks. -/
def l2bkRawAt (side : Bool) (q run : ℕ) (i : Fin plan.shiftsL.length) (j : Fin plan.shiftsR.length)
    (bandL bandR : ℕ) (blockL blockR : WalshBandBlock (mid x hp) (outer x hp)) :
    AlignedRawHalf (mid x hp) (outer x hp) → ℤ :=
  let runZ : ℤ := (run : ℤ)-((mid x hp+outer x hp : ℕ) : ℤ)
  let good := selectorPhysicalGoodCatalog (mid x hp) (outer x hp)
  let pair := deterministicBinaryLocatorMatrices (mid x hp) (outer x hp) Finset.univ
  let raw := walshRegionalSourceGatedOperands good pair.1 pair.2
    (l2bkBand x hp source q false bandL) (l2bkBand x hp source q true bandR)
    plan.shiftsL plan.shiftsR plan.regions plan.sites plan.capL plan.capR i j runZ
  let eL := (binaryLocatorIndex (mid x hp) (outer x hp) blockL).symm
  let eR := (binaryLocatorIndex (mid x hp) (outer x hp) blockR).symm
  if side then fun a => raw.2 (a.1 ∘ eR,a.2 ∘ eL) else fun a => raw.1 (a.1 ∘ eL,a.2 ∘ eR)

theorem l2bk_raw_eq (ρ : L2Req x hp plan) :
    l2Raw x hp hn source plan ρ = l2bkRawAt x hp source plan ρ.1.2.1 ρ.q ρ.run ρ.copy.2.1 ρ.copy.2.2
      (l2wGeom x hp hn source plan ρ).1 (l2wGeom x hp hn source plan ρ).2.1
      (l2Ops x hp hn source plan ρ).2.1.1 (l2Ops x hp hn source plan ρ).2.1.2 := rfl

theorem l2bkRawAt_congr (side : Bool) {q q' : ℕ} (h : q/(x.n*x.n) = q'/(x.n*x.n)) (run : ℕ)
    (i : Fin plan.shiftsL.length) (j : Fin plan.shiftsR.length) (bandL bandR : ℕ)
    (blockL blockR : WalshBandBlock (mid x hp) (outer x hp)) :
    l2bkRawAt x hp source plan side q run i j bandL bandR blockL blockR =
      l2bkRawAt x hp source plan side q' run i j bandL bandR blockL blockR := by
  unfold l2bkRawAt
  rw [l2bkBand_congr h false,l2bkBand_congr h true]

/-- The cyclic component of a request depends only on its side, copy rank, run, slab, bands
and blocks. -/
theorem l2bk_comp_congr [NeZero (outer x hp)] (hW : l2Win x hp ≤ outer x hp) {ρ ρ' : L2Req x hp plan}
    (t : Fin (outer x hp)) (hs : ρ.1.2.1 = ρ'.1.2.1)
    (hc : ρ.1.1%l2Copies x hp plan = ρ'.1.1%l2Copies x hp plan) (hr : ρ.run = ρ'.run)
    (hq : ρ.q/(x.n*x.n) = ρ'.q/(x.n*x.n))
    (hg : l2wGeom x hp hn source plan ρ = l2wGeom x hp hn source plan ρ') :
    l2Comp x hp hn source plan hW ρ t = l2Comp x hp hn source plan hW ρ' t := by
  have hraw : l2Raw x hp hn source plan ρ = l2Raw x hp hn source plan ρ' := by
    have hb1 : (l2Ops x hp hn source plan ρ).2.1.1 = (l2Ops x hp hn source plan ρ').2.1.1 :=
      Subtype.ext (congrArg (fun g => g.2.2.1) hg)
    have hb2 : (l2Ops x hp hn source plan ρ).2.1.2 = (l2Ops x hp hn source plan ρ').2.1.2 :=
      Subtype.ext (congrArg (fun g => g.2.2.2) hg)
    have hl1 : (l2wGeom x hp hn source plan ρ).1 = (l2wGeom x hp hn source plan ρ').1 := by rw [hg]
    have hl2 : (l2wGeom x hp hn source plan ρ).2.1 = (l2wGeom x hp hn source plan ρ').2.1 := by rw [hg]
    rw [l2bk_raw_eq ρ,l2bk_raw_eq ρ',hs,L2Req.copy_congr hc,hr,hb1,hb2,hl1,hl2,l2bkRawAt_congr _ hq]
  unfold l2Comp
  rw [l2Opp_congr hs hc,l2Rem_congr hs hc,hraw,hs,L2Req.copy_congr hc]

/-- Words of a group determine the group. -/
theorem l2bk_groupWords_inj {M k : ℕ} {g g' : L2WGroup M k} (h : l2wGroupWords g = l2wGroupWords g') :
    g = g' := by
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10⟩ := g
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10⟩ := g'
  simp only [l2wGroupWords,List.cons.injEq,Nat.cast_inj,and_true] at h
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := h
  have e6 : a6 = b6 := by cases a6 <;> cases b6 <;> simp_all
  have e7 : a7 = b7 := by cases a7 <;> cases b7 <;> simp_all
  subst h1 h2 h5 h8 h9 e6 e7
  rw [siteMask_inj h3,siteMask_inj h4,l2wKeyCode_inj h10]

theorem l2bk_compOf_of [NeZero (outer x hp)] (hW : l2Win x hp ≤ outer x hp)
    (g : L2WGroup (mid x hp) (outer x hp)) (row : ℕ) (col : ℕ × ℕ × ℕ) (ρ : L2Req x hp plan)
    (h : ρ.1 = l2wReqOf x hp plan g row col) :
    l2wCompOf x hp hn source plan hW g row col = l2Comp x hp hn source plan hW ρ (l2wStart x hp g) := by
  have hd : l2wDec x hp plan g row col = some ρ := by
    unfold l2wDec
    dsimp only
    rw [dif_pos (by rw [← h]; exact ρ.2)]
    exact congrArg some (Subtype.ext h.symm)
  simp only [l2wCompOf,hd]
  rfl

/-- A stored entry depends only on the group, the column and the column's component. -/
theorem l2bk_BEntry_congr [NeZero (outer x hp)] (hW : l2Win x hp ≤ outer x hp)
    (J J' : L2WJob (mid x hp) (outer x hp)) (v v' : ℕ) (hv : v < J.cols.length)
    (hv' : v' < J'.cols.length) (hg : J.grp = J'.grp) (hc : J.cols[v] = J'.cols[v'])
    (hcomp : l2wCompOf x hp hn source plan hW J.grp (J.rows.headD 0) J.cols[v] =
      l2wCompOf x hp hn source plan hW J'.grp (J'.rows.headD 0) J'.cols[v']) (c : ℕ) :
    l2wBEntry x hp hn source plan hW J c v = l2wBEntry x hp hn source plan hW J' c v' := by
  obtain ⟨g,d,rs,cs⟩ := J
  obtain ⟨g',d',rs',cs'⟩ := J'
  dsimp only at hv hv' hg hc hcomp
  subst hg
  unfold l2wBEntry
  dsimp only
  by_cases h1 : c < l2wInner x hp hW g
  · rw [dif_pos ⟨h1,hv⟩,dif_pos ⟨h1,hv'⟩]
    simp only [selectorLowGroupedDegreeStored,Fin.getElem_fin]
    rw [hcomp,hc]
  · rw [dif_neg (fun h => h1 h.1),dif_neg (fun h => h1 h.1)]

theorem l2bk_headD (l : List ℕ) (h : 0 < l.length) : l.headD 0 = l[0] := by
  cases l with
  | nil => simp at h
  | cons a l => simp

/-- (rowFree core) In a good plan, two job columns with the same group and the same column
triple store the same column. -/
theorem l2bk_entry_congr [NeZero (outer x hp)] (hW : l2Win x hp ≤ outer x hp)
    (D : List (L2WJob (mid x hp) (outer x hp))) (hG : L2WPlanGood x hp hn source plan hW D)
    (j j' : Fin D.length) (v v' : ℕ) (hv : v < D[j].cols.length) (hv' : v' < D[j'].cols.length)
    (hgrp : D[j].grp = D[j'].grp) (hcol : D[j].cols[v] = D[j'].cols[v']) (c : ℕ) :
    l2wBEntry x hp hn source plan hW D[j] c v = l2wBEntry x hp hn source plan hW D[j'] c v' := by
  have hr0 : 0 < D[j].rows.length := (hG.2.2.1 j).2.1
  have hr0' : 0 < D[j'].rows.length := (hG.2.2.1 j').2.1
  obtain ⟨ρ,s,e1,e2,-,e4⟩ := hG.2.1 ⟨j,(⟨0,hr0⟩,⟨v,hv⟩)⟩
  obtain ⟨ρ',s',f1,f2,-,f4⟩ := hG.2.1 ⟨j',(⟨0,hr0'⟩,⟨v',hv'⟩)⟩
  dsimp only at e1 e2 e4 f1 f2 f4
  simp only [Fin.getElem_fin] at e1 e2 e4 f1 f2 f4
  have hh0 := l2bk_headD _ hr0
  have hh0' := l2bk_headD _ hr0'
  apply l2bk_BEntry_congr hW _ _ v v' hv hv' hgrp hcol
  simp only [Fin.getElem_fin] at hh0 hh0' hgrp hcol ⊢
  rw [hh0,hh0',l2bk_compOf_of hW _ _ _ ρ e1,l2bk_compOf_of hW _ _ _ ρ' f1,← hgrp]
  have hgg : l2wGroupOf x hp hn source plan hW ρ s = l2wGroupOf x hp hn source plan hW ρ' s' := by
    rw [← e2,← f2,hgrp]
  have hcc : ρ.col = ρ'.col := by rw [← e4,← f4,hcol]
  have hs : ρ.1.2.1 = ρ'.1.2.1 := congrArg L2WGroup.side hgg
  have hr : ρ.run = ρ'.run := congrArg L2WGroup.run hgg
  have hc : ρ.1.1%l2Copies x hp plan = ρ'.1.1%l2Copies x hp plan := congrArg (fun t => t.2.1) hcc
  have hq : ρ.q/(x.n*x.n) = ρ'.q/(x.n*x.n) := congrArg (fun t => t.1) hcc
  have hgeom : l2wGeom x hp hn source plan ρ = l2wGeom x hp hn source plan ρ' :=
    Prod.ext (congrArg L2WGroup.bandL hgg) (Prod.ext (congrArg L2WGroup.bandR hgg)
      (Prod.ext (congrArg L2WGroup.blockL hgg) (congrArg L2WGroup.blockR hgg)))
  exact l2bk_comp_congr hW _ hs hc hr hq hgeom

end

theorem frontierL2WBK_rowFree_done : stub_pi% @frontierL2WBK_rowFree.stmt := by
  intro x _ hp hn source plan _ hW D hG j j' v v' hv hv' hk
  unfold l2wbColKey at hk
  obtain ⟨hgw,htr⟩ := List.append_inj hk (by simp [l2wGroupWords])
  have hgrp := l2bk_groupWords_inj hgw
  have hcol : D[j].cols[v] = D[j'].cols[v'] := by
    rw [List.getD_eq_getElem _ _ hv,List.getD_eq_getElem _ _ hv'] at htr
    simp only [List.cons.injEq,Nat.cast_inj,and_true] at htr
    obtain ⟨a,b,c⟩ := htr
    exact Prod.ext a (Prod.ext b c)
  exact ⟨by rw [hgrp],l2bk_entry_congr hW D hG j j' v v' hv hv' hgrp hcol⟩

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, B2 proper: sub-skeleton of one bucket `L2WBVCell`

`frontierL2WBV_cell_of` proves `type_of% @frontierL2WBV_cell` from three procedures. The cell
words `cw = l2wbvCellAt sh mem dk i` (`i = π (bd s)`, the bucket's first key) decode to:
* the bands `cw[0]`, `cw[1]`;
* the block masks `cw[2]`, `cw[3]`;
* the slab `cw[4]` (so `q = slab·n²`);
* the run `cw[5]`;
* the shift pair `finProdFinEquiv.symm cw[6]`;
* the side `cw[7] = 1`.

* **raw** `[r, lay, d₁, rt, so, s, g] ↦ tb` (native L). Writes the raw table
  `l2wbvCellRaw cw blockL blockR` at `tb+1+l2wbvRawIdx a`. That is `12^{M+k}` words, base-12
  digits `3·normal+opposite`, inner sites low. It reads the residue table, the plan and the
  layout; it needs the band transforms of the cell's two blocks and the regional crop and gates.
  Time `C·l2wbvRootLine`.
* **roots** `[lay, tb, w, e] ↦ rb` (native L). Writes the channel roots of any table for side
  `w = 1`: coefficient `deg ≤ 2M` of `lowRunChannelRoot side raw ch o`, for every channel mask
  `ch` (`< 4^M`) and outer word `o`. It is a Yates pass over the `2M` inner sites (each step
  `4 → 2·deg` or `3 → 2`), with total size `O(12^{M+k})`. Time `C·l2wbvRootLine`.
* **outer** `[r, lay, B, d₁, so, s, vt, rb, e] ↦ g'` (native XL). For each key of the bucket:
  * the channel from its copy rank (key words);
  * the cyclic component of the roots (`selectorLowCyclicComponent`);
  * the outer transform to the column `l2wBEntry D[jw] · vw`, written at a fresh
    `q ∈ [e, g')` with `[q, inner]` at `vt+2i`.

  Time `C·(l2wbvYatesLine+Σ_{keys}(inner+1))`. Correctness needs the link (math): under a good
  plan, the decoded cell gives `l2Raw ρ` of the key's requests (`l2bk_raw_eq`,
  `l2bk_comp_congr`).

Body (frame `[r, lay, B, d₁, rt, so, s, vt, g]`):
```
v9 := M(d₁+2) (dk) ; v10 := M(so+3) (sb) ; v10 := M(v10+s) (bd s) ; v11 := M(so+2) (ord) ;
v10 := M(v11+v10) (i) ; v11 := M(v9+15·i+5) (side word) ;
v12 := call raw [r, lay, d₁, rt, so, s, g] ; v13 := call roots [lay, v12, v11, M v12] ;
v14 := call outer [r, lay, B, d₁, so, s, vt, v13, M v13] ; return v14
```
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## Lines of the cell work -/

/-- The root line: the raw table and the channel roots. -/
def l2wbvRootLine (x : OracleInst) (hp : 0 < x.p) : ℕ :=
  12^(mid x hp+outer x hp)*(2*(mid x hp+outer x hp)+1)

/-- The Yates line: outer transforms to every key, degree and start. -/
def l2wbvYatesLine (x : OracleInst) (hp : 0 < x.p) : ℕ :=
  outer x hp*2*(4^(2*outer x hp)/2^l2Win x hp+1)*
    (∑ a ∈ Finset.range (selectorLowFullFoldCutoff (mid x hp)),
      (2*mid x hp).choose a*binaryBallVolume (l2Win x hp) ((mid x hp-a)/2*l2Win x hp/outer x hp))*
    selectorLowFullFoldCutoff (mid x hp)*(2*outer x hp+1)

theorem l2wbvCellWork_eq (x : OracleInst) (hp : 0 < x.p) :
    l2wbvCellWork x hp = l2wbvRootLine x hp+l2wbvYatesLine x hp := rfl

/-! ## Memory formats -/

/-- The index of a raw word: base-12 digits `3·normal+opposite`, sites in `finSumFinEquiv` order
(inner sites low). -/
def l2wbvRawIdx {M k : ℕ} (w : AlignedRawHalf M k) : ℕ :=
  ∑ i : Fin (M+k), (3*(w.1 (finSumFinEquiv.symm i)).val+(w.2 (finSumFinEquiv.symm i)).val)*12^i.val

/-- The index of an outer word: base-12 digits `3·normal+opposite`. -/
def l2wbvOuterIdx {k : ℕ} (o : LowRunOuterLetters k) : ℕ :=
  ∑ j : Fin k, (3*(o (.inl j)).val+(o (.inr j)).val)*12^j.val

/-- The bit of a low-run site: `inl j ↦ j`, `inr j ↦ M+j`. -/
def l2wbvSiteBit {M : ℕ} : LowRunSite M → ℕ := Sum.elim (fun j => j.val) (fun j => M+j.val)

/-- The mask of a channel (`< 4^M`). -/
def l2wbvChMask {M : ℕ} (ch : Finset (LowRunSite M)) : ℕ := ∑ i ∈ ch, 2^l2wbvSiteBit i

/-- The decoded shift index of the cell words. -/
def l2wbvShift (cw : List ℤ) : ℕ := (cw.getD 6 0).toNat

/-- The raw half of the cell words `cw` for blocks `blockL`, `blockR`. -/
def l2wbvCellRaw (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (source : ℕ → ℤ) (plan : Plan x hp)
    (cw : List ℤ) (blockL blockR : WalshBandBlock (mid x hp) (outer x hp))
    (hsh : l2wbvShift cw < plan.shiftsL.length*plan.shiftsR.length) :
    AlignedRawHalf (mid x hp) (outer x hp) → ℤ :=
  l2bkRawAt x hp source plan (decide (cw.getD 7 0 = 1)) ((cw.getD 4 0).toNat*(x.n*x.n)) (cw.getD 5 0).toNat
    (finProdFinEquiv.symm ⟨l2wbvShift cw,hsh⟩).1 (finProdFinEquiv.symm ⟨l2wbvShift cw,hsh⟩).2
    (cw.getD 0 0).toNat (cw.getD 1 0).toNat blockL blockR

/-- The blocks named by the cell words. -/
def L2WBVBlocks (x : OracleInst) (hp : 0 < x.p) (cw : List ℤ)
    (blockL blockR : WalshBandBlock (mid x hp) (outer x hp)) : Prop :=
  (siteMask blockL.val : ℤ) = cw.getD 2 0 ∧ (siteMask blockR.val : ℤ) = cw.getD 3 0

/-- The magnitude bound of the raw words. -/
def l2wbvRawBound (x : OracleInst) (hp : 0 < x.p) : ℕ := (x.p+1)^2*16^(mid x hp+outer x hp)

/-- The raw table of the cell words `cw` at `tb` (`mem tb = f`). -/
def L2WBVRawAt (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (source : ℕ → ℤ) (plan : Plan x hp)
    (cw : List ℤ) (mem : ℕ → ℤ) (live : Set ℤ) (tb f : ℕ) : Prop :=
  tb+1+12^(mid x hp+outer x hp) ≤ f ∧ mem tb = (f : ℤ) ∧
  oracleLightDenseSpan live tb (1+12^(mid x hp+outer x hp)) ∧
  (∀ c < 12^(mid x hp+outer x hp), |mem (tb+1+c)| ≤ (l2wbvRawBound x hp : ℤ)) ∧
  ∀ (blockL blockR : WalshBandBlock (mid x hp) (outer x hp))
    (hsh : l2wbvShift cw < plan.shiftsL.length*plan.shiftsR.length), L2WBVBlocks x hp cw blockL blockR →
    ∀ w, mem (tb+1+l2wbvRawIdx w) = l2wbvCellRaw x hp source plan cw blockL blockR hsh w

/-- The size of a roots table: outer words, channel masks, degrees `≤ 2M`. -/
def l2wbvRootsSize (x : OracleInst) (hp : 0 < x.p) : ℕ :=
  12^(outer x hp)*4^(mid x hp)*(2*mid x hp+1)

/-- The channel roots of `raw` at `rb` (`mem rb = f`), for every channel. -/
def L2WBVRootsAt (x : OracleInst) (hp : 0 < x.p) (side : Bool)
    (raw : AlignedRawHalf (mid x hp) (outer x hp) → ℤ) (mem : ℕ → ℤ) (live : Set ℤ) (rb f : ℕ) : Prop :=
  rb+1+l2wbvRootsSize x hp ≤ f ∧ mem rb = (f : ℤ) ∧ oracleLightDenseSpan live rb (1+l2wbvRootsSize x hp) ∧
  ∀ (ch : Finset (LowRunSite (mid x hp))) (o : LowRunOuterLetters (outer x hp)) (deg : ℕ),
    deg < 2*mid x hp+1 →
    mem (rb+1+((l2wbvOuterIdx o*4^(mid x hp)+l2wbvChMask ch)*(2*mid x hp+1)+deg)) =
      (lowRunChannelRoot side raw ch o).coeff deg

/-- The common context of a bucket: plan, directory, residues and buckets, all below `e`. -/
def L2WBVCtx (ps : PlanStage) (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (gh : L2Ghost) (mem : ℕ → ℤ) (live : Set ℤ)
    (r fr e₀ d₁ f₁ pg fp rt e₁ so e m dk rk ns ord sb : ℕ) (π bd : ℕ → ℕ)
    (D : List (L2WJob (mid x hp) (outer x hp))) : Prop :=
  L2LaidAt ps lim x hp source plan gh mem live gh.lay ∧ gh.lay+11 ≤ r ∧
  L2WPlanOut x hp hn source plan D ∧
  L2WPlanAt D gh.lay (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card mem live r fr ∧
  fr ≤ e₀ ∧ L2WBDirAt D mem live d₁ e₀ f₁ ∧ Seg mem d₁ [(f₁ : ℤ),(m : ℤ),(dk : ℤ),(rk : ℤ)] ∧
  L2WBVPreAt x hp mem live pg fp ∧ f₁ ≤ pg ∧ fp ≤ rt ∧
  L2WBVResAt x source mem live rt f₁ e₁ ∧
  L2WBVBuckets (plan.shiftsL.length*plan.shiftsR.length) mem live dk m so e₁ e ns ord sb π bd

/-- The directory fields named by its header. -/
theorem l2wbDirAt_seg {M k : ℕ} {D : List (L2WJob M k)} {mem : ℕ → ℤ} {live : Set ℤ}
    {d₁ e₀ f₁ m dk rk : ℕ} (h : L2WBDirAt D mem live d₁ e₀ f₁)
    (hs : Seg mem d₁ [(f₁ : ℤ),(m : ℤ),(dk : ℤ),(rk : ℤ)]) :
    oracleLightDenseSpan live d₁ 4 ∧ e₀ ≤ d₁ ∧ d₁+4 ≤ f₁ ∧ e₀ ≤ dk ∧ dk+15*m ≤ f₁ ∧
      oracleLightDenseSpan live dk (15*m) := by
  obtain ⟨m',dk',rk',hS',a1,a2,a3,a4,a5,a6,-⟩ := h
  have a := hS' 1 (by simp); have b := hs 1 (by simp)
  have c := hS' 2 (by simp); have d := hs 2 (by simp)
  simp only [List.getElem_cons_succ,List.getElem_cons_zero] at a b c d
  have e1 : m' = m := by exact_mod_cast a.symm.trans b
  have e2 : dk' = dk := by exact_mod_cast c.symm.trans d
  subst e1 e2
  exact ⟨a1,a2,a3,a4,a5,a6⟩

theorem l2wbvCtx_bounds {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {gh : L2Ghost} {mem : ℕ → ℤ}
    {live : Set ℤ} {r fr e₀ d₁ f₁ pg fp rt e₁ so e m dk rk ns ord sb : ℕ} {π bd : ℕ → ℕ}
    {D : List (L2WJob (mid x hp) (outer x hp))}
    (h : L2WBVCtx ps lim x hp hn source plan gh mem live r fr e₀ d₁ f₁ pg fp rt e₁ so e m dk rk ns ord sb π bd D) :
    gh.lay+11 ≤ e₀ ∧ e₀ ≤ d₁ ∧ d₁+4 ≤ f₁ ∧ dk+15*m ≤ f₁ ∧ f₁ ≤ e₁ ∧ e₁ ≤ so ∧ so+4 ≤ e ∧
      ord+m ≤ e ∧ sb+ns+1 ≤ e := by
  obtain ⟨-,h2,-,h4,h5,h6,h7,-,-,-,h8,h9⟩ := h
  obtain ⟨-,a2,a3,-,a5,-⟩ := l2wbDirAt_seg h6 h7
  obtain ⟨r1,r2,-⟩ := h8
  obtain ⟨-,-,b3,b4,-,b6,-,-,b9,-⟩ := h9
  obtain ⟨tab0,-,-,hrt0,htf0,-⟩ := id h4
  omega

theorem l2wbvCtx_transport {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {gh : L2Ghost} {mem mem' : ℕ → ℤ}
    {live live' : Set ℤ} {r fr e₀ d₁ f₁ pg fp rt e₁ so e m dk rk ns ord sb : ℕ} {π bd : ℕ → ℕ}
    {D : List (L2WJob (mid x hp) (outer x hp))}
    (h : L2WBVCtx ps lim x hp hn source plan gh mem live r fr e₀ d₁ f₁ pg fp rt e₁ so e m dk rk ns ord sb π bd D)
    (hSame : ∀ z < e, mem' z = mem z) (hLive : live ⊆ live') :
    L2WBVCtx ps lim x hp hn source plan gh mem' live' r fr e₀ d₁ f₁ pg fp rt e₁ so e m dk rk ns ord sb π bd D := by
  have hb := l2wbvCtx_bounds h
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,p1,p2,p3,h8,h9⟩ := h
  have hr8 := h8
  obtain ⟨r1,r2,-⟩ := hr8
  refine ⟨frontierL2Bd_laidTransport h1 (fun z hz => hSame z (by omega)) hLive,h2,h3,
    l2wPlanAt_transport h4 (fun z hz => hSame z (by omega)) hLive,h5,
    l2wbDirAt_transport h6 (fun z hz => hSame z (by omega)) hLive,fun t ht => ?_,
    l2wbvPreAt_transport p1 (fun z hz => hSame z (by omega)) hLive,p2,p3,
    l2wbvResAt_transport h8 (fun z hz => hSame z (by omega)) hLive,
    l2wbvBuckets_transport h9 (by omega) hSame hLive⟩
  have : t < 4 := by simpa using ht
  rw [hSame _ (by omega)]; exact h7 t ht

/-! ## The procedures -/

/-- The raw table of bucket `s`, `[r, lay, d₁, rt, so, s, g] ↦ tb`. -/
structure L2WBVRaw (ps : PlanStage) where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : ℕ
  scratch : List ℕ → ℕ
  scratch_poly : ∃ s k : ℕ, ∀ pars, scratch pars ≤ polyBound s k pars
  word : List ℕ → ℕ
  word_poly : ∃ s k : ℕ, ∀ pars, word pars ≤ polyBound s k pars
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (gh : L2Ghost) (mem : ℕ → ℤ) (live : Set ℤ)
      (r fr e₀ d₁ f₁ pg fp rt e₁ so e m dk rk ns ord sb s g : ℕ) (π bd : ℕ → ℕ)
      (D : List (L2WJob (mid x hp) (outer x hp))),
    L2WBVCtx ps lim x hp hn source plan gh mem live r fr e₀ d₁ f₁ pg fp rt e₁ so e m dk rk ns ord sb π bd D →
    s < ns → e ≤ g →
    d+depth ≤ lim.depth → g+scratch (foldedScratchOracleTask.pars x) ≤ lim.space →
    (lim.space : ℤ) ≤ lim.word → (word (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word →
    IMeets lim P (base+entry) d [(r : ℤ),(gh.lay : ℤ),(d₁ : ℤ),(rt : ℤ),(so : ℤ),(s : ℤ),(g : ℤ),(pg : ℤ)]
      mem live (C*l2wbvRootLine x hp)
      fun ret μ' live' => ∃ tb f : ℕ, ret = (tb : ℤ) ∧ g ≤ tb ∧ tb ≤ f ∧
        f ≤ g+scratch (foldedScratchOracleTask.pars x) ∧ live ⊆ live' ∧
        (∀ z, (z < g ∨ f ≤ z) → μ' z = mem z) ∧
        L2WBVRawAt x hp source plan
          (l2wbvCellAt (plan.shiftsL.length*plan.shiftsR.length) mem dk (π (bd s))) μ' live' tb f

/-- The channel roots of a raw table, `[lay, tb, side, e] ↦ rb`. -/
structure L2WBVRoots (ps : PlanStage) where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : ℕ
  scratch : List ℕ → ℕ
  scratch_poly : ∃ s k : ℕ, ∀ pars, scratch pars ≤ polyBound s k pars
  word : List ℕ → ℕ
  word_poly : ∃ s k : ℕ, ∀ pars, word pars ≤ polyBound s k pars
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)
      (source : ℕ → ℤ) (plan : Plan x hp) (gh : L2Ghost) (mem : ℕ → ℤ) (live : Set ℤ)
      (tb e : ℕ) (w : ℤ),
    L2LaidAt ps lim x hp source plan gh mem live gh.lay → gh.lay+11 ≤ tb →
    tb+1+12^(mid x hp+outer x hp) ≤ e → oracleLightDenseSpan live tb (1+12^(mid x hp+outer x hp)) →
    (∀ c < 12^(mid x hp+outer x hp), |mem (tb+1+c)| ≤ (l2wbvRawBound x hp : ℤ)) →
    d+depth ≤ lim.depth → e+scratch (foldedScratchOracleTask.pars x) ≤ lim.space →
    (lim.space : ℤ) ≤ lim.word → (word (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word →
    IMeets lim P (base+entry) d [(gh.lay : ℤ),(tb : ℤ),w,(e : ℤ)]
      mem live (C*l2wbvRootLine x hp)
      fun ret μ' live' => ∃ rb f : ℕ, ret = (rb : ℤ) ∧ e ≤ rb ∧ rb ≤ f ∧
        f ≤ e+scratch (foldedScratchOracleTask.pars x) ∧ live ⊆ live' ∧
        (∀ z, (z < e ∨ f ≤ z) → μ' z = mem z) ∧
        ∀ raw : AlignedRawHalf (mid x hp) (outer x hp) → ℤ,
          (∀ a, mem (tb+1+l2wbvRawIdx a) = raw a) → L2WBVRootsAt x hp (decide (w = 1)) raw μ' live' rb f

/-- The outer transforms and the columns of bucket `s`, `[r, lay, B, d₁, so, s, vt, rb, e] ↦ g'`. -/
structure L2WBVOuter (ps : PlanStage) where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : ℕ
  scratch : List ℕ → ℕ
  scratch_poly : ∃ s k : ℕ, ∀ pars, scratch pars ≤ polyBound s k pars
  word : List ℕ → ℕ
  word_poly : ∃ s k : ℕ, ∀ pars, word pars ≤ polyBound s k pars
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (gh : L2Ghost) (mem : ℕ → ℤ) (live : Set ℤ)
      (r fr e₀ d₁ f₁ pg fp rt e₁ so eb m dk rk ns ord sb s vt rb e : ℕ) (π bd : ℕ → ℕ)
      (D : List (L2WJob (mid x hp) (outer x hp))),
    L2WBVCtx ps lim x hp hn source plan gh mem live r fr e₀ d₁ f₁ pg fp rt e₁ so eb m dk rk ns ord sb π bd D →
    s < ns → eb ≤ vt → vt+2*m ≤ rb → rb ≤ e →
    (∀ (blockL blockR : WalshBandBlock (mid x hp) (outer x hp))
      (hsh : l2wbvShift (l2wbvCellAt (plan.shiftsL.length*plan.shiftsR.length) mem dk (π (bd s))) <
        plan.shiftsL.length*plan.shiftsR.length),
      L2WBVBlocks x hp (l2wbvCellAt (plan.shiftsL.length*plan.shiftsR.length) mem dk (π (bd s))) blockL blockR →
      L2WBVRootsAt x hp (decide ((l2wbvCellAt (plan.shiftsL.length*plan.shiftsR.length) mem dk (π (bd s))).getD 7 0 = 1))
        (l2wbvCellRaw x hp source plan (l2wbvCellAt (plan.shiftsL.length*plan.shiftsR.length) mem dk (π (bd s)))
          blockL blockR hsh) mem live rb e) →
    d+depth ≤ lim.depth →
    e+(∑ t ∈ Finset.Ico (bd s) (bd (s+1)), l2wbvInnerAt x hp mem dk (π t))+
      scratch (foldedScratchOracleTask.pars x) ≤ lim.space →
    (lim.space : ℤ) ≤ lim.word → (word (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word →
    IMeets lim P (base+entry) d
      [(r : ℤ),(gh.lay : ℤ),((selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card : ℤ),(d₁ : ℤ),
        (so : ℤ),(s : ℤ),(vt : ℤ),(rb : ℤ),(e : ℤ),(pg : ℤ)]
      mem live (C*(l2wbvYatesLine x hp+
        ∑ t ∈ Finset.Ico (bd s) (bd (s+1)), (l2wbvInnerAt x hp mem dk (π t)+1)))
      fun ret μ' live' => ∃ g' : ℕ, ret = (g' : ℤ) ∧ e ≤ g' ∧
        g' ≤ e+(∑ t ∈ Finset.Ico (bd s) (bd (s+1)), l2wbvInnerAt x hp mem dk (π t))+
          scratch (foldedScratchOracleTask.pars x) ∧ live ⊆ live' ∧
        (∀ z, (z < e ∨ g' ≤ z) →
          (∀ t, bd s ≤ t → t < bd (s+1) → z ≠ vt+2*π t ∧ z ≠ vt+2*π t+1) → μ' z = mem z) ∧
        ∀ t, bd s ≤ t → t < bd (s+1) →
          ((vt+2*π t : ℕ) : ℤ) ∈ live' ∧ ((vt+2*π t+1 : ℕ) : ℤ) ∈ live' ∧
          L2WBVKeyDone x hp hn source plan D μ' live' dk vt (π t) e g'

/-! ## The parts -/

set_option linter.unusedVariables false in
/-- (raw, native L) The raw table of a cell. -/
def frontierL2WBV_raw.stmt (ps : PlanStage) (_ : Nonempty (L2WBVRaw ps)) :
    Prop := True

set_option linter.unusedVariables false in
/-- (roots, native L) The channel roots of a raw table. -/
def frontierL2WBV_roots.stmt (ps : PlanStage) (_ : Nonempty (L2WBVRoots ps)) :
    Prop := True

set_option linter.unusedVariables false in
/-- (outer, native XL) Components, outer transforms, columns. -/
def frontierL2WBV_outer.stmt (ps : PlanStage) (_ : Nonempty (L2WBVOuter ps)) :
    Prop := True

/-! ## Glue -/

def l2wbvCellBody (pRaw pRoots pOuter : ℕ) : Stmt :=
  .set 10 (M (v 3 +' k 2)) ;; .set 11 (M (v 5 +' k 3)) ;; .set 11 (M (v 11 +' v 6)) ;;
  .set 12 (M (v 5 +' k 2)) ;; .set 11 (M (v 12 +' v 11)) ;;
  .set 12 (M ((v 10 +' (k 15 *' v 11)) +' k 5)) ;;
  .call pRaw [v 0, v 1, v 3, v 4, v 5, v 6, v 8, v 9] 13 ;;
  .call pRoots [v 1, v 13, v 12, M (v 13)] 14 ;;
  .call pOuter [v 0, v 1, v 2, v 3, v 5, v 6, v 7, v 14, M (v 14), v 9] 15 ;; .set 0 (v 15)

def l2wbvCellLib {ps : PlanStage} (R : L2WBVRaw ps) (S : L2WBVRoots ps) (O : L2WBVOuter ps) (base : ℕ) :
    Program :=
  [l2wbvCellBody (base+1+R.entry) (base+1+(R.lib (base+1)).length+S.entry)
    (base+1+(R.lib (base+1)).length+(S.lib (base+1+(R.lib (base+1)).length)).length+O.entry)] ++
    R.lib (base+1) ++ S.lib (base+1+(R.lib (base+1)).length) ++
    O.lib (base+1+(R.lib (base+1)).length+(S.lib (base+1+(R.lib (base+1)).length)).length)

theorem l2wbvCellLib_installed {ps : PlanStage} (R : L2WBVRaw ps) (S : L2WBVRoots ps) (O : L2WBVOuter ps)
    {P : Program} {base : ℕ} (h : Installed P base (l2wbvCellLib R S O base)) :
    P[base+0]? = some (l2wbvCellBody (base+1+R.entry) (base+1+(R.lib (base+1)).length+S.entry)
      (base+1+(R.lib (base+1)).length+(S.lib (base+1+(R.lib (base+1)).length)).length+O.entry)) ∧
    Installed P (base+1) (R.lib (base+1)) ∧
    Installed P (base+1+(R.lib (base+1)).length) (S.lib (base+1+(R.lib (base+1)).length)) ∧
    Installed P (base+1+(R.lib (base+1)).length+(S.lib (base+1+(R.lib (base+1)).length)).length)
      (O.lib (base+1+(R.lib (base+1)).length+(S.lib (base+1+(R.lib (base+1)).length)).length)) := by
  refine ⟨by rw [h 0 (by simp [l2wbvCellLib])]; simp [l2wbvCellLib],?_⟩
  set a := (R.lib (base+1)).length
  set b := (S.lib (base+1+a)).length
  refine ⟨?_,?_,?_⟩
  · intro i hi
    have := h (1+i) (by simp [l2wbvCellLib]; omega)
    rw [← Nat.add_assoc] at this
    rw [this,l2wbvCellLib,List.append_assoc,List.append_assoc,List.getElem?_append_right (by simp)]
    simp only [List.length_cons,List.length_nil]
    rw [show 1+i-(0+1) = i by omega,List.getElem?_append_left hi]
  · intro i hi
    have := h (1+a+i) (by simp [l2wbvCellLib,a,b] at hi ⊢; omega)
    rw [show base+(1+a+i) = base+1+a+i by omega] at this
    rw [this,l2wbvCellLib,List.append_assoc,List.append_assoc,List.getElem?_append_right (by simp; omega)]
    simp only [List.length_cons,List.length_nil]
    rw [List.getElem?_append_right (by simp [a]; omega)]
    rw [show 1+a+i-(0+1)-(R.lib (base+1)).length = i by simp only [a]; omega,List.getElem?_append_left hi]
  · intro i hi
    have := h (1+a+b+i) (by simp [l2wbvCellLib,a,b] at hi ⊢; omega)
    rw [show base+(1+a+b+i) = base+1+a+b+i by omega] at this
    rw [this,l2wbvCellLib,List.getElem?_append_right (by simp [a,b]; omega)]
    simp only [List.length_append,List.length_cons,List.length_nil]
    congr 1
    simp [a,b] <;> omega

theorem l2wbvRootLine_pos (x : OracleInst) (hp : 0 < x.p) : 1 ≤ l2wbvRootLine x hp := by
  unfold l2wbvRootLine; exact Nat.one_le_iff_ne_zero.mpr (by positivity)

set_option maxHeartbeats 16000000 in
/-- (glue) One bucket from the raw table, the channel roots and the outer part. -/
theorem frontierL2WBV_cell_of (ps : PlanStage) (hR : Nonempty (L2WBVRaw ps)) (hS : Nonempty (L2WBVRoots ps))
    (hO : Nonempty (L2WBVOuter ps)) : Nonempty (L2WBVCell ps) := by
  obtain ⟨R⟩ := hR
  obtain ⟨S⟩ := hS
  obtain ⟨O⟩ := hO
  obtain ⟨s1,k1,h1⟩ := R.scratch_poly
  obtain ⟨s2,k2,h2⟩ := S.scratch_poly
  obtain ⟨s3,k3,h3⟩ := O.scratch_poly
  obtain ⟨w1,l1,g1⟩ := R.word_poly
  obtain ⟨w2,l2,g2⟩ := S.word_poly
  obtain ⟨w3,l3,g3⟩ := O.word_poly
  refine ⟨{
    lib := l2wbvCellLib R S O
    entry := 0
    C := R.C+S.C+O.C+100
    depth := R.depth+S.depth+O.depth+1
    scratch := fun pars => R.scratch pars+S.scratch pars+O.scratch pars
    scratch_poly := ?_
    word := fun pars => R.word pars+S.word pars+O.word pars
    word_poly := ?_
    spec := ?_ }⟩
  · refine ⟨s1+s2+s3+1+1,k1+k2+k3,fun pars => ?_⟩
    show R.scratch pars+S.scratch pars+O.scratch pars ≤ _
    have a1 := polyBound_mono (show s1 ≤ s1+s2+s3 by omega) (show k1 ≤ k1+k2+k3 by omega) pars
    have a2 := polyBound_mono (show s2 ≤ s1+s2+s3 by omega) (show k2 ≤ k1+k2+k3 by omega) pars
    have a3 := polyBound_mono (show s3 ≤ s1+s2+s3 by omega) (show k3 ≤ k1+k2+k3 by omega) pars
    have e1 := h2Q_polyBound_succ (s1+s2+s3) (k1+k2+k3) pars
    have e2 := h2Q_polyBound_succ (s1+s2+s3+1) (k1+k2+k3) pars
    have := h1 pars; have := h2 pars; have := h3 pars
    omega
  · refine ⟨w1+w2+w3+1+1,l1+l2+l3,fun pars => ?_⟩
    show R.word pars+S.word pars+O.word pars ≤ _
    have a1 := polyBound_mono (show w1 ≤ w1+w2+w3 by omega) (show l1 ≤ l1+l2+l3 by omega) pars
    have a2 := polyBound_mono (show w2 ≤ w1+w2+w3 by omega) (show l2 ≤ l1+l2+l3 by omega) pars
    have a3 := polyBound_mono (show w3 ≤ w1+w2+w3 by omega) (show l3 ≤ l1+l2+l3 by omega) pars
    have e1 := h2Q_polyBound_succ (w1+w2+w3) (l1+l2+l3) pars
    have e2 := h2Q_polyBound_succ (w1+w2+w3+1) (l1+l2+l3) pars
    have := g1 pars; have := g2 pars; have := g3 pars
    omega
  intro base P hInst lim d x _ hp hn source plan gh mem live r fr e₀ d₁ f₁ pg fp rt e₁ so e m dk rk ns ord sb s
    vt g π bd D hLaid hLay hOut hPlan hfe hDir hSeg hPre hf1pg hfprt hRes hB hs hevt hvtg hDep hSp hsw hWd
  obtain ⟨hb0,hIR,hIS,hIO⟩ := l2wbvCellLib_installed R S O hInst
  have hCtx : L2WBVCtx ps lim x hp hn source plan gh mem live r fr e₀ d₁ f₁ pg fp rt e₁ so e m dk rk ns ord sb π bd D :=
    ⟨hLaid,hLay,hOut,hPlan,hfe,hDir,hSeg,hPre,hf1pg,hfprt,hRes,hB⟩
  have hbd := l2wbvCtx_bounds hCtx
  obtain ⟨dsp,-,-,-,hdkf,dksp⟩ := l2wbDirAt_seg hDir hSeg
  have hB' := hB
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,-,-⟩ := hB'
  have hbm : ∀ j ≤ ns, bd j ≤ m := fun j hj => by rw [← b15]; exact l2wbv_bd_mono b16 hj le_rfl
  have hbs : bd s < m := by have := b16 s hs; have := hbm (s+1) (by omega); omega
  set i := π (bd s) with hi
  have him : i < m := (b11 (bd s) hbs).2
  set sh := plan.shiftsL.length*plan.shiftsR.length with hsh
  -- the words read by the body
  have v_dk : mem (d₁+2) = (dk : ℤ) := by simpa using hSeg 2 (by simp)
  have l_dk : (d₁ : ℤ)+2 ∈ live := by have := dsp 2 (by norm_num) (by norm_num); push_cast at this; exact this
  have v_sb : mem (so+3) = (sb : ℤ) := by simpa using b1 3 (by simp)
  have l_sb : (so : ℤ)+3 ∈ live := by have := b2 3 (by norm_num) (by norm_num); push_cast at this; exact this
  have v_ord : mem (so+2) = (ord : ℤ) := by simpa using b1 2 (by simp)
  have l_ord : (so : ℤ)+2 ∈ live := by have := b2 2 (by norm_num) (by norm_num); push_cast at this; exact this
  have v_bd : mem (sb+s) = (bd s : ℤ) := b13 s hs.le
  have l_bd : (sb : ℤ)+s ∈ live := by
    have := b10 s (by omega) (by omega); push_cast at this; exact this
  have v_i : mem (ord+bd s) = (i : ℤ) := (b11 (bd s) hbs).1
  have l_i : (ord : ℤ)+(bd s : ℕ) ∈ live := by
    have := b7 (bd s) (by omega) (by omega); push_cast at this; exact this
  have l_w : (dk : ℤ)+15*(i : ℕ)+5 ∈ live := by
    have := dksp (15*i+5) (by omega) (by omega); push_cast at this; rw [← add_assoc] at this; exact this
  set w := mem (dk+15*i+5) with hw
  have hcw7 : (l2wbvCellAt sh mem dk i).getD 7 0 = w := by simp [l2wbvCellAt,hw]
  -- the clocks
  have hWall : ((R.word (foldedScratchOracleTask.pars x)+S.word (foldedScratchOracleTask.pars x)+O.word (foldedScratchOracleTask.pars x) : ℕ) : ℤ) ≤ lim.word := hWd
  push_cast at hWall
  have n1 := Int.natCast_nonneg (R.word (foldedScratchOracleTask.pars x))
  have n2 := Int.natCast_nonneg (S.word (foldedScratchOracleTask.pars x))
  have n3 := Int.natCast_nonneg (O.word (foldedScratchOracleTask.pars x))
  have hWR : (R.word (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word := by omega
  have hWS : (S.word (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word := by omega
  have hWO : (O.word (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word := by omega
  have hd : d < lim.depth := by omega
  set X := ∑ t ∈ Finset.Ico (bd s) (bd (s+1)), l2wbvInnerAt x hp mem dk (π t) with hX
  set Y := ∑ t ∈ Finset.Ico (bd s) (bd (s+1)), (l2wbvInnerAt x hp mem dk (π t)+1) with hY
  have hSp' : g+X+(R.scratch (foldedScratchOracleTask.pars x)+S.scratch (foldedScratchOracleTask.pars x)+O.scratch (foldedScratchOracleTask.pars x)) ≤ lim.space := hSp
  have hDep' : d+(R.depth+S.depth+O.depth+1) ≤ lim.depth := hDep
  have hrl := l2wbvRootLine_pos x hp
  have hTX : (R.C+S.C+O.C+100)*(l2wbvCellWork x hp+Y) =
      R.C*l2wbvRootLine x hp+S.C*l2wbvRootLine x hp+O.C*(l2wbvYatesLine x hp+Y)+
      (R.C*(l2wbvYatesLine x hp+Y)+S.C*(l2wbvYatesLine x hp+Y)+O.C*l2wbvRootLine x hp+
        100*(l2wbvCellWork x hp+Y)) := by rw [l2wbvCellWork_eq]; ring
  have hcw100 : 100 ≤ 100*(l2wbvCellWork x hp+Y) := by rw [l2wbvCellWork_eq]; omega
  -- the six reads
  refine IMeets.of_body hb0 ?_
  unfold l2wbvCellBody
  refine IEnds.setToThen (dk : ℤ) ⟨by lp_side [v_dk],by simp [Expr.val,Op.eval,frame]; rw [show ((d₁:ℤ)+2).toNat = d₁+2 by omega]; exact v_dk⟩
    (by simp [OracleNativeExpressionReads,Expr.val,Op.eval,frame,l_dk]) (by simp [Expr.cost]; omega) ?_
  refine IEnds.setToThen (sb : ℤ) ⟨by lp_side [setLocal,v_sb],by simp [Expr.val,Op.eval,frame,setLocal]; rw [show ((so:ℤ)+3).toNat = so+3 by omega]; exact v_sb⟩
    (by simp [OracleNativeExpressionReads,Expr.val,Op.eval,frame,setLocal,l_sb]) (by simp [Expr.cost]; omega) ?_
  refine IEnds.setToThen (bd s : ℤ) ⟨by lp_side [setLocal,v_bd],by simp [Expr.val,Op.eval,frame,setLocal,v_bd]⟩
    (by simp [OracleNativeExpressionReads,Expr.val,Op.eval,frame,setLocal,l_bd]) (by simp [Expr.cost]; omega) ?_
  refine IEnds.setToThen (ord : ℤ) ⟨by lp_side [setLocal,v_ord],by simp [Expr.val,Op.eval,frame,setLocal]; rw [show ((so:ℤ)+2).toNat = so+2 by omega]; exact v_ord⟩
    (by simp [OracleNativeExpressionReads,Expr.val,Op.eval,frame,setLocal,l_ord]) (by simp [Expr.cost]; omega) ?_
  refine IEnds.setToThen (i : ℤ) ⟨by lp_side [setLocal,v_i],by simp [Expr.val,Op.eval,frame,setLocal,v_i]⟩
    (by simp [OracleNativeExpressionReads,Expr.val,Op.eval,frame,setLocal,l_i]) (by simp [Expr.cost]; omega) ?_
  refine IEnds.setToThen w ⟨by lp_side [setLocal,hw],by simp [Expr.val,Op.eval,frame,setLocal]; rw [show ((dk:ℤ)+15*(i:ℤ)+5).toNat = dk+15*i+5 by omega]⟩
    (by simp [OracleNativeExpressionReads,Expr.val,Op.eval,frame,setLocal,l_w]) (by simp [Expr.cost]; omega) ?_
  -- raw
  have hRaw := R.spec (base+1) P hIR lim (d+1) x hp hn source plan gh mem live r fr e₀ d₁ f₁ pg fp rt e₁ so e m dk rk
    ns ord sb s g π bd D hCtx hs (by omega) (by omega) (by omega) hsw hWR
  refine IEnds.callToThen hRaw ⟨?_,?_⟩ ?_ hd
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
  · intro y hy
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> lp_side []
  · simp [Expr.val,frame]
  · intro y hy
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [OracleNativeExpressionReads]
  rintro ret₁ μ₁ live₁ ⟨tb,f₁',rfl,hgtb,htbf,hf1',hL1,hF1,hRawAt⟩
  have hk1 : ∀ z < g, μ₁ z = mem z := fun z hz => hF1 z (Or.inl hz)
  have hRawAt' := hRawAt
  obtain ⟨ra1,ra2,ra3,ra5,ra4⟩ := hRawAt'
  have l_tb : ((tb : ℕ) : ℤ) ∈ live₁ := by simpa using ra3 0 (by norm_num) (by positivity)
  have hLaid1 := frontierL2Bd_laidTransport hLaid (fun z hz => hk1 z (by omega)) hL1
  have hf1'' : f₁' ≤ g+R.scratch (foldedScratchOracleTask.pars x) := hf1'
  have htbsp : tb+1 ≤ lim.space := by
    have a : g+R.scratch (foldedScratchOracleTask.pars x) ≤ lim.space := le_trans (by omega) hSp'
    calc tb+1 ≤ tb+1+12^(mid x hp+outer x hp) := Nat.le_add_right _ _
      _ ≤ f₁' := ra1
      _ ≤ g+R.scratch (foldedScratchOracleTask.pars x) := hf1''
      _ ≤ lim.space := a
  have v_tb : μ₁ tb = (f₁' : ℤ) := ra2
  -- roots
  have hRoots := S.spec (base+1+(R.lib (base+1)).length) P hIS lim (d+1) x hp source plan gh μ₁ live₁ tb f₁' w
    hLaid1 (by omega) ra1 ra3 ra5 (by omega) (by omega) hsw hWS
  refine IEnds.callToThen hRoots ⟨?_,?_⟩ ?_ hd
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
  · intro y hy
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl <;> lp_side [setLocal,v_tb]
  · simp [Expr.val,frame,setLocal,ra2]
  · intro y hy
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl <;> simp [OracleNativeExpressionReads,Expr.val,frame,setLocal,l_tb]
  rintro ret₂ μ₂ live₂ ⟨rb,f₂,rfl,hfrb,hrbf,hf2,hL2,hF2,hRootsAt⟩
  have hk2 : ∀ z < g, μ₂ z = mem z := fun z hz => by rw [hF2 z (Or.inl (by omega))]; exact hk1 z hz
  have hk2e : ∀ z < e, μ₂ z = mem z := fun z hz => hk2 z (by omega)
  have hCtx2 := l2wbvCtx_transport hCtx hk2e (hL1.trans hL2)
  have hcw : ∀ j < m, l2wbvCellAt sh μ₂ dk j = l2wbvCellAt sh mem dk j := fun j hj =>
    l2wbvCellAt_congr fun c hc => hk2e _ (by omega)
  have hinner : ∀ j < m, l2wbvInnerAt x hp μ₂ dk j = l2wbvInnerAt x hp mem dk j := fun j hj => by
    simp only [l2wbvInnerAt]; rw [hk2e _ (by omega)]
  have hX2 : ∑ t ∈ Finset.Ico (bd s) (bd (s+1)), l2wbvInnerAt x hp μ₂ dk (π t) = X :=
    Finset.sum_congr rfl fun t ht => by
      obtain ⟨a1,a2⟩ := Finset.mem_Ico.mp ht
      have := hbm (s+1) (by omega)
      exact hinner _ (b11 t (by omega)).2
  have hY2 : ∑ t ∈ Finset.Ico (bd s) (bd (s+1)), (l2wbvInnerAt x hp μ₂ dk (π t)+1) = Y :=
    Finset.sum_congr rfl fun t ht => by
      obtain ⟨a1,a2⟩ := Finset.mem_Ico.mp ht
      have := hbm (s+1) (by omega)
      rw [hinner _ (b11 t (by omega)).2]
  have hRoots2 : ∀ (blockL blockR : WalshBandBlock (mid x hp) (outer x hp))
      (hsh' : l2wbvShift (l2wbvCellAt sh μ₂ dk (π (bd s))) < sh),
      L2WBVBlocks x hp (l2wbvCellAt sh μ₂ dk (π (bd s))) blockL blockR →
      L2WBVRootsAt x hp (decide ((l2wbvCellAt sh μ₂ dk (π (bd s))).getD 7 0 = 1))
        (l2wbvCellRaw x hp source plan (l2wbvCellAt sh μ₂ dk (π (bd s))) blockL blockR hsh') μ₂ live₂ rb f₂ := by
    rw [← hi,hcw i him,hcw7]
    intro blockL blockR hsh' hbl
    exact hRootsAt _ (ra4 blockL blockR hsh' hbl)
  have l_rb : ((rb : ℕ) : ℤ) ∈ live₂ := by
    obtain ⟨-,-,sp,-⟩ := hRootsAt _ (fun a => rfl)
    simpa using sp 0 (by norm_num) (by positivity)
  have v_rb : μ₂ rb = (f₂ : ℤ) := (hRootsAt _ (fun a => rfl)).2.1
  have hrbf2 : rb+1 ≤ f₂ := by have := (hRootsAt _ (fun a => rfl)).1; omega
  -- outer
  have hOuter := O.spec (base+1+(R.lib (base+1)).length+(S.lib (base+1+(R.lib (base+1)).length)).length)
    P hIO lim (d+1) x hp hn source plan gh μ₂ live₂ r fr e₀ d₁ f₁ pg fp rt e₁ so e m dk rk ns ord sb s vt rb f₂ π bd D
    hCtx2 hs hevt (by omega) (by omega) hRoots2 (by omega) (by rw [hX2]; omega) hsw hWO
  rw [hY2] at hOuter
  refine IEnds.callToThen hOuter ⟨?_,?_⟩ ?_ hd
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
  · intro y hy
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> lp_side [setLocal,v_rb]
  · simp [Expr.val,frame,setLocal,v_rb]
  · intro y hy
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [OracleNativeExpressionReads,Expr.val,frame,setLocal,l_rb]
  rintro ret₃ μ₃ live₃ ⟨g',rfl,hf2g',hg',hL3,hF3,hDone⟩
  rw [hX2] at hg'
  refine IEnds.setTo (g' : ℤ) ⟨by lp_side [setLocal],by simp [Expr.val,frame,setLocal]⟩
    (by simp [OracleNativeExpressionReads])
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
  refine ⟨g',by simp [frame,setLocal],by omega,by omega,hL1.trans (hL2.trans hL3),fun z hz hn' => ?_,
    fun t a b' => ?_⟩
  · show μ₃ z = mem z
    rcases hz with hz|hz
    · rw [hF3 z (Or.inl (by omega)) hn',hF2 z (Or.inl (by omega)),hF1 z (Or.inl hz)]
    · rw [hF3 z (Or.inr hz) hn',hF2 z (Or.inr (by omega)),hF1 z (Or.inr (by omega))]
  · obtain ⟨c1,c2,c3⟩ := hDone t a b'
    exact ⟨c1,c2,l2wbvKeyDone_mono c3 (by omega) le_rfl subset_rfl fun z _ => rfl⟩


end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, raw table: the division procedure `[a, dv] ↦ a/dv`

Repeated addition: `q := 0`; if `dv ≠ 0`, `acc := dv` and while `acc < a+1`, `q += 1`,
`acc += dv`. Time `14·(a/dv)+20`.
-/

namespace APSPResearch
namespace Frontier

open Light

/-- Division `[a, dv] ↦ a/dv` (`0` if `dv = 0`). -/
def l2wbvDivBody : Stmt :=
  .set 2 (k 0) ;;
  .ite (.eq (v 1) (k 0)) .skip
    (.set 3 (v 1) ;; .while (.lt (v 3) (v 0 +' k 1)) (.set 2 (v 2 +' k 1) ;; .set 3 (v 3 +' v 1))) ;;
  .set 0 (v 2)

/-- The clock of the division. -/
def l2wbvDivTime (q : ℕ) : ℕ := 14*q+20

theorem l2wbv_div_imeets {lim : Limits} {P : Program} {d p : ℕ} (hP : P[p]? = some l2wbvDivBody)
    {μ : ℕ → ℤ} {r : Set ℤ} {a dv : ℕ} (hw : ((a+dv+1 : ℕ) : ℤ) ≤ lim.word) :
    IMeets lim P p d [(a : ℤ),(dv : ℤ)] μ r (l2wbvDivTime (a/dv))
      fun ret μ' r' => ret = ((a/dv : ℕ) : ℤ) ∧ μ' = μ ∧ r' = r := by
  refine IMeets.of_body hP ?_
  have h0 : (0 : ℤ) ≤ lim.word := le_trans (by positivity) hw
  have h1 : (1 : ℤ) ≤ lim.word := le_trans (by push_cast; omega) hw
  have hW : ∀ z : ℕ, z ≤ a+dv+1 → |(z : ℤ)| ≤ lim.word := fun z hz => by
    rw [abs_of_nonneg (by positivity)]; exact le_trans (by exact_mod_cast hz) hw
  set σ0 : State := ⟨frame [(a : ℤ),(dv : ℤ)],μ⟩ with hσ0
  have f0 : σ0.loc 0 = a := by simp [hσ0,frame]
  have f1 : σ0.loc 1 = dv := by simp [hσ0,frame]
  unfold l2wbvDivBody l2wbvDivTime
  refine IEnds.setThen 0 (by simpa [Expr.Safe] using h0) (by simp [Expr.val]) trivial
    (by simp only [Expr.cost]; omega) ?_
  set σ1 : State := { σ0 with loc := Function.update σ0.loc 2 0 } with hσ1
  have g0 : σ1.loc 0 = a := by simp [hσ1,f0]
  have g1 : σ1.loc 1 = dv := by simp [hσ1,f1]
  have g2 : σ1.loc 2 = 0 := by simp [hσ1]
  refine IEnds.seq (14*(a/dv)+16)
    (Q₁ := fun σ' r' => σ'.mem = μ ∧ r' = r ∧ σ'.loc 2 = ((a/dv : ℕ) : ℤ)) ?_ ?_
    (by simp only [Expr.cost]; omega)
  · refine IEnds.ite ⟨trivial,by simpa [Expr.Safe] using h0⟩ ⟨trivial,trivial⟩ ?_ ?_
      (by simp only [Cond.cost,Expr.cost]; omega)
    · intro hc
      have hdv : dv = 0 := by
        have : σ1.loc 1 = 0 := by simpa [Cond.Holds,Expr.val] using hc
        rw [g1] at this; exact_mod_cast this
      refine IEnds.skip ⟨rfl,rfl,?_⟩
      rw [g2,hdv]; simp
    · intro hc
      have hdv : dv ≠ 0 := by
        intro h0'; apply hc; simp [Cond.Holds,Expr.val,g1,h0']
      have hdv1 : 1 ≤ dv := Nat.one_le_iff_ne_zero.mpr hdv
      have hq := Nat.lt_mul_div_succ a (show 0 < dv by omega)
      have hq' := Nat.div_mul_le_self a dv
      refine IEnds.seq 2 (Q₁ := fun σ' r' => σ' = { σ1 with loc := Function.update σ1.loc 3 dv } ∧ r' = r)
        (IEnds.set trivial trivial (by simp only [Expr.cost]; omega) ⟨by simp [Expr.val,g1],rfl⟩) ?_
        (by simp only [Cond.cost,Expr.cost]; omega)
      rintro σ2 r2 ⟨rfl,hr2⟩
      rw [hr2]
      have hWh := IEnds.while (lim := lim) (P := P) (d := d)
        (c := .lt (v 3) (v 0 +' k 1)) (s := .set 2 (v 2 +' k 1) ;; .set 3 (v 3 +' v 1))
        (σ := { σ1 with loc := Function.update σ1.loc 3 dv }) (r := r)
        (Q := fun σ' r' => σ'.mem = μ ∧ r' = r ∧ σ'.loc 2 = ((a/dv : ℕ) : ℤ))
        (fun j σ r' => σ.mem = μ ∧ r' = r ∧ σ.loc 0 = a ∧ σ.loc 1 = dv ∧ σ.loc 2 = j ∧
          σ.loc 3 = (((j+1)*dv : ℕ) : ℤ) ∧ j ≤ a/dv) (a/dv) 8
        ⟨by simp [hσ1,hσ0],rfl,by simp [g0],by simp [g1],by simp [g2],by simp,Nat.zero_le _⟩ ?_ ?_
      · refine hWh.mono ?_ (fun _ _ h => h)
        simp only [Cond.cost,Expr.cost]
        omega
      · rintro j σ r' hj ⟨hm,hr,e0,e1,e2,e3,-⟩
        have hle : (j+1)*dv ≤ a := (Nat.le_div_iff_mul_le (by omega)).mp (show j+1 ≤ a/dv by omega)
        have hj1 : j+1 ≤ a := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hle
        refine ⟨⟨trivial,⟨trivial,by simpa [Expr.Safe] using h1,?_⟩⟩,?_,
          by simp [OracleNativeConditionReads,OracleNativeExpressionReads],?_⟩
        · simp only [Expr.val,Op.eval,e0]
          exact_mod_cast hW (a+1) (by omega)
        · simp only [Cond.Holds,Expr.val,Op.eval,e0,e3]
          exact_mod_cast (show (j+1)*dv < a+1 by omega)
        · refine IEnds.seq 4 (Q₁ := fun σ' r'' => σ' = { σ with loc := Function.update σ.loc 2 ((j : ℤ)+1) } ∧ r'' = r')
            (IEnds.set ⟨trivial,by simpa [Expr.Safe] using h1,?_⟩
              (by simp [OracleNativeExpressionReads]) (by simp only [Expr.cost]; omega)
              ⟨by simp [Expr.val,Op.eval,e2],rfl⟩) ?_ (by omega)
          · simp only [Expr.val,Op.eval,e2]
            exact_mod_cast hW (j+1) (by omega)
          rintro σ3 r3 ⟨rfl,hr3⟩
          rw [hr3]
          refine IEnds.set ⟨trivial,trivial,?_⟩ (by simp [OracleNativeExpressionReads])
            (by simp only [Expr.cost]; omega) ⟨by simp [hm],hr,?_⟩
          · simp only [Expr.val,Op.eval,Function.update_apply,e3,e1]
            simp only [show (3 : ℕ) ≠ 2 by omega,ite_false]
            exact_mod_cast hW ((j+1)*dv+dv) (by omega)
          · refine ⟨?_,?_,?_,?_,by omega⟩ <;>
              simp [Expr.val,Op.eval,Function.update_apply,e3,e1,e0,e2] <;> push_cast <;> ring
      · rintro σ r' ⟨hm,hr,e0,e1,e2,e3,hjn⟩
        refine ⟨⟨trivial,⟨trivial,by simpa [Expr.Safe] using h1,?_⟩⟩,?_,
          by simp [OracleNativeConditionReads,OracleNativeExpressionReads],hm,hr,e2⟩
        · simp only [Expr.val,Op.eval,e0]
          exact_mod_cast hW (a+1) (by omega)
        · simp only [Cond.Holds,Expr.val,Op.eval,e0,e3,not_lt]
          exact_mod_cast (show a+1 ≤ (a/dv+1)*dv by nlinarith)
  · rintro σ' r' ⟨hm,hr,e2⟩
    refine IEnds.set trivial trivial (by simp only [Expr.cost]; omega) ?_
    simp [Expr.val,e2,hm,hr]

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, B2 roots: the Yates tables (math)

The channel roots of a raw table (`lowRunChannelRoot`) are computed by a Yates pass over the `M`
inner coordinates. Coordinate `j` has the raw digit `d = 3·n+o` (normal letter `n`, opposite
letter `o`) and the two channel bits `α` (site `inl j`) and `β` (site `inr j`). Its factor
`l2wbrF right α β d` has degree `≤ 1`.

Stage `t` is a flat table `l2wbrV t`. Its index is `l2wbrEnc (2^t) D h b a g`, where
* `h < K·12^{M-t}` is the outer index times `12^{M-t}` plus the unprocessed digits;
* `b, a < 2^t` are the bits of the processed `inr`/`inl` sites;
* `g < D = 2M+1` is the degree.

Stage `0` is the raw table with a degree axis, and stage `t+1` is `l2wbrStep` of stage `t`. At
`t = M` the index is `(outerIdx o·4^M + chMask ch)·D + g`, the `L2WBVRootsAt` format
(`l2wbr_final`).

Parts (math):
* `l2wbr_prog_eq` (S): the stage program's 4-term formula equals the `Σ_d` step;
* `l2wbrV_T` (M): `l2wbrV` holds the coefficients of the polynomial stages `l2wbrT`;
* `l2wbr_root` (M): `l2wbrT` at `t = M` is `lowRunChannelRoot`;
* `l2wbrV_bound` (S): `|l2wbrV t i| ≤ 8^t·B`;
* `l2wbr_sizes` (S): the stage sizes sum to at most the raw size.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam Polynomial

noncomputable section

/-! ## Factors -/

/-- The normal channel factor of the letter `n`. -/
def l2wbrN (bit : Bool) (n : Fin 4) : ℤ[X] :=
  alignedChannelNormal bit (fun l => if l = n then 1 else 0)

/-- The opposite channel factor of the letter `o`. -/
def l2wbrO (bit : Bool) (o : Fin 3) : ℤ[X] :=
  alignedChannelOpposite bit (fun l => if l = o then 1 else 0)

/-- The factor of one inner coordinate with digit `d = 3n+o` and channel bits `α` (site `inl j`),
`β` (site `inr j`). -/
def l2wbrF (right α β : Bool) (d : Fin 12) : ℤ[X] :=
  if right then l2wbrO α ((finProdFinEquiv (m := 4) (n := 3)).symm d).2 *
      l2wbrN β ((finProdFinEquiv (m := 4) (n := 3)).symm d).1
  else l2wbrN α ((finProdFinEquiv (m := 4) (n := 3)).symm d).1 *
      l2wbrO β ((finProdFinEquiv (m := 4) (n := 3)).symm d).2

def l2wbrC0 (right α β : Bool) (d : Fin 12) : ℤ := (l2wbrF right α β d).coeff 0
def l2wbrC1 (right α β : Bool) (d : Fin 12) : ℤ := (l2wbrF right α β d).coeff 1

/-- The polynomial stages: `h` holds the outer index and the unprocessed digits, low digit first. -/
def l2wbrT (right : Bool) (rawN : ℕ → ℤ) (A B : ℕ → Bool) : ℕ → ℕ → ℤ[X]
  | 0, h => C (rawN h)
  | t+1, h => ∑ d : Fin 12, l2wbrF right (A t) (B t) d * l2wbrT right rawN A B t (12*h+d.val)

/-! ## Flat tables -/

/-- The flat index of `(h, b, a, g)` at stage `t` (`P = 2^t`). -/
def l2wbrEnc (P D h b a g : ℕ) : ℕ := ((h*P+b)*P+a)*D+g

/-- The size of stage `t`. -/
def l2wbrSize (K M D t : ℕ) : ℕ := K*12^(M-t)*4^t*D

/-- One stage: entry `i` of stage `t+1` from the stage-`t` table `W`. -/
def l2wbrStep (right : Bool) (D t : ℕ) (W : ℕ → ℤ) (i : ℕ) : ℤ :=
  let P := 2^t
  let g := i % D
  let q := i / D
  let a' := q % (2*P)
  let b' := q / (2*P) % (2*P)
  let h := q / (2*P) / (2*P)
  ∑ d : Fin 12, (l2wbrC0 right (decide (P ≤ a')) (decide (P ≤ b')) d *
      W (l2wbrEnc P D (12*h+d.val) (b' % P) (a' % P) g) +
    if 1 ≤ g then l2wbrC1 right (decide (P ≤ a')) (decide (P ≤ b')) d *
      W (l2wbrEnc P D (12*h+d.val) (b' % P) (a' % P) (g-1)) else 0)

/-- The flat stages: stage `0` is the raw table `rawN` with a degree axis. -/
def l2wbrV (right : Bool) (rawN : ℕ → ℤ) (D : ℕ) : ℕ → ℕ → ℤ
  | 0 => fun i => if i % D = 0 then rawN (i / D) else 0
  | t+1 => l2wbrStep right D t (l2wbrV right rawN D t)

/-- The 4-term value the stage program computes. `x d` is the input of digit `d` at degree
`g`, and `y` is the input of digit `6+oo` at degree `g-1` (or `0` at `g = 0`). -/
def l2wbrProg (right α β : Bool) (x : ℕ → ℤ) (y : ℤ) : ℤ :=
  let nb := if right then β else α
  let ob := if right then α else β
  let oo : ℕ := if ob then 2 else 0
  let wo : ℤ := if ob then 1 else 2
  wo*(if nb then x (9+oo) else -x oo-x (3+oo)+x (6+oo)+y)

/-! ## The math parts -/

set_option linter.unusedVariables false in
/-- (S) The stage program's formula is the step. -/
def l2wbr_prog_eq.stmt (right α β : Bool) (x x' : ℕ → ℤ) (g : ℕ) (_ :
    (∑ d : Fin 12, (l2wbrC0 right α β d*x d.val+
      if 1 ≤ g then l2wbrC1 right α β d*x' d.val else 0)) =
    l2wbrProg right α β x
      (if 1 ≤ g then x' (6+(if (if right then α else β) then 2 else 0)) else 0)) :
    Prop := True

set_option linter.unusedVariables false in
/-- (M) The flat stages hold the coefficients of the polynomial stages. -/
def l2wbrV_T.stmt (right : Bool) (rawN : ℕ → ℤ) (D t h b a g : ℕ) (hb : b < 2^t) (ha : a < 2^t)
    (hg : g < D) (_ :
    l2wbrV right rawN D t (l2wbrEnc (2^t) D h b a g) =
      (l2wbrT right rawN (Nat.testBit a) (Nat.testBit b) t h).coeff g) :
    Prop := True

set_option linter.unusedVariables false in
/-- (M) The last polynomial stage is the channel root. The channel mask splits as
`a + 2^M·b` (`inl` sites low). -/
def l2wbr_root.stmt {M k : ℕ} (right : Bool) (raw : AlignedRawHalf M k → ℤ) (rawN : ℕ → ℤ)
    (hraw : ∀ w, rawN (l2wbvRawIdx w) = raw w) (ch : Finset (LowRunSite M)) (o : LowRunOuterLetters k) (_ :
    ∃ a b : ℕ, a < 2^M ∧ b < 2^M ∧ l2wbvChMask ch = a+2^M*b ∧
      l2wbrT right rawN (Nat.testBit a) (Nat.testBit b) M (l2wbvOuterIdx o) =
        lowRunChannelRoot right raw ch o) :
    Prop := True

set_option linter.unusedVariables false in
/-- (S) The stages grow by at most `8` per step. -/
def l2wbrV_bound.stmt (right : Bool) (rawN : ℕ → ℤ) (K M D B : ℕ)
    (hB : ∀ c < K*12^M, |rawN c| ≤ (B : ℤ)) (t : ℕ) (ht : t ≤ M) (i : ℕ) (hi : i < l2wbrSize K M D t) (_ :
    |l2wbrV right rawN D t i| ≤ ((8^t*B : ℕ) : ℤ)) :
    Prop := True

set_option linter.unusedVariables false in
/-- (S) The stage sizes: `2·Σ_{t<M} size(t+1) ≤ size 0`. -/
def l2wbr_sizes.stmt (K M D : ℕ) (_ :
    2*∑ t ∈ Finset.range M, l2wbrSize K M D (t+1) ≤ l2wbrSize K M D 0) :
    Prop := True

/-! ## The final table -/

theorem l2wbr_enc_final (M D o b a g : ℕ) :
    l2wbrEnc (2^M) D o b a g = (o*4^M+(a+2^M*b))*D+g := by
  unfold l2wbrEnc
  rw [show (4 : ℕ)^M = 2^M*2^M by rw [← mul_pow]; norm_num]
  ring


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

theorem frontierH2C5Q_passFrame_proof {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p]
    {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b ctx : ℕ}
    {mem mem' : ℕ → ℤ} {live live' : Set ℤ}
    (h : H2QCtxOk ps lim x hp hn source plan b mem live ctx)
    (hSame : ∀ z < ctx+14, mem' z = mem z) (hLive : live ⊆ live') :
    H2QCtxOk ps lim x hp hn source plan b mem' live' ctx := by
  obtain ⟨fr0, stop, hIn, hSum, hStop, hSeg, hSpan, hInit⟩ := h
  have hFree : freeBase x hp fr0 ≤ stop := hIn.2.2.2
  obtain ⟨hL1,hL2,hL3⟩ := h1_layout x hp fr0
  refine ⟨fr0, stop, ?_, ?_, hStop, ?_, ?_, hInit.mono hLive⟩
  · exact h1_stageInput_transport hIn
      (fun z hz _ => hSame z (by omega)) hLive
  · intro q r
    have hlt : hiBase x hp fr0+q.val*runs x hp+r.val < hiBase x hp fr0+slabWidth x hp := by
      have := q.2; have := r.2
      simp only [slabWidth]
      nlinarith [q.2, r.2, Nat.succ_le_of_lt q.2]
    rw [hSame _ (by omega)]
    exact hSum q r
  · intro i hi
    have hi' : i < 14 := by simpa [passContext,slabArgVals,foldedScratchOracleTask] using hi
    rw [hSame (ctx+i) (by omega)]
    exact hSeg i hi
  · exact fun i a b => hLive (hSpan i a b)

theorem frontierH2C5Q_passFrame_done : stub_pi% @APSPResearch.Frontier.frontierH2C5Q_passFrame.stmt :=
  @frontierH2C5Q_passFrame_proof


end
end Frontier
end APSPResearch
end
