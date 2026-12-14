module

public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Data.Nat.Bitwise
public import Submission.M32
public import Submission.M33
public import Submission.M34
public import Submission.M7

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/

section

/-!
# Theorem 21(a), the reduction of Chan and He: the problems on three sets and on arrays

The problems between which the reduction of [CH20] passes on its way from 3SUM to Convolution-3SUM:
3SUM on three sets (`HasSol`), Convolution-3SUM on three arrays (`ConvSol`, and `Node.Conv` for the
arrays of a node of the recursion tree) and on one array (`ConvOne`).  An array is a function on
`ℕ`, of which only the cells below a given length are read.  `Bdd U S` says that the elements of `S`
have absolute value at most `U`.
-/

@[expose] public section

namespace ThreeSumApsp

namespace ChanHe

open Finset

/-- 3SUM on three sets (Definition 2.1 of [CH20], without the requirement that the sets have the
same size). -/
def HasSol (S₁ S₂ S₃ : Finset ℤ) : Prop := ∃ a ∈ S₁, ∃ b ∈ S₂, ∃ c ∈ S₃, a + b + c = 0

/-- Convolution-3SUM on three arrays of length `N` (Definition 2.2 of [CH20]).  [CH20] does not say
where the indices start or what happens when `i + j` leaves the array: we number the cells from 0
and ask for `i + j < N`. -/
def ConvSol (N : ℕ) (X Y Z : ℕ → ℤ) : Prop := ∃ i j : ℕ, i + j < N ∧ X i + Y j = Z (i + j)

/-- Convolution-3SUM on one array of length `N`: the three arrays are the same.  This is the
`Convolution3SUM` of Section 1.2 for the first `N` cells (`convolution3SUM_iff_convOne`). -/
def ConvOne (N : ℕ) (y : ℕ → ℤ) : Prop := ConvSol N y y y

/-- The Convolution-3SUM instance of the node has a solution, at length `N`. -/
def Node.Conv (ν : Node) (U N : ℕ) : Prop :=
  ConvSol N (arrXY ν.S₁ ν.M U) (arrXY ν.S₂ ν.M U) (arrZ ν.S₃ ν.M U)

/-- All elements of `S` have absolute value at most `U`. -/
def Bdd (U : ℕ) (S : Finset ℤ) : Prop := ∀ x ∈ S, |x| ≤ (U : ℤ)

end ChanHe

end ThreeSumApsp

end
end

section

/-!
# The reduction from 3SUM to Convolution-3SUM after Chan and He, as a program.  Specifications

Theorem 21(a), after [CH20, Theorem 5.1].  This file contains no program
and no proof.  It states the specifications of the routines of the reduction: the general library,
the routines below the recursion tree, the tree, and the routines that prepare the splittings.  The
proof of a routine uses only the specifications of the routines that it calls.

* The pure models are the definitions of the reduction themselves (`ChanHe.coll`, `heavy`,
  `modulus`, `Node.oneArray`, `nodes`, …), applied to finite sets.  A set lies in the memory as a
  list without repetitions, in any order, with its length passed beside its address (`SetAt`).
* The specification of a routine is a proposition `XSpec lim P p …`: "procedure number `p` of the
  program `P`, run on these arguments in a memory that satisfies this, ends within `tX` steps with
  this result in a memory that satisfies that" (`Meets`).  It is proved for every program that holds
  the body of X at the number `p` and meets the specifications of the routines that X calls.
* The last argument of most routines is the free pointer `fr`; such a routine writes only its output
  segments, the count table (which it leaves as it found it), and cells from `fr` on.
* The count table: `cap` cells from `cnt`, below every free pointer, all zeros between calls
  (`ZeroAt`).  A routine that uses it clears what it wrote.
* Time functions are definitions.  The time function of a caller is written in terms of those of its
  callees.
* Limits: one hypothesis `(xNeed …).Ok lim fr d`, or a field of the structure that collects the
  hypotheses of the routine.
-/

@[expose] public section

namespace Light.Sec3.ChanHe

open ThreeSumApsp ThreeSumApsp.ChanHe Finset

/-! ## Vocabulary -/

/-- The `len` cells from `a` hold the elements of the set `S`, each once, in some order. -/
def SetAt (μ : ℕ → ℤ) (a len : ℕ) (S : Finset ℤ) : Prop :=
  ∃ L : List ℤ, L.length = len ∧ Seg μ a L ∧ L.Nodup ∧ L.toFinset = S

/-- The `cap` cells from `cnt` hold zeros. -/
def ZeroAt (μ : ℕ → ℤ) (cnt cap : ℕ) : Prop := ∀ r < cap, μ (cnt + r) = 0

/-! ## Time functions and needs -/

/-- The time of a remainder of a number of absolute value at most `V`. -/
def tEmod (V : ℕ) : ℕ := 60 * (Nat.log 2 (V + 1) + 1) + 40
/-- What a remainder needs: words for doubled multiples of the modulus, and a cell for each of
them. -/
def emodNeed (V M : ℕ) : Need := ⟨4 * V + 4 * M + 16, Nat.log 2 (V + 1) + 2, 0⟩

/-- The remainders of `len` numbers. -/
def tResid (len V : ℕ) : ℕ := len * (tEmod V + 30) + 20
/-- One pass over `len` remainders that changes their counts. -/
def tTally (len : ℕ) : ℕ := 30 * len + 20
/-- The colliding pairs of a set of `len` numbers: remainders, counting, a pass that adds up, and
removing the counts. -/
def tColl (len V : ℕ) : ℕ := tResid len V + 2 * tTally len + 30 * len + 60
/-- The heavy elements of a set of `len` numbers: remainders, counting, a pass that copies, and
removing the counts. -/
def tHeavy (len V : ℕ) : ℕ := tResid len V + 2 * tTally len + 40 * len + 60
/-- One search: every candidate prime costs three collision counts. -/
def tSearch (np l₁ l₂ l₃ V : ℕ) : ℕ := np * (tColl l₁ V + tColl l₂ V + tColl l₃ V + 120) + 40
/-- The modulus of a node: two searches, and the collision counts modulo the first prime. -/
def tModulus (np l₁ l₂ l₃ V : ℕ) : ℕ := 2 * tSearch np l₁ l₂ l₃ V + tColl l₁ V + tColl l₂ V +
  tColl l₃ V + 160
/-- The array of a node: the padding pattern, and for each of the three sets remainders, counting, a
pass that writes, and removing the counts. -/
def tNodeArray (m l₁ l₂ l₃ V : ℕ) : ℕ :=
  80 * (2 * m ^ 2) + (tResid l₁ V + tResid l₂ V + tResid l₃ V) +
    2 * (tTally l₁ + tTally l₂ + tTally l₃) + 60 * (l₁ + l₂ + l₃) + 200

/-- The words that the routines below the tree need, for sets of at most `n` numbers of absolute
value at most `V` and moduli up to `M`: products of a collision count and a number of primes,
thresholds of the searches, entries and indices of the arrays. -/
def wordNeed (n V M : ℕ) : ℕ := 64 * (n + 1) ^ 2 * (M + 1) * (V + 1)

/-- The needs.  A caller's need covers its callees': the remainders of a set take `len` cells, a
long division `log₂ (V + 1) + 2`; the depth is the number of levels of calls below the routine. -/
def residNeed (len V M : ℕ) : Need := ⟨wordNeed len V M, Nat.log 2 (V + 1) + 2, 1⟩
/-- The need of coll and of heavy. -/
def collNeed (len V M : ℕ) : Need := ⟨wordNeed len V M, len + Nat.log 2 (V + 1) + 2, 2⟩
/-- The need of modulus; the moduli are at most `m²`. -/
def modulusNeed (n V m : ℕ) : Need := ⟨wordNeed n V (m * m), n + Nat.log 2 (V + 1) + 2, 4⟩
/-- The need of nodeArray. -/
def nodeArrayNeed (n V m : ℕ) : Need := ⟨wordNeed n V (m * m), n + Nat.log 2 (V + 1) + 2, 2⟩

/-! ## The generic library

The logarithms, the remainder, the sieve and sorting of the general library meet these
specifications (`EmodSpec` is below). -/

/-- The time of log2. -/
def tLog2 (x : ℕ) : ℕ := 30 * (Nat.log 2 x + 1) + 20

/-- log2(x) returns `⌊log₂ x⌋` (0 for `x = 0`); it touches no cell. -/
def Log2Spec (lim : Limits) (P : Program) (p : ℕ) : Prop :=
  ∀ (d x : ℕ) (μ : ℕ → ℤ), (4 * x + 4 : ℤ) ≤ lim.word →
    Meets lim P p d [x] μ (tLog2 x) fun r μ' => r = (Nat.log 2 x : ℤ) ∧ μ' = μ

/-- clog2(x) returns `⌈log₂ x⌉` (0 for `x ≤ 1`); it touches no cell. -/
def Clog2Spec (lim : Limits) (P : Program) (p : ℕ) : Prop :=
  ∀ (d x : ℕ) (μ : ℕ → ℤ), (4 * x + 4 : ℤ) ≤ lim.word →
    Meets lim P p d [x] μ (tLog2 x + 30) fun r μ' => r = (Nat.clog 2 x : ℤ) ∧ μ' = μ

/-- The time of the sieve. -/
def tPrimes (m : ℕ) : ℕ := 60 * m * (Nat.log 2 m + 2) + 60
/-- The need of the sieve: a table of `m + 1` cells. -/
def primesNeed (m : ℕ) : Need := ⟨4 * m + 16, m + 1, 0⟩

/-- primes(m, out, fr) writes the primes up to `m` in ascending order to `out` (room for `m` cells)
and returns their number. -/
def PrimesSpec (lim : Limits) (P : Program) (p : ℕ) : Prop :=
  ∀ (d fr m out : ℕ) (μ : ℕ → ℤ), out + m ≤ fr → (primesNeed m).Ok lim fr d →
    Meets lim P p d [m, out, fr] μ (tPrimes m) fun r μ' =>
      r = (#(Nat.primesLE m) : ℤ) ∧
        Seg μ' out (((Nat.primesLE m).sort (· ≤ ·)).map fun q : ℕ => (q : ℤ)) ∧
        KeptBut μ μ' fr out m

/-- The time of sorting. -/
def tSort (n : ℕ) : ℕ := 80 * n * (Nat.log 2 n + 2) + 60
/-- The need of sorting: `n` cells, and a level of calls for each halving. -/
def sortNeed (n V : ℕ) : Need := ⟨2 * V + 4 * n + 16, n, Nat.log 2 n + 2⟩

/-- sort(n, a, fr) sorts the `n` cells from `a` in place, in ascending order. -/
def SortSpec (lim : Limits) (P : Program) (p : ℕ) : Prop :=
  ∀ (d fr a V : ℕ) (L : List ℤ) (μ : ℕ → ℤ), Seg μ a L → AbsLe L V → a + L.length ≤ fr →
    (sortNeed L.length V).Ok lim fr d →
    Meets lim P p d [L.length, a, fr] μ (tSort L.length) fun _ μ' =>
      (∃ L' : List ℤ, Seg μ' a L' ∧ L'.Perm L ∧ L'.Pairwise (· ≤ ·)) ∧ KeptBut μ μ' fr a L.length

/-! ## Remainders, counts, collisions, heavy elements -/

/-- emod(x, M, fr) returns `x % M`, for `M ≥ 1`. -/
def EmodSpec (lim : Limits) (P : Program) (p : ℕ) : Prop :=
  ∀ (d fr V M : ℕ) (x : ℤ) (μ : ℕ → ℤ), 1 ≤ M → |x| ≤ (V : ℤ) → (emodNeed V M).Ok lim fr d →
    Meets lim P p d [x, M, fr] μ (tEmod V) fun r μ' => r = x % (M : ℤ) ∧ Kept μ μ' fr

/-- resid(len, s, sg, M, key, fr) writes the remainders of `sg · x` modulo `M`, for the `len`
numbers `x` from `s`, to `key`.  `sg` is 1 or -1. -/
def ResidSpec (lim : Limits) (P : Program) (p : ℕ) : Prop :=
  ∀ (d fr V M s key : ℕ) (sg : ℤ) (L : List ℤ) (μ : ℕ → ℤ), 1 ≤ M → (sg = 1 ∨ sg = -1) → AbsLe L V →
    Seg μ s L →
    s + L.length ≤ fr → key + L.length ≤ fr → Apart s L.length key L.length →
    (residNeed L.length V M).Ok lim fr d →
    Meets lim P p d [L.length, s, sg, M, key, fr] μ (tResid L.length V) fun _ μ' =>
      Seg μ' key (L.map fun x => (sg * x) % (M : ℤ)) ∧ KeptBut μ μ' fr key L.length

/-- tally(len, key, cnt, δ) adds `δ` to the cell `cnt + k` for each of the `len` numbers `k` from
`key`. -/
def TallySpec (lim : Limits) (P : Program) (p : ℕ) : Prop :=
  ∀ (d key cnt cap : ℕ) (δ : ℤ) (K : List ℕ) (μ : ℕ → ℤ), (∀ k ∈ K, k < cap) → (δ = 1 ∨ δ = -1) →
    Seg μ key (K.map fun k : ℕ => (k : ℤ)) → Apart key K.length cnt cap →
    (∀ r < cap, |μ (cnt + r)| ≤ (K.length : ℤ)) →
    key + K.length ≤ lim.space → cnt + cap ≤ lim.space → (lim.space : ℤ) ≤ lim.word →
    (2 * K.length + 2 : ℤ) ≤ lim.word →
    Meets lim P p d [K.length, key, cnt, δ] μ (tTally K.length) fun _ μ' =>
      (∀ r < cap, μ' (cnt + r) = μ (cnt + r) + δ * (K.count r : ℤ)) ∧ SameOutside μ μ' cnt cap

/-- A set of `len` numbers of absolute value at most `V` at `s`, and a table of zeros at `cnt` with
a cell for each remainder modulo `M`; both below the free pointer, and apart. -/
structure BucketMem (μ : ℕ → ℤ) (fr V M s len cnt cap : ℕ) (S : Finset ℤ) : Prop where
  modulus_pos : 1 ≤ M
  modulus_le : M ≤ cap
  bdd : Bdd V S
  set : SetAt μ s len S
  zero : ZeroAt μ cnt cap
  belowSet : s + len ≤ fr
  belowTable : cnt + cap ≤ fr
  apart : Apart s len cnt cap

/-- coll(len, s, M, cnt, fr) returns the number of colliding ordered pairs of the set at `s` modulo
`M`. -/
def CollSpec (lim : Limits) (P : Program) (p : ℕ) : Prop :=
  ∀ (d fr V M s len cnt cap : ℕ) (S : Finset ℤ) (μ : ℕ → ℤ), BucketMem μ fr V M s len cnt cap S →
    (collNeed len V M).Ok lim fr d →
    Meets lim P p d [len, s, M, cnt, fr] μ (tColl len V) fun r μ' =>
      r = (coll S M : ℤ) ∧ Kept μ μ' fr

/-- Where the output of heavy stands: below the free pointer, apart from the set and the table. -/
structure HeavyOut (fr s cnt cap out len : ℕ) : Prop where
  below : out + len ≤ fr
  apartSet : Apart s len out len
  apartTable : Apart out len cnt cap

/-- heavy(len, s, M, out, cnt, fr) writes the heavy elements of the set at `s` modulo `M` to `out`
(room for `len` cells) and returns their number. -/
def HeavySpec (lim : Limits) (P : Program) (p : ℕ) : Prop :=
  ∀ (d fr V M s len out cnt cap : ℕ) (S : Finset ℤ) (μ : ℕ → ℤ),
    BucketMem μ fr V M s len cnt cap S → HeavyOut fr s cnt cap out len →
    (collNeed len V M).Ok lim fr d →
    Meets lim P p d [len, s, M, out, cnt, fr] μ (tHeavy len V) fun r μ' =>
      r = (#(heavy S M) : ℤ) ∧ SetAt μ' out #(heavy S M) (heavy S M) ∧ KeptBut μ μ' fr out len

/-! ## The modulus of a node -/

/-- The primes up to `m`, in ascending order, lie in the `np` cells from `pr`. -/
def PrimesAt (μ : ℕ → ℤ) (pr np m : ℕ) : Prop :=
  np = #(Nat.primesLE m) ∧ Seg μ pr (((Nat.primesLE m).sort (· ≤ ·)).map fun q : ℕ => (q : ℤ))

/-- A set in the memory: the address and the length of its list, and the set. -/
structure Slot : Type where
  (addr len : ℕ)
  set : Finset ℤ

/-- What the routines below the recursion tree share: the free pointer `fr`; the bounds `n` on the
sizes of the sets and `V` on their elements; the bound `m` on the primes, their number `np` and the
address `pr` of their list; the address `cnt` of the count table of `m²` cells. -/
structure Env : Type where
  (fr n V m np pr cnt : ℕ)

/-- The primes up to `m` and the count table are in the memory, below the free pointer and apart. -/
structure Env.Ok (μ : ℕ → ℤ) (e : Env) : Prop where
  primes : PrimesAt μ e.pr e.np e.m
  zero : ZeroAt μ e.cnt (e.m * e.m)
  belowPr : e.pr + e.np ≤ e.fr
  belowCnt : e.cnt + e.m * e.m ≤ e.fr
  apartPr : Apart e.pr e.np e.cnt (e.m * e.m)

/-- A set of at most `n` numbers of absolute value at most `V` is in the memory, below the free
pointer and apart from the count table. -/
structure Slot.Ok (μ : ℕ → ℤ) (e : Env) (X : Slot) : Prop where
  set : SetAt μ X.addr X.len X.set
  le : X.len ≤ e.n
  bdd : Bdd e.V X.set
  below : X.addr + X.len ≤ e.fr
  apart : Apart X.addr X.len e.cnt (e.m * e.m)

/-- A node of the recursion tree in the memory: its three sets, and what the routines share. -/
structure NodeArgs : Type extends Env where
  (X₁ X₂ X₃ : Slot)

/-- The addresses and lengths of the three sets, as the routines are given them. -/
@[simp] abbrev NodeArgs.sets (a : NodeArgs) : List ℤ :=
  [a.X₁.addr, a.X₁.len, a.X₂.addr, a.X₂.len, a.X₃.addr, a.X₃.len]

/-- The three sets of a node, the primes and the count table are in the memory. -/
structure NodeMem (μ : ℕ → ℤ) (a : NodeArgs) : Prop where
  envOk : a.toEnv.Ok μ
  set₁ : a.X₁.Ok μ a.toEnv
  set₂ : a.X₂.Ok μ a.toEnv
  set₃ : a.X₃.Ok μ a.toEnv

/-- The arguments of search: a node, the factor `mult` of the moduli, and a bound for each set. -/
structure SearchArgs : Type extends NodeArgs where
  (mult b₁ b₂ b₃ : ℕ)

/-- The values of the arguments of search. -/
@[simp] abbrev SearchArgs.vals (x : SearchArgs) : List ℤ :=
  (x.mult : ℤ) :: x.sets ++ [(x.b₁ : ℤ), x.b₂, x.b₃, x.np, x.pr, x.cnt, x.fr]

/-- A candidate `q` is good: each of the three sets has at most `bᵢ / np` colliding pairs modulo
`mult · q`. -/
def SearchArgs.Good (x : SearchArgs) (q : ℕ) : Prop :=
  coll x.X₁.set (x.mult * q) * x.np ≤ x.b₁ ∧ coll x.X₂.set (x.mult * q) * x.np ≤ x.b₂ ∧
    coll x.X₃.set (x.mult * q) * x.np ≤ x.b₃

instance (x : SearchArgs) : DecidablePred x.Good := fun q => by
  unfold SearchArgs.Good
  infer_instance

/-- The need of search. -/
def searchNeed (n V m : ℕ) : Need := ⟨wordNeed n V (m * m), n + Nat.log 2 (V + 1) + 2, 3⟩

/-- search(mult, s₁, l₁, s₂, l₂, s₃, l₃, b₁, b₂, b₃, np, pr, cnt, fr) returns the least good prime
up to `m`, and 1 if there is none. -/
def SearchSpec (lim : Limits) (P : Program) (p : ℕ) : Prop :=
  ∀ (x : SearchArgs) (μ : ℕ → ℤ), NodeMem μ x.toNodeArgs → 1 ≤ x.mult → x.mult ≤ x.m →
    ∀ d, (searchNeed x.n x.V x.m).Ok lim x.fr d →
    Meets lim P p d x.vals μ (tSearch x.np x.X₁.len x.X₂.len x.X₃.len x.V) fun r μ' =>
      r = (pick {q ∈ Nat.primesLE x.m | x.Good q} : ℤ) ∧ Kept μ μ' x.fr

/-- The values of the arguments of modulus. -/
@[simp] abbrev NodeArgs.modulusVals (a : NodeArgs) (Λ : ℕ) : List ℤ :=
  a.sets ++ [(Λ : ℤ), a.np, a.pr, a.cnt, a.fr]

/-- modulus(s₁, l₁, s₂, l₂, s₃, l₃, Λ, np, pr, cnt, fr) returns the modulus of the node. -/
def ModulusSpec (lim : Limits) (P : Program) (p : ℕ) : Prop :=
  ∀ (a : NodeArgs) (Λ : ℕ) (μ : ℕ → ℤ), NodeMem μ a → Λ ≤ a.V + 2 →
    ∀ d, (modulusNeed a.n a.V a.m).Ok lim a.fr d →
    Meets lim P p d (a.modulusVals Λ) μ
      (tModulus a.np a.X₁.len a.X₂.len a.X₃.len a.V) fun r μ' =>
      r = (modulus (Nat.primesLE a.m) Λ a.X₁.set a.X₂.set a.X₃.set : ℤ) ∧ Kept μ μ' a.fr

/-! ## The array of a node -/

/-- Where the array of a node is written: `8 m²` cells from `y`, below the free pointer and apart
from the three sets and the count table. -/
structure NodeArrayOut (a : NodeArgs) (y : ℕ) : Prop where
  below : y + 8 * a.m ^ 2 ≤ a.fr
  apart₁ : Apart y (8 * a.m ^ 2) a.X₁.addr a.X₁.len
  apart₂ : Apart y (8 * a.m ^ 2) a.X₂.addr a.X₂.len
  apart₃ : Apart y (8 * a.m ^ 2) a.X₃.addr a.X₃.len
  apartCnt : Apart y (8 * a.m ^ 2) a.cnt (a.m * a.m)

/-- nodeArray(M, s₁, l₁, s₂, l₂, s₃, l₃, V, m, y, cnt, fr) writes the first `8 m²` cells of the
one-array instance of the node to `y`. -/
def NodeArraySpec (lim : Limits) (P : Program) (p : ℕ) : Prop :=
  ∀ (a : NodeArgs) (M y : ℕ) (μ : ℕ → ℤ), NodeMem μ a → 1 ≤ M → M ≤ a.m * a.m →
    NodeArrayOut a y →
    ∀ d, (nodeArrayNeed a.n a.V a.m).Ok lim a.fr d →
    Meets lim P p d ((M : ℤ) :: a.sets ++ [(a.V : ℤ), a.m, y, a.cnt, a.fr]) μ
      (tNodeArray a.m a.X₁.len a.X₂.len a.X₃.len a.V) fun _ μ' =>
      (∀ u < 8 * a.m ^ 2,
        μ' (y + u) = Node.oneArray ⟨a.X₁.set, a.X₂.set, a.X₃.set, M⟩ a.V u) ∧
        KeptBut μ μ' a.fr y (8 * a.m ^ 2)

/-! ## The recursion tree -/

/-- The number of calls of the recursive procedure: one for the triple, and those of the three
children if the triple is a node. -/
def treeCalls (Q : Finset ℕ) (Λ : ℕ) : ℕ → Finset ℤ → Finset ℤ → Finset ℤ → ℕ
  | 0, _, _, _ => 1
  | f + 1, S₁, S₂, S₃ =>
    if S₁ = ∅ ∨ S₂ = ∅ ∨ S₃ = ∅ then 1 else
      1 + (treeCalls Q Λ f (heavy S₁ (modulus Q Λ S₁ S₂ S₃)) S₂ S₃ +
        treeCalls Q Λ f S₁ (heavy S₂ (modulus Q Λ S₁ S₂ S₃)) S₃ +
        treeCalls Q Λ f S₁ S₂ (heavy S₃ (modulus Q Λ S₁ S₂ S₃)))

/-- The cost of one node, when a Convolution-3SUM solver takes `T N B` steps: the modulus, the
array, the call, and the three sets of heavy elements. -/
def tNode (T : ℕ → ℕ → ℕ) (n V m np : ℕ) : ℕ :=
  tModulus np n n n V + tNodeArray m n n n V + T (8 * m ^ 2) (60 * V + 40) + 3 * tHeavy n V + 300

/-- The time of the recursive procedure. -/
def tNodes (T : ℕ → ℕ → ℕ) (n V m np calls : ℕ) : ℕ := calls * (tNode T n V m np + 60)

/-- What the recursive procedure needs with `f` levels to go: a set of heavy elements for each
level, one array, and what the solver needs. -/
def nodesNeed (r : ℕ → ℕ → Need) (n V m f : ℕ) : Need :=
  ⟨max (modulusNeed n V m).word (r (8 * m ^ 2) (60 * V + 40)).word,
    f * n + 8 * m ^ 2 + max (modulusNeed n V m).cells (r (8 * m ^ 2) (60 * V + 40)).cells,
    f + 1 + max (modulusNeed n V m).depth (r (8 * m ^ 2) (60 * V + 40)).depth⟩

/-- The block of parameters that the recursive procedure gets by its address `cx`: `V`, `m`, `Λ`,
`np`, `pr`, `cnt`. -/
def CtxAt (μ : ℕ → ℤ) (cx V m Λ np pr cnt : ℕ) : Prop := Seg μ cx [(V : ℤ), m, Λ, np, pr, cnt]

/-- What the recursive procedure assumes with `f` levels to go: the memory of a node, the block of
parameters at `cx`, below the free pointer and apart from the count table, and the limits. -/
structure NodesPre (lim : Limits) (r : ℕ → ℕ → Need) (μ : ℕ → ℤ) (a : NodeArgs) (Λ cx f d : ℕ) :
    Prop where
  mem : NodeMem μ a
  ctx : CtxAt μ cx a.V a.m Λ a.np a.pr a.cnt
  belowCtx : cx + 6 ≤ a.fr
  apartCtx : Apart cx 6 a.cnt (a.m * a.m)
  V_pos : 1 ≤ a.V
  m_pos : 1 ≤ a.m
  lam : Λ = Lam a.V
  primes : (Nat.primesLE a.m).Nonempty
  ok : (nodesNeed r a.n a.V a.m f).Ok lim a.fr d

/-- The number of calls of the procedure for the tree with `f` levels below a node. -/
abbrev NodeArgs.calls (a : NodeArgs) (Λ f : ℕ) : ℕ :=
  treeCalls (Nat.primesLE a.m) Λ f a.X₁.set a.X₂.set a.X₃.set

/-- Some node of the tree of a three-set input gives a yes-instance. -/
def TreeYes (m Λ f V : ℕ) (S₁ S₂ S₃ : Finset ℤ) : Prop :=
  ∃ ν ∈ nodes (Nat.primesLE m) Λ f S₁ S₂ S₃, ConvOne (8 * m ^ 2) (ν.oneArray V)

/-- The one-array instance of some node of the tree with `f` levels below a node in the memory is a
yes-instance. -/
abbrev NodeArgs.Yes (a : NodeArgs) (Λ f : ℕ) : Prop :=
  TreeYes a.m Λ f a.V a.X₁.set a.X₂.set a.X₃.set

/-- The specification of nodes for trees with `f` levels: see `NodesSpec`. -/
def NodesSpecAt (lim : Limits) (P : Program) (p : ℕ) (T : ℕ → ℕ → ℕ) (r : ℕ → ℕ → Need) (f : ℕ) :
    Prop :=
  ∀ (a : NodeArgs) (Λ cx : ℕ) (μ : ℕ → ℤ) (d : ℕ), NodesPre lim r μ a Λ cx f d →
    Meets lim P p d ((f : ℤ) :: a.sets ++ [(cx : ℤ), a.fr]) μ
      (tNodes T a.n a.V a.m a.np (a.calls Λ f)) fun res μ' =>
        res = ThreeSumApsp.flag (a.Yes Λ f) ∧ Kept μ μ' a.fr

/-- nodes(f, s₁, l₁, s₂, l₂, s₃, l₃, cx, fr) returns 1 if the one-array instance of some node of the
tree with `f` levels is a yes-instance at length `8 m²`, and 0 if not.  `T` and `r` are the time and
the need of the Convolution-3SUM solver that it calls. -/
def NodesSpec (lim : Limits) (P : Program) (p : ℕ) (T : ℕ → ℕ → ℕ) (r : ℕ → ℕ → Need) : Prop :=
  ∀ f, NodesSpecAt lim P p T r f

/-! ## The front: distinct values, multiplicities, binary digits, the splittings -/

/-- The time of distinct. -/
def tDistinct (n : ℕ) : ℕ := 60 * n + 40
/-- The time of twice. -/
def tTwice (n : ℕ) : ℕ := 60 * n + 40
/-- The time of zeroThree. -/
def tZeroThree (n : ℕ) : ℕ := 40 * n + 40
/-- The time of bits. -/
def tBits (len Λ : ℕ) : ℕ := len * (60 * Λ + 40) + 40 * Λ + 60
/-- The time of pick. -/
def tPick (len : ℕ) : ℕ := 90 * len + 40

/-- What distinct assumes: the sorted list stands at `a`; the three regions lie in the memory and do
not meet; addresses and counts fit in a word. -/
structure Distinct.Ctx (lim : Limits) (μ : ℕ → ℤ) (a val mul : ℕ) (L : List ℤ) : Prop where
  sorted : L.Pairwise (· ≤ ·)
  seg : Seg μ a L
  apartVal : Apart a L.length val L.length
  apartMul : Apart a L.length mul L.length
  apart : Apart val L.length mul L.length
  spaceSrc : a + L.length ≤ lim.space
  spaceVal : val + L.length ≤ lim.space
  spaceMul : mul + L.length ≤ lim.space
  space_le : (lim.space : ℤ) ≤ lim.word
  word : (2 * L.length + 8 : ℤ) ≤ lim.word

/-- distinct(n, a, val, mul): the `n` cells from `a` hold a sorted list.  Writes its distinct values
to `val` and how often each occurs to `mul` (room for `n` cells each), and returns the number of
distinct values. -/
def DistinctSpec (lim : Limits) (P : Program) (p : ℕ) : Prop :=
  ∀ (d a val mul : ℕ) (L : List ℤ) (μ : ℕ → ℤ), Distinct.Ctx lim μ a val mul L →
    Meets lim P p d [L.length, a, val, mul] μ (tDistinct L.length) fun r μ' =>
      (∃ D : List ℤ, r = (D.length : ℤ) ∧ D.Nodup ∧ D.toFinset = L.toFinset ∧ Seg μ' val D ∧
        Seg μ' mul (D.map fun x => (L.count x : ℤ))) ∧
      SameOutside2 μ μ' val L.length mul L.length

/-- The doubles of the values that are not 0 and occur at least twice. -/
def twiceList (D C : List ℤ) : List ℤ :=
  ((D.zip C).filter fun q => decide (q.1 ≠ 0 ∧ 2 ≤ q.2)).map fun q => 2 * q.1

/-- What twice assumes: the values, of absolute value at most `V`, stand at `val` and as many
multiplicities at `mul`; the three regions lie in the memory, and the output meets neither of the
others; addresses and doubled values fit in a word. -/
structure Twice.Ctx (lim : Limits) (μ : ℕ → ℤ) (val mul out V : ℕ) (D C : List ℤ) : Prop where
  len : C.length = D.length
  bounded : AbsLe D V
  segVal : Seg μ val D
  segMul : Seg μ mul C
  apartVal : Apart val D.length out D.length
  apartMul : Apart mul D.length out D.length
  spaceVal : val + D.length ≤ lim.space
  spaceMul : mul + D.length ≤ lim.space
  spaceOut : out + D.length ≤ lim.space
  space_le : (lim.space : ℤ) ≤ lim.word
  word : (2 * V + 2 * D.length + 8 : ℤ) ≤ lim.word

/-- twice(nd, val, mul, out) writes the doubles of the values that are not 0 and occur at least
twice to `out` (room for `nd` cells), and returns their number. -/
def TwiceSpec (lim : Limits) (P : Program) (p : ℕ) : Prop :=
  ∀ (d val mul out V : ℕ) (D C : List ℤ) (μ : ℕ → ℤ), Twice.Ctx lim μ val mul out V D C →
    Meets lim P p d [D.length, val, mul, out] μ (tTwice D.length) fun r μ' =>
      r = ((twiceList D C).length : ℤ) ∧ Seg μ' out (twiceList D C) ∧ SameOutside μ μ' out D.length

/-- zeroThree(nd, val, mul) returns 1 if the value 0 occurs at least three times, and 0 if not; it
writes no cell. -/
def ZeroThreeSpec (lim : Limits) (P : Program) (p : ℕ) : Prop :=
  ∀ (d val mul : ℕ) (D C : List ℤ) (μ : ℕ → ℤ), C.length = D.length → Seg μ val D → Seg μ mul C →
    val + D.length ≤ lim.space → mul + D.length ≤ lim.space → (lim.space : ℤ) ≤ lim.word →
    (2 * D.length + 8 : ℤ) ≤ lim.word →
    Meets lim P p d [D.length, val, mul] μ (tZeroThree D.length) fun r μ' =>
      r = ThreeSumApsp.flag (∃ q ∈ D.zip C, q.1 = 0 ∧ 3 ≤ q.2) ∧ μ' = μ

/-- The table of the binary digits of the labels: digit `β` of the label of the `i`-th element in
cell `i Λ + β`. -/
def bitTable (V Λ : ℕ) (L : List ℤ) : List ℤ :=
  L.flatMap fun x => (List.range Λ).map fun β => if (lab V x).testBit β then 1 else 0

/-- What bits assumes: the list of numbers of absolute value at most `V` stands at `s`; the labels
have `Λ` binary digits, and `2^Λ` is not much larger than they are; the list and the table lie in
the memory and do not meet; addresses and doubled labels fit in a word. -/
structure Bits.Ctx (lim : Limits) (μ : ℕ → ℤ) (s V Λ bt : ℕ) (L : List ℤ) : Prop where
  bounded : AbsLe L V
  lt_pow : 2 * V < 2 ^ Λ
  pow_le : 2 ^ Λ ≤ 4 * V + 4
  seg : Seg μ s L
  apart : Apart s L.length bt (L.length * Λ)
  spaceSrc : s + L.length ≤ lim.space
  spaceTable : bt + L.length * Λ ≤ lim.space
  space_le : (lim.space : ℤ) ≤ lim.word
  word : (8 * V + 16 : ℤ) ≤ lim.word

/-- bits(len, s, V, Λ, bt, fr) writes the table of the binary digits of the labels `x + V` of the
`len` numbers from `s` to `bt` (`len Λ` cells).  It does not use the free pointer. -/
def BitsSpec (lim : Limits) (P : Program) (p : ℕ) : Prop :=
  ∀ (d fr s bt V Λ : ℕ) (L : List ℤ) (μ : ℕ → ℤ), Bits.Ctx lim μ s V Λ bt L →
    Meets lim P p d [L.length, s, V, Λ, bt, fr] μ (tBits L.length Λ) fun _ μ' =>
      Seg μ' bt (bitTable V Λ L) ∧ SameOutside μ μ' bt (L.length * Λ)

/-- The elements whose digit `β` is `x` and, unless `two = 0`, whose digit `β'` is `x'`. -/
def pickList (Λ β β' : ℕ) (x x' two : ℤ) (L BT : List ℤ) : List ℤ :=
  ((List.range L.length).filter fun i =>
    decide (BT.getD (i * Λ + β) 0 = x ∧ (two = 0 ∨ BT.getD (i * Λ + β') 0 = x'))).map
    fun i => L.getD i 0

/-- What pick assumes: the list stands at `s` and the table of its digits at `bt`, `Λ` cells for
each element; the two positions are below `Λ`; the three regions lie in the memory, and the output
meets neither of the others; addresses fit in a word. -/
structure Pick.Ctx (lim : Limits) (μ : ℕ → ℤ) (s bt out Λ β β' : ℕ) (L BT : List ℤ) : Prop where
  lenTable : BT.length = L.length * Λ
  posA : β < Λ
  posB : β' < Λ
  segSrc : Seg μ s L
  segTable : Seg μ bt BT
  apartSrc : Apart s L.length out L.length
  apartTable : Apart bt (L.length * Λ) out L.length
  spaceSrc : s + L.length ≤ lim.space
  spaceTable : bt + L.length * Λ ≤ lim.space
  spaceOut : out + L.length ≤ lim.space
  space_le : (lim.space : ℤ) ≤ lim.word
  word : (8 : ℤ) ≤ lim.word

/-- pick(len, s, bt, Λ, β, x, β', x', two, out) writes the elements selected by one binary digit
(`two = 0`) or by two to `out` (room for `len` cells) and returns their number. -/
def PickSpec (lim : Limits) (P : Program) (p : ℕ) : Prop :=
  ∀ (d s bt out Λ β β' : ℕ) (x x' two : ℤ) (L BT : List ℤ) (μ : ℕ → ℤ),
    Pick.Ctx lim μ s bt out Λ β β' L BT →
    Meets lim P p d [L.length, s, bt, Λ, β, x, β', x', two, out] μ (tPick L.length) fun r μ' =>
      r = ((pickList Λ β β' x x' two L BT).length : ℤ) ∧
        Seg μ' out (pickList Λ β β' x x' two L BT) ∧ SameOutside μ μ' out L.length

end Light.Sec3.ChanHe

end
end

section

/-!
# Theorem 21(a), the reduction of Chan and He: the choice of the modulus

For Theorem 21(a): the deterministic reduction from 3SUM to
Convolution-3SUM after [CH20, Theorem 5.1] hashes the numbers by `x ↦ x mod pq`, for two primes
`p` and `q` that it finds by exhaustive search among the primes up to `m = mPar n U`.  This file
shows that both searches succeed and that few elements are badly hashed.

* An ordered pair of distinct elements of a set `S` collides modulo `M` if `M` divides their
  difference; `coll S M` counts these ordered pairs.  An element that collides with another one is
  heavy.  There are at most as many heavy elements as colliding pairs (`card_heavy_le_coll`).  The
  count is determined by the sizes of the residue classes (`coll_eq_sum`); the proofs below do not
  need this, a program that computes the count does.
* A nonzero difference has at most `Λ = Lam U` prime divisors.  So, summed over the candidates `q`
  in the set `Q` of primes that a search goes through, the pairs that collide modulo `M₀ q` number
  at most `Λ` times those that collide modulo `M₀` (`sum_coll_mul_le`).
* By counting (the finite form of Markov's inequality and of the union bound, which [CH20] uses),
  some candidate is, for each of the three sets, at most three times as bad as the average
  (`Finset.exists_forall_mul_card_le_mul_sum`, `exists_prime_coll_le`). So both searches succeed
  (`firstP_spec`, `secondP_spec`), and the modulus `pq` leaves at most `9Λ²|S|²/|Q|²` colliding
  pairs in each set `S` (`modulus_spec`).
* There are at least `wPar n U` primes up to `mPar n U` (`wPar_le_card_primesLE`, from the bound
  `2^m ≤ (m + 1) lcm(1, …, m)` of Mathlib).  With that many candidates a set `S` has at most
  `|S|²/(2n)` heavy elements (`card_heavy_modulus_le`, `le_card_primesLE_mPar_sq`).
-/

public section

namespace ThreeSumApsp

namespace ChanHe

open Finset

/-! ## Colliding pairs and heavy elements -/

/-- Two integers are congruent modulo `M` iff they have the same remainder. -/
theorem natCast_dvd_sub_iff_emod_eq (M : ℕ) (x y : ℤ) :
    (M : ℤ) ∣ x - y ↔ x % (M : ℤ) = y % (M : ℤ) :=
  Int.modEq_iff_dvd.symm.trans eq_comm

/-- Each heavy element is the first component of a colliding pair. -/
theorem card_heavy_le_coll (S : Finset ℤ) (M : ℕ) : #(heavy S M) ≤ coll S M := by
  refine (card_le_card fun x hx => ?_).trans (card_image_le (f := Prod.fst))
  obtain ⟨hxS, y, hyS, hne, hd⟩ := mem_filter.mp hx
  exact mem_image.mpr ⟨(x, y), mem_filter.mpr ⟨mem_offDiag.mpr ⟨hxS, hyS, hne.symm⟩, hd⟩, rfl⟩

/-- There are at most `|S|²` colliding ordered pairs. -/
theorem coll_le_sq (S : Finset ℤ) (M : ℕ) : coll S M ≤ #S ^ 2 :=
  calc coll S M ≤ #S.offDiag := card_filter_le _ _
    _ = #S * #S - #S := offDiag_card S
    _ ≤ #S ^ 2 := by rw [sq]; omega

/-- The collision count is determined by the sizes of the buckets: an element collides with the
other members of its bucket. -/
theorem coll_eq_sum (S : Finset ℤ) (M : ℕ) :
    coll S M = ∑ x ∈ S, (#(bucket S M (x % (M : ℤ))) - 1) := by
  have hfiber : ∀ x ∈ S,
      #(bucket S M (x % (M : ℤ))) - 1 = #{y ∈ S | x ≠ y ∧ (M : ℤ) ∣ x - y} := by
    intro x hx
    rw [← card_erase_of_mem (show x ∈ bucket S M (x % (M : ℤ)) from mem_filter.mpr ⟨hx, rfl⟩)]
    congr 1
    ext y
    simp only [bucket, mem_filter, mem_erase, natCast_dvd_sub_iff_emod_eq, ne_comm (a := x),
      eq_comm (a := x % _)]
    tauto
  have hpairs : {p ∈ S.offDiag | (M : ℤ) ∣ p.1 - p.2} =
      {p ∈ S ×ˢ S | p.1 ≠ p.2 ∧ (M : ℤ) ∣ p.1 - p.2} := by
    ext p
    simp only [mem_filter, mem_offDiag, mem_product, and_assoc]
  rw [sum_congr rfl hfiber, coll, hpairs, card_filter, sum_product]
  simp only [card_filter]

/-- `Lam U` is at least 1. -/
private theorem Lam_pos (U : ℕ) : 1 ≤ Lam U := Nat.succ_pos _

/-- A nonzero integer of absolute value at most `2U` is divisible by at most `Lam U` primes,
because their product divides it. -/
private theorem card_prime_divisors_le {Q : Finset ℕ} (hP : ∀ p ∈ Q, p.Prime) {U : ℕ} {d : ℤ}
    (hd : d ≠ 0) (hb : |d| ≤ 2 * (U : ℤ)) : #{p ∈ Q | ((p : ℕ) : ℤ) ∣ d} ≤ Lam U := by
  set T := {p ∈ Q | ((p : ℕ) : ℤ) ∣ d}
  have hprime : ∀ p ∈ T, p.Prime := fun p hp => hP p (mem_filter.mp hp).1
  have hsub : T ⊆ d.natAbs.primeFactors := fun p hp => Nat.mem_primeFactors.mpr
    ⟨hprime p hp, Int.natCast_dvd.mp (mem_filter.mp hp).2, Int.natAbs_ne_zero.mpr hd⟩
  have hpow : 2 ^ #T ≤ 2 * U :=
    calc 2 ^ #T ≤ ∏ p ∈ T, p := pow_card_le_prod _ _ _ fun p hp => (hprime p hp).two_le
      _ ≤ d.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hd)
          ((prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd _))
      _ ≤ 2 * U := by have := abs_le.mp hb; omega
  exact (Nat.le_log_of_pow_le (by norm_num) hpow).trans (Nat.le_succ _)

/-- Double counting.  Summed over the candidates `q ∈ Q`, the pairs that collide modulo `M₀ q`
number at most `Lam U` times those that collide modulo `M₀`: such a pair collides modulo `M₀`, and
`q` divides its difference.  Coprimality of `q` and `M₀` is not used, so the two primes of a modulus
are allowed to coincide. -/
theorem sum_coll_mul_le {Q : Finset ℕ} (hP : ∀ p ∈ Q, p.Prime) {U : ℕ} {S : Finset ℤ}
    (hS : Bdd U S) (M₀ : ℕ) : ∑ q ∈ Q, coll S (M₀ * q) ≤ Lam U * coll S M₀ := by
  set C := {xy ∈ S.offDiag | (M₀ : ℤ) ∣ xy.1 - xy.2}
  calc ∑ q ∈ Q, coll S (M₀ * q)
      ≤ ∑ q ∈ Q, #{xy ∈ C | (q : ℤ) ∣ xy.1 - xy.2} := by
        refine sum_le_sum fun q _ => card_le_card fun xy h => ?_
        obtain ⟨hxy, hd⟩ := mem_filter.mp h
        rw [Nat.cast_mul] at hd
        exact mem_filter.mpr
          ⟨mem_filter.mpr ⟨hxy, dvd_of_mul_right_dvd hd⟩, dvd_of_mul_left_dvd hd⟩
    _ = ∑ xy ∈ C, #{q ∈ Q | ((q : ℕ) : ℤ) ∣ xy.1 - xy.2} :=
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
    _ ≤ ∑ _xy ∈ C, Lam U := by
        refine sum_le_sum fun xy h => ?_
        obtain ⟨hx, hy, hne⟩ := mem_offDiag.mp (mem_filter.mp h).1
        exact card_prime_divisors_le hP (sub_ne_zero.mpr hne)
          ((abs_sub _ _).trans (by linarith [hS _ hx, hS _ hy]))
    _ = Lam U * coll S M₀ := by rw [sum_const, smul_eq_mul, mul_comm, coll]

/-! ## The two searches succeed -/

section searches

variable {Q : Finset ℕ} {U : ℕ} {S₁ S₂ S₃ : Finset ℤ}

/-- On a nonempty set, `pick` returns a member. -/
private theorem pick_mem {T : Finset ℕ} (h : T.Nonempty) : pick T ∈ T := by
  rw [pick, dif_pos h]
  exact T.min'_mem h

/-- Some candidate `q` is good for the three sets at once: in each of them at most the fraction
`3Λ/|Q|` of the pairs that collide modulo `M₀` still collide modulo `M₀ q`. -/
private theorem exists_prime_coll_le (hQ : Q.Nonempty) (hP : ∀ p ∈ Q, p.Prime) (h₁ : Bdd U S₁)
    (h₂ : Bdd U S₂) (h₃ : Bdd U S₃) (M₀ : ℕ) :
    ∃ q ∈ Q, coll S₁ (M₀ * q) * #Q ≤ 3 * Lam U * coll S₁ M₀ ∧
      coll S₂ (M₀ * q) * #Q ≤ 3 * Lam U * coll S₂ M₀ ∧
      coll S₃ (M₀ * q) * #Q ≤ 3 * Lam U * coll S₃ M₀ := by
  obtain ⟨q, hq, hgood⟩ :=
    Finset.exists_forall_mul_card_le_mul_sum hQ 3 fun i q => coll (![S₁, S₂, S₃] i) (M₀ * q)
  have havg : ∀ {S : Finset ℤ}, Bdd U S →
      3 * ∑ q' ∈ Q, coll S (M₀ * q') ≤ 3 * Lam U * coll S M₀ := fun hS => by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (sum_coll_mul_le hP hS M₀)
  exact ⟨q, hq, (hgood 0).trans (havg h₁), (hgood 1).trans (havg h₂), (hgood 2).trans (havg h₃)⟩

/-- The first search succeeds: `firstP` lies in `Q` and passes its three tests. -/
theorem firstP_spec (hQ : Q.Nonempty) (hP : ∀ p ∈ Q, p.Prime) (h₁ : Bdd U S₁) (h₂ : Bdd U S₂)
    (h₃ : Bdd U S₃) :
    firstP Q (Lam U) S₁ S₂ S₃ ∈ {p ∈ Q | coll S₁ p * #Q ≤ 3 * Lam U * #S₁ ^ 2 ∧
      coll S₂ p * #Q ≤ 3 * Lam U * #S₂ ^ 2 ∧ coll S₃ p * #Q ≤ 3 * Lam U * #S₃ ^ 2} := by
  obtain ⟨p, hp, c₁, c₂, c₃⟩ := exists_prime_coll_le hQ hP h₁ h₂ h₃ 1
  rw [one_mul] at c₁ c₂ c₃
  have hall : ∀ S : Finset ℤ, 3 * Lam U * coll S 1 ≤ 3 * Lam U * #S ^ 2 :=
    fun S => Nat.mul_le_mul_left _ (coll_le_sq S 1)
  exact pick_mem
    ⟨p, mem_filter.mpr ⟨hp, c₁.trans (hall S₁), c₂.trans (hall S₂), c₃.trans (hall S₃)⟩⟩

/-- The second search succeeds, for any first factor `p`. -/
theorem secondP_spec (hQ : Q.Nonempty) (hP : ∀ p ∈ Q, p.Prime) (h₁ : Bdd U S₁) (h₂ : Bdd U S₂)
    (h₃ : Bdd U S₃) (p : ℕ) :
    secondP Q (Lam U) S₁ S₂ S₃ p ∈ {q ∈ Q | coll S₁ (p * q) * #Q ≤ 3 * Lam U * coll S₁ p ∧
      coll S₂ (p * q) * #Q ≤ 3 * Lam U * coll S₂ p ∧
      coll S₃ (p * q) * #Q ≤ 3 * Lam U * coll S₃ p} := by
  obtain ⟨q, hq, hc⟩ := exists_prime_coll_le hQ hP h₁ h₂ h₃ p
  exact pick_mem ⟨q, mem_filter.mpr ⟨hq, hc⟩⟩

/-- Both searches succeed, and the modulus leaves at most `9Λ²|S|²/|Q|²` colliding pairs in each of
the three sets.  (A search that fails returns 1, which is not in `Q`.) -/
theorem modulus_spec (hQ : Q.Nonempty) (hP : ∀ p ∈ Q, p.Prime) (h₁ : Bdd U S₁) (h₂ : Bdd U S₂)
    (h₃ : Bdd U S₃) :
    firstP Q (Lam U) S₁ S₂ S₃ ∈ Q ∧ secondP Q (Lam U) S₁ S₂ S₃ (firstP Q (Lam U) S₁ S₂ S₃) ∈ Q ∧
    ∀ S ∈ [S₁, S₂, S₃], coll S (modulus Q (Lam U) S₁ S₂ S₃) * #Q ^ 2 ≤ 9 * Lam U ^ 2 * #S ^ 2 := by
  obtain ⟨hp, p₁, p₂, p₃⟩ := mem_filter.mp (firstP_spec hQ hP h₁ h₂ h₃)
  obtain ⟨hq, q₁, q₂, q₃⟩ :=
    mem_filter.mp (secondP_spec hQ hP h₁ h₂ h₃ (firstP Q (Lam U) S₁ S₂ S₃))
  -- the two tests multiply: `c` counts collisions modulo `pq`, `c'` modulo `p`, and `s = |S|`
  have hmul : ∀ {c c' s : ℕ}, c' * #Q ≤ 3 * Lam U * s ^ 2 → c * #Q ≤ 3 * Lam U * c' →
      c * #Q ^ 2 ≤ 9 * Lam U ^ 2 * s ^ 2 := fun {c c' s} hfirst hsecond =>
    calc c * #Q ^ 2 = c * #Q * #Q := by ring
      _ ≤ 3 * Lam U * c' * #Q := Nat.mul_le_mul_right _ hsecond
      _ = 3 * Lam U * (c' * #Q) := by ring
      _ ≤ 3 * Lam U * (3 * Lam U * s ^ 2) := Nat.mul_le_mul_left _ hfirst
      _ = 9 * Lam U ^ 2 * s ^ 2 := by ring
  refine ⟨hp, hq, fun S hS => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
  rcases hS with rfl | rfl | rfl
  · exact hmul p₁ q₁
  · exact hmul p₂ q₂
  · exact hmul p₃ q₃

/-- The modulus lies between 1 and `m²` when all primes in `Q` are at most `m`. -/
theorem modulus_bounds (hQ : Q.Nonempty) (hP : ∀ p ∈ Q, p.Prime) {m : ℕ} (hm : ∀ p ∈ Q, p ≤ m)
    (h₁ : Bdd U S₁) (h₂ : Bdd U S₂) (h₃ : Bdd U S₃) :
    1 ≤ modulus Q (Lam U) S₁ S₂ S₃ ∧ modulus Q (Lam U) S₁ S₂ S₃ ≤ m ^ 2 := by
  obtain ⟨hp, hq, -⟩ := modulus_spec hQ hP h₁ h₂ h₃
  exact ⟨Nat.mul_pos (hP _ hp).pos (hP _ hq).pos, sq m ▸ Nat.mul_le_mul (hm _ hp) (hm _ hq)⟩

/-- The hypothesis of `card_heavy_modulus_le` on the number of candidates implies that there is
one. -/
theorem nonempty_of_le_card_sq {n : ℕ} (hbig : 18 * Lam U ^ 2 * n ≤ #Q ^ 2) (hn : 1 ≤ n) :
    Q.Nonempty := by
  have hpos : 0 < 18 * Lam U ^ 2 * n := by have := Lam_pos U; positivity
  exact card_pos.mp ((pow_pos_iff two_ne_zero).mp (hpos.trans_le hbig))

/-- With at least `√(18n) Λ` primes to choose from, each of the three sets `S` has at most
`|S|²/(2n)` heavy elements.  This is why the sizes of the sets fall doubly exponentially along the
recursion. -/
theorem card_heavy_modulus_le (hP : ∀ p ∈ Q, p.Prime) {n : ℕ}
    (hbig : 18 * Lam U ^ 2 * n ≤ #Q ^ 2) (hn : 1 ≤ n) (h₁ : Bdd U S₁) (h₂ : Bdd U S₂)
    (h₃ : Bdd U S₃) :
    ∀ S ∈ [S₁, S₂, S₃], 2 * n * #(heavy S (modulus Q (Lam U) S₁ S₂ S₃)) ≤ #S ^ 2 := by
  intro S hS
  obtain ⟨-, -, hcoll⟩ := modulus_spec (nonempty_of_le_card_sq hbig hn) hP h₁ h₂ h₃
  set M := modulus Q (Lam U) S₁ S₂ S₃
  have hΛ : 0 < 9 * Lam U ^ 2 := by have := Lam_pos U; positivity
  refine Nat.le_of_mul_le_mul_left ?_ hΛ
  calc 9 * Lam U ^ 2 * (2 * n * #(heavy S M))
      ≤ 9 * Lam U ^ 2 * (2 * n * coll S M) := by gcongr; exact card_heavy_le_coll S M
    _ = coll S M * (18 * Lam U ^ 2 * n) := by ring
    _ ≤ coll S M * #Q ^ 2 := Nat.mul_le_mul_left _ hbig
    _ ≤ 9 * Lam U ^ 2 * #S ^ 2 := hcoll S hS

end searches

/-! ## Enough primes -/

/-- There are at least `wPar n U` primes up to `mPar n U`. -/
theorem wPar_le_card_primesLE (n U : ℕ) : wPar n U ≤ #(Nat.primesLE (mPar n U)) :=
  Nat.le_card_primesLE_mul_log _

/-- The primes up to `mPar n U` are enough for `card_heavy_modulus_le`. -/
theorem le_card_primesLE_mPar_sq (n U : ℕ) : 18 * Lam U ^ 2 * n ≤ #(Nat.primesLE (mPar n U)) ^ 2 :=
  calc 18 * Lam U ^ 2 * n ≤ 25 * Lam U ^ 2 * ((Nat.sqrt n + 1) * (Nat.sqrt n + 1)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (by norm_num)) (Nat.lt_succ_sqrt n).le
    _ = wPar n U ^ 2 := by unfold wPar; ring
    _ ≤ #(Nat.primesLE (mPar n U)) ^ 2 := Nat.pow_le_pow_left (wPar_le_card_primesLE n U) 2

end ChanHe

end ThreeSumApsp

end
end

section

/-!
# Theorem 21(a), the reduction of Chan and He: one node, and the recursion for three sets

This file proves that the reduction for three sets, `reduction n U`, is correct and makes
polylogarithmically many instances.  It follows the proof of [CH20, Theorem 5.1], one of the
reductions behind Theorem 21(a).  A node of the recursion tree consists of three sets and a
modulus `M`.

* One node.  The elements that are alone in their residue class modulo `M` are called light.  The
  first two arrays hold each light element of the first two sets at the index of its remainder.  The
  third array holds `-c`, for each light element `c` of the third set, at the remainder of `-c` and
  once more `M` cells further on.  All other cells hold padding.  Padding is too large to take part
  in a solution, and `a + b + c = 0` makes the remainders of `a` and `b` add up to that of `-c`, or
  to that plus `M`.  So the Convolution-3SUM instance of the node has a solution iff the light
  elements of the three sets have a 3SUM solution (`node_correct`).
* The recursion.  A 3SUM solution consists of three light elements, or one of its elements is heavy
  (`hasSol_split`).  The three children of a node replace one set each by its heavy elements.
* The depth.  A set that has been replaced `j` times has at most `n / d_j` elements, where `d₀ = 1`
  and `d_{j+1} = 2 d_j²` (`Replaced.heavy`).  Since `d_j > n` for `j = height n` (`lt_dSeq_height`),
  it is then empty (`Replaced.eq_empty`), so no node lies below the `fuel n` levels of the tree that
  are built.  This gives `nodes_correct`, by induction on the number of levels, and
  `reduction_correct`, whose hypotheses on the three sets are collected in `Admissible`.
* The size.  A ternary tree with `fuel n` levels has at most `3 ^ fuel n ≤ (2⌊log₂ n⌋ + 2)⁵` nodes
  (`length_reduction_le`).  The entries of the arrays are bounded in `abs_arrXY_le` and
  `abs_arrZ_le`, and the count for the searches of one node in `scan_node_le`.
-/

@[expose] public section

namespace ThreeSumApsp

namespace ChanHe

open Finset

/-! ## Light elements and the cells of the arrays -/

section cells

variable {S : Finset ℤ} {M U : ℕ}

/-- The elements of `S` that are alone in their residue class modulo `M`.  They play the role of
the good elements of [CH20]. -/
def light (S : Finset ℤ) (M : ℕ) : Finset ℤ := S \ heavy S M

/-- An element is light iff it collides with no other element. -/
private theorem mem_light {x : ℤ} : x ∈ light S M ↔ x ∈ S ∧ ∀ y ∈ S, y ≠ x → ¬ (M : ℤ) ∣ x - y := by
  simp only [light, heavy, mem_sdiff, mem_filter, not_and, not_exists]
  exact and_congr_right fun h => ⟨fun g => g h, fun g _ => g⟩

/-- Light elements are elements. -/
theorem light_subset (S : Finset ℤ) (M : ℕ) : light S M ⊆ S := sdiff_subset

/-- Heavy elements are elements. -/
theorem heavy_subset (S : Finset ℤ) (M : ℕ) : heavy S M ⊆ S := filter_subset _ _

/-- A subset of a bounded set is bounded. -/
theorem Bdd.mono {S T : Finset ℤ} (h : Bdd U S) (hT : T ⊆ S) : Bdd U T := fun x hx => h x (hT hx)

/-- The bucket of a light element contains nothing else. -/
private theorem bucket_of_light {x : ℤ} (hx : x ∈ light S M) : bucket S M (x % (M : ℤ)) = {x} := by
  obtain ⟨hxS, halone⟩ := mem_light.mp hx
  refine eq_singleton_iff_unique_mem.mpr ⟨mem_filter.mpr ⟨hxS, rfl⟩, fun y hy => ?_⟩
  obtain ⟨hyS, hmod⟩ := mem_filter.mp hy
  by_contra hne
  exact halone y hyS hne ((natCast_dvd_sub_iff_emod_eq M x y).mpr hmod.symm)

/-- A light element sits in the cell of its remainder. -/
private theorem arr_of_light {x : ℤ} (hx : x ∈ light S M) (pd : ℤ) {i : ℕ}
    (hi : (i : ℤ) = x % (M : ℤ)) : arr S M pd i = x := by
  rw [arr, hi, bucket_of_light hx, card_singleton, if_pos rfl, sum_singleton]

/-- A cell of the array holds a light element or padding. -/
private theorem arr_mem_light_or_eq (S : Finset ℤ) (M : ℕ) (pd : ℤ) (i : ℕ) :
    arr S M pd i ∈ light S M ∨ arr S M pd i = pd := by
  unfold arr
  split_ifs with h
  · left
    obtain ⟨x, hx⟩ := card_eq_one.mp h
    have hmem : ∀ y, y ∈ bucket S M i ↔ y = x := fun y => by rw [hx, mem_singleton]
    obtain ⟨hxS, hxi⟩ := mem_filter.mp ((hmem x).mpr rfl)
    rw [hx, sum_singleton]
    refine mem_light.mpr ⟨hxS, fun y hy hne hd => hne ((hmem y).mp (mem_filter.mpr ⟨hy, ?_⟩))⟩
    rw [← hxi]
    exact ((natCast_dvd_sub_iff_emod_eq M x y).mp hd).symm
  · exact .inr rfl

/-- Negation preserves lightness. -/
private theorem neg_mem_light_neg (S : Finset ℤ) (M : ℕ) (c : ℤ) :
    -c ∈ light (S.image fun c => -c) M ↔ c ∈ light S M := by
  simp only [mem_light, mem_image, neg_inj, exists_eq_right, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, ne_eq, ← neg_sub', dvd_neg]

/-- A cell of the first or second array holds a light element or `pad U`. -/
private theorem arrXY_cases (M : ℕ) (h : Bdd U S) (i : ℕ) :
    (arrXY S M U i ∈ light S M ∧ |arrXY S M U i| ≤ U) ∨ arrXY S M U i = pad U :=
  (arr_mem_light_or_eq S M (pad U) i).imp_left fun hx => ⟨hx, h _ (light_subset S M hx)⟩

/-- A cell of the third array holds `-c` for a light element `c`, or `-pad U`. -/
private theorem arrZ_cases (M : ℕ) (h : Bdd U S) (k : ℕ) :
    (∃ c ∈ light S M, |c| ≤ U ∧ arrZ S M U k = -c) ∨ arrZ S M U k = -pad U := by
  unfold arrZ
  split_ifs with hk
  · refine (arr_mem_light_or_eq (S.image fun c => -c) M (-pad U) (k % M)).imp_left fun hx => ?_
    rw [← neg_neg (arr _ _ _ _), neg_mem_light_neg] at hx
    exact ⟨_, hx, h _ (light_subset S M hx), (neg_neg _).symm⟩
  · exact .inr rfl

/-- For a light element `c`, the third array holds `-c` in the two cells below `2M` whose index is
congruent to `-c`. -/
private theorem arrZ_of_light {c : ℤ} (hc : c ∈ light S M) (U : ℕ) {k : ℕ} (hk : k < 2 * M)
    (hkc : ((k % M : ℕ) : ℤ) = -c % (M : ℤ)) : arrZ S M U k = -c := by
  rw [arrZ, if_pos hk]
  exact arr_of_light ((neg_mem_light_neg S M c).mpr hc) _ hkc

/-- The padding value has absolute value `2U + 1`. -/
private theorem abs_pad (U : ℕ) : |pad U| = 2 * (U : ℤ) + 1 :=
  abs_of_nonneg (by unfold pad; positivity)

/-- The entries of the array made from the first or the second set of a node have absolute value at
most `2U + 1`. -/
theorem abs_arrXY_le (M : ℕ) (h : Bdd U S) (i : ℕ) : |arrXY S M U i| ≤ 2 * (U : ℤ) + 1 := by
  rcases arrXY_cases M h i with ⟨-, hb⟩ | he
  · exact hb.trans (by omega)
  · rw [he, abs_pad]

/-- The entries of the third array of a node have absolute value at most `2U + 1`. -/
theorem abs_arrZ_le (M : ℕ) (h : Bdd U S) (k : ℕ) : |arrZ S M U k| ≤ 2 * (U : ℤ) + 1 := by
  rcases arrZ_cases M h k with ⟨c, -, hb, he⟩ | he
  · rw [he, abs_neg]
    exact hb.trans (by omega)
  · rw [he, abs_neg, abs_pad]

end cells

/-! ## One node -/

/-- **Correctness of one node.**  Its Convolution-3SUM instance, read at any length `N ≥ 2M`, has a
solution iff the light elements of the three sets have a 3SUM solution. -/
theorem node_correct {U M N : ℕ} (hM : 1 ≤ M) (hN : 2 * M ≤ N) {S₁ S₂ S₃ : Finset ℤ}
    (h₁ : Bdd U S₁) (h₂ : Bdd U S₂) (h₃ : Bdd U S₃) :
    ConvSol N (arrXY S₁ M U) (arrXY S₂ M U) (arrZ S₃ M U) ↔
      HasSol (light S₁ M) (light S₂ M) (light S₃ M) := by
  constructor
  · rintro ⟨i, j, -, heq⟩
    rcases arrXY_cases M h₁ i with ⟨ha, ha'⟩ | ha <;>
      rcases arrXY_cases M h₂ j with ⟨hb, hb'⟩ | hb <;>
      rcases arrZ_cases M h₃ (i + j) with ⟨c, hc, hc', hz⟩ | hz
    · exact ⟨_, ha, _, hb, c, hc, by rw [heq, hz]; ring⟩
    -- in all other cases a cell holds `±(2U + 1)`, which the other two cells cannot balance
    all_goals
      simp only [pad, abs_le] at *
      omega
  · rintro ⟨a, ha, b, hb, c, hc, hsum⟩
    have hM0 : (M : ℤ) ≠ 0 := by omega
    obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg a hM0)
    obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg b hM0)
    have hiM := Int.emod_lt_of_pos a (by omega : (0 : ℤ) < M)
    have hjM := Int.emod_lt_of_pos b (by omega : (0 : ℤ) < M)
    have hij : (((i + j) % M : ℕ) : ℤ) = -c % (M : ℤ) := by
      push_cast
      rw [← hi, ← hj, ← Int.add_emod]
      congr 1
      omega
    refine ⟨i, j, by omega, ?_⟩
    rw [arrXY, arr_of_light ha _ hi.symm, arrXY, arr_of_light hb _ hj.symm,
      arrZ_of_light hc U (by omega) hij]
    omega

/-! ## The sizes of the sets along the recursion -/

/-- The sequence `d₀ = 1`, `d_{j+1} = 2 d_j²` of [CH20], in closed form. -/
def dSeq (j : ℕ) : ℕ := 2 ^ (2 ^ j - 1)

/-- The recurrence `d_{j+1} = 2 d_j²`. -/
private theorem dSeq_succ (j : ℕ) : dSeq (j + 1) = 2 * dSeq j ^ 2 := by
  have hexp : 2 ^ (j + 1) - 1 = 1 + (2 ^ j - 1) * 2 := by
    have := Nat.one_le_two_pow (n := j)
    rw [pow_succ]
    omega
  rw [dSeq, dSeq, hexp, pow_add, pow_mul, pow_one]

/-- The sequence `dSeq` is nondecreasing. -/
private theorem dSeq_mono {i j : ℕ} (h : i ≤ j) : dSeq i ≤ dSeq j :=
  Nat.pow_le_pow_right (by norm_num) (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) h) 1)

/-- `d_h > n` at `h = height n`. -/
private theorem lt_dSeq_height (n : ℕ) : n < dSeq (height n) := by
  have hclog : Nat.log 2 n + 2 ≤ 2 ^ height n := Nat.le_pow_clog (by norm_num) _
  calc n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    _ ≤ dSeq (height n) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- `height n` is at least 1, so the subtraction in `fuel` does not truncate. -/
theorem height_pos (n : ℕ) : 1 ≤ height n :=
  Nat.clog_pos (b := 2) (n := Nat.log 2 n + 2) (by norm_num) (by omega)

/-- `2^(height n) ≤ 2⌊log₂ n⌋ + 2`. -/
private theorem two_pow_height_le (n : ℕ) : 2 ^ height n ≤ 2 * Nat.log 2 n + 2 := by
  have hlt : 2 ^ (height n - 1) < Nat.log 2 n + 2 :=
    Nat.pow_pred_clog_lt_self (b := 2) (x := Nat.log 2 n + 2) (by norm_num) (by omega)
  rw [← Nat.sub_add_cancel (height_pos n), pow_succ]
  omega

/-- What is known about a set `T` that has been replaced `j` times by its heavy elements: its
elements have absolute value at most `U`, and there are at most `n / d_j` of them. -/
structure Replaced (n U j : ℕ) (T : Finset ℤ) : Prop where
  /-- The elements have absolute value at most `U`. -/
  bdd : Bdd U T
  /-- There are at most `n / d_j` elements. -/
  card : #T * dSeq j ≤ n

namespace Replaced

variable {n U j : ℕ} {T : Finset ℤ}

/-- At the root no set has been replaced. -/
theorem zero (hb : Bdd U T) (hc : #T ≤ n) : Replaced n U 0 T :=
  ⟨hb, by rwa [dSeq, pow_zero, Nat.sub_self, pow_zero, mul_one]⟩

/-- One more replacement: if at most `|T|²/(2n)` elements of `T` are heavy, then these are at most
`n / d_{j+1}`. -/
theorem heavy (h : Replaced n U j T) (hn : 1 ≤ n) {M : ℕ}
    (hM : 2 * n * #(ChanHe.heavy T M) ≤ #T ^ 2) : Replaced n U (j + 1) (ChanHe.heavy T M) := by
  refine ⟨h.bdd.mono (heavy_subset T M), Nat.le_of_mul_le_mul_left ?_ hn⟩
  calc n * (#(ChanHe.heavy T M) * dSeq (j + 1))
      = 2 * n * #(ChanHe.heavy T M) * dSeq j ^ 2 := by rw [dSeq_succ]; ring
    _ ≤ #T ^ 2 * dSeq j ^ 2 := Nat.mul_le_mul_right _ hM
    _ = #T * dSeq j * (#T * dSeq j) := by ring
    _ ≤ n * n := Nat.mul_le_mul h.card h.card

/-- After `height n` replacements a set is empty. -/
theorem eq_empty (h : Replaced n U j T) (hj : height n ≤ j) : T = ∅ := by
  by_contra hne
  have hcard : 1 ≤ #T := card_pos.mpr (nonempty_iff_ne_empty.mpr hne)
  -- `n < d_{height n} ≤ d_j ≤ |T| d_j ≤ n`
  have := lt_dSeq_height n
  have := dSeq_mono hj
  have := Nat.mul_le_mul_right (dSeq j) hcard
  have := h.card
  omega

end Replaced

/-- After `3 (height n) - 2` replacements in all, one of the three sets is empty. -/
private theorem exists_eq_empty {n U j₁ j₂ j₃ : ℕ} {T₁ T₂ T₃ : Finset ℤ} (r₁ : Replaced n U j₁ T₁)
    (r₂ : Replaced n U j₂ T₂) (r₃ : Replaced n U j₃ T₃) (hj : 3 * height n - 2 ≤ j₁ + j₂ + j₃) :
    T₁ = ∅ ∨ T₂ = ∅ ∨ T₃ = ∅ := by
  have := height_pos n
  rcases (by omega : height n ≤ j₁ ∨ height n ≤ j₂ ∨ height n ≤ j₃) with h | h | h
  · exact .inl (r₁.eq_empty h)
  · exact .inr (.inl (r₂.eq_empty h))
  · exact .inr (.inr (r₃.eq_empty h))

/-! ## The recursion tree -/

/-- A solution stays a solution when the sets grow. -/
theorem HasSol.mono {S₁ S₂ S₃ T₁ T₂ T₃ : Finset ℤ} (h : HasSol S₁ S₂ S₃) (h₁ : S₁ ⊆ T₁)
    (h₂ : S₂ ⊆ T₂) (h₃ : S₃ ⊆ T₃) : HasSol T₁ T₂ T₃ :=
  let ⟨a, ha, b, hb, c, hc, hs⟩ := h
  ⟨a, h₁ ha, b, h₂ hb, c, h₃ hc, hs⟩

/-- If one of the three sets is empty there is no solution. -/
private theorem not_hasSol_of_empty {S₁ S₂ S₃ : Finset ℤ} (h : S₁ = ∅ ∨ S₂ = ∅ ∨ S₃ = ∅) :
    ¬ HasSol S₁ S₂ S₃ := by
  rintro ⟨a, ha, b, hb, c, hc, -⟩
  rcases h with rfl | rfl | rfl <;> simp_all

/-- A solution consists of three light elements, or it contains a heavy one.  The brackets are those
of the list of the children in `nodes`. -/
theorem hasSol_split (S₁ S₂ S₃ : Finset ℤ) (M : ℕ) :
    HasSol S₁ S₂ S₃ ↔ HasSol (light S₁ M) (light S₂ M) (light S₃ M) ∨
      (HasSol (heavy S₁ M) S₂ S₃ ∨ HasSol S₁ (heavy S₂ M) S₃) ∨ HasSol S₁ S₂ (heavy S₃ M) := by
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, hs⟩
    by_contra hno
    simp only [not_or] at hno
    obtain ⟨hlight, ⟨hheavy₁, hheavy₂⟩, hheavy₃⟩ := hno
    exact hlight ⟨a, mem_sdiff.mpr ⟨ha, fun h => hheavy₁ ⟨a, h, b, hb, c, hc, hs⟩⟩,
      b, mem_sdiff.mpr ⟨hb, fun h => hheavy₂ ⟨a, ha, b, h, c, hc, hs⟩⟩,
      c, mem_sdiff.mpr ⟨hc, fun h => hheavy₃ ⟨a, ha, b, hb, c, h, hs⟩⟩, hs⟩
  · rintro (h | (h | h) | h)
    · exact h.mono (light_subset _ _) (light_subset _ _) (light_subset _ _)
    · exact h.mono (heavy_subset _ _) Subset.rfl Subset.rfl
    · exact h.mono Subset.rfl (heavy_subset _ _) Subset.rfl
    · exact h.mono Subset.rfl Subset.rfl (heavy_subset _ _)

/-- The first `f` levels of the tree have at most `(3^f - 1)/2` nodes. -/
theorem length_nodes_le (Q : Finset ℕ) (Λ f : ℕ) (S₁ S₂ S₃ : Finset ℤ) :
    2 * (nodes Q Λ f S₁ S₂ S₃).length + 1 ≤ 3 ^ f := by
  induction f generalizing S₁ S₂ S₃ with
  | zero => simp [nodes]
  | succ f ih =>
    unfold nodes
    split_ifs with h
    · exact Nat.one_le_pow _ _ (by norm_num)
    · simp only [List.length_cons, List.length_append]
      have := ih (heavy S₁ (modulus Q Λ S₁ S₂ S₃)) S₂ S₃
      have := ih S₁ (heavy S₂ (modulus Q Λ S₁ S₂ S₃)) S₃
      have := ih S₁ S₂ (heavy S₃ (modulus Q Λ S₁ S₂ S₃))
      rw [pow_succ]
      omega

/-- The sets of a node are subsets of the sets at the root. -/
theorem nodes_subset (Q : Finset ℕ) (Λ f : ℕ) (S₁ S₂ S₃ : Finset ℤ) :
    ∀ ν ∈ nodes Q Λ f S₁ S₂ S₃, ν.S₁ ⊆ S₁ ∧ ν.S₂ ⊆ S₂ ∧ ν.S₃ ⊆ S₃ := by
  induction f generalizing S₁ S₂ S₃ with
  | zero => simp [nodes]
  | succ f ih =>
    intro ν hν
    unfold nodes at hν
    split_ifs at hν with he
    · simp at hν
    · simp only [List.mem_cons, List.mem_append] at hν
      rcases hν with rfl | (hν | hν) | hν
      · exact ⟨Subset.rfl, Subset.rfl, Subset.rfl⟩
      · obtain ⟨s₁, s₂, s₃⟩ := ih _ _ _ ν hν
        exact ⟨s₁.trans (heavy_subset _ _), s₂, s₃⟩
      · obtain ⟨s₁, s₂, s₃⟩ := ih _ _ _ ν hν
        exact ⟨s₁, s₂.trans (heavy_subset _ _), s₃⟩
      · obtain ⟨s₁, s₂, s₃⟩ := ih _ _ _ ν hν
        exact ⟨s₁, s₂, s₃.trans (heavy_subset _ _)⟩

/-- The hypotheses on the set `Q` of candidates for the two searches: primes, all at most `m`, and
enough of them for `card_heavy_modulus_le`. -/
structure Candidates (n U m : ℕ) (Q : Finset ℕ) : Prop where
  /-- The candidates are primes. -/
  prime : ∀ p ∈ Q, p.Prime
  /-- The candidates are at most `m`. -/
  le : ∀ p ∈ Q, p ≤ m
  /-- There are at least `√(18n) Λ` candidates. -/
  card : 18 * Lam U ^ 2 * n ≤ #Q ^ 2

/-- The primes up to `mPar n U`, among which `reduction n U` searches, meet the hypotheses. -/
private theorem candidates_primesLE (n U : ℕ) :
    Candidates n U (mPar n U) (Nat.primesLE (mPar n U)) :=
  ⟨fun _ => Nat.prime_of_mem_primesLE, fun _ => Nat.le_of_mem_primesLE,
    le_card_primesLE_mPar_sq n U⟩

/-- The induction behind `reduction_correct`.  If the `i`-th set has been replaced `j_i` times, then
`f` levels of the tree are enough as soon as `f + j₁ + j₂ + j₃ ≥ 3 (height n) - 2`. -/
theorem nodes_correct {n U N m : ℕ} (hn : 1 ≤ n) {Q : Finset ℕ} (hQ : Candidates n U m Q)
    (hN : 2 * m ^ 2 ≤ N) (f : ℕ) {T₁ T₂ T₃ : Finset ℤ} {j₁ j₂ j₃ : ℕ} (r₁ : Replaced n U j₁ T₁)
    (r₂ : Replaced n U j₂ T₂) (r₃ : Replaced n U j₃ T₃)
    (hf : 3 * height n - 2 ≤ f + j₁ + j₂ + j₃) :
    HasSol T₁ T₂ T₃ ↔ ∃ ν ∈ nodes Q (Lam U) f T₁ T₂ T₃, ν.Conv U N := by
  induction f generalizing T₁ T₂ T₃ j₁ j₂ j₃ with
  | zero => simp [nodes, not_hasSol_of_empty (exists_eq_empty r₁ r₂ r₃ (by omega))]
  | succ f ih =>
    unfold nodes
    split_ifs with he
    · simp [not_hasSol_of_empty he]
    obtain ⟨hM1, hMm⟩ := modulus_bounds (nonempty_of_le_card_sq hQ.card hn) hQ.prime hQ.le
      r₁.bdd r₂.bdd r₃.bdd
    have hheavy := card_heavy_modulus_le hQ.prime hQ.card hn r₁.bdd r₂.bdd r₃.bdd
    generalize modulus Q (Lam U) T₁ T₂ T₃ = M at hM1 hMm hheavy ⊢
    -- the node itself treats the light elements, and its three children the heavy ones
    have hnode := node_correct (N := N) hM1 (by omega) r₁.bdd r₂.bdd r₃.bdd
    have hchild₁ := ih (r₁.heavy hn (hheavy T₁ (by simp))) r₂ r₃ (by omega)
    have hchild₂ := ih r₁ (r₂.heavy hn (hheavy T₂ (by simp))) r₃ (by omega)
    have hchild₃ := ih r₁ r₂ (r₃.heavy hn (hheavy T₃ (by simp))) (by omega)
    rw [hasSol_split T₁ T₂ T₃ M, ← hnode, hchild₁, hchild₂, hchild₃]
    simp only [List.mem_cons, List.mem_append, or_and_right, exists_or, exists_eq_left]
    -- `Node.Conv` of the new node is by definition the instance of `node_correct`
    rfl

/-! ## The reduction for three sets -/

/-- The hypotheses on an input of `reduction n U`: each of the three sets has at most `n` elements,
all of absolute value at most `U`. -/
structure Admissible (n U : ℕ) (S₁ S₂ S₃ : Finset ℤ) : Prop where
  /-- The first set has at most `n` elements. -/
  card₁ : #S₁ ≤ n
  /-- The second set has at most `n` elements. -/
  card₂ : #S₂ ≤ n
  /-- The third set has at most `n` elements. -/
  card₃ : #S₃ ≤ n
  /-- The elements of the first set have absolute value at most `U`. -/
  bdd₁ : Bdd U S₁
  /-- The elements of the second set have absolute value at most `U`. -/
  bdd₂ : Bdd U S₂
  /-- The elements of the third set have absolute value at most `U`. -/
  bdd₃ : Bdd U S₃

/-- The sets of a node satisfy the hypotheses that the sets at the root satisfy. -/
theorem Admissible.of_mem {n U : ℕ} {S₁ S₂ S₃ : Finset ℤ} (h : Admissible n U S₁ S₂ S₃) {ν : Node}
    (hν : ν ∈ reduction n U S₁ S₂ S₃) : Admissible n U ν.S₁ ν.S₂ ν.S₃ :=
  let ⟨s₁, s₂, s₃⟩ := nodes_subset _ _ _ _ _ _ ν hν
  ⟨(card_le_card s₁).trans h.card₁, (card_le_card s₂).trans h.card₂,
    (card_le_card s₃).trans h.card₃, h.bdd₁.mono s₁, h.bdd₂.mono s₂, h.bdd₃.mono s₃⟩

/-- **Correctness of the reduction for three sets.**  Let the three sets have at most `n ≥ 1`
elements each, all of absolute value at most `U`, and let `N ≥ 2 * mPar n U ^ 2`.  Then 3SUM has a
solution iff the Convolution-3SUM instance of some node has one at length `N`. -/
theorem reduction_correct {n U N : ℕ} (hn : 1 ≤ n) (hN : 2 * mPar n U ^ 2 ≤ N)
    {S₁ S₂ S₃ : Finset ℤ} (h : Admissible n U S₁ S₂ S₃) :
    HasSol S₁ S₂ S₃ ↔ ∃ ν ∈ reduction n U S₁ S₂ S₃, ν.Conv U N :=
  nodes_correct hn (candidates_primesLE n U) hN (fuel n) (.zero h.bdd₁ h.card₁)
    (.zero h.bdd₂ h.card₂) (.zero h.bdd₃ h.card₃) le_rfl

/-- A ternary tree with `fuel n` levels has polylogarithmically many nodes. -/
theorem three_pow_fuel_le (n : ℕ) : 3 ^ fuel n ≤ (2 * Nat.log 2 n + 2) ^ 5 :=
  calc 3 ^ fuel n ≤ 3 ^ (3 * height n) := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
    _ = 27 ^ height n := by rw [pow_mul]; norm_num
    _ ≤ 32 ^ height n := Nat.pow_le_pow_left (by norm_num) _
    _ = (2 ^ height n) ^ 5 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    _ ≤ (2 * Nat.log 2 n + 2) ^ 5 := Nat.pow_le_pow_left (two_pow_height_le n) 5

/-- **The reduction makes at most `(2⌊log₂ n⌋ + 2)⁵` nodes**, and each node is one instance. -/
theorem length_reduction_le (n U : ℕ) (S₁ S₂ S₃ : Finset ℤ) :
    (reduction n U S₁ S₂ S₃).length ≤ (2 * Nat.log 2 n + 2) ^ 5 := by
  have := length_nodes_le (Nat.primesLE (mPar n U)) (Lam U) (fuel n) S₁ S₂ S₃
  have := three_pow_fuel_le n
  unfold reduction
  omega

/-- The two searches of a node go through at most `m = mPar n U` primes each, and its three sets
have at most `3n` elements in all.  This bounds a number of pairs (candidate prime, element), not a
running time. -/
theorem scan_node_le {n U : ℕ} {ν : Node} (h : Admissible n U ν.S₁ ν.S₂ ν.S₃) :
    2 * #(Nat.primesLE (mPar n U)) * (#ν.S₁ + #ν.S₂ + #ν.S₃) ≤ 2 * mPar n U * (3 * n) := by
  have := h.card₁
  have := h.card₂
  have := h.card₃
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.card_primesLE_le _)) (by omega)

end ChanHe

end ThreeSumApsp

end
end

section

/-!
# Theorem 21(a), the reduction of Chan and He: from n numbers to one-array Convolution-3SUM

We read the 3SUM of the paper as: three of `n` numbers, at different positions, sum to 0.  Its
Convolution-3SUM has one array (Section 1.2).  The proof of [CH20, Theorem 5.1] is
about three sets and three arrays.  This file passes from the one to the other by elementary
devices, which are not from that proof, and shows that the whole reduction, `instances`, is correct.

* Three distinct values.  The label of a number `x` in `[-U, U]` is `x + U`.  The labels of two
  distinct numbers differ in a binary digit, so splitting the set of values by two binary digits of
  the labels, in all possible ways, separates any three distinct values into three sets
  (`distinct_iff_split`).
* A repeated value.  A solution that repeats a value is `a, a, -2a` or `0, 0, 0`
  (`threeSum_iff_distinct_or_degenerate`), and two further three-set inputs detect these
  (`degenerate_iff`).
* Three arrays in one.  `oneArray` interleaves the three arrays and adds multiples of a large number
  `G`, which cancel only in equations `X i + Y j = Z (i + j)` (`oneArray_correct`).
* The whole reduction.  `IsInput` lists the three-set inputs.  There is a solution iff one of them
  has one (`threeSum_iff_exists_input`), each of them meets the hypotheses of `reduction_correct`
  (`IsInput.admissible`), and the nodes of the reduction are the nodes of their trees
  (`mem_allNodes_iff`).  With `reduction_correct` this gives `instances_correct`.  The number of
  instances, their entries and the count for the searches are bounded in `length_instances_le`,
  `abs_instances_le` and `scanPairs_le`.
-/

@[expose] public section

namespace ThreeSumApsp

namespace ChanHe

open Finset

/-! ## One set instead of three: three distinct values -/

section distinct

variable {U : ℕ} {S : Finset ℤ}

/-- On `[-U, U]` the label of `x` is `x + U`. -/
private theorem lab_cast {x : ℤ} (hx : |x| ≤ (U : ℤ)) : ((lab U x : ℕ) : ℤ) = x + U :=
  Int.toNat_of_nonneg (by have := (abs_le.mp hx).1; omega)

/-- The label of an element of `[-U, U]` has at most `Lam U` binary digits. -/
private theorem lab_lt {x : ℤ} (hx : |x| ≤ (U : ℤ)) : lab U x < 2 ^ Lam U := by
  have := lab_cast hx
  have := (abs_le.mp hx).2
  exact (by omega : lab U x ≤ 2 * U).trans_lt (Nat.lt_pow_succ_log_self (by norm_num) _)

/-- The labels of two different elements of `[-U, U]` differ in one of their `Lam U` lowest binary
digits. -/
private theorem exists_testBit_lab_ne {x y : ℤ} (hx : |x| ≤ (U : ℤ)) (hy : |y| ≤ (U : ℤ))
    (hne : x ≠ y) : ∃ β < Lam U, (lab U x).testBit β ≠ (lab U y).testBit β := by
  have hlab : lab U x ≠ lab U y := fun h => hne (by have := lab_cast hx; have := lab_cast hy; omega)
  obtain ⟨β, hβ⟩ := Nat.exists_testBit_ne_of_ne hlab
  -- from digit `Lam U` on, all digits of both labels are 0
  refine ⟨β, lt_of_not_ge fun hΛ => hβ ?_, hβ⟩
  have hpow := Nat.pow_le_pow_right (n := 2) (by norm_num) hΛ
  rw [Nat.testBit_eq_false_of_lt ((lab_lt hx).trans_le hpow),
    Nat.testBit_eq_false_of_lt ((lab_lt hy).trans_le hpow)]

/-- Let `x + y + z = 0` in `S`.  If the label of `x` differs from those of `y` and `z` in digit `β`,
and `y ≠ z`, then one of the three-set inputs obtained by splitting `S` has a solution. -/
private theorem exists_split_of_testBit (h : Bdd U S) {x y z : ℤ} (hx : x ∈ S) (hy : y ∈ S)
    (hz : z ∈ S) {β : ℕ} (hβ : β < Lam U) (hxy : (lab U y).testBit β = !(lab U x).testBit β)
    (hxz : (lab U z).testBit β = !(lab U x).testBit β) (hyz : y ≠ z) (hs : x + y + z = 0) :
    ∃ β < Lam U, ∃ β' < Lam U, ∃ v : Bool,
      HasSol (splitA U β v S) (splitB U β β' v false S) (splitB U β β' v true S) := by
  obtain ⟨β', hβ', hne⟩ := exists_testBit_lab_ne (h y hy) (h z hz) hyz
  refine ⟨β, hβ, β', hβ', (lab U x).testBit β, x, mem_filter.mpr ⟨hx, rfl⟩, ?_⟩
  cases hyβ' : (lab U y).testBit β'
  · exact ⟨y, mem_filter.mpr ⟨hy, hxy, hyβ'⟩,
      z, mem_filter.mpr ⟨hz, hxz, by simpa [hyβ'] using hne.symm⟩, hs⟩
  · exact ⟨z, mem_filter.mpr ⟨hz, hxz, by simpa [hyβ'] using hne.symm⟩,
      y, mem_filter.mpr ⟨hy, hxy, hyβ'⟩, by omega⟩

/-- A set has three distinct elements with sum 0 iff one of the `2 (Lam U)²` three-set inputs,
obtained by splitting it by two binary digits, has a solution.  This step is not from [CH20]. -/
theorem distinct_iff_split (h : Bdd U S) :
    (∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ a + b + c = 0) ↔
      ∃ β < Lam U, ∃ β' < Lam U, ∃ v : Bool,
        HasSol (splitA U β v S) (splitB U β β' v false S) (splitB U β β' v true S) := by
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, hab, hbc, hac, hs⟩
    obtain ⟨β, hβ, hbit⟩ := exists_testBit_lab_ne (h a ha) (h b hb) hab
    -- in digit `β` the third element agrees with `b` or with `a`
    by_cases hcb : (lab U c).testBit β = (lab U b).testBit β
    · exact exists_split_of_testBit h ha hb hc hβ (Bool.eq_not_of_ne hbit.symm)
        (hcb.trans (Bool.eq_not_of_ne hbit.symm)) hbc hs
    · exact exists_split_of_testBit h hb ha hc hβ (Bool.eq_not_of_ne hbit)
        (Bool.eq_not_of_ne hcb) hac (by omega)
  · rintro ⟨β, -, β', -, v, a, ha, b, hb, c, hc, hs⟩
    obtain ⟨haS, haβ⟩ := mem_filter.mp ha
    obtain ⟨hbS, hbβ, hbβ'⟩ := mem_filter.mp hb
    obtain ⟨hcS, hcβ, hcβ'⟩ := mem_filter.mp hc
    refine ⟨a, haS, b, hbS, c, hcS, ?_, ?_, ?_, hs⟩
    · rintro rfl
      simp [haβ] at hbβ
    · rintro rfl
      simp [hbβ'] at hcβ'
    · rintro rfl
      simp [haβ] at hcβ

end distinct

/-! ## Positions instead of values: solutions that repeat a value -/

section positions

variable {n : ℕ} {x : Fin n → ℤ}

/-- There is a solution that repeats a value: `a, a, -2a` with `a ≠ 0`, or `0, 0, 0`, at different
positions. -/
def Degenerate (x : Fin n → ℤ) : Prop :=
  (∃ a : ℤ, a ≠ 0 ∧ 2 ≤ #{i : Fin n | x i = a} ∧ ∃ k, x k = -2 * a) ∨ 3 ≤ #{i : Fin n | x i = 0}

/-- A solution at three different positions, two of which hold the same value, repeats a value. -/
private theorem degenerate_of_eq {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (he : x i = x j) (hs : x i + x j + x k = 0) : Degenerate x := by
  by_cases h0 : x i = 0
  · exact .inr (two_lt_card.mpr ⟨i, by simpa using h0, j, by simpa using he ▸ h0,
      k, by simp only [mem_filter, mem_univ, true_and]; omega, hij, hik, hjk⟩)
  · exact .inl ⟨x i, h0, one_lt_card.mpr ⟨i, by simp, j, by simp [he], hij⟩, k, by omega⟩

/-- Three different positions with sum 0: either the three values are distinct, or the solution
repeats a value. -/
theorem threeSum_iff_distinct_or_degenerate (x : Fin n → ℤ) :
    ThreeSum x ↔
      (∃ a ∈ univ.image x, ∃ b ∈ univ.image x, ∃ c ∈ univ.image x,
        a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ a + b + c = 0) ∨ Degenerate x := by
  constructor
  · rintro ⟨i, j, k, hij, hjk, hik, hs⟩
    by_cases hxij : x i = x j
    · exact .inr (degenerate_of_eq hij hik hjk hxij hs)
    by_cases hxjk : x j = x k
    · exact .inr (degenerate_of_eq hjk hij.symm hik.symm hxjk (by omega))
    by_cases hxik : x i = x k
    · exact .inr (degenerate_of_eq hik hij hjk.symm hxik (by omega))
    · exact .inl ⟨x i, by simp, x j, by simp, x k, by simp, hxij, hxjk, hxik, hs⟩
  · rintro (⟨a, ha, b, hb, c, hc, hab, hbc, hac, hs⟩ | ⟨a, ha0, h2, k, hk⟩ | h3)
    · obtain ⟨i, -, rfl⟩ := mem_image.mp ha
      obtain ⟨j, -, rfl⟩ := mem_image.mp hb
      obtain ⟨k, -, rfl⟩ := mem_image.mp hc
      exact ⟨i, j, k, fun e => hab (e ▸ rfl), fun e => hbc (e ▸ rfl), fun e => hac (e ▸ rfl), hs⟩
    · obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp h2
      simp only [mem_filter, mem_univ, true_and] at hi hj
      have hne : ∀ t : Fin n, x t = a → t ≠ k := by
        rintro t ht rfl
        omega
      exact ⟨i, j, k, hij, hne j hj, hne i hi, by omega⟩
    · obtain ⟨i, hi, j, hj, k, hk, hij, hik, hjk⟩ := two_lt_card.mp h3
      simp only [mem_filter, mem_univ, true_and] at hi hj hk
      exact ⟨i, j, k, hij, hjk, hik, by omega⟩

/-- There is a solution that repeats a value iff one of two three-set inputs has a solution.  The
first input leaves the search for `-2a` to the reduction.  The second already contains the answer
for `0, 0, 0`; see `zeroSet`. -/
theorem degenerate_iff (x : Fin n → ℤ) :
    Degenerate x ↔ HasSol (twiceSet x) {0} (univ.image x) ∨ HasSol (zeroSet x) {0} {0} := by
  refine or_congr ⟨?_, ?_⟩ ⟨fun h3 => ?_, ?_⟩
  · rintro ⟨a, ha0, h2, k, hk⟩
    obtain ⟨i, hi, -⟩ := one_lt_card.mp h2
    have ha : a ∈ univ.image x := mem_image.mpr ⟨i, mem_univ i, (mem_filter.mp hi).2⟩
    exact ⟨2 * a, mem_image.mpr ⟨a, mem_filter.mpr ⟨ha, ha0, h2⟩, rfl⟩, 0, mem_singleton_self 0,
      x k, mem_image_of_mem x (mem_univ k), by omega⟩
  · rintro ⟨_, ha', b, hb, _, hc, hs⟩
    obtain ⟨a, ha, rfl⟩ := mem_image.mp ha'
    obtain ⟨-, ha0, h2⟩ := mem_filter.mp ha
    obtain ⟨k, -, rfl⟩ := mem_image.mp hc
    rw [mem_singleton.mp hb] at hs
    exact ⟨a, ha0, h2, k, by omega⟩
  · rw [zeroSet, if_pos h3]
    exact ⟨0, mem_singleton_self 0, 0, mem_singleton_self 0, 0, mem_singleton_self 0, rfl⟩
  · rintro ⟨a, ha, -⟩
    by_contra h3
    rw [zeroSet, if_neg h3] at ha
    exact notMem_empty a ha

end positions

/-! ## Three arrays in one -/

section oneArray

variable {N W : ℕ} {X Y Z : ℕ → ℤ}

/-- The definition of `oneArray` with `G` written out. -/
private theorem oneArray_val (W : ℕ) (X Y Z : ℕ → ℤ) (u : ℕ) :
    oneArray W X Y Z u = if u % 4 = 1 then X (u / 4) + (3 * W + 1)
      else if u % 4 = 2 then Y (u / 4) + 3 * (3 * W + 1)
      else if u % 4 = 3 then Z (u / 4) + 4 * (3 * W + 1) else 10 * (3 * W + 1) := rfl

/-- A solution `(i, j)` of the three arrays gives the solution `(4i + 1, 4j + 2)` of the one
array. -/
private theorem oneArray_sol (W : ℕ) {i j : ℕ} (h : X i + Y j = Z (i + j)) :
    oneArray W X Y Z (4 * i + 1) + oneArray W X Y Z (4 * j + 2) =
      oneArray W X Y Z (4 * i + 1 + (4 * j + 2)) := by
  simp only [oneArray_val, show (4 * i + 1) % 4 = 1 by omega, show (4 * j + 2) % 4 = 2 by omega,
    show (4 * i + 1 + (4 * j + 2)) % 4 = 3 by omega, ↓reduceIte, Nat.reduceEqDiff]
  rw [show (4 * i + 1) / 4 = i by omega, show (4 * j + 2) / 4 = j by omega,
    show (4 * i + 1 + (4 * j + 2)) / 4 = i + j by omega]
  omega

/-- A solution of the one array is a solution of the three arrays: the multiples of `G = 3W + 1`
cancel only if the two indices have the remainders 1 and 2 modulo 4. -/
private theorem convSol_of_oneArray (hX : ∀ i < N, |X i| ≤ (W : ℤ)) (hY : ∀ i < N, |Y i| ≤ (W : ℤ))
    (hZ : ∀ i < N, |Z i| ≤ (W : ℤ)) {u v : ℕ} (huv : u + v < 4 * N)
    (h : oneArray W X Y Z u + oneArray W X Y Z v = oneArray W X Y Z (u + v)) :
    ConvSol N X Y Z := by
  have hW : ∀ i < N, (-(W : ℤ) ≤ X i ∧ X i ≤ W) ∧ (-(W : ℤ) ≤ Y i ∧ Y i ≤ W) ∧
      (-(W : ℤ) ≤ Z i ∧ Z i ≤ W) :=
    fun i hi => ⟨abs_le.mp (hX i hi), abs_le.mp (hY i hi), abs_le.mp (hZ i hi)⟩
  have hWu := hW (u / 4) (by omega)
  have hWv := hW (v / 4) (by omega)
  have hWuv := hW ((u + v) / 4) (by omega)
  simp only [oneArray_val] at h
  by_cases h12 : u % 4 = 1 ∧ v % 4 = 2
  · refine ⟨u / 4, v / 4, by omega, ?_⟩
    rw [show u / 4 + v / 4 = (u + v) / 4 by omega]
    simp only [h12.1, h12.2, show (u + v) % 4 = 3 by omega, ↓reduceIte, Nat.reduceEqDiff] at h
    omega
  by_cases h21 : u % 4 = 2 ∧ v % 4 = 1
  · refine ⟨v / 4, u / 4, by omega, ?_⟩
    rw [show v / 4 + u / 4 = (u + v) / 4 by omega]
    simp only [h21.1, h21.2, show (u + v) % 4 = 3 by omega, ↓reduceIte, Nat.reduceEqDiff] at h
    omega
  · split_ifs at h <;> omega

/-- **Three arrays to one**, of four times the length.  Here `W` bounds the entries of the three
arrays below `N`.  This step is not from [CH20]. -/
theorem oneArray_correct (hX : ∀ i < N, |X i| ≤ (W : ℤ)) (hY : ∀ i < N, |Y i| ≤ (W : ℤ))
    (hZ : ∀ i < N, |Z i| ≤ (W : ℤ)) : ConvSol N X Y Z ↔ ConvOne (4 * N) (oneArray W X Y Z) :=
  ⟨fun ⟨i, j, _, h⟩ => ⟨4 * i + 1, 4 * j + 2, by omega, oneArray_sol W h⟩,
    fun ⟨_, _, huv, h⟩ => convSol_of_oneArray hX hY hZ huv h⟩

/-- The entries of the one array have absolute value at most `30W + 10`. -/
theorem abs_oneArray_le (hX : ∀ i < N, |X i| ≤ (W : ℤ)) (hY : ∀ i < N, |Y i| ≤ (W : ℤ))
    (hZ : ∀ i < N, |Z i| ≤ (W : ℤ)) {u : ℕ} (hu : u < 4 * N) :
    |oneArray W X Y Z u| ≤ 30 * (W : ℤ) + 10 := by
  have := abs_le.mp (hX (u / 4) (by omega))
  have := abs_le.mp (hY (u / 4) (by omega))
  have := abs_le.mp (hZ (u / 4) (by omega))
  rw [oneArray_val, abs_le]
  split_ifs <;> constructor <;> omega

end oneArray

/-! ## The one-array instance of a node -/

section node

variable {n U : ℕ} {ν : Node}

/-- The entries of the three arrays of a node are bounded by the number `2U + 1` with which its
one-array instance is built. -/
private theorem Node.abs_arr_le (b₁ : Bdd U ν.S₁) (b₂ : Bdd U ν.S₂) (b₃ : Bdd U ν.S₃) :
    (∀ i, |arrXY ν.S₁ ν.M U i| ≤ ((2 * U + 1 : ℕ) : ℤ)) ∧
      (∀ i, |arrXY ν.S₂ ν.M U i| ≤ ((2 * U + 1 : ℕ) : ℤ)) ∧
      ∀ i, |arrZ ν.S₃ ν.M U i| ≤ ((2 * U + 1 : ℕ) : ℤ) := by
  push_cast
  exact ⟨abs_arrXY_le ν.M b₁, abs_arrXY_le ν.M b₂, abs_arrZ_le ν.M b₃⟩

/-- The three-array instance of a node and its one-array instance have the same answer. -/
theorem Node.conv_iff_convOne (b₁ : Bdd U ν.S₁) (b₂ : Bdd U ν.S₂) (b₃ : Bdd U ν.S₃) (N : ℕ) :
    ν.Conv U N ↔ ConvOne (4 * N) (ν.oneArray U) :=
  let ⟨hX, hY, hZ⟩ := Node.abs_arr_le b₁ b₂ b₃
  oneArray_correct (fun i _ => hX i) (fun i _ => hY i) (fun i _ => hZ i)

/-- The entries of the one-array instance of a node have absolute value at most `60U + 40`. -/
theorem Node.abs_oneArray_le (b₁ : Bdd U ν.S₁) (b₂ : Bdd U ν.S₂) (b₃ : Bdd U ν.S₃) (u : ℕ) :
    |ν.oneArray U u| ≤ 60 * (U : ℤ) + 40 := by
  obtain ⟨hX, hY, hZ⟩ := Node.abs_arr_le b₁ b₂ b₃
  refine (ChanHe.abs_oneArray_le (N := u + 1) (fun i _ => hX i) (fun i _ => hY i)
    (fun i _ => hZ i) (by omega)).trans_eq ?_
  push_cast
  ring

/-- `reduction_correct` with one-array instances, read at length `8 * mPar n U ^ 2`. -/
theorem reduction_correct_oneArray (hn : 1 ≤ n) {T₁ T₂ T₃ : Finset ℤ}
    (h : Admissible n U T₁ T₂ T₃) :
    HasSol T₁ T₂ T₃ ↔
      ∃ ν ∈ reduction n U T₁ T₂ T₃, ConvOne (8 * mPar n U ^ 2) (ν.oneArray U) := by
  rw [reduction_correct hn le_rfl h, show 8 * mPar n U ^ 2 = 4 * (2 * mPar n U ^ 2) by ring]
  refine exists_congr fun ν => and_congr_right fun hν => ?_
  have hν' := h.of_mem hν
  exact Node.conv_iff_convOne hν'.bdd₁ hν'.bdd₂ hν'.bdd₃ _

end node

/-! ## The three-set inputs of the whole reduction -/

section inputs

variable {n U : ℕ} {x : Fin n → ℤ}

/-- The values of `x` are bounded by `2U`. -/
private theorem bdd_image (hx : ∀ i, |x i| ≤ (U : ℤ)) : Bdd (2 * U) (univ.image x) := by
  intro a ha
  obtain ⟨i, -, rfl⟩ := mem_image.mp ha
  exact (hx i).trans (by omega)

/-- The elements of `twiceSet x` are bounded by `2U`. -/
theorem bdd_twiceSet (hx : ∀ i, |x i| ≤ (U : ℤ)) : Bdd (2 * U) (twiceSet x) := by
  intro a' ha'
  obtain ⟨a, ha, rfl⟩ := mem_image.mp ha'
  obtain ⟨i, -, rfl⟩ := mem_image.mp (mem_filter.mp ha).1
  rw [abs_mul, abs_two, Nat.cast_mul, Nat.cast_two]
  exact mul_le_mul_of_nonneg_left (hx i) (by norm_num)

/-- The set `{0}` is bounded by anything. -/
theorem bdd_zero (U : ℕ) : Bdd U {0} := by
  intro a ha
  rw [mem_singleton.mp ha, abs_zero]
  exact Nat.cast_nonneg U

/-- The set `zeroSet x` is bounded by anything. -/
theorem bdd_zeroSet (U : ℕ) (x : Fin n → ℤ) : Bdd U (zeroSet x) := by
  unfold zeroSet
  split_ifs
  · exact bdd_zero U
  · exact fun a ha => absurd ha (notMem_empty a)

/-- `n` numbers have at most `n` values. -/
theorem card_image_univ_le (x : Fin n → ℤ) : #(univ.image x) ≤ n :=
  card_image_le.trans_eq (card_fin n)

/-- `twiceSet x` has at most `n` elements. -/
private theorem card_twiceSet_le (x : Fin n → ℤ) : #(twiceSet x) ≤ n :=
  card_image_le.trans ((card_filter_le _ _).trans (card_image_univ_le x))

/-- `zeroSet x` has at most one element. -/
private theorem card_zeroSet_le (x : Fin n → ℤ) : #(zeroSet x) ≤ 1 := by
  unfold zeroSet
  split_ifs <;> simp

/-- The three-set inputs on which the whole reduction runs `reduction n (2 * U)`. -/
inductive IsInput (U : ℕ) (x : Fin n → ℤ) : Finset ℤ → Finset ℤ → Finset ℤ → Prop
  /-- The set of values, split by two binary digits: for the solutions with three distinct
  values. -/
  | split {β β' : ℕ} (hβ : β < Lam (2 * U)) (hβ' : β' < Lam (2 * U)) (v : Bool) :
    IsInput U x (splitA (2 * U) β v (univ.image x)) (splitB (2 * U) β β' v false (univ.image x))
      (splitB (2 * U) β β' v true (univ.image x))
  /-- For the solutions `a, a, -2a`. -/
  | twice : IsInput U x (twiceSet x) {0} (univ.image x)
  /-- For the solution `0, 0, 0`. -/
  | zero : IsInput U x (zeroSet x) {0} {0}

/-- A property holds for one of the three-set inputs iff it holds for one of the splittings or for
one of the two further inputs. -/
private theorem exists_isInput_iff (P : Finset ℤ → Finset ℤ → Finset ℤ → Prop) :
    (∃ T₁ T₂ T₃, IsInput U x T₁ T₂ T₃ ∧ P T₁ T₂ T₃) ↔
      (∃ β < Lam (2 * U), ∃ β' < Lam (2 * U), ∃ v : Bool,
        P (splitA (2 * U) β v (univ.image x)) (splitB (2 * U) β β' v false (univ.image x))
          (splitB (2 * U) β β' v true (univ.image x))) ∨
      P (twiceSet x) {0} (univ.image x) ∨ P (zeroSet x) {0} {0} := by
  constructor
  · rintro ⟨_, _, _, ⟨hβ, hβ', v⟩ | _ | _, h⟩
    · exact .inl ⟨_, hβ, _, hβ', v, h⟩
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  · rintro (⟨β, hβ, β', hβ', v, h⟩ | h | h)
    · exact ⟨_, _, _, .split hβ hβ' v, h⟩
    · exact ⟨_, _, _, .twice, h⟩
    · exact ⟨_, _, _, .zero, h⟩

/-- Three entries of `x` at different positions sum to 0 iff one of the three-set inputs has a
solution. -/
theorem threeSum_iff_exists_input (hx : ∀ i, |x i| ≤ (U : ℤ)) :
    ThreeSum x ↔ ∃ T₁ T₂ T₃, IsInput U x T₁ T₂ T₃ ∧ HasSol T₁ T₂ T₃ := by
  rw [threeSum_iff_distinct_or_degenerate, distinct_iff_split (bdd_image hx), degenerate_iff,
    exists_isInput_iff]

/-- The nodes of the whole reduction are the nodes of the trees of the three-set inputs. -/
theorem mem_allNodes_iff {ν : Node} :
    ν ∈ allNodes n U x ↔ ∃ T₁ T₂ T₃, IsInput U x T₁ T₂ T₃ ∧ ν ∈ reduction n (2 * U) T₁ T₂ T₃ := by
  rw [exists_isInput_iff fun T₁ T₂ T₃ => ν ∈ reduction n (2 * U) T₁ T₂ T₃]
  simp [allNodes]

/-- Each three-set input has at most `n` elements in each set, of absolute value at most `2U`. -/
theorem IsInput.admissible (hn : 1 ≤ n) (hx : ∀ i, |x i| ≤ (U : ℤ)) {T₁ T₂ T₃ : Finset ℤ}
    (h : IsInput U x T₁ T₂ T₃) : Admissible n (2 * U) T₁ T₂ T₃ := by
  have hb := bdd_image hx
  have hc := card_image_univ_le x
  have hc0 : #({0} : Finset ℤ) ≤ n := hn
  cases h with
  | split hβ hβ' v =>
    exact ⟨(card_filter_le _ _).trans hc, (card_filter_le _ _).trans hc,
      (card_filter_le _ _).trans hc, hb.mono (filter_subset _ _), hb.mono (filter_subset _ _),
      hb.mono (filter_subset _ _)⟩
  | twice => exact ⟨card_twiceSet_le x, hc0, hc, bdd_twiceSet hx, bdd_zero _, hb⟩
  | zero => exact ⟨(card_zeroSet_le x).trans hn, hc0, hc0, bdd_zeroSet _ x, bdd_zero _, bdd_zero _⟩

/-- Each node of the whole reduction has at most `n` elements in each set, of absolute value at
most `2U`. -/
private theorem admissible_of_mem_allNodes (hn : 1 ≤ n) (hx : ∀ i, |x i| ≤ (U : ℤ)) {ν : Node}
    (hν : ν ∈ allNodes n U x) : Admissible n (2 * U) ν.S₁ ν.S₂ ν.S₃ :=
  let ⟨_, _, _, hT, hν'⟩ := mem_allNodes_iff.mp hν
  (hT.admissible hn hx).of_mem hν'

end inputs

/-! ## The whole reduction -/

/-- **Correctness of the whole reduction.**  Let `x` consist of `n ≥ 1` integers of absolute value
at most `U`.  Then three entries of `x` at different positions sum to 0 iff one of the instances,
read at length `8 * mPar n (2 * U) ^ 2`, has a solution. -/
theorem instances_correct (n U : ℕ) (hn : 1 ≤ n) (x : Fin n → ℤ) (hx : ∀ i, |x i| ≤ (U : ℤ)) :
    ThreeSum x ↔ ∃ y ∈ instances n U x, ConvOne (8 * mPar n (2 * U) ^ 2) y :=
  calc ThreeSum x
      ↔ ∃ T₁ T₂ T₃, IsInput U x T₁ T₂ T₃ ∧ HasSol T₁ T₂ T₃ := threeSum_iff_exists_input hx
    _ ↔ ∃ T₁ T₂ T₃, IsInput U x T₁ T₂ T₃ ∧ ∃ ν ∈ reduction n (2 * U) T₁ T₂ T₃,
          ConvOne (8 * mPar n (2 * U) ^ 2) (ν.oneArray (2 * U)) :=
        exists₃_congr fun _ _ _ => and_congr_right fun hT =>
          reduction_correct_oneArray hn (hT.admissible hn hx)
    _ ↔ ∃ ν ∈ allNodes n U x, ConvOne (8 * mPar n (2 * U) ^ 2) (ν.oneArray (2 * U)) :=
        ⟨fun ⟨T₁, T₂, T₃, hT, ν, hν, h⟩ => ⟨ν, mem_allNodes_iff.mpr ⟨T₁, T₂, T₃, hT, hν⟩, h⟩,
          fun ⟨ν, hν, h⟩ =>
            let ⟨T₁, T₂, T₃, hT, hν'⟩ := mem_allNodes_iff.mp hν
            ⟨T₁, T₂, T₃, hT, ν, hν', h⟩⟩
    _ ↔ ∃ y ∈ instances n U x, ConvOne (8 * mPar n (2 * U) ^ 2) y := by
        simp only [instances, List.mem_map, exists_exists_and_eq_and]

/-- **Number of instances**: at most `(2 (Lam (2U))² + 2) (2⌊log₂ n⌋ + 2)⁵`. -/
theorem length_instances_le (n U : ℕ) (x : Fin n → ℤ) :
    (instances n U x).length ≤ (2 * Lam (2 * U) ^ 2 + 2) * (2 * Nat.log 2 n + 2) ^ 5 := by
  set B := (2 * Nat.log 2 n + 2) ^ 5
  set Λ := Lam (2 * U)
  calc (instances n U x).length = (allNodes n U x).length := List.length_map _
    _ ≤ Λ * (Λ * (2 * B)) + (B + B) := by
        unfold allNodes
        rw [List.length_append, List.length_append]
        refine Nat.add_le_add ?_ (Nat.add_le_add (length_reduction_le ..) (length_reduction_le ..))
        refine (List.length_flatMap_le _ _ (Λ * (2 * B)) fun β _ => ?_).trans_eq
          (by rw [List.length_range])
        refine (List.length_flatMap_le _ _ (2 * B) fun β' _ => ?_).trans_eq
          (by rw [List.length_range])
        exact List.length_flatMap_le _ _ B fun v _ => length_reduction_le ..
    _ = (2 * Λ ^ 2 + 2) * B := by ring

/-- **Entries of the instances**: they have absolute value at most `120U + 40`. -/
theorem abs_instances_le {n U : ℕ} (hn : 1 ≤ n) {x : Fin n → ℤ} (hx : ∀ i, |x i| ≤ (U : ℤ))
    {y : ℕ → ℤ} (hy : y ∈ instances n U x) (u : ℕ) : |y u| ≤ 120 * (U : ℤ) + 40 := by
  obtain ⟨ν, hν, rfl⟩ := List.mem_map.mp hy
  have hν' := admissible_of_mem_allNodes hn hx hν
  refine (Node.abs_oneArray_le hν'.bdd₁ hν'.bdd₂ hν'.bdd₃ u).trans_eq ?_
  push_cast
  ring

/-- **The searches look at no more than (number of nodes) · 2m · 3n pairs.**  This bounds the count
`scanPairs`, which we define; it is not a running time. -/
theorem scanPairs_le {n U : ℕ} (hn : 1 ≤ n) {x : Fin n → ℤ} (hx : ∀ i, |x i| ≤ (U : ℤ)) :
    scanPairs n U x ≤ (instances n U x).length * (2 * mPar n (2 * U) * (3 * n)) := by
  unfold scanPairs instances
  refine (List.sum_le_card_nsmul _ _ fun t ht => ?_).trans_eq
    (by rw [List.length_map, List.length_map, smul_eq_mul])
  obtain ⟨ν, hν, rfl⟩ := List.mem_map.mp ht
  exact scan_node_le (admissible_of_mem_allNodes hn hx hν)

end ChanHe

end ThreeSumApsp

end
end

section

/-!
# 3SUM from Convolution-3SUM: distinct values, doubles of repeated values, a triple zero

Theorem 21(a), after [CH20, Theorem 5.1].  The three-set inputs of the
reduction for n numbers are made from the set of the values, from the doubles of the values that are
not 0 and occur at least twice (`ChanHe.twiceSet`), and from the set that is {0} if 0 occurs at
least three times and empty if not (`ChanHe.zeroSet`).  Three passes prepare these sets.

* zeroThree passes over the values and their multiplicities and answers whether 0 occurs at least
  three times (`zeroThree_spec`).
* twice passes over the same two lists and writes the doubles of the values that are not 0 and occur
  at least twice (`twice_spec`, with `twiceRound_runs` for one round).
* distinct passes over the sorted input and writes these two lists: the distinct values, and how
  often each occurs (`distinct_spec`, with `distinctRound_runs` for one round).

Each section first says what the pass has written or found after the first i elements, and how one
more element changes it.  The invariant of the loop is this, and the proof of a round compares the
tests of the program with the cases of that step.  The body of each loop is a block: a goal
`s.Runs lim σ R` is a pair, which says that the block s, started in σ, stays within the limits, and
that R holds of the state after it.  A procedure returns what its local 0 holds at the end.
-/

@[expose] public section

open ThreeSumApsp

namespace Light.Sec3.ChanHe

open ThreeSumApsp.Spec

variable {lim : Limits} {P : Program} {d : ℕ}

/-! ## zeroThree -/

/-- The answer of zeroThree for the first i values: 1 if one of them is 0 and occurs at least three
times, and 0 if not. -/
noncomputable def tripleZeroUpTo (D C : List ℤ) (i : ℕ) : ℤ :=
  flag (∃ j < i, D.getD j 0 = 0 ∧ 3 ≤ C.getD j 0)

theorem tripleZeroUpTo_zero (D C : List ℤ) : tripleZeroUpTo D C 0 = 0 := flag_of_not (by simp)

/-- One more value. -/
theorem tripleZeroUpTo_succ (D C : List ℤ) (i : ℕ) :
    tripleZeroUpTo D C (i + 1) =
      if D.getD i 0 = 0 ∧ 2 < C.getD i 0 then 1 else tripleZeroUpTo D C i := by
  split_ifs with h
  · exact flag_of ⟨i, Nat.lt_succ_self i, h⟩
  · exact flag_congr (Nat.exists_lt_succ_right.trans (or_iff_left h))

/-- At the end the answer is the one that the specification asks for. -/
theorem tripleZeroUpTo_length {D C : List ℤ} (hlen : C.length = D.length) :
    tripleZeroUpTo D C D.length = flag (∃ q ∈ D.zip C, q.1 = 0 ∧ 3 ≤ q.2) := by
  refine flag_congr ⟨?_, ?_⟩
  · rintro ⟨j, hj, hp⟩
    rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (hlen ▸ hj)] at hp
    exact ⟨(D[j], C[j]), List.mem_iff_getElem.2 ⟨j, by simp [hlen, hj], by simp⟩, hp⟩
  · rintro ⟨q, hq, hp⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hq
    have hj' : j < D.length := by simp at hj; omega
    refine ⟨j, hj', ?_⟩
    rw [List.getD_eq_getElem _ _ hj', List.getD_eq_getElem _ _ (hlen ▸ hj')]
    simpa using hp

namespace ZeroThree

/-- The locals of zeroThree: the arguments nd, val and mul, the counter, and the answer so far. -/
abbrev Len : ℕ := 0
@[inherit_doc Len] abbrev Val : ℕ := 1
@[inherit_doc Len] abbrev Mul : ℕ := 2
@[inherit_doc Len] abbrev Idx : ℕ := 3
@[inherit_doc Len] abbrev Found : ℕ := 4

end ZeroThree

open ZeroThree in
/-- zeroThree(nd, val, mul): the nd values stand at val and their multiplicities at mul.  Returns 1
if the value 0 occurs at least three times, and 0 if not. -/
def zeroThreeBody : Stmt :=
  .set Idx (k 0) ;;
  .set Found (k 0) ;;
  .while (v Idx <' v Len) (
    .ite (M (v Val +' v Idx) =' k 0)
      (.ite (k 2 <' M (v Mul +' v Idx)) (.set Found (k 1)) .skip)
      .skip ;;
    .set Idx (v Idx +' k 1)) ;;
  .set Len (v Found)

/-- The invariant of the loop of zeroThree before round number i: the answer so far is the answer
for the first i values, and the memory has not changed. -/
def ZeroThreeInv (μ : ℕ → ℤ) (val mul : ℕ) (D C : List ℤ) (i : ℕ) (σ : State) : Prop :=
  σ = ⟨frame [D.length, val, mul, i, tripleZeroUpTo D C i], μ⟩

/-- **zeroThree** meets its specification. -/
theorem zeroThree_spec {p : ℕ} (hP : P[p]? = some zeroThreeBody) : ZeroThreeSpec lim P p := by
  intro d val mul D C μ hlen hD hC hval hmul hw hword
  refine Meets.of_body hP ?_
  unfold tZeroThree zeroThreeBody
  -- Idx := 0 ; Found := 0
  light_set (0 : ℕ)
  light_set 0
  -- while Idx < Len
  refine Ends.next _ (Ends.whileBlock (ZeroThreeInv μ val mul D C) D.length ?start ?round ?done
    (hT := le_rfl)) (by simp; omega)
  case start => simp [ZeroThreeInv, tripleZeroUpTo_zero]
  case round =>
    -- if mem[Val + Idx] = 0 then if 2 < mem[Mul + Idx] then Found := 1 ; Idx := Idx + 1
    rintro i _ hi rfl
    have hstep := tripleZeroUpTo_succ D C i
    rw [← hD.getD hi 0, ← hC.getD (hlen ▸ hi) 0] at hstep
    refine ⟨by light_side, by light_side, ?_⟩
    by_cases h0 : μ (val + i) = 0 <;> by_cases h2 : 2 < μ (mul + i) <;>
      simp [Stmt.Runs, ZeroThreeInv, update_frame_setLocal, hstep, h0, h2, Limits.Addr, abs_le] <;>
      omega
  case done =>
    -- Len := Found
    rintro _ rfl
    exact ⟨by light_side, by light_side, Ends.setTo (tripleZeroUpTo D C D.length)
      ⟨tripleZeroUpTo_length hlen, rfl⟩ (hT := by simp; omega)⟩

/-! ## twice -/

/-- What twice has written after it has seen the first i values. -/
def twicePart (D C : List ℤ) (i : ℕ) : List ℤ :=
  passList (fun q : ℤ × ℤ => decide (q.1 ≠ 0 ∧ 2 ≤ q.2)) (fun q => 2 * q.1) (D.zip C) i

/-- One more value: its double is written if it is not 0 and occurs at least twice. -/
theorem twicePart_succ {D C : List ℤ} (hlen : C.length = D.length) {i : ℕ} (hi : i < D.length) :
    twicePart D C (i + 1) =
      if D.getD i 0 ≠ 0 ∧ 1 < C.getD i 0 then twicePart D C i ++ [2 * D.getD i 0]
      else twicePart D C i := by
  have hi' : i < (D.zip C).length := by simp [hlen, hi]
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (hlen ▸ hi)]
  split_ifs with h
  · exact (passList_succ_of _ hi' (by simpa using ⟨h.1, h.2⟩)).trans (by simp [twicePart])
  · exact passList_succ_of_not _ hi' (by simpa [Int.add_one_le_iff] using h)

/-- At the end all the doubles are written. -/
theorem twicePart_length {D C : List ℤ} (hlen : C.length = D.length) :
    twicePart D C D.length = twiceList D C := by
  have hzip : (D.zip C).length = D.length := by simp [hlen]
  rw [twicePart, ← hzip, passList_length]
  rfl

namespace Twice

/-- The locals of twice: the arguments nd, val, mul and out, the counter, and the number of cells
written. -/
abbrev Len : ℕ := 0
@[inherit_doc Len] abbrev Val : ℕ := 1
@[inherit_doc Len] abbrev Mul : ℕ := 2
@[inherit_doc Len] abbrev Out : ℕ := 3
@[inherit_doc Len] abbrev Idx : ℕ := 4
@[inherit_doc Len] abbrev Written : ℕ := 5

end Twice

open Twice in
/-- One round of twice: the double of the next value is written if the value is not 0 and occurs at
least twice. -/
def twiceRound : Stmt :=
  .iteNe (M (v Val +' v Idx)) (k 0)
    (.ite (k 1 <' M (v Mul +' v Idx))
      (.store (v Out +' v Written) (k 2 *' M (v Val +' v Idx)) ;;
        .set Written (v Written +' k 1))
      .skip)
    .skip ;;
  .set Idx (v Idx +' k 1)

open Twice in
/-- twice(nd, val, mul, out): the nd values stand at val and their multiplicities at mul.  Writes
the doubles of the values that are not 0 and occur at least twice to out, and returns their number.
-/
def twiceBody : Stmt :=
  .set Idx (k 0) ;;
  .set Written (k 0) ;;
  .while (v Idx <' v Len) twiceRound ;;
  .set Len (v Written)

/-- The invariant of the loop of twice before round number i: the doubles for the first i values
stand at out, and no other cell has changed. -/
def TwiceInv (μ : ℕ → ℤ) (val mul out : ℕ) (D C : List ℤ) (i : ℕ) (σ : State) : Prop :=
  ∃ μ' : ℕ → ℤ, σ = ⟨frame [D.length, val, mul, out, i, (twicePart D C i).length], μ'⟩ ∧
    Seg μ' out (twicePart D C i) ∧ SameOutside μ μ' out D.length

/-- One round of twice keeps the invariant. -/
theorem twiceRound_runs {μ : ℕ → ℤ} {val mul out V i : ℕ} {D C : List ℤ}
    (K : Twice.Ctx lim μ val mul out V D C) (hi : i < D.length) {σ : State}
    (hI : TwiceInv μ val mul out D C i σ) :
    twiceRound.Runs lim σ (TwiceInv μ val mul out D C (i + 1)) := by
  obtain ⟨μ', rfl, hseg, hsame⟩ := hI
  -- where the regions lie
  light_facts K
  have hle : (twicePart D C i).length ≤ i := length_passList_le _ _ _ _
  -- what the program reads
  have hreadVal : μ' (val + i) = D.getD i 0 := (hsame _ (by omega)).trans (K.segVal.getD hi 0)
  have hreadMul : μ' (mul + i) = C.getD i 0 :=
    (hsame _ (by omega)).trans (K.segMul.getD (K.len ▸ hi) 0)
  have hfits := abs_le.1 (K.bounded.getElem hi)
  rw [← List.getD_eq_getElem _ 0 hi, ← hreadVal] at hfits
  have hstep := twicePart_succ K.len hi
  rw [← hreadVal, ← hreadMul] at hstep
  by_cases h0 : μ' (val + i) = 0
  · -- the value is 0: Idx := Idx + 1
    rw [if_neg (by simp [h0])] at hstep
    exact ⟨by simp [twiceRound, h0, Limits.Addr, abs_le]; omega, μ',
      by simp [twiceRound, update_frame_setLocal, h0, hstep], hstep ▸ hseg, hsame⟩
  by_cases h1 : 1 < μ' (mul + i)
  · -- mem[Out + Written] := 2 * mem[Val + Idx] ; Written := Written + 1 ; Idx := Idx + 1
    rw [if_pos ⟨h0, h1⟩] at hstep
    exact ⟨by light_side [twiceRound, h0, h1],
      Function.update μ' (out + (twicePart D C i).length) (2 * μ' (val + i)),
      by simp [twiceRound, update_frame_setLocal, h0, h1, hstep], hstep ▸ hseg.snoc _,
      hsame.write (by omega) _⟩
  · -- the value occurs once: Idx := Idx + 1
    rw [if_neg (by simp [h1])] at hstep
    exact ⟨by simp [twiceRound, h0, h1, Limits.Addr, abs_le]; omega, μ',
      by simp [twiceRound, update_frame_setLocal, h0, h1, hstep], hstep ▸ hseg, hsame⟩

/-- **twice** meets its specification. -/
theorem twice_spec {p : ℕ} (hP : P[p]? = some twiceBody) : TwiceSpec lim P p := by
  intro d val mul out V D C μ K
  light_facts K
  refine Meets.of_body hP ?_
  unfold tTwice twiceBody
  -- Idx := 0 ; Written := 0
  light_set (0 : ℕ)
  light_set (0 : ℕ)
  -- while Idx < Len
  refine Ends.next _ (Ends.whileBlock (TwiceInv μ val mul out D C) D.length ?start ?round ?done
    (hT := le_rfl)) (by simp [twiceRound]; omega)
  case start => exact ⟨μ, by simp [twicePart], by simp [twicePart], .refl⟩
  case round =>
    intro i σ hi hI
    obtain ⟨μ', rfl, -⟩ := id hI
    exact ⟨by light_side, by light_side, twiceRound_runs K hi hI⟩
  case done =>
    -- Len := Written
    rintro _ ⟨μ', rfl, hseg, hsame⟩
    rw [twicePart_length K.len] at hseg
    exact ⟨by light_side, by light_side, Ends.setTo ((twiceList D C).length : ℕ)
      ⟨rfl, hseg, hsame⟩ (by simp [twicePart_length K.len]) (by simp [twiceRound]; omega)⟩

/-! ## distinct -/

/-- What distinct has written after it has seen the first i elements of the sorted list L: their
distinct values D stand at val, how often each has occurred stands at mul, and no other cell has
changed. -/
structure DistinctMem (μ μ' : ℕ → ℤ) (val mul : ℕ) (L D : List ℤ) (i : ℕ) : Prop where
  /-- D lists the distinct values among the first i elements. -/
  values : DistSt L D i
  /-- The values stand at val. -/
  segVal : Seg μ' val D
  /-- Their numbers of occurrences so far stand at mul. -/
  segMul : Seg μ' mul (D.map (countTo L i))
  /-- No other cell has changed. -/
  same : SameOutside2 μ μ' val L.length mul L.length

namespace DistinctMem

variable {μ μ' : ℕ → ℤ} {val mul i : ℕ} {L D : List ℤ}

/-- An element that differs from the last value opens a new cell of val and a new cell of mul. -/
theorem opens (h : DistinctMem μ μ' val mul L D i) (hs : L.Pairwise (· ≤ ·)) (hi : i < L.length)
    (hap : Apart val L.length mul L.length)
    (hne : D.length = 0 ∨ L.getD i 0 ≠ D.getD (D.length - 1) 0) :
    DistinctMem μ
      (Function.update (Function.update μ' (val + D.length) (L.getD i 0)) (mul + D.length) 1)
      val mul L (D ++ [L.getD i 0]) (i + 1) := by
  obtain ⟨hvalues, hnew⟩ := h.values.opens hs hi hne
  have hle := h.values.le
  refine ⟨hvalues, (h.segVal.snoc _).update_out (by simp; omega) _, ?_,
    (h.same.write (by omega) _).write (by omega) _⟩
  rw [map_countTo_opens h.values hi hnew]
  simpa using (h.segMul.update_out (b := val + D.length) (by simp; omega) (L.getD i 0)).snoc 1

/-- An element that equals the last value raises the last cell of mul by one. -/
theorem bumps (h : DistinctMem μ μ' val mul L D i) (hi : i < L.length)
    (hap : Apart val L.length mul L.length) (hpos : 0 < D.length)
    (he : L.getD i 0 = D.getD (D.length - 1) 0) :
    DistinctMem μ
      (Function.update μ' (mul + (D.length - 1)) (countTo L i (D.getD (D.length - 1) 0) + 1))
      val mul L D (i + 1) := by
  have hle := h.values.le
  refine ⟨h.values.bumps hi hpos he, h.segVal.update_out (by omega) _, ?_,
    h.same.write (by omega) _⟩
  rw [map_countTo_bumps h.values hi hpos he]
  exact h.segMul.update_in (by simp; omega) _

end DistinctMem

namespace Distinct

/-- The locals of distinct: the arguments n, a, val and mul, the counter, and the number of distinct
values so far. -/
abbrev Len : ℕ := 0
@[inherit_doc Len] abbrev Src : ℕ := 1
@[inherit_doc Len] abbrev Val : ℕ := 2
@[inherit_doc Len] abbrev Mul : ℕ := 3
@[inherit_doc Len] abbrev Idx : ℕ := 4
@[inherit_doc Len] abbrev Values : ℕ := 5

end Distinct

open Distinct in
/-- A new value opens a new cell of val and of mul. -/
def distinctOpen : Stmt :=
  .store (v Val +' v Values) (M (v Src +' v Idx)) ;;
  .store (v Mul +' v Values) (k 1) ;;
  .set Values (v Values +' k 1)

open Distinct in
/-- One round of distinct: the next element opens a cell if there is no value yet or if it differs
from the last value, and raises the last cell of mul if not. -/
def distinctRound : Stmt :=
  .ite (v Values =' k 0) distinctOpen
    (.iteNe (M (v Src +' v Idx)) (M (v Val +' v Values -' k 1)) distinctOpen
      (.store (v Mul +' v Values -' k 1) (M (v Mul +' v Values -' k 1) +' k 1))) ;;
  .set Idx (v Idx +' k 1)

open Distinct in
/-- distinct(n, a, val, mul): a sorted list of n numbers stands at a.  Writes its distinct values to
val and how often each occurs to mul, and returns the number of distinct values. -/
def distinctBody : Stmt :=
  .set Idx (k 0) ;;
  .set Values (k 0) ;;
  .while (v Idx <' v Len) distinctRound ;;
  .set Len (v Values)

/-- The invariant of the loop of distinct before round number i: the memory is as `DistinctMem`
says for the first i elements, and Values holds the number of distinct values among them. -/
def DistinctInv (μ : ℕ → ℤ) (a val mul : ℕ) (L : List ℤ) (i : ℕ) (σ : State) : Prop :=
  ∃ (μ' : ℕ → ℤ) (D : List ℤ), σ = ⟨frame [L.length, a, val, mul, i, D.length], μ'⟩ ∧
    DistinctMem μ μ' val mul L D i

/-- One round of distinct keeps the invariant. -/
theorem distinctRound_runs {μ : ℕ → ℤ} {a val mul i : ℕ} {L : List ℤ}
    (C : Distinct.Ctx lim μ a val mul L) (hi : i < L.length) {σ : State}
    (hI : DistinctInv μ a val mul L i σ) :
    distinctRound.Runs lim σ (DistinctInv μ a val mul L (i + 1)) := by
  obtain ⟨μ', D, rfl, hmem⟩ := hI
  -- where the regions lie
  have hle := hmem.values.le
  light_facts C
  have hread : μ' (a + i) = L.getD i 0 :=
    (hmem.same _ ⟨by omega, by omega⟩).trans (C.seg.getD hi 0)
  have hopen := hmem.opens C.sorted hi C.apart
  rw [← hread] at hopen
  by_cases h0 : D.length = 0
  · -- no value yet: open a cell ; Idx := Idx + 1
    exact ⟨by light_side [distinctRound, distinctOpen, h0], _, _,
      by simp [distinctRound, distinctOpen, update_frame_setLocal, h0], hopen (.inl h0)⟩
  have haddrVal : ((val : ℤ) + D.length - 1).toNat = val + (D.length - 1) := by omega
  have haddrMul : ((mul : ℤ) + D.length - 1).toNat = mul + (D.length - 1) := by omega
  have hlast : μ' (val + (D.length - 1)) = D.getD (D.length - 1) 0 := hmem.segVal.getD (by omega) 0
  by_cases he : μ' (a + i) = μ' (val + (D.length - 1))
  · -- the last value again: mem[Mul + Values - 1] := mem[Mul + Values - 1] + 1 ; Idx := Idx + 1
    have hcount : μ' (mul + (D.length - 1)) = countTo L i (D.getD (D.length - 1) 0) := by
      rw [hmem.segMul (D.length - 1) (by simp; omega), List.getElem_map,
        List.getD_eq_getElem _ _ (by omega)]
    have := countTo_nonneg L i (D.getD (D.length - 1) 0)
    have := countTo_le L i (D.getD (D.length - 1) 0)
    have hbump := hmem.bumps hi C.apart (by omega) (by rw [← hread, he, hlast])
    rw [← hcount] at hbump
    exact ⟨by light_side [distinctRound, h0, he, haddrVal, haddrMul], _, _,
      by simp [distinctRound, update_frame_setLocal, h0, he, haddrVal, haddrMul], hbump⟩
  · -- another value: open a cell ; Idx := Idx + 1
    exact ⟨by light_side [distinctRound, distinctOpen, h0, he, haddrVal],
      _, _, by simp [distinctRound, distinctOpen, update_frame_setLocal, h0, he, haddrVal],
      hopen (.inr (by rwa [← hlast]))⟩

/-- **distinct** meets its specification. -/
theorem distinct_spec {p : ℕ} (hP : P[p]? = some distinctBody) : DistinctSpec lim P p := by
  intro d a val mul L μ C
  light_facts C
  refine Meets.of_body hP ?_
  unfold tDistinct distinctBody
  -- Idx := 0 ; Values := 0
  light_set (0 : ℕ)
  light_set (0 : ℕ)
  -- while Idx < Len
  refine Ends.next _ (Ends.whileBlock (DistinctInv μ a val mul L) L.length ?start ?round ?done
    (hT := le_rfl)) (by simp [distinctRound, distinctOpen]; omega)
  case start => exact ⟨μ, [], rfl, DistSt.zero L, Seg.nil, Seg.nil, .refl⟩
  case round =>
    intro i σ hi hI
    obtain ⟨μ', D, rfl, -⟩ := id hI
    exact ⟨by light_side, by light_side, distinctRound_runs C hi hI⟩
  case done =>
    -- Len := Values
    rintro _ ⟨μ', D, rfl, hmem⟩
    refine ⟨by light_side, by light_side, Ends.setTo (D.length : ℕ)
      ⟨⟨D, rfl, hmem.values.nodup, ?_, hmem.segVal, ?_⟩, hmem.same⟩
      (hT := by simp [distinctRound, distinctOpen]; omega)⟩
    · ext x
      rw [List.mem_toFinset, List.mem_toFinset, hmem.values.mem, List.take_length]
    · have hcount : countTo L L.length = fun x => (L.count x : ℤ) := by
        funext x
        rw [countTo, List.take_length]
      exact hcount ▸ hmem.segMul

end Light.Sec3.ChanHe

end
end

section

/-!
# 3SUM from Convolution-3SUM: the loop over the splittings.  Specifications

round handles one splitting `(β, β', v)`: three selections and one call of the recursive procedure.
row runs through `β'` and `v` for a fixed `β`, and grid runs through `β`.  This file fixes their
specifications.
-/

@[expose] public section

open ThreeSumApsp

namespace Light.Sec3.ChanHe

open ThreeSumApsp.ChanHe Finset

/-- What the routines that run through the splittings are given, besides what the routines below
the recursion tree share: the number `Λ` of binary digits, the number `nd` of the distinct values
`D`, their address `val`, the addresses `bt` of the table of digits, `A` of the cells for the three
sets and `cx` of the block of parameters. -/
structure FrontArgs : Type extends Env where
  (Λ nd val bt A cx : ℕ)
  D : List ℤ

/-- The values of the arguments of grid; row and round get them after their own. -/
@[simp] abbrev FrontArgs.vals (a : FrontArgs) (f : ℕ) : List ℤ :=
  [a.nd, a.val, a.bt, a.Λ, a.A, a.n, f, a.cx, a.fr]

/-- What the memory holds while the splittings are run through: the `nd` distinct values `D` at
`val`, the table of their binary digits at `bt`, the block of parameters at `cx`, the primes, the
count table, and `3n` cells from `A` for the three sets of a splitting.  Everything lies below the
free pointer, and the cells from `A` and the count table meet nothing else. -/
structure FrontMem (μ : ℕ → ℤ) (a : FrontArgs) : Prop where
  lenD : a.D.length = a.nd
  nd_le : a.nd ≤ a.n
  nodup : a.D.Nodup
  bdd : Bdd a.V a.D.toFinset
  segVal : Seg μ a.val a.D
  segBt : Seg μ a.bt (bitTable a.V a.Λ a.D)
  ctx : CtxAt μ a.cx a.V a.m a.Λ a.np a.pr a.cnt
  primes : PrimesAt μ a.pr a.np a.m
  zero : ZeroAt μ a.cnt (a.m * a.m)
  belowVal : a.val + a.nd ≤ a.fr
  belowBt : a.bt + a.nd * a.Λ ≤ a.fr
  belowCx : a.cx + 6 ≤ a.fr
  belowPr : a.pr + a.np ≤ a.fr
  belowCnt : a.cnt + a.m * a.m ≤ a.fr
  belowA : a.A + 3 * a.n ≤ a.fr
  apartVal : Apart a.A (3 * a.n) a.val a.nd
  apartBt : Apart a.A (3 * a.n) a.bt (a.nd * a.Λ)
  apartCx : Apart a.A (3 * a.n) a.cx 6
  apartPr : Apart a.A (3 * a.n) a.pr a.np
  apartCnt : Apart a.A (3 * a.n) a.cnt (a.m * a.m)
  cntVal : Apart a.val a.nd a.cnt (a.m * a.m)
  cntCx : Apart a.cx 6 a.cnt (a.m * a.m)
  cntPr : Apart a.pr a.np a.cnt (a.m * a.m)

/-- Some node of the tree of the splitting `(β, β', v)` of the set `S` gives a yes-instance. -/
def SplitYes (m Λ f V : ℕ) (S : Finset ℤ) (β β' : ℕ) (v : Bool) : Prop :=
  TreeYes m Λ f V (splitA V β v S) (splitB V β β' v false S) (splitB V β β' v true S)

/-- Some node of the tree of the splitting `(β, β', v)` of the distinct values gives a
yes-instance. -/
abbrev FrontArgs.Yes (a : FrontArgs) (f β β' : ℕ) (v : Bool) : Prop :=
  SplitYes a.m a.Λ f a.V a.D.toFinset β β' v

/-- The time of the recursive procedure for one three-set input, with `f` levels. -/
def tTree (T : ℕ → ℕ → ℕ) (n V m np f : ℕ) : ℕ := tNodes T n V m np (2 * 3 ^ f)

/-- The time of round. -/
def tRound (T : ℕ → ℕ → ℕ) (n V m np f : ℕ) : ℕ := 3 * tPick n + tTree T n V m np f + 120
/-- The time of row. -/
def tRow (T : ℕ → ℕ → ℕ) (n V m np f Λ : ℕ) : ℕ := Λ * (2 * tRound T n V m np f + 80) + 40
/-- The time of grid. -/
def tGrid (T : ℕ → ℕ → ℕ) (n V m np f Λ : ℕ) : ℕ := Λ * (tRow T n V m np f Λ + 40) + 40

/-- The need of round, row (`extra = 1`) and grid (`extra = 2`): that of the recursive procedure,
and the levels of calls above it. -/
def gridNeed (r : ℕ → ℕ → Need) (n V m f extra : ℕ) : Need :=
  ⟨(nodesNeed r n V m f).word + 4 * V + 16, (nodesNeed r n V m f).cells,
    (nodesNeed r n V m f).depth + 1 + extra⟩

/-- What round (`extra = 0`), row (`extra = 1`) and grid (`extra = 2`) assume besides the memory. -/
structure GridPre (lim : Limits) (r : ℕ → ℕ → Need) (a : FrontArgs) (f extra d : ℕ) : Prop where
  V_pos : 1 ≤ a.V
  m_pos : 1 ≤ a.m
  lam : a.Λ = Lam a.V
  primes : (Nat.primesLE a.m).Nonempty
  ok : (gridNeed r a.n a.V a.m f extra).Ok lim a.fr d

/-- round(β, β', b, nd, val, bt, Λ, A, n, f, cx, fr), with `b` = 1 for `v = true` and 0 for
`v = false`, returns 1 if the splitting gives a yes-instance, and 0 if not.  The three sets are
written to `A`, `A + n`, `A + 2n`. -/
def RoundSpec (lim : Limits) (P : Program) (p : ℕ) (T : ℕ → ℕ → ℕ) (r : ℕ → ℕ → Need) : Prop :=
  ∀ (a : FrontArgs) (f β β' : ℕ) (v : Bool) (μ : ℕ → ℤ), FrontMem μ a → β < a.Λ → β' < a.Λ →
    ∀ d, GridPre lim r a f 0 d →
    Meets lim P p d ((β : ℤ) :: β' :: (if v then 1 else 0) :: a.vals f) μ
      (tRound T a.n a.V a.m a.np f) fun res μ' =>
      res = flag (a.Yes f β β' v) ∧ KeptBut μ μ' a.fr a.A (3 * a.n)

/-- row(β, nd, val, bt, Λ, A, n, f, cx, fr) returns a number between 0 and `2Λ` that is positive
exactly if some splitting `(β, β', v)` gives a yes-instance. -/
def RowSpec (lim : Limits) (P : Program) (p : ℕ) (T : ℕ → ℕ → ℕ) (r : ℕ → ℕ → Need) : Prop :=
  ∀ (a : FrontArgs) (f β : ℕ) (μ : ℕ → ℤ), FrontMem μ a → β < a.Λ →
    ∀ d, GridPre lim r a f 1 d →
    Meets lim P p d ((β : ℤ) :: a.vals f) μ (tRow T a.n a.V a.m a.np f a.Λ) fun res μ' =>
      0 ≤ res ∧ res ≤ 2 * (a.Λ : ℤ) ∧ (0 < res ↔ ∃ β' < a.Λ, ∃ v, a.Yes f β β' v) ∧
        KeptBut μ μ' a.fr a.A (3 * a.n)

/-- grid(nd, val, bt, Λ, A, n, f, cx, fr) returns 1 if some splitting gives a yes-instance, and 0 if
not. -/
def GridSpec (lim : Limits) (P : Program) (p : ℕ) (T : ℕ → ℕ → ℕ) (r : ℕ → ℕ → Need) : Prop :=
  ∀ (a : FrontArgs) (f : ℕ) (μ : ℕ → ℤ), FrontMem μ a → ∀ d, GridPre lim r a f 2 d →
    Meets lim P p d (a.vals f) μ (tGrid T a.n a.V a.m a.np f a.Λ) fun res μ' =>
      res = flag (∃ β < a.Λ, ∃ β' < a.Λ, ∃ v, a.Yes f β β' v) ∧
        KeptBut μ μ' a.fr a.A (3 * a.n)

end Light.Sec3.ChanHe

end
end

section

/-!
# The reduction from 3SUM to Convolution-3SUM: the memory of a node, and what fits in a word

What the routines below the recursion tree of [CH20, Theorem 5.1] share (for
Theorem 21(a)).

* A set in the memory (`SetAt`), the memory of a node (`NodeMem`) and the block of parameters
  (`CtxAt`) only depend on cells below the free pointer (`SetAt.kept`, `NodeMem.kept`,
  `CtxAt.kept`).
* Each of the three sets, with the count table, is what coll and heavy ask for (`Slot.Ok.bucket`).
* A child of a node has the heavy elements of one of the three sets in place of that set
  (`NodeArgs.child₁`, `child₂`, `child₃`; `NodeMem.child₁`, `child₂`, `child₃`).
* The bound `wordNeed` on the words is monotone in n and M (`wordNeed_mono`) and covers every
  product of a number up to (n + 1)², a number up to M + 1 and a number up to 64 (V + 1)
  (`mul_le_wordNeed`; `mul_le_word` and `le_word_of_le` are the forms that the routines use).
-/

@[expose] public section

namespace Light.Sec3.ChanHe

open ThreeSumApsp ThreeSumApsp.ChanHe Finset

/-! ## The memory -/

section memory

variable {μ μ' : ℕ → ℤ} {fr V m np pr cnt s len : ℕ} {S : Finset ℤ} {e : Env} {X : Slot}
  {a : NodeArgs}

/-- A set below the free pointer is still there if no cell below the free pointer has changed. -/
theorem SetAt.kept (h : SetAt μ s len S) (hb : s + len ≤ fr) (hk : Kept μ μ' fr) :
    SetAt μ' s len S := by
  obtain ⟨L, hL, hs, hn, ht⟩ := h
  exact ⟨L, hL, hs.congr fun i hi => hk _ (by omega), hn, ht⟩

/-- The length of a set in the memory is its number of elements. -/
theorem SetAt.card (h : SetAt μ s len S) : #S = len := by
  obtain ⟨L, hL, -, hn, ht⟩ := h
  rw [← ht, List.toFinset_card_of_nodup hn, hL]

/-- A set of length 0 is empty. -/
theorem SetAt.eq_empty (h : SetAt μ s len S) (h0 : len = 0) : S = ∅ :=
  Finset.card_eq_zero.1 (h.card.trans h0)

/-- There are at most as many heavy elements as elements. -/
theorem card_heavy_le (h : SetAt μ s len S) (M : ℕ) : #(ChanHe.heavy S M) ≤ len :=
  h.card ▸ Finset.card_le_card (heavy_subset S M)

/-- The primes and the count table only depend on the cells below the free pointer. -/
theorem Env.Ok.kept (h : e.Ok μ) (hk : Kept μ μ' e.fr) : e.Ok μ' :=
  { h with
    primes := ⟨h.primes.1, h.primes.2.congr fun i hi => hk _ (by
      have hbelow := h.belowPr
      have hnp := h.primes.1
      simp only [List.length_map, Finset.length_sort] at hi
      omega)⟩
    zero := fun r hr => (hk _ (by have := h.belowCnt; omega)).trans (h.zero r hr) }

/-- A set of a node only depends on the cells below the free pointer. -/
theorem Slot.Ok.kept (h : X.Ok μ e) (hk : Kept μ μ' e.fr) : X.Ok μ' e :=
  { h with set := h.set.kept h.below hk }

/-- What a node needs in the memory only depends on the cells below the free pointer. -/
theorem NodeMem.kept (h : NodeMem μ a) (hk : Kept μ μ' a.fr) : NodeMem μ' a :=
  ⟨h.envOk.kept hk, h.set₁.kept hk, h.set₂.kept hk, h.set₃.kept hk⟩

/-- A set of a node with the count table, as coll and heavy want them. -/
theorem Slot.Ok.bucket (h : X.Ok μ e) (he : e.Ok μ) {M : ℕ} (hM : 1 ≤ M) (hMm : M ≤ e.m * e.m) :
    BucketMem μ e.fr e.V M X.addr X.len e.cnt (e.m * e.m) X.set :=
  ⟨hM, hMm, h.bdd, h.set, he.zero, h.below, he.belowCnt, h.apart⟩

/-! ### The children of a node

A child has the heavy elements of one of the three sets in place of that set.  They are written at
the free pointer, which moves on by the length of the set. -/

/-- What the routines share, after `len` cells from the free pointer have been taken. -/
@[simp] def Env.push (e : Env) (len : ℕ) : Env := { e with fr := e.fr + len }

/-- The heavy elements of a set modulo `M`, at the address `fr`. -/
@[simp] def Slot.heavy (X : Slot) (fr M : ℕ) : Slot :=
  ⟨fr, #(ChanHe.heavy X.set M), ChanHe.heavy X.set M⟩

/-- A node, after `len` cells from the free pointer have been taken. -/
@[simp] def NodeArgs.push (a : NodeArgs) (len : ℕ) : NodeArgs :=
  { a with toEnv := a.toEnv.push len }

/-- The three children of a node with the modulus `M`. -/
@[simp] def NodeArgs.child₁ (a : NodeArgs) (M : ℕ) : NodeArgs :=
  { a with toEnv := a.toEnv.push a.X₁.len, X₁ := a.X₁.heavy a.fr M }
@[inherit_doc NodeArgs.child₁, simp] def NodeArgs.child₂ (a : NodeArgs) (M : ℕ) : NodeArgs :=
  { a with toEnv := a.toEnv.push a.X₂.len, X₂ := a.X₂.heavy a.fr M }
@[inherit_doc NodeArgs.child₁, simp] def NodeArgs.child₃ (a : NodeArgs) (M : ℕ) : NodeArgs :=
  { a with toEnv := a.toEnv.push a.X₃.len, X₃ := a.X₃.heavy a.fr M }

/-- The primes and the count table are not touched when cells from the free pointer on are
written. -/
theorem Env.Ok.push (h : e.Ok μ) (hk : KeptBut μ μ' (e.fr + len) e.fr len) : (e.push len).Ok μ' :=
  { h.kept (hk.mono fun b hb => by omega) with
    belowPr := h.belowPr.trans (Nat.le_add_right _ _)
    belowCnt := h.belowCnt.trans (Nat.le_add_right _ _) }

/-- A set of a node is not touched when cells from the free pointer on are written. -/
theorem Slot.Ok.push (h : X.Ok μ e) (hk : KeptBut μ μ' (e.fr + len) e.fr len) :
    X.Ok μ' (e.push len) :=
  { h.kept (hk.mono fun b hb => by omega) with below := h.below.trans (Nat.le_add_right _ _) }

/-- A node is not touched when cells from the free pointer on are written. -/
theorem NodeMem.push (h : NodeMem μ a) (hk : KeptBut μ μ' (a.fr + len) a.fr len) :
    NodeMem μ' (a.push len) :=
  ⟨h.envOk.push hk, h.set₁.push hk, h.set₂.push hk, h.set₃.push hk⟩

/-- The heavy elements of a set of a node, written at the free pointer, are a set of the child. -/
theorem Slot.Ok.heavy (h : X.Ok μ e) (he : e.Ok μ) {M : ℕ}
    (hs : SetAt μ' e.fr #(ChanHe.heavy X.set M) (ChanHe.heavy X.set M)) :
    (X.heavy e.fr M).Ok μ' (e.push X.len) where
  set := hs
  le := (card_heavy_le h.set M).trans h.le
  bdd := h.bdd.mono (heavy_subset _ _)
  below := Nat.add_le_add_left (card_heavy_le h.set M) _
  apart := Or.inr he.belowCnt

/-- The first child: the heavy elements of the first set, written at the free pointer, in place of
the first set. -/
theorem NodeMem.child₁ (h : NodeMem μ a) {M : ℕ} (hk : KeptBut μ μ' (a.fr + a.X₁.len) a.fr a.X₁.len)
    (hs : SetAt μ' a.fr #(ChanHe.heavy a.X₁.set M) (ChanHe.heavy a.X₁.set M)) :
    NodeMem μ' (a.child₁ M) :=
  ⟨h.envOk.push hk, h.set₁.heavy h.envOk hs, h.set₂.push hk, h.set₃.push hk⟩

/-- The second child: the heavy elements of the second set in place of the second set. -/
theorem NodeMem.child₂ (h : NodeMem μ a) {M : ℕ} (hk : KeptBut μ μ' (a.fr + a.X₂.len) a.fr a.X₂.len)
    (hs : SetAt μ' a.fr #(ChanHe.heavy a.X₂.set M) (ChanHe.heavy a.X₂.set M)) :
    NodeMem μ' (a.child₂ M) :=
  ⟨h.envOk.push hk, h.set₁.push hk, h.set₂.heavy h.envOk hs, h.set₃.push hk⟩

/-- The third child: the heavy elements of the third set in place of the third set. -/
theorem NodeMem.child₃ (h : NodeMem μ a) {M : ℕ} (hk : KeptBut μ μ' (a.fr + a.X₃.len) a.fr a.X₃.len)
    (hs : SetAt μ' a.fr #(ChanHe.heavy a.X₃.set M) (ChanHe.heavy a.X₃.set M)) :
    NodeMem μ' (a.child₃ M) :=
  ⟨h.envOk.push hk, h.set₁.push hk, h.set₂.push hk, h.set₃.heavy h.envOk hs⟩

/-- The block of parameters, below the free pointer, is still there if no cell below the free
pointer has changed. -/
theorem CtxAt.kept {cx Λ : ℕ} (h : CtxAt μ cx V m Λ np pr cnt) (hb : cx + 6 ≤ fr)
    (hk : Kept μ μ' fr) : CtxAt μ' cx V m Λ np pr cnt :=
  Seg.congr h fun i hi => hk _ (by simp only [List.length_cons, List.length_nil] at hi; omega)

end memory


/-! ## Words -/

/-- A product of three factors that fits in the words of the routines below the tree. -/
theorem mul_le_wordNeed {x y z n V M : ℕ} (hx : x ≤ (n + 1) ^ 2) (hy : y ≤ M + 1)
    (hz : z ≤ 64 * (V + 1)) : x * y * z ≤ wordNeed n V M :=
  calc x * y * z ≤ (n + 1) ^ 2 * (M + 1) * (64 * (V + 1)) :=
        Nat.mul_le_mul (Nat.mul_le_mul hx hy) hz
    _ = wordNeed n V M := by unfold wordNeed; ring

/-- The same for the limits: the product fits in a word. -/
theorem mul_le_word {lim : Limits} {x y z n V M : ℕ} (h : ((wordNeed n V M : ℕ) : ℤ) ≤ lim.word)
    (hx : x ≤ (n + 1) ^ 2) (hy : y ≤ M + 1) (hz : z ≤ 64 * (V + 1)) :
    (x : ℤ) * y * z ≤ lim.word :=
  le_trans (by exact_mod_cast mul_le_wordNeed hx hy hz) h

/-- A number up to M + 1 fits in a word. -/
theorem le_word_of_le {lim : Limits} {y n V M : ℕ} (h : ((wordNeed n V M : ℕ) : ℤ) ≤ lim.word)
    (hy : y ≤ M + 1) : (y : ℤ) ≤ lim.word := by
  simpa using mul_le_word (x := 1) (z := 1) h (Nat.one_le_pow _ _ (by omega)) hy (by omega)

/-- Larger sets and larger moduli need larger words. -/
theorem wordNeed_mono {n n' V M M' : ℕ} (hn : n ≤ n') (hM : M ≤ M') :
    wordNeed n V M ≤ wordNeed n' V M' := by
  unfold wordNeed
  gcongr

end Light.Sec3.ChanHe

end
end

section

/-!
# Theorem 21(a), the reduction of Chan and He: inputs of absolute value at most n ^ κ

From n integers bounded by a power of n, the reduction after [CH20, Theorem 5.1] computes
polylogarithmically many arrays of length Õ(n), in Õ(n^{3/2}) time.  This file puts `n ^ κ` for the
bound `U` on the input and proves the three bounds, the last one for the count `scanPairs` in place
of a running time.

* The numbers have `Lam (2 n^κ) = O(log n)` binary digits (`Lam_pow_le`).  So the bound `mPar` on
  the primes is `√n` times a polylogarithm (`softO_mPar`).
* The reduction is correct (`threeSum_iff_exists_convolution3SUM`), there are at most `numBound κ n`
  instances (`length_instances_pow_le`) with entries of absolute value at most `120 n^κ + 40`
  (`abs_instances_pow_le`), and the searches look at no more than `workBound κ n` pairs
  (`scanPairs_pow_le`).
* `numBound κ n` is a polylogarithm, the length `lenOf κ n` of the instances is `n` times a
  polylogarithm, and `workBound κ n` is `n^{3/2}` times a polylogarithm (`isPowPolylog_numBound`,
  `isPowPolylog_lenOf`, `isPowPolylog_workBound`).  These three bounds and `softO_mPar` follow the
  definitions of the parameters through the calculus `SoftOSqrtPow`.
-/

public section

namespace ThreeSumApsp

namespace ChanHe

open Finset

/-! ## The parameters -/

/-- `Lam (2 n^κ) ≤ κ(⌊log₂ n⌋ + 1) + 3`. -/
theorem Lam_pow_le (n κ : ℕ) : Lam (2 * n ^ κ) ≤ κ * (Nat.log 2 n + 1) + 3 := by
  have hn : n ≤ 2 ^ (Nat.log 2 n + 1) := (Nat.lt_pow_succ_log_self (by norm_num) n).le
  refine Nat.succ_le_succ ((Nat.log_mono_right ?_).trans_eq
    (Nat.log_pow (by norm_num) (κ * (Nat.log 2 n + 1) + 2)))
  calc 2 * (2 * n ^ κ) ≤ 2 * (2 * (2 ^ (Nat.log 2 n + 1)) ^ κ) := by gcongr
    _ = 2 ^ (κ * (Nat.log 2 n + 1) + 2) := by rw [← pow_mul, mul_comm κ]; ring

/-- The number of binary digits is a polylogarithm. -/
theorem softO_Lam (κ : ℕ) : SoftOSqrtPow (fun n => Lam (2 * n ^ κ)) 0 := by
  unfold Lam
  growth_sqrt []

/-- The number of primes that we want to choose from is `√n` times a polylogarithm. -/
theorem softO_wPar (κ : ℕ) : SoftOSqrtPow (fun n => wPar n (2 * n ^ κ) + 1) 1 := by
  unfold wPar
  growth_sqrt [softO_Lam κ]

/-- **The bound on the primes is `√n` times a polylogarithm.** -/
theorem softO_mPar (κ : ℕ) : SoftOSqrtPow (fun n => mPar n (2 * n ^ κ)) 1 := by
  unfold mPar
  growth_sqrt [softO_wPar κ]

/-- The instances are not empty arrays. -/
theorem one_le_lenOf (κ n : ℕ) : 1 ≤ lenOf κ n :=
  Nat.succ_le_of_lt (by unfold lenOf mPar; positivity)

/-! ## Correctness, the number of instances, their entries, and the count for the searches -/

/-- **The number of instances is at most `numBound κ n`.** -/
theorem length_instances_pow_le (n κ : ℕ) (hn : 2 ≤ n) (x : Fin n → ℤ) :
    (instances n (n ^ κ) x).length ≤ numBound κ n := by
  have hlog : 1 ≤ Nat.log 2 n := Nat.log_pos (by norm_num) hn
  have hΛ : Lam (2 * n ^ κ) ≤ (κ + 2) * (Nat.log 2 n + 1) :=
    (Lam_pow_le n κ).trans (by rw [add_mul]; omega)
  have hone : 1 ≤ ((κ + 2) * (Nat.log 2 n + 1)) ^ 2 := Nat.one_le_pow _ _ (by positivity)
  calc (instances n (n ^ κ) x).length
      ≤ (2 * Lam (2 * n ^ κ) ^ 2 + 2) * (2 * Nat.log 2 n + 2) ^ 5 := length_instances_le ..
    _ ≤ (2 * ((κ + 2) * (Nat.log 2 n + 1)) ^ 2 + 2 * ((κ + 2) * (Nat.log 2 n + 1)) ^ 2) *
        (2 * Nat.log 2 n + 2) ^ 5 := by gcongr; omega
    _ = numBound κ n := by unfold numBound; ring

section input

variable {κ n : ℕ} {x : Fin n → ℤ}

/-- **The searches look at no more than `workBound κ n` pairs.**  This bounds the count
`scanPairs`, which we define; it is not a running time. -/
theorem scanPairs_pow_le (hn : 2 ≤ n) (hx : ∀ i, |x i| ≤ (n : ℤ) ^ κ) :
    scanPairs n (n ^ κ) x ≤ workBound κ n :=
  (scanPairs_le (by omega) (by exact_mod_cast hx)).trans
    (Nat.mul_le_mul_right _ (length_instances_pow_le n κ hn x))

/-- **The entries of the instances have absolute value at most `120 n^κ + 40`.** -/
theorem abs_instances_pow_le (hn : 2 ≤ n) (hx : ∀ i, |x i| ≤ (n : ℤ) ^ κ) {y : ℕ → ℤ}
    (hy : y ∈ instances n (n ^ κ) x) (u : ℕ) : |y u| ≤ 120 * (n : ℤ) ^ κ + 40 := by
  exact_mod_cast abs_instances_le (by omega) (by exact_mod_cast hx) hy u

/-- `Convolution3SUM` on the first `N` cells of an array `y : ℕ → ℤ` is the problem
`ConvOne N y`. -/
theorem convolution3SUM_iff_convOne (N : ℕ) (y : ℕ → ℤ) :
    Convolution3SUM (fun i : Fin N => y i) ↔ ConvOne N y :=
  ⟨fun ⟨i, j, h, e⟩ => ⟨i, j, h, e⟩, fun ⟨u, v, h, e⟩ => ⟨⟨u, by omega⟩, ⟨v, by omega⟩, h, e⟩⟩

/-- **The reduction is correct**: three of the numbers, at different positions, sum to 0 iff one of
the instances, read at the length `lenOf κ n`, is a yes-instance of Convolution-3SUM. -/
theorem threeSum_iff_exists_convolution3SUM (hn : 2 ≤ n) (hx : ∀ i, |x i| ≤ (n : ℤ) ^ κ) :
    ThreeSum x ↔
      ∃ y ∈ instances n (n ^ κ) x, Convolution3SUM fun i : Fin (lenOf κ n) => y i := by
  simp only [convolution3SUM_iff_convOne]
  -- `lenOf κ n` is `8 m²` by definition
  exact instances_correct n (n ^ κ) (by omega) x (by exact_mod_cast hx)

end input

/-! ## The three bounds in asymptotic form -/

/-- The bound on the number of instances, in the calculus. -/
private theorem softO_numBound (κ : ℕ) : SoftOSqrtPow (numBound κ) 0 := by
  unfold numBound
  growth_sqrt []

/-- The bound on the number of instances is a polylogarithm. -/
theorem isPowPolylog_numBound (κ : ℕ) : IsPowPolylog (fun n => (numBound κ n : ℝ)) 0 :=
  (softO_numBound κ).isPowPolylog (by norm_num)

/-- The length of the instances is `n` times a polylogarithm. -/
theorem isPowPolylog_lenOf (κ : ℕ) : IsPowPolylog (fun n => (lenOf κ n : ℝ)) 1 :=
  SoftOSqrtPow.isPowPolylog (i := 2) (by unfold lenOf; growth_sqrt [softO_mPar κ]) (by norm_num)

/-- The bound on the number of pairs that the searches look at is `n^{3/2}` times a polylogarithm.
It bounds a count of pairs, not a running time. -/
theorem isPowPolylog_workBound (κ : ℕ) : IsPowPolylog (fun n => (workBound κ n : ℝ)) (3 / 2) :=
  SoftOSqrtPow.isPowPolylog (i := 3)
    (by unfold workBound; growth_sqrt [softO_numBound κ, softO_mPar κ]) (by norm_num)

end ChanHe

end ThreeSumApsp

end
end

section

/-!
# The recursion tree of the reduction from 3SUM to Convolution-3SUM

Theorem 21(a), after [CH20, Theorem 5.1].
nodes(f, s₁, l₁, s₂, l₂, s₃, l₃, cx, fr) runs through the first f levels of the recursion tree whose
root is the triple of sets at s₁, s₂, s₃ (`ChanHe.nodes`), depth first, and asks a solver of
Convolution-3SUM for the one-array instance of each node.  It returns 1 if one of the answers is
yes, and 0 if not (`nodes_spec`, by induction on f).

The text of the procedure is cut into parts, with a lemma for each.
* The parameters are read from a block in the memory (`nodesParams_ends`).
* At a node the procedure computes the modulus, writes the array at the free pointer and calls the
  solver (`nodesOwn_ends`, `c3_meets`).
* For each of the three sets in turn it writes the heavy elements of the set at the free pointer,
  where the array is no longer needed, and calls itself with the heavy elements in place of the set
  (`nodesChild₁_ends`, `nodesChild₂_ends`, `nodesChild₃_ends`; the child meets what the procedure
  assumes by `NodesPre.child₁`, `child₂`, `child₃`).
* The answer is yes if one of the four answers is (`nodesAnswer_ends`, `NodeArgs.yes_succ`).
The parts are put together in `nodesMain_ends`; the time is `tNodes_succ_le`.
-/

@[expose] public section

open ThreeSumApsp

namespace Light.Sec3.ChanHe

open ThreeSumApsp.ChanHe ThreeSumApsp.Spec Finset

variable {lim : Limits} {P : Program} {d : ℕ}

/-! ## Pure facts -/

/-- Convolution-3SUM holds of the list of the first `N` cells of an array if and only if `ConvOne N`
holds of the array. -/
theorem conv_range_iff (N : ℕ) (y : ℕ → ℤ) :
    Convolution3SUM (vecOf N ((List.range N).map y)) ↔ ConvOne N y := by
  have : vecOf N ((List.range N).map y) = fun i : Fin N => y i := by
    funext i
    unfold vecOf
    rw [List.getD_eq_getElem _ _ (by simp)]
    simp
  rw [this]
  exact convolution3SUM_iff_convOne N y

/-- One of four answers is yes if and only if their sum is positive. -/
theorem flag_sum_pos (a b c e : Prop) : 0 < flag a + flag b + flag c + flag e ↔ a ∨ b ∨ c ∨ e := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases he : e <;>
    simp [flag_of, flag_of_not, ha, hb, hc, he]

/-- The number of binary digits of the labels is at most V + 2. -/
theorem lam_le (V : ℕ) : Lam V ≤ V + 2 := by
  unfold Lam
  rcases Nat.eq_zero_or_pos V with rfl | h
  · simp
  · have : Nat.log 2 (2 * V) = Nat.log 2 V + 1 := by
      rw [Nat.mul_comm, Nat.log_mul_base (by norm_num) (by omega)]
    have h2 : Nat.log 2 V < V := Nat.log_lt_self 2 (by omega)
    omega

/-! ## The procedure -/

namespace NodesLocals

/-- The local variables of nodes: the arguments f, s₁, l₁, s₂, l₂, s₃, l₃, cx, fr; the parameters V,
m, Λ, np, pr, cnt, read from the block at cx; the modulus M; the length 8m² of the array; the free
pointer behind the array; the result of nodeArray, which is not used; the answer of the solver; and
for each of the three children the number of heavy elements and the answer.  At the end local 0
receives the result, as in every procedure. -/
abbrev LEVELS : ℕ := 0
@[inherit_doc LEVELS] abbrev SET1 : ℕ := 1
@[inherit_doc LEVELS] abbrev LEN1 : ℕ := 2
@[inherit_doc LEVELS] abbrev SET2 : ℕ := 3
@[inherit_doc LEVELS] abbrev LEN2 : ℕ := 4
@[inherit_doc LEVELS] abbrev SET3 : ℕ := 5
@[inherit_doc LEVELS] abbrev LEN3 : ℕ := 6
@[inherit_doc LEVELS] abbrev CTX : ℕ := 7
@[inherit_doc LEVELS] abbrev FREE : ℕ := 8
@[inherit_doc LEVELS] abbrev VMAX : ℕ := 9
@[inherit_doc LEVELS] abbrev MMAX : ℕ := 10
@[inherit_doc LEVELS] abbrev LAM : ℕ := 11
@[inherit_doc LEVELS] abbrev NPRIMES : ℕ := 12
@[inherit_doc LEVELS] abbrev PRIMES : ℕ := 13
@[inherit_doc LEVELS] abbrev CNT : ℕ := 14
@[inherit_doc LEVELS] abbrev MOD : ℕ := 15
@[inherit_doc LEVELS] abbrev LEN : ℕ := 16
@[inherit_doc LEVELS] abbrev FR2 : ℕ := 17
@[inherit_doc LEVELS] abbrev RES : ℕ := 18
@[inherit_doc LEVELS] abbrev ANS0 : ℕ := 19
@[inherit_doc LEVELS] abbrev HEAVY1 : ℕ := 20
@[inherit_doc LEVELS] abbrev ANS1 : ℕ := 21
@[inherit_doc LEVELS] abbrev HEAVY2 : ℕ := 22
@[inherit_doc LEVELS] abbrev ANS2 : ℕ := 23
@[inherit_doc LEVELS] abbrev HEAVY3 : ℕ := 24
@[inherit_doc LEVELS] abbrev ANS3 : ℕ := 25

end NodesLocals

open NodesLocals in
/-- The parameters are read from the block at cx. -/
def nodesParams : Stmt :=
  .set VMAX (M (v CTX)) ;;
  .set MMAX (M (v CTX +' k 1)) ;;
  .set LAM (M (v CTX +' k 2)) ;;
  .set NPRIMES (M (v CTX +' k 3)) ;;
  .set PRIMES (M (v CTX +' k 4)) ;;
  .set CNT (M (v CTX +' k 5))

open NodesLocals in
/-- The node itself: its modulus, its array at the free pointer, and the answer of the solver. -/
def nodesOwn (pMod pArr pC3 : ℕ) : Stmt :=
  .call pMod
      [v SET1, v LEN1, v SET2, v LEN2, v SET3, v LEN3, v LAM, v NPRIMES, v PRIMES, v CNT, v FREE]
      MOD ;;
  .set LEN (k 8 *' (v MMAX *' v MMAX)) ;;
  .set FR2 (v FREE +' v LEN) ;;
  .call pArr
      [v MOD, v SET1, v LEN1, v SET2, v LEN2, v SET3, v LEN3, v VMAX, v MMAX, v FREE, v CNT, v FR2]
      RES ;;
  .call pC3 [v LEN, k 60 *' v VMAX +' k 40, v FREE, v FR2] ANS0

open NodesLocals in
/-- The first child: the heavy elements of the first set are written at the free pointer, and the
procedure calls itself with them in place of the first set. -/
def nodesChild₁ (pSelf pHeavy : ℕ) : Stmt :=
  .call pHeavy [v LEN1, v SET1, v MOD, v FREE, v CNT, v FREE +' v LEN1] HEAVY1 ;;
  .call pSelf
      [v LEVELS -' k 1, v FREE, v HEAVY1, v SET2, v LEN2, v SET3, v LEN3, v CTX, v FREE +' v LEN1]
      ANS1

open NodesLocals in
/-- The second child. -/
def nodesChild₂ (pSelf pHeavy : ℕ) : Stmt :=
  .call pHeavy [v LEN2, v SET2, v MOD, v FREE, v CNT, v FREE +' v LEN2] HEAVY2 ;;
  .call pSelf
      [v LEVELS -' k 1, v SET1, v LEN1, v FREE, v HEAVY2, v SET3, v LEN3, v CTX, v FREE +' v LEN2]
      ANS2

open NodesLocals in
/-- The third child. -/
def nodesChild₃ (pSelf pHeavy : ℕ) : Stmt :=
  .call pHeavy [v LEN3, v SET3, v MOD, v FREE, v CNT, v FREE +' v LEN3] HEAVY3 ;;
  .call pSelf
      [v LEVELS -' k 1, v SET1, v LEN1, v SET2, v LEN2, v FREE, v HEAVY3, v CTX, v FREE +' v LEN3]
      ANS3

open NodesLocals in
/-- The answer is yes if one of the four answers is. -/
def nodesAnswer : Stmt :=
  .ite (k 0 <' v ANS0 +' v ANS1 +' v ANS2 +' v ANS3) (.set 0 (k 1)) (.set 0 (k 0))

/-- A triple of nonempty sets with at least one level to go. -/
def nodesMain (pSelf pMod pArr pC3 pHeavy : ℕ) : Stmt :=
  nodesParams ;; nodesOwn pMod pArr pC3 ;; nodesChild₁ pSelf pHeavy ;; nodesChild₂ pSelf pHeavy ;;
  nodesChild₃ pSelf pHeavy ;; nodesAnswer

open NodesLocals in
/-- nodes(f, s₁, l₁, s₂, l₂, s₃, l₃, cx, fr), over the procedures pSelf (itself), pMod (modulus),
pArr (nodeArray), pC3 (a solver of Convolution-3SUM), pHeavy (heavy): the answer is 0 if no level is
left or one of the sets is empty. -/
def nodesBody (pSelf pMod pArr pC3 pHeavy : ℕ) : Stmt :=
  .ite (v LEVELS =' k 0) (.set 0 (k 0)) (
  .ite (v LEN1 =' k 0) (.set 0 (k 0)) (
  .ite (v LEN2 =' k 0) (.set 0 (k 0)) (
  .ite (v LEN3 =' k 0) (.set 0 (k 0)) (nodesMain pSelf pMod pArr pC3 pHeavy))))

/-- What the procedure assumes about the program: it begins with the program of a solver of
Convolution-3SUM, holds the procedure itself, and meets the specifications of the three routines
that the procedure calls. -/
structure NodesCtx (lim : Limits) (P₀ R : Program) (p pMod pArr pC3 pHeavy : ℕ) (T : ℕ → ℕ → ℕ)
    (r : ℕ → ℕ → Need) : Prop where
  solver : Solves c3Task P₀ pC3 T r
  self : (P₀ ++ R)[p]? = some (nodesBody p pMod pArr pC3 pHeavy)
  modulus : ModulusSpec lim (P₀ ++ R) pMod
  array : NodeArraySpec lim (P₀ ++ R) pArr
  heavy : HeavySpec lim (P₀ ++ R) pHeavy

/-- The number of calls of the procedure is at most three times the number of nodes, plus one. -/
theorem treeCalls_le (Q : Finset ℕ) (Λ f : ℕ) (S₁ S₂ S₃ : Finset ℤ) :
    treeCalls Q Λ f S₁ S₂ S₃ ≤ 3 * (nodes Q Λ f S₁ S₂ S₃).length + 1 := by
  induction f generalizing S₁ S₂ S₃ with
  | zero => simp [treeCalls]
  | succ f ih =>
    unfold treeCalls nodes
    split_ifs with h
    · simp
    · simp only [List.length_cons, List.length_append]
      have a := ih (ChanHe.heavy S₁ (ChanHe.modulus Q Λ S₁ S₂ S₃)) S₂ S₃
      have b := ih S₁ (ChanHe.heavy S₂ (ChanHe.modulus Q Λ S₁ S₂ S₃)) S₃
      have c := ih S₁ S₂ (ChanHe.heavy S₃ (ChanHe.modulus Q Λ S₁ S₂ S₃))
      omega

/-- The procedure is called at least once. -/
theorem one_le_treeCalls (Q : Finset ℕ) (Λ f : ℕ) (S₁ S₂ S₃ : Finset ℤ) :
    1 ≤ treeCalls Q Λ f S₁ S₂ S₃ := by
  cases f with
  | zero => simp [treeCalls]
  | succ f =>
    unfold treeCalls
    split_ifs <;> omega

/-! ## Needs and times -/

section needs

variable {r : ℕ → ℕ → Need} {fr n V m f l M : ℕ}

/-- What is allowed at a node covers what modulus needs. -/
theorem modulusNeed_ok (h : (nodesNeed r n V m (f + 1)).Ok lim fr d) :
    (modulusNeed n V m).Ok lim fr (d + 1) := by
  refine h.mono ?_ ?_ ?_ <;> simp only [nodesNeed] <;> omega

/-- What is allowed at a node covers what nodeArray needs behind the array. -/
theorem nodeArrayNeed_ok (h : (nodesNeed r n V m (f + 1)).Ok lim fr d) :
    (nodeArrayNeed n V m).Ok lim (fr + 8 * m ^ 2) (d + 1) := by
  refine h.mono ?_ ?_ ?_ <;> simp only [nodesNeed, nodeArrayNeed, modulusNeed] <;> omega

/-- What is allowed at a node covers what the solver needs behind the array. -/
theorem solverNeed_ok (h : (nodesNeed r n V m (f + 1)).Ok lim fr d) :
    (r (8 * m ^ 2) (60 * V + 40)).Ok lim (fr + 8 * m ^ 2) (d + 1) := by
  refine h.mono ?_ ?_ ?_ <;> simp only [nodesNeed] <;> omega

/-- What is allowed at a node covers what heavy needs behind its output. -/
theorem collNeed_ok (h : (nodesNeed r n V m (f + 1)).Ok lim fr d) (hl : l ≤ n) (hM : M ≤ m * m) :
    (collNeed l V M).Ok lim (fr + l) (d + 1) := by
  have hsucc : (f + 1) * n = f * n + n := by ring
  have hword := wordNeed_mono (V := V) hl hM
  refine h.mono ?_ ?_ ?_ <;> simp only [nodesNeed, collNeed, modulusNeed] <;> omega

/-- What is allowed at a node covers what a child needs behind its set of heavy elements. -/
theorem childNeed_ok (h : (nodesNeed r n V m (f + 1)).Ok lim fr d) (hl : l ≤ n) :
    (nodesNeed r n V m f).Ok lim (fr + l) (d + 1) := by
  have hsucc : (f + 1) * n = f * n + n := by ring
  refine h.mono ?_ ?_ ?_ <;> simp only [nodesNeed] <;> omega

/-- The time of resid grows with the lengths of the sets. -/
theorem tResid_mono {l n : ℕ} (h : l ≤ n) (V : ℕ) : tResid l V ≤ tResid n V := by
  unfold tResid
  gcongr

/-- The time of tally grows with the lengths of the sets. -/
theorem tTally_mono {l n : ℕ} (h : l ≤ n) : tTally l ≤ tTally n := by
  unfold tTally
  omega

/-- The time of coll grows with the lengths of the sets. -/
theorem tColl_mono {l n : ℕ} (h : l ≤ n) (V : ℕ) : tColl l V ≤ tColl n V := by
  have hresid := tResid_mono h V
  have htally := tTally_mono h
  unfold tColl
  omega

/-- The time of heavy grows with the lengths of the sets. -/
theorem tHeavy_mono {l n : ℕ} (h : l ≤ n) (V : ℕ) : tHeavy l V ≤ tHeavy n V := by
  have hresid := tResid_mono h V
  have htally := tTally_mono h
  unfold tHeavy
  omega

/-- The time of modulus grows with the lengths of the sets. -/
theorem tModulus_mono {l₁ l₂ l₃ n : ℕ} (h₁ : l₁ ≤ n) (h₂ : l₂ ≤ n) (h₃ : l₃ ≤ n) (np V : ℕ) :
    tModulus np l₁ l₂ l₃ V ≤ tModulus np n n n V := by
  have hcoll₁ := tColl_mono h₁ V
  have hcoll₂ := tColl_mono h₂ V
  have hcoll₃ := tColl_mono h₃ V
  have hsearch : tSearch np l₁ l₂ l₃ V ≤ tSearch np n n n V :=
    Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
  unfold tModulus
  omega

/-- The time of nodeArray grows with the lengths of the sets. -/
theorem tNodeArray_mono {l₁ l₂ l₃ n : ℕ} (h₁ : l₁ ≤ n) (h₂ : l₂ ≤ n) (h₃ : l₃ ≤ n) (m V : ℕ) :
    tNodeArray m l₁ l₂ l₃ V ≤ tNodeArray m n n n V := by
  have hresid₁ := tResid_mono h₁ V
  have hresid₂ := tResid_mono h₂ V
  have hresid₃ := tResid_mono h₃ V
  have htally₁ := tTally_mono h₁
  have htally₂ := tTally_mono h₂
  have htally₃ := tTally_mono h₃
  unfold tNodeArray
  omega

end needs

/-! ## The parts of the procedure -/

section parts

variable {P₀ R : Program} {p pMod pArr pC3 pHeavy : ℕ} {T : ℕ → ℕ → ℕ} {r : ℕ → ℕ → Need}
  {a : NodeArgs} {Λ cx f Mo : ℕ} {μ μ₀ μ' : ℕ → ℤ}

/-- What the limits allow at a node: an address fits in a word; behind the free pointer there is
room for a set and the array; the number of levels is at most the number of cells, so that it fits
in a word; the numbers up to 64 (V + 1) and 64 (m² + 1) fit in a word; and one more level of calls
is allowed. -/
structure NodesFits (lim : Limits) (d fr n V m f : ℕ) : Prop where
  space_le : (lim.space : ℤ) ≤ lim.word
  room : fr + n + 8 * (m * m) ≤ lim.space
  levels : f ≤ lim.space
  wordV : 64 * ((V : ℤ) + 1) ≤ lim.word
  wordM : 64 * ((m : ℤ) * m + 1) ≤ lim.word
  depth : d < lim.depth

/-- What the procedure assumes provides what the limits have to allow at a node. -/
theorem NodesPre.fits (H : NodesPre lim r μ a Λ cx (f + 1) d) (hn : 1 ≤ a.n) :
    NodesFits lim d a.fr a.n a.V a.m f := by
  have hcells := H.ok.cells
  have hdepth := H.ok.depth
  have hword : ((wordNeed a.n a.V (a.m * a.m) : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast le_max_left _ _) H.ok.word
  simp only [nodesNeed] at hcells hdepth
  have hlevels : f ≤ f * a.n := Nat.le_mul_of_pos_right f hn
  have hsucc : (f + 1) * a.n = f * a.n + a.n := by ring
  have hsq : a.m ^ 2 = a.m * a.m := pow_two a.m
  have hone : 1 ≤ (a.n + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  refine ⟨H.ok.space, by omega, by omega, ?_, ?_, by omega⟩
  · simpa using mul_le_word (x := 1) (y := 1) (z := 64 * (a.V + 1)) hword hone (by omega) le_rfl
  · have h := mul_le_word (x := 1) (y := a.m * a.m + 1) (z := 64) hword hone le_rfl (by omega)
    push_cast at h
    linarith

/-- The first child of a node meets what the procedure assumes, with one level less.  μ₀, μ and μ'
are the memories when the procedure is called, before heavy, and after heavy. -/
theorem NodesPre.child₁ (H : NodesPre lim r μ₀ a Λ cx (f + 1) d) (kept : Kept μ₀ μ a.fr)
    (hk : KeptBut μ μ' (a.fr + a.X₁.len) a.fr a.X₁.len)
    (hs : SetAt μ' a.fr #(ChanHe.heavy a.X₁.set Mo) (ChanHe.heavy a.X₁.set Mo)) :
    NodesPre lim r μ' (a.child₁ Mo) Λ cx f (d + 1) :=
  { H with
    mem := (H.mem.kept kept).child₁ hk hs
    ctx := H.ctx.kept H.belowCtx (kept.then hk fun b hb => by omega)
    belowCtx := H.belowCtx.trans (Nat.le_add_right _ _)
    ok := childNeed_ok H.ok H.mem.set₁.le }

/-- The second child of a node meets what the procedure assumes, with one level less. -/
theorem NodesPre.child₂ (H : NodesPre lim r μ₀ a Λ cx (f + 1) d) (kept : Kept μ₀ μ a.fr)
    (hk : KeptBut μ μ' (a.fr + a.X₂.len) a.fr a.X₂.len)
    (hs : SetAt μ' a.fr #(ChanHe.heavy a.X₂.set Mo) (ChanHe.heavy a.X₂.set Mo)) :
    NodesPre lim r μ' (a.child₂ Mo) Λ cx f (d + 1) :=
  { H with
    mem := (H.mem.kept kept).child₂ hk hs
    ctx := H.ctx.kept H.belowCtx (kept.then hk fun b hb => by omega)
    belowCtx := H.belowCtx.trans (Nat.le_add_right _ _)
    ok := childNeed_ok H.ok H.mem.set₂.le }

/-- The third child of a node meets what the procedure assumes, with one level less. -/
theorem NodesPre.child₃ (H : NodesPre lim r μ₀ a Λ cx (f + 1) d) (kept : Kept μ₀ μ a.fr)
    (hk : KeptBut μ μ' (a.fr + a.X₃.len) a.fr a.X₃.len)
    (hs : SetAt μ' a.fr #(ChanHe.heavy a.X₃.set Mo) (ChanHe.heavy a.X₃.set Mo)) :
    NodesPre lim r μ' (a.child₃ Mo) Λ cx f (d + 1) :=
  { H with
    mem := (H.mem.kept kept).child₃ hk hs
    ctx := H.ctx.kept H.belowCtx (kept.then hk fun b hb => by omega)
    belowCtx := H.belowCtx.trans (Nat.le_add_right _ _)
    ok := childNeed_ok H.ok H.mem.set₃.le }

/-- The node with the modulus `Mo`. -/
abbrev NodeArgs.node (a : NodeArgs) (Mo : ℕ) : Node := ⟨a.X₁.set, a.X₂.set, a.X₃.set, Mo⟩

/-- The list of the local variables of nodes: the arguments, with x for the number of levels; the
parameters that are read from the block at cx; and the list t of what has been computed since. -/
@[simp] abbrev nodesLocals (x : ℤ) (a : NodeArgs) (Λ cx : ℕ) (t : List ℤ) : List ℤ :=
  x :: a.sets ++ [(cx : ℤ), a.fr, a.V, a.m, Λ, a.np, a.pr, a.cnt] ++ t

/-- **The parameters** are read from the block at cx. -/
theorem nodesParams_ends (hctx : CtxAt μ cx a.V a.m Λ a.np a.pr a.cnt) (hcx : cx + 6 ≤ lim.space)
    (hw : (lim.space : ℤ) ≤ lim.word) {x : ℤ} :
    Ends lim P d nodesParams ⟨frame (x :: a.sets ++ [(cx : ℤ), a.fr]), μ⟩ 28 fun σ' =>
      σ' = ⟨frame (nodesLocals x a Λ cx []), μ⟩ := by
  have hV : μ cx = a.V := by simpa using hctx 0 (by simp)
  have hm : μ (cx + 1) = a.m := by simpa using hctx 1 (by simp)
  have hΛ : μ (cx + 2) = Λ := by simpa using hctx 2 (by simp)
  have hnp : μ (cx + 3) = a.np := by simpa using hctx 3 (by simp)
  have hpr : μ (cx + 4) = a.pr := by simpa using hctx 4 (by simp)
  have hcnt : μ (cx + 5) = a.cnt := by simpa using hctx 5 (by simp)
  -- the address cx + j as a natural number
  have haddr : ∀ j : ℤ, 0 ≤ j → ((cx : ℤ) + j).toNat = cx + j.toNat := fun j hj => by omega
  -- V := mem[cx]; m := mem[cx + 1]; Λ := mem[cx + 2]
  light_set a.V using hV
  light_set a.m using hm
  light_set Λ using haddr, hΛ
  -- np := mem[cx + 3]; pr := mem[cx + 4]; cnt := mem[cx + 5]
  light_set a.np using haddr, hnp
  light_set a.pr using haddr, hpr
  light_set a.cnt using haddr, hcnt
  rfl

/-- The solver of Convolution-3SUM, called for the array of a node at the free pointer. -/
theorem c3_meets (hsol : Solves c3Task P₀ pC3 T r) (hV : 1 ≤ a.V) (hm : 1 ≤ a.m)
    (hN : NodeMem μ₀ a) (harr : ∀ u < 8 * a.m ^ 2, μ (a.fr + u) = (a.node Mo).oneArray a.V u)
    (hok : (r (8 * a.m ^ 2) (60 * a.V + 40)).Ok lim (a.fr + 8 * a.m ^ 2) d) :
    Meets lim (P₀ ++ R) pC3 d
      [(8 * a.m ^ 2 : ℕ), (60 * a.V + 40 : ℕ), a.fr, (a.fr + 8 * a.m ^ 2 : ℕ)] μ
      (T (8 * a.m ^ 2) (60 * a.V + 40)) fun res μ' =>
        res = flag (ConvOne (8 * a.m ^ 2) ((a.node Mo).oneArray a.V)) ∧
          Kept μ μ' (a.fr + 8 * a.m ^ 2) := by
  have hpos : 1 ≤ a.m ^ 2 := Nat.one_le_pow _ _ hm
  refine (hsol.meets R (⟨8 * a.m ^ 2, 60 * a.V + 40, a.fr,
    (List.range (8 * a.m ^ 2)).map fun u => (a.node Mo).oneArray a.V u⟩ : VecInst)
    (a.fr + 8 * a.m ^ 2) ⟨?_, ?_, by simp, ?_, ?_, le_rfl⟩ hok).mono le_rfl ?_
  · -- the length is positive
    change 1 ≤ 8 * a.m ^ 2
    omega
  · -- the bound is positive
    change 1 ≤ 60 * a.V + 40
    omega
  · -- the list stands at fr
    intro u hu
    simp [harr u (by simpa using hu)]
  · -- its entries are bounded
    intro e he
    obtain ⟨u, -, rfl⟩ := List.mem_map.1 he
    have := Node.abs_oneArray_le (ν := a.node Mo) hN.set₁.bdd hN.set₂.bdd hN.set₃.bdd u
    push_cast
    exact this
  · rintro _ μ' ⟨rfl, kept⟩
    exact ⟨flag_congr (conv_range_iff _ _), kept⟩

/-- **The node itself**: the modulus is computed, the array is written at the free pointer, and the
solver answers for it. -/
theorem nodesOwn_ends (C : NodesCtx lim P₀ R p pMod pArr pC3 pHeavy T r)
    (H : NodesPre lim r μ a Λ cx (f + 1) d) (hn : 1 ≤ a.n)
    (hMo : Mo = ChanHe.modulus (Nat.primesLE a.m) Λ a.X₁.set a.X₂.set a.X₃.set) (hM1 : 1 ≤ Mo)
    (hM : Mo ≤ a.m * a.m) {x : ℤ} :
    Ends lim (P₀ ++ R) d (nodesOwn pMod pArr pC3) ⟨frame (nodesLocals x a Λ cx []), μ⟩
      (47 + tModulus a.np a.X₁.len a.X₂.len a.X₃.len a.V +
        tNodeArray a.m a.X₁.len a.X₂.len a.X₃.len a.V + T (8 * a.m ^ 2) (60 * a.V + 40))
      fun σ' => ∃ (y : ℤ) (μ' : ℕ → ℤ), Kept μ μ' a.fr ∧
        σ' = ⟨frame (nodesLocals x a Λ cx [Mo, (8 * a.m ^ 2 : ℕ), (a.fr + 8 * a.m ^ 2 : ℕ), y,
          flag (ConvOne (8 * a.m ^ 2) ((a.node Mo).oneArray a.V))]), μ'⟩ := by
  have hfits := H.fits hn
  have hroom := hfits.room
  light_facts hfits
  have hsq : a.m ^ 2 = a.m * a.m := pow_two a.m
  have hnonneg : (0 : ℤ) ≤ (a.m : ℤ) * a.m := by positivity
  -- M := modulus(s₁, l₁, s₂, l₂, s₃, l₃, Λ, np, pr, cnt, fr)
  light_call (C.modulus a Λ μ H.mem (H.lam ▸ lam_le a.V) (d + 1) (modulusNeed_ok H.ok))
    with _ μ₁ ⟨rfl, kept₁⟩
  rw [← hMo]
  -- len := 8 * (m * m); fr' := fr + len
  light_set (8 * a.m ^ 2 : ℕ) using hsq
  light_set (a.fr + 8 * a.m ^ 2 : ℕ) using hsq
  -- nodeArray(M, s₁, l₁, s₂, l₂, s₃, l₃, V, m, fr, cnt, fr')
  light_call (C.array (a.push (8 * a.m ^ 2)) Mo a.fr μ₁ ((H.mem.kept kept₁).push .refl) hM1 hM
    ⟨le_rfl, Or.inr H.mem.set₁.below, Or.inr H.mem.set₂.below, Or.inr H.mem.set₃.below,
      Or.inr H.mem.envOk.belowCnt⟩ (d + 1) (nodeArrayNeed_ok H.ok))
    with y μ₂ ⟨harr, (kept₂ : KeptBut μ₁ μ₂ (a.fr + 8 * a.m ^ 2) a.fr (8 * a.m ^ 2))⟩
  -- a₀ := c3(len, 60 V + 40, fr, fr')
  light_call (c3_meets C.solver H.V_pos H.m_pos H.mem harr (solverNeed_ok H.ok))
    with _ μ₃ ⟨rfl, kept₃⟩
  exact ⟨y, μ₃, (kept₁.then kept₂ fun b hb => by omega).then kept₃ fun b hb => by omega, rfl⟩

/-- **The first child.**  Started in a memory μ that agrees below fr with the memory μ₀ in which the
procedure was called, the part leaves the number of heavy elements of the first set and the answer
for the child in HEAVY1 and ANS1, and changes no cell below fr.  x, y, z are the values of LEN, FR2,
RES, which are no longer used. -/
theorem nodesChild₁_ends (C : NodesCtx lim P₀ R p pMod pArr pC3 pHeavy T r)
    (ih : NodesSpecAt lim (P₀ ++ R) p T r f) (H : NodesPre lim r μ₀ a Λ cx (f + 1) d)
    (hn : 1 ≤ a.n) (kept : Kept μ₀ μ a.fr) (hM1 : 1 ≤ Mo) (hM : Mo ≤ a.m * a.m)
    {x y z a₀ : ℤ} :
    Ends lim (P₀ ++ R) d (nodesChild₁ p pHeavy)
      ⟨frame (nodesLocals (f + 1 : ℕ) a Λ cx [Mo, x, y, z, a₀]), μ⟩
      (25 + tHeavy a.X₁.len a.V + tNodes T a.n a.V a.m a.np ((a.child₁ Mo).calls Λ f))
      fun σ' => ∃ μ' : ℕ → ℤ, Kept μ₀ μ' a.fr ∧
        σ' = ⟨frame (nodesLocals (f + 1 : ℕ) a Λ cx [Mo, x, y, z, a₀,
          #(ChanHe.heavy a.X₁.set Mo), flag ((a.child₁ Mo).Yes Λ f)]), μ'⟩ := by
  have hfits := H.fits hn
  have hroom := hfits.room
  have hX := (H.mem.kept kept).set₁
  have hle := hX.le
  light_facts hfits
  -- h₁ := heavy(l₁, s₁, M, fr, cnt, fr + l₁)
  light_call (C.heavy (d + 1) (a.fr + a.X₁.len) _ _ _ _ a.fr _ _ _ μ
    ((hX.push .refl).bucket ((H.mem.kept kept).envOk.push .refl) hM1 hM)
    ⟨le_rfl, Or.inl hX.below, Or.inr H.mem.envOk.belowCnt⟩ (collNeed_ok H.ok hle hM))
    with _ μ₁ ⟨rfl, hset, kept₁⟩
  -- a₁ := nodes(F - 1, fr, h₁, s₂, l₂, s₃, l₃, cx, fr + l₁), where the local LEVELS holds f + 1
  light_call (ih (a.child₁ Mo) Λ cx μ₁ (d + 1) (H.child₁ kept kept₁ hset))
    with _ μ₂ ⟨rfl, (kept₂ : Kept μ₁ μ₂ (a.fr + a.X₁.len))⟩
  exact ⟨μ₂, (kept.then kept₁ fun b hb => by omega).then kept₂ fun b hb => by omega, rfl⟩

/-- **The second child**: as for the first, with HEAVY2 and ANS2. -/
theorem nodesChild₂_ends (C : NodesCtx lim P₀ R p pMod pArr pC3 pHeavy T r)
    (ih : NodesSpecAt lim (P₀ ++ R) p T r f) (H : NodesPre lim r μ₀ a Λ cx (f + 1) d)
    (hn : 1 ≤ a.n) (kept : Kept μ₀ μ a.fr) (hM1 : 1 ≤ Mo) (hM : Mo ≤ a.m * a.m)
    {x y z a₀ h₁ a₁ : ℤ} :
    Ends lim (P₀ ++ R) d (nodesChild₂ p pHeavy)
      ⟨frame (nodesLocals (f + 1 : ℕ) a Λ cx [Mo, x, y, z, a₀, h₁, a₁]), μ⟩
      (25 + tHeavy a.X₂.len a.V + tNodes T a.n a.V a.m a.np ((a.child₂ Mo).calls Λ f))
      fun σ' => ∃ μ' : ℕ → ℤ, Kept μ₀ μ' a.fr ∧
        σ' = ⟨frame (nodesLocals (f + 1 : ℕ) a Λ cx [Mo, x, y, z, a₀, h₁, a₁,
          #(ChanHe.heavy a.X₂.set Mo), flag ((a.child₂ Mo).Yes Λ f)]), μ'⟩ := by
  have hfits := H.fits hn
  have hroom := hfits.room
  have hX := (H.mem.kept kept).set₂
  have hle := hX.le
  light_facts hfits
  -- h₂ := heavy(l₂, s₂, M, fr, cnt, fr + l₂)
  light_call (C.heavy (d + 1) (a.fr + a.X₂.len) _ _ _ _ a.fr _ _ _ μ
    ((hX.push .refl).bucket ((H.mem.kept kept).envOk.push .refl) hM1 hM)
    ⟨le_rfl, Or.inl hX.below, Or.inr H.mem.envOk.belowCnt⟩ (collNeed_ok H.ok hle hM))
    with _ μ₁ ⟨rfl, hset, kept₁⟩
  -- a₂ := nodes(F - 1, s₁, l₁, fr, h₂, s₃, l₃, cx, fr + l₂), where the local LEVELS holds f + 1
  light_call (ih (a.child₂ Mo) Λ cx μ₁ (d + 1) (H.child₂ kept kept₁ hset))
    with _ μ₂ ⟨rfl, (kept₂ : Kept μ₁ μ₂ (a.fr + a.X₂.len))⟩
  exact ⟨μ₂, (kept.then kept₁ fun b hb => by omega).then kept₂ fun b hb => by omega, rfl⟩

/-- **The third child**: as for the first, with HEAVY3 and ANS3. -/
theorem nodesChild₃_ends (C : NodesCtx lim P₀ R p pMod pArr pC3 pHeavy T r)
    (ih : NodesSpecAt lim (P₀ ++ R) p T r f) (H : NodesPre lim r μ₀ a Λ cx (f + 1) d)
    (hn : 1 ≤ a.n) (kept : Kept μ₀ μ a.fr) (hM1 : 1 ≤ Mo) (hM : Mo ≤ a.m * a.m)
    {x y z a₀ h₁ a₁ h₂ a₂ : ℤ} :
    Ends lim (P₀ ++ R) d (nodesChild₃ p pHeavy)
      ⟨frame (nodesLocals (f + 1 : ℕ) a Λ cx [Mo, x, y, z, a₀, h₁, a₁, h₂, a₂]), μ⟩
      (25 + tHeavy a.X₃.len a.V + tNodes T a.n a.V a.m a.np ((a.child₃ Mo).calls Λ f))
      fun σ' => ∃ μ' : ℕ → ℤ, Kept μ₀ μ' a.fr ∧
        σ' = ⟨frame (nodesLocals (f + 1 : ℕ) a Λ cx [Mo, x, y, z, a₀, h₁, a₁, h₂, a₂,
          #(ChanHe.heavy a.X₃.set Mo), flag ((a.child₃ Mo).Yes Λ f)]), μ'⟩ := by
  have hfits := H.fits hn
  have hroom := hfits.room
  have hX := (H.mem.kept kept).set₃
  have hle := hX.le
  light_facts hfits
  -- h₃ := heavy(l₃, s₃, M, fr, cnt, fr + l₃)
  light_call (C.heavy (d + 1) (a.fr + a.X₃.len) _ _ _ _ a.fr _ _ _ μ
    ((hX.push .refl).bucket ((H.mem.kept kept).envOk.push .refl) hM1 hM)
    ⟨le_rfl, Or.inl hX.below, Or.inr H.mem.envOk.belowCnt⟩ (collNeed_ok H.ok hle hM))
    with _ μ₁ ⟨rfl, hset, kept₁⟩
  -- a₃ := nodes(F - 1, s₁, l₁, s₂, l₂, fr, h₃, cx, fr + l₃), where the local LEVELS holds f + 1
  light_call (ih (a.child₃ Mo) Λ cx μ₁ (d + 1) (H.child₃ kept kept₁ hset))
    with _ μ₂ ⟨rfl, (kept₂ : Kept μ₁ μ₂ (a.fr + a.X₃.len))⟩
  exact ⟨μ₂, (kept.then kept₁ fun b hb => by omega).then kept₂ fun b hb => by omega, rfl⟩

/-- **The answer** is yes if one of the four answers is.  The lemma is stated for arbitrary locals,
so that the 26 values need not be listed; for a state that is written as a list, hloc holds by
definition and determines the four statements. -/
theorem nodesAnswer_ends {loc : ℕ → ℤ} {R₀ R₁ R₂ R₃ : Prop} (hword : (4 : ℤ) ≤ lim.word)
    (hloc : loc NodesLocals.ANS0 = flag R₀ ∧ loc NodesLocals.ANS1 = flag R₁ ∧
      loc NodesLocals.ANS2 = flag R₂ ∧ loc NodesLocals.ANS3 = flag R₃ := by
      exact ⟨rfl, rfl, rfl, rfl⟩) :
    Ends lim P d nodesAnswer ⟨loc, μ⟩ 12 fun σ' =>
      σ'.loc 0 = flag (R₀ ∨ R₁ ∨ R₂ ∨ R₃) ∧ σ'.mem = μ := by
  obtain ⟨e₀, e₁, e₂, e₃⟩ := hloc
  have f₀ := flag_mem R₀
  have f₁ := flag_mem R₁
  have f₂ := flag_mem R₂
  have f₃ := flag_mem R₃
  unfold nodesAnswer
  -- if 0 < a₀ + a₁ + a₂ + a₃ then return 1 else return 0
  refine Ends.iteLast (fun hyes => ?_) (fun hno => ?_) (by light_side [e₀, e₁, e₂, e₃])
  · have hpos : 0 < flag R₀ + flag R₁ + flag R₂ + flag R₃ := by simpa [e₀, e₁, e₂, e₃] using hyes
    exact Ends.setLast ⟨by simp [flag_of ((flag_sum_pos _ _ _ _).1 hpos)], rfl⟩ (by simp; omega)
  · have hzero : ¬ 0 < flag R₀ + flag R₁ + flag R₂ + flag R₃ := by
      simpa [e₀, e₁, e₂, e₃] using hno
    exact Ends.setLast ⟨by simp [flag_of_not fun h => hzero ((flag_sum_pos _ _ _ _).2 h)], rfl⟩
      (by simp; omega)

/-- The time of a node: its own work and the three subtrees.  The 178 steps are
28 + 47 + 3 · 25 + 12 for the parts of nodesMain and 16 for the four tests of nodesBody. -/
theorem tNodes_succ_le (hN : NodeMem μ a) (hS : ¬ (a.X₁.set = ∅ ∨ a.X₂.set = ∅ ∨ a.X₃.set = ∅))
    (hMo : Mo = ChanHe.modulus (Nat.primesLE a.m) Λ a.X₁.set a.X₂.set a.X₃.set) :
    178 + tModulus a.np a.X₁.len a.X₂.len a.X₃.len a.V +
      tNodeArray a.m a.X₁.len a.X₂.len a.X₃.len a.V + T (8 * a.m ^ 2) (60 * a.V + 40) +
      tHeavy a.X₁.len a.V + tHeavy a.X₂.len a.V + tHeavy a.X₃.len a.V +
      tNodes T a.n a.V a.m a.np ((a.child₁ Mo).calls Λ f) +
      tNodes T a.n a.V a.m a.np ((a.child₂ Mo).calls Λ f) +
      tNodes T a.n a.V a.m a.np ((a.child₃ Mo).calls Λ f)
    ≤ tNodes T a.n a.V a.m a.np (a.calls Λ (f + 1)) := by
  have hmod := tModulus_mono hN.set₁.le hN.set₂.le hN.set₃.le a.np a.V
  have harr := tNodeArray_mono hN.set₁.le hN.set₂.le hN.set₃.le a.m a.V
  have hheavy₁ := tHeavy_mono hN.set₁.le a.V
  have hheavy₂ := tHeavy_mono hN.set₂.le a.V
  have hheavy₃ := tHeavy_mono hN.set₃.le a.V
  have hcalls : a.calls Λ (f + 1) =
      1 + ((a.child₁ Mo).calls Λ f + (a.child₂ Mo).calls Λ f + (a.child₃ Mo).calls Λ f) := by
    simp [NodeArgs.calls, treeCalls, if_neg hS, ← hMo]
  rw [hcalls]
  generalize (a.child₁ Mo).calls Λ f = c₁
  generalize (a.child₂ Mo).calls Λ f = c₂
  generalize (a.child₃ Mo).calls Λ f = c₃
  simp only [tNodes]
  have hnode : tNode T a.n a.V a.m a.np = tModulus a.np a.n a.n a.n a.V +
      tNodeArray a.m a.n a.n a.n a.V + T (8 * a.m ^ 2) (60 * a.V + 40) + 3 * tHeavy a.n a.V +
      300 := rfl
  rw [show (1 + (c₁ + c₂ + c₃)) * (tNode T a.n a.V a.m a.np + 60) =
    (tNode T a.n a.V a.m a.np + 60) + c₁ * (tNode T a.n a.V a.m a.np + 60) +
    c₂ * (tNode T a.n a.V a.m a.np + 60) + c₃ * (tNode T a.n a.V a.m a.np + 60) by ring]
  omega

/-- The nodes of a tree with a nonempty root: the root and the nodes of the three subtrees. -/
theorem NodeArgs.yes_succ (hS : ¬ (a.X₁.set = ∅ ∨ a.X₂.set = ∅ ∨ a.X₃.set = ∅))
    (hMo : Mo = ChanHe.modulus (Nat.primesLE a.m) Λ a.X₁.set a.X₂.set a.X₃.set) :
    a.Yes Λ (f + 1) ↔ ConvOne (8 * a.m ^ 2) ((a.node Mo).oneArray a.V) ∨
      (a.child₁ Mo).Yes Λ f ∨ (a.child₂ Mo).Yes Λ f ∨ (a.child₃ Mo).Yes Λ f := by
  simp only [NodeArgs.Yes, TreeYes, NodeArgs.child₁, NodeArgs.child₂, NodeArgs.child₃, Slot.heavy,
    Env.push, nodes, if_neg hS, ← hMo, List.mem_cons, List.mem_append, or_and_right, exists_or,
    exists_eq_left, or_assoc]

/-- **A triple of nonempty sets with at least one level to go**: the parts, one after the other.
The four tests of nodesBody have taken 16 steps. -/
theorem nodesMain_ends (C : NodesCtx lim P₀ R p pMod pArr pC3 pHeavy T r)
    (ih : NodesSpecAt lim (P₀ ++ R) p T r f) (H : NodesPre lim r μ a Λ cx (f + 1) d)
    (hS : ¬ (a.X₁.set = ∅ ∨ a.X₂.set = ∅ ∨ a.X₃.set = ∅)) (hn : 1 ≤ a.n) :
    Ends lim (P₀ ++ R) d (nodesMain p pMod pArr pC3 pHeavy)
      ⟨frame (((f + 1 : ℕ) : ℤ) :: a.sets ++ [(cx : ℤ), a.fr]), μ⟩
      (tNodes T a.n a.V a.m a.np (a.calls Λ (f + 1)) - 16) fun σ' =>
      σ'.loc 0 = flag (a.Yes Λ (f + 1)) ∧ Kept μ σ'.mem a.fr := by
  obtain ⟨Mo, hMo⟩ :
      ∃ Mo, Mo = ChanHe.modulus (Nat.primesLE a.m) Λ a.X₁.set a.X₂.set a.X₃.set := ⟨_, rfl⟩
  obtain ⟨hM1, hM⟩ : 1 ≤ Mo ∧ Mo ≤ a.m * a.m := by
    have := modulus_bounds H.primes (fun q hq => Nat.prime_of_mem_primesLE hq)
      (fun q hq => Nat.le_of_mem_primesLE hq) H.mem.set₁.bdd H.mem.set₂.bdd H.mem.set₃.bdd
    rwa [← H.lam, ← hMo, pow_two] at this
  have htime := tNodes_succ_le (T := T) (f := f) H.mem hS hMo
  have hfits := H.fits hn
  have hroom := hfits.room
  light_facts H hfits
  rw [flag_congr (NodeArgs.yes_succ hS hMo)]
  -- the parameters
  light_piece (nodesParams_ends H.ctx (by omega) hfits.space_le) with _ rfl
  -- the node itself
  light_piece (nodesOwn_ends C H hn hMo hM1 hM) with _ ⟨x, μ₁, kept₁, rfl⟩
  -- the three children
  light_piece (nodesChild₁_ends C ih H hn kept₁ hM1 hM) with _ ⟨μ₂, kept₂, rfl⟩
  light_piece (nodesChild₂_ends C ih H hn kept₂ hM1 hM) with _ ⟨μ₃, kept₃, rfl⟩
  light_piece (nodesChild₃_ends C ih H hn kept₃ hM1 hM) with _ ⟨μ₄, kept₄, rfl⟩
  -- the answer
  light_piece (nodesAnswer_ends (by omega)) with _ ⟨hres, hmem⟩
  exact ⟨hres, hmem ▸ kept₄⟩

end parts

/-- **The recursion tree**: the procedure meets its specification. -/
theorem nodes_spec {P₀ R : Program} {p pMod pArr pC3 pHeavy : ℕ} {T : ℕ → ℕ → ℕ}
    {r : ℕ → ℕ → Need} (C : NodesCtx lim P₀ R p pMod pArr pC3 pHeavy T r) :
    NodesSpec lim (P₀ ++ R) p T r := by
  intro f
  induction f with
  | zero =>
    intro a Λ cx μ d H
    have hzero : (0 : ℤ) ≤ lim.word := le_trans (by positivity) H.ok.space
    -- if f = 0 then return 0
    refine .of_body C.self (Ends.iteLast (fun _ => ?_) (fun h => absurd h (by simp))
      (hT := by simp [tNodes, treeCalls]))
    exact Ends.setTo 0 ⟨by simp [flag_of_not, TreeYes, nodes], .refl⟩
      (hT := by simp [tNodes, treeCalls])
  | succ f ih =>
    intro a Λ cx μ d H
    have hzero : (0 : ℤ) ≤ lim.word := le_trans (by positivity) H.ok.space
    have htime : 60 ≤ tNodes T a.n a.V a.m a.np (a.calls Λ (f + 1)) :=
      le_trans (by omega) (Nat.le_mul_of_pos_left _ (one_le_treeCalls _ _ _ _ _ _))
    -- A triple with an empty set has no node.
    have hempty : (a.X₁.set = ∅ ∨ a.X₂.set = ∅ ∨ a.X₃.set = ∅) → ∀ T', 2 ≤ T' →
        Ends lim (P₀ ++ R) d (.set 0 (k 0))
          ⟨frame (((f + 1 : ℕ) : ℤ) :: a.sets ++ [(cx : ℤ), a.fr]), μ⟩ T' fun σ' =>
          σ'.loc 0 = flag (a.Yes Λ (f + 1)) ∧ Kept μ σ'.mem a.fr := fun h T' hT' =>
      Ends.setTo 0 ⟨by simp [flag_of_not, TreeYes, nodes, h], .refl⟩
    -- if f = 0, l₁ = 0, l₂ = 0 or l₃ = 0 then return 0
    refine .of_body C.self (Ends.iteLast (fun h => absurd h (by simp; omega)) fun _ => ?_)
    refine Ends.iteLast (fun h => ?_) fun h₁ => ?_
    · exact hempty (Or.inl (H.mem.set₁.set.eq_empty (by simpa using h))) _ (by light_time)
    refine Ends.iteLast (fun h => ?_) fun h₂ => ?_
    · exact hempty (Or.inr (Or.inl (H.mem.set₂.set.eq_empty (by simpa using h)))) _
        (by light_time)
    refine Ends.iteLast (fun h => ?_) fun h₃ => ?_
    · exact hempty (Or.inr (Or.inr (H.mem.set₃.set.eq_empty (by simpa using h)))) _
        (by light_time)
    have hl₁ : a.X₁.len ≠ 0 := by simpa using h₁
    have hS : ¬ (a.X₁.set = ∅ ∨ a.X₂.set = ∅ ∨ a.X₃.set = ∅) := by
      rintro (h | h | h)
      · exact hl₁ (by rw [← H.mem.set₁.set.card, h, Finset.card_empty])
      · exact h₂ (by simp [← H.mem.set₂.set.card, h])
      · exact h₃ (by simp [← H.mem.set₃.set.card, h])
    light_piece (nodesMain_ends C ih H hS (by have := H.mem.set₁.le; omega))

end Light.Sec3.ChanHe

end
end

section

/-!
# 3SUM from Convolution-3SUM: the time and the need of the host

The host s3(n, U, x, fr) has a parameter `κ` (a natural number, fixed with the program): it first
replaces the bound `U` by `max U (n^κ)`. So on all inputs with `U ≤ n^κ` it asks the
Convolution-3SUM solver for instances of one and the same length and bound, `8 m²` and
`120 n^κ + 40` with `m = mPar n (2 n^κ)`. (A running time `T N B` of an arbitrary solver need not be
monotone in `N`.)

The time is split into the host's own work and the number of calls of the solver. This file has the
definitions and one identity (`tNodes_eq`); the arithmetic (`claim_CH20_Theorem_5_1_of_host`) starts
from them.
-/

@[expose] public section

namespace Light.Sec3.ChanHe

open ThreeSumApsp ThreeSumApsp.ChanHe Finset

/-- An upper bound on the number of calls of the recursive procedure for one three-set input. -/
def callsB (n : ℕ) : ℕ := 2 * 3 ^ fuel n

/-- The cost of one call of the recursive procedure without the call of the solver. -/
def nodeOwn (n V m np : ℕ) : ℕ := tModulus np n n n V + tNodeArray m n n n V + 3 * tHeavy n V + 360

/-- The time of the recursive procedure, split into its own work and the calls of the solver. -/
theorem tNodes_eq (T : ℕ → ℕ → ℕ) (n V m np calls : ℕ) :
    tNodes T n V m np calls = calls * (nodeOwn n V m np + T (8 * m ^ 2) (60 * V + 40)) := by
  unfold tNodes tNode nodeOwn
  ring

/-- The time of params: four logarithms and a square root. -/
def tParams (n V : ℕ) : ℕ :=
  tLog2 (2 * V) + (18 * Nat.sqrt n + 12) + tLog2 (wPar n V + 1) + tLog2 n +
    (tLog2 (Nat.log 2 n + 2) + 30) + 160

/-- The time of prep: primes, count table, a copy, sorting, distinct values, binary digits. -/
def tPrep (n Λ m : ℕ) : ℕ :=
  tPrimes m + (13 * (m * m) + 6) + (16 * n + 6) + tSort n + tDistinct n + tBits n Λ + 240

/-- The time of params and prep. -/
def tSetup (n V : ℕ) : ℕ := tParams n V + tPrep n (Lam V) (mPar n V)

/-- The number of three-set inputs. -/
def inputsB (V : ℕ) : ℕ := 2 * Lam V ^ 2 + 2

/-- The number of calls of the solver, for the bound `V = 2U`. -/
def coreCalls (n V : ℕ) : ℕ := inputsB V * callsB n

/-- The host's own work, for the bound `V = 2U`. -/
def coreOwn (n V : ℕ) : ℕ :=
  tSetup n V + inputsB V * (callsB n * nodeOwn n V (mPar n V) #(Nat.primesLE (mPar n V)) + 3 *
    tPick n + 300) + tTwice n + tZeroThree n + 400

/-- The time of the host after the bound has been fixed. -/
def coreTime (T : ℕ → ℕ → ℕ) (n V : ℕ) : ℕ :=
  coreOwn n V + coreCalls n V * T (8 * mPar n V ^ 2) (60 * V + 40)

/-- **The time of the host.** -/
def chTime (κ : ℕ) (T : ℕ → ℕ → ℕ) (n U : ℕ) : ℕ := 20 * κ + 40 + coreTime T n (2 * max U (n ^ κ))

/-- The cells of the host's own arrays: the block of parameters, the primes, the count table, the
sorted copy, values and multiplicities, the binary digits, three sets for a splitting, the doubles,
and one cell for the set {0}. -/
def coreCells (n V : ℕ) : ℕ := 6 + mPar n V + mPar n V * mPar n V + 7 * n + n * Lam V + 1

/-- The need of the host after the bound has been fixed. -/
def coreNeed (r : ℕ → ℕ → Need) (n V : ℕ) : Need :=
  ⟨(nodesNeed r n V (mPar n V) (fuel n)).word + 8 * (mPar n V + 1) ^ 2 + 8 * V + 4 * n + 64,
    coreCells n V + (nodesNeed r n V (mPar n V) (fuel n)).cells + mPar n V + n + Lam V + 8,
    (nodesNeed r n V (mPar n V) (fuel n)).depth + Nat.log 2 n + 6⟩

/-- **The need of the host.** -/
def chNeed (κ : ℕ) (r : ℕ → ℕ → Need) (n U : ℕ) : Need :=
  ⟨(coreNeed r n (2 * max U (n ^ κ))).word + 2 * n ^ κ + 2 * U,
    (coreNeed r n (2 * max U (n ^ κ))).cells,
    (coreNeed r n (2 * max U (n ^ κ))).depth + 1⟩

end Light.Sec3.ChanHe

end
end

section

/-!
# The reduction from 3SUM to Convolution-3SUM: the modulus of a node

For Theorem 21(a).  The modulus of a node of the recursion tree of
[CH20, Theorem 5.1] is the product of two primes up to m: p₁ is the least prime q such that the
three sets have few colliding pairs modulo q (`firstP`), and p₂ the least prime q such that few of
these pairs still collide modulo p₁ q (`secondP`).

* search(mult, s₁, l₁, s₂, l₂, s₃, l₃, b₁, b₂, b₃, np, pr, cnt, fr) runs through the primes q in
  ascending order and returns the first one for which each of the three sets has at most bᵢ / np
  colliding pairs modulo mult · q (`Good`), and 1 if there is none (`search_spec`).  It always runs
  through all candidates.  A round (`searchRound_ends`) makes three tests (`check_ends`,
  `searchChecks_ends`) and records the candidate; that the first good element of the sorted list is
  the least good element of the set is `pick_filter`.
* modulus calls search twice, as in the definitions of the two primes, with three calls of coll in
  between, and returns the product; if there is no prime at all it returns 1 (`modulus_spec`).
-/

@[expose] public section

namespace Light.Sec3.ChanHe

open ThreeSumApsp ThreeSumApsp.ChanHe Finset

variable {lim : Limits} {P : Program}

namespace FirstGood

/-! ## The least good element of a set is the first good element of its sorted list -/

/-- The first good element of a list, and 0 if there is none. -/
def hit (good : ℕ → Prop) [DecidablePred good] (l : List ℕ) : ℕ :=
  (l.find? fun q => decide (good q)).getD 0

variable {good : ℕ → Prop} [DecidablePred good]

/-- One more candidate: it counts if it is good and no earlier one was. -/
theorem hit_snoc {l : List ℕ} (hl : ∀ x ∈ l, x ≠ 0) (q : ℕ) :
    hit good (l ++ [q]) = if hit good l = 0 then (if good q then q else 0) else hit good l := by
  unfold hit
  rw [List.find?_append]
  cases h : l.find? fun q => decide (good q) with
  | none =>
    by_cases hq : good q <;> simp [hq]
  | some x =>
    have hx : x ≠ 0 := hl x (List.mem_of_find?_eq_some h)
    simp [hx]

/-- The first good element among the first t + 1 elements of a list. -/
theorem hit_take_succ {l : List ℕ} (hl : ∀ x ∈ l, x ≠ 0) {t : ℕ} (ht : t < l.length) :
    hit good (l.take (t + 1)) = if hit good (l.take t) = 0 then (if good l[t] then l[t] else 0)
      else hit good (l.take t) := by
  rw [List.take_succ_eq_append_getElem ht, hit_snoc fun x hx => hl x (List.mem_of_mem_take hx)]

/-- The least good element of a set of positive numbers, from its sorted list. -/
theorem pick_filter (Q : Finset ℕ) (h0 : ∀ q ∈ Q, q ≠ 0) :
    pick {q ∈ Q | good q}
      = if hit good (Q.sort (· ≤ ·)) = 0 then 1 else hit good (Q.sort (· ≤ ·)) := by
  unfold hit
  cases h : (Q.sort (· ≤ ·)).find? (fun q => decide (good q)) with
  | none =>
    have hempty : ({q ∈ Q | good q} : Finset ℕ) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro q hq
      simpa using List.find?_eq_none.1 h q ((Finset.mem_sort _).2 hq)
    simp [pick, hempty]
  | some x =>
    obtain ⟨hx, as, bs, hl, has⟩ := List.find?_eq_some_iff_append.1 h
    have hxQ : x ∈ Q := (Finset.mem_sort (· ≤ ·)).1 (by rw [hl]; simp)
    have hgood : good x := by simpa using hx
    have hmem : x ∈ ({q ∈ Q | good q} : Finset ℕ) := by simp [hxQ, hgood]
    have hne : ({q ∈ Q | good q} : Finset ℕ).Nonempty := ⟨x, hmem⟩
    have hsorted := Finset.pairwise_sort Q (· ≤ ·)
    rw [hl, List.pairwise_append] at hsorted
    have hmin : ({q ∈ Q | good q} : Finset ℕ).min' hne = x := by
      apply le_antisymm (Finset.min'_le _ _ hmem)
      apply Finset.le_min'
      intro y hy
      obtain ⟨hyQ, hyg⟩ := Finset.mem_filter.1 hy
      have hyl : y ∈ as ++ x :: bs := by
        rw [← hl]
        exact (Finset.mem_sort _).2 hyQ
      rcases List.mem_append.1 hyl with hbefore | hfrom
      · exact absurd hyg (by simpa using has y hbefore)
      · rcases List.mem_cons.1 hfrom with rfl | hafter
        · exact le_rfl
        · exact (List.pairwise_cons.1 hsorted.2.1).1 y hafter
    simp [pick, hne, hmin, h0 x hxQ]

/-- The least element of a set of primes up to m, or 1, lies between 1 and m. -/
theorem pick_bounds {m : ℕ} (hm : 1 ≤ m) {T : Finset ℕ} (hT : T ⊆ Nat.primesLE m) :
    1 ≤ pick T ∧ pick T ≤ m := by
  unfold pick
  split_ifs with h
  · have := Nat.mem_primesLE.1 (hT (Finset.min'_mem T h))
    exact ⟨this.2.one_le, this.1⟩
  · exact ⟨le_rfl, hm⟩

end FirstGood

open FirstGood

/-! ## One test of a candidate -/

namespace Search

/-- The local variables of search: the arguments mult, s₁, l₁, s₂, l₂, s₃, l₃, b₁, b₂, b₃, np, pr,
cnt, fr; the number of the candidate; the first good candidate found so far (0 if none); the modulus
mult · q; a number of colliding pairs; and whether the candidate has passed all tests so far.  Local
0 also takes the result. -/
abbrev Mult : ℕ := 0
@[inherit_doc Mult] abbrev Result : ℕ := 0
@[inherit_doc Mult] abbrev Set1 : ℕ := 1
@[inherit_doc Mult] abbrev Len1 : ℕ := 2
@[inherit_doc Mult] abbrev Set2 : ℕ := 3
@[inherit_doc Mult] abbrev Len2 : ℕ := 4
@[inherit_doc Mult] abbrev Set3 : ℕ := 5
@[inherit_doc Mult] abbrev Len3 : ℕ := 6
@[inherit_doc Mult] abbrev Bound1 : ℕ := 7
@[inherit_doc Mult] abbrev Bound2 : ℕ := 8
@[inherit_doc Mult] abbrev Bound3 : ℕ := 9
@[inherit_doc Mult] abbrev NumPrimes : ℕ := 10
@[inherit_doc Mult] abbrev Primes : ℕ := 11
@[inherit_doc Mult] abbrev Count : ℕ := 12
@[inherit_doc Mult] abbrev Free : ℕ := 13
@[inherit_doc Mult] abbrev Idx : ℕ := 14
@[inherit_doc Mult] abbrev Found : ℕ := 15
@[inherit_doc Mult] abbrev Modulus : ℕ := 16
@[inherit_doc Mult] abbrev Pairs : ℕ := 17
@[inherit_doc Mult] abbrev Passed : ℕ := 18

end Search

open Search in
/-- One test: pairs := coll(len, s, modulus, cnt, fr); if b < pairs * np then passed := 0.  The set
has its length in local xl and its address in local xs, and the bound b is in local xb. -/
def checkStmt (pColl xl xs xb : ℕ) : Stmt :=
  .call pColl [v xl, v xs, v Modulus, v Count, v Free] Pairs ;;
  .ite (v xb <' v Pairs *' v NumPrimes) (.set Passed (k 0)) .skip

/-- **One test** leaves the number of colliding pairs in the local Pairs, and puts 0 in the local
Passed if it is too large.  The locals are arbitrary, since the test is made for each of
the three sets; hloc says what the test reads, and for a state that is written as a list it holds by
definition.  The bound must not stand in Pairs, which the call overwrites (hxb). -/
theorem check_ends {pColl : ℕ} (hColl : CollSpec lim P pColl)
    {d fr V Mo s len cnt cap np b xl xs xb : ℕ} {S : Finset ℤ} {loc μ : ℕ → ℤ}
    (hB : BucketMem μ fr V Mo s len cnt cap S) (hok : (collNeed len V Mo).Ok lim fr (d + 1))
    (hprod : (len : ℤ) ^ 2 * np ≤ lim.word) (hxb : xb ≠ Search.Pairs := by decide)
    (hloc : loc xl = len ∧ loc xs = s ∧ loc xb = b ∧ loc Search.Modulus = Mo ∧
      loc Search.Count = cnt ∧ loc Search.Free = fr ∧ loc Search.NumPrimes = np := by
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) :
    Ends lim P d (checkStmt pColl xl xs xb) ⟨loc, μ⟩ (15 + tColl len V) fun σ' =>
      ∃ μ', Kept μ μ' fr ∧ σ' = ⟨updateLocals loc [(Search.Pairs, (coll S Mo : ℤ)),
        (Search.Passed, if coll S Mo * np ≤ b then loc Search.Passed else 0)], μ'⟩ := by
  obtain ⟨el, es, eb, emod, ecnt, efr, enp⟩ := hloc
  have hdepth := hok.depth
  have hcoll : (coll S Mo : ℤ) * np ≤ lim.word := by
    have hsq : coll S Mo ≤ len ^ 2 := hB.set.card ▸ coll_le_sq S Mo
    exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hsq) (by positivity)) hprod
  have hnonneg : (0 : ℤ) ≤ (coll S Mo : ℤ) * np := by positivity
  simp only [checkStmt, Search.Modulus, Search.Count, Search.Free, Search.Pairs, Search.NumPrimes,
    Search.Passed]
  -- pairs := coll(len, s, modulus, cnt, fr)
  refine Ends.callThen (hColl (d + 1) fr V Mo s len cnt cap S μ hB hok) ?_
    (by simp [el, es, emod, ecnt, efr])
  rintro _ μ' ⟨rfl, kept⟩
  -- if b < pairs * np
  refine Ends.iteLast (fun hlarge => ?_) (fun hsmall => ?_) (by simp [enp]; omega)
  · -- passed := 0
    have hlarge' : ¬ coll S Mo * np ≤ b := fun h => by
      have hlt : (b : ℤ) < (coll S Mo : ℤ) * np := by simpa [hxb, eb, enp] using hlarge
      have hle : ((coll S Mo * np : ℕ) : ℤ) ≤ b := by exact_mod_cast h
      push_cast at hle
      omega
    exact Ends.setLast ⟨μ', kept, by simp [if_neg hlarge']⟩ (by simp; omega)
  · have hsmall' : coll S Mo * np ≤ b := by
      have hnlt : ¬ (b : ℤ) < (coll S Mo : ℤ) * np := by simpa [hxb, eb, enp] using hsmall
      exact_mod_cast not_lt.1 hnlt
    refine Ends.skip ⟨μ', kept, ?_⟩
    rw [if_pos hsmall', updateLocals, updateLocals, updateLocals,
      show loc Search.Passed = Function.update loc Search.Pairs
        (coll S Mo : ℤ) Search.Passed by simp,
      Function.update_eq_self]

/-! ## The search -/

open Search in
/-- The three tests of a candidate. -/
def searchChecks (pColl : ℕ) : Stmt :=
  checkStmt pColl Len1 Set1 Bound1 ;;
  checkStmt pColl Len2 Set2 Bound2 ;;
  checkStmt pColl Len3 Set3 Bound3

open Search in
/-- The candidate is recorded: if passed = 1 and found = 0 then found := mem[pr + t]. -/
def searchRecord : Stmt :=
  .ite (v Passed =' k 1) (.ite (v Found =' k 0) (.set Found (M (v Primes +' v Idx))) .skip) .skip

open Search in
/-- A round of search, for candidate number t: modulus := mult * mem[pr + t]; passed := 1; the three
tests; the candidate is recorded. -/
def searchRound (pColl : ℕ) : Stmt :=
  .set Modulus (v Mult *' M (v Primes +' v Idx)) ;;
  .set Passed (k 1) ;;
  searchChecks pColl ;;
  searchRecord

open Search in
/-- search(mult, s₁, l₁, s₂, l₂, s₃, l₃, b₁, b₂, b₃, np, pr, cnt, fr): found := 0; a round for each
t < np; return found, or 1 if found = 0. -/
def searchBody (pColl : ℕ) : Stmt :=
  .set Found (k 0) ;;
  .for Idx (v NumPrimes) (searchRound pColl) ;;
  .ite (v Found =' k 0) (.set Result (k 1)) (.set Result (v Found))

section search

variable {d pColl : ℕ} {x : SearchArgs} {μ : ℕ → ℤ}

/-- There are at most m² + 1 primes up to m.  (This is the shape y ≤ M + 1 that `mul_le_word` asks
for, with M = m².) -/
theorem Env.Ok.np_le {e : Env} (h : e.Ok μ) : e.np ≤ e.m * e.m + 1 := by
  have hcard := h.primes.1 ▸ Nat.card_primesLE_le e.m
  have hsq := Nat.le_mul_self e.m
  omega

/-- What is allowed for search covers what coll needs one level of calls further down. -/
theorem collNeed_ok_of_search {fr n V m l Mo : ℕ} (hok : (searchNeed n V m).Ok lim fr d)
    (hl : l ≤ n) (hMo : Mo ≤ m * m) : (collNeed l V Mo).Ok lim fr (d + 1) :=
  hok.mono (wordNeed_mono hl hMo) (by simp only [collNeed, searchNeed]; omega)
    (by simp only [collNeed, searchNeed]; omega)

/-- The time of the three tests of a candidate. -/
def tChecks (x : SearchArgs) : ℕ :=
  45 + (tColl x.X₁.len x.V + tColl x.X₂.len x.V + tColl x.X₃.len x.V)

/-- **The three tests** leave 1 in the local Passed if the candidate is good, and 0 if not. -/
theorem searchChecks_ends (hColl : CollSpec lim P pColl) (hN : NodeMem μ x.toNodeArgs)
    (hok : (searchNeed x.n x.V x.m).Ok lim x.fr d) {q t found : ℕ} {c : ℤ}
    (hM1 : 1 ≤ x.mult * q) (hM : x.mult * q ≤ x.m * x.m) :
    Ends lim P d (searchChecks pColl)
      ⟨frame (x.vals ++ [(t : ℤ), found, (x.mult * q : ℕ), c, 1]), μ⟩ (tChecks x) fun σ' =>
      ∃ (c' : ℤ) (μ' : ℕ → ℤ), Kept μ μ' x.fr ∧ σ' = ⟨frame (x.vals ++
        [(t : ℤ), found, (x.mult * q : ℕ), c', if x.Good q then 1 else 0]), μ'⟩ := by
  have hprod : ∀ l ≤ x.n, (l : ℤ) ^ 2 * x.np ≤ lim.word := fun l hl => by
    simpa using mul_le_word (x := l ^ 2) (z := 1) hok.word (Nat.pow_le_pow_left (by omega) 2)
      hN.envOk.np_le (by omega)
  unfold tChecks
  -- the first set
  light_piece (check_ends hColl (hN.set₁.bucket hN.envOk hM1 hM)
    (collNeed_ok_of_search hok hN.set₁.le hM) (hprod _ hN.set₁.le)) with _ ⟨μ₁, kept₁, rfl⟩
  have hN₁ := hN.kept kept₁
  -- the second set
  light_piece (check_ends hColl (hN₁.set₂.bucket hN₁.envOk hM1 hM)
    (collNeed_ok_of_search hok hN.set₂.le hM) (hprod _ hN.set₂.le)) with _ ⟨μ₂, kept₂, rfl⟩
  have hN₂ := hN₁.kept kept₂
  -- the third set
  light_piece (check_ends hColl (hN₂.set₃.bucket hN₂.envOk hM1 hM)
    (collNeed_ok_of_search hok hN.set₃.le hM) (hprod _ hN.set₃.le)) with _ ⟨μ₃, kept₃, rfl⟩
  refine ⟨coll x.X₃.set (x.mult * q), μ₃, kept₁.trans (kept₂.trans kept₃), ?_⟩
  by_cases h₁ : coll x.X₁.set (x.mult * q) * x.np ≤ x.b₁ <;>
    by_cases h₂ : coll x.X₂.set (x.mult * q) * x.np ≤ x.b₂ <;>
    by_cases h₃ : coll x.X₃.set (x.mult * q) * x.np ≤ x.b₃ <;>
    simp [update_frame_setLocal, SearchArgs.Good, h₁, h₂, h₃]

/-- The candidates of search: the primes up to m, in ascending order. -/
abbrev SearchArgs.candidates (x : SearchArgs) : List ℕ := (Nat.primesLE x.m).sort (· ≤ ·)

/-- The state before candidate number t is tested: the local Found holds the first good candidate
among the first t (0 if there is none), the locals Modulus, Pairs and Passed hold anything, and no
cell below the free pointer has changed. -/
def SearchInv (μ : ℕ → ℤ) (x : SearchArgs) (t : ℕ) (σ : State) : Prop :=
  ∃ (y z w : ℤ) (μ' : ℕ → ℤ), Kept μ μ' x.fr ∧
    σ = ⟨frame (x.vals ++ [(t : ℤ), (hit x.Good (x.candidates.take t) : ℕ), y, z, w]), μ'⟩

/-- **The candidate is recorded** if it is good and no earlier one was. -/
theorem searchRecord_ends {g : Prop} [Decidable g] {t found q : ℕ} {y c : ℤ}
    (hread : μ (x.pr + t) = (q : ℕ)) (hpr : x.pr + t < lim.space)
    (hw : (lim.space : ℤ) ≤ lim.word) (hone : (1 : ℤ) ≤ lim.word) :
    Ends lim P d searchRecord
      ⟨frame (x.vals ++ [(t : ℤ), found, y, c, if g then 1 else 0]), μ⟩ 13 fun σ' =>
      σ' = ⟨frame (x.vals ++ [(t : ℤ),
        ((if found = 0 then (if g then q else 0) else found : ℕ) : ℤ), y, c,
        if g then 1 else 0]), μ⟩ := by
  by_cases hg : g
  · simp only [if_pos hg]
    -- if passed = 1
    refine Ends.iteLast (fun _ => ?_) (fun h => absurd h (by simp))
    -- if found = 0 then found := mem[pr + t]
    refine Ends.iteLast (fun hfirst => ?_) (fun hlater => ?_)
    · have hzero : found = 0 := by simpa using hfirst
      exact Ends.setTo (q : ℤ) (by simp [hzero]) (by light_side [hread])
    · have hpos : ¬ found = 0 := by simpa using hlater
      exact Ends.skip (by simp [hpos])
  · simp only [if_neg hg]
    refine Ends.iteLast (fun h => absurd h (by simp)) (fun _ => Ends.skip ?_)
    by_cases hzero : found = 0 <;> simp [hzero]

/-- **A round of search** tests candidate number t and records it if it is the first good one.  The
conclusion has the form that `Ends.for` asks of a round: the counter is unchanged, and the invariant
holds once it is increased. -/
theorem searchRound_ends (hColl : CollSpec lim P pColl) (hN : NodeMem μ x.toNodeArgs)
    (hmult_pos : 1 ≤ x.mult) (hmult_le : x.mult ≤ x.m)
    (hok : (searchNeed x.n x.V x.m).Ok lim x.fr d) {t : ℕ} (ht : t < x.np) {σ : State}
    (hσ : SearchInv μ x t σ) :
    Ends lim P d (searchRound pColl) σ (tChecks x + 22) fun σ' =>
      σ'.loc Search.Idx = t ∧ SearchInv μ x (t + 1)
        { σ' with loc := Function.update σ'.loc Search.Idx ((t : ℤ) + 1) } := by
  obtain ⟨y, z, w, μ', kept, rfl⟩ := hσ
  have hN' := hN.kept kept
  unfold SearchInv
  generalize hps : x.candidates = ps at *
  have htl : t < ps.length := by rw [← hps, Finset.length_sort, ← hN.envOk.primes.1]; exact ht
  have hprime : ∀ q ∈ ps, q.Prime ∧ q ≤ x.m := fun q hq => by
    rw [← hps, Finset.mem_sort, Nat.mem_primesLE] at hq
    exact ⟨hq.2, hq.1⟩
  obtain ⟨hqp, hqm⟩ := hprime ps[t] (List.getElem_mem htl)
  have hread : μ' (x.pr + t) = (ps[t] : ℕ) := SegN.getElem (hps ▸ hN'.envOk.primes.2) htl
  have hsucc := hit_take_succ (good := x.Good) (fun q hq => (hprime q hq).1.ne_zero) htl
  have hMo : x.mult * ps[t] ≤ x.m * x.m := Nat.mul_le_mul hmult_le hqm
  have hMw : (x.mult : ℤ) * ps[t] ≤ lim.word := by
    exact_mod_cast le_word_of_le (y := x.mult * ps[t]) hok.word (by omega)
  have hMpos : (1 : ℤ) ≤ (x.mult : ℤ) * ps[t] := by
    exact_mod_cast Nat.mul_pos hmult_pos hqp.one_le
  have hw := hok.space
  have hcells := hok.cells
  have hpr := hN.envOk.belowPr
  -- modulus := mult * mem[pr + t]
  light_set (x.mult * ps[t] : ℕ) using hread
  -- passed := 1
  light_set 1
  -- the three tests
  light_piece (searchChecks_ends hColl hN' hok (Nat.mul_pos hmult_pos hqp.one_le) hMo)
    with _ ⟨c, μ'', kept', rfl⟩
  -- the candidate is recorded
  light_piece (searchRecord_ends ((kept' _ (by omega)).trans hread) (by omega) hw (by omega))
    with _ rfl
  exact ⟨by simp, _, c, _, μ'', kept.trans kept', by rw [update_frame_setLocal, hsucc]; rfl⟩

/-- **search** meets its specification. -/
theorem search_spec {p : ℕ} (hP : P[p]? = some (searchBody pColl)) (hColl : CollSpec lim P pColl) :
    SearchSpec lim P p := by
  intro x μ hN hmult_pos hmult_le d hok
  refine .of_body hP ?_
  have hone : ((1 : ℕ) : ℤ) ≤ lim.word := le_word_of_le hok.word (by omega)
  have hnp : (x.np : ℤ) ≤ lim.word := le_word_of_le hok.word hN.envOk.np_le
  -- found := 0
  refine Ends.setToThen 0 ?_ (hT := by simp [tSearch])
  -- for t < np
  refine Ends.next _ (Ends.for (SearchInv μ x) x.np (tChecks x + 22) ?start ?round ?done ?bound
    (hT := le_rfl)) (by simp [tSearch, tChecks]; ring_nf; omega)
  case start =>
    exact ⟨0, 0, 0, μ, .refl, by rw [update_frame_setLocal, ← frame_append_zeros _ 3]; rfl⟩
  case round => exact fun t σ ht _ hσ => searchRound_ends hColl hN hmult_pos hmult_le hok ht hσ
  case done =>
    rintro _ - ⟨y, z, w, μ', kept, rfl⟩
    have hpick := pick_filter (good := x.Good) (Nat.primesLE x.m)
      fun q hq => (Nat.prime_of_mem_primesLE hq).ne_zero
    rw [List.take_of_length_le (by rw [Finset.length_sort, hN.envOk.primes.1])]
    generalize hit x.Good x.candidates = found at *
    -- return found, or 1 if found = 0
    refine Ends.iteLast (fun hnone => ?_) (fun hsome => ?_)
      (hT := by simp [tSearch, tChecks]; ring_nf; omega)
    · have hzero : found = 0 := by simpa using hnone
      exact Ends.setTo 1 ⟨by simp [hpick, hzero], kept⟩
        (hT := by simp [tSearch, tChecks]; ring_nf; omega)
    · have hpos : ¬ found = 0 := by simpa using hsome
      exact Ends.setTo found ⟨by simp [hpick, hpos], kept⟩
        (hT := by simp [tSearch, tChecks]; ring_nf; omega)
  case bound =>
    rintro t _ - - ⟨y, z, w, μ', -, rfl⟩
    simp

end search

/-! ## The modulus -/

namespace Modulus

/-- The local variables of modulus: the arguments s₁, l₁, s₂, l₂, s₃, l₃, Λ, np, pr, cnt, fr; the
two primes; and the numbers of colliding pairs of the three sets modulo the first prime.  Local 0
also takes the result. -/
abbrev Set1 : ℕ := 0
@[inherit_doc Set1] abbrev Result : ℕ := 0
@[inherit_doc Set1] abbrev Len1 : ℕ := 1
@[inherit_doc Set1] abbrev Set2 : ℕ := 2
@[inherit_doc Set1] abbrev Len2 : ℕ := 3
@[inherit_doc Set1] abbrev Set3 : ℕ := 4
@[inherit_doc Set1] abbrev Len3 : ℕ := 5
@[inherit_doc Set1] abbrev Digits : ℕ := 6
@[inherit_doc Set1] abbrev NumPrimes : ℕ := 7
@[inherit_doc Set1] abbrev Primes : ℕ := 8
@[inherit_doc Set1] abbrev Count : ℕ := 9
@[inherit_doc Set1] abbrev Free : ℕ := 10
@[inherit_doc Set1] abbrev Prime1 : ℕ := 11
@[inherit_doc Set1] abbrev Prime2 : ℕ := 12
@[inherit_doc Set1] abbrev Pairs1 : ℕ := 13
@[inherit_doc Set1] abbrev Pairs2 : ℕ := 14
@[inherit_doc Set1] abbrev Pairs3 : ℕ := 15

end Modulus

open Modulus in
/-- The numbers of colliding pairs of the three sets modulo the first prime. -/
def modulusColls (pColl : ℕ) : Stmt :=
  .call pColl [v Len1, v Set1, v Prime1, v Count, v Free] Pairs1 ;;
  .call pColl [v Len2, v Set2, v Prime1, v Count, v Free] Pairs2 ;;
  .call pColl [v Len3, v Set3, v Prime1, v Count, v Free] Pairs3

open Modulus in
/-- The two searches of modulus, with the three calls of coll between them, and the product. -/
def modulusMain (pSearch pColl : ℕ) : Stmt :=
  .call pSearch
    [k 1, v Set1, v Len1, v Set2, v Len2, v Set3, v Len3,
      k 3 *' v Digits *' v Len1 *' v Len1,
      k 3 *' v Digits *' v Len2 *' v Len2,
      k 3 *' v Digits *' v Len3 *' v Len3,
      v NumPrimes, v Primes, v Count, v Free] Prime1 ;;
  modulusColls pColl ;;
  .call pSearch
    [v Prime1, v Set1, v Len1, v Set2, v Len2, v Set3, v Len3,
      k 3 *' v Digits *' v Pairs1,
      k 3 *' v Digits *' v Pairs2,
      k 3 *' v Digits *' v Pairs3,
      v NumPrimes, v Primes, v Count, v Free] Prime2 ;;
  .set Result (v Prime1 *' v Prime2)

open Modulus in
/-- modulus(s₁, l₁, s₂, l₂, s₃, l₃, Λ, np, pr, cnt, fr) returns 1 if there is no prime, and the
product of the two primes otherwise. -/
def modulusBody (pSearch pColl : ℕ) : Stmt :=
  .ite (v NumPrimes =' k 0) (.set Result (k 1)) (modulusMain pSearch pColl)

section modulus

variable {d Λ pSearch pColl : ℕ} {a : NodeArgs} {μ : ℕ → ℤ}

/-- The arguments of the first search: the moduli are the primes, and the bounds are 3 Λ lᵢ². -/
@[simp] def NodeArgs.firstSearch (a : NodeArgs) (Λ : ℕ) : SearchArgs :=
  { toNodeArgs := a, mult := 1, b₁ := 3 * Λ * a.X₁.len * a.X₁.len,
    b₂ := 3 * Λ * a.X₂.len * a.X₂.len, b₃ := 3 * Λ * a.X₃.len * a.X₃.len }

/-- The arguments of the second search: the moduli are the multiples of p₁ by the primes, and the
bounds are 3 Λ times the numbers of colliding pairs modulo p₁. -/
@[simp] def NodeArgs.secondSearch (a : NodeArgs) (Λ p₁ : ℕ) : SearchArgs :=
  { toNodeArgs := a, mult := p₁, b₁ := 3 * Λ * coll a.X₁.set p₁, b₂ := 3 * Λ * coll a.X₂.set p₁,
    b₃ := 3 * Λ * coll a.X₃.set p₁ }

/-- The first search returns the first prime of the node. -/
theorem search_meets_firstP (hSearch : SearchSpec lim P pSearch) (hN : NodeMem μ a) (hm : 1 ≤ a.m)
    (hok : (searchNeed a.n a.V a.m).Ok lim a.fr d) :
    Meets lim P pSearch d (a.firstSearch Λ).vals μ (tSearch a.np a.X₁.len a.X₂.len a.X₃.len a.V)
      fun r μ' => r = (firstP (Nat.primesLE a.m) Λ a.X₁.set a.X₂.set a.X₃.set : ℤ) ∧
        Kept μ μ' a.fr := by
  refine (hSearch (a.firstSearch Λ) μ hN le_rfl hm d hok).mono le_rfl ?_
  rintro _ μ' ⟨rfl, kept⟩
  refine ⟨?_, kept⟩
  unfold firstP SearchArgs.Good
  simp only [NodeArgs.firstSearch, one_mul, ← hN.envOk.primes.1, hN.set₁.set.card, hN.set₂.set.card,
    hN.set₃.set.card, sq, mul_assoc]

/-- The second search returns the second prime of the node. -/
theorem search_meets_secondP (hSearch : SearchSpec lim P pSearch) (hN : NodeMem μ a) {p₁ : ℕ}
    (hp₁_pos : 1 ≤ p₁) (hp₁_le : p₁ ≤ a.m) (hok : (searchNeed a.n a.V a.m).Ok lim a.fr d) :
    Meets lim P pSearch d (a.secondSearch Λ p₁).vals μ
      (tSearch a.np a.X₁.len a.X₂.len a.X₃.len a.V)
      fun r μ' => r = (secondP (Nat.primesLE a.m) Λ a.X₁.set a.X₂.set a.X₃.set p₁ : ℤ) ∧
        Kept μ μ' a.fr := by
  refine (hSearch (a.secondSearch Λ p₁) μ hN hp₁_pos hp₁_le d hok).mono le_rfl ?_
  rintro _ μ' ⟨rfl, kept⟩
  refine ⟨?_, kept⟩
  unfold secondP SearchArgs.Good
  simp only [NodeArgs.secondSearch, ← hN.envOk.primes.1]
  rfl

section words

variable {n V m : ℕ}

/-- The bounds that are handed to search fit in a word: 3 Λ x for x up to (n + 1)². -/
theorem three_lam_mul_le (hword : ((wordNeed n V (m * m) : ℕ) : ℤ) ≤ lim.word) (hΛ : Λ ≤ V + 2)
    {x : ℕ} (hx : x ≤ (n + 1) ^ 2) : 0 ≤ 3 * (Λ : ℤ) * x ∧ 3 * (Λ : ℤ) * x ≤ lim.word := by
  have h := mul_le_word (y := 1) (z := 3 * Λ) hword hx (by omega) (by omega)
  push_cast at h
  exact ⟨by positivity, by linarith⟩

/-- The same for a length and its square. -/
theorem three_lam_sq_le (hword : ((wordNeed n V (m * m) : ℕ) : ℤ) ≤ lim.word) (hΛ : Λ ≤ V + 2)
    {l : ℕ} (hl : l ≤ n) : (0 ≤ 3 * (Λ : ℤ) * l ∧ 3 * (Λ : ℤ) * l ≤ lim.word) ∧
      0 ≤ 3 * (Λ : ℤ) * l * l ∧ 3 * (Λ : ℤ) * l * l ≤ lim.word := by
  have hsq : l * l ≤ (n + 1) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  have h := three_lam_mul_le hword hΛ hsq
  push_cast at h
  rw [← mul_assoc] at h
  exact ⟨three_lam_mul_le hword hΛ ((Nat.le_mul_self l).trans hsq), h⟩

/-- The same for a number of colliding pairs. -/
theorem three_lam_coll_le (hword : ((wordNeed n V (m * m) : ℕ) : ℤ) ≤ lim.word) (hΛ : Λ ≤ V + 2)
    {s l M : ℕ} {S : Finset ℤ} (hS : SetAt μ s l S) (hl : l ≤ n) :
    0 ≤ 3 * (Λ : ℤ) * coll S M ∧ 3 * (Λ : ℤ) * coll S M ≤ lim.word :=
  three_lam_mul_le hword hΛ ((coll_le_sq S M).trans (hS.card ▸ Nat.pow_le_pow_left (by omega) 2))

end words

/-- coll, called for a set of a node. -/
theorem Slot.Ok.coll_meets {e : Env} {X : Slot} {M : ℕ} (h : X.Ok μ e) (he : e.Ok μ)
    (hColl : CollSpec lim P pColl) (hM : 1 ≤ M) (hMm : M ≤ e.m * e.m)
    (hok : (collNeed X.len e.V M).Ok lim e.fr d) :
    Meets lim P pColl d [X.len, X.addr, M, e.cnt, e.fr] μ (tColl X.len e.V) fun r μ' =>
      r = (coll X.set M : ℤ) ∧ Kept μ μ' e.fr :=
  hColl d _ _ _ _ _ _ _ _ μ (h.bucket he hM hMm) hok

/-- **The three calls of coll** between the two searches leave the numbers of colliding pairs modulo
p₁ in Pairs1, Pairs2, Pairs3 and change no cell below the free pointer. -/
theorem modulusColls_ends (hColl : CollSpec lim P pColl) (hN : NodeMem μ a)
    (hok : (modulusNeed a.n a.V a.m).Ok lim a.fr d) {p₁ : ℕ} (hp₁_pos : 1 ≤ p₁)
    (hp₁_le_sq : p₁ ≤ a.m * a.m) :
    Ends lim P d (modulusColls pColl) ⟨frame (a.modulusVals Λ ++ [(p₁ : ℤ)]), μ⟩
      (21 + (tColl a.X₁.len a.V + tColl a.X₂.len a.V + tColl a.X₃.len a.V)) fun σ' =>
      ∃ μ', Kept μ μ' a.fr ∧ σ' = ⟨frame (a.modulusVals Λ ++
        [(p₁ : ℤ), 0, coll a.X₁.set p₁, coll a.X₂.set p₁, coll a.X₃.set p₁]), μ'⟩ := by
  have hdepth := hok.depth
  simp only [modulusNeed] at hdepth
  have hokC : ∀ {l : ℕ}, l ≤ a.n → (collNeed l a.V p₁).Ok lim a.fr (d + 1) := fun hl =>
    hok.mono (wordNeed_mono hl hp₁_le_sq) (by simp only [collNeed, modulusNeed]; omega)
      (by simp only [collNeed, modulusNeed]; omega)
  -- c₁ := coll(l₁, s₁, p₁, cnt, fr)
  light_call (hN.set₁.coll_meets hN.envOk hColl hp₁_pos hp₁_le_sq (hokC hN.set₁.le))
    with _ μ₁ ⟨rfl, kept₁⟩
  have hN₁ := hN.kept kept₁
  -- c₂ := coll(l₂, s₂, p₁, cnt, fr)
  light_call (hN₁.set₂.coll_meets hN₁.envOk hColl hp₁_pos hp₁_le_sq (hokC hN.set₂.le))
    with _ μ₂ ⟨rfl, kept₂⟩
  have hN₂ := hN₁.kept kept₂
  -- c₃ := coll(l₃, s₃, p₁, cnt, fr)
  light_call (hN₂.set₃.coll_meets hN₂.envOk hColl hp₁_pos hp₁_le_sq (hokC hN.set₃.le))
    with _ μ₃ ⟨rfl, kept₃⟩
  exact ⟨μ₃, kept₁.trans (kept₂.trans kept₃), rfl⟩

/-- **The main part of modulus** returns the product of the two primes of the node. -/
theorem modulusMain_ends (hSearch : SearchSpec lim P pSearch) (hColl : CollSpec lim P pColl)
    (hN : NodeMem μ a) (hΛ : Λ ≤ a.V + 2) (hok : (modulusNeed a.n a.V a.m).Ok lim a.fr d)
    (hm : 1 ≤ a.m) :
    Ends lim P d (modulusMain pSearch pColl) ⟨frame (a.modulusVals Λ), μ⟩
      (tModulus a.np a.X₁.len a.X₂.len a.X₃.len a.V - 73) fun σ' =>
      σ'.loc Modulus.Result = (modulus (Nat.primesLE a.m) Λ a.X₁.set a.X₂.set a.X₃.set : ℤ) ∧
        Kept μ σ'.mem a.fr := by
  have hdepth := hok.depth
  simp only [modulusNeed] at hdepth
  have hokS : (searchNeed a.n a.V a.m).Ok lim a.fr (d + 1) :=
    hok.mono le_rfl le_rfl (by simp only [searchNeed, modulusNeed]; omega)
  obtain ⟨p₁, hfirst⟩ : ∃ p₁, p₁ = firstP (Nat.primesLE a.m) Λ a.X₁.set a.X₂.set a.X₃.set :=
    ⟨_, rfl⟩
  obtain ⟨p₂, hsecond⟩ :
      ∃ p₂, p₂ = secondP (Nat.primesLE a.m) Λ a.X₁.set a.X₂.set a.X₃.set p₁ := ⟨_, rfl⟩
  obtain ⟨hp₁_pos, hp₁_le⟩ : 1 ≤ p₁ ∧ p₁ ≤ a.m := by
    rw [hfirst, firstP]
    exact pick_bounds hm (Finset.filter_subset _ _)
  obtain ⟨-, hp₂_le⟩ : 1 ≤ p₂ ∧ p₂ ≤ a.m := by
    rw [hsecond, secondP]
    exact pick_bounds hm (Finset.filter_subset _ _)
  -- The words that are formed: 3, 3 Λ, 3 Λ lᵢ, 3 Λ lᵢ², 3 Λ cᵢ and p₁ p₂.
  have hthree := three_lam_mul_le (Λ := 1) hok.word (by omega) (x := 1)
    (Nat.one_le_pow _ _ (by omega))
  have hlam := three_lam_mul_le hok.word hΛ (x := 1) (Nat.one_le_pow _ _ (by omega))
  have hlen₁ := three_lam_sq_le hok.word hΛ hN.set₁.le
  have hlen₂ := three_lam_sq_le hok.word hΛ hN.set₂.le
  have hlen₃ := three_lam_sq_le hok.word hΛ hN.set₃.le
  have hcoll₁ := three_lam_coll_le (M := p₁) hok.word hΛ hN.set₁.set hN.set₁.le
  have hcoll₂ := three_lam_coll_le (M := p₁) hok.word hΛ hN.set₂.set hN.set₂.le
  have hcoll₃ := three_lam_coll_le (M := p₁) hok.word hΛ hN.set₃.set hN.set₃.le
  have hprod : 0 ≤ (p₁ : ℤ) * p₂ ∧ (p₁ : ℤ) * p₂ ≤ lim.word := ⟨by positivity, by
    exact_mod_cast le_word_of_le (y := p₁ * p₂) hok.word
      ((Nat.mul_le_mul hp₁_le hp₂_le).trans (by omega))⟩
  simp only [tModulus]
  -- p₁ := search(1, s₁, l₁, s₂, l₂, s₃, l₃, 3 Λ l₁², 3 Λ l₂², 3 Λ l₃², np, pr, cnt, fr)
  light_call (search_meets_firstP (Λ := Λ) hSearch hN hm hokS) with _ μ₁ ⟨rfl, kept₁⟩
  rw [← hfirst]
  -- the numbers cᵢ of colliding pairs modulo p₁
  light_piece (modulusColls_ends hColl (hN.kept kept₁) hok hp₁_pos
    (hp₁_le.trans (Nat.le_mul_self a.m))) with _ ⟨μ₂, kept₂, rfl⟩
  -- p₂ := search(p₁, s₁, l₁, s₂, l₂, s₃, l₃, 3 Λ c₁, 3 Λ c₂, 3 Λ c₃, np, pr, cnt, fr)
  light_call (search_meets_secondP (Λ := Λ) hSearch ((hN.kept kept₁).kept kept₂)
    hp₁_pos hp₁_le hokS) with _ μ₃ ⟨rfl, kept₃⟩
  rw [← hsecond]
  -- return p₁ * p₂
  light_set ((p₁ : ℤ) * p₂)
  refine ⟨?_, kept₁.trans (kept₂.trans kept₃)⟩
  simp [modulus, ← hfirst, ← hsecond]

/-- **modulus** meets its specification. -/
theorem modulus_spec {p : ℕ} (hP : P[p]? = some (modulusBody pSearch pColl))
    (hSearch : SearchSpec lim P pSearch) (hColl : CollSpec lim P pColl) : ModulusSpec lim P p := by
  intro a Λ μ hN hΛ d hok
  refine .of_body hP ?_
  have hone : ((1 : ℕ) : ℤ) ≤ lim.word := le_word_of_le hok.word (by omega)
  have hcard := hN.envOk.primes.1
  -- if np = 0
  refine Ends.iteLast (fun hnone => ?_) (fun hsome => ?_) (hT := by simp [tModulus])
  · -- return 1
    have hempty : Nat.primesLE a.m = ∅ := Finset.card_eq_zero.1 (by
      have hnp : a.np = 0 := by simpa using hnone
      omega)
    exact Ends.setTo 1 ⟨by simp [modulus, firstP, secondP, pick, hempty], .refl⟩
      (hT := by simp [tModulus])
  · have hm : 1 ≤ a.m := by
      have hpos : 0 < #(Nat.primesLE a.m) := by
        have hnp : ¬ a.np = 0 := by simpa using hsome
        omega
      obtain ⟨q, hq⟩ := Finset.card_pos.1 hpos
      exact (Nat.prime_of_mem_primesLE hq).one_le.trans (Nat.le_of_mem_primesLE hq)
    exact (modulusMain_ends hSearch hColl hN hΛ hok hm).mono (by simp [tModulus]) fun _ h => h

/-- The modulus, in a program that holds modulus and search, from the specification of coll. -/
theorem modulusSpec_of {p : ℕ} (hP : P[p]? = some (modulusBody pSearch pColl))
    (hPs : P[pSearch]? = some (searchBody pColl)) (hColl : CollSpec lim P pColl) :
    ModulusSpec lim P p :=
  modulus_spec hP (search_spec hPs hColl) hColl

end modulus

end Light.Sec3.ChanHe

end
end

section

/-!
# The array of a node of the reduction after Chan and He, from lists

For Theorem 21(a), after [CH20, Theorem 5.1].  The one-array instance of a node of the reduction
from 3SUM to Convolution-3SUM (`ChanHe.Node.oneArray`) is
defined through the buckets of three finite sets.  A program has each set as a list without
repetitions, computes the list of the remainders (`keys`), and counts how often each remainder
occurs.  In these terms:

* the size of a bucket is the number of times its remainder occurs (`card_bucket`);
* a cell of `arr` holds the number with that remainder if the remainder occurs once
  (`arr_of_count_eq_one`), and the padding value otherwise (`arr_of_count_ne_one`, `arr_of_le`);
* the cells `4i`, `4i + 1`, `4i + 2`, `4i + 3` of `oneArray` hold a constant and cell `i` of the
  three arrays, each shifted (`oneArray_cells`).
-/

@[expose] public section

namespace ThreeSumApsp.Spec.ChanHeArray

open ChanHe Finset

/-- The remainders of the numbers of a list, as natural numbers. -/
def keys (M : ℕ) (L : List ℤ) : List ℕ := L.map fun x => (x % (M : ℤ)).toNat

/-- Each number has one remainder. -/
@[simp] theorem length_keys (M : ℕ) (L : List ℤ) : (keys M L).length = L.length := by simp [keys]

/-- The remainders are below `M`. -/
theorem keys_lt {M : ℕ} (hM : 1 ≤ M) (L : List ℤ) : ∀ r ∈ keys M L, r < M := by
  intro r hr
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hr
  exact Int.toNat_emod_lt hM x

/-- The list of the remainders, as integers. -/
theorem map_cast_keys {M : ℕ} (hM : 1 ≤ M) (L : List ℤ) :
    (keys M L).map (fun r : ℕ => (r : ℤ)) = L.map fun x => x % (M : ℤ) := by
  rw [keys, List.map_map]
  exact List.map_congr_left fun x _ => Int.natCast_toNat_emod hM x

/-- The size of a bucket is the number of times its remainder occurs in the list of the
remainders. -/
theorem card_bucket {M : ℕ} (hM : 1 ≤ M) {L : List ℤ} (hL : L.Nodup) (r : ℕ) :
    #(bucket L.toFinset M r) = (keys M L).count r := by
  have hfilter : bucket L.toFinset M (r : ℤ) =
      (L.filter fun x => decide (x % (M : ℤ) = (r : ℤ))).toFinset := by
    ext x
    simp [bucket]
  rw [hfilter, List.toFinset_card_of_nodup (hL.filter _), keys, List.count_eq_countP,
    List.countP_map, List.countP_eq_length_filter]
  congr 1
  refine List.filter_congr fun x _ => ?_
  have hcast := Int.natCast_toNat_emod hM x
  change decide (x % (M : ℤ) = (r : ℤ)) = decide ((x % (M : ℤ)).toNat = r)
  exact decide_eq_decide.2 (by omega)

/-- A cell whose remainder occurs once holds the number with that remainder. -/
theorem arr_of_count_eq_one {M : ℕ} (hM : 1 ≤ M) {L : List ℤ} (hL : L.Nodup) (pd : ℤ) {j : ℕ}
    (hj : j < L.length) (hc : (keys M L).count (L[j] % (M : ℤ)).toNat = 1) :
    arr L.toFinset M pd (L[j] % (M : ℤ)).toNat = L[j] := by
  rw [arr, card_bucket hM hL, if_pos hc]
  rw [← card_bucket hM hL] at hc
  obtain ⟨a, ha⟩ := card_eq_one.1 hc
  have hmem : L[j] ∈ bucket L.toFinset M ((L[j] % (M : ℤ)).toNat : ℕ) := by
    rw [bucket, mem_filter, List.mem_toFinset]
    exact ⟨List.getElem_mem hj, (Int.natCast_toNat_emod hM _).symm⟩
  rw [ha] at hmem ⊢
  rw [sum_singleton, mem_singleton.1 hmem]

/-- A cell whose remainder does not occur exactly once holds the padding value. -/
theorem arr_of_count_ne_one {M : ℕ} (hM : 1 ≤ M) {L : List ℤ} (hL : L.Nodup) (pd : ℤ) {r : ℕ}
    (hc : (keys M L).count r ≠ 1) : arr L.toFinset M pd r = pd := by
  rw [arr, card_bucket hM hL, if_neg hc]

/-- The cells from `M` on hold the padding value. -/
theorem arr_of_le {M : ℕ} (hM : 1 ≤ M) (S : Finset ℤ) (pd : ℤ) {i : ℕ} (hi : M ≤ i) :
    arr S M pd i = pd := by
  have hempty : bucket S M i = ∅ := by
    rw [bucket, filter_eq_empty_iff]
    intro x _ hx
    have hlt : x % (M : ℤ) < M := Int.emod_lt_of_pos _ (by exact_mod_cast hM)
    omega
  rw [arr, hempty, if_neg (by simp)]

/-- The four kinds of cells of the one-array instance of a node.  Here `6V + 4` is the number
`G = 3W + 1` for `W = 2V + 1`. -/
theorem oneArray_cells (ν : Node) (V i : ℕ) :
    ν.oneArray V (4 * i) = 10 * (6 * V + 4) ∧
      ν.oneArray V (4 * i + 1) = arr ν.S₁ ν.M (2 * V + 1) i + (6 * V + 4) ∧
      ν.oneArray V (4 * i + 2) = arr ν.S₂ ν.M (2 * V + 1) i + 3 * (6 * V + 4) ∧
      ν.oneArray V (4 * i + 3) = arrZ ν.S₃ ν.M V i + 4 * (6 * V + 4) := by
  have hcell : ∀ r < 4, (4 * i + r) % 4 = r ∧ (4 * i + r) / 4 = i := fun r hr => by omega
  have hzero : 4 * i % 4 = 0 := Nat.mul_mod_right 4 i
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [Node.oneArray, ChanHe.oneArray, arrXY, pad, hzero, hcell 1 (by norm_num),
      hcell 2 (by norm_num), hcell 3 (by norm_num)] <;> norm_num <;> ring

end ThreeSumApsp.Spec.ChanHeArray

end
end

section

/-!
# 3SUM from Convolution-3SUM: remainders, counts, collisions, heavy elements

Four routines of the reduction of [CH20, Theorem 5.1] (for Theorem 21(a)).
They hash a set of integers modulo M.

* resid writes the remainders of the elements of a set (`resid_spec`).
* tally adds the remainders to a table of counts, or removes them from it (`tally_spec`).
* coll returns the number of colliding ordered pairs (`coll_spec`): by `coll_eq_list` it is the sum,
  over the elements, of the size of the element's bucket minus 1.
* heavy extracts the elements that are not alone in their bucket (`heavy_spec`,
  `heavyList_toFinset`).

In the statements the modulus is Mo, since in a program text M (…) reads a cell of the memory.
`keys M L` is the list of the remainders x % M of the numbers of L, as natural numbers, and `SegN`
is `Seg` for a list of natural numbers.

coll and heavy begin and end in the same way: resid writes the remainders to the free pointer, tally
counts them (`Counted`), a loop reads the counts, and tally removes them, so that the table holds
zeros again.  The three calls are `BucketPre.resid_meets`, `count_meets` and `uncount_meets`.
-/

@[expose] public section

namespace Light.Sec3.ChanHe

open ThreeSumApsp ThreeSumApsp.ChanHe ThreeSumApsp.Spec.ChanHeArray Finset

variable {lim : Limits} {P : Program}

/-! ## resid -/

namespace Resid

/-- The local variables of resid: the arguments len, s, sg, M, key, fr, the counter i, and the
remainder. -/
abbrev Len : ℕ := 0
@[inherit_doc Len] abbrev Src : ℕ := 1
@[inherit_doc Len] abbrev Sign : ℕ := 2
@[inherit_doc Len] abbrev Modulus : ℕ := 3
@[inherit_doc Len] abbrev Key : ℕ := 4
@[inherit_doc Len] abbrev Free : ℕ := 5
@[inherit_doc Len] abbrev Idx : ℕ := 6
@[inherit_doc Len] abbrev Rem : ℕ := 7

end Resid

open Resid in
/-- resid(len, s, sg, M, key, fr): for i < len, mem[key + i] := emod(sg * mem[s + i], M, fr). -/
def residBody (pEmod : ℕ) : Stmt :=
  .for Idx (v Len) (
    .call pEmod [v Sign *' M (v Src +' v Idx), v Modulus, v Free] Rem ;;
    .store (v Key +' v Idx) (v Rem))

/-- What is allowed for resid covers what emod needs one level of calls further down. -/
theorem emodNeed_ok {len V Mo fr d : ℕ} (h : (residNeed len V Mo).Ok lim fr d) :
    (emodNeed V Mo).Ok lim fr (d + 1) := by
  refine h.mono ?_ le_rfl le_rfl
  have hlen : 1 ≤ (len + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  -- 4 V + 4 M + 16 ≤ 64 (M + 1) (V + 1) ≤ 64 (len + 1)² (M + 1) (V + 1)
  calc 4 * V + 4 * Mo + 16 ≤ 64 * 1 * (Mo + 1) * (V + 1) := by nlinarith [Nat.zero_le (V * Mo)]
    _ ≤ 64 * (len + 1) ^ 2 * (Mo + 1) * (V + 1) := by gcongr

/-- The memory before round i of resid: the first i remainders are written, and below the free
pointer no cell outside the len cells from key has changed. -/
def ResidInv (μ : ℕ → ℤ) (fr key Mo : ℕ) (sg : ℤ) (L : List ℤ) (i : ℕ) (μ' : ℕ → ℤ) : Prop :=
  (∀ j (hj : j < L.length), j < i → μ' (key + j) = (sg * L[j]) % (Mo : ℤ)) ∧
    KeptBut μ μ' fr key L.length

/-- A round of resid: emod has changed no cell below the free pointer, and remainder number i is
written. -/
theorem ResidInv.succ {μ μ' μ'' : ℕ → ℤ} {fr key Mo i : ℕ} {sg : ℤ} {L : List ℤ}
    (h : ResidInv μ fr key Mo sg L i μ') (hi : i < L.length) (hkey : key + L.length ≤ fr)
    (hkept : Kept μ' μ'' fr) :
    ResidInv μ fr key Mo sg L (i + 1)
      (Function.update μ'' (key + i) ((sg * L[i]) % (Mo : ℤ))) := by
  refine ⟨fun j hj hji => ?_, (h.2.then hkept fun b hb => ⟨hb, hb.1⟩).write (by omega) _⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hji with hji | rfl
  · rw [Function.update_of_ne (by omega), hkept _ (by omega), h.1 j hj hji]
  · exact Function.update_self ..

/-- **resid** meets its specification. -/
theorem resid_spec {p pEmod : ℕ} (hP : P[p]? = some (residBody pEmod))
    (hEmod : EmodSpec lim P pEmod) : ResidSpec lim P p := by
  intro d fr V Mo s key sg L μ hM hsg hL hseg hs hkey hap hok
  refine ⟨_, hP, ?_⟩
  have hw := hok.space
  have hcells := hok.cells
  have hdepth := hok.depth
  have hword := (emodNeed_ok hok).word
  simp only [residNeed, emodNeed] at hword hdepth
  -- for i < len; the local Rem holds anything
  refine Ends.forShape (fun i (r : ℤ) μ' => ⟨frame [L.length, s, sg, Mo, key, fr, i, r], μ'⟩)
    (ResidInv μ fr key Mo sg L) L.length (tEmod V + 15) 0
    ⟨fun j _ hj => absurd hj (by omega), .refl⟩ ?round ?done
    (first := by rw [update_frame_setLocal, ← frame_append_zeros _ 1]; rfl)
    (hT := by simp [tResid]; ring_nf; omega)
  case round =>
    intro i r μ' hi inv
    -- The number is still in its cell, and its product with the sign is at most V in absolute
    -- value; habs: |sg * x| = |sg| * |x|.
    have hread : μ' (s + i) = L[i] := by
      rw [inv.2 _ (by omega), hseg i hi]
    have hprod : |sg * L[i]| ≤ (V : ℤ) := by
      rcases hsg with rfl | rfl <;> simpa using hL.getElem hi
    have habs := abs_mul sg L[i]
    -- r := emod(sg * mem[s + i], M, fr)
    refine Ends.callToThen (hEmod (d + 1) fr V Mo (sg * L[i]) μ' hM hprod (emodNeed_ok hok)) ?_
      (by simp [Limits.Addr, abs_le, hread]; omega)
    rintro _ μ'' ⟨rfl, hkept⟩
    -- mem[key + i] := r
    light_store (key + i) ((sg * L[i]) % (Mo : ℤ))
    exact ⟨_, _, rfl, inv.succ hi hkey hkept⟩
  case done =>
    rintro r μ' ⟨written, kept⟩
    exact ⟨fun j hj => (written j (by simpa using hj) (by simpa using hj)).trans (by simp), kept⟩

/-! ## tally -/

namespace Tally

/-- The local variables of tally: the arguments len, key, cnt, δ, and the counter i. -/
abbrev Len : ℕ := 0
@[inherit_doc Len] abbrev Key : ℕ := 1
@[inherit_doc Len] abbrev Count : ℕ := 2
@[inherit_doc Len] abbrev Delta : ℕ := 3
@[inherit_doc Len] abbrev Idx : ℕ := 4

end Tally

open Tally in
/-- tally(len, key, cnt, δ): for i < len, mem[cnt + mem[key + i]] += δ. -/
def tallyBody : Stmt :=
  .for Idx (v Len) (
    .store (v Count +' M (v Key +' v Idx)) (M (v Count +' M (v Key +' v Idx)) +' v Delta))

/-- The memory before round i of tally: the first i keys have been counted, and no cell outside the
count table has changed. -/
def TallyInv (μ : ℕ → ℤ) (cnt cap : ℕ) (δ : ℤ) (K : List ℕ) (i : ℕ) (μ' : ℕ → ℤ) : Prop :=
  (∀ r < cap, μ' (cnt + r) = μ (cnt + r) + δ * ((K.take i).count r : ℤ)) ∧ SameOutside μ μ' cnt cap

/-- A round of tally counts the key number i. -/
theorem TallyInv.succ {μ μ' : ℕ → ℤ} {cnt cap i : ℕ} {δ : ℤ} {K : List ℕ}
    (h : TallyInv μ cnt cap δ K i μ') (hi : i < K.length) (hk : K[i] < cap) :
    TallyInv μ cnt cap δ K (i + 1) (Function.update μ' (cnt + K[i]) (μ' (cnt + K[i]) + δ)) := by
  refine ⟨fun r hr => ?_, h.2.write (by omega) _⟩
  rw [List.count_take_succ K r hi]
  by_cases hrk : K[i] = r
  · subst hrk
    rw [Function.update_self, h.1 _ hk, if_pos rfl]
    push_cast
    ring
  · rw [Function.update_of_ne (by omega), h.1 r hr, if_neg hrk, Nat.add_zero]

/-- **tally** meets its specification. -/
theorem tally_spec {p : ℕ} (hP : P[p]? = some tallyBody) : TallySpec lim P p := by
  intro d key cnt cap δ K μ hK hδ hseg hap hbd hkey hcnt hw hword
  refine ⟨_, hP, ?_⟩
  -- for i < len
  refine Ends.forFrame (TallyInv μ cnt cap δ K) K.length ⟨fun r _ => by simp, .refl⟩
    ?round ?done (hT := by simp [tTally]; omega)
  case round =>
    intro i μ' hi inv
    have hk : K[i] < cap := hK _ (List.getElem_mem hi)
    -- The key is still in its cell, and the count that is changed is at most len + i in absolute
    -- value.
    have hread : μ' (key + i) = (K[i] : ℕ) := by
      rw [inv.2 _ (by omega), SegN.getElem hseg hi]
    have hcount : (K.take i).count K[i] ≤ i := List.count_le_length.trans (by simp)
    have hcell := inv.1 _ hk
    have hold := abs_le.1 (hbd _ hk)
    -- mem[cnt + mem[key + i]] += δ
    refine Ends.storeTo (cnt + K[i]) (μ' (cnt + K[i]) + δ) ⟨rfl, inv.succ hi hk⟩ ?_
    rcases hδ with rfl | rfl <;> simp [Limits.Addr, abs_le, hread] <;> omega
  case done =>
    exact fun μ' inv => ⟨fun r hr => (inv.1 r hr).trans (by rw [List.take_length]), inv.2⟩

/-! ## The pure side: buckets, collisions and heavy elements from the list of the remainders -/

/-- The number of colliding pairs, from the list of the remainders. -/
theorem coll_eq_list {L : List ℤ} (hL : L.Nodup) {Mo : ℕ} (hM : 1 ≤ Mo) :
    (coll L.toFinset Mo : ℤ)
      = ((keys Mo L).map fun q => ((keys Mo L).count q : ℤ) - 1).sum := by
  rw [coll_eq_sum, List.sum_toFinset _ hL]
  have h : ∀ x ∈ L, ((#(bucket L.toFinset Mo (x % (Mo : ℤ))) - 1 : ℕ) : ℤ)
      = ((keys Mo L).count (x % (Mo : ℤ)).toNat : ℤ) - 1 := by
    intro x hx
    rw [← Int.natCast_toNat_emod hM x, card_bucket hM hL]
    have : 1 ≤ (keys Mo L).count (x % (Mo : ℤ)).toNat :=
      List.count_pos_iff.2 (List.mem_map.2 ⟨x, hx, rfl⟩)
    rw [Int.natCast_toNat_emod hM x]
    omega
  rw [Nat.cast_list_sum, List.map_map]
  conv_rhs => rw [keys, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun x hx => h x hx)

/-- An element is heavy exactly if its bucket has at least two elements. -/
theorem mem_heavy_iff {S : Finset ℤ} {Mo : ℕ} {x : ℤ} (hx : x ∈ S) :
    x ∈ heavy S Mo ↔ 2 ≤ #(bucket S Mo (x % (Mo : ℤ))) := by
  have hxb : x ∈ bucket S Mo (x % (Mo : ℤ)) := by simp [bucket, hx]
  constructor
  · intro h
    obtain ⟨-, y, hy, hne, hdvd⟩ := Finset.mem_filter.1 h
    have hyb : y ∈ bucket S Mo (x % (Mo : ℤ)) := by
      simp only [bucket, Finset.mem_filter]
      exact ⟨hy, ((natCast_dvd_sub_iff_emod_eq Mo x y).1 hdvd).symm⟩
    exact Finset.one_lt_card.2 ⟨y, hyb, x, hxb, hne⟩
  · intro h
    obtain ⟨y, hy, hne⟩ := Finset.exists_mem_ne h x
    obtain ⟨hyS, hyr⟩ := Finset.mem_filter.1 hy
    exact Finset.mem_filter.2 ⟨hx, y, hyS, hne, (natCast_dvd_sub_iff_emod_eq Mo x y).2 hyr.symm⟩

/-- The heavy elements, as a sublist. -/
def heavyList (Mo : ℕ) (L : List ℤ) : List ℤ :=
  L.filter fun x => decide (2 ≤ (keys Mo L).count (x % (Mo : ℤ)).toNat)

/-- The sublist consists of the heavy elements. -/
theorem heavyList_toFinset {L : List ℤ} (hL : L.Nodup) {Mo : ℕ} (hM : 1 ≤ Mo) :
    (heavyList Mo L).toFinset = heavy L.toFinset Mo := by
  ext x
  simp only [heavyList, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨hx, h⟩
    rw [mem_heavy_iff (List.mem_toFinset.2 hx), ← Int.natCast_toNat_emod hM x, card_bucket hM hL]
    exact h
  · intro h
    have hx : x ∈ L := List.mem_toFinset.1 (heavy_subset _ _ h)
    refine ⟨hx, ?_⟩
    rw [mem_heavy_iff (List.mem_toFinset.2 hx), ← Int.natCast_toNat_emod hM x,
      card_bucket hM hL] at h
    exact h

/-! ## What coll and heavy share: the remainders are counted, used, and removed from the table -/

/-- What coll and heavy assume: the list L at s, a count table of zeros with a cell for each
remainder, both below the free pointer and apart, and the limits. -/
structure BucketPre (lim : Limits) (μ : ℕ → ℤ) (d fr V Mo s cnt cap : ℕ) (L : List ℤ) : Prop where
  modulus_pos : 1 ≤ Mo
  modulus_le : Mo ≤ cap
  bounded : AbsLe L V
  list : Seg μ s L
  zero : ZeroAt μ cnt cap
  belowList : s + L.length ≤ fr
  belowTable : cnt + cap ≤ fr
  apart : Apart s L.length cnt cap
  ok : (collNeed L.length V Mo).Ok lim fr d

/-- Between the two calls of tally: the remainders stand at the free pointer, and the table holds
how often each of them occurs. -/
structure Counted (μ : ℕ → ℤ) (fr cnt cap : ℕ) (K : List ℕ) : Prop where
  keys : SegN μ fr K
  counts : ∀ q < cap, μ (cnt + q) = (K.count q : ℤ)

/-- What the need provides: a sum of len counts, which is at most len², and a few more fit in a
word. -/
theorem sq_add_le_word {n V Mo : ℕ} (h : ((wordNeed n V Mo : ℕ) : ℤ) ≤ lim.word) :
    (n : ℤ) * n + 4 * n + 17 ≤ lim.word := by
  have hMV : 1 ≤ (Mo + 1) * (V + 1) := Nat.mul_pos (by omega) (by omega)
  have hle : n * n + 4 * n + 17 ≤ wordNeed n V Mo :=
    calc n * n + 4 * n + 17 ≤ 64 * (n + 1) ^ 2 * 1 := by nlinarith
      _ ≤ 64 * (n + 1) ^ 2 * ((Mo + 1) * (V + 1)) := Nat.mul_le_mul_left _ hMV
      _ = wordNeed n V Mo := by unfold wordNeed; ring
  exact le_trans (by exact_mod_cast hle) h

/-- A table that held zeros and holds zeros again has not changed. -/
theorem sameOn_of_zeroAt {R : ℕ → Prop} {μ μ' : ℕ → ℤ} {cnt cap : ℕ}
    (h : SameOn (fun b => R b ∧ Outside cnt cap b) μ μ') (hz : ZeroAt μ cnt cap)
    (hz' : ZeroAt μ' cnt cap) : SameOn R μ μ' := fun b hb => by
  by_cases hin : Outside cnt cap b
  · exact h b ⟨hb, hin⟩
  · obtain ⟨q, rfl⟩ : ∃ q, b = cnt + q := ⟨b - cnt, by omega⟩
    rw [hz q (by omega), hz' q (by omega)]

/-- What is counted stays counted if neither the remainders nor the table change. -/
theorem Counted.of_sameOutside {μ μ' : ℕ → ℤ} {fr cnt cap a n : ℕ} {K : List ℕ}
    (h : Counted μ fr cnt cap K) (hs : SameOutside μ μ' a n) (hfr : a + n ≤ fr)
    (hap : Apart a n cnt cap) :
    Counted μ' fr cnt cap K :=
  ⟨h.keys.of_sameOutside hs (Or.inr hfr),
    fun q hq => (hs _ (by omega)).trans (h.counts q hq)⟩

/-- What coll and heavy are given, in the form in which they use it: the set is a list without
repetitions. -/
theorem BucketMem.exists_pre {μ : ℕ → ℤ} {d fr V Mo s len cnt cap : ℕ} {S : Finset ℤ}
    (h : BucketMem μ fr V Mo s len cnt cap S) (hok : (collNeed len V Mo).Ok lim fr d) :
    ∃ L : List ℤ, L.length = len ∧ L.Nodup ∧ L.toFinset = S ∧
      BucketPre lim μ d fr V Mo s cnt cap L := by
  obtain ⟨L, rfl, hseg, hnd, rfl⟩ := h.set
  exact ⟨L, rfl, hnd, rfl, h.modulus_pos, h.modulus_le,
    fun x hx => h.bdd x (List.mem_toFinset.2 hx), hseg, h.zero, h.belowSet, h.belowTable, h.apart,
    hok⟩

namespace BucketPre

variable {μ μ₁ : ℕ → ℤ} {d fr V Mo s cnt cap pResid pTally : ℕ} {L : List ℤ} {K : List ℕ}

/-- resid(len, s, sg, M, fr, fr + len) writes the remainders of the numbers sg · x to the free
pointer. -/
theorem resid_meets (C : BucketPre lim μ d fr V Mo s cnt cap L) (hResid : ResidSpec lim P pResid)
    {sg : ℤ} (hsg : sg = 1 ∨ sg = -1) :
    Meets lim P pResid (d + 1) [L.length, s, sg, Mo, fr, (fr + L.length : ℕ)] μ (tResid L.length V)
      fun _ μ₁ => SegN μ₁ fr (keys Mo (L.map (sg * ·))) ∧ Kept μ μ₁ fr := by
  have hlist := C.belowList
  refine (hResid (d + 1) (fr + L.length) V Mo s fr sg L μ C.modulus_pos hsg C.bounded C.list
    (by omega) le_rfl (Or.inl hlist) (C.ok.mono le_rfl ?_ ?_)).mono le_rfl ?_
  · simp only [residNeed, collNeed]
    omega
  · simp only [residNeed, collNeed]
    omega
  · rintro _ μ₁ ⟨written, kept⟩
    refine ⟨?_, kept.mono fun b hb => ⟨by omega, Or.inl hb⟩⟩
    rwa [SegN, map_cast_keys C.modulus_pos, List.map_map]

/-- resid(len, s, 1, M, fr, fr + len) writes the remainders of the numbers of L to the free
pointer. -/
theorem keys_meets (C : BucketPre lim μ d fr V Mo s cnt cap L) (hResid : ResidSpec lim P pResid) :
    Meets lim P pResid (d + 1) [L.length, s, 1, Mo, fr, (fr + L.length : ℕ)] μ (tResid L.length V)
      fun _ μ₁ => SegN μ₁ fr (keys Mo L) ∧ Kept μ μ₁ fr := by
  simpa using C.resid_meets hResid (Or.inl rfl)

/-- tally(len, fr, cnt, δ), run on the remainders K at the free pointer, adds δ times the number of
occurrences of q in K to cell q of the table.  Of the hypotheses of `TallySpec` only the bound on
the table is left. -/
theorem tally_meets (C : BucketPre lim μ d fr V Mo s cnt cap L) (hTally : TallySpec lim P pTally)
    (hlen : K.length = L.length) (hlt : ∀ q ∈ K, q < Mo) {δ : ℤ} (hδ : δ = 1 ∨ δ = -1)
    (hkeys : SegN μ₁ fr K) (hbd : ∀ q < cap, |μ₁ (cnt + q)| ≤ (L.length : ℤ)) :
    Meets lim P pTally (d + 1) [L.length, fr, cnt, δ] μ₁ (tTally L.length) fun _ μ₂ =>
      (∀ q < cap, μ₂ (cnt + q) = μ₁ (cnt + q) + δ * (K.count q : ℤ)) ∧
        SameOutside μ₁ μ₂ cnt cap := by
  have hcells := C.ok.cells
  have htable := C.belowTable
  have hword := sq_add_le_word C.ok.word
  have hsq : (0 : ℤ) ≤ (L.length : ℤ) * L.length := by positivity
  simp only [collNeed] at hcells
  have h := hTally (d + 1) fr cnt cap δ K μ₁ (fun q hq => (hlt q hq).trans_le C.modulus_le) hδ hkeys
    (Or.inr htable)
  rw [hlen] at h
  exact h hbd (by omega) (by omega) C.ok.space (by omega)

/-- tally(len, fr, cnt, 1) counts the remainders. -/
theorem count_meets (C : BucketPre lim μ d fr V Mo s cnt cap L) (hTally : TallySpec lim P pTally)
    (hlen : K.length = L.length) (hlt : ∀ q ∈ K, q < Mo) (hkeys : SegN μ₁ fr K)
    (kept : Kept μ μ₁ fr) :
    Meets lim P pTally (d + 1) [L.length, fr, cnt, 1] μ₁ (tTally L.length) fun _ μ₂ =>
      Counted μ₂ fr cnt cap K ∧ KeptBut μ μ₂ fr cnt cap := by
  have htable := C.belowTable
  have hzero : ZeroAt μ₁ cnt cap := fun q hq => (kept _ (by omega)).trans (C.zero q hq)
  refine (C.tally_meets hTally hlen hlt (Or.inl rfl) hkeys fun q hq => by simp [hzero q hq]).mono
    le_rfl ?_
  rintro _ μ₂ ⟨counts, same⟩
  exact ⟨⟨hkeys.of_sameOutside same (Or.inr htable),
    fun q hq => by rw [counts q hq, hzero q hq]; ring⟩, kept.then same fun b hb => hb⟩

/-- tally(len, fr, cnt, -1) removes the remainders from the table. -/
theorem uncount_meets (C : BucketPre lim μ d fr V Mo s cnt cap L) (hTally : TallySpec lim P pTally)
    (hlen : K.length = L.length) (hlt : ∀ q ∈ K, q < Mo) (h : Counted μ₁ fr cnt cap K) :
    Meets lim P pTally (d + 1) [L.length, fr, cnt, -1] μ₁ (tTally L.length) fun _ μ₂ =>
      ZeroAt μ₂ cnt cap ∧ SameOutside μ₁ μ₂ cnt cap := by
  refine (C.tally_meets hTally hlen hlt (Or.inr rfl) h.keys fun q hq => ?_).mono le_rfl ?_
  · rw [h.counts q hq, abs_of_nonneg (by positivity), ← hlen]
    exact_mod_cast List.count_le_length
  · rintro _ μ₂ ⟨counts, same⟩
    exact ⟨fun q hq => by rw [counts q hq, h.counts q hq]; ring, same⟩

end BucketPre

/-! ## coll -/

namespace Coll

/-- The local variables of coll: the arguments len, s, M, cnt, fr, the results of the calls, which
are not used, the counter i, and the sum.  Local 0 also takes the result. -/
abbrev Len : ℕ := 0
@[inherit_doc Len] abbrev Result : ℕ := 0
@[inherit_doc Len] abbrev Src : ℕ := 1
@[inherit_doc Len] abbrev Modulus : ℕ := 2
@[inherit_doc Len] abbrev Count : ℕ := 3
@[inherit_doc Len] abbrev Free : ℕ := 4
@[inherit_doc Len] abbrev Res : ℕ := 5
@[inherit_doc Len] abbrev Idx : ℕ := 6
@[inherit_doc Len] abbrev Total : ℕ := 7

end Coll

open Coll in
/-- The part of coll that adds up: sum := 0; for i < len, sum += mem[cnt + mem[fr + i]] - 1. -/
def collSum : Stmt :=
  .set Total (k 0) ;;
  .for Idx (v Len) (.set Total (v Total +' M (v Count +' M (v Free +' v Idx)) -' k 1))

open Coll in
/-- coll(len, s, M, cnt, fr) writes the remainders to fr, counts them, adds up, removes them from
the table, and returns the sum. -/
def collBody (pResid pTally : ℕ) : Stmt :=
  .call pResid [v Len, v Src, k 1, v Modulus, v Free, v Free +' v Len] Res ;;
  .call pTally [v Len, v Free, v Count, k 1] Res ;;
  collSum ;;
  .call pTally [v Len, v Free, v Count, k 0 -' k 1] Res ;;
  .set Result (v Total)

/-- The sum over the first `i` remainders. -/
def collPart (K : List ℕ) (i : ℕ) : ℤ := ((K.take i).map fun q => (K.count q : ℤ) - 1).sum

/-- The sum over the first i + 1 remainders is that over the first i, plus the term of remainder
i. -/
theorem collPart_succ (K : List ℕ) {i : ℕ} (hi : i < K.length) :
    collPart K (i + 1) = collPart K i + ((K.count K[i] : ℤ) - 1) := by
  unfold collPart
  rw [List.take_add_one, List.getElem?_eq_getElem hi, List.map_append, List.sum_append]
  simp

/-- The sum over the first `i` remainders lies between 0 and `i` times the number of remainders. -/
theorem collPart_bounds (K : List ℕ) :
    ∀ i, i ≤ K.length → 0 ≤ collPart K i ∧ collPart K i ≤ (i : ℤ) * (K.length : ℤ) := by
  intro i
  induction i with
  | zero => intro _; simp [collPart]
  | succ i ih =>
    intro hi
    obtain ⟨hlow, hhigh⟩ := ih (by omega)
    have hone : 1 ≤ K.count K[i] := List.count_pos_iff.2 (List.getElem_mem _)
    have hlen : K.count K[i] ≤ K.length := List.count_le_length
    rw [collPart_succ K (by omega)]
    push_cast
    exact ⟨by omega, by nlinarith⟩

/-- **The loop of coll** leaves the sum over all remainders in the local Total and writes no
cell. -/
theorem collSum_ends {d V s Mo cnt cap fr : ℕ} {r : ℤ} {μ₀ μ : ℕ → ℤ} {L : List ℤ}
    (C : BucketPre lim μ₀ d fr V Mo s cnt cap L) (counted : Counted μ fr cnt cap (keys Mo L)) :
    Ends lim P d collSum ⟨frame [L.length, s, Mo, cnt, fr, r], μ⟩ (20 * L.length + 10) fun σ' =>
      σ' = ⟨frame [L.length, s, Mo, cnt, fr, r, L.length, collPart (keys Mo L) L.length], μ⟩ := by
  have hw := C.ok.space
  have hword := sq_add_le_word C.ok.word
  have hcells := C.ok.cells
  have htable := C.belowTable
  simp only [collNeed] at hcells
  have hn := length_keys Mo L
  have hK : ∀ q ∈ keys Mo L, q < cap := fun q hq =>
    (keys_lt C.modulus_pos _ q hq).trans_le C.modulus_le
  clear C
  generalize keys Mo L = K at *
  generalize L.length = n at *
  have hsq : (0 : ℤ) ≤ (n : ℤ) * n := by positivity
  -- sum := 0
  light_set 0
  -- for i < len
  refine Ends.for (fun i σ => σ = ⟨frame [n, s, Mo, cnt, fr, r, i, collPart K i], μ⟩) n 12
    ?start ?round ?done ?bound
  case start => simp [update_frame_setLocal, collPart]
  case done => exact fun _ _ hσ => hσ
  case bound =>
    rintro i _ - - rfl
    simp
  case round =>
    rintro i _ hi - rfl
    have hiK : i < K.length := by omega
    have hq : K[i] < cap := hK _ (List.getElem_mem hiK)
    -- The two cells that the round reads, and the bounds on the old and the new sum.
    have hkey : μ (fr + i) = (K[i] : ℕ) := counted.keys.getElem hiK
    have hcount := counted.counts _ hq
    have hone : 1 ≤ K.count K[i] := List.count_pos_iff.2 (List.getElem_mem _)
    have hlen : K.count K[i] ≤ n := hn ▸ List.count_le_length
    obtain ⟨hlow, hhigh⟩ := collPart_bounds K i hiK.le
    have hhigh' : collPart K i ≤ (n : ℤ) * n :=
      hhigh.trans (hn ▸ mul_le_mul_of_nonneg_right (by exact_mod_cast hiK.le) (by positivity))
    -- sum += mem[cnt + mem[fr + i]] - 1
    refine Ends.setTo (collPart K (i + 1)) ⟨by simp, by rw [update_frame_setLocal]; rfl⟩ ?_
    rw [collPart_succ K hiK]
    simp [Limits.Addr, abs_le, hkey, hcount]
    omega

/-- **coll** meets its specification. -/
theorem coll_spec {p pResid pTally : ℕ} (hP : P[p]? = some (collBody pResid pTally))
    (hResid : ResidSpec lim P pResid) (hTally : TallySpec lim P pTally) : CollSpec lim P p := by
  intro d fr V Mo s len cnt cap S μ hmem hok
  obtain ⟨L, rfl, hnd, rfl, C⟩ := hmem.exists_pre hok
  refine ⟨_, hP, ?_⟩
  have hM := C.modulus_pos
  have hw := hok.space
  have hword := sq_add_le_word hok.word
  have hcells := hok.cells
  have hdepth := hok.depth
  have hsq : (0 : ℤ) ≤ (L.length : ℤ) * L.length := by positivity
  simp only [collNeed] at hcells hdepth
  -- resid(len, s, 1, M, fr, fr + len)
  light_call (C.keys_meets hResid) using tColl with _ μ₁ ⟨hkeys, kept₁⟩
  -- tally(len, fr, cnt, 1)
  light_call (C.count_meets hTally (length_keys Mo L) (keys_lt hM L) hkeys kept₁)
    using tColl with r μ₂ ⟨counted, kept₂⟩
  -- the sum
  light_piece (collSum_ends C counted) using tColl with _ rfl
  -- tally(len, fr, cnt, -1)
  light_call (C.uncount_meets hTally (length_keys Mo L) (keys_lt hM L) counted)
    using tColl with _ μ₃ ⟨zero₃, same₃⟩
  -- return the sum
  refine Ends.setTo (coll L.toFinset Mo : ℤ)
    ⟨by simp, sameOn_of_zeroAt (kept₂.then same₃ fun b hb => ⟨hb, hb.2⟩) C.zero zero₃⟩ ?_
    (by simp [tColl]; omega)
  rw [coll_eq_list hnd hM, collPart, ← length_keys Mo L, List.take_length]
  simp

/-! ## heavy -/

namespace Heavy

/-- The local variables of heavy: the arguments len, s, M, out, cnt, fr, the results of the calls,
which are not used, the counter i, and the number j of elements written.  Local 0 also takes the
result. -/
abbrev Len : ℕ := 0
@[inherit_doc Len] abbrev Result : ℕ := 0
@[inherit_doc Len] abbrev Src : ℕ := 1
@[inherit_doc Len] abbrev Modulus : ℕ := 2
@[inherit_doc Len] abbrev Out : ℕ := 3
@[inherit_doc Len] abbrev Count : ℕ := 4
@[inherit_doc Len] abbrev Free : ℕ := 5
@[inherit_doc Len] abbrev Res : ℕ := 6
@[inherit_doc Len] abbrev Idx : ℕ := 7
@[inherit_doc Len] abbrev Written : ℕ := 8

end Heavy

open Heavy in
/-- A round of the loop of heavy: if 1 < mem[cnt + mem[fr + i]] then mem[out + j] := mem[s + i] and
j := j + 1. -/
def heavyRound : Stmt :=
  .ite (k 1 <' M (v Count +' M (v Free +' v Idx)))
    (.store (v Out +' v Written) (M (v Src +' v Idx)) ;; .set Written (v Written +' k 1)) .skip

open Heavy in
/-- The part of heavy that copies: j := 0; a round for each i < len. -/
def heavyCopy : Stmt :=
  .set Written (k 0) ;;
  .for Idx (v Len) heavyRound

open Heavy in
/-- heavy(len, s, M, out, cnt, fr) writes the remainders to fr, counts them, copies the heavy
elements, removes the remainders from the table, and returns the number of heavy elements. -/
def heavyBody (pResid pTally : ℕ) : Stmt :=
  .call pResid [v Len, v Src, k 1, v Modulus, v Free, v Free +' v Len] Res ;;
  .call pTally [v Len, v Free, v Count, k 1] Res ;;
  heavyCopy ;;
  .call pTally [v Len, v Free, v Count, k 0 -' k 1] Res ;;
  .set Result (v Written)

/-- The test of heavy: the remainder of `x` occurs at least twice among the remainders. -/
def isHeavy (Mo : ℕ) (L : List ℤ) (x : ℤ) : Bool :=
  decide (2 ≤ (keys Mo L).count (x % (Mo : ℤ)).toNat)

/-- The heavy elements among the first `i` elements of the list. -/
abbrev heavyPart (Mo : ℕ) (L : List ℤ) (i : ℕ) : List ℤ := Spec.passList (isHeavy Mo L) id L i

/-- The heavy elements among all elements of the list are the list of the heavy elements. -/
theorem heavyPart_length (Mo : ℕ) (L : List ℤ) : heavyPart Mo L L.length = heavyList Mo L := by
  rw [heavyPart, Spec.passList_length, List.map_id]
  rfl

/-- The state before round i of the loop of heavy: the heavy elements among the first i elements
are written, and no cell outside the output has changed. -/
def HeavyInv (μ : ℕ → ℤ) (s Mo out cnt fr : ℕ) (r : ℤ) (L : List ℤ) (i : ℕ) (σ : State) : Prop :=
  ∃ μ' : ℕ → ℤ,
    σ = ⟨frame [L.length, s, Mo, out, cnt, fr, r, i, (heavyPart Mo L i).length], μ'⟩ ∧
      Seg μ' out (heavyPart Mo L i) ∧ SameOutside μ μ' out L.length

/-- **A round of the loop of heavy** copies element i if it is heavy.  μ₀ is the memory at the start
of heavy (of C only the layout and the limits are used), μ the memory at the start of the loop.  The
conclusion has the form that `Ends.for` asks of a round. -/
theorem heavyRound_ends {d V s Mo out cnt cap fr i : ℕ} {r : ℤ} {μ₀ μ : ℕ → ℤ} {L : List ℤ}
    (C : BucketPre lim μ₀ d fr V Mo s cnt cap L) (counted : Counted μ fr cnt cap (keys Mo L))
    (hL : Seg μ s L) (O : HeavyOut fr s cnt cap out L.length) (hi : i < L.length) {σ : State}
    (hσ : HeavyInv μ s Mo out cnt fr r L i σ) :
    Ends lim P d heavyRound σ 22 fun σ' => σ'.loc Heavy.Idx = i ∧
      HeavyInv μ s Mo out cnt fr r L (i + 1)
        { σ' with loc := Function.update σ'.loc Heavy.Idx ((i : ℤ) + 1) } := by
  obtain ⟨μ', rfl, written, same⟩ := hσ
  have hcells := C.ok.cells
  light_facts C O C.ok
  simp only [collNeed] at hcells
  have hiK : i < (keys Mo L).length := by rwa [length_keys]
  have hq : (keys Mo L)[i] < Mo := keys_lt C.modulus_pos _ _ (List.getElem_mem hiK)
  have hqi : (keys Mo L)[i] = (L[i] % (Mo : ℤ)).toNat := by simp [keys]
  -- The three cells that the round reads have not changed.
  have hkey : μ' (fr + i) = ((keys Mo L)[i] : ℕ) :=
    (same _ (Or.inr (by omega))).trans (counted.keys.getElem hiK)
  have hcount : μ' (cnt + (keys Mo L)[i]) = ((keys Mo L).count (keys Mo L)[i] : ℤ) :=
    (same _ (by omega)).trans (counted.counts _ (by omega))
  have hread : μ' (s + i) = L[i] := (same _ (by omega)).trans (hL i hi)
  have hj : (heavyPart Mo L i).length ≤ i := Spec.length_passList_le _ _ _ _
  -- if 1 < mem[cnt + mem[fr + i]]
  refine Ends.iteLast (fun hheavy => ?_) (fun hlight => ?_)
    (by light_side [hkey])
  · have htwo : 2 ≤ (keys Mo L).count (keys Mo L)[i] :=
      Nat.succ_le_of_lt (by simpa [hkey, hcount] using hheavy)
    have hsucc : heavyPart Mo L (i + 1) = heavyPart Mo L i ++ [L[i]] :=
      Spec.passList_succ_of id hi (by simpa [isHeavy, ← hqi] using htwo)
    -- mem[out + j] := mem[s + i]
    light_store (out + (heavyPart Mo L i).length) L[i] using hread
    -- j := j + 1
    light_set ((heavyPart Mo L (i + 1)).length : ℤ) using hsucc
    exact ⟨by simp, Function.update μ' (out + (heavyPart Mo L i).length) L[i],
        by rw [update_frame_setLocal]; rfl, hsucc ▸ written.snoc _,
        same.update ⟨by omega, by omega⟩ _⟩
  · have hnottwo : ¬ 2 ≤ (keys Mo L).count (keys Mo L)[i] := fun htwo =>
      hlight (by simpa [hkey, hcount] using Nat.lt_of_succ_le htwo)
    have hsucc : heavyPart Mo L (i + 1) = heavyPart Mo L i :=
      Spec.passList_succ_of_not id hi (by simpa [isHeavy, ← hqi] using hnottwo)
    exact Ends.skip
      ⟨by simp, μ', by rw [update_frame_setLocal, hsucc]; rfl, hsucc ▸ written, same⟩

/-- **The loop of heavy** writes the heavy elements and leaves their number in the local Written. -/
theorem heavyCopy_ends {d V s Mo out cnt cap fr : ℕ} {r : ℤ} {μ₀ μ : ℕ → ℤ} {L : List ℤ}
    (C : BucketPre lim μ₀ d fr V Mo s cnt cap L) (counted : Counted μ fr cnt cap (keys Mo L))
    (hL : Seg μ s L) (O : HeavyOut fr s cnt cap out L.length) :
    Ends lim P d heavyCopy ⟨frame [L.length, s, Mo, out, cnt, fr, r], μ⟩ (30 * L.length + 10)
      (HeavyInv μ s Mo out cnt fr r L L.length) := by
  have hword := sq_add_le_word C.ok.word
  have hsq : (0 : ℤ) ≤ (L.length : ℤ) * L.length := by positivity
  -- j := 0
  light_set 0
  -- for i < len
  refine Ends.for (HeavyInv μ s Mo out cnt fr r L) L.length 22 ?start ?round ?done ?bound
  case start => exact ⟨μ, by simp [update_frame_setLocal], by simp, .refl⟩
  case round => exact fun i σ hi _ hσ => heavyRound_ends C counted hL O hi hσ
  case done => exact fun _ _ hσ => hσ
  case bound =>
    rintro i _ - - ⟨μ', rfl, -⟩
    simp

/-- **heavy** meets its specification. -/
theorem heavy_spec {p pResid pTally : ℕ} (hP : P[p]? = some (heavyBody pResid pTally))
    (hResid : ResidSpec lim P pResid) (hTally : TallySpec lim P pTally) : HeavySpec lim P p := by
  intro d fr V Mo s len out cnt cap S μ hmem O hok
  obtain ⟨L, rfl, hnd, rfl, C⟩ := hmem.exists_pre hok
  refine ⟨_, hP, ?_⟩
  have hout := O.below
  have hapc := O.apartTable
  have hM := C.modulus_pos
  light_facts C hok
  have hword := sq_add_le_word hok.word
  have hcells := hok.cells
  have hdepth := hok.depth
  have hsq : (0 : ℤ) ≤ (L.length : ℤ) * L.length := by positivity
  simp only [collNeed] at hcells hdepth
  -- resid(len, s, 1, M, fr, fr + len)
  light_call (C.keys_meets hResid) using tHeavy with _ μ₁ ⟨hkeys, kept₁⟩
  -- tally(len, fr, cnt, 1)
  light_call (C.count_meets hTally (length_keys Mo L) (keys_lt hM L) hkeys kept₁)
    using tHeavy with r μ₂ ⟨counted, kept₂⟩
  have hseg₂ : Seg μ₂ s L := C.list.keep
  -- the heavy elements are copied
  light_piece (heavyCopy_ends C counted hseg₂ O) using tHeavy with _ ⟨μ₃, rfl, written, same₃⟩
  rw [heavyPart_length] at written
  -- tally(len, fr, cnt, -1)
  light_call (C.uncount_meets hTally (length_keys Mo L) (keys_lt hM L)
    (counted.of_sameOutside same₃ hout hapc)) using tHeavy with _ μ₄ ⟨zero₄, same₄⟩
  have hnd' : (heavyList Mo L).Nodup := hnd.filter _
  have hcard : #(heavy L.toFinset Mo) = (heavyList Mo L).length := by
    rw [← heavyList_toFinset hnd hM, List.toFinset_card_of_nodup hnd']
  have hle : (heavyList Mo L).length ≤ L.length := List.length_filter_le _ _
  -- return the number of heavy elements
  refine Ends.setTo (#(heavy L.toFinset Mo) : ℤ) ⟨by simp,
    ⟨heavyList Mo L, hcard.symm, written.keep,
      hnd', heavyList_toFinset hnd hM⟩, ?_⟩ (by simp [hcard, heavyPart_length])
    (by simp [tHeavy]; omega)
  exact sameOn_of_zeroAt ((kept₂.then same₃ fun b hb => ⟨⟨hb.1.1, hb.2⟩, hb.1.2⟩).then same₄
    fun b hb => ⟨hb, hb.2⟩) C.zero zero₄

end Light.Sec3.ChanHe

end
end

section

/-!
# The reduction from 3SUM to Convolution-3SUM: the array of a node

Theorem 21(a), after [CH20, Theorem 5.1].
nodeArray(M, s₁, l₁, s₂, l₂, s₃, l₃, V, m, y, cnt, fr) writes the first `8 m²` cells of the
one-array instance of the node `(S₁, S₂, S₃, M)` (`ChanHe.Node.oneArray`) to `y`
(`nodeArray_spec`).  The array consists of c = 2m² groups of four cells; cell t of group i is the
cell y + 4i + t.

* With `W = 2V + 1` and `G = 3W + 1` the padding pattern `10G, W + G, W + 3G, -W + 4G` (`padVal`) is
  written to all groups (`pad_ends`).
* Then, for each of the three sets, a pass (`placeStmt`, `place_ends`) computes the remainders of
  the numbers sg · x, where x runs through the set and sg is 1 for the first two sets and -1 for the
  third; counts them in the count table; writes sg · x + g, for every x whose remainder r has the
  count 1, to cell off of group r (and of group r + M, for the third set; `placeRound_ends`,
  `PlaceInv`); and removes the counts again.  Here g is G, 3G, 4G and off is 1, 2, 3.
* In terms of the arrays of the reduction (`place_arr`): afterwards cell off of group i holds entry
  i of the array of the set, plus g (`place_col` for the first two sets, `place_colZ` for the
  third).
* The four kinds of cells make up the one-array instance (`oneArray_of_cells`); the parts are put
  together in `nodeArrayBody_ends`.

The three passes are the same piece of text, which reads its parameters from local variables.  It is
not a procedure of its own, so that the depth of calls is the one that the specification allows for.

From other files: `keys M L` is the list of the remainders of the numbers of L, as natural numbers;
`arr S M pd r` is the element of S with the remainder r if there is exactly one, and the padding
value pd otherwise; `arrZ` is the same for the negatives of S, repeated at r + M; `BucketPre` is
what coll and heavy assume about a set and the count table; `Counted` says that the remainders stand
at the free pointer and that the table holds how often each occurs.
-/

@[expose] public section

namespace Light.Sec3.ChanHe

open ThreeSumApsp ThreeSumApsp.ChanHe ThreeSumApsp.Spec.ChanHeArray

variable {lim : Limits} {P : Program} {d : ℕ}

/-! ## The local variables -/

namespace ArrLocals

/-- The local variables of nodeArray: the arguments M, s₁, l₁, s₂, l₂, s₃, l₃, V, m, y, cnt, fr; the
numbers W and G; a counter, an address, a remainder, a value and the result of a call, which the
padding loop and the passes use; the number 2m² of groups; the parameters of a pass, which are the
sign sg, the number g that is added, the address and the length of the set, the number of the cell
in its group, and the distance to the second cell; the free pointer behind the remainders; and the
padding pattern. -/
abbrev MOD : ℕ := 0
@[inherit_doc MOD] abbrev SET1 : ℕ := 1
@[inherit_doc MOD] abbrev LEN1 : ℕ := 2
@[inherit_doc MOD] abbrev SET2 : ℕ := 3
@[inherit_doc MOD] abbrev LEN2 : ℕ := 4
@[inherit_doc MOD] abbrev SET3 : ℕ := 5
@[inherit_doc MOD] abbrev LEN3 : ℕ := 6
@[inherit_doc MOD] abbrev VMAX : ℕ := 7
@[inherit_doc MOD] abbrev MMAX : ℕ := 8
@[inherit_doc MOD] abbrev ARRAY : ℕ := 9
@[inherit_doc MOD] abbrev CNT : ℕ := 10
@[inherit_doc MOD] abbrev FREE : ℕ := 11
@[inherit_doc MOD] abbrev WIDTH : ℕ := 12
@[inherit_doc MOD] abbrev GAP : ℕ := 13
@[inherit_doc MOD] abbrev IDX : ℕ := 14
@[inherit_doc MOD] abbrev ADDR : ℕ := 15
@[inherit_doc MOD] abbrev KEY : ℕ := 16
@[inherit_doc MOD] abbrev VAL : ℕ := 17
@[inherit_doc MOD] abbrev RES : ℕ := 18
@[inherit_doc MOD] abbrev GROUPS : ℕ := 19
@[inherit_doc MOD] abbrev SIGN : ℕ := 20
@[inherit_doc MOD] abbrev SHIFT : ℕ := 21
@[inherit_doc MOD] abbrev SRC : ℕ := 22
@[inherit_doc MOD] abbrev LEN : ℕ := 23
@[inherit_doc MOD] abbrev OFF : ℕ := 24
@[inherit_doc MOD] abbrev DIST : ℕ := 25
@[inherit_doc MOD] abbrev FR2 : ℕ := 26
@[inherit_doc MOD] abbrev PAD0 : ℕ := 27
@[inherit_doc MOD] abbrev PAD1 : ℕ := 28
@[inherit_doc MOD] abbrev PAD2 : ℕ := 29
@[inherit_doc MOD] abbrev PAD3 : ℕ := 30

end ArrLocals

/-- The arguments of nodeArray. -/
structure ArrArgs : Type where
  Mo : ℕ
  s₁ : ℕ
  l₁ : ℕ
  s₂ : ℕ
  l₂ : ℕ
  s₃ : ℕ
  l₃ : ℕ
  V : ℕ
  m : ℕ
  y : ℕ
  cnt : ℕ
  fr : ℕ

/-- The padding pattern: what cell t of a group holds before the passes. -/
def padVal (V : ℕ) (t : ℕ) : ℤ :=
  if t = 0 then 10 * (6 * V + 4) else if t = 1 then (2 * V + 1) + (6 * V + 4)
  else if t = 2 then (2 * V + 1) + 3 * (6 * V + 4) else -(2 * V + 1) + 4 * (6 * V + 4)

/-- The scratch variables of the padding loop and of a pass: counter, address, remainder, value,
result of a call, and the free pointer behind the remainders. -/
structure ArrScratch : Type where
  idx : ℤ
  ad : ℤ
  key : ℤ
  val : ℤ
  res : ℤ
  fr2 : ℤ

/-- The list of the local variables of nodeArray, once the constants have been computed. -/
abbrev arrLocals (a : ArrArgs) (x : ArrScratch) (sg g : ℤ) (s len off δ : ℕ) : List ℤ :=
  [a.Mo, a.s₁, a.l₁, a.s₂, a.l₂, a.s₃, a.l₃, a.V, a.m, a.y, a.cnt, a.fr, 2 * a.V + 1, 6 * a.V + 4,
    x.idx, x.ad, x.key, x.val, x.res, (2 * (a.m * a.m) : ℕ), sg, g, s, len, off, δ, x.fr2,
    padVal a.V 0, padVal a.V 1, padVal a.V 2, padVal a.V 3]

/-! ## The padding pattern -/

open ArrLocals in
/-- For i < 2m²: the four cells of group i become the padding pattern. -/
def padStmt : Stmt :=
  .for IDX (v GROUPS) (
    .store (v ARRAY +' k 4 *' v IDX) (v PAD0) ;;
    .store (v ARRAY +' k 4 *' v IDX +' k 1) (v PAD1) ;;
    .store (v ARRAY +' k 4 *' v IDX +' k 2) (v PAD2) ;;
    .store (v ARRAY +' k 4 *' v IDX +' k 3) (v PAD3))

/-- The memory before group j is written: the groups below j hold the pattern p, and no cell outside
the c groups has changed. -/
def PadInv (μ : ℕ → ℤ) (y c : ℕ) (p : ℕ → ℤ) (j : ℕ) (μ' : ℕ → ℤ) : Prop :=
  (∀ i < j, ∀ t < 4, μ' (y + 4 * i + t) = p t) ∧ SameOutside μ μ' y (4 * c)

/-- One more group. -/
theorem PadInv.succ {μ μ' : ℕ → ℤ} {y c j : ℕ} {p : ℕ → ℤ} (h : PadInv μ y c p j μ') (hj : j < c) :
    PadInv μ y c p (j + 1) (Function.update (Function.update (Function.update (Function.update μ'
      (y + 4 * j) (p 0)) (y + 4 * j + 1) (p 1)) (y + 4 * j + 2) (p 2)) (y + 4 * j + 3) (p 3)) := by
  refine ⟨fun i hi t ht => ?_, (((h.2.update ⟨by omega, by omega⟩ _).update ⟨by omega, by omega⟩
    _).update ⟨by omega, by omega⟩ _).update ⟨by omega, by omega⟩ _⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega), h.1 i hlt t ht]
  · interval_cases t <;> simp

/-- **The padding pattern** is written to all groups. -/
theorem pad_ends {μ : ℕ → ℤ} {a : ArrArgs} (hw : (lim.space : ℤ) ≤ lim.word)
    (hy : a.y + 4 * (2 * (a.m * a.m)) ≤ lim.space) {x : ArrScratch} {sg g : ℤ}
    {s len off δ : ℕ} :
    Ends lim P d padStmt ⟨frame (arrLocals a x sg g s len off δ), μ⟩ (42 * (2 * (a.m * a.m)) + 6)
      fun σ' => ∃ μ', PadInv μ a.y (2 * (a.m * a.m)) (padVal a.V) (2 * (a.m * a.m)) μ' ∧
        σ' = ⟨frame (arrLocals a { x with idx := (2 * (a.m * a.m) : ℕ) } sg g s len off δ),
          μ'⟩ := by
  -- for i < 2m²
  refine Ends.forFrame (PadInv μ a.y (2 * (a.m * a.m)) (padVal a.V)) (2 * (a.m * a.m))
    ⟨fun i hi => absurd hi (by omega), .refl⟩ ?round ?done
  case round =>
    intro j μ' hj inv
    -- mem[y + 4i] := p₀; mem[y + 4i + 1] := p₁; mem[y + 4i + 2] := p₂; mem[y + 4i + 3] := p₃
    light_store (a.y + 4 * j) (padVal a.V 0)
    light_store (a.y + 4 * j + 1) (padVal a.V 1)
    light_store (a.y + 4 * j + 2) (padVal a.V 2)
    light_store (a.y + 4 * j + 3) (padVal a.V 3)
    exact ⟨rfl, inv.succ hj⟩
  case done => exact fun μ' inv => ⟨μ', inv, rfl⟩

/-! ## One pass over a set -/

open ArrLocals in
/-- A round of the loop of a pass: key := mem[fr + j]; if mem[cnt + key] = 1 then
sg * mem[s + j] + g is written to the cells y + 4 key + off and y + 4 key + off + δ. -/
def placeRound : Stmt :=
  .set KEY (M (v FREE +' v IDX)) ;;
  .ite (M (v CNT +' v KEY) =' k 1)
    (.set ADDR (v ARRAY +' k 4 *' v KEY +' v OFF) ;;
     .set VAL (v SIGN *' M (v SRC +' v IDX) +' v SHIFT) ;;
     .store (v ADDR) (v VAL) ;;
     .store (v ADDR +' v DIST) (v VAL))
    .skip

open ArrLocals in
/-- The loop of a pass: a round for each j < len. -/
def placeLoop : Stmt := .for IDX (v LEN) placeRound

open ArrLocals in
/-- One pass.  The remainders of the numbers sg · x go to the cells from the free pointer and are
counted; the loop writes sg · x + g for every x whose remainder has the count 1; the counts are
removed. -/
def placeStmt (pResid pTally : ℕ) : Stmt :=
  .set FR2 (v FREE +' v LEN) ;;
  .call pResid [v LEN, v SRC, v SIGN, v MOD, v FREE, v FR2] RES ;;
  .call pTally [v LEN, v FREE, v CNT, k 1] RES ;;
  placeLoop ;;
  .call pTally [v LEN, v FREE, v CNT, k 0 -' k 1] RES

/-- The time of a pass over len numbers: remainders, counting, the loop, and removing the counts. -/
def tPlace (len V : ℕ) : ℕ := tResid len V + 2 * tTally len + 45 * len + 32

/-- The cells that a pass may write: the cells y + 4r + off and y + 4r + off + δ for r < M. -/
def PlaceCell (y off δ Mo b : ℕ) : Prop := ∃ r < Mo, b = y + 4 * r + off ∨ b = y + 4 * r + off + δ

/-- The memory μ' before element j of a pass is looked at.  μ is the memory before the loop, K the
list of the remainders, and val r what the cells of the remainder r are to hold.  The cells of the
remainders that have the count 1 and occur among the first j remainders hold their values, and no
other cell has changed. -/
structure PlaceInv (μ μ' : ℕ → ℤ) (y off δ Mo : ℕ) (K : List ℕ) (val : ℕ → ℤ) (j : ℕ) : Prop where
  cells : ∀ r < Mo, ∀ e, (e = 0 ∨ e = δ) → μ' (y + 4 * r + off + e) =
    if K.count r = 1 ∧ r ∈ K.take j then val r else μ (y + 4 * r + off + e)
  rest : SameOn (fun b => ¬ PlaceCell y off δ Mo b) μ μ'

namespace PlaceInv

variable {μ μ' : ℕ → ℤ} {y off δ Mo j : ℕ} {K : List ℕ} {val : ℕ → ℤ}

/-- Before the first element. -/
theorem zero : PlaceInv μ μ y off δ Mo K val 0 := ⟨fun r _ e _ => by simp, .refl⟩

/-- The first j + 1 remainders are the first j and remainder number j. -/
theorem mem_take_succ (hj : j < K.length) (r : ℕ) :
    r ∈ K.take (j + 1) ↔ r ∈ K.take j ∨ r = K[j] := by
  rw [List.take_succ_eq_append_getElem hj, List.mem_append, List.mem_singleton]

/-- An element whose remainder has the count 1 is written to its two cells. -/
theorem succ_one (h : PlaceInv μ μ' y off δ Mo K val j) (hj : j < K.length) (hlt : K[j] < Mo)
    (hone : K.count K[j] = 1) (hδ : δ = 0 ∨ 4 * Mo ≤ δ) :
    PlaceInv μ (Function.update (Function.update μ' (y + 4 * K[j] + off) (val K[j]))
      (y + 4 * K[j] + off + δ) (val K[j])) y off δ Mo K val (j + 1) := by
  refine ⟨fun r hr e he => ?_, fun b hb => ?_⟩
  · by_cases hrK : r = K[j]
    · subst hrK
      rw [if_pos ⟨hone, (mem_take_succ hj _).2 (Or.inr rfl)⟩]
      rcases he with rfl | rfl <;> simp [Function.update_apply]
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), h.cells r hr e he]
      simp only [mem_take_succ hj, hrK, or_false]
  · rw [Function.update_of_ne fun hEq => hb ⟨_, hlt, Or.inr hEq⟩,
      Function.update_of_ne fun hEq => hb ⟨_, hlt, Or.inl hEq⟩, h.rest b hb]

/-- An element whose remainder does not have the count 1 is passed over. -/
theorem succ_many (h : PlaceInv μ μ' y off δ Mo K val j) (hj : j < K.length)
    (hmany : K.count K[j] ≠ 1) : PlaceInv μ μ' y off δ Mo K val (j + 1) := by
  refine ⟨fun r hr e he => ?_, h.rest⟩
  rw [h.cells r hr e he]
  by_cases hrK : r = K[j]
  · subst hrK
    simp [hmany]
  · simp only [mem_take_succ hj, hrK, or_false]

/-- After the last element. -/
theorem done (h : PlaceInv μ μ' y off δ Mo K val K.length) {r : ℕ} (hr : r < Mo) {e : ℕ}
    (he : e = 0 ∨ e = δ) : μ' (y + 4 * r + off + e) =
      if K.count r = 1 then val r else μ (y + 4 * r + off + e) := by
  rw [h.cells r hr e he, List.take_length]
  by_cases hone : K.count r = 1
  · rw [if_pos ⟨hone, List.count_pos_iff.1 (by omega)⟩, if_pos hone]
  · rw [if_neg fun h => hone h.1, if_neg hone]

end PlaceInv

/-- What a pass assumes: what coll and heavy assume about the set and the count table; sg is 1
or -1; the array of ylen cells from y lies below the free pointer, apart from the set and the table,
and has room for the cells that the pass writes; off is the number of a cell in its group; the
second cell is the first one (δ = 0) or lies behind the first M groups; and sg · x + g fits in a
word. -/
structure PassPre (lim : Limits) (μ : ℕ → ℤ) (d : ℕ) (a : ArrArgs) (sg g : ℤ) (s off δ cap ylen : ℕ)
    (L : List ℤ) : Prop where
  bucket : BucketPre lim μ d a.fr a.V a.Mo s a.cnt cap L
  sign : sg = 1 ∨ sg = -1
  belowArr : a.y + ylen ≤ a.fr
  apartSet : Apart a.y ylen s L.length
  apartTable : Apart a.y ylen a.cnt cap
  room : 4 * a.Mo + δ ≤ ylen
  off_lt : off < 4
  dist : δ = 0 ∨ 4 * a.Mo ≤ δ
  value_le : |g| + a.V ≤ lim.word

section pass

variable {μ μ₀ : ℕ → ℤ} {a : ArrArgs} {sg g : ℤ} {s off δ cap ylen : ℕ} {L : List ℤ} {K : List ℕ}
  {val : ℕ → ℤ}

/-- A cell that a pass may write lies in the array. -/
theorem PassPre.placeCell_lt (H : PassPre lim μ₀ d a sg g s off δ cap ylen L) {b : ℕ}
    (hb : PlaceCell a.y off δ a.Mo b) : a.y ≤ b ∧ b < a.y + ylen := by
  obtain ⟨r, hr, hb⟩ := hb
  light_facts H
  omega

/-- **A round of the loop of a pass** looks at element j.  μ₀ is the memory at the start of the pass
(of H only the layout and the limits are used), μ the memory at the start of the loop, when the
remainders K have been counted, and μ' the memory before the round. -/
theorem placeRound_ends (H : PassPre lim μ₀ d a sg g s off δ cap ylen L)
    (hlen : K.length = L.length) (hlt : ∀ q ∈ K, q < a.Mo) (counted : Counted μ a.fr a.cnt cap K)
    (hL : Seg μ s L) (hval : ∀ j (hK : j < K.length) (hj : j < L.length), K.count K[j] = 1 →
      sg * L[j] + g = val K[j]) (x : ArrScratch) {j : ℕ} (hj : j < L.length) {μ' : ℕ → ℤ}
    (inv : PlaceInv μ μ' a.y off δ a.Mo K val j) :
    Ends lim P d placeRound
      ⟨frame (arrLocals a { x with idx := j } sg g s L.length off δ), μ'⟩ 37 fun σ' =>
      ∃ (x' : ArrScratch) (μ'' : ℕ → ℤ),
        σ' = ⟨frame (arrLocals a { x' with idx := j } sg g s L.length off δ), μ''⟩ ∧
        PlaceInv μ μ'' a.y off δ a.Mo K val (j + 1) := by
  light_facts H H.bucket H.bucket.ok
  have hcells := H.bucket.ok.cells
  simp only [collNeed] at hcells
  have hjK : j < K.length := hlen ▸ hj
  have hkey_lt := hlt _ (List.getElem_mem hjK)
  -- The three cells that the round reads lie outside the array, so they have not changed.
  have hout : ∀ b, (b < a.y ∨ a.y + ylen ≤ b) → μ' b = μ b := fun b hb =>
    inv.rest b fun ⟨r, hr, hEq⟩ => by omega
  have hkey : μ' (a.fr + j) = (K[j] : ℕ) := (hout _ (by omega)).trans (counted.keys.getElem hjK)
  have hcount : μ' (a.cnt + K[j]) = (K.count K[j] : ℤ) :=
    (hout _ (by omega)).trans (counted.counts _ (by omega))
  have hread : μ' (s + j) = L[j] := (hout _ (by omega)).trans (hL j hj)
  -- The value that is written fits in a word.
  have hV : |sg * L[j]| ≤ (a.V : ℤ) := by
    rcases H.sign with rfl | rfl <;> simpa using H.bucket.bounded.getElem hj
  have hprod := abs_le.1 hV
  have habs := abs_mul sg L[j]
  have hg' := abs_le.1 (le_refl |g|)
  -- key := mem[fr + j]
  light_set K[j] using hkey
  -- if mem[cnt + key] = 1
  light_if hone hmany : K.count K[j] = 1 using hcount
  · -- ad := y + 4 * key + off; w := sg * mem[s + j] + g
    light_set (a.y + 4 * K[j] + off : ℕ)
    light_set (sg * L[j] + g) using hread
    -- mem[ad] := w; mem[ad + δ] := w
    light_store (a.y + 4 * K[j] + off) (sg * L[j] + g)
    light_store (a.y + 4 * K[j] + off + δ) (sg * L[j] + g)
    refine ⟨⟨j, (a.y + 4 * K[j] + off : ℕ), K[j], sg * L[j] + g, x.res, x.fr2⟩, _, rfl, ?_⟩
    rw [hval j hjK hj hone]
    exact inv.succ_one hjK hkey_lt hone H.dist
  · light_skip
    exact ⟨{ x with key := K[j] }, μ', rfl, inv.succ_many hjK hmany⟩

/-- **The loop of a pass.**  μ₀ is the memory at the start of the pass, μ the memory at the start of
the loop. -/
theorem placeLoop_ends (H : PassPre lim μ₀ d a sg g s off δ cap ylen L) (hlen : K.length = L.length)
    (hlt : ∀ q ∈ K, q < a.Mo) (counted : Counted μ a.fr a.cnt cap K) (hL : Seg μ s L)
    (hval : ∀ j (hK : j < K.length) (hj : j < L.length), K.count K[j] = 1 →
      sg * L[j] + g = val K[j]) (x : ArrScratch) :
    Ends lim P d placeLoop ⟨frame (arrLocals a x sg g s L.length off δ), μ⟩ (45 * L.length + 6)
      fun σ' => ∃ (x' : ArrScratch) (μ' : ℕ → ℤ),
        σ' = ⟨frame (arrLocals a x' sg g s L.length off δ), μ'⟩ ∧
        PlaceInv μ μ' a.y off δ a.Mo K val L.length := by
  have hword := sq_add_le_word H.bucket.ok.word
  have hsq : (0 : ℤ) ≤ (L.length : ℤ) * L.length := by positivity
  -- for j < len; the scratch variables hold anything
  exact Ends.forShape
    (fun j x' μ' => ⟨frame (arrLocals a { x' with idx := j } sg g s L.length off δ), μ'⟩)
    (fun j μ' => PlaceInv μ μ' a.y off δ a.Mo K val j) L.length 37 x .zero
    (fun j x' μ' hj inv => placeRound_ends H hlen hlt counted hL hval x' hj inv)
    (fun x' μ' inv => ⟨_, μ', rfl, inv⟩)

/-- **One pass.**  val r is what the cells of the remainder r are to hold if r has the count 1. -/
theorem place_ends {pResid pTally : ℕ} (hR : ResidSpec lim P pResid) (hT : TallySpec lim P pTally)
    (H : PassPre lim μ d a sg g s off δ cap ylen L)
    (hval : ∀ j (hj : j < L.length),
      (keys a.Mo (L.map (sg * ·))).count ((sg * L[j]) % (a.Mo : ℤ)).toNat = 1 →
        sg * L[j] + g = val ((sg * L[j]) % (a.Mo : ℤ)).toNat) (x : ArrScratch) :
    Ends lim P d (placeStmt pResid pTally) ⟨frame (arrLocals a x sg g s L.length off δ), μ⟩
      (tPlace L.length a.V) fun σ' =>
      ∃ (x' : ArrScratch) (μ' : ℕ → ℤ), σ' = ⟨frame (arrLocals a x' sg g s L.length off δ), μ'⟩ ∧
        (∀ r < a.Mo, ∀ e, (e = 0 ∨ e = δ) → μ' (a.y + 4 * r + off + e) =
          if (keys a.Mo (L.map (sg * ·))).count r = 1 then val r
          else μ (a.y + 4 * r + off + e)) ∧
        SameOn (fun b => b < a.fr ∧ ¬ PlaceCell a.y off δ a.Mo b) μ μ' := by
  have C := H.bucket
  simp only [tPlace]
  have hlen : (keys a.Mo (L.map (sg * ·))).length = L.length := by simp
  have hlt := keys_lt C.modulus_pos (L.map (sg * ·))
  have hword := sq_add_le_word C.ok.word
  have hsq : (0 : ℤ) ≤ (L.length : ℤ) * L.length := by positivity
  light_facts H C C.ok
  have hcells := C.ok.cells
  have hdepth := C.ok.depth
  simp only [collNeed] at hcells hdepth
  -- fr' := fr + len
  light_set (a.fr + L.length : ℕ)
  -- resid(len, s, sg, M, fr, fr')
  light_call (C.resid_meets hR H.sign) with - μ₁ ⟨hkeys, kept₁⟩
  -- tally(len, fr, cnt, 1)
  light_call (C.count_meets hT hlen hlt hkeys kept₁) with res μ₂ ⟨counted, kept₂⟩
  -- the loop
  light_piece (placeLoop_ends H hlen hlt counted (C.list.of_sameOn kept₂ fun i hi => by omega)
    (fun j _ hj hone => by simpa [keys] using hval j hj (by simpa [keys] using hone))
    { x with res := res, fr2 := (a.fr + L.length : ℕ) }) with _ ⟨x₃, μ₃, rfl, inv⟩
  have same₃ : SameOutside μ₂ μ₃ a.y ylen := SameOn.mono inv.rest fun b hb hcell => by
    have := H.placeCell_lt hcell
    omega
  -- tally(len, fr, cnt, -1)
  light_call (C.uncount_meets hT hlen hlt (counted.of_sameOutside same₃ H.belowArr H.apartTable))
    with res' μ₄ ⟨zero₄, same₄⟩
  refine ⟨{ x₃ with res := res' }, μ₄, rfl, fun r hr e he => ?_, ?_⟩
  · have hcell := H.placeCell_lt (b := a.y + 4 * r + off + e) ⟨r, hr, by omega⟩
    rw [← hlen] at inv
    rw [same₄ _ (by omega), inv.done hr he, kept₂ _ (by omega)]
  · exact sameOn_of_zeroAt ((kept₂.then inv.rest fun b hb => ⟨⟨hb.1.1, hb.2⟩, hb.1.2⟩).then same₄
      fun b hb => ⟨hb, hb.2⟩) C.zero zero₄

/-- One pass, in terms of the array `arr` of the set of the numbers sg · x: if the cells hold pd + g
before, for a padding value pd, they hold the entries of the array, plus g, afterwards. -/
theorem place_arr {pResid pTally : ℕ} (hR : ResidSpec lim P pResid) (hT : TallySpec lim P pTally)
    (H : PassPre lim μ d a sg g s off δ cap ylen L) (hnd : L.Nodup) {pd : ℤ}
    (hpad : ∀ r < a.Mo, ∀ e, (e = 0 ∨ e = δ) → μ (a.y + 4 * r + off + e) = pd + g)
    (x : ArrScratch) :
    Ends lim P d (placeStmt pResid pTally) ⟨frame (arrLocals a x sg g s L.length off δ), μ⟩
      (tPlace L.length a.V) fun σ' =>
      ∃ (x' : ArrScratch) (μ' : ℕ → ℤ), σ' = ⟨frame (arrLocals a x' sg g s L.length off δ), μ'⟩ ∧
        (∀ r < a.Mo, ∀ e, (e = 0 ∨ e = δ) → μ' (a.y + 4 * r + off + e) =
          arr (L.map (sg * ·)).toFinset a.Mo pd r + g) ∧
        SameOn (fun b => b < a.fr ∧ ¬ PlaceCell a.y off δ a.Mo b) μ μ' := by
  have hM := H.bucket.modulus_pos
  have hnd' : (L.map (sg * ·)).Nodup := hnd.map fun u w huw => by
    rcases H.sign with rfl | rfl <;> simpa using huw
  refine (place_ends hR hT H (val := fun r => arr (L.map (sg * ·)).toFinset a.Mo pd r + g)
    (fun j hj hone => ?_) x).mono le_rfl ?_
  · have h := arr_of_count_eq_one hM hnd' pd (j := j) (by simpa using hj)
    simp only [List.getElem_map] at h
    rw [h hone]
  · rintro _ ⟨x', μ', rfl, hcells, hrest⟩
    refine ⟨x', μ', rfl, fun r hr e he => ?_, hrest⟩
    rw [hcells r hr e he]
    split_ifs with hone
    · rfl
    · rw [arr_of_count_ne_one hM hnd' pd hone, hpad r hr e he]

end pass

/-! ## A pass, in terms of the cells number off of the groups -/

/-- No cell below the free pointer has changed, except cell t of the c groups from y. -/
abbrev KeptCol (μ μ' : ℕ → ℤ) (fr y c t : ℕ) : Prop :=
  SameOn (fun b => b < fr ∧ ∀ i < c, b ≠ y + 4 * i + t) μ μ'

/-- A cell of another kind has not changed. -/
theorem KeptCol.cell {μ μ' : ℕ → ℤ} {fr y c t : ℕ} (h : KeptCol μ μ' fr y c t) {i t' : ℕ}
    (hb : y + 4 * i + t' < fr) (ht : t < 4 := by omega) (ht' : t' < 4 := by omega)
    (hne : t' ≠ t := by omega) : μ' (y + 4 * i + t') = μ (y + 4 * i + t') :=
  h _ ⟨hb, fun _ _ => by omega⟩

/-- The cells outside the array have not changed either. -/
theorem KeptCol.keptBut {μ μ' μ'' : ℕ → ℤ} {fr y c t : ℕ} (h : KeptCol μ' μ'' fr y c t)
    (hk : KeptBut μ μ' fr y (4 * c)) (ht : t < 4 := by omega) : KeptBut μ μ'' fr y (4 * c) :=
  hk.then h fun b hb => ⟨hb, hb.1, fun i hi => by have := hb.2; omega⟩

section column

variable {μ : ℕ → ℤ} {a : ArrArgs} {g pd : ℤ} {s off cap c : ℕ} {L : List ℤ} {pResid pTally : ℕ}

/-- **A pass for the first or the second set**: if cell off of each of the c groups holds pd + g
before, then afterwards cell off of group i holds entry i of the array of the set with the padding
value pd, plus g, and no other cell below the free pointer has changed. -/
theorem place_col (hR : ResidSpec lim P pResid) (hT : TallySpec lim P pTally)
    (H : PassPre lim μ d a 1 g s off 0 cap (4 * c) L) (hnd : L.Nodup)
    (hpad : ∀ i < c, μ (a.y + 4 * i + off) = pd + g) (x : ArrScratch) :
    Ends lim P d (placeStmt pResid pTally) ⟨frame (arrLocals a x 1 g s L.length off 0), μ⟩
      (tPlace L.length a.V) fun σ' =>
      ∃ (x' : ArrScratch) (μ' : ℕ → ℤ), σ' = ⟨frame (arrLocals a x' 1 g s L.length off 0), μ'⟩ ∧
        (∀ i < c, μ' (a.y + 4 * i + off) = arr L.toFinset a.Mo pd i + g) ∧
        KeptCol μ μ' a.fr a.y c off := by
  light_facts H
  refine (place_arr hR hT H hnd (pd := pd) (fun r hr e he => ?_) x).mono le_rfl ?_
  · obtain rfl : e = 0 := by omega
    exact hpad r (by omega)
  rintro _ ⟨x', μ', rfl, hcells, hrest⟩
  refine ⟨x', μ', rfl, fun i hi => ?_, SameOn.mono hrest fun b hb => ⟨hb.1, ?_⟩⟩
  · by_cases hiM : i < a.Mo
    · simpa using hcells i hiM 0 (Or.inl rfl)
    · rw [hrest _ ⟨by omega, fun ⟨r, hr, hEq⟩ => by omega⟩,
        arr_of_le H.bucket.modulus_pos _ _ (by omega), hpad i hi]
  · rintro ⟨r, hr, hEq⟩
    exact hb.2 r (by omega) (by omega)

/-- **The pass for the third set**: if cell off of each of the c groups holds -(2V + 1) + g before,
then afterwards cell off of group i holds entry i of the third array of the node, plus g, and no
other cell below the free pointer has changed. -/
theorem place_colZ (hR : ResidSpec lim P pResid) (hT : TallySpec lim P pTally)
    (H : PassPre lim μ d a (-1) g s off (4 * a.Mo) cap (4 * c) L) (hnd : L.Nodup)
    (hpad : ∀ i < c, μ (a.y + 4 * i + off) = -(2 * a.V + 1) + g) (x : ArrScratch) :
    Ends lim P d (placeStmt pResid pTally)
      ⟨frame (arrLocals a x (-1) g s L.length off (4 * a.Mo)), μ⟩
      (tPlace L.length a.V) fun σ' =>
      (∀ i < c, σ'.mem (a.y + 4 * i + off) = arrZ L.toFinset a.Mo a.V i + g) ∧
        KeptCol μ σ'.mem a.fr a.y c off := by
  light_facts H
  have himage : (L.map (-1 * ·)).toFinset = L.toFinset.image fun u => -u := by
    ext u
    simp
  refine (place_arr hR hT H hnd (pd := -(2 * a.V + 1)) (fun r hr e he => ?_) x).mono le_rfl ?_
  · rcases he with rfl | rfl
    · exact hpad r (by omega)
    · rw [show a.y + 4 * r + off + 4 * a.Mo = a.y + 4 * (r + a.Mo) + off by ring]
      exact hpad _ (by omega)
  rintro _ ⟨x', μ', rfl, hcells, hrest⟩
  rw [himage] at hcells
  refine ⟨fun i hi => ?_, SameOn.mono hrest fun b hb => ⟨hb.1, ?_⟩⟩
  · change μ' (a.y + 4 * i + off) = _
    unfold arrZ pad
    by_cases hiM : i < a.Mo
    · rw [if_pos (by omega), Nat.mod_eq_of_lt hiM]
      simpa using hcells i hiM 0 (Or.inl rfl)
    · by_cases hi2 : i < 2 * a.Mo
      · have h := hcells (i - a.Mo) (by omega) (4 * a.Mo) (Or.inr rfl)
        rw [show a.y + 4 * (i - a.Mo) + off + 4 * a.Mo = a.y + 4 * i + off by omega] at h
        rw [if_pos hi2, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        simpa using h
      · rw [if_neg hi2, hrest _ ⟨by omega, fun ⟨r, hr, hEq⟩ => by omega⟩, hpad i hi]
  · rintro ⟨r, hr, hEq | hEq⟩
    · exact hb.2 r (by omega) hEq
    · exact hb.2 (r + a.Mo) (by omega) (by omega)

end column

/-! ## The routine -/

open ArrLocals in
/-- The constants: W = 2V + 1, G = 3W + 1, the number 2m² of groups, and the padding pattern. -/
def arrConsts : Stmt :=
  .set WIDTH (k 2 *' v VMAX +' k 1) ;;
  .set GAP (k 3 *' v WIDTH +' k 1) ;;
  .set GROUPS (k 2 *' (v MMAX *' v MMAX)) ;;
  .set PAD0 (k 10 *' v GAP) ;;
  .set PAD1 (v WIDTH +' v GAP) ;;
  .set PAD2 (v WIDTH +' k 3 *' v GAP) ;;
  .set PAD3 (k 4 *' v GAP -' v WIDTH)

open ArrLocals in
/-- The pass for the first set: x + G goes to cell 1 of the group of its remainder. -/
def arrPass₁ (pResid pTally : ℕ) : Stmt :=
  .set SIGN (k 1) ;;
  .set SHIFT (v GAP) ;;
  .set SRC (v SET1) ;;
  .set LEN (v LEN1) ;;
  .set OFF (k 1) ;;
  .set DIST (k 0) ;;
  placeStmt pResid pTally

open ArrLocals in
/-- The pass for the second set: x + 3G goes to cell 2 of the group of its remainder.  The sign 1
and the distance 0 are as the first pass left them. -/
def arrPass₂ (pResid pTally : ℕ) : Stmt :=
  .set SHIFT (k 3 *' v GAP) ;; .set SRC (v SET2) ;; .set LEN (v LEN2) ;; .set OFF (k 2) ;;
  placeStmt pResid pTally

open ArrLocals in
/-- The pass for the third set: -x + 4G goes to cell 3 of the groups r and r + M, where r is the
remainder of -x. -/
def arrPass₃ (pResid pTally : ℕ) : Stmt :=
  .set SIGN (k 0 -' k 1) ;; .set SHIFT (k 4 *' v GAP) ;; .set SRC (v SET3) ;; .set LEN (v LEN3) ;;
  .set OFF (k 3) ;; .set DIST (k 4 *' v MOD) ;;
  placeStmt pResid pTally

/-- nodeArray(M, s₁, l₁, s₂, l₂, s₃, l₃, V, m, y, cnt, fr), over the procedures number pResid and
pTally. -/
def nodeArrayBody (pResid pTally : ℕ) : Stmt :=
  arrConsts ;; padStmt ;; arrPass₁ pResid pTally ;; arrPass₂ pResid pTally ;;
  arrPass₃ pResid pTally

/-- What nodeArray assumes, apart from the three sets: the modulus, the count table, the place of
the array, and the limits. -/
structure ArrPre (lim : Limits) (μ : ℕ → ℤ) (d n : ℕ) (a : ArrArgs) : Prop where
  modulus_pos : 1 ≤ a.Mo
  modulus_le : a.Mo ≤ a.m * a.m
  zero : ZeroAt μ a.cnt (a.m * a.m)
  belowTable : a.cnt + a.m * a.m ≤ a.fr
  belowArr : a.y + 4 * (2 * (a.m * a.m)) ≤ a.fr
  apartTable : Apart a.y (4 * (2 * (a.m * a.m))) a.cnt (a.m * a.m)
  ok : (nodeArrayNeed n a.V a.m).Ok lim a.fr d

/-- What nodeArray assumes about one of the three sets, given as the list L at s. -/
structure ArrSet (μ : ℕ → ℤ) (n : ℕ) (a : ArrArgs) (s : ℕ) (L : List ℤ) : Prop where
  list : Seg μ s L
  nodup : L.Nodup
  bounded : AbsLe L a.V
  le : L.length ≤ n
  below : s + L.length ≤ a.fr
  apartTable : Apart s L.length a.cnt (a.m * a.m)
  apartArr : Apart a.y (4 * (2 * (a.m * a.m))) s L.length

section routine

variable {μ μ' : ℕ → ℤ} {n : ℕ} {a : ArrArgs} {s : ℕ} {L : List ℤ} {pResid pTally : ℕ}

/-- The assumptions do not depend on the cells of the array. -/
theorem ArrPre.keptBut (h : ArrPre lim μ d n a)
    (hk : KeptBut μ μ' a.fr a.y (4 * (2 * (a.m * a.m)))) : ArrPre lim μ' d n a := by
  light_facts h
  exact { h with zero := fun q hq => (hk _ (by omega)).trans (h.zero q hq) }

/-- The assumptions about a set do not depend on the cells of the array. -/
theorem ArrSet.keptBut (h : ArrSet μ n a s L)
    (hk : KeptBut μ μ' a.fr a.y (4 * (2 * (a.m * a.m)))) : ArrSet μ' n a s L := by
  light_facts h
  exact { h with list := h.list.of_sameOn hk fun i hi => by omega }

/-- The numbers up to 64 (V + 1) fit in a word. -/
theorem ArrPre.word_le (h : ArrPre lim μ d n a) : 64 * ((a.V : ℤ) + 1) ≤ lim.word := by
  simpa using mul_le_word (x := 1) (y := 1) (z := 64 * (a.V + 1)) h.ok.word
    (Nat.one_le_pow _ _ (by omega)) (by omega) le_rfl

/-- What a pass assumes, from what nodeArray assumes. -/
theorem ArrPre.pass (h : ArrPre lim μ d n a) (hS : ArrSet μ n a s L) {sg g : ℤ} {off δ : ℕ}
    (hsg : sg = 1 ∨ sg = -1) (hoff : off < 4) (hδ : δ = 0 ∨ δ = 4 * a.Mo)
    (hg₀ : 0 ≤ g) (hg : g ≤ 32 * ((a.V : ℤ) + 1)) :
    PassPre lim μ d a sg g s off δ (a.m * a.m) (4 * (2 * (a.m * a.m))) L := by
  have hM := h.modulus_le
  have hword := h.word_le
  have hle := hS.le
  have habs := abs_of_nonneg hg₀
  exact
    { bucket :=
        { modulus_pos := h.modulus_pos
          modulus_le := hM
          bounded := hS.bounded
          list := hS.list
          zero := h.zero
          belowList := hS.below
          belowTable := h.belowTable
          apart := hS.apartTable
          ok := h.ok.mono (wordNeed_mono hle hM) (by simp only [collNeed, nodeArrayNeed]; omega)
            le_rfl }
      sign := hsg
      belowArr := h.belowArr
      apartSet := hS.apartArr
      apartTable := h.apartTable
      room := by omega
      off_lt := hoff
      dist := by omega
      value_le := by omega }

/-- **The constants** are computed. -/
theorem arrConsts_ends (h : ArrPre lim μ d n a) :
    Ends lim P d arrConsts
      ⟨frame [a.Mo, a.s₁, a.l₁, a.s₂, a.l₂, a.s₃, a.l₃, a.V, a.m, a.y, a.cnt, a.fr], μ⟩ 38
      fun σ' => σ' = ⟨frame (arrLocals a ⟨0, 0, 0, 0, 0, 0⟩ 0 0 0 0 0 0), μ⟩ := by
  have hword := h.word_le
  light_facts h h.ok
  have hnonneg : (0 : ℤ) ≤ (a.m : ℤ) * a.m := by positivity
  have habs : |6 * (a.V : ℤ) + 4| = 6 * a.V + 4 := abs_of_nonneg (by positivity)
  have hgroups : 8 * ((a.m : ℤ) * a.m) ≤ lim.space := by
    have : 8 * (a.m * a.m) ≤ lim.space := by omega
    exact_mod_cast this
  -- W := 2 V + 1; G := 3 W + 1; groups := 2 (m m)
  light_set (2 * a.V + 1)
  light_set (6 * a.V + 4)
  light_set (2 * (a.m * a.m) : ℕ)
  -- the padding pattern 10 G, W + G, W + 3 G, 4 G - W
  light_set (padVal a.V 0) using padVal
  light_set (padVal a.V 1) using padVal
  light_set (padVal a.V 2) using padVal
  light_set (padVal a.V 3) using padVal
  rfl

/-- **The pass for the first set.** -/
theorem arrPass₁_ends (hR : ResidSpec lim P pResid) (hT : TallySpec lim P pTally)
    (h : ArrPre lim μ d n a) (hS : ArrSet μ n a a.s₁ L) (hl : a.l₁ = L.length)
    (hpad : ∀ i < 2 * (a.m * a.m), μ (a.y + 4 * i + 1) = padVal a.V 1) {x : ArrScratch}
    {sg g : ℤ} {s len off δ : ℕ} :
    Ends lim P d (arrPass₁ pResid pTally) ⟨frame (arrLocals a x sg g s len off δ), μ⟩
      (12 + tPlace L.length a.V) fun σ' =>
      ∃ (x' : ArrScratch) (μ' : ℕ → ℤ),
        σ' = ⟨frame (arrLocals a x' 1 (6 * a.V + 4) a.s₁ L.length 1 0), μ'⟩ ∧
        (∀ i < 2 * (a.m * a.m), μ' (a.y + 4 * i + 1) =
          arr L.toFinset a.Mo (2 * a.V + 1) i + (6 * a.V + 4)) ∧
        KeptCol μ μ' a.fr a.y (2 * (a.m * a.m)) 1 := by
  have hword := h.word_le
  -- sg := 1; g := G; s := s₁; len := l₁; off := 1; δ := 0
  light_set 1
  light_set (6 * a.V + 4)
  light_set a.s₁
  light_set L.length using hl
  light_set (1 : ℕ)
  light_set (0 : ℕ)
  light_piece (place_col hR hT (h.pass hS (Or.inl rfl) (by omega) (Or.inl rfl)
    (by positivity) (by omega)) hS.nodup (pd := 2 * a.V + 1)
    (fun i hi => by rw [hpad i hi]; simp [padVal]) x)

/-- **The pass for the second set.** -/
theorem arrPass₂_ends (hR : ResidSpec lim P pResid) (hT : TallySpec lim P pTally)
    (h : ArrPre lim μ d n a) (hS : ArrSet μ n a a.s₂ L) (hl : a.l₂ = L.length)
    (hpad : ∀ i < 2 * (a.m * a.m), μ (a.y + 4 * i + 2) = padVal a.V 2) {x : ArrScratch}
    {g : ℤ} {s len off : ℕ} :
    Ends lim P d (arrPass₂ pResid pTally) ⟨frame (arrLocals a x 1 g s len off 0), μ⟩
      (10 + tPlace L.length a.V) fun σ' =>
      ∃ (x' : ArrScratch) (μ' : ℕ → ℤ),
        σ' = ⟨frame (arrLocals a x' 1 (3 * (6 * a.V + 4)) a.s₂ L.length 2 0), μ'⟩ ∧
        (∀ i < 2 * (a.m * a.m), μ' (a.y + 4 * i + 2) =
          arr L.toFinset a.Mo (2 * a.V + 1) i + 3 * (6 * a.V + 4)) ∧
        KeptCol μ μ' a.fr a.y (2 * (a.m * a.m)) 2 := by
  have hword := h.word_le
  have habs : |6 * (a.V : ℤ) + 4| = 6 * a.V + 4 := abs_of_nonneg (by positivity)
  -- g := 3 G; s := s₂; len := l₂; off := 2
  light_set (3 * (6 * a.V + 4))
  light_set a.s₂
  light_set L.length using hl
  light_set (2 : ℕ)
  light_piece (place_col hR hT (h.pass hS (Or.inl rfl) (by omega) (Or.inl rfl)
    (by positivity) (by omega)) hS.nodup (pd := 2 * a.V + 1)
    (fun i hi => by rw [hpad i hi]; simp [padVal]) x)

/-- **The pass for the third set.** -/
theorem arrPass₃_ends (hR : ResidSpec lim P pResid) (hT : TallySpec lim P pTally)
    (h : ArrPre lim μ d n a) (hS : ArrSet μ n a a.s₃ L) (hl : a.l₃ = L.length)
    (hpad : ∀ i < 2 * (a.m * a.m), μ (a.y + 4 * i + 3) = padVal a.V 3) {x : ArrScratch}
    {sg g : ℤ} {s len off δ : ℕ} :
    Ends lim P d (arrPass₃ pResid pTally) ⟨frame (arrLocals a x sg g s len off δ), μ⟩
      (18 + tPlace L.length a.V) fun σ' =>
      (∀ i < 2 * (a.m * a.m), σ'.mem (a.y + 4 * i + 3) =
        arrZ L.toFinset a.Mo a.V i + 4 * (6 * a.V + 4)) ∧
      KeptCol μ σ'.mem a.fr a.y (2 * (a.m * a.m)) 3 := by
  have hword := h.word_le
  have habs : |6 * (a.V : ℤ) + 4| = 6 * a.V + 4 := abs_of_nonneg (by positivity)
  light_facts h h.ok
  -- sg := -1; g := 4 G; s := s₃; len := l₃; off := 3; δ := 4 M
  light_set (-1)
  light_set (4 * (6 * a.V + 4))
  light_set a.s₃
  light_set L.length using hl
  light_set (3 : ℕ)
  light_set (4 * a.Mo : ℕ)
  light_piece (place_colZ hR hT (h.pass hS (Or.inr rfl) (by omega) (Or.inr rfl)
    (by positivity) (by omega)) hS.nodup (fun i hi => by rw [hpad i hi]; simp [padVal]) x)

/-- The four kinds of cells make up the one-array instance of the node. -/
theorem oneArray_of_cells {ν : Node} {V y c : ℕ} (h₀ : ∀ i < c, μ (y + 4 * i + 0) = padVal V 0)
    (h₁ : ∀ i < c, μ (y + 4 * i + 1) = arr ν.S₁ ν.M (2 * V + 1) i + (6 * V + 4))
    (h₂ : ∀ i < c, μ (y + 4 * i + 2) = arr ν.S₂ ν.M (2 * V + 1) i + 3 * (6 * V + 4))
    (h₃ : ∀ i < c, μ (y + 4 * i + 3) = arrZ ν.S₃ ν.M V i + 4 * (6 * V + 4)) :
    ∀ u < 4 * c, μ (y + u) = ν.oneArray V u := by
  intro u hu
  obtain ⟨i, t, ht, rfl⟩ : ∃ i t, t < 4 ∧ u = 4 * i + t :=
    ⟨u / 4, u % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod u 4).symm⟩
  obtain ⟨c₀, c₁, c₂, c₃⟩ := oneArray_cells ν V i
  rw [← Nat.add_assoc]
  interval_cases t
  · rw [h₀ i (by omega), Nat.add_zero, c₀]
    simp [padVal]
  · rw [h₁ i (by omega), c₁]
  · rw [h₂ i (by omega), c₂]
  · rw [h₃ i (by omega), c₃]

/-- **The whole routine**, for the arguments a and the three sets as lists. -/
theorem nodeArrayBody_ends {L₁ L₂ L₃ : List ℤ} (hR : ResidSpec lim P pResid)
    (hT : TallySpec lim P pTally) (h : ArrPre lim μ d n a) (hS₁ : ArrSet μ n a a.s₁ L₁)
    (hS₂ : ArrSet μ n a a.s₂ L₂) (hS₃ : ArrSet μ n a a.s₃ L₃) (hl₁ : a.l₁ = L₁.length)
    (hl₂ : a.l₂ = L₂.length) (hl₃ : a.l₃ = L₃.length) :
    Ends lim P d (nodeArrayBody pResid pTally)
      ⟨frame [a.Mo, a.s₁, a.l₁, a.s₂, a.l₂, a.s₃, a.l₃, a.V, a.m, a.y, a.cnt, a.fr], μ⟩
      (42 * (2 * (a.m * a.m)) + tPlace L₁.length a.V + tPlace L₂.length a.V + tPlace L₃.length a.V
        + 84) fun σ' =>
      (∀ u < 4 * (2 * (a.m * a.m)), σ'.mem (a.y + u) =
        Node.oneArray ⟨L₁.toFinset, L₂.toFinset, L₃.toFinset, a.Mo⟩ a.V u) ∧
      KeptBut μ σ'.mem a.fr a.y (4 * (2 * (a.m * a.m))) := by
  light_facts h h.ok
  -- the constants
  light_piece (arrConsts_ends h) with _ rfl
  -- the padding pattern
  light_piece (pad_ends h.ok.space (by omega)) with _ ⟨μ₀, ⟨hpad, same₀⟩, rfl⟩
  have kept₀ : KeptBut μ μ₀ a.fr a.y (4 * (2 * (a.m * a.m))) := SameOn.mono same₀ fun _ hb => hb.2
  -- the first set
  light_piece (arrPass₁_ends hR hT (h.keptBut kept₀) (hS₁.keptBut kept₀) hl₁
    fun i hi => hpad i hi 1 (by omega)) with _ ⟨x₁, μ₁, rfl, col₁, same₁⟩
  have kept₁ := same₁.keptBut kept₀
  -- the second set
  light_piece (arrPass₂_ends hR hT (h.keptBut kept₁) (hS₂.keptBut kept₁) hl₂
    fun i hi => (same₁.cell (by omega)).trans (hpad i hi 2 (by omega)))
    with _ ⟨x₂, μ₂, rfl, col₂, same₂⟩
  have kept₂ := same₂.keptBut kept₁
  -- the third set
  light_piece (arrPass₃_ends hR hT (h.keptBut kept₂) (hS₃.keptBut kept₂) hl₃
    fun i hi => (same₂.cell (by omega)).trans ((same₁.cell (by omega)).trans
      (hpad i hi 3 (by omega)))) with ⟨_, μ₃⟩ ⟨col₃, same₃⟩
  -- Each pass has left the cells of the other kinds as they were.
  refine ⟨oneArray_of_cells (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_) col₃,
    same₃.keptBut kept₂⟩
  · exact (same₃.cell (by omega)).trans
      ((same₂.cell (by omega)).trans
        ((same₁.cell (by omega)).trans (hpad i hi 0 (by omega))))
  · exact (same₃.cell (by omega)).trans
      ((same₂.cell (by omega)).trans (col₁ i hi))
  · exact (same₃.cell (by omega)).trans (col₂ i hi)

end routine

/-- **nodeArray meets its specification**, in every program that holds its body and meets the
specifications of the two routines that it calls. -/
theorem nodeArray_spec {p pResid pTally : ℕ} (hp : P[p]? = some (nodeArrayBody pResid pTally))
    (hR : ResidSpec lim P pResid) (hT : TallySpec lim P pTally) : NodeArraySpec lim P p := by
  rintro ⟨⟨fr, n, V, m, np, pr, cnt⟩, ⟨s₁, l₁, S₁⟩, ⟨s₂, l₂, S₂⟩, ⟨s₃, l₃, S₃⟩⟩ Mo y μ
    ⟨henv, h₁, h₂, h₃⟩ hM hMm ⟨hy, ay₁, ay₂, ay₃, ayc⟩ d hok
  obtain ⟨L₁, rfl, seg₁, nodup₁, rfl⟩ : SetAt μ s₁ l₁ S₁ := h₁.set
  obtain ⟨L₂, rfl, seg₂, nodup₂, rfl⟩ : SetAt μ s₂ l₂ S₂ := h₂.set
  obtain ⟨L₃, rfl, seg₃, nodup₃, rfl⟩ : SetAt μ s₃ l₃ S₃ := h₃.set
  have hsq : 8 * m ^ 2 = 4 * (2 * (m * m)) := by ring
  dsimp only at hy ay₁ ay₂ ay₃ ayc hM hMm hok ⊢
  rw [hsq] at hy ay₁ ay₂ ay₃ ayc ⊢
  refine .of_body hp ((nodeArrayBody_ends (n := n)
    (a := ⟨Mo, s₁, L₁.length, s₂, L₂.length, s₃, L₃.length, V, m, y, cnt, fr⟩) hR hT
    ⟨hM, hMm, henv.zero, henv.belowCnt, hy, ayc, hok⟩
    ⟨seg₁, nodup₁, fun x hx => h₁.bdd x (List.mem_toFinset.2 hx), h₁.le, h₁.below, h₁.apart, ay₁⟩
    ⟨seg₂, nodup₂, fun x hx => h₂.bdd x (List.mem_toFinset.2 hx), h₂.le, h₂.below, h₂.apart, ay₂⟩
    ⟨seg₃, nodup₃, fun x hx => h₃.bdd x (List.mem_toFinset.2 hx), h₃.le, h₃.below, h₃.apart, ay₃⟩
    rfl rfl rfl).mono ?_ fun _ h => h)
  simp only [tNodeArray, tPlace, sq]
  omega

end Light.Sec3.ChanHe

end
end

section

/-!
# The arithmetic of the reduction from 3SUM to Convolution-3SUM

Theorem 21(a), after [CH20, Theorem 5.1]. Two statements about the time and
the need of the host (`chTime`, `chNeed`), which are explicit expressions in the number n of
integers and the bound on their absolute values.

* The need is polynomially bounded if the need of the solver of Convolution-3SUM is
  (`polyNeed_chNeed`).
* For inputs of absolute value at most n^κ, the host's own work is n^{3/2} times a polylogarithm, it
  calls the solver polylogarithmically often, and all calls are at the same length, which is n times
  a polylogarithm, and with the same bound on the numbers, which is polynomial in n. This gives the
  transfer of running times (`claim_CH20_Theorem_5_1_of_host`).

Both are proved by following the expressions, in the calculus `Scale.SoftO` of orders of growth:
`SoftOSqrtPow F i` says that F(n) is at most a polylogarithm times (⌊√n⌋ + 1)^i, and `PolyBounded F`
that F(n, U) is at most a polynomial in (n + 1)(U + 1).
-/

@[expose] public section

namespace Light.Sec3.ChanHe

open ThreeSumApsp ThreeSumApsp.ChanHe Finset

/-! ## The host on inputs of absolute value at most `n^k` -/

/-- The bound `V = 2 n^k` with which the host works. -/
abbrev boundAt (k n : ℕ) : ℕ := 2 * n ^ k

/-- The host's own work. -/
def ownAt (k n : ℕ) : ℕ := 20 * k + 40 + coreOwn n (boundAt k n)

/-- The number of calls of the solver. -/
def callsAt (k n : ℕ) : ℕ := coreCalls n (boundAt k n)

/-- The bound on the numbers of the instances that the solver is asked. -/
def magAt (k n : ℕ) : ℕ := 60 * boundAt k n + 40

/-- The time of the host is its own work plus the calls of the solver, which are all at one length
and with one bound. -/
theorem chTime_eq {k n U : ℕ} (hU : U ≤ n ^ k) (Tn : ℕ → ℕ → ℕ) :
    chTime k Tn n U = ownAt k n + callsAt k n * Tn (lenOf k n) (magAt k n) := by
  simp only [chTime, coreTime, lenOf, ownAt, callsAt, magAt, boundAt, max_eq_right hU]
  omega

namespace ClaimF

/-! ## The time functions at the bound `V = 2 n^k`

In `SoftOSqrtPow F i` the index 0 stands for a polylogarithm, 1 for `Õ(√n)`, 2 for `Õ(n)` and 3 for
`Õ(n^{3/2})`.  The bound `m` on the primes has the index 1 (`softO_mPar`). -/

section own

variable (k : ℕ)

/-- The number of candidate primes, which is at most the bound `m` on the primes. -/
abbrev numPrimes (n : ℕ) : ℕ := #(Nat.primesLE (mPar n (boundAt k n)))

/-- The number of candidate primes is `Õ(√n)`. -/
theorem softO_numPrimes : SoftOSqrtPow (numPrimes k) 1 :=
  (softO_mPar k).of_le fun _ _ => Nat.card_primesLE_le _

/-- One remainder takes a step for each binary digit. -/
theorem softO_tEmod : SoftOSqrtPow (fun n => tEmod (boundAt k n)) 0 := by
  unfold tEmod
  growth_sqrt []

/-- The remainders of `n` numbers. -/
theorem softO_tResid : SoftOSqrtPow (fun n => tResid n (boundAt k n)) 2 := by
  unfold tResid
  growth_sqrt [softO_tEmod k]

/-- One pass over `n` remainders. -/
theorem softO_tTally : SoftOSqrtPow (fun n => tTally n) 2 := by
  unfold tTally
  growth_sqrt []

/-- The colliding pairs of a set of `n` numbers modulo one prime. -/
theorem softO_tColl : SoftOSqrtPow (fun n => tColl n (boundAt k n)) 2 := by
  unfold tColl
  growth_sqrt [softO_tResid k, softO_tTally]

/-- The heavy elements of a set of `n` numbers. -/
theorem softO_tHeavy : SoftOSqrtPow (fun n => tHeavy n (boundAt k n)) 2 := by
  unfold tHeavy
  growth_sqrt [softO_tResid k, softO_tTally]

/-- One search goes through the `Õ(√n)` candidate primes, at `Õ(n)` steps each. -/
theorem softO_tSearch : SoftOSqrtPow (fun n => tSearch (numPrimes k n) n n n (boundAt k n)) 3 := by
  unfold tSearch
  growth_sqrt [softO_numPrimes k, softO_tColl k]

/-- The modulus of a node: two searches. -/
theorem softO_tModulus :
    SoftOSqrtPow (fun n => tModulus (numPrimes k n) n n n (boundAt k n)) 3 := by
  unfold tModulus
  growth_sqrt [softO_tSearch k, softO_tColl k]

/-- The array of a node has `O(m²) = Õ(n)` cells. -/
theorem softO_tNodeArray :
    SoftOSqrtPow (fun n => tNodeArray (mPar n (boundAt k n)) n n n (boundAt k n)) 2 := by
  unfold tNodeArray
  growth_sqrt [softO_mPar k, softO_tResid k, softO_tTally]

/-- One call of the recursive procedure, without the call of the solver. -/
theorem softO_nodeOwn :
    SoftOSqrtPow (fun n => nodeOwn n (boundAt k n) (mPar n (boundAt k n)) (numPrimes k n)) 3 := by
  unfold nodeOwn
  growth_sqrt [softO_tModulus k, softO_tNodeArray k, softO_tHeavy k]

/-- The recursive procedure is called polylogarithmically often for one three-set input. -/
theorem softO_callsB : SoftOSqrtPow (fun n => callsB n) 0 := by
  unfold callsB
  growth_sqrt [Scale.SoftO.of_forall_le three_pow_fuel_le]

/-- The routines params and prep cost `Õ(n)`. -/
theorem softO_tSetup : SoftOSqrtPow (fun n => tSetup n (boundAt k n)) 2 := by
  unfold tSetup tParams tPrep tLog2 tPrimes tSort tDistinct tBits
  growth_sqrt [softO_wPar k, softO_mPar k, softO_Lam k]

/-- The host's own work is `Õ(n^{3/2})`. -/
theorem softO_ownAt : SoftOSqrtPow (ownAt k) 3 := by
  unfold ownAt coreOwn inputsB tPick tTwice tZeroThree
  growth_sqrt [softO_tSetup k, softO_nodeOwn k, softO_callsB, softO_Lam k]

/-- The host calls the solver polylogarithmically often. -/
theorem softO_callsAt : SoftOSqrtPow (callsAt k) 0 := by
  unfold callsAt coreCalls inputsB
  growth_sqrt [softO_callsB, softO_Lam k]

end own

end ClaimF

/-- **The need of the host is polynomially bounded** if the need of the solver is.  The number of
binary digits and the number of levels of the recursion are at most linear. -/
theorem polyNeed_chNeed (κ : ℕ) (r : ℕ → ℕ → Need) (hr : PolyNeed r) : PolyNeed (chNeed κ r) := by
  have hfuel : ∀ n, fuel n ≤ 3 * (n + 2) := fun n => by
    have h1 : height n ≤ Nat.log 2 n + 2 := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
    have h2 : Nat.log 2 n ≤ n := Nat.log_le_self _ _
    unfold fuel
    omega
  have hm : PolyBounded fun n U => mPar n (2 * max U (n ^ κ)) := by
    unfold mPar wPar Lam
    growth_poly []
  unfold chNeed coreNeed coreCells nodesNeed modulusNeed wordNeed Lam
  poly_need [hr.word, hr.cells, hr.depth, hm, Scale.SoftO.of_forall_le hfuel]

/-- [CH20, Theorem 5.1] for programs of the light language, from the host: 3SUM from
Convolution-3SUM.  For inputs of absolute value at most `n^κ` the host is taken with the parameter
`k = ⌈κ⌉`. -/
theorem claim_CH20_Theorem_5_1_of_host (h : ∀ κ : ℕ, IsHost c3Task s3Task (chTime κ) (chNeed κ)) :
    Claim.CH20_Theorem_5_1 lightModel := by
  intro κ _
  have hκ : κ ≤ ⌈κ⌉₊ := Nat.le_ceil κ
  generalize ⌈κ⌉₊ = k at hκ
  refine ⟨fun n => ownAt k n, fun n => callsAt k n, fun n => magAt k n, lenOf k, 160, k,
    (ClaimF.softO_ownAt k).isPowPolylog (by norm_num),
    (ClaimF.softO_callsAt k).isPowPolylog (by norm_num), isPowPolylog_lenOf k,
    fun n hn => ⟨one_le_lenOf k n, ?_, ?_⟩, ?_⟩
  · exact Nat.one_le_cast.2 (by unfold magAt boundAt; omega)
  · have hpow : 1 ≤ n ^ k := Nat.one_le_pow _ _ hn
    have hmag : magAt k n ≤ 160 * n ^ k := by unfold magAt boundAt; omega
    rw [Real.rpow_natCast]
    change (magAt k n : ℝ) ≤ _
    exact_mod_cast hmag
  rintro T ⟨P, p, Tn, r, hr, hsol, hT⟩
  obtain ⟨R, p', hsol'⟩ := (h k).1 P p Tn r hsol
  refine ⟨timeUpTo (chTime k Tn), hsol'.solvedIn ((h k).2 r hr), fun n hn =>
    timeUpTo_le fun U hU => ?_⟩
  have hUk : U ≤ n ^ k := by
    have hle : (U : ℝ) ≤ (n : ℝ) ^ (k : ℝ) := (hU.trans_eq (max_eq_left (by positivity))).trans
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hκ)
    rw [Real.rpow_natCast] at hle
    exact_mod_cast hle
  rw [chTime_eq hUk]
  push_cast
  gcongr
  exact hT _ _ _ (one_le_lenOf k n) (by unfold magAt boundAt; omega) le_rfl

end Light.Sec3.ChanHe

end
end

section

/-!
# Theorem 21(a): Convolution-3SUM reduces to Exact Triangle

[VW13, Theorem 4.3] in the form needed for Theorem 21(a): Convolution-3SUM on `N < t²`
numbers becomes `2t` instances of Exact Triangle on `t` vertices per part.  In instance `s` the
triangle `(a, b, c)` stands for the pair `i = at + b`, `j = ct + s - b` (`convTemplate`).  Every
solution is such a triangle (`exists_hasZeroTriangle`), and a zero triangle is a solution, because
an index out of range gives a weight so large that the sum is positive
(`convolution3SUM_of_isZeroTriangle`).  Together: `convolution3SUM_iff`, and with `t = ⌊√N⌋ + 1`,
`theorem_21a_convolution_to_exact`.
-/

@[expose] public section

namespace ThreeSumApsp

namespace Theorem21

/-- Instance `s` of the reduction from Convolution-3SUM.  The triangle `(a, b, c)` stands for the
pair `i = a t + b`, `j = c t + s - b`, for which `i + j = (a + c) t + s`: the edge `(a, b)` carries
`x_i`, the edge `(b, c)` carries `x_j`, and the edge `(a, c)` carries `-x_{i+j}`.  An edge whose
index is out of range gets the filler weight. -/
def convTemplate (t N s : ℕ) : TriangleTemplate t N where
  eAB a b := if h : a.val * t + b.val < N then some (false, ⟨a.val * t + b.val, h⟩) else none
  eBC b c :=
    if h : b.val ≤ c.val * t + s ∧ c.val * t + s - b.val < N then
      some (false, ⟨c.val * t + s - b.val, h.2⟩)
    else none
  eAC a c :=
    if h : (a.val + c.val) * t + s < N then some (true, ⟨(a.val + c.val) * t + s, h⟩) else none

/-- The weight of the edge `(a, b)`. -/
theorem convTemplate_AB {t N s : ℕ} {x : Fin N → ℤ} {fill : ℤ} (a b : Fin t) :
    templateWeight x fill ((convTemplate t N s).eAB a b)
      = if h : a.val * t + b.val < N then x ⟨a.val * t + b.val, h⟩ else fill := by
  simp only [convTemplate]
  split <;> rfl

/-- The weight of the edge `(b, c)`. -/
theorem convTemplate_BC {t N s : ℕ} {x : Fin N → ℤ} {fill : ℤ} (b c : Fin t) :
    templateWeight x fill ((convTemplate t N s).eBC b c)
      = if h : b.val ≤ c.val * t + s ∧ c.val * t + s - b.val < N then
          x ⟨c.val * t + s - b.val, h.2⟩ else fill := by
  simp only [convTemplate]
  split <;> rfl

/-- The weight of the edge `(a, c)`. -/
theorem convTemplate_AC {t N s : ℕ} {x : Fin N → ℤ} {fill : ℤ} (a c : Fin t) :
    templateWeight x fill ((convTemplate t N s).eAC a c)
      = if h : (a.val + c.val) * t + s < N then -x ⟨(a.val + c.val) * t + s, h⟩ else fill := by
  simp only [convTemplate]
  split <;> rfl

/-- A solution `(i, j)` is the triangle `(⌊i/t⌋, i mod t, ⌊j/t⌋)` of the instance
`s = (j mod t) + (i mod t)`. -/
private theorem exists_hasZeroTriangle {t N : ℕ} {x : Fin N → ℤ} {fill : ℤ} (hNt : N < t * t)
    {i j : Fin N} (hij : i.val + j.val < N) (h : x i + x j = x ⟨i.val + j.val, hij⟩) :
    ∃ s < 2 * t, ((convTemplate t N s).instantiate x fill).HasZeroTriangle := by
  have ht : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hit := Nat.mod_lt i.val ht
  have hjt := Nat.mod_lt j.val ht
  have hj := Nat.div_add_mod' j.val t
  -- The three indices are `i`, `j` and `i + j`, so they are in range.
  have hAB : i.val / t * t + i.val % t = i.val := Nat.div_add_mod' i.val t
  have hBC : j.val / t * t + (j.val % t + i.val % t) - i.val % t = j.val := by omega
  have hAC : (i.val / t + j.val / t) * t + (j.val % t + i.val % t) = i.val + j.val := by
    rw [Nat.add_mul]
    omega
  refine ⟨j.val % t + i.val % t, by omega, ⟨i.val / t, Nat.div_lt_of_lt_mul (i.isLt.trans hNt)⟩,
    ⟨i.val % t, hit⟩, ⟨j.val / t, Nat.div_lt_of_lt_mul (j.isLt.trans hNt)⟩, ?_⟩
  simp only [TriangleInstance.IsZeroTriangle, TriangleInstance.S, TriangleTemplate.instantiate,
    convTemplate_AB, convTemplate_BC, convTemplate_AC]
  rw [dif_pos (hAB.trans_lt i.isLt), dif_pos ⟨by omega, hBC.trans_lt j.isLt⟩,
    dif_pos (hAC.trans_lt hij)]
  simp only [hAB, hBC, hAC, Fin.eta, h]
  ring

/-- With the filler `2U + 1`, every weight is at least `-U`. -/
private theorem neg_le_templateWeight {N : ℕ} {x : Fin N → ℤ} {U : ℤ} (hU : 0 ≤ U)
    (hx : ∀ i, |x i| ≤ U) (o : Option (Bool × Fin N)) : -U ≤ templateWeight x (2 * U + 1) o := by
  rcases o with _ | ⟨_ | _, i⟩ <;> simp only [templateWeight]
  · omega
  · exact (abs_le.mp (hx i)).1
  · exact neg_le_neg (abs_le.mp (hx i)).2

/-- A zero triangle of an instance with the filler `2U + 1` is a solution. -/
private theorem convolution3SUM_of_isZeroTriangle {t N s : ℕ} {x : Fin N → ℤ} {U : ℤ} (hU : 0 ≤ U)
    (hx : ∀ i, |x i| ≤ U) {a b c : Fin t}
    (h : ((convTemplate t N s).instantiate x (2 * U + 1)).IsZeroTriangle a b c) :
    Convolution3SUM x := by
  simp only [TriangleInstance.IsZeroTriangle, TriangleInstance.S, TriangleTemplate.instantiate] at h
  have hgeAB := neg_le_templateWeight hU hx ((convTemplate t N s).eAB a b)
  have hgeBC := neg_le_templateWeight hU hx ((convTemplate t N s).eBC b c)
  have hgeAC := neg_le_templateWeight hU hx ((convTemplate t N s).eAC a c)
  -- One filler `2U + 1` and two weights that are at least `-U` have a positive sum, so the three
  -- indices are in range.
  have hAB : a.val * t + b.val < N := by
    by_contra hout
    rw [convTemplate_AB, dif_neg hout] at h
    omega
  have hBC : b.val ≤ c.val * t + s ∧ c.val * t + s - b.val < N := by
    by_contra hout
    rw [convTemplate_BC, dif_neg hout] at h
    omega
  have hAC : (a.val + c.val) * t + s < N := by
    by_contra hout
    rw [convTemplate_AC, dif_neg hout] at h
    omega
  rw [convTemplate_AB, convTemplate_BC, convTemplate_AC, dif_pos hAB, dif_pos hBC, dif_pos hAC] at h
  -- The triangle stands for `i = at + b` and `j = ct + s - b`, and `i + j = (a + c)t + s`.
  have hsum : a.val * t + b.val + (c.val * t + s - b.val) = (a.val + c.val) * t + s := by
    rw [Nat.add_mul]
    omega
  refine ⟨⟨a.val * t + b.val, hAB⟩, ⟨c.val * t + s - b.val, hBC.2⟩, hsum ▸ hAC, ?_⟩
  simp only [hsum]
  -- `h` says `x_i + x_j - x_{i+j} = 0`.
  linarith [h]

/-- The reduction of [VW13, Theorem 4.3], for `N < t²` numbers of absolute value at most `U`: there
are `i`, `j` with `x_i + x_j = x_{i+j}` if and only if one of the instances `s < 2t`, with the
filler `2U + 1`, has a zero triangle. -/
theorem convolution3SUM_iff {t N : ℕ} {x : Fin N → ℤ} {U : ℤ} (hN : 1 ≤ N) (hNt : N < t * t)
    (hx : ∀ i, |x i| ≤ U) :
    Convolution3SUM x ↔
      ∃ s < 2 * t, ((convTemplate t N s).instantiate x (2 * U + 1)).HasZeroTriangle := by
  constructor
  · rintro ⟨i, j, hij, h⟩
    exact exists_hasZeroTriangle hNt hij h
  · rintro ⟨s, -, a, b, c, h⟩
    exact convolution3SUM_of_isZeroTriangle ((abs_nonneg _).trans (hx ⟨0, hN⟩)) hx h

end Theorem21

/-- The combinatorial content of [VW13, Theorem 4.3] in the form needed for **Theorem 21(a)**:
whether an array of `N` integers is a yes-instance of Convolution-3SUM is decided by asking `O(√N)`
times whether there is a zero triangle, each time in an instance with `O(√N)` vertices in each part
whose weights are entries of the array, up to sign, or a filler.  There are at most `2t` instances,
each with `t ≤ √N + 1` vertices in every part.  Each of their weights is a copy of some `±x_i`, at a
position `i` that does not depend on the numbers, or the filler `2U + 1`, where `U` bounds the
`|x_i|`. -/
theorem theorem_21a_convolution_to_exact (N : ℕ) (hN : 1 ≤ N) :
    ∃ (t : ℕ) (L : List (TriangleTemplate t N)),
      (t : ℝ) ≤ Real.sqrt N + 1 ∧
      L.length ≤ 2 * t ∧
      ∀ (x : Fin N → ℤ) (U : ℤ), (∀ i, |x i| ≤ U) →
        (Convolution3SUM x ↔ ∃ τ ∈ L, (τ.instantiate x (2 * U + 1)).HasZeroTriangle) := by
  refine ⟨Nat.sqrt N + 1,
    (List.range (2 * (Nat.sqrt N + 1))).map (Theorem21.convTemplate (Nat.sqrt N + 1) N), ?_,
    by rw [List.length_map, List.length_range], fun x U hx => ?_⟩
  · push_cast
    linarith [Real.nat_sqrt_le_real_sqrt (a := N)]
  · rw [Theorem21.convolution3SUM_iff hN (Nat.lt_succ_sqrt N) hx]
    simp only [List.mem_map, List.mem_range, exists_exists_and_eq_and]

end ThreeSumApsp

end
end

section

/-!
# Convolution-3SUM reduces to Exact Triangle, on lists

Theorem 21(a), after [VW13, Theorem 4.3]: from `N < t²` numbers the reduction makes `2t` instances
of Exact Triangle, each on `t` vertices per part (`Theorem21.convTemplate`).  Here
the instances are lists of integers, row by row, in the form in which a routine fills them
(`convAB`, `convBC`, `convAC`): every weight is a cell of the input, or minus a cell of the input,
at an index that is computed from the two vertices, or a filler if this index is out of range
(`cellOr`).

The three lists are the instance of the template (`triOf_conv`).  So there are `i`, `j` with
`x_i + x_j = x_{i+j}` if and only if one of the `2t` instances has a zero triangle
(`convolution3SUM_vecOf_iff`), and the weights are bounded by a bound for the numbers and the filler
(`abs_convAB_le`, `abs_convBC_le`, `abs_convAC_le`).
-/

@[expose] public section

namespace ThreeSumApsp.Spec

/-- Cell number `z` of a list of `N` numbers, or the filler `F` if `z` is not one of
`0, …, N - 1`. -/
def cellOr (N : ℕ) (F : ℤ) (X : List ℤ) (z : ℤ) : ℤ := if 0 ≤ z ∧ z < N then X.getD z.toNat 0 else F

/-- The weights `w(a,b) = x_{a t + b}`. -/
def convAB (t N : ℕ) (F : ℤ) (X : List ℤ) : List ℤ :=
  (List.range (t * t)).map fun q : ℕ => cellOr N F X (q : ℤ)

/-- The weights `w(b,c) = x_{c t + s - b}` of instance number `s`. -/
def convBC (t N s : ℕ) (F : ℤ) (X : List ℤ) : List ℤ :=
  (List.range (t * t)).map fun q : ℕ => cellOr N F X (((q % t : ℕ) : ℤ) * t + s - ((q / t : ℕ) : ℤ))

/-- The weights `w(a,c) = -x_{(a + c) t + s}` of instance number `s`.  The filler `-F` inside the
minus sign gives the weight `F`. -/
def convAC (t N s : ℕ) (F : ℤ) (X : List ℤ) : List ℤ :=
  (List.range (t * t)).map fun q : ℕ =>
    -cellOr N (-F) X ((((q / t : ℕ) : ℤ) + ((q % t : ℕ) : ℤ)) * t + s)

/-- The first list has `t²` entries. -/
@[simp] theorem length_convAB (t N : ℕ) (F : ℤ) (X : List ℤ) : (convAB t N F X).length = t * t := by
  simp [convAB]

/-- The second list has `t²` entries. -/
@[simp] theorem length_convBC (t N s : ℕ) (F : ℤ) (X : List ℤ) :
    (convBC t N s F X).length = t * t := by
  simp [convBC]

/-- The third list has `t²` entries. -/
@[simp] theorem length_convAC (t N s : ℕ) (F : ℤ) (X : List ℤ) :
    (convAC t N s F X).length = t * t := by
  simp [convAC]

/-- At an index in range `cellOr` reads the cell. -/
theorem cellOr_of_lt {N : ℕ} {F : ℤ} {X : List ℤ} {z : ℤ} {i : ℕ} (hz : z = i) (hi : i < N) :
    cellOr N F X z = X.getD i 0 := by
  subst hz
  rw [cellOr, if_pos ⟨Int.natCast_nonneg i, Int.ofNat_lt.2 hi⟩, Int.toNat_natCast]

/-- At an index out of range `cellOr` returns the filler. -/
theorem cellOr_of_not {N : ℕ} {F : ℤ} {X : List ℤ} {z : ℤ} (hz : ¬ (0 ≤ z ∧ z < N)) :
    cellOr N F X z = F :=
  if_neg hz

/-- A bound for the list and the filler is a bound for `cellOr`. -/
theorem abs_cellOr_le {N : ℕ} {F V : ℤ} {X : List ℤ} (hX : AbsLe X V) (hF : |F| ≤ V) (z : ℤ) :
    |cellOr N F X z| ≤ V := by
  unfold cellOr
  split_ifs
  · exact AbsLe.abs_getD_le ((abs_nonneg F).trans hF) hX _
  · exact hF

/-- The three lists are the instance that the template of the reduction produces. -/
theorem triOf_conv (t N s : ℕ) (F : ℤ) (X : List ℤ) :
    triOf t (convAB t N F X) (convBC t N s F X) (convAC t N s F X) =
      (Theorem21.convTemplate t N s).instantiate (vecOf N X) F := by
  unfold triOf TriangleTemplate.instantiate
  congr 1
  · funext a b
    rw [convAB, List.getD_map_range _ (Nat.mul_add_lt_mul a.isLt b.isLt), Theorem21.convTemplate_AB]
    split_ifs with h
    · exact cellOr_of_lt rfl h
    · exact cellOr_of_not fun h' => h (by exact_mod_cast h'.2)
  · funext b c
    rw [convBC, List.getD_map_range _ (Nat.mul_add_lt_mul b.isLt c.isLt),
      Nat.mul_add_div_of_lt c.isLt,
      Nat.mul_add_mod_of_lt c.isLt, Theorem21.convTemplate_BC]
    split_ifs with h
    · exact cellOr_of_lt (by push_cast [h.1]; ring) h.2
    · exact cellOr_of_not fun h' => h (by omega)
  · funext a c
    rw [convAC, List.getD_map_range _ (Nat.mul_add_lt_mul a.isLt c.isLt),
      Nat.mul_add_div_of_lt c.isLt,
      Nat.mul_add_mod_of_lt c.isLt, Theorem21.convTemplate_AC]
    split_ifs with h
    · exact congrArg Neg.neg (cellOr_of_lt (by push_cast; ring) h)
    · rw [cellOr_of_not fun h' => h (by exact_mod_cast h'.2), neg_neg]

section Bounds

variable {t N s : ℕ} {F V : ℤ} {X : List ℤ}

/-- The weights `w(a,b)` are bounded by a bound for the numbers and the filler. -/
theorem abs_convAB_le (hX : AbsLe X V) (hF : |F| ≤ V) : AbsLe (convAB t N F X) V :=
  List.forall_mem_map.2 fun _ _ => abs_cellOr_le hX hF _

/-- The weights `w(b,c)` are bounded by a bound for the numbers and the filler. -/
theorem abs_convBC_le (hX : AbsLe X V) (hF : |F| ≤ V) : AbsLe (convBC t N s F X) V :=
  List.forall_mem_map.2 fun _ _ => abs_cellOr_le hX hF _

/-- The weights `w(a,c)` are bounded by a bound for the numbers and the filler. -/
theorem abs_convAC_le (hX : AbsLe X V) (hF : |F| ≤ V) : AbsLe (convAC t N s F X) V :=
  List.forall_mem_map.2 fun _ _ => (abs_neg _).trans_le (abs_cellOr_le hX (by rwa [abs_neg]) _)

end Bounds

/-- **The reduction on lists.**  For a list of `N < t²` numbers of absolute value at most `U`: there
are `i`, `j` with `x_i + x_j = x_{i+j}` if and only if one of the `2t` instances, filled with the
filler `2U + 1`, has a zero triangle. -/
theorem convolution3SUM_vecOf_iff {t N : ℕ} (hN : 1 ≤ N) (hNt : N < t * t) {X : List ℤ} {U : ℤ}
    (hU : 0 ≤ U) (hX : AbsLe X U) :
    Convolution3SUM (vecOf N X) ↔
      ∃ s < 2 * t, (triOf t (convAB t N (2 * U + 1) X) (convBC t N s (2 * U + 1) X)
        (convAC t N s (2 * U + 1) X)).HasZeroTriangle := by
  simp only [triOf_conv]
  exact Theorem21.convolution3SUM_iff hN hNt fun i => AbsLe.abs_getD_le hU hX _

end ThreeSumApsp.Spec

end
end

section

/-!
# From a real exponent to a rational one

An item statement bounds the steps of a program by `C (n^a + 1)`, with real numbers `C` and `a`.
The end statement uses Lean's core library only.  It asks for a step bound `T` with natural values
that depends on the size alone, and it writes `T(n) = O(n^r)`, for a rational `r = p/q`, as
`T(n)^q ≤ K n^p`.  Here the first bound, rounded up, is shown to be a bound of the second kind
(`bigO_stepBound`), and a program that meets the first is shown to meet the second
(`SolvedInTime.endStatement`).  The program and the slope of the word size stay the same.
-/

public section

namespace ThreeSumApsp.WordRam

/-- For a rational `r = p/q ≥ 0`: `(n^r)^q = n^p`. -/
theorem rpow_pow_den {r : ℚ} (hr0 : 0 ≤ r) (n : ℕ) :
    ((n : ℝ) ^ (r : ℝ)) ^ r.den = (n : ℝ) ^ r.num.toNat := by
  have hnum : ((r.num.toNat : ℕ) : ℝ) = (r.num : ℝ) := by
    exact_mod_cast congrArg (Int.cast : ℤ → ℝ) (Int.toNat_of_nonneg (Rat.num_nonneg.2 hr0))
  have hden : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_nz
  have hmul : (r : ℝ) * (r.den : ℝ) = ((r.num.toNat : ℕ) : ℝ) := by
    rw [Rat.cast_def, hnum]
    field_simp
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n), hmul, Real.rpow_natCast]

/-- A function with `T(n) ≤ C n^r` from `n = 2` on is `O(n^r)` in the sense of the end statement. -/
theorem bigO_of_le_rpow {C : ℝ} {r : ℚ} (hr0 : 0 ≤ r) {T : ℕ → ℕ}
    (hT : ∀ n : ℕ, 2 ≤ n → (T n : ℝ) ≤ C * (n : ℝ) ^ (r : ℝ)) : EndStatement.BigO T r := by
  refine ⟨⌈|C| ^ r.den⌉₊, fun n hn => ?_⟩
  have hrpow : (0 : ℝ) ≤ (n : ℝ) ^ (r : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hreal : (T n : ℝ) ^ r.den ≤ (⌈|C| ^ r.den⌉₊ : ℝ) * (n : ℝ) ^ r.num.toNat :=
    calc (T n : ℝ) ^ r.den
        ≤ (|C| * (n : ℝ) ^ (r : ℝ)) ^ r.den :=
          pow_le_pow_left₀ (Nat.cast_nonneg _)
            ((hT n hn).trans (mul_le_mul_of_nonneg_right (le_abs_self C) hrpow)) _
      _ = |C| ^ r.den * (n : ℝ) ^ r.num.toNat := by rw [mul_pow, rpow_pow_den hr0]
      _ ≤ (⌈|C| ^ r.den⌉₊ : ℝ) * (n : ℝ) ^ r.num.toNat :=
          mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)
  exact_mod_cast hreal

/-- The bound `C (n^a + 1)` of `SolvedInTimeAt` for `e = 0`, rounded up. -/
noncomputable def stepBound (C a : ℝ) (n : ℕ) : ℕ := ⌈C * ((n : ℝ) ^ a + 1)⌉₊

/-- The rounded bound is `O(n^r)` in the sense of the end statement. -/
theorem bigO_stepBound (C : ℝ) {r : ℚ} (hr0 : 0 ≤ r) : EndStatement.BigO (stepBound C r) r := by
  refine bigO_of_le_rpow (C := 2 * |C| + 1) hr0 fun n hn => ?_
  have hone : (1 : ℝ) ≤ (n : ℝ) ^ (r : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by exact_mod_cast hr0)
  have habs : C * ((n : ℝ) ^ (r : ℝ) + 1) ≤ |C| * ((n : ℝ) ^ (r : ℝ) + 1) :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
  have hceil : (stepBound C r n : ℝ) < |C| * ((n : ℝ) ^ (r : ℝ) + 1) + 1 :=
    (Nat.cast_le.2 (Nat.ceil_le_ceil habs)).trans_lt (Nat.ceil_lt_add_one (by positivity))
  -- `|C| (X + 1) + 1 ≤ (2 |C| + 1) X` for `X ≥ 1`
  nlinarith [mul_nonneg (abs_nonneg C) (sub_nonneg.2 hone)]

/-- **A bound `O(n^a)` of an item statement, with `a` the rational `r`, is the bound `O(n^r)` of the
end statement**, with the same program and the same slope. -/
theorem SolvedInTime.endStatement {Q : EndStatement.Problem} {a : ℝ} (h : SolvedInTime Q a 0)
    {r : ℚ} (hr : (r : ℝ) = a) (hr0 : 0 ≤ r) : Q.SolvedInTime r := by
  subst hr
  intro κ
  obtain ⟨P, b, C, hsolves⟩ := h κ
  refine ⟨P, b, stepBound C r, bigO_stepBound C hr0, fun n x hx W hW => ?_⟩
  obtain ⟨t, ht, verdict, c, hrun, hanswer⟩ := hsolves n x hx W hW
  have ht' : t ≤ stepBound C r n := by
    simp only [pow_zero, mul_one] at ht
    exact_mod_cast ht.trans (Nat.le_ceil _)
  exact ⟨verdict, c, WordRam.exec_mono (c := ⟨0, _⟩) hrun ht', hanswer⟩

end ThreeSumApsp.WordRam

end
end
