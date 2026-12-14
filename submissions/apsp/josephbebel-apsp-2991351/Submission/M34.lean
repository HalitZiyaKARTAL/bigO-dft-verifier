module

public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.List.MinMax
public import Mathlib.Data.Nat.Size
public import Mathlib.NumberTheory.Bertrand
public import Submission.M32
public import Submission.M33
public import Submission.M44
public import Submission.M7

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
Parameter and numerical refinements (c) 2026 Joshua Wharton, QFEX.
Author of modifications: Joshua Wharton <joshua@qfex.com>
-/

section

/-!
# Problems, solvers, and the interpretation of "is solved in time T" in the light language

A *task* is a problem together with a calling convention: which arguments a procedure gets, what the
memory holds when it is called, and what the result and the memory have to be when it returns.
`Solves task P p T need` says that procedure number `p` of the program `P` solves the task within
`T` steps, if the limits of the run allow for `need`.  A reduction of the paper is a *host*: a
procedure that calls an arbitrary solver of another task.

Conventions.

* A solver gets sizes, a bound `U` on the absolute values of the numbers, the addresses of its
  arrays, and as last argument the free pointer `fr`.  All inputs and outputs lie below `fr`.  The
  solver may write its output segments and any cell from `fr` on, and no other cell.  Nothing is
  assumed about the cells from `fr` on, so a solver can be called again and again.
* A solver has to be correct for every valid bound `U` that it is given.
* A solver is a pair of a program and a procedure number.  What is proved about it holds for every
  program that begins with this program, so a host appends its own procedures.

A `Task` is a problem whose time and need depend on a size and a bound.  `TaskN` and `SolvesN` are
the same notions with a list of parameters.
-/

@[expose] public section

namespace Light

open ThreeSumApsp

/-! ## Limits -/

/-- What a run needs: the largest absolute value it forms, the number of cells it uses from the free
pointer on, and the number of levels of calls below the procedure. -/
structure Need : Type where
  word : ℕ
  cells : ℕ
  depth : ℕ

/-- The limits allow for the need of a procedure that is called at depth `d` with the free pointer
`fr`.  An address always fits in a word. -/
structure Need.Ok (r : Need) (lim : Limits) (fr d : ℕ) : Prop where
  word : (r.word : ℤ) ≤ lim.word
  cells : fr + r.cells ≤ lim.space
  space : (lim.space : ℤ) ≤ lim.word
  depth : d + r.depth ≤ lim.depth

/-- A smaller need is allowed for if a larger one is, also with a larger free pointer and at a
larger depth if the sums are not larger. -/
theorem Need.Ok.mono {r r' : Need} {lim : Limits} {fr fr' d d' : ℕ} (h : r.Ok lim fr d)
    (hw : r'.word ≤ r.word) (hc : fr' + r'.cells ≤ fr + r.cells)
    (hd : d' + r'.depth ≤ d + r.depth) : r'.Ok lim fr' d' :=
  ⟨le_trans (by exact_mod_cast hw) h.word, hc.trans h.cells, h.space, hd.trans h.depth⟩

/-- A need that depends on a size and a bound is polynomially bounded in the two: by
`2^s ((n + 1) (U + 1))^k`. -/
def PolyNeed (need : ℕ → ℕ → Need) : Prop :=
  ∃ s k : ℕ, ∀ n U : ℕ, (need n U).word ≤ polyBound s k [n, U] ∧ (need n U).cells ≤
    polyBound s k [n, U] ∧
    (need n U).depth ≤ polyBound s k [n, U]

/-! ## Specifications of single routines -/

/-- A list below fr stays where it is if nothing below fr changes. -/
theorem Seg.of_kept {μ μ' : ℕ → ℤ} {a fr : ℕ} {l : List ℤ} (h : Seg μ a l) (hk : Kept μ μ' fr)
    (hle : a + l.length ≤ fr) : Seg μ' a l :=
  h.of_sameOn hk fun i hi => show a + i < fr by omega

/-! ## Tasks and solvers -/

/-- A problem with a calling convention. -/
structure Task : Type 1 where
  /-- The instances, as they lie in the memory: sizes, bound, addresses, contents. -/
  Inst : Type
  /-- The size of an instance. -/
  size : Inst → ℕ
  /-- The bound on the absolute values of its numbers that is handed to the solver. -/
  bound : Inst → ℕ
  /-- The arguments of the call, without the free pointer, which comes last. -/
  args : Inst → List ℤ
  /-- The instance is valid, and it lies in the memory below the free pointer. -/
  Pre : Inst → (ℕ → ℤ) → ℕ → Prop
  /-- The result and the final memory are right.  (That the cells below the free pointer are
  otherwise unchanged is part of this.) -/
  Post : Inst → (ℕ → ℤ) → ℕ → ℤ → (ℕ → ℤ) → Prop

/-- **Procedure `p` of the program `P` solves the task** within `T (size) (bound)` steps, whenever
the limits allow for `need (size) (bound)`; and so it does in every program that begins with `P`. -/
def Solves (task : Task) (P : Program) (p : ℕ) (T : ℕ → ℕ → ℕ) (need : ℕ → ℕ → Need) : Prop :=
  ∃ body, P[p]? = some body ∧
    ∀ (R : Program) (lim : Limits) (d : ℕ) (x : task.Inst) (μ : ℕ → ℤ) (fr : ℕ), task.Pre x μ fr →
      (need (task.size x) (task.bound x)).Ok lim fr d →
      Ends lim (P ++ R) d body ⟨frame (task.args x ++ [(fr : ℤ)]), μ⟩
        (T (task.size x) (task.bound x))
        fun σ' => task.Post x μ fr (σ'.loc 0) σ'.mem

/-- A solver stays a solver when procedures are appended to its program. -/
theorem Solves.append {task : Task} {P : Program} {p : ℕ} {T : ℕ → ℕ → ℕ} {need : ℕ → ℕ → Need}
    (h : Solves task P p T need) (R : Program) : Solves task (P ++ R) p T need := by
  obtain ⟨body, hp, hb⟩ := h
  refine ⟨body, getElem?_append_of_eq_some hp R, fun R' lim d x μ fr hpre hok => ?_⟩
  rw [List.append_assoc]
  exact hb (R ++ R') lim d x μ fr hpre hok

/-- **A solver meets the specification that its task prescribes**, in every program that begins with
its program. -/
theorem Solves.meets {task : Task} {P₀ : Program} {p : ℕ} {T₀ : ℕ → ℕ → ℕ} {need : ℕ → ℕ → Need}
    (h : Solves task P₀ p T₀ need) (R : Program) {lim : Limits} {d : ℕ} (x : task.Inst) {μ : ℕ → ℤ}
    (fr : ℕ) (hpre : task.Pre x μ fr) (hok : (need (task.size x) (task.bound x)).Ok lim fr d) :
    Meets lim (P₀ ++ R) p d (task.args x ++ [(fr : ℤ)]) μ (T₀ (task.size x) (task.bound x))
      (task.Post x μ fr) := by
  obtain ⟨body, hp, hb⟩ := h
  exact ⟨body, getElem?_append_of_eq_some hp R, hb R lim d x μ fr hpre hok⟩

/-- "The task is solved in time `T`", for a real-valued `T` whose second argument is an upper bound
on the numbers: some solver with a polynomially bounded need takes at most `T n u` steps on every
instance of size `n ≥ 1` with a bound `1 ≤ U ≤ u`. -/
def SolvedIn (task : Task) (T : ℕ → ℝ → ℝ) : Prop :=
  ∃ (P : Program) (p : ℕ) (Tn : ℕ → ℕ → ℕ) (need : ℕ → ℕ → Need), PolyNeed need ∧
    Solves task P p Tn need ∧
    ∀ (n U : ℕ) (u : ℝ), 1 ≤ n → 1 ≤ U → (U : ℝ) ≤ u → (Tn n U : ℝ) ≤ T n u

/-- A larger bound on the running time is still a bound on the running time. -/
theorem SolvedIn.mono {task : Task} {T T' : ℕ → ℝ → ℝ} (h : SolvedIn task T)
    (hT : ∀ (n : ℕ) (u : ℝ), 1 ≤ n → 1 ≤ u → T n u ≤ T' n u) : SolvedIn task T' := by
  obtain ⟨P, p, Tn, need, h1, h2, h3⟩ := h
  refine ⟨P, p, Tn, need, h1, h2, fun n U u hn hU hu => (h3 n U u hn hU hu).trans (hT n u hn ?_)⟩
  exact le_trans (by exact_mod_cast hU) hu

/-- The largest time `Tn n U` for a bound `U ≤ u`.  A program has a natural number as the bound on
its numbers, and a claim on running times a real number. -/
noncomputable def timeUpTo (Tn : ℕ → ℕ → ℕ) (n : ℕ) (u : ℝ) : ℝ :=
  ((Finset.range (⌊u⌋₊ + 1)).sup (Tn n) : ℕ)

theorem le_timeUpTo (Tn : ℕ → ℕ → ℕ) (n : ℕ) {U : ℕ} {u : ℝ} (hu : (U : ℝ) ≤ u) :
    (Tn n U : ℝ) ≤ timeUpTo Tn n u :=
  Nat.cast_le.2 (Finset.le_sup (f := Tn n)
    (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor hu))))

/-- What bounds the time for every natural number `U ≤ u` bounds `timeUpTo`.  For a negative `u`
there is still `U = 0`. -/
theorem timeUpTo_le {Tn : ℕ → ℕ → ℕ} {n : ℕ} {u B : ℝ}
    (h : ∀ U : ℕ, (U : ℝ) ≤ max u 0 → (Tn n U : ℝ) ≤ B) : timeUpTo Tn n u ≤ B := by
  obtain ⟨U, hU, hsup⟩ := Finset.exists_mem_eq_sup (Finset.range (⌊u⌋₊ + 1))
    ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩ (Tn n)
  rw [timeUpTo, hsup]
  refine h U ((Nat.cast_le.2 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hU))).trans ?_)
  rcases le_total 0 u with hu | hu
  · exact (Nat.floor_le hu).trans (le_max_left u 0)
  · rw [Nat.floor_of_nonpos hu, Nat.cast_zero]
    exact le_max_right u 0

/-- A solver with a polynomially bounded need solves its task in its own time. -/
theorem Solves.solvedIn {task : Task} {P : Program} {p : ℕ} {Tn : ℕ → ℕ → ℕ} {need : ℕ → ℕ → Need}
    (hs : Solves task P p Tn need) (hp : PolyNeed need) : SolvedIn task (timeUpTo Tn) :=
  ⟨P, p, Tn, need, hp, hs, fun n _ _ _ _ hu => le_timeUpTo Tn n hu⟩

/-! ## Hosts -/

/-- A host from the task `lower` to the task `upper`: from every solver of `lower` it makes a solver
of `upper`, by appending procedures, whose time and need are given functions of those of the solver,
and whose need stays polynomially bounded. -/
def IsHost (lower upper : Task) (time : (ℕ → ℕ → ℕ) → ℕ → ℕ → ℕ)
    (need : (ℕ → ℕ → Need) → ℕ → ℕ → Need) : Prop :=
  (∀ (P : Program) (p : ℕ) (T : ℕ → ℕ → ℕ) (r : ℕ → ℕ → Need), Solves lower P p T r →
    ∃ (R : Program) (p' : ℕ), Solves upper (P ++ R) p' (time T) (need r)) ∧
  ∀ r : ℕ → ℕ → Need, PolyNeed r → PolyNeed (need r)

/-- From a host to a transfer of running times.  What remains is arithmetic: a bound for the host's
time function, given a bound for the solver's. -/
theorem IsHost.solvedIn {lower upper : Task} {time : (ℕ → ℕ → ℕ) → ℕ → ℕ → ℕ}
    {need : (ℕ → ℕ → Need) → ℕ → ℕ → Need} (h : IsHost lower upper time need) {T T' : ℕ → ℝ → ℝ}
    (hs : SolvedIn lower T)
    (hb : ∀ Tn : ℕ → ℕ → ℕ, (∀ (n U : ℕ) (u : ℝ), 1 ≤ n → 1 ≤ U → (U : ℝ) ≤ u → (Tn n U : ℝ) ≤
    T n u) → ∀ (n U : ℕ) (u : ℝ), 1 ≤ n → 1 ≤ U → (U : ℝ) ≤ u → (time Tn n U : ℝ) ≤ T' n u) :
    SolvedIn upper T' := by
  obtain ⟨P, p, Tn, r, hr, hsol, hT⟩ := hs
  obtain ⟨R, p', hsol'⟩ := h.1 P p Tn r hsol
  exact ⟨P ++ R, p', time Tn, need r, h.2 r hr, hsol', hb Tn hT⟩

/-! ## Tasks with a list of parameters -/

/-- A problem with a calling convention and a list of parameters. -/
structure TaskN : Type 1 where
  /-- The instances, as they lie in the memory. -/
  Inst : Type
  /-- The parameters on which time and need depend. -/
  pars : Inst → List ℕ
  /-- The arguments of the call, without the free pointer, which comes last. -/
  args : Inst → List ℤ
  /-- The instance is valid, and it lies in the memory below the free pointer. -/
  Pre : Inst → (ℕ → ℤ) → ℕ → Prop
  /-- The result and the final memory are right. -/
  Post : Inst → (ℕ → ℤ) → ℕ → ℤ → (ℕ → ℤ) → Prop

/-- Procedure `p` of the program `P` solves the task within `T pars` steps, whenever the limits
allow for `need pars`; and so it does in every program that begins with `P`. -/
def SolvesN (task : TaskN) (P : Program) (p : ℕ) (T : List ℕ → ℕ) (need : List ℕ → Need) : Prop :=
  ∃ body, P[p]? = some body ∧
    ∀ (R : Program) (lim : Limits) (d : ℕ) (x : task.Inst) (μ : ℕ → ℤ) (fr : ℕ), task.Pre x μ fr →
      (need (task.pars x)).Ok lim fr d →
      Ends lim (P ++ R) d body ⟨frame (task.args x ++ [(fr : ℤ)]), μ⟩ (T (task.pars x))
        fun σ' => task.Post x μ fr (σ'.loc 0) σ'.mem

/-- A solver stays a solver when procedures are appended to its program. -/
theorem SolvesN.append {task : TaskN} {P : Program} {p : ℕ} {T : List ℕ → ℕ} {need : List ℕ → Need}
    (h : SolvesN task P p T need) (R : Program) : SolvesN task (P ++ R) p T need := by
  obtain ⟨body, hp, hb⟩ := h
  refine ⟨body, getElem?_append_of_eq_some hp R, fun R' lim d x μ fr hpre hok => ?_⟩
  rw [List.append_assoc]
  exact hb (R ++ R') lim d x μ fr hpre hok

/-- A solver meets the specification of its task, at the depth d at which it runs. -/
theorem SolvesN.meets {task : TaskN} {P₀ : Program} {p : ℕ} {T₀ : List ℕ → ℕ}
    {need : List ℕ → Need} (h : SolvesN task P₀ p T₀ need) (R : Program) {lim : Limits} {d : ℕ}
    (x : task.Inst) {μ : ℕ → ℤ} {fr : ℕ} (hpre : task.Pre x μ fr)
    (hok : (need (task.pars x)).Ok lim fr d) :
    Meets lim (P₀ ++ R) p d (task.args x ++ [(fr : ℤ)]) μ (T₀ (task.pars x))
      (task.Post x μ fr) := by
  obtain ⟨body, hp, hb⟩ := h
  exact ⟨body, getElem?_append_of_eq_some hp R, hb R lim d x μ fr hpre hok⟩

/-- A need that is polynomially bounded in the parameters. -/
def PolyNeedN (need : List ℕ → Need) : Prop :=
  ∃ s k : ℕ, ∀ ps : List ℕ, (need ps).word ≤ polyBound s k ps ∧ (need ps).cells ≤ polyBound s k ps ∧
    (need ps).depth ≤ polyBound s k ps

end Light

end
end

section

/-!
# The problems for Section 3.4, read from lists of integers

A routine has its input in arrays.  Here an array is a list of integers, a matrix is stored row by
row, and a cell is read with `List.getD _ _ 0` (`entry`).  This file says which instance of Exact
Triangle, Negative Triangle, Convolution-3SUM, 3SUM or APSP such lists hold (`vecOf`, `triOf`,
`graphOf`), and what the (min,+)-product of two lists is (`minPlusEntry`, `minPlusList`).  Two
operations on matrices serve several reductions: `affL m c` replaces each entry `x` by `m x + c`,
and `subMat` cuts out a block.

An entry of the (min,+)-product is computed as a running minimum.  It is at most each of the sums
`A[i,k] + B[k,j]` (`minPlusEntry_le`) and it is one of them (`exists_minPlusEntry_eq`).
-/

@[expose] public section

namespace ThreeSumApsp.Spec

/-! ## Instances -/

/-- The entry `(i, j)` of a matrix with `n` columns that is stored in the list `L`, row by row. -/
abbrev entry (n : ℕ) (L : List ℤ) (i j : ℕ) : ℤ := L.getD (i * n + j) 0

/-- A bound on the numbers of the list is a bound on the entries of the matrix. -/
theorem abs_entry_le (n : ℕ) {L : List ℤ} {U : ℤ} (hU : 0 ≤ U) (hL : AbsLe L U) (i j : ℕ) :
    |entry n L i j| ≤ U :=
  AbsLe.abs_getD_le hU hL _

/-- The `N` numbers in a list. -/
def vecOf (N : ℕ) (x : List ℤ) : Fin N → ℤ := fun i => x.getD i 0

/-- The complete tripartite graph with `n` vertices per part whose three weight matrices are in
three lists, row by row: the weight of `(a, b)` at `a n + b` of the first, of `(b, c)` at `b n + c`
of the second, of `(a, c)` at `a n + c` of the third. -/
def triOf (n : ℕ) (AB BC AC : List ℤ) : TriangleInstance ℤ n where
  wAB a b := AB.getD (a * n + b) 0
  wBC b c := BC.getD (b * n + c) 0
  wAC a c := AC.getD (a * n + c) 0

/-- The weight matrix of a directed graph on `n` vertices: the weight of the edge `(i, j)` is in
cell `i n + j` of `w` if cell `i n + j` of `adj` holds 1, and there is no edge otherwise. -/
def graphOf (n : ℕ) (adj w : List ℤ) : Fin n → Fin n → WithTop ℤ := fun i j =>
  if adj.getD (i * n + j) 0 = 1 then ((w.getD (i * n + j) 0 : ℤ) : WithTop ℤ) else ⊤

/-- The weights of the instance read from three lists are bounded if the numbers of the lists
are. -/
theorem triOf_bounded {n U : ℕ} {AB BC AC : List ℤ} (hAB : AbsLe AB U) (hBC : AbsLe BC U)
    (hAC : AbsLe AC U) : (triOf n AB BC AC).WeightsBoundedBy (U : ℤ) :=
  ⟨fun _ _ => AbsLe.abs_getD_le (Int.natCast_nonneg U) hAB _,
    fun _ _ => AbsLe.abs_getD_le (Int.natCast_nonneg U) hBC _,
    fun _ _ => AbsLe.abs_getD_le (Int.natCast_nonneg U) hAC _⟩

/-! ## Operations on matrices -/

/-- The list of the numbers `m x + c`. -/
def affL (m c : ℤ) (l : List ℤ) : List ℤ := l.map fun x => m * x + c

/-- The list of the numbers `m x + c` is as long as the list of the `x`. -/
@[simp] theorem length_affL (m c : ℤ) (l : List ℤ) : (affL m c l).length = l.length := by
  simp [affL]

/-- The `h × h` block of an `s × s` matrix whose upper left corner is `(r0, c0)`; both row by
row. -/
def subMat (s h r0 c0 : ℕ) (L : List ℤ) : List ℤ :=
  (List.range (h * h)).map fun q => entry s L (r0 + q / h) (c0 + q % h)

/-- A block has `h²` entries. -/
@[simp] theorem length_subMat (s h r0 c0 : ℕ) (L : List ℤ) :
    (subMat s h r0 c0 L).length = h * h := by
  simp [subMat]

/-- The entry `(i, j)` of a block is the entry `(r0 + i, c0 + j)` of the matrix. -/
theorem entry_subMat {s h r0 c0 : ℕ} {L : List ℤ} {i j : ℕ} (hi : i < h) (hj : j < h) :
    entry h (subMat s h r0 c0 L) i j = entry s L (r0 + i) (c0 + j) := by
  rw [entry, subMat, List.getD_map_range _ (Nat.mul_add_lt_mul hi hj), Nat.mul_add_div_of_lt hj,
    Nat.mul_add_mod_of_lt hj]

/-- A bound on the entries of a matrix is a bound on the entries of its blocks. -/
theorem abs_le_of_mem_subMat {s h r0 c0 : ℕ} {L : List ℤ} {U : ℤ} (hU : 0 ≤ U) (hL : AbsLe L U) :
    AbsLe (subMat s h r0 c0 L) U :=
  List.forall_mem_map.2 fun _ _ => AbsLe.abs_getD_le hU hL _

/-! ## The (min,+)-product -/

/-- The smallest of `A[i,k] + B[k,j]` over `k < n`, by one pass, for `n ≥ 1`. -/
def minPlusEntry (n : ℕ) (A B : List ℤ) (i j : ℕ) : ℤ :=
  (List.range (n - 1)).foldl
    (fun acc k => min acc (entry n A i (k + 1) + entry n B (k + 1) j))
    (entry n A i 0 + entry n B 0 j)

/-- The (min,+)-product of two `n × n` matrices, row by row. -/
def minPlusList (n : ℕ) (A B : List ℤ) : List ℤ :=
  (List.range (n * n)).map fun q => minPlusEntry n A B (q / n) (q % n)

/-- The (min,+)-product has `n²` entries. -/
theorem length_minPlusList (n : ℕ) (A B : List ℤ) : (minPlusList n A B).length = n * n := by
  simp [minPlusList]

/-- An entry of the product is at most each of the sums. -/
theorem minPlusEntry_le (n : ℕ) (A B : List ℤ) (i j : ℕ) {k : ℕ} (hk : k < n) :
    minPlusEntry n A B i j ≤ entry n A i k + entry n B k j :=
  List.foldl_min_le (fun k => entry n A i k + entry n B k j) (n - 1) (by omega)

/-- An entry of the product is one of the sums. -/
theorem exists_minPlusEntry_eq {n : ℕ} (hn : 1 ≤ n) (A B : List ℤ) (i j : ℕ) :
    ∃ k < n, minPlusEntry n A B i j = entry n A i k + entry n B k j := by
  obtain ⟨k, hk, he⟩ :=
    List.exists_foldl_min_eq (fun k => entry n A i k + entry n B k j) (n - 1)
  exact ⟨k, by omega, he⟩

/-- The entries of the product of two matrices with entries of absolute value at most `U` have
absolute value at most `2U`. -/
theorem abs_minPlusEntry_le {n : ℕ} (hn : 1 ≤ n) {A B : List ℤ} {U : ℤ} (hU : 0 ≤ U)
    (hA : AbsLe A U) (hB : AbsLe B U) (i j : ℕ) : |minPlusEntry n A B i j| ≤ 2 * U := by
  obtain ⟨k, -, he⟩ := exists_minPlusEntry_eq hn A B i j
  have ha := AbsLe.abs_getD_le hU hA (i * n + k)
  have hb := AbsLe.abs_getD_le hU hB (k * n + j)
  rw [he]
  exact (abs_add_le _ _).trans (by linarith)

/-- The entry `(i, j)` of the product stands at the place `i n + j`. -/
theorem entry_minPlusList {n : ℕ} (A B : List ℤ) {i j : ℕ} (hi : i < n) (hj : j < n) :
    entry n (minPlusList n A B) i j = minPlusEntry n A B i j := by
  rw [entry, minPlusList, List.getD_map_range _ (Nat.mul_add_lt_mul hi hj),
    Nat.mul_add_div_of_lt hj,
    Nat.mul_add_mod_of_lt hj]

end ThreeSumApsp.Spec

end
end

section

/-!
# The answer of a decision problem as a number

A routine for a decision problem returns 1 for yes and 0 for no: `flag p` is this number for the
proposition `p`.
-/

@[expose] public section

namespace ThreeSumApsp

open Classical in
/-- The answer of a decision problem as a number: 1 for yes, 0 for no. -/
noncomputable def flag (p : Prop) : ℤ := if p then 1 else 0

/-- The answer yes is written as 1. -/
theorem flag_of {p : Prop} (h : p) : flag p = 1 := if_pos h

/-- The answer no is written as 0. -/
theorem flag_of_not {p : Prop} (h : ¬ p) : flag p = 0 := if_neg h

/-- The number 1 means yes. -/
theorem flag_eq_one_iff {p : Prop} : flag p = 1 ↔ p := by
  by_cases h : p
  · exact iff_of_true (flag_of h) h
  · exact iff_of_false (by rw [flag_of_not h]; decide) h

/-- Equivalent questions have the same answer. -/
theorem flag_congr {p q : Prop} (h : p ↔ q) : flag p = flag q := by
  rw [propext h]

/-- An answer is 0 or 1. -/
theorem flag_mem (p : Prop) : 0 ≤ flag p ∧ flag p < 2 := by
  by_cases h : p
  · simp [flag_of h]
  · simp [flag_of_not h]

end ThreeSumApsp

end
end

section

/-!
# The problems of the paper as tasks

* The problems for Section 3.4 have a size and a bound (`Task`).
* The problems of Theorem 5 and of Section 3.1 have the parameters `N`, `D`, `w` and `U` (`TaskN`).
  The calling convention is the same: sizes, the bound, the addresses of the arrays, the address of
  the output, and the free pointer last.  The three tasks: the wanted entries of a thin matrix
  product (`thinTask`; Theorem 5 and Corollary 26), #Lop-AE-SparseTri (`lopCountTask`;
  Definition 14) and Lop-AE-SparseTri (`lopDetectTask`; Definition 13).  All three have the same
  instances (`ThinInst`).
* What "solved in time `T`" means for them: `ThinSolvedIn`, `LopSolvedIn`.
-/

@[expose] public section

open ThreeSumApsp

namespace Light

open ThreeSumApsp.Spec

/-! ## The problems for Section 3.4 -/

/-- Three `n × n` matrices of weights in the memory. -/
structure TriInst : Type where
  n : ℕ
  U : ℕ
  ab : ℕ
  bc : ℕ
  ac : ℕ
  AB : List ℤ
  BC : List ℤ
  AC : List ℤ

/-- The three matrices lie below the free pointer, and their entries are bounded by `U`. -/
structure TriInst.Pre (x : TriInst) (μ : ℕ → ℤ) (fr : ℕ) : Prop where
  n_pos : 1 ≤ x.n
  U_pos : 1 ≤ x.U
  lenAB : x.AB.length = x.n * x.n
  lenBC : x.BC.length = x.n * x.n
  lenAC : x.AC.length = x.n * x.n
  segAB : Seg μ x.ab x.AB
  segBC : Seg μ x.bc x.BC
  segAC : Seg μ x.ac x.AC
  leAB : AbsLe x.AB x.U
  leBC : AbsLe x.BC x.U
  leAC : AbsLe x.AC x.U
  belowAB : x.ab + x.n * x.n ≤ fr
  belowBC : x.bc + x.n * x.n ≤ fr
  belowAC : x.ac + x.n * x.n ≤ fr

/-- An instance stays where it is if no cell below the free pointer changes. -/
theorem TriInst.Pre.keep {x : TriInst} {μ μ' : ℕ → ℤ} {fr : ℕ} (h : x.Pre μ fr)
    (hs : Kept μ μ' fr := by light_keep) : x.Pre μ' fr := by
  light_facts h
  exact { h with segAB := h.segAB.keep, segBC := h.segBC.keep, segAC := h.segAC.keep }

/-- The free pointer may grow. -/
theorem TriInst.Pre.mono {x : TriInst} {μ : ℕ → ℤ} {fr fr' : ℕ} (h : x.Pre μ fr) (hfr : fr ≤ fr') :
    x.Pre μ fr' :=
  { h with
    belowAB := h.belowAB.trans hfr
    belowBC := h.belowBC.trans hfr
    belowAC := h.belowAC.trans hfr }

/-- Three matrices one after the other, with the free pointer behind them, are an instance. -/
theorem triPre_of_arrays {n U base : ℕ} {AB BC AC : List ℤ} {μ : ℕ → ℤ} (hn : 1 ≤ n) (hU : 1 ≤ U)
    (hAB : ArrayAt μ base AB (n * n) U (base + 3 * (n * n)))
    (hBC : ArrayAt μ (base + n * n) BC (n * n) U (base + 3 * (n * n)))
    (hAC : ArrayAt μ (base + 2 * (n * n)) AC (n * n) U (base + 3 * (n * n))) :
    (⟨n, U, base, base + n * n, base + 2 * (n * n), AB, BC, AC⟩ : TriInst).Pre μ
      (base + 3 * (n * n)) :=
  ⟨hn, hU, hAB.len, hBC.len, hAC.len, hAB.seg, hBC.seg, hAC.seg, hAB.bound, hBC.bound, hAC.bound,
    hAB.below, hBC.below, hAC.below⟩

/-- **Exact Triangle**: et(n, U, ab, bc, ac, fr) returns 1 if there is a zero triangle and 0 if not.
-/
noncomputable def etTask : Task where
  Inst := TriInst
  size x := x.n
  bound x := x.U
  args x := [x.n, x.U, x.ab, x.bc, x.ac]
  Pre := TriInst.Pre
  Post x μ fr r μ' := r = flag (triOf x.n x.AB x.BC x.AC).HasZeroTriangle ∧ Kept μ μ' fr

/-- **Negative Triangle**: nt(n, U, ab, bc, ac, fr) returns 1 if there is a negative triangle and 0
if not. -/
noncomputable def ntTask : Task where
  Inst := TriInst
  size x := x.n
  bound x := x.U
  args x := [x.n, x.U, x.ab, x.bc, x.ac]
  Pre := TriInst.Pre
  Post x μ fr r μ' := r = flag (triOf x.n x.AB x.BC x.AC).HasNegativeTriangle ∧ Kept μ μ' fr

/-- A list of `N` numbers in the memory. -/
structure VecInst : Type where
  N : ℕ
  U : ℕ
  a : ℕ
  X : List ℤ

/-- The list lies below the free pointer, and its entries are bounded by `U`. -/
structure VecInst.Pre (x : VecInst) (μ : ℕ → ℤ) (fr : ℕ) : Prop where
  N_pos : 1 ≤ x.N
  U_pos : 1 ≤ x.U
  len : x.X.length = x.N
  seg : Seg μ x.a x.X
  le : AbsLe x.X x.U
  below : x.a + x.N ≤ fr

/-- **Convolution-3SUM**: c3(N, U, x, fr) returns 1 if `x_i + x_j = x_{i+j}` for some `i`, `j`, and
0 if not. -/
noncomputable def c3Task : Task where
  Inst := VecInst
  size x := x.N
  bound x := x.U
  args x := [x.N, x.U, x.a]
  Pre := VecInst.Pre
  Post x μ fr r μ' := r = flag (Convolution3SUM (vecOf x.N x.X)) ∧ Kept μ μ' fr

/-- **3SUM**: s3(n, U, x, fr) returns 1 if three of the numbers, at different positions, sum to 0,
and 0 if not. -/
noncomputable def s3Task : Task where
  Inst := VecInst
  size x := x.N
  bound x := x.U
  args x := [x.N, x.U, x.a]
  Pre := VecInst.Pre
  Post x μ fr r μ' := r = flag (ThreeSum (vecOf x.N x.X)) ∧ Kept μ μ' fr

/-- Two `n × n` matrices in the memory, and the place for a third. -/
structure MatInst : Type where
  n : ℕ
  U : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  A : List ℤ
  B : List ℤ

/-- The two matrices and the place for the product lie below the free pointer; the place for the
product does not meet the two matrices. -/
structure MatInst.Pre (x : MatInst) (μ : ℕ → ℤ) (fr : ℕ) : Prop where
  n_pos : 1 ≤ x.n
  U_pos : 1 ≤ x.U
  lenA : x.A.length = x.n * x.n
  lenB : x.B.length = x.n * x.n
  segA : Seg μ x.a x.A
  segB : Seg μ x.b x.B
  leA : AbsLe x.A x.U
  leB : AbsLe x.B x.U
  belowA : x.a + x.n * x.n ≤ fr
  belowB : x.b + x.n * x.n ≤ fr
  belowC : x.c + x.n * x.n ≤ fr
  apartA : Apart x.a (x.n * x.n) x.c (x.n * x.n)
  apartB : Apart x.b (x.n * x.n) x.c (x.n * x.n)

/-- **The (min,+)-product**: mp(n, U, a, b, c, fr) writes the product of the matrices at `a` and `b`
to `c`. -/
def mpTask : Task where
  Inst := MatInst
  size x := x.n
  bound x := x.U
  args x := [x.n, x.U, x.a, x.b, x.c]
  Pre := MatInst.Pre
  Post x μ fr _ μ' := Seg μ' x.c (minPlusList x.n x.A x.B) ∧ KeptBut μ μ' fr x.c (x.n * x.n)

/-- A directed graph in the memory: adjacency matrix and weights, and the place for the `2n²` cells
of the answer. -/
structure GraphInst : Type where
  n : ℕ
  U : ℕ
  adj : ℕ
  w : ℕ
  out : ℕ
  ADJ : List ℤ
  W : List ℤ

/-- The graph and the place for the answer lie below the free pointer; the graph has no negative
cycle. -/
structure GraphInst.Pre (x : GraphInst) (μ : ℕ → ℤ) (fr : ℕ) : Prop where
  n_pos : 1 ≤ x.n
  U_pos : 1 ≤ x.U
  lenADJ : x.ADJ.length = x.n * x.n
  lenW : x.W.length = x.n * x.n
  segADJ : Seg μ x.adj x.ADJ
  segW : Seg μ x.w x.W
  zeroOne : ∀ e ∈ x.ADJ, e = 0 ∨ e = 1
  leW : AbsLe x.W x.U
  belowADJ : x.adj + x.n * x.n ≤ fr
  belowW : x.w + x.n * x.n ≤ fr
  belowOut : x.out + 2 * (x.n * x.n) ≤ fr
  apartADJ : Apart x.adj (x.n * x.n) x.out (2 * (x.n * x.n))
  apartW : Apart x.w (x.n * x.n) x.out (2 * (x.n * x.n))
  noNegativeCycle : NoNegativeCycle (graphOf x.n x.ADJ x.W)

/-- **APSP**: ap(n, U, adj, w, out, fr) writes two cells for each pair `(i, j)`, at
`out + 2 (i n + j)`: 1 and the distance from `i` to `j` if `j` can be reached from `i`, and 0 in the
first cell if not. -/
def apTask : Task where
  Inst := GraphInst
  size x := x.n
  bound x := x.U
  args x := [x.n, x.U, x.adj, x.w, x.out]
  Pre := GraphInst.Pre
  Post x μ fr _ μ' :=
    (∃ dist : Fin x.n → Fin x.n → WithTop ℤ, IsDistanceMatrix (graphOf x.n x.ADJ x.W) dist ∧
    ∀ i j : Fin x.n,
      (dist i j = ⊤ → μ' (x.out + 2 * (i.val * x.n + j.val)) = 0) ∧
      ∀ z : ℤ, dist i j = (z : WithTop ℤ) →
        μ' (x.out + 2 * (i.val * x.n + j.val)) = 1 ∧
          μ' (x.out + 2 * (i.val * x.n + j.val) + 1) = z) ∧
    KeptBut μ μ' fr x.out (2 * (x.n * x.n))

/-! ## The thin matrix product and the lopsided triangle problems -/

/-- Matrices `X` (`N × D`) and `Y` (`D × N`), row by row, `w` wanted positions (rows in `WI`,
columns in `WJ`), and the place for `w` answers. -/
structure ThinInst : Type where
  /-- The number of rows of `X` and of columns of `Y`. -/
  N : ℕ
  /-- The number of columns of `X` and of rows of `Y`. -/
  D : ℕ
  /-- The number of wanted positions. -/
  w : ℕ
  /-- The bound on the absolute values of the entries. -/
  U : ℕ
  /-- The address of `X`. -/
  x : ℕ
  /-- The address of `Y`. -/
  y : ℕ
  /-- The address of `WI`. -/
  wi : ℕ
  /-- The address of `WJ`. -/
  wj : ℕ
  /-- The address of the answers. -/
  out : ℕ
  /-- The first matrix, row by row. -/
  X : List ℤ
  /-- The second matrix, row by row. -/
  Y : List ℤ
  /-- The rows of the wanted positions. -/
  WI : List ℕ
  /-- The columns of the wanted positions. -/
  WJ : List ℕ

/-- Everything lies below the free pointer, the entries are bounded by `U`, the positions are
distinct positions of an `N × N` matrix, and the place for the answers meets none of the inputs. -/
structure ThinInst.Pre (x : ThinInst) (μ : ℕ → ℤ) (fr : ℕ) : Prop where
  N_pos : 1 ≤ x.N
  D_pos : 1 ≤ x.D
  U_pos : 1 ≤ x.U
  lenX : x.X.length = x.N * x.D
  lenY : x.Y.length = x.D * x.N
  lenWI : x.WI.length = x.w
  lenWJ : x.WJ.length = x.w
  segX : Seg μ x.x x.X
  segY : Seg μ x.y x.Y
  segWI : SegN μ x.wi x.WI
  segWJ : SegN μ x.wj x.WJ
  leX : AbsLe x.X x.U
  leY : AbsLe x.Y x.U
  ltWI : ∀ i ∈ x.WI, i < x.N
  ltWJ : ∀ j ∈ x.WJ, j < x.N
  nodup : (x.WI.zip x.WJ).Nodup
  belowX : x.x + x.N * x.D ≤ fr
  belowY : x.y + x.D * x.N ≤ fr
  belowWI : x.wi + x.w ≤ fr
  belowWJ : x.wj + x.w ≤ fr
  belowOut : x.out + x.w ≤ fr
  apartX : Apart x.out x.w x.x (x.N * x.D)
  apartY : Apart x.out x.w x.y (x.D * x.N)
  apartWI : Apart x.out x.w x.wi x.w
  apartWJ : Apart x.out x.w x.wj x.w

/-! The ten arguments of a procedure for one of these tasks, as local variables. -/

namespace ThinArg

/-- N. -/
abbrev Rows : ℕ := 0
/-- D. -/
abbrev Cols : ℕ := 1
/-- The number w of wanted positions. -/
abbrev Wanted : ℕ := 2
/-- The bound U on the entries. -/
abbrev Bound : ℕ := 3
/-- The address of X. -/
abbrev AdrX : ℕ := 4
/-- The address of Y. -/
abbrev AdrY : ℕ := 5
/-- The address of the rows of the wanted positions. -/
abbrev AdrWI : ℕ := 6
/-- The address of their columns. -/
abbrev AdrWJ : ℕ := 7
/-- The address of the output. -/
abbrev AdrOut : ℕ := 8
/-- The free pointer. -/
abbrev Free : ℕ := 9

end ThinArg

/-- The entries of both matrices are 0 or 1. -/
def ThinInst.ZeroOne (x : ThinInst) : Prop := (∀ v ∈ x.X, v = 0 ∨ v = 1) ∧ ∀ v ∈ x.Y, v = 0 ∨ v = 1

/-- The entry `(XY)[I, J]`. -/
def thinEntry (N D : ℕ) (X Y : List ℤ) (I J : ℕ) : ℤ :=
  ((List.range D).map fun k => X.getD (I * D + k) 0 * Y.getD (k * N + J) 0).sum

/-- The wanted entries, in the order of the positions. -/
def thinOut (N D : ℕ) (X Y : List ℤ) (WI WJ : List ℕ) : List ℤ :=
  (WI.zip WJ).map fun q => thinEntry N D X Y q.1 q.2

/-- **The wanted entries of a thin matrix product** (Theorem 5, Corollary 26):
`thin(N, D, w, U, x, y, wi, wj, out, fr)`. -/
def thinTask : TaskN where
  Inst := ThinInst
  pars x := [x.N, x.D, x.w, x.U]
  args x := [x.N, x.D, x.w, x.U, x.x, x.y, x.wi, x.wj, x.out]
  Pre := ThinInst.Pre
  Post x μ fr _ μ' := Seg μ' x.out (thinOut x.N x.D x.X x.Y x.WI x.WJ) ∧ KeptBut μ μ' fr x.out x.w

/-- **#Lop-AE-SparseTri** (Definition 14), the graph given by its two biadjacency matrices: the same
call with `U = 1` on matrices of zeros and ones; the answers are the numbers of common
neighbours. -/
def lopCountTask : TaskN where
  Inst := ThinInst
  pars x := [x.N, x.D, x.w]
  args x := [x.N, x.D, x.w, x.U, x.x, x.y, x.wi, x.wj, x.out]
  Pre x μ fr := x.Pre μ fr ∧ x.ZeroOne ∧ x.U = 1
  Post x μ fr _ μ' := Seg μ' x.out (thinOut x.N x.D x.X x.Y x.WI x.WJ) ∧ KeptBut μ μ' fr x.out x.w

/-- **Lop-AE-SparseTri** (Definition 13): the answer is 1 if the pair has a common neighbour and 0
if not. -/
def lopDetectTask : TaskN where
  Inst := ThinInst
  pars x := [x.N, x.D, x.w]
  args x := [x.N, x.D, x.w, x.U, x.x, x.y, x.wi, x.wj, x.out]
  Pre x μ fr := x.Pre μ fr ∧ x.ZeroOne ∧ x.U = 1
  Post x μ fr _ μ' :=
    Seg μ' x.out ((thinOut x.N x.D x.X x.Y x.WI x.WJ).map fun v => if v = 0 then 0 else 1) ∧
      KeptBut μ μ' fr x.out x.w

/-- "The thin matrix product is solved in time `T N D w' u`", where `w'` is an upper bound on the
number `w` of wanted positions and `u` one on the bound `U`. -/
def ThinSolvedIn (T : ℕ → ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∃ (P : Program) (p : ℕ) (Tn : List ℕ → ℕ) (need : List ℕ → Need), PolyNeedN need ∧
    SolvesN thinTask P p Tn need ∧
    ∀ (N D w w' U : ℕ) (u : ℝ), 1 ≤ N → 1 ≤ D → 1 ≤ U → w ≤ w' → (U : ℝ) ≤ u →
      (Tn [N, D, w, U] : ℝ) ≤ T N D w' u

/-- "The task (one of the two lopsided triangle problems) is solved in time `T n D w'`", where `w'`
is an upper bound on the number `w` of query pairs. -/
def LopSolvedIn (task : TaskN) (T : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∃ (P : Program) (p : ℕ) (Tn : List ℕ → ℕ) (need : List ℕ → Need), PolyNeedN need ∧
    SolvesN task P p Tn need ∧
    ∀ (n D w w' : ℕ), 1 ≤ n → 1 ≤ D → w ≤ w' → (Tn [n, D, w] : ℝ) ≤ T n D w'

end Light

end
end

section

/-!
# The parameters and model running times of Sections 3.1 to 3.4

Numbers and functions that the running-time claims of Section 3 and the programs of Section 3 share.
None of them mentions a claim or a machine.

* `TriangleInstance.totalChunks`, the number of chunks in the proof of Theorem 17, and the three
  terms of the additional time of Theorem 17: `termScans`, `termPrime`, `termBuild`.
* The parameters of the proof of Theorem 19: `paramD₅`, `paramG₅` on the route through
  Theorem 5 and `paramD₂₆`, `paramG₂₆` on the route through Corollary 26; `strassen`, the number of
  ring operations of Strassen's algorithm.
* `splitCap`, the size of the pieces into which Corollary 15 splits the query pairs.
* `DivNondecreasing` and `GoodTime`, the condition of Theorem 21(b) on a running time, and
  `uniformTime`, the running time of Theorem 19 as a function of the size and of the bound on the
  weights.  (The number of vertices `n^{1/3}` of Theorem 21(b) is `cbrtCeil n`.)
-/

@[expose] public section

namespace ThreeSumApsp

/-- Proof of Theorem 17: the number of chunks "in all", summed over the residues `ϱ`. -/
noncomputable def TriangleInstance.totalChunks {n : ℕ} (T : TriangleInstance ℤ n) (D p : ℕ) : ℕ :=
  ∑ ϱ : Fin p, numChunks (T.residueClass p ϱ) (queryCap n D)

/-- Theorem 21(b): "with T(s)/s nondecreasing". -/
def DivNondecreasing (T : ℕ → ℝ) : Prop :=
  ∀ s₁ s₂ : ℕ, 1 ≤ s₁ → s₁ ≤ s₂ → T s₁ / s₁ ≤ T s₂ / s₂

/-- Theorem 21(b): a running time "T(s) with T(s)/s nondecreasing", for every fixed bound
`u` on the numbers.

NOTE.  We also ask that `T(s) ≥ s² (1 + log u)`, which is an upper bound for the time to write down
the `3s²` weights of an instance. The paper does not say this, but its bound
`O(n² T(n^{1/3}) log² U)` leaves no room for writing down the instances otherwise.  The condition is
a hypothesis on the running times that are fed into Theorem 21(b), so it makes the claims that use
it weaker, not stronger. -/
def GoodTime (T : ℕ → ℝ → ℝ) : Prop :=
  (∀ (s : ℕ) (u : ℝ), 1 ≤ s → (s : ℝ) ^ 2 * (1 + logU u) ≤ T s u) ∧
    ∀ u : ℝ, DivNondecreasing fun s => T s u

/-- The running time `K s^{3−δ} (log s + 1)^e (1 + log u)²` for Exact Triangle on `s` vertices per
part with weights of absolute value at most `u`, as a function of both arguments. -/
noncomputable def uniformTime (K δ : ℝ) (e : ℕ) (s : ℕ) (u : ℝ) : ℝ :=
  K * ((s : ℝ) ^ (3 - δ) * (Real.log s + 1) ^ e * (1 + logU u) ^ 2)

/-- **Theorem 17**, the first term of the additional time, "ν n³ log n/g".  It pays for the scans.
`κ` is the paper's ν. -/
noncomputable def termScans (n g : ℕ) (κ : ℝ) : ℝ := κ * (n : ℝ) ^ 3 * Real.log n / (g : ℝ)

/-- **Theorem 17**, the second term of the additional time, "n^{ω+o(1)} D^{3/2}".  It pays for the
choice of the prime.  `MM n` stands for the number of ring operations of the matrix multiplication,
the paper's `n^{ω+o(1)}`. -/
noncomputable def termPrime (MM : ℕ → ℝ) (n D : ℕ) : ℝ := MM n * (D : ℝ) ^ (3 / 2 : ℝ)

/-- **Theorem 17**, the third term of the additional time, "n² D g".  It pays for building the
instances. -/
noncomputable def termBuild (n D g : ℕ) : ℝ := (n : ℝ) ^ 2 * (D : ℝ) * (g : ℝ)

/-- Strassen's number of ring operations, up to a constant: `n^{log₂ 7}`. -/
noncomputable def strassen (n : ℕ) : ℝ := (n : ℝ) ^ Real.logb 2 7

/-- Strassen's number of ring operations is not negative. -/
theorem strassen_nonneg (n : ℕ) : 0 ≤ strassen n := Real.rpow_nonneg n.cast_nonneg _

/-- Proof of Theorem 19, by Theorem 5: "Let D be the largest power of four with D ≤
n^{1/18}". -/
noncomputable def paramD₅ (n : ℕ) : ℕ := 4 ^ Nat.log 4 ⌊(n : ℝ) ^ (1 / 18 : ℝ)⌋₊

/-- Proof of Theorem 19, by Theorem 5: "and let g := ⌈D^{1/36}⌉". -/
noncomputable def paramG₅ (n : ℕ) : ℕ := ⌈(paramD₅ n : ℝ) ^ (1 / 36 : ℝ)⌉₊

/-- Proof of Theorem 19, by Corollary 26: "Let D := ⌊n^{1/18}⌋". -/
noncomputable def paramD₂₆ (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (1 / 18 : ℝ)⌋₊

/-- Proof of Theorem 19, by Corollary 26: "and g := ⌈D^{0.0315}⌉". -/
noncomputable def paramG₂₆ (n : ℕ) : ℕ := ⌈(paramD₂₆ n : ℝ) ^ (0.0315 : ℝ)⌉₊

/-- Corollary 15: the size `⌊n²/√D⌋` of the sets into which `W` is split (at least 1, so
that the split makes sense for all values of the parameters). -/
noncomputable def splitCap (n D : ℕ) : ℕ := max 1 (queryCap n D)

end ThreeSumApsp

end
end

section

/-!
# Calculating with `O(n^a)` and `Õ(n^a)`

Closure properties of the two classes `IsBigOPow f a`, that is `f(n) = O(n^a)`, and
`IsPowPolylog f a`, that is `f(n) = O(n^a (log n)^{O(1)})`, which the paper writes `Õ(n^a)`.

A bound enters by `of_abs_le`, by `of_isBigO`, or from the model functions (`isBigOPow_rpow`,
`isBigOPow_natCast_pow`, `isBigOPow_const`, `isPowPolylog_rpow_mul_log_pow`, `isPowPolylog_log_pow`,
and for rounded powers `isBigOPow_ceil_rpow`, `isBigOPow_floor_rpow` and their inverses;
`IsBigOPow.natCeil` for rounding in general). Both classes are closed under sums, constant factors
and passing to a smaller function (`mono_left`). A product has the exponent `a + b` and a power the
exponent `a * k` (`pow`, `rpow`), to be brought to the wanted form by `mono`, which asks only for an
inequality between exponents. Substituting `n ↦ size n` multiplies nonnegative exponents
(`IsBigOPow.comp`, `IsPowPolylog.comp`), for `size n = O(n^μ)`, and then `log (size n) = Õ(1)`
(`IsBigOPow.isPowPolylog_log_natCast`). The classes are related by `IsBigOPow.isPowPolylog` and,
with a loss in the exponent, `IsPowPolylog.isBigOPow`; `eventually_abs_le` absorbs the constant as
well.
-/

public section

open Filter Asymptotics

namespace ThreeSumApsp

variable {f g : ℕ → ℝ} {a b : ℝ}

/-! ### `O(n^a)` -/

/-- `n ^ a = O(n^a)`. -/
theorem isBigOPow_rpow (a : ℝ) : IsBigOPow (fun n : ℕ => (n : ℝ) ^ a) a :=
  isBigO_refl _ _

/-- `n ^ k = O(n^k)` for a natural number `k`. -/
theorem isBigOPow_natCast_pow (k : ℕ) : IsBigOPow (fun n : ℕ => (n : ℝ) ^ k) k := by
  simpa only [Real.rpow_natCast] using isBigOPow_rpow (k : ℝ)

/-- `n = O(n^1)`. -/
theorem isBigOPow_natCast : IsBigOPow (fun n : ℕ => (n : ℝ)) 1 := by
  simpa only [Real.rpow_one] using isBigOPow_rpow 1

/-- A constant is `O(n^0)`. -/
theorem isBigOPow_const (c : ℝ) : IsBigOPow (fun _ => c) 0 :=
  isBigO_of_abs_le |c| 0 fun n _ => by rw [Real.rpow_zero, mul_one]

namespace IsBigOPow

/-- A bound `|f n| ≤ C * n ^ a` from some `n₀` on gives `f = O(n^a)`. -/
theorem of_abs_le (C : ℝ) (n₀ : ℕ) (h : ∀ n, n₀ ≤ n → |f n| ≤ C * (n : ℝ) ^ a) : IsBigOPow f a :=
  isBigO_of_abs_le C n₀ h

/-- If `g = O(n^a)` and `f = O(g)`, then `f = O(n^a)`. -/
theorem of_isBigO (hg : IsBigOPow g a) (hfg : f =O[atTop] g) : IsBigOPow f a :=
  hfg.trans hg

/-- If `|f n| ≤ |g n|` for all large `n` and `g = O(n^a)`, then `f = O(n^a)`. -/
theorem mono_left (hg : IsBigOPow g a) (h : ∀ᶠ n in atTop, |f n| ≤ |g n|) : IsBigOPow f a :=
  hg.of_isBigO (IsBigO.of_bound' h)

/-- If `0 ≤ f n ≤ g n` for all large `n` and `g = O(n^a)`, then `f = O(n^a)`. -/
theorem mono_left_of_nonneg (hg : IsBigOPow g a) (h0 : ∀ᶠ n in atTop, 0 ≤ f n)
    (h : ∀ᶠ n in atTop, f n ≤ g n) : IsBigOPow f a :=
  hg.mono_left ((h0.and h).mono fun _ hn => abs_le_abs_of_nonneg hn.1 hn.2)

/-- The exponent may be raised. -/
protected theorem mono (hf : IsBigOPow f a) (hab : a ≤ b) : IsBigOPow f b :=
  hf.trans (isBigO_rpow_rpow_of_le hab)

/-- `O(n^a) + O(n^a) = O(n^a)`. -/
protected theorem add (hf : IsBigOPow f a) (hg : IsBigOPow g a) :
    IsBigOPow (fun n => f n + g n) a :=
  IsBigO.add hf hg

/-- `O(n^a) · O(n^b) = O(n^(a+b))`. -/
protected theorem mul (hf : IsBigOPow f a) (hg : IsBigOPow g b) :
    IsBigOPow (fun n => f n * g n) (a + b) :=
  (IsBigO.mul hf hg).congr' EventuallyEq.rfl (rpow_mul_rpow_eventuallyEq a b)

/-- `O(n^a) ^ r = O(n^(a r))` for a real exponent `r ≥ 0`. -/
protected theorem rpow (hf : IsBigOPow f a) {r : ℝ} (hr : 0 ≤ r) :
    IsBigOPow (fun n => f n ^ r) (a * r) := by
  have h := IsBigO.rpow hr (Eventually.of_forall fun n : ℕ => Real.rpow_nonneg n.cast_nonneg a) hf
  exact h.congr_right fun n => (Real.rpow_mul n.cast_nonneg a r).symm

/-- `O(n^a) ^ k = O(n^(a k))` for a natural number `k`. -/
protected theorem pow (hf : IsBigOPow f a) (k : ℕ) : IsBigOPow (fun n => f n ^ k) (a * k) := by
  simpa only [Real.rpow_natCast] using hf.rpow k.cast_nonneg

/-- Constant factors are absorbed. -/
theorem const_mul (hf : IsBigOPow f a) (c : ℝ) : IsBigOPow (fun n => c * f n) a :=
  IsBigO.const_mul_left hf c

/-- If `f = O(n^a)` then `|f| = O(n^a)`. -/
protected theorem abs (hf : IsBigOPow f a) : IsBigOPow (fun n => |f n|) a :=
  IsBigO.norm_left hf

/-- The constant is absorbed: if `f = O(n^a)` and `a < b`, then `|f n| ≤ n ^ b` for all large `n`.
-/
theorem eventually_abs_le (hf : IsBigOPow f a) (hab : a < b) :
    ∀ᶠ n : ℕ in atTop, |f n| ≤ (n : ℝ) ^ b := by
  obtain ⟨C, hC⟩ := IsBigO.bound hf
  filter_upwards [hC, eventually_mul_rpow_le C hab] with n hn hCn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg n.cast_nonneg a)] at hn
  exact hn.trans hCn

/-- `O(n^a) ⊆ Õ(n^a)`. -/
theorem isPowPolylog (hf : IsBigOPow f a) : IsPowPolylog f a :=
  ⟨0, by simpa only [pow_zero, mul_one, IsBigOPow] using hf⟩

end IsBigOPow

/-- Rounding up keeps the class: if `f = O(n^a)` with `a ≥ 0`, then `⌈f n⌉ = O(n^a)`. -/
theorem IsBigOPow.natCeil (hf : IsBigOPow f a) (ha : 0 ≤ a) :
    IsBigOPow (fun n => (⌈f n⌉₊ : ℝ)) a := by
  refine (hf.abs.add ((isBigOPow_const 1).mono ha)).mono_left_of_nonneg
    (Eventually.of_forall fun n => Nat.cast_nonneg _) (Eventually.of_forall fun n => ?_)
  obtain hneg | hpos := le_or_gt (f n) 0
  · rw [Nat.ceil_eq_zero.2 hneg, Nat.cast_zero]
    positivity
  · exact (Nat.ceil_lt_add_one hpos.le).le.trans (add_le_add_left (le_abs_self _) 1)

/-- `⌈n ^ μ⌉ = O(n^μ)` for `μ ≥ 0`. -/
theorem isBigOPow_ceil_rpow {μ : ℝ} (hμ : 0 ≤ μ) :
    IsBigOPow (fun n : ℕ => (⌈(n : ℝ) ^ μ⌉₊ : ℝ)) μ :=
  (isBigOPow_rpow μ).natCeil hμ

/-- `⌊n ^ μ⌋ = O(n^μ)`. -/
theorem isBigOPow_floor_rpow (μ : ℝ) : IsBigOPow (fun n : ℕ => (⌊(n : ℝ) ^ μ⌋₊ : ℝ)) μ := by
  refine .of_abs_le 1 0 fun n _ => ?_
  rw [abs_of_nonneg (Nat.cast_nonneg _), one_mul]
  exact Nat.floor_le (Real.rpow_nonneg n.cast_nonneg μ)

/-- `⌈n ^ μ⌉⁻¹ = O(n^(-μ))`. -/
theorem isBigOPow_inv_ceil_rpow (μ : ℝ) : IsBigOPow (fun n : ℕ => (⌈(n : ℝ) ^ μ⌉₊ : ℝ)⁻¹) (-μ) := by
  refine .of_abs_le 1 1 fun n hn => ?_
  have hpos : 0 < (n : ℝ) ^ μ := Real.rpow_pos_of_pos (Nat.cast_pos.2 hn) μ
  rw [abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)), one_mul, Real.rpow_neg n.cast_nonneg]
  exact inv_anti₀ hpos (Nat.le_ceil _)

/-- `⌊n ^ μ⌋⁻¹ = O(n^(-μ))` for `μ ≥ 0`. -/
theorem isBigOPow_inv_floor_rpow {μ : ℝ} (hμ : 0 ≤ μ) :
    IsBigOPow (fun n : ℕ => (⌊(n : ℝ) ^ μ⌋₊ : ℝ)⁻¹) (-μ) := by
  refine .of_abs_le 2 1 fun n hn => ?_
  have hone : 1 ≤ (n : ℝ) ^ μ := Real.one_le_rpow (Nat.one_le_cast.2 hn) hμ
  have hfloor : (1 : ℝ) ≤ ⌊(n : ℝ) ^ μ⌋₊ := Nat.one_le_cast.2 (Nat.floor_pos.2 hone)
  have hlt : (n : ℝ) ^ μ < ⌊(n : ℝ) ^ μ⌋₊ + 1 := Nat.lt_floor_add_one _
  rw [abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)), Real.rpow_neg n.cast_nonneg,
    ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

/-! ### `Õ(n^a)` -/

/-- `n ^ a * (log n) ^ e = Õ(n^a)`. -/
theorem isPowPolylog_rpow_mul_log_pow (a : ℝ) (e : ℕ) :
    IsPowPolylog (fun n : ℕ => (n : ℝ) ^ a * Real.log n ^ e) a :=
  ⟨e, isBigO_refl _ _⟩

/-- `n ^ a * log n = Õ(n^a)`. -/
theorem isPowPolylog_rpow_mul_log (a : ℝ) :
    IsPowPolylog (fun n : ℕ => (n : ℝ) ^ a * Real.log n) a := by
  simpa only [pow_one] using isPowPolylog_rpow_mul_log_pow a 1

/-- `n ^ a = Õ(n^a)`. -/
theorem isPowPolylog_rpow (a : ℝ) : IsPowPolylog (fun n : ℕ => (n : ℝ) ^ a) a :=
  (isBigOPow_rpow a).isPowPolylog

/-- `(log n) ^ e = Õ(1)`. -/
theorem isPowPolylog_log_pow (e : ℕ) : IsPowPolylog (fun n : ℕ => Real.log n ^ e) 0 :=
  ⟨e, by simpa only [Real.rpow_zero, one_mul] using isBigO_refl (fun n : ℕ => Real.log n ^ e) atTop⟩

/-- `log n = Õ(1)`. -/
theorem isPowPolylog_log : IsPowPolylog (fun n : ℕ => Real.log n) 0 := by
  simpa only [pow_one] using isPowPolylog_log_pow 1

/-- A constant is `Õ(1)`. -/
theorem isPowPolylog_const (c : ℝ) : IsPowPolylog (fun _ => c) 0 :=
  (isBigOPow_const c).isPowPolylog

namespace IsPowPolylog

/-- A bound `|f n| ≤ C * (n ^ a * (log n) ^ e)` from some `n₀` on gives `f = Õ(n^a)`. -/
theorem of_abs_le (C : ℝ) (e n₀ : ℕ)
    (h : ∀ n, n₀ ≤ n → |f n| ≤ C * ((n : ℝ) ^ a * Real.log n ^ e)) : IsPowPolylog f a :=
  ⟨e, isBigO_of_abs_le C n₀ h⟩

/-- If `g = Õ(n^a)` and `f = O(g)`, then `f = Õ(n^a)`. -/
theorem of_isBigO (hg : IsPowPolylog g a) (hfg : f =O[atTop] g) : IsPowPolylog f a := by
  obtain ⟨e, hg⟩ := hg
  exact ⟨e, hfg.trans hg⟩

/-- If `|f n| ≤ |g n|` for all large `n` and `g = Õ(n^a)`, then `f = Õ(n^a)`. -/
theorem mono_left (hg : IsPowPolylog g a) (h : ∀ᶠ n in atTop, |f n| ≤ |g n|) : IsPowPolylog f a :=
  hg.of_isBigO (IsBigO.of_bound' h)

/-- If `0 ≤ f n ≤ g n` for all large `n` and `g = Õ(n^a)`, then `f = Õ(n^a)`. -/
theorem mono_left_of_nonneg (hg : IsPowPolylog g a) (h0 : ∀ᶠ n in atTop, 0 ≤ f n)
    (h : ∀ᶠ n in atTop, f n ≤ g n) : IsPowPolylog f a :=
  hg.mono_left ((h0.and h).mono fun _ hn => abs_le_abs_of_nonneg hn.1 hn.2)

/-- The exponent may be raised. -/
protected theorem mono (hf : IsPowPolylog f a) (hab : a ≤ b) : IsPowPolylog f b := by
  obtain ⟨e, hf⟩ := hf
  exact ⟨e, hf.trans (isBigO_rpow_mul_log_pow_of_le hab le_rfl)⟩

/-- `Õ(n^a) + Õ(n^a) = Õ(n^a)`. -/
protected theorem add (hf : IsPowPolylog f a) (hg : IsPowPolylog g a) :
    IsPowPolylog (fun n => f n + g n) a := by
  obtain ⟨e₁, hf⟩ := hf
  obtain ⟨e₂, hg⟩ := hg
  exact ⟨max e₁ e₂, (hf.trans (isBigO_rpow_mul_log_pow_of_le le_rfl (le_max_left _ _))).add
    (hg.trans (isBigO_rpow_mul_log_pow_of_le le_rfl (le_max_right _ _)))⟩

/-- Constant factors are absorbed. -/
theorem const_mul (hf : IsPowPolylog f a) (c : ℝ) : IsPowPolylog (fun n => c * f n) a := by
  obtain ⟨e, hf⟩ := hf
  exact ⟨e, hf.const_mul_left c⟩

/-- Constant factors are absorbed. -/
theorem mul_const (hf : IsPowPolylog f a) (c : ℝ) : IsPowPolylog (fun n => f n * c) a := by
  simpa only [mul_comm] using hf.const_mul c

/-- `Õ(n^a) · Õ(n^b) = Õ(n^(a+b))`. -/
protected theorem mul (hf : IsPowPolylog f a) (hg : IsPowPolylog g b) :
    IsPowPolylog (fun n => f n * g n) (a + b) := by
  obtain ⟨e₁, hf⟩ := hf
  obtain ⟨e₂, hg⟩ := hg
  refine ⟨e₁ + e₂, (hf.mul hg).congr' EventuallyEq.rfl ?_⟩
  filter_upwards [rpow_mul_rpow_eventuallyEq a b] with n hn
  rw [← hn, pow_add, mul_mul_mul_comm]

/-- `Õ(n^a) ^ k = Õ(n^(a k))` for a natural number `k`. -/
protected theorem pow (hf : IsPowPolylog f a) (k : ℕ) :
    IsPowPolylog (fun n => f n ^ k) (a * k) := by
  obtain ⟨e, hf⟩ := hf
  refine ⟨e * k, (hf.pow k).congr_right fun n => ?_⟩
  rw [mul_pow, ← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul n.cast_nonneg]

/-- `Õ(n^a) ^ r = Õ(n^(a r))` for a real exponent `r ≥ 0`. -/
protected theorem rpow (hf : IsPowPolylog f a) {r : ℝ} (hr : 0 ≤ r) :
    IsPowPolylog (fun n => f n ^ r) (a * r) := by
  obtain ⟨e, hf⟩ := hf
  obtain ⟨E, hE⟩ := exists_nat_ge ((e : ℝ) * r)
  have hpow : ∀ n : ℕ, 0 ≤ (n : ℝ) ^ a := fun n => Real.rpow_nonneg n.cast_nonneg a
  have hlogpow : ∀ n : ℕ, 0 ≤ Real.log n ^ e := fun n => pow_nonneg (Real.log_natCast_nonneg n) e
  refine ⟨E, (hf.rpow hr (Eventually.of_forall fun n => mul_nonneg (hpow n) (hlogpow n))).trans ?_⟩
  -- `(n^a (log n)^e)^r = n^(a r) (log n)^(e r) ≤ n^(a r) (log n)^E` as soon as `log n ≥ 1`
  refine isBigO_of_abs_le 1 3 fun n hn => ?_
  have hlog : 1 ≤ Real.log n := Real.one_le_log_natCast_of_three_le hn
  rw [one_mul, abs_of_nonneg (Real.rpow_nonneg (mul_nonneg (hpow n) (hlogpow n)) r),
    Real.mul_rpow (hpow n) (hlogpow n), ← Real.rpow_mul n.cast_nonneg,
    ← Real.rpow_natCast (Real.log n) e, ← Real.rpow_mul (zero_le_one.trans hlog),
    ← Real.rpow_natCast (Real.log n) E]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hlog hE)
    (Real.rpow_nonneg n.cast_nonneg _)

/-- If `f = Õ(n^a)` then `|f| = Õ(n^a)`. -/
protected theorem abs (hf : IsPowPolylog f a) : IsPowPolylog (fun n => |f n|) a := by
  obtain ⟨e, hf⟩ := hf
  exact ⟨e, hf.norm_left⟩

/-- If `f = Õ(n^a)` and `g n = f n` for all large `n`, then `g = Õ(n^a)`. -/
protected theorem congr (hf : IsPowPolylog f a) (h : f =ᶠ[atTop] g) : IsPowPolylog g a := by
  obtain ⟨e, hf⟩ := hf
  exact ⟨e, hf.congr' h EventuallyEq.rfl⟩

/-- Logarithms are absorbed: `Õ(n^a) ⊆ O(n^b)` for `a < b`. -/
theorem isBigOPow (hf : IsPowPolylog f a) (hab : a < b) : IsBigOPow f b := by
  obtain ⟨e, hf⟩ := hf
  exact hf.trans (isBigO_rpow_mul_log_pow_rpow hab e)

/-- The constant and the logarithms are absorbed: if `f = Õ(n^a)` and `a < b`, then `|f n| ≤ n ^ b`
for all large `n`. -/
theorem eventually_abs_le (hf : IsPowPolylog f a) (hab : a < b) :
    ∀ᶠ n : ℕ in atTop, |f n| ≤ (n : ℝ) ^ b :=
  (hf.isBigOPow (left_lt_add_div_two.2 hab)).eventually_abs_le (add_div_two_lt_right.2 hab)

end IsPowPolylog

/-- If `size n = O(n^μ)` for some `μ`, then `log (size n) = Õ(1)`. -/
theorem IsBigOPow.isPowPolylog_log_natCast {size : ℕ → ℕ} {μ : ℝ}
    (hsize : IsBigOPow (fun n => (size n : ℝ)) μ) :
    IsPowPolylog (fun n => Real.log (size n)) 0 := by
  refine (isPowPolylog_log.const_mul (max μ 0 + 1)).mono_left_of_nonneg
    (Eventually.of_forall fun n => Real.log_natCast_nonneg _) ?_
  filter_upwards [(hsize.mono (le_max_left μ 0)).eventually_abs_le (lt_add_one _),
    eventually_gt_atTop 0] with n hle hn
  obtain hzero | hpos := (size n).eq_zero_or_pos
  · rw [hzero, Nat.cast_zero, Real.log_zero]
    exact mul_nonneg (add_nonneg (le_max_right μ 0) zero_le_one) (Real.log_natCast_nonneg n)
  · rw [abs_of_nonneg (Nat.cast_nonneg _)] at hle
    rw [← Real.log_rpow (Nat.cast_pos.2 hn)]
    exact Real.log_le_log (Nat.cast_pos.2 hpos) hle

/-- Substituting a size: if `G(s) = O(s^a)` and `size n = O(n^μ)` with `a, μ ≥ 0`, then
`G(size n) = O(n^(a μ))`. The sizes need not tend to infinity. -/
protected theorem IsBigOPow.comp {G : ℕ → ℝ} {size : ℕ → ℕ} {μ : ℝ} (hG : IsBigOPow G a)
    (hsize : IsBigOPow (fun n => (size n : ℝ)) μ) (ha : 0 ≤ a) (hμ : 0 ≤ μ) :
    IsBigOPow (fun n => G (size n)) (a * μ) := by
  have hmodel : IsBigOPow (fun n => (size n : ℝ) ^ a + 1) (a * μ) :=
    ((hsize.rpow ha).mono (mul_comm μ a).le).add ((isBigOPow_const 1).mono (mul_nonneg ha hμ))
  exact hmodel.of_isBigO
    (isBigO_comp_add_one hG (fun s => Real.rpow_nonneg s.cast_nonneg a) size)

/-- Substituting a size: if `G(s) = Õ(s^a)` and `size n = O(n^μ)` with `a, μ ≥ 0`, then
`G(size n) = Õ(n^(a μ))`. The sizes need not tend to infinity. -/
protected theorem IsPowPolylog.comp {G : ℕ → ℝ} {size : ℕ → ℕ} {μ : ℝ} (hG : IsPowPolylog G a)
    (hsize : IsBigOPow (fun n => (size n : ℝ)) μ) (ha : 0 ≤ a) (hμ : 0 ≤ μ) :
    IsPowPolylog (fun n => G (size n)) (a * μ) := by
  obtain ⟨e, hG⟩ := hG
  have hmain := (hsize.rpow ha).isPowPolylog.mul (hsize.isPowPolylog_log_natCast.pow e)
  rw [zero_mul, add_zero, mul_comm μ a] at hmain
  exact (hmain.add ((isPowPolylog_const 1).mono (mul_nonneg ha hμ))).of_isBigO
    (isBigO_comp_add_one hG (fun s => mul_nonneg (Real.rpow_nonneg s.cast_nonneg a)
      (pow_nonneg (Real.log_natCast_nonneg s) e)) size)

/-- `n ^ a * (log n + 1) ^ e = Õ(n^a)`. -/
theorem isPowPolylog_rpow_mul_log_add_one_pow (a : ℝ) (e : ℕ) :
    IsPowPolylog (fun n : ℕ => (n : ℝ) ^ a * (Real.log n + 1) ^ e) a := by
  have h := (isPowPolylog_rpow a).mul ((isPowPolylog_log.add (isPowPolylog_const 1)).pow e)
  rwa [zero_mul, add_zero] at h

/-- `log (c * n ^ κ) = Õ(1)`. -/
theorem isPowPolylog_log_mul_rpow (c κ : ℝ) :
    IsPowPolylog (fun n : ℕ => Real.log (c * (n : ℝ) ^ κ)) 0 := by
  obtain rfl | hc := eq_or_ne c 0
  · simpa only [zero_mul, Real.log_zero] using isPowPolylog_const 0
  · refine ((isPowPolylog_const (Real.log c)).add (isPowPolylog_log.const_mul κ)).congr ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hpos : (0 : ℝ) < n := Nat.cast_pos.2 hn
    rw [Real.log_mul hc (Real.rpow_pos_of_pos hpos κ).ne', Real.log_rpow hpos]

end ThreeSumApsp

end
end

section

/-!
# Calculating with `n^{a+o(1)}`

`IsPowLittleO f a` reads `f(n) = n^{a+o(1)}` as an upper bound on `|f(n)|`: there is a sequence
`ε(n) → 0` with `|f(n)| ≤ n^{a+ε(n)}` for all large `n`. This says the same as `f(n) = O(n^{a+η})`
for every `η > 0` (`isPowLittleO_iff`). In the second form the rules of the notation follow from the
rules for `O`:

* the exponent may grow (`IsPowLittleO.mono`), and a strictly larger exponent absorbs the `o(1)`
  (`IsPowLittleO.isBigOPow`);
* sums, products and constant factors (`IsPowLittleO.add`, `IsPowLittleO.mul`,
  `IsPowLittleO.const_mul`);
* `(n^{d+o(1)})^{c+o(1)} = n^{cd+o(1)}` for `c, d ≥ 0` (`IsPowLittleO.comp`);
* `O(n^a)` and `O(n^a (log n)^{O(1)})` are `n^{a+o(1)}` (`IsBigOPow.isPowLittleO`,
  `IsPowPolylog.isPowLittleO`).
-/

public section

open Filter Asymptotics

namespace ThreeSumApsp

variable {f g T : ℕ → ℝ} {size : ℕ → ℕ} {a b c d η : ℝ}

/-! ### The two readings of the notation -/

/-- The `o(1)` is absorbed: if `f = n^{a+o(1)}` and `a < b`, then `|f n| ≤ n ^ b` for all large `n`.
-/
theorem IsPowLittleO.eventually_abs_le (h : IsPowLittleO f a) (hab : a < b) :
    ∀ᶠ n : ℕ in atTop, |f n| ≤ (n : ℝ) ^ b := by
  obtain ⟨ε, hε, hf⟩ := h
  filter_upwards [hf, hε.eventually_lt_const (sub_pos.2 hab), eventually_ge_atTop 1]
    with n hfn hεn hn
  exact hfn.trans (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 hn) (by linarith))

/-- If for every `η > 0`, `|f(n)| ≤ n^{a+η}` for all large `n`, then `f(n) = n^{a+o(1)}`. For
`ε(n)` take the excess of the exponent that is needed at `n`: the number with
`n^{a+ε(n)} = max(|f(n)|, n^a)`. -/
theorem IsPowLittleO.of_eventually_abs_le
    (h : ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, |f n| ≤ (n : ℝ) ^ (a + η)) : IsPowLittleO f a := by
  -- All three claims are about `n ≥ 2`, where `n > 1` and the maximum is positive.
  have hbase : ∀ n : ℕ, 2 ≤ n → (1 : ℝ) < n ∧ 0 < max |f n| ((n : ℝ) ^ a) := fun n hn =>
    ⟨by exact_mod_cast hn, lt_max_of_lt_right (Real.rpow_pos_of_pos (by positivity) a)⟩
  refine ⟨fun n => Real.logb n (max |f n| ((n : ℝ) ^ a)) - a,
    tendsto_order.2 ⟨fun δ hδ => ?_, fun δ hδ => ?_⟩, ?_⟩
  · -- `ε(n) ≥ 0`, because the maximum is at least `n^a`.
    filter_upwards [eventually_ge_atTop 2] with n hn
    obtain ⟨hn1, hpos⟩ := hbase n hn
    have hge : a ≤ Real.logb n (max |f n| ((n : ℝ) ^ a)) :=
      (Real.le_logb_iff_rpow_le hn1 hpos).2 (le_max_right _ _)
    linarith [hδ, hge]
  · -- `ε(n) ≤ δ/2` as soon as `|f(n)| ≤ n^{a+δ/2}`.
    filter_upwards [h (δ / 2) (half_pos hδ), eventually_ge_atTop 2] with n hfn hn
    obtain ⟨hn1, hpos⟩ := hbase n hn
    have hle : Real.logb n (max |f n| ((n : ℝ) ^ a)) ≤ a + δ / 2 :=
      (Real.logb_le_iff_le_rpow hn1 hpos).2
        (max_le hfn (Real.rpow_le_rpow_of_exponent_le hn1.le (by linarith)))
    linarith [hδ, hle]
  · -- `n^{a+ε(n)}` is the maximum.
    filter_upwards [eventually_ge_atTop 2] with n hn
    obtain ⟨hn1, hpos⟩ := hbase n hn
    rw [add_sub_cancel, Real.rpow_logb (zero_lt_one.trans hn1) hn1.ne' hpos]
    exact le_max_left _ _

/-- `f(n) = n^{a+o(1)}` if and only if `f(n) = O(n^{a+η})` for every `η > 0`. -/
theorem isPowLittleO_iff : IsPowLittleO f a ↔ ∀ η : ℝ, 0 < η → IsBigOPow f (a + η) :=
  ⟨fun h η hη => (isBigOPow_rpow (a + η)).mono_left
      ((h.eventually_abs_le (lt_add_of_pos_right a hη)).mono
        fun _ hfn => hfn.trans (le_abs_self _)),
    fun h => .of_eventually_abs_le fun η hη =>
      (h (η / 2) (half_pos hη)).eventually_abs_le (by linarith)⟩

/-! ### The rules -/

/-- `n^{a+o(1)} ⊆ n^{b+o(1)}` for `a ≤ b`. -/
protected theorem IsPowLittleO.mono (h : IsPowLittleO f a) (hab : a ≤ b) : IsPowLittleO f b :=
  isPowLittleO_iff.2 fun η hη => (isPowLittleO_iff.1 h η hη).mono (by linarith)

/-- `n^{a+o(1)} ⊆ O(n^b)` for `a < b`. -/
theorem IsPowLittleO.isBigOPow (h : IsPowLittleO f a) (hab : a < b) : IsBigOPow f b :=
  (isPowLittleO_iff.1 h (b - a) (sub_pos.2 hab)).mono (by linarith)

/-- `O(n^a) ⊆ n^{a+o(1)}`. -/
theorem IsBigOPow.isPowLittleO (h : IsBigOPow f a) : IsPowLittleO f a :=
  isPowLittleO_iff.2 fun _ hη => h.mono (by linarith)

/-- `O(n^a (log n)^{O(1)}) ⊆ n^{a+o(1)}`. -/
theorem IsPowPolylog.isPowLittleO (h : IsPowPolylog f a) : IsPowLittleO f a :=
  isPowLittleO_iff.2 fun _ hη => h.isBigOPow (by linarith)

/-- `n^{a+o(1)} + n^{a+o(1)} = n^{a+o(1)}`. -/
protected theorem IsPowLittleO.add (hf : IsPowLittleO f a) (hg : IsPowLittleO g a) :
    IsPowLittleO (fun n => f n + g n) a :=
  isPowLittleO_iff.2 fun η hη => (isPowLittleO_iff.1 hf η hη).add (isPowLittleO_iff.1 hg η hη)

/-- `n^{a+o(1)} · n^{b+o(1)} = n^{a+b+o(1)}`. -/
protected theorem IsPowLittleO.mul (hf : IsPowLittleO f a) (hg : IsPowLittleO g b) :
    IsPowLittleO (fun n => f n * g n) (a + b) :=
  isPowLittleO_iff.2 fun η hη => ((isPowLittleO_iff.1 hf _ (half_pos hη)).mul
    (isPowLittleO_iff.1 hg _ (half_pos hη))).mono (by linarith)

/-- Constant factors are absorbed. -/
theorem IsPowLittleO.const_mul (hf : IsPowLittleO f a) (c : ℝ) :
    IsPowLittleO (fun n => c * f n) a :=
  isPowLittleO_iff.2 fun η hη => (isPowLittleO_iff.1 hf η hη).const_mul c

/-! ### Composition -/

/-- For `c, d ≥ 0` and `η > 0` there is `t > 0` with `(c + t)(d + t) ≤ cd + η`. -/
private theorem exists_pos_add_mul_add_le (hc : 0 ≤ c) (hd : 0 ≤ d) (hη : 0 < η) :
    ∃ t : ℝ, 0 < t ∧ (c + t) * (d + t) ≤ c * d + η := by
  have hcd : 0 < c + d + 1 := by linarith
  have ht : 0 < min 1 (η / (c + d + 1)) := lt_min one_pos (div_pos hη hcd)
  refine ⟨min 1 (η / (c + d + 1)), ht, ?_⟩
  set t := min 1 (η / (c + d + 1))
  have hsq : t * t ≤ t * 1 := mul_le_mul_of_nonneg_left (min_le_left _ _) ht.le
  have hlin : t * (c + d + 1) ≤ η := (le_div_iff₀ hcd).1 (min_le_right _ _)
  -- `(c + t)(d + t) = cd + t(c + d) + t² ≤ cd + t(c + d + 1) ≤ cd + η`
  linarith [hsq, hlin]

/-- `(n^{d+o(1)})^{c+o(1)} = n^{cd+o(1)}`: if `T(s) = s^{c+o(1)}` and `size(n) = n^{d+o(1)}` then
`T(size(n)) = n^{cd+o(1)}`, for `c, d ≥ 0`. The sizes need not tend to infinity. -/
protected theorem IsPowLittleO.comp (hT : IsPowLittleO T c)
    (hs : IsPowLittleO (fun n => (size n : ℝ)) d) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    IsPowLittleO (fun n => T (size n)) (c * d) := by
  refine isPowLittleO_iff.2 fun η hη => ?_
  obtain ⟨t, ht, hexp⟩ := exists_pos_add_mul_add_le hc hd hη
  exact ((isPowLittleO_iff.1 hT t ht).comp (isPowLittleO_iff.1 hs t ht) (by linarith)
    (by linarith)).mono hexp

end ThreeSumApsp

end
end

section

/-!
# One-sided bounds `O(n^a)`, `Õ(n^a)` and `n^{a+o(1)}`

A running time is bounded from above only. `UpperBigOPow f a`, `UpperPowPolylog f a` and
`UpperPowLittleO f a` say that `f(n)` is eventually at most `C n^a`, at most `C n^a (log n)^e`, and
at most `n^{a+ε(n)}` with `ε(n) → 0`, where `IsBigOPow`, `IsPowPolylog` and `IsPowLittleO` say this
of `|f(n)|`.

A bound on `|f|` is a bound on `f` (`IsBigOPow.upperBigOPow`), and the function may be replaced by a
smaller one (`mono_left`); these two lemmas have the same names for the three classes. For `Õ(n^a)`
and `n^{a+o(1)}` a bound on `f` is a bound by a nonnegative function of the class that bounds `|f|`
(`UpperPowPolylog.exists_isPowPolylog`). For `Õ(n^a)` the closure properties follow: a bound on `f`
is a bound on `|f|` if `f` is eventually nonnegative (`UpperPowPolylog.isPowPolylog`), sums,
nonnegative constant factors, products with a nonnegative factor, a larger exponent (`mono`).
Logarithms and the `o(1)` are absorbed by a strictly larger exponent
(`UpperPowPolylog.upperBigOPow`, `UpperPowLittleO.upperBigOPow`).
-/

@[expose] public section

open Filter Asymptotics

namespace ThreeSumApsp

/-- `f(n) = O(n^a)`, as an upper bound. -/
def UpperBigOPow (f : ℕ → ℝ) (a : ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ n : ℕ in Filter.atTop, f n ≤ C * (n : ℝ) ^ a

/-- `f(n) = O(n^a (log n)^{O(1)})`, as an upper bound. -/
def UpperPowPolylog (f : ℕ → ℝ) (a : ℝ) : Prop :=
  ∃ (C : ℝ) (e : ℕ), ∀ᶠ n : ℕ in Filter.atTop, f n ≤ C * ((n : ℝ) ^ a * Real.log n ^ e)

/-- There is a sequence `ε(n) → 0` with `f(n) ≤ n^{a+ε(n)}` for all large `n`: a bound on `f` and
not on `|f|` (that is `IsPowLittleO`). -/
def UpperPowLittleO (f : ℕ → ℝ) (a : ℝ) : Prop :=
  ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
    ∀ᶠ n : ℕ in Filter.atTop, f n ≤ (n : ℝ) ^ (a + ε n)

variable {f f' g : ℕ → ℝ} {a b : ℝ}

/-! ### `O(n^a)` from above -/

/-- `f = O(n^a)` is in particular an upper bound on `f`. -/
theorem IsBigOPow.upperBigOPow (hf : IsBigOPow f a) : UpperBigOPow f a := by
  obtain ⟨C, hC⟩ := IsBigO.bound hf
  refine ⟨C, hC.mono fun n hn => ?_⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg n.cast_nonneg a)] at hn
  exact (le_abs_self _).trans hn

namespace UpperBigOPow

/-- The function may be replaced by one that is eventually at most as large. -/
theorem mono_left (h : UpperBigOPow f a) (hle : ∀ᶠ n in atTop, f' n ≤ f n) : UpperBigOPow f' a := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, (hle.and hC).mono fun n hn => hn.1.trans hn.2⟩

end UpperBigOPow

/-! ### `Õ(n^a)` from above -/

/-- `f = Õ(n^a)` is in particular an upper bound on `f`. -/
theorem IsPowPolylog.upperPowPolylog (hf : IsPowPolylog f a) : UpperPowPolylog f a := by
  obtain ⟨e, hf⟩ := hf
  obtain ⟨C, hC⟩ := hf.bound
  refine ⟨C, e, hC.mono fun n hn => ?_⟩
  have hnonneg : 0 ≤ (n : ℝ) ^ a * Real.log n ^ e :=
    mul_nonneg (Real.rpow_nonneg n.cast_nonneg a) (pow_nonneg (Real.log_natCast_nonneg n) e)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnonneg] at hn
  exact (le_abs_self _).trans hn

namespace UpperPowPolylog

/-- The function may be replaced by one that is eventually at most as large. -/
theorem mono_left (h : UpperPowPolylog f a) (hle : ∀ᶠ n in atTop, f' n ≤ f n) :
    UpperPowPolylog f' a := by
  obtain ⟨C, e, hC⟩ := h
  exact ⟨C, e, (hle.and hC).mono fun n hn => hn.1.trans hn.2⟩

/-- An upper bound `Õ(n^a)` is a bound by a nonnegative function of the class `Õ(n^a)`. -/
theorem exists_isPowPolylog (h : UpperPowPolylog f a) :
    ∃ g : ℕ → ℝ, (∀ n, 0 ≤ g n) ∧ IsPowPolylog g a ∧ ∀ᶠ n in atTop, f n ≤ g n := by
  obtain ⟨C, e, hC⟩ := h
  exact ⟨fun n => |C * ((n : ℝ) ^ a * Real.log n ^ e)|, fun n => abs_nonneg _,
    ((isPowPolylog_rpow_mul_log_pow a e).const_mul C).abs,
    hC.mono fun n hn => hn.trans (le_abs_self _)⟩

/-- For a function that is eventually nonnegative, the bound on `f` is a bound on `|f|`. -/
theorem isPowPolylog (h : UpperPowPolylog f a) (h0 : ∀ᶠ n in atTop, 0 ≤ f n) :
    IsPowPolylog f a := by
  obtain ⟨g, -, hg, hfg⟩ := h.exists_isPowPolylog
  exact hg.mono_left_of_nonneg h0 hfg

/-- The exponent may be raised. -/
protected theorem mono (h : UpperPowPolylog f a) (hab : a ≤ b) : UpperPowPolylog f b := by
  obtain ⟨g, -, hg, hfg⟩ := h.exists_isPowPolylog
  exact (hg.mono hab).upperPowPolylog.mono_left hfg

/-- `Õ(n^a) + Õ(n^a) = Õ(n^a)`, from above. -/
protected theorem add (hf : UpperPowPolylog f a) (hg : UpperPowPolylog g a) :
    UpperPowPolylog (fun n => f n + g n) a := by
  obtain ⟨F, -, hF, hfF⟩ := hf.exists_isPowPolylog
  obtain ⟨G, -, hG, hgG⟩ := hg.exists_isPowPolylog
  exact (hF.add hG).upperPowPolylog.mono_left
    ((hfF.and hgG).mono fun n hn => add_le_add hn.1 hn.2)

/-- Nonnegative constant factors are absorbed. -/
theorem const_mul (hf : UpperPowPolylog f a) {c : ℝ} (hc : 0 ≤ c) :
    UpperPowPolylog (fun n => c * f n) a := by
  obtain ⟨F, -, hF, hfF⟩ := hf.exists_isPowPolylog
  exact (hF.const_mul c).upperPowPolylog.mono_left
    (hfF.mono fun n hn => mul_le_mul_of_nonneg_left hn hc)

/-- `Õ(n^a) · Õ(n^b) = Õ(n^(a+b))`, from above, if the second factor is eventually nonnegative. -/
protected theorem mul (hf : UpperPowPolylog f a) (hg : UpperPowPolylog g b)
    (hg0 : ∀ᶠ n in atTop, 0 ≤ g n) :
    UpperPowPolylog (fun n => f n * g n) (a + b) := by
  obtain ⟨F, -, hF, hfF⟩ := hf.exists_isPowPolylog
  exact (hF.mul (hg.isPowPolylog hg0)).upperPowPolylog.mono_left
    ((hfF.and hg0).mono fun n hn => mul_le_mul_of_nonneg_right hn.1 hn.2)

/-- Logarithms are absorbed: `Õ(n^a) ⊆ O(n^b)` for `a < b`, from above. -/
theorem upperBigOPow (h : UpperPowPolylog f a) (hab : a < b) : UpperBigOPow f b := by
  obtain ⟨g, -, hg, hfg⟩ := h.exists_isPowPolylog
  exact (hg.isBigOPow hab).upperBigOPow.mono_left hfg

end UpperPowPolylog

/-! ### `n^{a+o(1)}` from above -/

/-- `f = n^{a+o(1)}` is in particular an upper bound on `f`. -/
theorem IsPowLittleO.upperPowLittleO (hf : IsPowLittleO f a) : UpperPowLittleO f a := by
  obtain ⟨ε, hε, hf⟩ := hf
  exact ⟨ε, hε, hf.mono fun n hn => (le_abs_self _).trans hn⟩

namespace UpperPowLittleO

/-- The function may be replaced by one that is eventually at most as large. -/
theorem mono_left (h : UpperPowLittleO f a) (hle : ∀ᶠ n in atTop, f' n ≤ f n) :
    UpperPowLittleO f' a := by
  obtain ⟨ε, hε, hf⟩ := h
  exact ⟨ε, hε, (hle.and hf).mono fun n hn => hn.1.trans hn.2⟩

/-- An upper bound `n^{a+o(1)}` is a bound by a nonnegative function of the class `n^{a+o(1)}`. -/
theorem exists_isPowLittleO (h : UpperPowLittleO f a) :
    ∃ g : ℕ → ℝ, (∀ n, 0 ≤ g n) ∧ IsPowLittleO g a ∧ ∀ᶠ n in atTop, f n ≤ g n := by
  obtain ⟨ε, hε, hf⟩ := h
  exact ⟨fun n => (n : ℝ) ^ (a + ε n), fun n => Real.rpow_nonneg n.cast_nonneg _,
    ⟨ε, hε, Eventually.of_forall fun n => (abs_of_nonneg (Real.rpow_nonneg n.cast_nonneg _)).le⟩,
    hf⟩

/-- The `o(1)` is absorbed: `n^{a+o(1)} ⊆ O(n^b)` for `a < b`, from above. -/
theorem upperBigOPow (h : UpperPowLittleO f a) (hab : a < b) : UpperBigOPow f b := by
  obtain ⟨g, -, hg, hfg⟩ := h.exists_isPowLittleO
  exact (hg.isBigOPow hab).upperBigOPow.mono_left hfg

end UpperPowLittleO

end ThreeSumApsp

end
end

section

/-!
# Running-time claims of Sections 2 to 4, for an abstract notion of "solved in time T"

The paper derives many of its running times from others: "Plug Theorem 19 into Theorem 21", "This is
Corollary 26 with N = n". To check such deductions on their own, this file introduces

* the record `DetTimeModel`: for each problem of Sections 2 to 4 a predicate on running times `T`,
  read as "a deterministic algorithm solves the problem in time `T`", about which nothing is
  assumed (the record `ConditionalTimes.TimeModel` of the three conditional lemmas is another
  one, and nothing links the two);
* two closure properties of the set of running times (namespace `Closure`), which are hypotheses
  like the claims;
* the claims, each as a proposition about `M : DetTimeModel` (namespace `Claim`): time sentences of
  the paper, transfer claims ("if B is solved in time T then A is solved in time extra + calls · T")
  that the paper proves or calls straightforward, and the results it cites from the literature
  (docstrings marked CITED, names starting with an author key, such as `Claim.CH20_Theorem_5_1`).

The lemmas of the files beside this one, such as `Corollary16.of_corollary_26`, are implications
between claims, valid for every `M`. No machine is defined here and no running time is proved here.
They are applied to the interpretation `Light.lightModel`, in which `M.problem T` says that a
procedure of a program of the light language solves the problem within `T` steps; there the lemmas
carry the running times of the programs to the theorems of the paper, and the compiler carries these
to the word RAM.  For that interpretation both closure properties and every claim, at the parameters
of the paper, are proved, the cited results included: the reductions are written as programs
(theorems named `claim_…` and `closure_…`), and the derived claims follow by the lemmas.  So no
statement about the word RAM has a claim as a hypothesis.

Conventions.

* The parameters of a running time.  Sizes (`n`, `N`, `s`) are exact.  `D` is exact for the matrix
  problems (the matrices are `N × D` and `D × N`); for the two triangle problems of Section 3.1 it
  is a declared parameter, given with the input: a graph whose middle part has at most `D` vertices.
  Only `w` and `u` are upper bounds: "at most `w` query pairs (or positions)", "numbers of absolute
  value at most `u`".
* Sizes are at least 1 and bounds `u` on numbers are at least 1.  The value of a running time at
  size 0 or at a bound below 1 has no meaning: `M.problem T` says nothing about it.
* Word length.  The intended machine is the paper's word RAM (Section 2); its words are taken to
  have `Θ(log(size))` bits, and `Θ(log(n + D))` bits for the four problems that have the parameter
  `D`.  Numbers need not fit into one word, since `u` is not bounded in terms of the size: a number
  of absolute value at most `u` takes at most about `1 + log u` words, whatever the size (sizes go
  down to 1), and about `κ` words if `u = n^κ`.  This is why factors `1 + log u` appear in
  overheads.  For `u = n^{O(1)}`, the case of the paper's theorems, these factors are constants or
  logarithms.
* Calls.  As in Section 3 of the paper ("the extra time plus the total time to solve B on each
  instance created"), a transfer claim charges a call of an algorithm exactly its running time, and
  everything else to the extra time.  An algorithm that is called runs on the caller's machine,
  whose words may be longer than its own input would require. Proving the claims for an
  interpretation `M` requires that this is legitimate for `M`.
* The bound `u` on the numbers is an argument of its own, not a function of the size, because
  Theorem 21(b) fixes the bound and lets the size vary.
* `O(·)` with several parameters is written with an explicit constant.  `O(·)` in `n` alone, along
  `u = n^κ`, is `UpperBigOPow`, `UpperPowPolylog` or `UpperPowLittleO`: a running time is only ever
  bounded from above.
-/

@[expose] public section

namespace ThreeSumApsp

/-- An interpretation of "a deterministic algorithm solves the problem in time T", for each problem
of Sections 2 to 4. Each field is a predicate on running times.  The intended meaning of
`M.problem T`: there is a deterministic algorithm that gives a correct answer on every input, and
that takes time at most `T(parameters)` on every input with these parameters (sizes and `D` as
given, at most `w` pairs, numbers at most `u`; sizes and `u` at least 1). -/
structure DetTimeModel where
  /-- Theorem 5: given `X ∈ ℤ^{N×D}`, `Y ∈ ℤ^{D×N}` with entries of absolute value at most
  `u` and a set of at most `w` positions, compute the wanted entries of `XY` (`IsWantedEntries`).
  The arguments of the time are `N D w u`. -/
  thinProduct : (ℕ → ℕ → ℕ → ℝ → ℝ) → Prop
  /-- #Lop-AE-SparseTri(n, D), Definition 14, with at most `w` query pairs
  (`LopInstance.IsCountingAnswer`).  The arguments of the time are `n D w`. -/
  lopCount : (ℕ → ℕ → ℕ → ℝ) → Prop
  /-- Lop-AE-SparseTri(n, D), Definition 13, with at most `w` query pairs
  (`LopInstance.IsDetectionAnswer`).  The arguments of the time are `n D w`. -/
  lopDetect : (ℕ → ℕ → ℕ → ℝ) → Prop
  /-- Exact Triangle on `n` vertices per part with integer weights of absolute value at most `u`
  (`TriangleInstance.HasZeroTriangle`).  The arguments of the time are `n u`. -/
  exactTriangle : (ℕ → ℝ → ℝ) → Prop
  /-- Negative Triangle, decision (`TriangleInstance.HasNegativeTriangle`).  Arguments `n u`. -/
  negativeTriangle : (ℕ → ℝ → ℝ) → Prop
  /-- Convolution-3SUM on `N` integers of absolute value at most `u` (`Convolution3SUM`).  Arguments
  `N u`. -/
  convolution3SUM : (ℕ → ℝ → ℝ) → Prop
  /-- 3SUM on `n` integers of absolute value at most `u` (`ThreeSum`).  Arguments `n u`. -/
  threeSum : (ℕ → ℝ → ℝ) → Prop
  /-- The (min,+)-product of two `n × n` integer matrices with entries of absolute value at most `u`
  (`IsMinPlusProduct`). Arguments `n u`. -/
  minPlusProduct : (ℕ → ℝ → ℝ) → Prop
  /-- APSP on directed `n`-vertex graphs with integer weights of absolute value at most `u` and no
  negative cycles (`IsDistanceMatrix`, `NoNegativeCycle`).  Arguments `n u`. -/
  apsp : (ℕ → ℝ → ℝ) → Prop

/-! ## The bounds in `n`, `D` and the number `w` of positions or query pairs -/

/-- The bound of Theorem 5 and of the first case of Corollary 15: `n² log² D / D^{1/18}`. -/
noncomputable abbrev thinBound (n D : ℕ) : ℝ :=
  (n : ℝ) ^ 2 * Real.log D ^ 2 / (D : ℝ) ^ (1 / 18 : ℝ)

/-- The bound of the general case of Corollary 15: `(n² + w √D) log² D / D^{1/18}`. -/
noncomputable abbrev splitBound (n D w : ℕ) : ℝ :=
  ((n : ℝ) ^ 2 + (w : ℝ) * Real.sqrt D) * Real.log D ^ 2 / (D : ℝ) ^ (1 / 18 : ℝ)

/-- The bound of Corollaries 16 and 26: `w D^{0.437} + n² / D^{0.063}`. -/
noncomputable abbrev wantedBound (n D w : ℕ) : ℝ :=
  (w : ℝ) * (D : ℝ) ^ (0.437 : ℝ) + (n : ℝ) ^ 2 / (D : ℝ) ^ (0.063 : ℝ)

namespace Closure

/-- A larger bound on the running time is still a bound on the running time (for Exact Triangle). -/
def MonoExactTriangle (M : DetTimeModel) : Prop :=
  ∀ T T' : ℕ → ℝ → ℝ, (∀ (s : ℕ) (u : ℝ), 1 ≤ s → 1 ≤ u → T s u ≤ T' s u) →
    M.exactTriangle T → M.exactTriangle T'

/-- Two algorithms for Exact Triangle can be combined into one that looks at the number of vertices
and runs the first one below a fixed threshold `n₀` and the second one from the threshold on, at a
constant extra cost. -/
def ChooseBySize (M : DetTimeModel) : Prop :=
  ∀ n₀ : ℕ, ∃ C₀ : ℝ, ∀ T₁ T₂ : ℕ → ℝ → ℝ, M.exactTriangle T₁ → M.exactTriangle T₂ →
    M.exactTriangle fun n u => (if n < n₀ then T₁ n u else T₂ n u) + C₀

end Closure

namespace Claim

/-! ## Time sentences -/

/-- **Theorem 5**, the time sentence: "Let D ≥ 4 be a power of four and N ≥ D^18.  Given as
input matrices X ∈ ℤ^{N×D} and Y ∈ ℤ^{D×N}, whose entries are integers of absolute value at most
N^{O(1)}, as well as a set W of at most N²/√D positions of an N × N matrix, the entries (XY)[I,J],
(I,J) ∈ W, can be computed deterministically in time O(N² log² D/D^{1/18})."  `c` is the exponent
hidden in `N^{O(1)}`; the constant may depend on it. -/
def Theorem_5 (M : DetTimeModel) : Prop :=
  ∀ c : ℝ, ∃ (C : ℝ) (T : ℕ → ℕ → ℕ → ℝ → ℝ), M.thinProduct T ∧
    ∀ (N D w : ℕ) (u : ℝ), (∃ k : ℕ, D = 4 ^ k) → 4 ≤ D → D ^ 18 ≤ N →
      (w : ℝ) ≤ (N : ℝ) ^ 2 / Real.sqrt D →
      u ≤ (N : ℝ) ^ c → T N D w u ≤ C * thinBound N D

/-- Proof of Theorem 19: "smaller instances are solved by brute force".  Trying all `n³`
triples; the factor `1 + log u` allows for weights that do not fit into one machine word. -/
def BruteForce (M : DetTimeModel) : Prop :=
  ∃ C : ℝ, M.exactTriangle fun n u => C * ((n : ℝ) ^ 3 * (1 + logU u))

/-! ## Transfer claims that the paper proves or calls straightforward -/

/-- Proof of Corollary 15: "Apply Theorem 5 with N = n to the two biadjacency matrices".
Writing down the two matrices and copying the answers costs `O(nD + w + 1)`; their entries are 0
and 1. -/
def LopCountFromThinProduct (M : DetTimeModel) : Prop :=
  ∃ C₀ : ℝ, ∀ T : ℕ → ℕ → ℕ → ℝ → ℝ, M.thinProduct T →
    M.lopCount fun n D w => T n D w 1 + C₀ * ((n : ℝ) * (D : ℝ) + (w : ℝ) + 1)

/-- Proof of Corollary 15: the counts "are nonzero exactly for the query pairs that lie in
a triangle". -/
def LopDetectFromCount (M : DetTimeModel) : Prop :=
  ∃ C₀ : ℝ, ∀ T : ℕ → ℕ → ℕ → ℝ, M.lopCount T →
    M.lopDetect fun n D w => T n D w + C₀ * ((w : ℝ) + 1)

/-- **Corollary 15**: "splitting W into sets of at most n²/√D query pairs":
`⌈w / splitCap n D⌉` sets of at most `splitCap n D` query pairs.  The overhead allows for handing
the graph to every call. -/
def LopSplit (M : DetTimeModel) : Prop :=
  ∃ C₀ : ℝ, ∀ T : ℕ → ℕ → ℕ → ℝ, M.lopCount T →
    M.lopCount fun n D w =>
      (⌈(w : ℝ) / (splitCap n D : ℝ)⌉₊ : ℝ) *
          (T n D (splitCap n D) + C₀ * ((n : ℝ) * (D : ℝ) + 1)) +
        C₀ * ((w : ℝ) + 1)

/-- **Theorem 17**, as a transfer claim: "Let 16 ≤ D ≤ n, and let 1 ≤ g ≤ √D be an integer.
Exact Triangle on n vertices per part with weights of absolute value at most n^ν reduces
deterministically to at most 4ng instances of Lop-AE-SparseTri(n, D), each with at most n²/√D query
pairs, plus O(ν n³ log n/g + n^{ω+o(1)} D^{3/2} + n² D g) additional time", and the sentence after
the theorem: "The oracle returns at most n²/√D answers per instance, and the time to read them is
counted as part of the oracle calls, rather than as additional time."

`D` and `g` are given functions of `n`, as in Section 3.3; they are parameters of the claim, not
quantified inside it, because the algorithm has to compute them.  `MM n` stands for the number of
ring operations of the matrix multiplication algorithm used, the paper's `n^{ω+o(1)}`, "or O(n^{log₂
7}) with Strassen's algorithm".  The term `C n²/√D` next to `T` is the reading of the answers.
Where the hypotheses on `D n` and `g n` fail, nothing is claimed about the time.

`κ` is the paper's ν.  The constant `C` does not depend on it. -/
def Theorem_17 (M : DetTimeModel) (MM : ℕ → ℝ) (D g : ℕ → ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ → ℕ → ℕ → ℝ, M.lopDetect T →
    ∃ T' : ℕ → ℝ → ℝ, M.exactTriangle T' ∧
      ∀ (n : ℕ) (κ u : ℝ), 16 ≤ D n → D n ≤ n → 1 ≤ g n → (g n : ℝ) ≤ Real.sqrt (D n) → 1 ≤ κ →
        u ≤ (n : ℝ) ^ κ →
        T' n u ≤ 4 * (n : ℝ) * (g n : ℝ) *
            (T n (D n) (queryCap n (D n)) + C * ((n : ℝ) ^ 2 / Real.sqrt (D n))) +
          C * (termScans n (g n) κ + termPrime MM n (D n) + termBuild n (D n) (g n))

/-- For Theorem 21(b): if no closed walk has negative weight, then squaring the weight matrix
`⌈log₂ n⌉` times in the (min,+)-product yields the distance matrix, and all finite entries that
occur have absolute value at most `nU`, where `U` bounds the edge weights.  The constant `c` allows
for a finite stand-in for the entries `+∞` of the matrices, the term with `C₀` for writing a matrix,
and the `+ 1` for the work that remains when `n = 1`. -/
def ApspFromMinPlus (M : DetTimeModel) : Prop :=
  ∃ c C₀ : ℝ, 1 ≤ c ∧ ∀ T : ℕ → ℝ → ℝ, M.minPlusProduct T →
    M.apsp fun n u =>
      ((Nat.clog 2 n : ℝ) + 1) *
        (T n (c * ((n : ℝ) * u)) + C₀ * ((n : ℝ) ^ 2 * (1 + logU (c * ((n : ℝ) * u)))))

/-! ## Results cited from the literature, in the form needed for Theorem 21 -/

/-- CITED.  After the proof of [CH20, Theorem 5.1]: from n integers bounded by a power of n, a
deterministic reduction computes polylogarithmically many arrays of length Õ(n), whose entries are
again bounded by a power of n, in Õ(n^{3/2}) time; three of the integers sum to 0 exactly if one of
the arrays is a yes-instance of Convolution-3SUM.  `E` is the extra time, `Num` the number of
instances, `N` their size, `mag` the bound on their numbers. -/
def CH20_Theorem_5_1 (M : DetTimeModel) : Prop :=
  ∀ κ : ℝ, 0 ≤ κ → ∃ (E Num mag : ℕ → ℝ) (N : ℕ → ℕ) (c' κ' : ℝ),
    IsPowPolylog E (3 / 2) ∧ IsPowPolylog Num 0 ∧ IsPowPolylog (fun n => (N n : ℝ)) 1 ∧
    (∀ n : ℕ, 1 ≤ n → 1 ≤ N n ∧ 1 ≤ mag n ∧ mag n ≤ c' * (n : ℝ) ^ κ') ∧
    ∀ T : ℕ → ℝ → ℝ, M.convolution3SUM T →
      ∃ T' : ℕ → ℝ → ℝ, M.threeSum T' ∧
        ∀ n : ℕ, 1 ≤ n → T' n ((n : ℝ) ^ κ) ≤ E n + Num n * T (N n) (mag n)

/-- CITED.  After the proof of [VW13, Theorem 4.3]: whether an array of `N` integers is a
yes-instance of Convolution-3SUM is decided by asking `O(√N)` times whether there is a zero
triangle, each time in an instance with `O(√N)` vertices in each part whose weights are entries of
the array, up to sign, or a filler, so that all weights are at most a constant times the bound on
the entries.

NOTE.  The time `E` of this reduction is part of the claim, because the time of Theorem 21(a) needs
`E(N) = N^{3/2+o(1)}`. -/
def VW13_Theorem_4_3 (M : DetTimeModel) : Prop :=
  ∃ (c : ℝ) (E Num : ℕ → ℝ) (size : ℕ → ℕ), 1 ≤ c ∧
    IsPowLittleO E (3 / 2) ∧ IsBigOPow Num (1 / 2) ∧ IsBigOPow (fun N => (size N : ℝ)) (1 / 2) ∧
    (∀ N : ℕ, 1 ≤ N → 1 ≤ size N) ∧
    ∀ T : ℕ → ℝ → ℝ, M.exactTriangle T →
      M.convolution3SUM fun N u => E N * (1 + logU u) + Num N * T (size N) (c * u)

/-- CITED.  [VW13, Theorem 3.3]: whether an instance with weights in `[−U, U]` has a negative
triangle is decided by asking `O(log U)` times whether there is a zero triangle, each time after
changing the weights, edge by edge, to numbers of absolute value `O(U)`; so a time `T(s)` for Exact
Triangle gives the time `O(T(s) log U)`.  (The constant is taken at least 2 so that the new running
time again satisfies `GoodTime`.) -/
def VW13_Theorem_3_3 (M : DetTimeModel) : Prop :=
  ∃ c C : ℝ, 1 ≤ c ∧ 2 ≤ C ∧ ∀ T : ℕ → ℝ → ℝ, GoodTime T → M.exactTriangle T →
    M.negativeTriangle fun s U => C * (T s (c * U) * logU U)

/-- CITED.  [VW18, Theorem 4.2]: from a running time for Negative Triangle that, divided by the
number of vertices, is nondecreasing (`GoodTime`), one gets a running time for the (min,+)-product
of two n × n matrices with entries in [−U, U], namely O(n² log U) times the time of Negative
Triangle on n^{1/3} vertices per part with weights O(U). -/
def VW18_Theorem_4_2 (M : DetTimeModel) : Prop :=
  ∃ c C : ℝ, 1 ≤ c ∧ 0 ≤ C ∧ ∀ T' : ℕ → ℝ → ℝ, GoodTime T' → M.negativeTriangle T' →
    ∃ T'' : ℕ → ℝ → ℝ, M.minPlusProduct T'' ∧
      ∀ (n : ℕ) (U : ℝ), 1 ≤ n → 1 ≤ U →
        T'' n U ≤ C * ((n : ℝ) ^ 2 * T' (cbrtCeil n) (c * U) * logU U)

/-! ## Claims that are derived from the ones above -/

/-- **Corollary 26**, last sentence: "Hence, for every set W of positions of an N × N
matrix, the entries (XY)[I,J], (I,J) ∈ W, can be computed deterministically in O(|W| D^{0.437} +
N²/D^{0.063}) time".

NOTE.  The paper states no lower bound on `D`; `D ≥ 1` is assumed. -/
def Corollary_26_wanted (M : DetTimeModel) : Prop :=
  ∀ c : ℝ, ∃ (C : ℝ) (T : ℕ → ℕ → ℕ → ℝ → ℝ), M.thinProduct T ∧
    ∀ (N D w : ℕ) (u : ℝ), 1 ≤ D → D ^ 18 ≤ N → u ≤ (N : ℝ) ^ c →
      T N D w u ≤ C * wantedBound N D w

/-- **Corollary 15**, the first case: "Let D ≥ 4 be a power of four with n ≥ D^18, and
consider an instance of #Lop-AE-SparseTri(n,D) or of Lop-AE-SparseTri(n,D) with |W| query pairs.
If |W| ≤ n²/√D, then the instance can be solved deterministically in O(n² log² D/D^{1/18}) time."
`Tc` is the time for the counting problem, `Td` for the detection problem. -/
def Corollary_15_first (M : DetTimeModel) : Prop :=
  ∃ (C : ℝ) (Tc Td : ℕ → ℕ → ℕ → ℝ), 0 ≤ C ∧ M.lopCount Tc ∧ M.lopDetect Td ∧
    ∀ n D w : ℕ, (∃ k : ℕ, D = 4 ^ k) → 4 ≤ D → D ^ 18 ≤ n → (w : ℝ) ≤ (n : ℝ) ^ 2 / Real.sqrt D →
      Tc n D w ≤ C * thinBound n D ∧ Td n D w ≤ C * thinBound n D

/-- **Corollary 15**, the general case: "In general, splitting W into sets of at most n²/√D
query pairs solves it deterministically in time O((n² + |W|√D) log² D/D^{1/18})." -/
def Corollary_15_general (M : DetTimeModel) : Prop :=
  ∃ (C : ℝ) (Tc Td : ℕ → ℕ → ℕ → ℝ), 0 ≤ C ∧ M.lopCount Tc ∧ M.lopDetect Td ∧
    ∀ n D w : ℕ, (∃ k : ℕ, D = 4 ^ k) → 4 ≤ D → D ^ 18 ≤ n →
      Tc n D w ≤ C * splitBound n D w ∧ Td n D w ≤ C * splitBound n D w

/-- **Corollary 16**: "Let n ≥ D^18, and consider an instance of #Lop-AE-SparseTri(n,D) or
of Lop-AE-SparseTri(n,D) with |W| query pairs.  It can be solved deterministically in O(|W|
D^{0.437} + n²/D^{0.063}) time."

NOTE.  The paper states no lower bound on `D`; `D ≥ 1` is assumed, as in
`Claim.Corollary_26_wanted`. -/
def Corollary_16 (M : DetTimeModel) : Prop :=
  ∃ (C : ℝ) (Tc Td : ℕ → ℕ → ℕ → ℝ), 0 ≤ C ∧ M.lopCount Tc ∧ M.lopDetect Td ∧
    ∀ n D w : ℕ, 1 ≤ D → D ^ 18 ≤ n →
      Tc n D w ≤ C * wantedBound n D w ∧ Td n D w ≤ C * wantedBound n D w

/-- The bound that the deduction in the proof of **Theorem 19** yields from
`Claim.Theorem_17` and Corollary 15 or 16 when the dependence on `κ` is kept: one algorithm for
Exact Triangle that, for every `n ≥ 16^18` and every `κ ≥ 1`, takes time at most
`K κ n^{3−δ} (log n)^e` on weights of absolute value at most `n^κ`.  The paper has
`(δ, e) = (1/648, 2)` using Theorem 5 and `(δ, e) = (0.00175, 1)` using Corollary 26. -/
def Theorem_19_explicit (M : DetTimeModel) (δ : ℝ) (e : ℕ) : Prop :=
  ∃ (K : ℝ) (T : ℕ → ℝ → ℝ), M.exactTriangle T ∧
    ∀ (n : ℕ) (κ u : ℝ), 16 ^ 18 ≤ n → 1 ≤ κ → u ≤ (n : ℝ) ^ κ →
      T n u ≤ K * (κ * ((n : ℝ) ^ (3 - δ) * Real.log n ^ e))

/-- **Theorem 19**: "For every constant ν ≥ 1, Exact Triangle on n vertices per part with
integer weights of absolute value at most n^ν can be solved by a deterministic algorithm in
O(n^{3−1/648} log² n) time using Theorem 5 (via Corollary 15), and in O(n^{3−ε'} log n) ≤
O(n^{3−ε_T}) time using Corollary 26 (via Corollary 16)."  This is the first bound. -/
def Theorem_19_first (M : DetTimeModel) : Prop :=
  ∀ κ : ℝ, 1 ≤ κ → ∃ (C : ℝ) (T : ℕ → ℝ → ℝ), M.exactTriangle T ∧
    ∀ᶠ n : ℕ in Filter.atTop, T n ((n : ℝ) ^ κ) ≤ C * ((n : ℝ) ^ (3 - 1 / 648 : ℝ) * Real.log n ^ 2)

/-- **Theorem 19**, the second bound, with `ε' = 0.00175` and `ε_T = 0.0017`. -/
def Theorem_19_second (M : DetTimeModel) : Prop :=
  ∀ κ : ℝ, 1 ≤ κ → ∃ (C : ℝ) (T : ℕ → ℝ → ℝ), M.exactTriangle T ∧
    (∀ᶠ n : ℕ in Filter.atTop, T n ((n : ℝ) ^ κ) ≤ C * ((n : ℝ) ^ (3 - 0.00175 : ℝ) * Real.log n)) ∧
    UpperBigOPow (fun n => T n ((n : ℝ) ^ κ)) (3 - 0.0017)

/-- Exact Triangle is solved in time `K s^{3−δ} (log s + 1)^e (1 + log u)²` for ALL numbers `s ≥ 1`
of vertices per part and ALL bounds `u ≥ 1` on the weights.

NOTE.  This claim is not in the paper.  It is what our rendering of "Plug Theorem 19 into
Theorem 21" needs: Theorem 21(b) asks for a running time `T(s)`, with `T(s)/s` nondecreasing, at a
fixed bound on the weights and for all `s`, and Theorem 21(a) produces instances whose weights are
bounded in terms of `n`, not of their own size; Theorem 19 bounds the time only for weights at most
`s^κ` and for large `s`.  `exactTriangleUniform_of_explicit` derives it from
`Claim.Theorem_19_explicit`, brute force and the two closure properties; this works because the
bound in `Claim.Theorem_17` is polynomial in `κ` with a constant that does not depend on `κ`. -/
def ExactTriangleUniform (M : DetTimeModel) (δ : ℝ) (e : ℕ) : Prop :=
  ∃ K : ℝ, 1 ≤ K ∧ M.exactTriangle (uniformTime K δ e)

/-- **Theorem 21(a)**: "3SUM on n integers of absolute value at most n^ν reduces
deterministically, in n^{3/2+o(1)} time, to n^{1/2+o(1)} instances of Exact Triangle on n^{1/2+o(1)}
vertices per part with weights of absolute value n^{O(1)} [CH20, VW13]."  `E` is the time of the
reduction, `Num` the number of instances, `size` their number of vertices per part, `mag` the bound
on their weights. -/
def Theorem_21a (M : DetTimeModel) : Prop :=
  ∀ κ : ℝ, 0 ≤ κ → ∃ (E Num mag : ℕ → ℝ) (size : ℕ → ℕ) (c' κ' : ℝ),
    IsPowLittleO E (3 / 2) ∧ IsPowLittleO Num (1 / 2) ∧
    IsPowLittleO (fun n => (size n : ℝ)) (1 / 2) ∧
    (∀ n : ℕ, 1 ≤ n → 1 ≤ size n ∧ 1 ≤ mag n ∧ mag n ≤ c' * (n : ℝ) ^ κ') ∧
    ∀ T : ℕ → ℝ → ℝ, M.exactTriangle T →
      ∃ T' : ℕ → ℝ → ℝ, M.threeSum T' ∧
        ∀ n : ℕ, 1 ≤ n → T' n ((n : ℝ) ^ κ) ≤ E n + Num n * T (size n) (mag n)

/-- **Theorem 21(b)**, first half: "If a deterministic algorithm solves Exact
Triangle on s vertices per part with weights of absolute value at most cU, for a suitable constant
c, in time T(s) with T(s)/s nondecreasing, then the (min,+)-product of two n × n integer matrices
with entries of absolute value at most U can be computed deterministically in O(n² T(n^{1/3}) log²
U) time".  The paper's `T(s)` is `T s (c * U)`. -/
def Theorem_21b_minPlus (M : DetTimeModel) : Prop :=
  ∃ c C : ℝ, 1 ≤ c ∧ ∀ T : ℕ → ℝ → ℝ, GoodTime T → M.exactTriangle T →
    ∃ T' : ℕ → ℝ → ℝ, M.minPlusProduct T' ∧
      ∀ (n : ℕ) (U : ℝ), 1 ≤ n → 1 ≤ U →
        T' n U ≤ C * ((n : ℝ) ^ 2 * T (cbrtCeil n) (c * U) * logU U ^ 2)

/-- **Theorem 21(b)**, second half: "and APSP on directed n-vertex graphs with integer
weights of absolute value at most n^ν and no negative cycles in O(n² T(n^{1/3}) log³ n) time".

NOTE.  The printed hypothesis speaks of weights "at most cU" without saying what `U` is for APSP;
here it is `U = n^{κ+1}`, with `κ` for ν, which bounds the entries during the repeated squaring. -/
def Theorem_21b_apsp (M : DetTimeModel) : Prop :=
  ∀ κ : ℝ, 0 ≤ κ → ∃ c C : ℝ, 1 ≤ c ∧ ∀ T : ℕ → ℝ → ℝ, GoodTime T → M.exactTriangle T →
    ∃ T' : ℕ → ℝ → ℝ, M.apsp T' ∧
      ∀ n : ℕ, 2 ≤ n →
        T' n ((n : ℝ) ^ κ)
          ≤ C * ((n : ℝ) ^ 2 * T (cbrtCeil n) (c * (n : ℝ) ^ (κ + 1)) * Real.log n ^ 3)

/-! ## Bounds in `n` alone, along `u = n^κ` -/

/-- On numbers of absolute value at most `n^κ` the problem is solved deterministically in a time of
the class `Cls a`, for every constant `κ ≥ 0`.  Here `S` is the field of a `DetTimeModel` that
belongs to the problem, and `Cls` is `UpperBigOPow` for `O(n^a)`, `UpperPowPolylog` for
`O(n^a (log n)^{O(1)})` or `UpperPowLittleO` for `n^{a+o(1)}`. -/
def SolvedAlongPow (S : (ℕ → ℝ → ℝ) → Prop) (Cls : (ℕ → ℝ) → ℝ → Prop) (a : ℝ) : Prop :=
  ∀ κ : ℝ, 0 ≤ κ → ∃ T : ℕ → ℝ → ℝ, S T ∧ Cls (fun n => T n ((n : ℝ) ^ κ)) a

/-- Exact Triangle on `n` vertices per part with integer weights of absolute value at most `n^κ` is
solved deterministically in `O(n^a)` time, for every constant `κ ≥ 0`. -/
abbrev ExactTriangleIn (M : DetTimeModel) (a : ℝ) : Prop :=
  SolvedAlongPow M.exactTriangle UpperBigOPow a

/-- 3SUM on `n` integers of absolute value at most `n^κ` is solved deterministically in
`n^{a+o(1)}` time, for every constant `κ ≥ 0`. -/
abbrev ThreeSumInLittleO (M : DetTimeModel) (a : ℝ) : Prop :=
  SolvedAlongPow M.threeSum UpperPowLittleO a

/-- The (min,+)-product of two `n × n` integer matrices with entries of absolute value at most `n^κ`
is computed deterministically in `O(n^a (log n)^{O(1)})` time, for every constant `κ ≥ 0`. -/
abbrev MinPlusInPolylog (M : DetTimeModel) (a : ℝ) : Prop :=
  SolvedAlongPow M.minPlusProduct UpperPowPolylog a

/-- APSP on directed `n`-vertex graphs with integer weights of absolute value at most `n^κ` and no
negative cycles is solved deterministically in `O(n^a (log n)^{O(1)})` time, for every constant
`κ ≥ 0`. -/
abbrev ApspInPolylog (M : DetTimeModel) (a : ℝ) : Prop :=
  SolvedAlongPow M.apsp UpperPowPolylog a

end Claim

end ThreeSumApsp

end
end

section

/-!
# "Is solved in time T", read as a statement about programs of the light language

The light language (`Light.Stmt`, `Light.Program`) is a small language with assignments to numbered
locals, loads and stores, `if`, `while` and calls of numbered procedures; a compiler turns its
programs into programs of the word RAM.

The deductions between running-time claims are made for an arbitrary reading `M : DetTimeModel` of
the sentence "is solved by a deterministic algorithm in time T".  Here the sentence is read as: some
procedure of some program of the light language solves the task within that many steps, and its need
(`Light.Need`: the largest number that it forms, the cells that it uses, the depth of its calls) is
polynomially bounded.
-/

@[expose] public section

namespace Light

open ThreeSumApsp ThreeSumApsp.WordRam

/-- The reading of "is solved in time T" by programs of the light language. -/
noncomputable def lightModel : DetTimeModel where
  thinProduct := ThinSolvedIn
  lopCount := LopSolvedIn lopCountTask
  lopDetect := LopSolvedIn lopDetectTask
  exactTriangle := SolvedIn etTask
  negativeTriangle := SolvedIn ntTask
  convolution3SUM := SolvedIn c3Task
  threeSum := SolvedIn s3Task
  minPlusProduct := SolvedIn mpTask
  apsp := SolvedIn apTask

end Light

end
end

section

/-!
# Scanning a piece (the proof of Theorem 17)

"For every query pair that the oracle accepts, scan the piece C_k of its instance for a c with
S(a,b,c) = 0".  The procedure scan (`scanBody`) goes through an interval of vertices `c` for a fixed
pair `(a, b)` (`scan_spec`, `scan_meets`).
-/

@[expose] public section

open ThreeSumApsp

namespace Light.Sec3

open ThreeSumApsp.Spec

variable {lim : Limits} {P : Program} {d : ℕ}

/-- A truth value as a number: 1 for true, 0 for false. -/
def bit (b : Bool) : ℤ := if b then 1 else 0

theorem flag_eq_bit (b : Bool) : flag (b = true) = bit b := by
  cases b
  · simp [bit, flag_of_not]
  · simp [bit, flag_of]

/-! ## The three arrays of weights -/

/-- What `scan` assumes: the three arrays of `n²` weights of absolute value at most `U` lie in the
memory, an address fits in a word, and so does a sum of three weights. -/
structure Weights (lim : Limits) (μ : ℕ → ℤ) (ab bc ac n U : ℕ) (AB BC AC : List ℤ) : Prop where
  hw : (lim.space : ℤ) ≤ lim.word
  hU : 3 * (U : ℤ) + 1 ≤ lim.word
  arrAB : ArrayAt μ ab AB (n * n) U lim.space
  arrBC : ArrayAt μ bc BC (n * n) U lim.space
  arrAC : ArrayAt μ ac AC (n * n) U lim.space

/-! ## Scanning an interval of vertices -/

namespace Scan

/-- The locals of `scan`.  The arguments: the addresses of the three arrays, `n`, the pair `(a, b)`,
the first vertex `c0` and the number `len` of vertices of the interval.  Then the counter `c`, the
result so far, the weight `w(a,b)`, and the addresses of `w(b, c0)` and of `w(a, c0)`. -/
abbrev AdrAB : ℕ := 0
@[inherit_doc AdrAB] abbrev AdrBC : ℕ := 1
@[inherit_doc AdrAB] abbrev AdrAC : ℕ := 2
@[inherit_doc AdrAB] abbrev Size : ℕ := 3
@[inherit_doc AdrAB] abbrev VtxA : ℕ := 4
@[inherit_doc AdrAB] abbrev VtxB : ℕ := 5
@[inherit_doc AdrAB] abbrev First : ℕ := 6
@[inherit_doc AdrAB] abbrev Len : ℕ := 7
@[inherit_doc AdrAB] abbrev Cnt : ℕ := 8
@[inherit_doc AdrAB] abbrev Hit : ℕ := 9
@[inherit_doc AdrAB] abbrev Wab : ℕ := 10
@[inherit_doc AdrAB] abbrev RowB : ℕ := 11
@[inherit_doc AdrAB] abbrev RowA : ℕ := 12

end Scan

open Scan in
/-- One round of `scan`: if `w(a,b) + w(b, c0 + c) + w(a, c0 + c) = 0` then hit := 1; c := c + 1. -/
def scanRound : Stmt :=
  .ite (v Wab +' M (v RowB +' v Cnt) +' M (v RowA +' v Cnt) =' k 0) (.set Hit (k 1)) .skip ;;
  .set Cnt (v Cnt +' k 1)

open Scan in
/-- scan(ab, bc, ac, n, a, b, c0, len). -/
def scanBody : Stmt :=
  .set Hit (k 0) ;;
  .set Wab (M (v AdrAB +' v VtxA *' v Size +' v VtxB)) ;;
  .set RowB (v AdrBC +' v VtxB *' v Size +' v First) ;;
  .set RowA (v AdrAC +' v VtxA *' v Size +' v First) ;;
  .set Cnt (k 0) ;;
  .while (v Cnt <' v Len) scanRound ;;
  .set 0 (v Hit)

/-- The time of scan. -/
def tScan (len : ℕ) : ℕ := 24 * len + 35

/-- One more vertex in a scan. -/
theorem scanHit_succ (n : ℕ) (AB BC AC : List ℤ) (a b c0 c : ℕ) :
    scanHit n AB BC AC a b c0 (c + 1) = (scanHit n AB BC AC a b c0 c || decide
      (AB.getD (a * n + b) 0 + BC.getD (b * n + c0 + c) 0 + AC.getD (a * n + c0 + c) 0 = 0)) := by
  simp [scanHit, List.range_succ, List.any_append]

/-- One round of `scan`, for the weights `wbc` and `wac` that it reads. -/
theorem scanRound_runs {μ : ℕ → ℤ} {ab bc ac n a b c0 len c rowB rowA U : ℕ} {wab wbc wac : ℤ}
    {hit : Bool} (hw : (lim.space : ℤ) ≤ lim.word) (hU : 3 * (U : ℤ) + 1 ≤ lim.word)
    (hreadB : μ (rowB + c) = wbc) (hreadA : μ (rowA + c) = wac) (hB : rowB + c < lim.space)
    (hA : rowA + c < lim.space) (leAB : |wab| ≤ U) (leBC : |wbc| ≤ U) (leAC : |wac| ≤ U) :
    scanRound.Runs lim ⟨frame [ab, bc, ac, n, a, b, c0, len, c, bit hit, wab, rowB, rowA], μ⟩
      (· = ⟨frame [ab, bc, ac, n, a, b, c0, len, (c + 1 : ℕ),
        bit (hit || decide (wab + wbc + wac = 0)), wab, rowB, rowA], μ⟩) := by
  rw [abs_le] at leAB leBC leAC
  by_cases hz : wab + wbc + wac = 0 <;>
    exact ⟨by
      simp [scanRound, Limits.Addr, abs_le, update_frame_setLocal, hreadB, hreadA, hz]; omega,
      by simp [scanRound, update_frame_setLocal, hreadB, hreadA, hz, bit]⟩

/-- **scan** returns 1 if some `c` in the interval has `S(a,b,c) = 0`, and 0 if not; it changes no
cell. -/
theorem scan_spec {μ : ℕ → ℤ} {ab bc ac n a b c0 len U : ℕ} {AB BC AC : List ℤ}
    (C : Weights lim μ ab bc ac n U AB BC AC) (ha : a < n) (hb : b < n) (hc : c0 + len ≤ n) :
    Ends lim P d scanBody ⟨frame [ab, bc, ac, n, a, b, c0, len], μ⟩ (tScan len) fun σ' =>
      σ'.loc 0 = flag (scanHit n AB BC AC a b c0 len = true) ∧ σ'.mem = μ := by
  light_facts C C.arrAB C.arrBC C.arrAC
  have iab : a * n + b < n * n := Nat.mul_add_lt_mul ha hb
  have ibc : b * n + (c0 + len) ≤ n * n := Nat.mul_add_le_mul hb hc
  have iac : a * n + (c0 + len) ≤ n * n := Nat.mul_add_le_mul ha hc
  -- The weight `w(a,b)` and the addresses of `w(b,c0)` and `w(a,c0)`.
  obtain ⟨wab, hwab⟩ : ∃ z, z = AB.getD (a * n + b) 0 := ⟨_, rfl⟩
  obtain ⟨rowB, hrowB⟩ : ∃ r, r = bc + b * n + c0 := ⟨_, rfl⟩
  obtain ⟨rowA, hrowA⟩ : ∃ r, r = ac + a * n + c0 := ⟨_, rfl⟩
  have hreadAB : μ (ab + (a * n + b)) = wab := (C.arrAB.read iab).trans hwab.symm
  have haddrAB : ((ab : ℤ) + (a : ℤ) * (n : ℤ) + (b : ℤ)).toNat = ab + (a * n + b) := by
    rw [show (ab : ℤ) + (a : ℤ) * (n : ℤ) + (b : ℤ) = ((ab + (a * n + b) : ℕ) : ℤ) by
      push_cast; ring, Int.toNat_natCast]
  have leAB : |wab| ≤ U := hwab ▸ AbsLe.abs_getD_le (Int.natCast_nonneg U) C.arrAB.bound _
  unfold scanBody tScan
  -- hit := 0; wab := ab[a n + b]; rowB := bc + b n + c0; rowA := ac + a n + c0; c := 0
  light_set (0 : ℕ)
  light_set wab using haddrAB, hreadAB
  light_set rowB
  light_set rowA
  light_set (0 : ℕ)
  -- while c < len
  refine Ends.next _ (Ends.whileBlock (fun c σ => σ = ⟨frame [ab, bc, ac, n, a, b, c0, len, c,
    bit (scanHit n AB BC AC a b c0 c), wab, rowB, rowA], μ⟩) len ?start ?round ?done le_rfl)
    (by simp [scanRound]; omega)
  case start => simp [scanHit, bit]
  case round =>
    rintro c _ hcl rfl
    have hreadBC : μ (rowB + c) = BC.getD (b * n + c0 + c) 0 := by
      rw [← C.arrBC.read (by omega), hrowB, Nat.add_assoc bc, Nat.add_assoc bc]
    have hreadAC : μ (rowA + c) = AC.getD (a * n + c0 + c) 0 := by
      rw [← C.arrAC.read (by omega), hrowA, Nat.add_assoc ac, Nat.add_assoc ac]
    refine ⟨by light_side, by light_side, ?_⟩
    rw [scanHit_succ, ← hwab]
    exact scanRound_runs C.hw C.hU hreadBC hreadAC (by omega) (by omega) leAB
      (AbsLe.abs_getD_le (Int.natCast_nonneg U) C.arrBC.bound _)
      (AbsLe.abs_getD_le (Int.natCast_nonneg U) C.arrAC.bound _)
  case done =>
    rintro _ rfl
    -- return hit
    exact ⟨by light_side, by light_side, Ends.setTo (bit (scanHit n AB BC AC a b c0 len))
      ⟨(flag_eq_bit _).symm, rfl⟩ (hT := by simp [scanRound]; omega)⟩

/-- The specification of `scan`, for its callers. -/
theorem scan_meets {p : ℕ} {μ : ℕ → ℤ} {ab bc ac n a b c0 len U : ℕ} {AB BC AC : List ℤ}
    (hP : P[p]? = some scanBody) (C : Weights lim μ ab bc ac n U AB BC AC) (ha : a < n) (hb : b < n)
    (hc : c0 + len ≤ n) :
    Meets lim P p d [ab, bc, ac, n, a, b, c0, len] μ (tScan len) fun r μ' =>
      r = flag (scanHit n AB BC AC a b c0 len = true) ∧ μ' = μ :=
  Meets.of_body hP (scan_spec C ha hb hc)

end Light.Sec3

end
end

section

/-!
# Brute force (the proof of Theorem 19)

In the proof of Theorem 19, "smaller instances are solved by brute force": the procedure brute
(`bruteBody`) scans all of `C` for every pair `(a, b)` (`brute_spec`, `brute_meets`).  It takes at
most `100 n³ + 100` steps (`brute_solves`).
-/

@[expose] public section

open ThreeSumApsp

namespace Light.Sec3

open ThreeSumApsp.Spec

variable {lim : Limits} {P : Program} {d : ℕ}

/-- Brute force finds a zero triangle if and only if there is one. -/
theorem hasZero_iff (n : ℕ) (AB BC AC : List ℤ) :
    hasZero n AB BC AC = true ↔ (triOf n AB BC AC).HasZeroTriangle := by
  unfold hasZero TriangleInstance.HasZeroTriangle TriangleInstance.IsZeroTriangle TriangleInstance.S
  simp only [List.any_eq_true, List.mem_range, scanHit, decide_eq_true_eq]
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, h⟩
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, by simpa [triOf] using h⟩
  · rintro ⟨a, b, c, h⟩
    exact ⟨a, a.2, b, b.2, c, c.2, by simpa [triOf] using h⟩

/-- Some `b` below `b'` gives a zero triangle with `a`. -/
def bruteRow (n : ℕ) (AB BC AC : List ℤ) (a b' : ℕ) : Bool :=
  (List.range b').any fun b => scanHit n AB BC AC a b 0 n

/-- Some `a` below `a'` is in a zero triangle. -/
def bruteAll (n : ℕ) (AB BC AC : List ℤ) (a' : ℕ) : Bool :=
  (List.range a').any fun a => bruteRow n AB BC AC a n

theorem bruteRow_succ (n : ℕ) (AB BC AC : List ℤ) (a b : ℕ) :
    bruteRow n AB BC AC a (b + 1) = (bruteRow n AB BC AC a b || scanHit n AB BC AC a b 0 n) := by
  simp [bruteRow, List.range_succ, List.any_append]

theorem bruteAll_succ (n : ℕ) (AB BC AC : List ℤ) (a : ℕ) :
    bruteAll n AB BC AC (a + 1) = (bruteAll n AB BC AC a || bruteRow n AB BC AC a n) := by
  simp [bruteAll, List.range_succ, List.any_append]

namespace Brute

/-- The locals of `brute`.  The arguments: `n`, `U`, the addresses of the three arrays, and the free
pointer.  Then the vertices `a` and `b`, the result so far, and the result of a scan. -/
abbrev Size : ℕ := 0
@[inherit_doc Size] abbrev Bound : ℕ := 1
@[inherit_doc Size] abbrev AdrAB : ℕ := 2
@[inherit_doc Size] abbrev AdrBC : ℕ := 3
@[inherit_doc Size] abbrev AdrAC : ℕ := 4
@[inherit_doc Size] abbrev Free : ℕ := 5
@[inherit_doc Size] abbrev VtxA : ℕ := 6
@[inherit_doc Size] abbrev VtxB : ℕ := 7
@[inherit_doc Size] abbrev Hit : ℕ := 8
@[inherit_doc Size] abbrev Res : ℕ := 9

end Brute

open Brute in
/-- One pair `(a, b)`: res := scan(ab, bc, ac, n, a, b, 0, n); if res = 1 then hit := 1. -/
def brutePair (pScan : ℕ) : Stmt :=
  .call pScan [v AdrAB, v AdrBC, v AdrAC, v Size, v VtxA, v VtxB, k 0, v Size] Res ;;
  .ite (v Res =' k 1) (.set Hit (k 1)) .skip

open Brute in
/-- The inner loop of brute: all `b` for one `a`. -/
def bruteInner (pScan : ℕ) : Stmt := Stmt.for VtxB (v Size) (brutePair pScan)

open Brute in
/-- brute(n, U, ab, bc, ac, fr); the parameter is the procedure number of `scan`. -/
def bruteBody (pScan : ℕ) : Stmt :=
  .set Hit (k 0) ;; Stmt.for VtxA (v Size) (bruteInner pScan) ;; .set 0 (v Hit)

/-- The time of brute. -/
def tBrute (n : ℕ) : ℕ := 100 * n ^ 3 + 100

/-- What brute needs: sums of three weights, no cells, one call. -/
def bruteNeed (_n U : ℕ) : Need := ⟨3 * U + 1, 0, 1⟩

/-- An instance of Exact Triangle gives `scan` what it assumes. -/
theorem _root_.Light.TriInst.Pre.weights {x : TriInst} {μ : ℕ → ℤ} {fr : ℕ} (hpre : x.Pre μ fr)
    (hok : (bruteNeed x.n x.U).Ok lim fr d) :
    Weights lim μ x.ab x.bc x.ac x.n x.U x.AB x.BC x.AC where
  hw := hok.space
  hU := by exact_mod_cast hok.word
  arrAB := ⟨hpre.lenAB, hpre.segAB, hpre.leAB, hpre.belowAB.trans hok.cells⟩
  arrBC := ⟨hpre.lenBC, hpre.segBC, hpre.leBC, hpre.belowBC.trans hok.cells⟩
  arrAC := ⟨hpre.lenAC, hpre.segAC, hpre.leAC, hpre.belowAC.trans hok.cells⟩

section

variable {pScan : ℕ} {μ : ℕ → ℤ} {ab bc ac n a U fr : ℕ} {AB BC AC : List ℤ}

/-- One pair: the result so far takes the scan for `(a, b)` in. -/
theorem brutePair_spec {b : ℕ} {hit : Bool} {r : ℤ} (hP : P[pScan]? = some scanBody)
    (C : Weights lim μ ab bc ac n U AB BC AC) (hd : d < lim.depth) (ha : a < n) (hb : b < n) :
    Ends lim P d (brutePair pScan) ⟨frame [n, U, ab, bc, ac, fr, a, b, bit hit, r], μ⟩
      (tScan n + 16) fun σ' => ∃ r', σ' = ⟨frame [n, U, ab, bc, ac, fr, a, b,
        bit (hit || scanHit n AB BC AC a b 0 n), r'], μ⟩ := by
  light_facts C C.arrAB C.arrBC C.arrAC
  -- res := scan(ab, bc, ac, n, a, b, 0, n)
  light_call (scan_meets hP C ha hb (c0 := 0) (Nat.zero_add n).le) with _ _ ⟨rfl, rfl⟩
  rw [flag_eq_bit]
  -- if res = 1 then hit := 1
  cases hscan : scanHit n AB BC AC a b 0 n
  · exact Ends.iteLast (fun h => absurd h (by simp [bit])) fun _ => Ends.skip ⟨bit false, by simp⟩
  · exact Ends.iteLast (fun _ => Ends.setTo 1 ⟨bit true, by simp [bit]⟩)
      fun h => absurd h (by simp [bit])

/-- The inner loop: all `b` for one `a`. -/
theorem bruteInner_spec {b₀ r₀ : ℤ} (hP : P[pScan]? = some scanBody)
    (C : Weights lim μ ab bc ac n U AB BC AC) (hd : d < lim.depth) (hn : n ≤ lim.space)
    (ha : a < n) :
    Ends lim P d (bruteInner pScan)
      ⟨frame [n, U, ab, bc, ac, fr, a, b₀, bit (bruteAll n AB BC AC a), r₀], μ⟩
      (n * (24 * n + 59) + 6) fun σ' => ∃ r, σ' = ⟨frame [n, U, ab, bc, ac, fr, a, n,
        bit (bruteAll n AB BC AC (a + 1)), r], μ⟩ := by
  have hw := C.hw
  -- for b < n
  refine Ends.for (fun b σ => ∃ r, σ = ⟨frame [n, U, ab, bc, ac, fr, a, b,
    bit (bruteAll n AB BC AC a || bruteRow n AB BC AC a b), r], μ⟩) n (tScan n + 16)
    ?start ?round ?done ?bound (hT := by simp [tScan]; ring_nf; omega)
  case start => exact ⟨r₀, by simp [update_frame_setLocal, bruteRow]⟩
  case bound =>
    rintro b _ - - ⟨r, rfl⟩
    simp
  case round =>
    rintro b _ hb - ⟨r, rfl⟩
    refine (brutePair_spec hP C hd ha hb).mono le_rfl ?_
    rintro _ ⟨r', rfl⟩
    exact ⟨by simp, r', by simp [update_frame_setLocal, bruteRow_succ, Bool.or_assoc]⟩
  case done =>
    rintro _ - ⟨r, rfl⟩
    exact ⟨r, by rw [bruteAll_succ]⟩

end

/-- The steps of the two loops of brute are within its time. -/
theorem tBrute_ge (n : ℕ) : n * (1 + (n * (24 * n + 59) + 6) + 7) + 10 ≤ tBrute n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [tBrute]
  · have hsq : n ^ 2 ≤ n ^ 3 := Nat.pow_le_pow_right hn (by omega)
    have hlin : n ≤ n ^ 3 := Nat.le_self_pow (by omega) n
    rw [show n * (1 + (n * (24 * n + 59) + 6) + 7) = 24 * n ^ 3 + 59 * n ^ 2 + 14 * n by ring,
      tBrute]
    omega

/-- **The brute force.**  In any program that holds `scanBody` as its procedure number `pScan`,
`bruteBody pScan` ends within `tBrute n` steps, decides whether the instance has a zero triangle,
and changes no cell. -/
theorem brute_spec {pScan : ℕ} (hP : P[pScan]? = some scanBody) (x : TriInst) (μ : ℕ → ℤ) (fr : ℕ)
    (hpre : x.Pre μ fr) (hok : (bruteNeed x.n x.U).Ok lim fr d) :
    Ends lim P d (bruteBody pScan) ⟨frame [x.n, x.U, x.ab, x.bc, x.ac, fr], μ⟩ (tBrute x.n)
      fun σ' => σ'.loc 0 = flag (triOf x.n x.AB x.BC x.AC).HasZeroTriangle ∧ σ'.mem = μ := by
  have C := hpre.weights hok
  have hw := C.hw
  have hd : d < lim.depth := hok.depth
  have hn : x.n ≤ lim.space :=
    (Nat.le_mul_of_pos_left _ hpre.n_pos).trans ((Nat.le_add_left _ _).trans C.arrAB.below)
  have htime := tBrute_ge x.n
  -- hit := 0
  light_set (0 : ℕ)
  -- for a < n
  refine Ends.next _ (Ends.for (fun a σ => ∃ b r, σ = ⟨frame [x.n, x.U, x.ab, x.bc, x.ac, fr, a, b,
    bit (bruteAll x.n x.AB x.BC x.AC a), r], μ⟩) x.n (x.n * (24 * x.n + 59) + 6)
    ?start ?round ?done ?bound (hT := le_rfl)) (by simp; omega)
  case start =>
    exact ⟨0, 0, by simpa [update_frame_setLocal, bruteAll, bit] using
      (frame_append_zeros [(x.n : ℤ), x.U, x.ab, x.bc, x.ac, fr, 0, 0, 0] 1).symm⟩
  case bound =>
    rintro a _ - - ⟨b, r, rfl⟩
    simp
  case round =>
    rintro a _ ha - ⟨b, r, rfl⟩
    refine (bruteInner_spec hP C hd hn ha).mono le_rfl ?_
    rintro _ ⟨r', rfl⟩
    exact ⟨by simp, x.n, r', by simp [update_frame_setLocal]⟩
  case done =>
    rintro _ - ⟨b, r, rfl⟩
    -- return hit
    refine Ends.setTo (bit (hasZero x.n x.AB x.BC x.AC)) ⟨?_, rfl⟩
      (by simp [bruteAll, hasZero, bruteRow]) (by simp; omega)
    exact (flag_eq_bit _).symm.trans (flag_congr (hasZero_iff x.n x.AB x.BC x.AC))

/-- The specification of `brute`, for its callers. -/
theorem brute_meets {p pScan : ℕ} (hB : P[p]? = some (bruteBody pScan))
    (hP : P[pScan]? = some scanBody) (x : TriInst) (μ : ℕ → ℤ) (fr : ℕ) (hpre : x.Pre μ fr)
    (hok : (bruteNeed x.n x.U).Ok lim fr d) :
    Meets lim P p d [x.n, x.U, x.ab, x.bc, x.ac, fr] μ (tBrute x.n) fun r μ' =>
      r = flag (triOf x.n x.AB x.BC x.AC).HasZeroTriangle ∧ μ' = μ :=
  Meets.of_body hB (brute_spec hP x μ fr hpre hok)

/-- **brute** solves Exact Triangle. -/
theorem brute_solves : Solves etTask [bruteBody 1, scanBody] 0 (fun n _ => tBrute n) bruteNeed :=
  ⟨bruteBody 1, rfl, fun _ _ _ x μ fr hpre hok =>
    (brute_spec rfl x μ fr hpre hok).mono le_rfl fun _ h => ⟨h.1, fun y _ => by rw [h.2]⟩⟩

end Light.Sec3

end
end

section

/-!
# All-edges Exact Triangle as a task

All-edges Exact Triangle: for every pair `(a, b)`, whether some `c` has
`w(a,b) + w(b,c) + w(a,c) = 0`.  The answers are `n²` flags, cell `a n + b` for the pair `(a, b)`.

`aeModel` is the reading of "solved in time T" of `lightModel` with Exact Triangle replaced by its
all-edges form, so that the deductions of the paper between running times (Theorems 17 and 19)
apply to it unchanged.

The brute force (`aeBruteBody`) scans all of `C` for every pair.
-/

@[expose] public section

open ThreeSumApsp

namespace Light.Sec3

open ThreeSumApsp.Spec

/-! ## The task -/

/-- Three `n × n` matrices of weights, and the place for `n²` flags. -/
structure AEInst : Type extends TriInst where
  out : ℕ

/-- The matrices and the place for the flags lie below the free pointer; the flags do not meet the
matrices. -/
structure AEInst.Pre (x : AEInst) (μ : ℕ → ℤ) (fr : ℕ) : Prop
    extends TriInst.Pre x.toTriInst μ fr where
  belowOut : x.out + x.n * x.n ≤ fr
  apartAB : Apart x.ab (x.n * x.n) x.out (x.n * x.n)
  apartBC : Apart x.bc (x.n * x.n) x.out (x.n * x.n)
  apartAC : Apart x.ac (x.n * x.n) x.out (x.n * x.n)

/-- The flags: cell `q = a n + b` holds 1 if some `c < n` has `w(a,b) + w(b,c) + w(a,c) = 0`, and 0
if not. -/
noncomputable def aeFlags (n : ℕ) (AB BC AC : List ℤ) : List ℤ :=
  (List.range (n * n)).map fun q =>
    flag (∃ c < n, AB.getD q 0 + BC.getD (q % n * n + c) 0 + AC.getD (q / n * n + c) 0 = 0)

/-- **All-edges Exact Triangle**: ae(n, U, ab, bc, ac, out, fr) writes the `n²` flags to out. -/
noncomputable def aeTask : Task where
  Inst := AEInst
  size x := x.n
  bound x := x.U
  args x := [x.n, x.U, x.ab, x.bc, x.ac, x.out]
  Pre := AEInst.Pre
  Post x μ fr _ μ' := Seg μ' x.out (aeFlags x.n x.AB x.BC x.AC) ∧
    KeptBut μ μ' fr x.out (x.n * x.n)

end Light.Sec3

namespace Light

/-- The reading of `lightModel`, with all-edges Exact Triangle in the place of Exact Triangle. -/
noncomputable def aeModel : DetTimeModel :=
  { lightModel with exactTriangle := SolvedIn Sec3.aeTask }

end Light

namespace Light.Sec3

open ThreeSumApsp.Spec

variable {lim : Limits} {P : Program} {d : ℕ}

/-! ## The flags as scans -/

/-- The flag of the place `q`, as a scan of all of `C`. -/
def aeHit (n : ℕ) (AB BC AC : List ℤ) (q : ℕ) : Bool := scanHit n AB BC AC (q / n) (q % n) 0 n

theorem aeHit_iff {n : ℕ} {AB BC AC : List ℤ} {q : ℕ} (hq : q < n * n) :
    aeHit n AB BC AC q = true ↔
      ∃ c < n, AB.getD q 0 + BC.getD (q % n * n + c) 0 + AC.getD (q / n * n + c) 0 = 0 := by
  have hq' : q / n * n + q % n = q := Nat.div_add_mod' q n
  simp [aeHit, scanHit, hq']

/-- The flags, from the scans. -/
theorem getElem_aeFlags {n : ℕ} {AB BC AC : List ℤ} {q : ℕ} (hq : q < (aeFlags n AB BC AC).length) :
    (aeFlags n AB BC AC)[q] = bit (aeHit n AB BC AC q) := by
  have hq' : q < n * n := by simpa [aeFlags] using hq
  rw [← flag_eq_bit]
  simp only [aeFlags, List.getElem_map, List.getElem_range]
  exact flag_congr (aeHit_iff hq').symm

theorem length_aeFlags (n : ℕ) (AB BC AC : List ℤ) : (aeFlags n AB BC AC).length = n * n := by
  simp [aeFlags]

/-! ## The brute force -/

namespace AEBrute

/-- The locals of `aeBrute`.  The arguments: `n`, `U`, the addresses of the three arrays and of the
flags, and the free pointer.  Then the vertices `a` and `b`, and the result of a scan. -/
abbrev Size : ℕ := 0
@[inherit_doc Size] abbrev Bound : ℕ := 1
@[inherit_doc Size] abbrev AdrAB : ℕ := 2
@[inherit_doc Size] abbrev AdrBC : ℕ := 3
@[inherit_doc Size] abbrev AdrAC : ℕ := 4
@[inherit_doc Size] abbrev Out : ℕ := 5
@[inherit_doc Size] abbrev Free : ℕ := 6
@[inherit_doc Size] abbrev VtxA : ℕ := 7
@[inherit_doc Size] abbrev VtxB : ℕ := 8
@[inherit_doc Size] abbrev Res : ℕ := 9

end AEBrute

open AEBrute in
/-- One pair `(a, b)`: out[a n + b] := scan(ab, bc, ac, n, a, b, 0, n). -/
def aeBrutePair (pScan : ℕ) : Stmt :=
  .call pScan [v AdrAB, v AdrBC, v AdrAC, v Size, v VtxA, v VtxB, k 0, v Size] Res ;;
  .store ((v Out +' (v VtxA *' v Size)) +' v VtxB) (v Res)

open AEBrute in
/-- The inner loop: all `b` for one `a`. -/
def aeBruteInner (pScan : ℕ) : Stmt := Stmt.for VtxB (v Size) (aeBrutePair pScan)

open AEBrute in
/-- aeBrute(n, U, ab, bc, ac, out, fr); the parameter is the procedure number of `scan`. -/
def aeBruteBody (pScan : ℕ) : Stmt :=
  Stmt.for VtxA (v Size) (aeBruteInner pScan) ;; .set 0 (k 0)

/-- The time of aeBrute. -/
def tAEBrute (n : ℕ) : ℕ := 200 * n ^ 3 + 200

/-- What aeBrute needs: sums of three weights and the places of the flags, no cells, one call. -/
def aeBruteNeed (_n U : ℕ) : Need := ⟨3 * U + 1, 0, 1⟩

/-- The flags of the first `j` places, written. -/
abbrev aeWrote (μ : ℕ → ℤ) (out n : ℕ) (AB BC AC : List ℤ) (j : ℕ) : ℕ → ℤ :=
  wrote μ out (fun q => bit (aeHit n AB BC AC q)) j

/-- The weights are where the scans read them, while flags are written. -/
theorem AEInst.Pre.weights {x : AEInst} {μ : ℕ → ℤ} {fr : ℕ} (hpre : x.Pre μ fr)
    (hok : (aeBruteNeed x.n x.U).Ok lim fr d) {j : ℕ} (hj : j ≤ x.n * x.n) :
    Weights lim (aeWrote μ x.out x.n x.AB x.BC x.AC j) x.ab x.bc x.ac x.n x.U x.AB x.BC x.AC := by
  have hAB := hpre.apartAB
  have hBC := hpre.apartBC
  have hAC := hpre.apartAC
  have lAB := hpre.lenAB
  have lBC := hpre.lenBC
  have lAC := hpre.lenAC
  have sAB : Seg (aeWrote μ x.out x.n x.AB x.BC x.AC j) x.ab x.AB := fun i hi => by
    unfold aeWrote; rw [wrote_rest (by omega)]; exact hpre.segAB i hi
  have sBC : Seg (aeWrote μ x.out x.n x.AB x.BC x.AC j) x.bc x.BC := fun i hi => by
    unfold aeWrote; rw [wrote_rest (by omega)]; exact hpre.segBC i hi
  have sAC : Seg (aeWrote μ x.out x.n x.AB x.BC x.AC j) x.ac x.AC := fun i hi => by
    unfold aeWrote; rw [wrote_rest (by omega)]; exact hpre.segAC i hi
  exact
    { hw := hok.space
      hU := by exact_mod_cast hok.word
      arrAB := ⟨hpre.lenAB, sAB, hpre.leAB, hpre.belowAB.trans hok.cells⟩
      arrBC := ⟨hpre.lenBC, sBC, hpre.leBC, hpre.belowBC.trans hok.cells⟩
      arrAC := ⟨hpre.lenAC, sAC, hpre.leAC, hpre.belowAC.trans hok.cells⟩ }

section

variable {pScan : ℕ} {x : AEInst} {μ : ℕ → ℤ} {fr : ℕ}

/-- One pair: its flag is written. -/
theorem aeBrutePair_spec (hP : P[pScan]? = some scanBody) (hpre : x.Pre μ fr)
    (hok : (aeBruteNeed x.n x.U).Ok lim fr d) {a b : ℕ} (ha : a < x.n) (hb : b < x.n) (r : ℤ) :
    Ends lim P d (aeBrutePair pScan)
      ⟨frame [x.n, x.U, x.ab, x.bc, x.ac, x.out, fr, a, b, r],
        aeWrote μ x.out x.n x.AB x.BC x.AC (a * x.n + b)⟩
      (tScan x.n + 30) fun σ' => ∃ r', σ' = ⟨frame [x.n, x.U, x.ab, x.bc, x.ac, x.out, fr, a, b, r'],
        aeWrote μ x.out x.n x.AB x.BC x.AC (a * x.n + b + 1)⟩ := by
  have hab : a * x.n + b < x.n * x.n := by nlinarith
  have C := hpre.weights hok hab.le
  light_facts C C.arrAB C.arrBC C.arrAC
  have hbo := hpre.belowOut
  have hcells := hok.cells
  have hd : d < lim.depth := hok.depth
  have han : a * x.n ≤ x.n * x.n := by nlinarith
  unfold aeBrutePair
  -- res := scan(ab, bc, ac, n, a, b, 0, n)
  light_call (scan_meets hP C ha hb (c0 := 0) (Nat.zero_add x.n).le) with _ _ ⟨rfl, rfl⟩
  have hval : flag (scanHit x.n x.AB x.BC x.AC a b 0 x.n = true) =
      bit (aeHit x.n x.AB x.BC x.AC (a * x.n + b)) := by
    have hdiv : (a * x.n + b) / x.n = a := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hb, Nat.zero_add]
    have hmod : (a * x.n + b) % x.n = b := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
    rw [flag_eq_bit, aeHit, hdiv, hmod]
  rw [hval]
  -- out[a n + b] := res
  refine Ends.storeTo (x.out + (a * x.n + b)) (bit (aeHit x.n x.AB x.BC x.AC (a * x.n + b)))
    ⟨bit (aeHit x.n x.AB x.BC x.AC (a * x.n + b)), ?_⟩ (by light_side) (by light_time)
  have hw := wrote_succ (μ := μ) (dst := x.out) (f := fun q => bit (aeHit x.n x.AB x.BC x.AC q))
    (j := a * x.n + b)
  simp only [aeWrote] at hw ⊢
  rw [hw]
  simp [setLocal]


/-- The inner loop: the flags of all pairs `(a, b)` for one `a`. -/
theorem aeBruteInner_spec (hP : P[pScan]? = some scanBody) (hpre : x.Pre μ fr)
    (hok : (aeBruteNeed x.n x.U).Ok lim fr d) {a : ℕ} (ha : a < x.n) (b₀ r₀ : ℤ) :
    Ends lim P d (aeBruteInner pScan)
      ⟨frame [x.n, x.U, x.ab, x.bc, x.ac, x.out, fr, a, b₀, r₀],
        aeWrote μ x.out x.n x.AB x.BC x.AC (a * x.n)⟩
      (x.n * (24 * x.n + 110) + 10) fun σ' => ∃ r, σ' =
        ⟨frame [x.n, x.U, x.ab, x.bc, x.ac, x.out, fr, a, x.n, r],
          aeWrote μ x.out x.n x.AB x.BC x.AC ((a + 1) * x.n)⟩ := by
  have hw := hok.space
  have hbo := hpre.belowOut
  have hcells := hok.cells
  have hn1 := hpre.n_pos
  have hnn : x.n ≤ x.n * x.n := Nat.le_mul_of_pos_left _ hn1
  refine Ends.for (fun b σ => ∃ r, σ = ⟨frame [x.n, x.U, x.ab, x.bc, x.ac, x.out, fr, a, b, r],
    aeWrote μ x.out x.n x.AB x.BC x.AC (a * x.n + b)⟩) x.n (tScan x.n + 30)
    ?start ?round ?done ?bound (hT := by simp [tScan]; ring_nf; omega)
  case start => exact ⟨r₀, by simp [update_frame_setLocal]⟩
  case bound =>
    rintro b _ - - ⟨r, rfl⟩
    simp
  case round =>
    rintro b _ hb - ⟨r, rfl⟩
    refine (aeBrutePair_spec hP hpre hok ha hb r).mono le_rfl ?_
    rintro _ ⟨r', rfl⟩
    exact ⟨by simp, r', by simp [update_frame_setLocal, Nat.add_assoc]⟩
  case done =>
    rintro _ - ⟨r, rfl⟩
    exact ⟨r, by rw [Nat.succ_mul]⟩

/-- The steps of the two loops of aeBrute are within its time. -/
theorem tAEBrute_ge (n : ℕ) : n * (1 + (n * (24 * n + 110) + 10) + 7) + 1 + 5 + 10 ≤ tAEBrute n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [tAEBrute]
  · have hsq : n ^ 2 ≤ n ^ 3 := Nat.pow_le_pow_right hn (by omega)
    have hlin : n ≤ n ^ 3 := Nat.le_self_pow (by omega) n
    rw [show n * (1 + (n * (24 * n + 110) + 10) + 7) = 24 * n ^ 3 + 110 * n ^ 2 + 18 * n by ring,
      tAEBrute]
    omega

/-- **The all-edges brute force.**  In any program that holds `scanBody` as its procedure number
`pScan`, `aeBruteBody pScan` writes the flags of all pairs and changes no other cell. -/
theorem aeBrute_spec (hP : P[pScan]? = some scanBody) (x : AEInst) (μ : ℕ → ℤ) (fr : ℕ)
    (hpre : x.Pre μ fr) (hok : (aeBruteNeed x.n x.U).Ok lim fr d) :
    Ends lim P d (aeBruteBody pScan) ⟨frame [x.n, x.U, x.ab, x.bc, x.ac, x.out, fr], μ⟩
      (tAEBrute x.n) fun σ' => aeTask.Post x μ fr (σ'.loc 0) σ'.mem := by
  have hw := hok.space
  have hbo := hpre.belowOut
  have hcells := hok.cells
  have hn1 := hpre.n_pos
  have hnn : x.n ≤ x.n * x.n := Nat.le_mul_of_pos_left _ hn1
  have htime := tAEBrute_ge x.n
  unfold aeBruteBody
  -- for a < n
  refine Ends.next _ (Ends.for (fun a σ => ∃ b r, σ = ⟨frame [x.n, x.U, x.ab, x.bc, x.ac, x.out, fr,
    a, b, r], aeWrote μ x.out x.n x.AB x.BC x.AC (a * x.n)⟩) x.n (x.n * (24 * x.n + 110) + 10)
    ?start ?round ?done ?bound (hT := le_rfl)) (by simp; omega)
  case start =>
    refine ⟨0, 0, ?_⟩
    simp only [Nat.zero_mul, aeWrote, wrote_zero]
    simpa [update_frame_setLocal] using
      (frame_append_zeros [(x.n : ℤ), x.U, x.ab, x.bc, x.ac, x.out, fr, 0] 2).symm
  case bound =>
    rintro a _ - - ⟨b, r, rfl⟩
    simp
  case round =>
    rintro a _ ha - ⟨b, r, rfl⟩
    refine (aeBruteInner_spec hP hpre hok ha b r).mono le_rfl ?_
    rintro _ ⟨r', rfl⟩
    exact ⟨by simp, x.n, r', by simp [update_frame_setLocal]⟩
  case done =>
    rintro _ - ⟨b, r, rfl⟩
    -- return 0
    refine Ends.setTo 0 ⟨?_, ?_⟩ (by simp; omega) (by simp; omega)
    · intro q hq
      rw [length_aeFlags] at hq
      simp only [aeWrote]
      rw [wrote_done hq, getElem_aeFlags]
    · exact SameOn.mono (sameOutside_wrote (μ := μ) (dst := x.out) (f := fun q => bit (aeHit x.n x.AB x.BC x.AC q)) le_rfl) fun _ h => h.2

/-- The specification of `aeBrute`, for its callers. -/
theorem aeBrute_meets {p : ℕ} (hB : P[p]? = some (aeBruteBody pScan))
    (hP : P[pScan]? = some scanBody) (x : AEInst) (μ : ℕ → ℤ) (fr : ℕ) (hpre : x.Pre μ fr)
    (hok : (aeBruteNeed x.n x.U).Ok lim fr d) :
    Meets lim P p d [x.n, x.U, x.ab, x.bc, x.ac, x.out, fr] μ (tAEBrute x.n)
      (aeTask.Post x μ fr) :=
  Meets.of_body hB (aeBrute_spec hP x μ fr hpre hok)

end

/-- **aeBrute** solves all-edges Exact Triangle. -/
theorem aeBrute_solves :
    Solves aeTask [aeBruteBody 1, scanBody] 0 (fun n _ => tAEBrute n) aeBruteNeed :=
  ⟨aeBruteBody 1, rfl, fun _ _ _ x μ fr hpre hok => aeBrute_spec rfl x μ fr hpre hok⟩

/-- "Smaller instances are solved by brute force", all-edges form. -/
theorem claim_aeBruteForce : Claim.BruteForce aeModel := by
  refine ⟨400, [aeBruteBody 1, scanBody], 0, fun n _ => tAEBrute n, aeBruteNeed,
    ⟨2, 1, fun n U => ?_⟩, aeBrute_solves, fun n U u hn _ _ => ?_⟩
  · have hbound : polyBound 2 1 [n, U] = 4 * ((n + 1) * (U + 1)) := by simp [polyBound]
    have hU : U + 1 ≤ (n + 1) * (U + 1) := Nat.le_mul_of_pos_left _ (by omega)
    rw [hbound]
    simp only [aeBruteNeed]
    exact ⟨by omega, by omega, by omega⟩
  · have hlog : 0 ≤ logU u := Real.log_nonneg (le_trans (by norm_num) (le_max_right u 2))
    have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hn)
    calc ((tAEBrute n : ℕ) : ℝ) = 200 * (n : ℝ) ^ 3 + 200 := by rw [tAEBrute]; push_cast; rfl
      _ ≤ 400 * ((n : ℝ) ^ 3 * 1) := by linarith
      _ ≤ 400 * ((n : ℝ) ^ 3 * (1 + logU u)) := by gcongr; linarith

end Light.Sec3

end
end

section

/-!
# Deterministic filtering: parameters and the counting oracle

The filtering reduction of the 2.996001 note (Lemma 3.1, Lemma 4.1).  A candidate is a triple
`(a, b, j)`: the pair `(a, b)` and the block `C_j = [j s, min((j+1) s, n))` of third vertices.  It
lies at index `i = j n² + a n + b`; its group is the pair, `i % (n n) = a n + b`.  For a modulus
`p ≥ 1` its count is the number of `c ∈ C_j` with `p ∣ w(a,b) + w(b,c) + w(a,c)`.

* The parameters, as functions of `n` and `U` (§3, (3.5)): `kOf`, `ellOf`, `RR`, `bOf`, `dOf`,
  `roundsOf`, `sOf`, `mOf`, `cKOf`, `rOf`, `BOf`, `hOf`, `pool`, `QOf`, `Guard`, `PmaxOf`.
* The counts (`cntList`) and the task of the counting oracle (`oracleTask`).
-/

@[expose] public section

open ThreeSumApsp

namespace Light.Filter2

open ThreeSumApsp.Spec Light.Sec3

/-! ## Parameters -/

/-- `k`, the bit length of `n`: `n < 2^k`. -/
def kOf (n : ℕ) : ℕ := Nat.size n

/-- `ℓ = ⌊√k⌋ + 1`. -/
def ellOf (n : ℕ) : ℕ := Nat.sqrt (kOf n) + 1

/-- `R = 2^ℓ`; the pool is the primes in `[R, 2R)`. -/
def RR (n : ℕ) : ℕ := 2 ^ ellOf n

/-- `b = ℓ (⌊√ℓ⌋ + 1)`, about `k^{3/4}`. -/
def bOf (n : ℕ) : ℕ := ellOf n * (Nat.sqrt (ellOf n) + 1)

/-- `d = ⌊b/2⌋`: a round with the guard shrinks the active set by `2^d`. -/
def dOf (n : ℕ) : ℕ := bOf n / 2

/-- The number of rounds, `⌊3k/d⌋ + 1`, so that `d · rounds > 3k`. -/
def roundsOf (n : ℕ) : ℕ := 3 * kOf n / dOf n + 1

/-- The block size `s = 2^{⌊σ k⌋}`, `σ = 576969 / 17234159`. -/
def sOf (n : ℕ) : ℕ := 2 ^ (576969 * kOf n / 17234159)

/-- The number of blocks, `⌈n/s⌉`. -/
def mOf (n : ℕ) : ℕ := (n + sOf n - 1) / sOf n

/-- `c_K`, the bit length of the largest witness count `s`. -/
def cKOf (n : ℕ) : ℕ := Nat.size (sOf n)

/-- The number of prime factors per round, `⌊(c_K + b)/ℓ⌋ + 1`. -/
def rOf (n : ℕ) : ℕ := (cKOf n + bOf n) / ellOf n + 1

/-- `B`, the bit length of `3U`: every triangle sum has absolute value below `2^B`. -/
def BOf (U : ℕ) : ℕ := Nat.size (3 * U)

/-- `h = ⌊(B − 1)/ℓ⌋`: a nonzero integer below `2^B` in absolute value has at most `h` prime
divisors in the pool. -/
def hOf (n U : ℕ) : ℕ := (BOf U - 1) / ellOf n

/-- The pool: the primes in `[R, 2R)`. -/
def pool (n : ℕ) : Finset ℕ := (Finset.range (2 * RR n)).filter fun q => RR n ≤ q ∧ q.Prime

/-- `Q`, the size of the pool. -/
def QOf (n : ℕ) : ℕ := (pool n).card

/-- The guard (3.6), `K (2h)^r 2^d ≤ Q^r` with `K = s`.  Not tested by the program on the main
path; it holds for all large `n` along polynomially bounded `U`. -/
def Guard (n U : ℕ) : Prop := sOf n * (2 * hOf n U) ^ rOf n * 2 ^ dOf n ≤ QOf n ^ rOf n

instance (n U : ℕ) : Decidable (Guard n U) := by unfold Guard; infer_instance

/-- The largest modulus, `(2R)^r`. -/
def PmaxOf (n : ℕ) : ℕ := (2 * RR n) ^ rOf n

/-! ## The counts -/

/-- The block `j` of third vertices: `c` with `j s ≤ c < (j + 1) s` and `c < n`. -/
def InBlock (n s j c : ℕ) : Prop := j * s ≤ c ∧ c < (j + 1) * s ∧ c < n

instance (n s j c : ℕ) : Decidable (InBlock n s j c) := by unfold InBlock; infer_instance

/-- The triangle sum `w(a,b) + w(b,c) + w(a,c)` of the pair `q = a n + b` and the vertex `c`, as in
`aeFlags`. -/
def triSum (n : ℕ) (AB BC AC : List ℤ) (q c : ℕ) : ℤ :=
  AB.getD q 0 + BC.getD (q % n * n + c) 0 + AC.getD (q / n * n + c) 0

/-- The count of the candidate `i = j n² + q` at the modulus `p`: the `c` in block `j` with
`p ∣ triSum q c`. -/
def cntOf (n s p : ℕ) (AB BC AC : List ℤ) (i : ℕ) : ℕ :=
  ((Finset.range n).filter fun c =>
    InBlock n s (i / (n * n)) c ∧ (p : ℤ) ∣ triSum n AB BC AC (i % (n * n)) c).card

/-- All `m n²` counts at the modulus `p`, candidate `i` in cell `i`. -/
def cntList (n s p : ℕ) (AB BC AC : List ℤ) : List ℤ :=
  (List.range ((n + s - 1) / s * (n * n))).map fun i => (cntOf n s p AB BC AC i : ℤ)

/-! ## The counting oracle as a task -/

/-- An instance of the oracle: an all-edges instance (without the place of the flags), a block size
`s`, a modulus `p`, and the place `cnt` of the `m n²` counts. -/
structure OracleInst : Type extends TriInst where
  s : ℕ
  p : ℕ
  cnt : ℕ

/-- The number of counts, `⌈n/s⌉ n²`. -/
def OracleInst.len (x : OracleInst) : ℕ := (x.n + x.s - 1) / x.s * (x.n * x.n)

/-- The matrices and the place of the counts lie below the free pointer and do not meet;
`1 ≤ s ≤ n`, `1 ≤ p`. -/
structure OracleInst.Pre (x : OracleInst) (μ : ℕ → ℤ) (fr : ℕ) : Prop
    extends TriInst.Pre x.toTriInst μ fr where
  s_pos : 1 ≤ x.s
  s_le : x.s ≤ x.n
  p_pos : 1 ≤ x.p
  belowCnt : x.cnt + x.len ≤ fr
  apartAB : Apart x.ab (x.n * x.n) x.cnt x.len
  apartBC : Apart x.bc (x.n * x.n) x.cnt x.len
  apartAC : Apart x.ac (x.n * x.n) x.cnt x.len

/-- **The counting oracle** (Lemma 4.1): `oracle(n, U, ab, bc, ac, s, p, cnt, fr)` writes the counts
of all candidates at the modulus `p` to `cnt`, and changes no other cell below `fr`. -/
def oracleTask : TaskN where
  Inst := OracleInst
  pars x := [x.n, x.U, x.s, x.p]
  args x := [x.n, x.U, x.ab, x.bc, x.ac, x.s, x.p, x.cnt]
  Pre := OracleInst.Pre
  Post x μ fr _ μ' := Seg μ' x.cnt (cntList x.n x.s x.p x.AB x.BC x.AC) ∧
    KeptBut μ μ' fr x.cnt x.len

end Light.Filter2

end
end

section

/-!
# The arithmetic of the filtering (Lemma 3.1)

For an active set `A` (a predicate on candidates `i < L`, `L = m n²`) and a modulus `M`, the mass of
the group `g` is `mass A M g = Σ_{i < L, A i, i % n² = g} cnt_M(i)`.  The count at modulus `0` is the
number of exact witnesses (`(0 : ℤ) ∣ v ↔ v = 0`).

* `sum_pool_cntOf_le` (3.2): summed over the pool, the counts at `M q` are at most `Q` times the
  exact witnesses plus `h` times the count at `M`.
* `exists_witness_of_certified` (3.3): a certified group has an exact witness.
* `contract` : with one prime `q*` minimizing the remaining mass, the remaining mass shrinks by
  `2h/Q`.
* `cntOf_pos_of_zero_pos`: an exact witness is counted at every modulus.
-/

@[expose] public section

open ThreeSumApsp

namespace Light.Filter2

open ThreeSumApsp.Spec

variable {n s U : ℕ} {AB BC AC : List ℤ}

/-- The mass of the group `g` over the active candidates `A` at the modulus `M`. -/
def mass (n s : ℕ) (AB BC AC : List ℤ) (A : ℕ → Bool) (M g : ℕ) : ℕ :=
  ∑ i ∈ (Finset.range ((n + s - 1) / s * (n * n))).filter (fun i => A i = true ∧ i % (n * n) = g),
    cntOf n s M AB BC AC i

/-- The triangle sums are below `2^B` in absolute value. -/
theorem natAbs_triSum_lt (hAB : AbsLe AB U) (hBC : AbsLe BC U) (hAC : AbsLe AC U) (q c : ℕ) :
    (triSum n AB BC AC q c).natAbs < 2 ^ BOf U := by
  have hg : ∀ {l : List ℤ}, AbsLe l (U : ℤ) → ∀ k, |l.getD k 0| ≤ (U : ℤ) := by
    intro l hl k
    rw [List.getD_eq_getElem?_getD]
    rcases h : l[k]? with _ | x
    · simp
    · exact hl x (List.mem_of_getElem? h)
  have h1 := hg hAB q
  have h2 := hg hBC (q % n * n + c)
  have h3 := hg hAC (q / n * n + c)
  have habs : |triSum n AB BC AC q c| ≤ 3 * (U : ℤ) := by
    unfold triSum
    calc _ ≤ |AB.getD q 0 + BC.getD (q % n * n + c) 0| + |AC.getD (q / n * n + c) 0| :=
          abs_add_le _ _
      _ ≤ |AB.getD q 0| + |BC.getD (q % n * n + c) 0| + |AC.getD (q / n * n + c) 0| := by
          gcongr; exact abs_add_le _ _
      _ ≤ _ := by linarith
  have h3U : (triSum n AB BC AC q c).natAbs ≤ 3 * U := by
    have : ((triSum n AB BC AC q c).natAbs : ℤ) ≤ ((3 * U : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs]; push_cast; exact habs
    exact_mod_cast this
  exact lt_of_le_of_lt h3U (Nat.lt_size_self _)

/-- An exact witness is counted at every modulus. -/
theorem cntOf_pos_of_zero_pos {M i : ℕ} (h : 0 < cntOf n s 0 AB BC AC i) :
    0 < cntOf n s M AB BC AC i := by
  unfold cntOf at h ⊢
  refine lt_of_lt_of_le h (Finset.card_le_card fun c hc => ?_)
  simp only [Finset.mem_filter] at hc ⊢
  refine ⟨hc.1, hc.2.1, ?_⟩
  have := hc.2.2
  rw [Nat.cast_zero, zero_dvd_iff] at this
  rw [this]; exact dvd_zero _

/-- A nonzero integer below `2^B` has at most `h` prime divisors in the pool. -/
theorem card_pool_dvd_le {v : ℤ} (hv : v ≠ 0) (hB : v.natAbs < 2 ^ BOf U) :
    ((pool n).filter fun q : ℕ => (q : ℤ) ∣ v).card ≤ hOf n U := by
  set S := (pool n).filter fun q : ℕ => (q : ℤ) ∣ v
  have hmem : ∀ q ∈ S, q.Prime ∧ RR n ≤ q ∧ q ∣ v.natAbs := by
    intro q hq
    simp only [S, pool, Finset.mem_filter, Finset.mem_range] at hq
    exact ⟨hq.1.2.2, hq.1.2.1, Int.natCast_dvd.1 hq.2⟩
  have hdvd : ∏ q ∈ S, q ∣ v.natAbs :=
    Finset.prod_primes_dvd _ (fun q hq => (hmem q hq).1.prime) fun q hq => (hmem q hq).2.2
  have hpos : 0 < v.natAbs := Int.natAbs_pos.2 hv
  have hle : RR n ^ S.card ≤ ∏ q ∈ S, q := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' fun q hq => (hmem q hq).2.1
  have hlt : 2 ^ (ellOf n * S.card) < 2 ^ BOf U := by
    rw [pow_mul]
    exact lt_of_le_of_lt (hle.trans (Nat.le_of_dvd hpos hdvd)) hB
  have hexp := (Nat.pow_lt_pow_iff_right (by norm_num)).1 hlt
  have hell : 0 < ellOf n := Nat.succ_pos _
  unfold hOf
  rw [Nat.le_div_iff_mul_le hell]
  rw [mul_comm] at hexp
  omega

/-- A count as a sum of indicators over the block. -/
theorem cntOf_eq_sum (P i : ℕ) :
    cntOf n s P AB BC AC i = ∑ c ∈ (Finset.range n).filter (fun c => InBlock n s (i / (n * n)) c),
      if (P : ℤ) ∣ triSum n AB BC AC (i % (n * n)) c then 1 else 0 := by
  unfold cntOf
  rw [← Finset.card_filter, Finset.filter_filter]

/-- The count at `0` is at most the count at any modulus. -/
theorem cntOf_zero_le (M i : ℕ) : cntOf n s 0 AB BC AC i ≤ cntOf n s M AB BC AC i := by
  rw [cntOf_eq_sum, cntOf_eq_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  split_ifs with h1 h2 <;> try omega
  rw [Nat.cast_zero, zero_dvd_iff] at h1
  exact absurd (h1 ▸ dvd_zero _) h2

/-- The mass at `0` is at most the mass at any modulus. -/
theorem mass_zero_le (A : ℕ → Bool) (M g : ℕ) :
    mass n s AB BC AC A 0 g ≤ mass n s AB BC AC A M g :=
  Finset.sum_le_sum fun i _ => cntOf_zero_le M i

/-- The pool primes `q` with `M q ∣ v`, for a `v` below `2^B`. -/
theorem card_pool_mul_dvd_le {v : ℤ} (hB : v.natAbs < 2 ^ BOf U) (M : ℕ) :
    ((pool n).filter fun q : ℕ => ((M * q : ℕ) : ℤ) ∣ v).card ≤
      QOf n * (if (0 : ℤ) ∣ v then 1 else 0) + hOf n U * (if (M : ℤ) ∣ v then 1 else 0) := by
  by_cases hv : v = 0
  · subst hv
    rw [if_pos (dvd_zero _), if_pos (dvd_zero _)]
    exact le_trans (Finset.card_filter_le _ _) (by unfold QOf; omega)
  have h0 : ¬ (0 : ℤ) ∣ v := by rwa [zero_dvd_iff]
  rw [if_neg h0]
  by_cases hM : (M : ℤ) ∣ v
  · rw [if_pos hM]
    obtain ⟨w, hw⟩ := hM
    have hM0 : M ≠ 0 := by rintro rfl; simp at hw; exact hv hw
    have hw0 : w ≠ 0 := by rintro rfl; simp at hw; exact hv hw
    have hwB : w.natAbs < 2 ^ BOf U := by
      refine lt_of_le_of_lt ?_ hB
      rw [hw, Int.natAbs_mul]
      exact Nat.le_mul_of_pos_left _ (by simp; omega)
    refine le_trans (Finset.card_le_card fun q hq => ?_) (le_trans (card_pool_dvd_le (n := n) hw0 hwB) ?_)
    · simp only [Finset.mem_filter] at hq ⊢
      refine ⟨hq.1, ?_⟩
      rw [hw, Nat.cast_mul] at hq
      exact (Int.dvd_of_mul_dvd_mul_left (by exact_mod_cast hM0) hq.2)
    · omega
  · rw [if_neg hM]
    simp only [mul_zero, add_zero, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro q _ hq
    exact hM (dvd_trans (by push_cast; exact dvd_mul_right _ _) hq)

/-- **(3.2)**, for one candidate: `Σ_{q ∈ P} cnt_{Mq}(i) ≤ Q · cnt_0(i) + h · cnt_M(i)`. -/
theorem sum_pool_cntOf_le (hAB : AbsLe AB U) (hBC : AbsLe BC U) (hAC : AbsLe AC U) (M i : ℕ) :
    ∑ q ∈ pool n, cntOf n s (M * q) AB BC AC i ≤
      QOf n * cntOf n s 0 AB BC AC i + hOf n U * cntOf n s M AB BC AC i := by
  simp_rw [cntOf_eq_sum]
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [Finset.sum_boole]
  exact card_pool_mul_dvd_le (natAbs_triSum_lt hAB hBC hAC _ _) M

/-- **(3.2)**, for a group. -/
theorem sum_pool_mass_le (hAB : AbsLe AB U) (hBC : AbsLe BC U) (hAC : AbsLe AC U)
    (A : ℕ → Bool) (M g : ℕ) :
    ∑ q ∈ pool n, mass n s AB BC AC A (M * q) g ≤
      QOf n * mass n s AB BC AC A 0 g + hOf n U * mass n s AB BC AC A M g := by
  unfold mass
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => sum_pool_cntOf_le hAB hBC hAC M i

/-- **Soundness of the certificate (3.3)**: if `h · U_g < Q · G_g(q)` for every `q` in a nonempty
pool, the group has an active candidate with an exact witness. -/
theorem exists_witness_of_certified (hAB : AbsLe AB U) (hBC : AbsLe BC U) (hAC : AbsLe AC U)
    {A : ℕ → Bool} {M g : ℕ} (hQ : 0 < QOf n)
    (hcert : ∀ q ∈ pool n, hOf n U * mass n s AB BC AC A M g < QOf n * mass n s AB BC AC A (M * q) g) :
    0 < mass n s AB BC AC A 0 g := by
  by_contra h0
  have h0 : mass n s AB BC AC A 0 g = 0 := by omega
  have hsum := sum_pool_mass_le (s := s) hAB hBC hAC A M g (n := n)
  rw [h0, mul_zero, zero_add] at hsum
  have hne : (pool n).Nonempty := Finset.card_pos.1 hQ
  have hlt := Finset.sum_lt_sum_of_nonempty hne hcert
  rw [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum] at hlt
  unfold QOf at hlt
  have := Nat.mul_le_mul_left (pool n).card hsum
  omega

/-- **The contraction**: let every group in `Rem` fail the certificate, and let `q* ∈ P` minimize the
mass of `Rem` at `M q`.  Then `Q · Σ_{Rem} mass(M q*) ≤ 2h · Σ_{Rem} mass(M)`. -/
theorem contract (hAB : AbsLe AB U) (hBC : AbsLe BC U) (hAC : AbsLe AC U)
    {A : ℕ → Bool} {M : ℕ} {Rem : Finset ℕ}
    (hfail : ∀ g ∈ Rem, ∃ q ∈ pool n,
      QOf n * mass n s AB BC AC A (M * q) g ≤ hOf n U * mass n s AB BC AC A M g)
    {qs : ℕ} (hqs : qs ∈ pool n)
    (hmin : ∀ q ∈ pool n, ∑ g ∈ Rem, mass n s AB BC AC A (M * qs) g ≤
      ∑ g ∈ Rem, mass n s AB BC AC A (M * q) g) :
    QOf n * ∑ g ∈ Rem, mass n s AB BC AC A (M * qs) g ≤
      2 * hOf n U * ∑ g ∈ Rem, mass n s AB BC AC A M g := by
  have hg : ∀ g ∈ Rem, ∑ q ∈ pool n, mass n s AB BC AC A (M * q) g ≤
      2 * hOf n U * mass n s AB BC AC A M g := by
    intro g hgR
    obtain ⟨q, hq, hle⟩ := hfail g hgR
    have h1 := sum_pool_mass_le (s := s) hAB hBC hAC A M g (n := n)
    have h2 : QOf n * mass n s AB BC AC A 0 g ≤ QOf n * mass n s AB BC AC A (M * q) g :=
      Nat.mul_le_mul_left _ (mass_zero_le A _ g)
    nlinarith
  calc QOf n * ∑ g ∈ Rem, mass n s AB BC AC A (M * qs) g
      = ∑ q ∈ pool n, ∑ g ∈ Rem, mass n s AB BC AC A (M * qs) g := by
        rw [Finset.sum_const, smul_eq_mul]; rfl
    _ ≤ ∑ q ∈ pool n, ∑ g ∈ Rem, mass n s AB BC AC A (M * q) g := Finset.sum_le_sum hmin
    _ = ∑ g ∈ Rem, ∑ q ∈ pool n, mass n s AB BC AC A (M * q) g := Finset.sum_comm
    _ ≤ ∑ g ∈ Rem, 2 * hOf n U * mass n s AB BC AC A M g := Finset.sum_le_sum hg
    _ = _ := by rw [Finset.mul_sum]

/-- A count is at most the block size. -/
theorem cntOf_le_s (M i : ℕ) : cntOf n s M AB BC AC i ≤ s := by
  unfold cntOf
  calc _ ≤ (Finset.Ico (i / (n * n) * s) ((i / (n * n) + 1) * s)).card := by
        refine Finset.card_le_card fun c hc => ?_
        obtain ⟨-, ⟨h1, h2, -⟩, -⟩ := Finset.mem_filter.1 hc
        exact Finset.mem_Ico.2 ⟨h1, h2⟩
    _ = s := by rw [Nat.card_Ico, add_mul, one_mul, Nat.add_sub_cancel_left]

end Light.Filter2

end
end

section

/-!
# The filtering host: the pure arithmetic

* `Arr`: an array of the memory, given by a function.
* `poolL`: the pool as a list (the primes of `[R, 2R)` in ascending order); it is never empty
  (Bertrand's postulate).
* The mass of a group as a sum over the blocks (`mass_eq_sum`); the total mass `tot` and the number
  `cardA` of active candidates.
* The step of a round (`step_contract`), the end of a round (`card_filter_le_tot`), and the count
  of the candidates (`card_lt_two_pow`).
-/

@[expose] public section

open ThreeSumApsp

namespace Light.Filter2

open ThreeSumApsp.Spec

/-! ## Arrays -/

/-- The `L` cells from `a` hold `f 0, …, f (L - 1)`. -/
def Arr (μ : ℕ → ℤ) (a L : ℕ) (f : ℕ → ℤ) : Prop := ∀ i < L, μ (a + i) = f i

theorem Arr.congr {μ μ' : ℕ → ℤ} {a L : ℕ} {f : ℕ → ℤ} (h : Arr μ a L f)
    (he : ∀ i < L, μ' (a + i) = μ (a + i)) : Arr μ' a L f := fun i hi => (he i hi).trans (h i hi)

theorem Arr.ext {μ : ℕ → ℤ} {a L : ℕ} {f f' : ℕ → ℤ} (h : Arr μ a L f)
    (he : ∀ i < L, f i = f' i) : Arr μ a L f' := fun i hi => (h i hi).trans (he i hi)

/-- A truth value as a number. -/
def bitB (b : Bool) : ℤ := if b then 1 else 0

@[simp] theorem bitB_true : bitB true = 1 := rfl
@[simp] theorem bitB_false : bitB false = 0 := rfl

theorem bitB_nonneg (b : Bool) : 0 ≤ bitB b := by cases b <;> simp
theorem bitB_le_one (b : Bool) : bitB b ≤ 1 := by cases b <;> simp
theorem bitB_eq_zero {b : Bool} : bitB b = 0 ↔ b = false := by cases b <;> simp
theorem bitB_eq_one {b : Bool} : bitB b = 1 ↔ b = true := by cases b <;> simp

/-! ## Parameters -/

theorem ellOf_pos (n : ℕ) : 1 ≤ ellOf n := by unfold ellOf; omega

theorem RR_two_le (n : ℕ) : 2 ≤ RR n := by
  unfold RR
  calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ ellOf n := Nat.pow_le_pow_right (by norm_num) (ellOf_pos n)

theorem dOf_pos (n : ℕ) : 1 ≤ dOf n := by
  unfold dOf bOf
  have h1 := ellOf_pos n
  have h2 : ellOf n * (Nat.sqrt (ellOf n) + 1) ≥ 1 * 2 :=
    Nat.mul_le_mul h1 (by have := Nat.sqrt_pos.2 h1; omega)
  omega

theorem sOf_pos (n : ℕ) : 1 ≤ sOf n := Nat.one_le_two_pow

theorem sOf_le {n : ℕ} (hn : 1 ≤ n) : sOf n ≤ n := by
  have hk : 1 ≤ kOf n := Nat.size_pos.2 hn
  have he : 576969 * kOf n / 17234159 < kOf n := by
    rw [Nat.div_lt_iff_lt_mul (by norm_num)]
    omega
  unfold sOf
  calc 2 ^ (576969 * kOf n / 17234159) ≤ 2 ^ (kOf n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ ≤ n := by
      have := Nat.lt_size.1 (show kOf n - 1 < Nat.size n from by unfold kOf at hk ⊢; omega)
      exact this

theorem mOf_le (n : ℕ) : mOf n ≤ n := by
  unfold mOf
  have hs := sOf_pos n
  have : (n + sOf n - 1) / sOf n < n + 1 := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    have : n ≤ n * sOf n := Nat.le_mul_of_pos_right n hs
    rw [Nat.add_mul, Nat.one_mul]
    omega
  omega

theorem mOf_mul_le (n : ℕ) : mOf n * (n * n) ≤ n * (n * n) := Nat.mul_le_mul_right _ (mOf_le n)

/-- A block below `m = ⌈n/s⌉` starts below `n`. -/
theorem mul_sOf_lt {n j : ℕ} (hj : j < mOf n) : j * sOf n < n := by
  have hs := sOf_pos n
  unfold mOf at hj
  have h1 : (j + 1) * sOf n ≤ n + sOf n - 1 := by
    have := (Nat.le_div_iff_mul_le hs).1 (show j + 1 ≤ (n + sOf n - 1) / sOf n by omega)
    exact this
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

/-- The block of a vertex `c < n` is below `m`. -/
theorem div_sOf_lt {n c : ℕ} (hc : c < n) : c / sOf n < mOf n := by
  have hs := sOf_pos n
  unfold mOf
  rw [← Nat.add_one_le_iff, Nat.le_div_iff_mul_le hs, Nat.add_mul, Nat.one_mul]
  have := Nat.div_mul_le_self c (sOf n)
  omega

/-! ## The pool as a list -/

/-- The pool: the primes of `[R, 2R)` in ascending order. -/
def poolL (n : ℕ) : List ℕ := (Sieve.primesBelow (2 * RR n)).filter fun q => decide (RR n ≤ q)

theorem mem_poolL {n q : ℕ} : q ∈ poolL n ↔ q ∈ pool n := by
  simp only [poolL, Sieve.primesBelow, List.mem_filter, List.mem_range, decide_eq_true_eq, pool,
    Finset.mem_filter, Finset.mem_range]
  tauto

theorem nodup_poolL (n : ℕ) : (poolL n).Nodup :=
  (List.nodup_range.filter _).filter _

theorem length_poolL (n : ℕ) : (poolL n).length = QOf n := by
  rw [QOf, ← List.toFinset_card_of_nodup (nodup_poolL n)]
  congr 1
  ext q
  simp [mem_poolL]

theorem QOf_pos (n : ℕ) : 0 < QOf n := by
  have hR := RR_two_le n
  obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (RR n) (by omega)
  have hne : p ≠ 2 * RR n := by
    rintro rfl
    exact Nat.not_prime_mul (by norm_num) (by omega) hp
  exact Finset.card_pos.2 ⟨p, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by omega, hp⟩⟩

theorem poolL_get_mem {n t : ℕ} (ht : t < QOf n) :
    (poolL n)[t]'(by rw [length_poolL]; exact ht) ∈ pool n :=
  mem_poolL.1 (List.getElem_mem _)

theorem pool_bounds {n q : ℕ} (hq : q ∈ pool n) : RR n ≤ q ∧ q < 2 * RR n ∧ q.Prime := by
  simp only [pool, Finset.mem_filter, Finset.mem_range] at hq
  exact ⟨hq.2.1, hq.1, hq.2.2⟩

/-- The pool, read with a default. -/
def poolAt (n t : ℕ) : ℕ := (poolL n).getD t 0

theorem poolAt_mem {n t : ℕ} (ht : t < QOf n) : poolAt n t ∈ pool n := by
  unfold poolAt
  rw [List.getD_eq_getElem _ _ (by rw [length_poolL]; exact ht)]
  exact poolL_get_mem ht

theorem exists_poolAt {n q : ℕ} (hq : q ∈ pool n) : ∃ t < QOf n, poolAt n t = q := by
  obtain ⟨t, ht, he⟩ := List.getElem_of_mem (mem_poolL.2 hq)
  refine ⟨t, by rw [← length_poolL]; exact ht, ?_⟩
  unfold poolAt
  rw [List.getD_eq_getElem _ _ ht, he]

theorem QOf_lt (n : ℕ) : QOf n ≤ 2 * RR n := by
  unfold QOf pool
  exact (Finset.card_filter_le _ _).trans (by simp)

/-! ## Masses as sums over the blocks -/

theorem sum_filter_mod_eq (m N g : ℕ) (hg : g < N) (P : ℕ → Bool) (f : ℕ → ℕ) :
    ∑ i ∈ (Finset.range (m * N)).filter (fun i => P i = true ∧ i % N = g), f i =
      ∑ j ∈ Finset.range m, if P (j * N + g) then f (j * N + g) else 0 := by
  rw [Finset.sum_filter]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    rw [Finset.sum_eq_single g]
    · have : (m * N + g) % N = g := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hg]
      by_cases hP : P (m * N + g) <;> simp [this, hP]
    · intro x hx hxg
      have : (m * N + x) % N = x := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Finset.mem_range.1 hx)]
      simp [this, hxg]
    · intro h
      exact absurd (Finset.mem_range.2 hg) h

variable {n s U : ℕ} {AB BC AC : List ℤ}

/-- The mass of a group, block by block. -/
theorem mass_eq_sum (A : ℕ → Bool) (M : ℕ) {g : ℕ} (hg : g < n * n) :
    mass n s AB BC AC A M g = ∑ j ∈ Finset.range ((n + s - 1) / s),
      if A (j * (n * n) + g) then cntOf n s M AB BC AC (j * (n * n) + g) else 0 :=
  sum_filter_mod_eq _ _ g hg A _

theorem mod_block {N j g : ℕ} (hg : g < N) : (j * N + g) % N = g := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hg]

theorem div_block {N j g : ℕ} (hg : g < N) : (j * N + g) / N = j := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hg, Nat.zero_add]

/-- The total mass of the active candidates. -/
def tot (n s : ℕ) (AB BC AC : List ℤ) (A : ℕ → Bool) (M : ℕ) : ℕ :=
  ∑ g ∈ Finset.range (n * n), mass n s AB BC AC A M g

/-- The number of active candidates. -/
def cardA (n s : ℕ) (A : ℕ → Bool) : ℕ :=
  ∑ g ∈ Finset.range (n * n), ∑ j ∈ Finset.range ((n + s - 1) / s),
    if A (j * (n * n) + g) then 1 else 0

/-- The candidates of the groups that are not done, among those that are marked active. -/
def eff (N : ℕ) (act D : ℕ → Bool) : ℕ → Bool := fun i => act i && !D (i % N)

theorem mass_eff {act D : ℕ → Bool} (M : ℕ) {g : ℕ} (hg : g < n * n) :
    mass n s AB BC AC (eff (n * n) act D) M g =
      if D g then 0 else mass n s AB BC AC act M g := by
  rw [mass_eq_sum _ _ hg, mass_eq_sum _ _ hg]
  by_cases hD : D g
  · simp [eff, mod_block hg, hD]
  · simp [eff, mod_block hg, hD]

theorem tot_le_s (A : ℕ → Bool) (M : ℕ) : tot n s AB BC AC A M ≤ s * cardA n s A := by
  unfold tot cardA
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun g hg => ?_
  rw [mass_eq_sum _ _ (Finset.mem_range.1 hg), Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs
  · simpa using cntOf_le_s M _
  · simp

theorem card_filter_le_tot (A : ℕ → Bool) (M : ℕ) :
    cardA n s (fun i => A i && decide (0 < cntOf n s M AB BC AC i)) ≤ tot n s AB BC AC A M := by
  unfold tot cardA
  refine Finset.sum_le_sum fun g hg => ?_
  rw [mass_eq_sum _ _ (Finset.mem_range.1 hg)]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hA : A (j * (n * n) + g) <;> by_cases hc : 0 < cntOf n s M AB BC AC (j * (n * n) + g) <;>
    simp [hA, hc] <;> omega

theorem cardA_true : cardA n s (fun _ => true) = n * n * ((n + s - 1) / s) := by
  simp [cardA]

theorem cardA_eq_zero {A : ℕ → Bool} (h : cardA n s A = 0) {g j : ℕ} (hg : g < n * n)
    (hj : j < (n + s - 1) / s) : A (j * (n * n) + g) = false := by
  unfold cardA at h
  have h1 := (Finset.sum_eq_zero_iff.1 h) g (Finset.mem_range.2 hg)
  have h2 := (Finset.sum_eq_zero_iff.1 h1) j (Finset.mem_range.2 hj)
  by_contra hA
  simp [hA] at h2

theorem cardA_mono {A A' : ℕ → Bool} (h : ∀ i, A i = true → A' i = true) :
    cardA n s A ≤ cardA n s A' := by
  unfold cardA
  refine Finset.sum_le_sum fun g _ => Finset.sum_le_sum fun j _ => ?_
  by_cases hA : A (j * (n * n) + g)
  · simp [hA, h _ hA]
  · simp [hA]

/-! ## Witnesses -/

theorem witness_of_cnt0 {i : ℕ} (h : 0 < cntOf n s 0 AB BC AC i) :
    ∃ c < n, triSum n AB BC AC (i % (n * n)) c = 0 := by
  unfold cntOf at h
  obtain ⟨c, hc⟩ := Finset.card_pos.1 h
  simp only [Finset.mem_filter, Finset.mem_range, Nat.cast_zero, zero_dvd_iff] at hc
  exact ⟨c, hc.1, hc.2.2⟩

theorem witness_of_mass0 {A : ℕ → Bool} {g : ℕ} (h : 0 < mass n s AB BC AC A 0 g) :
    ∃ c < n, triSum n AB BC AC g c = 0 := by
  unfold mass at h
  obtain ⟨i, hi, hpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
  simp only [Finset.mem_filter] at hi
  obtain ⟨c, hc, he⟩ := witness_of_cnt0 (Nat.pos_of_ne_zero hpos)
  rw [hi.2.2] at he
  exact ⟨c, hc, he⟩

theorem cnt0_of_witness {g c : ℕ} (hs : 1 ≤ s) (hg : g < n * n) (hc : c < n)
    (h : triSum n AB BC AC g c = 0) :
    0 < cntOf n s 0 AB BC AC ((c / s) * (n * n) + g) := by
  unfold cntOf
  refine Finset.card_pos.2 ⟨c, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_range, Nat.cast_zero, zero_dvd_iff, div_block hg,
    mod_block hg]
  refine ⟨hc, ⟨Nat.div_mul_le_self c s, ?_, hc⟩, h⟩
  rw [Nat.add_mul, Nat.one_mul]
  have := Nat.lt_div_mul_add (a := c) hs
  omega

/-! ## The step of a round -/

/-- The certificate of the group `g`, from the counts `act` at the moduli `M` and `M q`. -/
def certOf (n s U : ℕ) (AB BC AC : List ℤ) (act : ℕ → Bool) (M g : ℕ) : Prop :=
  ∀ t < QOf n, hOf n U * mass n s AB BC AC act M g < QOf n * mass n s AB BC AC act (M * poolAt n t) g

/-- **Soundness of the certificate**: a certified group has an exact witness. -/
theorem witness_of_certOf (hAB : AbsLe AB U) (hBC : AbsLe BC U) (hAC : AbsLe AC U)
    {act : ℕ → Bool} {M g : ℕ} (h : certOf n s U AB BC AC act M g) :
    ∃ c < n, triSum n AB BC AC g c = 0 := by
  refine witness_of_mass0 (s := s) (A := act)
    (exists_witness_of_certified (s := s) (M := M) hAB hBC hAC (QOf_pos n) ?_)
  intro q hq
  obtain ⟨t, ht, rfl⟩ := exists_poolAt hq
  exact h t ht

/-- **The contraction of a step**: after the certification (`D'`) and the choice of the prime
`poolAt n ts`, which minimizes the remaining mass, the total mass shrinks by `2h/Q`. -/
theorem step_contract (hAB : AbsLe AB U) (hBC : AbsLe BC U) (hAC : AbsLe AC U)
    {act D D' : ℕ → Bool} {M ts : ℕ}
    (hD' : ∀ g < n * n, D' g = true ↔ (D g = true ∨ certOf n s U AB BC AC act M g))
    (hts : ts < QOf n)
    (hmin : ∀ t < QOf n,
      (∑ g ∈ Finset.range (n * n), if D' g then 0 else mass n s AB BC AC act (M * poolAt n ts) g) ≤
        ∑ g ∈ Finset.range (n * n), if D' g then 0 else mass n s AB BC AC act (M * poolAt n t) g) :
    QOf n * tot n s AB BC AC (eff (n * n) act D') (M * poolAt n ts) ≤
      2 * hOf n U * tot n s AB BC AC (eff (n * n) act D) M := by
  set Rem := (Finset.range (n * n)).filter fun g => D' g = false with hRem
  have hsum : ∀ (X : ℕ) (f : ℕ → ℕ), (∑ g ∈ Finset.range (n * n), if D' g then 0 else f g) =
      ∑ g ∈ Rem, f g := by
    intro X f
    rw [hRem, Finset.sum_filter]
    refine Finset.sum_congr rfl fun g _ => ?_
    cases D' g <;> simp
  have htot : ∀ (E : ℕ → Bool) (X : ℕ), tot n s AB BC AC (eff (n * n) act E) X =
      ∑ g ∈ Finset.range (n * n), if E g then 0 else mass n s AB BC AC act X g := by
    intro E X
    unfold tot
    exact Finset.sum_congr rfl fun g hg => mass_eff X (Finset.mem_range.1 hg)
  have hcon := contract (A := act) (M := M) (Rem := Rem) (qs := poolAt n ts) hAB hBC hAC
    (fun g hg => by
      simp only [hRem, Finset.mem_filter, Finset.mem_range] at hg
      have hnot : ¬ certOf n s U AB BC AC act M g := fun hc => by
        have := (hD' g hg.1).2 (Or.inr hc)
        rw [hg.2] at this
        exact Bool.false_ne_true this
      unfold certOf at hnot
      push Not at hnot
      obtain ⟨t, ht, hle⟩ := hnot
      exact ⟨poolAt n t, poolAt_mem ht, hle⟩)
    (poolAt_mem hts)
    (fun q hq => by
      obtain ⟨t, ht, rfl⟩ := exists_poolAt hq
      have := hmin t ht
      rwa [hsum 0, hsum 0] at this)
  rw [htot, htot, hsum 0]
  refine hcon.trans (Nat.mul_le_mul_left _ ?_)
  rw [hRem, Finset.sum_filter]
  refine Finset.sum_le_sum fun g hg => ?_
  have hg' := Finset.mem_range.1 hg
  by_cases hD : D g
  · have : D' g = true := (hD' g hg').2 (Or.inl hD)
    simp [hD, this]
  · cases D' g <;> simp [hD]

/-! ## Rounds -/

theorem pow_step {Q h t a b c : ℕ} (h1 : Q * b ≤ 2 * h * a) (h2 : Q ^ t * a ≤ (2 * h) ^ t * c) :
    Q ^ (t + 1) * b ≤ (2 * h) ^ (t + 1) * c :=
  calc Q ^ (t + 1) * b = Q ^ t * (Q * b) := by ring
    _ ≤ Q ^ t * (2 * h * a) := Nat.mul_le_mul_left _ h1
    _ = 2 * h * (Q ^ t * a) := by ring
    _ ≤ 2 * h * ((2 * h) ^ t * c) := Nat.mul_le_mul_left _ h2
    _ = (2 * h) ^ (t + 1) * c := by ring

/-- With the guard, a round shrinks the number of active candidates by `2^d`. -/
theorem guard_step {Q h s r d a0 a1 : ℕ} (hQ : 0 < Q) (hG : s * (2 * h) ^ r * 2 ^ d ≤ Q ^ r)
    (ha : Q ^ r * a1 ≤ (2 * h) ^ r * (s * a0)) : 2 ^ d * a1 ≤ a0 := by
  have hpos : 0 < Q ^ r := Nat.pow_pos hQ
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  calc Q ^ r * (2 ^ d * a1) = 2 ^ d * (Q ^ r * a1) := by ring
    _ ≤ 2 ^ d * ((2 * h) ^ r * (s * a0)) := Nat.mul_le_mul_left _ ha
    _ = s * (2 * h) ^ r * 2 ^ d * a0 := by ring
    _ ≤ Q ^ r * a0 := Nat.mul_le_mul_right _ hG

/-- There are fewer candidates than `2^{d · rounds}`. -/
theorem card_lt_two_pow (n : ℕ) : n * n * mOf n < 2 ^ (dOf n * roundsOf n) := by
  have hd := dOf_pos n
  have hn : n < 2 ^ kOf n := Nat.lt_size_self n
  have h3 : n * n * mOf n ≤ n * n * n := Nat.mul_le_mul_left _ (mOf_le n)
  have hcube : n * n * n < 2 ^ kOf n * 2 ^ kOf n * 2 ^ kOf n := by
    have h1 : n * n < 2 ^ kOf n * 2 ^ kOf n := Nat.mul_lt_mul'' hn hn
    exact Nat.mul_lt_mul'' h1 hn
  have hpow : 2 ^ kOf n * 2 ^ kOf n * 2 ^ kOf n ≤ 2 ^ (dOf n * roundsOf n) := by
    rw [← pow_add, ← pow_add]
    refine Nat.pow_le_pow_right (by norm_num) ?_
    have := Nat.lt_mul_div_succ (3 * kOf n) (show 0 < dOf n by omega)
    unfold roundsOf
    omega
  omega

end Light.Filter2

end
end

section

/-!
# Theorem 21: 3SUM, the (min,+)-product and APSP reduce to Exact Triangle

Theorem 21 collects known reductions; the paper cites them and gives no proof.

Part (a), 3SUM.
* [CH20, Theorem 5.1], from 3SUM to Convolution-3SUM: `theorem_21a_threeSum_to_convolution`.
* [VW13, Theorem 4.3], from Convolution-3SUM to Exact Triangle: `theorem_21a_convolution_to_exact`.
* The arithmetic of composing the two: `n^{1/2+o(1)}` instances, each on `n^{1/2+o(1)}` vertices per
  part, in `n^{3/2+o(1)}` time (`theorem_21a_compose`, in this file).

Part (b), the (min,+)-product and APSP.
* Repeated squaring computes the distances, and the finite entries are bounded:
  `theorem_21b_repeated_squaring`, `theorem_21b_entries_bounded`.
* [VW13, Theorem 3.3], from Negative Triangle to Exact Triangle: `theorem_21b_negative_to_exact`.
* [VW18, Theorem 4.2 and Lemma 4.1] have no statement in this folder; the reductions are written as
  programs, with proofs (`claim_VW18_Theorem_4_2`).
* The logarithmic factors of the two running times (`theorem_21b_log_factors`, in this file).
-/

public section

namespace ThreeSumApsp

/-! ## Part (a): the two reductions composed -/

/-- For **Theorem 21(a)**: the arithmetic of the composition of the two reductions.  The first
reduction [CH20] takes time `E₁ = Õ(n^{3/2})` and produces `Num₁` arrays, polylogarithmically many,
of length `N = Õ(n)`; the second [VW13], on an array of length `N`, takes time `E₂ = N^{3/2+o(1)}`
and produces `Num₂ = O(√N)` instances with `size₂ = O(√N)` vertices in each part.  Together:
`n^{1/2+o(1)}` instances, each on `n^{1/2+o(1)}` vertices per part, in `n^{3/2+o(1)}` time, as
Theorem 21(a) says.  The six functions are arbitrary, so the statement is arithmetic only; it is not
applied to the bounds of the two reductions.

NOTE.  The hypothesis on `E₂` is what the time `n^{3/2+o(1)}` of Theorem 21(a) asks of the second
reduction. -/
theorem theorem_21a_compose {E₁ Num₁ E₂ Num₂ : ℕ → ℝ} {N size₂ : ℕ → ℕ}
    (hE₁ : IsPowPolylog E₁ (3 / 2)) (hNum₁ : IsPowPolylog Num₁ 0)
    (hN : IsPowPolylog (fun n => (N n : ℝ)) 1)
    (hE₂ : IsPowLittleO E₂ (3 / 2)) (hNum₂ : IsBigOPow Num₂ (1 / 2))
    (hsize₂ : IsBigOPow (fun m => (size₂ m : ℝ)) (1 / 2)) :
    IsPowLittleO (fun n => Num₁ n * Num₂ (N n)) (1 / 2) ∧
    IsPowLittleO (fun n => (size₂ (N n) : ℝ)) (1 / 2) ∧
    IsPowLittleO (fun n => E₁ n + Num₁ n * E₂ (N n)) (3 / 2) := by
  -- A quantity `g(N) = N^{a+o(1)}` of the second reduction is `n^{a+o(1)}`, because
  -- `N = n^{1+o(1)}`, and the factor `Num₁ = n^{o(1)}` does not change the exponent.
  have hcomp {g : ℕ → ℝ} {a : ℝ} (ha : 0 ≤ a) (hg : IsPowLittleO g a) :
      IsPowLittleO (fun n => g (N n)) a := by
    simpa only [mul_one] using hg.comp hN.isPowLittleO ha zero_le_one
  have hmul {g : ℕ → ℝ} {a : ℝ} (ha : 0 ≤ a) (hg : IsPowLittleO g a) :
      IsPowLittleO (fun n => Num₁ n * g (N n)) a := by
    simpa only [zero_add] using hNum₁.isPowLittleO.mul (hcomp ha hg)
  exact ⟨hmul (by norm_num) hNum₂.isPowLittleO, hcomp (by norm_num) hsize₂.isPowLittleO,
    hE₁.isPowLittleO.add (hmul (by norm_num) hE₂)⟩

/-! ## Part (b): the logarithmic factors -/

/-- `⌈log₂ n⌉ ≤ 3 ln n` for `n ≥ 2`, because `⌈log₂ n⌉ < log₂ n + 1 ≤ 2 log₂ n` and `ln 2 > 2/3`. -/
private theorem clog_two_le {n : ℕ} (hn : 2 ≤ n) : (Nat.clog 2 n : ℝ) ≤ 3 * Real.log n := by
  have hlog2 : 2 / 3 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlogn : Real.log 2 ≤ Real.log n := Real.log_le_log two_pos (by exact_mod_cast hn)
  have hlt : (Nat.clog 2 n : ℝ) < Real.log n / Real.log 2 + 1 := by
    exact_mod_cast Real.natCast_clog_lt_logb_add_one 2 n
  have hone : 1 ≤ Real.log n / Real.log 2 := (one_le_div (by linarith)).2 hlogn
  have hdiv : Real.log n / Real.log 2 ≤ 3 / 2 * Real.log n := by
    rw [div_le_iff₀ (by linarith)]
    have hmul := mul_le_mul_of_nonneg_left hlog2.le (by linarith : 0 ≤ 3 / 2 * Real.log n)
    linarith [hmul]
  linarith [hlt, hone, hdiv]

/-- For **Theorem 21(b)**: the logarithmic factors.  Let `τ` be the time of Exact Triangle and `τ'`
that of Negative Triangle, both on `n^{1/3}` vertices per part.  With `τ' = O(τ log U)`, the bound
`O(n² τ' log U)` of [VW18, Theorem 4.2] becomes `O(n² τ log² U)`, and `⌈log₂ n⌉` products with
`U = n^{κ+1}` cost `O(n² τ log³ n)`.  Here `κ` is the paper's ν, and `τ` stands for the `T(n^{1/3})`
of Theorem 21(b); `τ` and `τ'` are arbitrary numbers, so the statement is arithmetic only.

NOTE.
* Both halves are stated for `U = n^{κ+1}`, the first one too.
* The condition that T(s)/s is nondecreasing, and the like condition of [VW18, Theorem 4.2], do not
  occur. -/
theorem theorem_21b_log_factors {n : ℕ} {κ c τ τ' : ℝ} (hn : 2 ≤ n) (hκ : 0 ≤ κ) (hτ : 0 ≤ τ)
    (hτ' : τ' ≤ c * (τ * Real.log ((n : ℝ) ^ (κ + 1)))) :
    (n : ℝ) ^ 2 * τ' * Real.log ((n : ℝ) ^ (κ + 1))
      ≤ c * ((n : ℝ) ^ 2 * τ * Real.log ((n : ℝ) ^ (κ + 1)) ^ 2) ∧
    (Nat.clog 2 n : ℝ) * ((n : ℝ) ^ 2 * τ * Real.log ((n : ℝ) ^ (κ + 1)) ^ 2)
      ≤ 3 * (κ + 1) ^ 2 * ((n : ℝ) ^ 2 * τ * Real.log n ^ 3) := by
  have hlogn : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  rw [Real.log_rpow (Nat.cast_pos.mpr (by omega))] at hτ' ⊢
  set Λ := (κ + 1) * Real.log n with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  constructor
  · calc (n : ℝ) ^ 2 * τ' * Λ ≤ (n : ℝ) ^ 2 * (c * (τ * Λ)) * Λ := by gcongr
      _ = c * ((n : ℝ) ^ 2 * τ * Λ ^ 2) := by ring
  · calc (Nat.clog 2 n : ℝ) * ((n : ℝ) ^ 2 * τ * Λ ^ 2)
        ≤ 3 * Real.log n * ((n : ℝ) ^ 2 * τ * Λ ^ 2) := by
          gcongr
          exact clog_two_le hn
      _ = 3 * (κ + 1) ^ 2 * ((n : ℝ) ^ 2 * τ * Real.log n ^ 3) := by
          rw [hΛ]
          ring

end ThreeSumApsp

end
end

section

/-!
# The two tasks between Negative Triangle and the (min,+)-product

[VW18, Theorem 4.2], one of the reductions behind Theorem 21(b), goes from
deciding Negative Triangle to the (min,+)-product in three steps: finding a negative triangle
([VW18, Lemma 4.1]), finding for all pairs `(i, j)` at once whether some `k` has `X[i,k] + Y[k,j] <
V[i,j]`, and a search for all entries of the product at once.  Each step is a host over an arbitrary
solver of the task below it (isHost_find, isHost_pairs, isHost_mp).  This file fixes the two tasks
in the middle, findTask and pairsTask.
-/

@[expose] public section

open ThreeSumApsp

namespace Light.Sec3

open ThreeSumApsp.Spec

/-- Three matrices of weights, and the place for the three vertices of a triangle. -/
structure FindInst : Type extends TriInst where
  res : ℕ

/-- The place for the answer lies below the free pointer and does not meet the three matrices. -/
structure FindInst.Pre (x : FindInst) (μ : ℕ → ℤ) (fr : ℕ) : Prop
    extends TriInst.Pre x.toTriInst μ fr where
  belowRes : x.res + 3 ≤ fr
  apartAB : Apart x.ab (x.n * x.n) x.res 3
  apartBC : Apart x.bc (x.n * x.n) x.res 3
  apartAC : Apart x.ac (x.n * x.n) x.res 3

/-- Three matrices one after the other, with a place for an answer below them and the free pointer
behind them, are an instance. -/
theorem findPre_of_arrays {n U base res : ℕ} {AB BC AC : List ℤ} {μ : ℕ → ℤ} (hn : 1 ≤ n)
    (hU : 1 ≤ U) (hAB : ArrayAt μ base AB (n * n) U (base + 3 * (n * n)))
    (hBC : ArrayAt μ (base + n * n) BC (n * n) U (base + 3 * (n * n)))
    (hAC : ArrayAt μ (base + 2 * (n * n)) AC (n * n) U (base + 3 * (n * n)))
    (hres : res + 3 ≤ base) :
    (⟨⟨n, U, base, base + n * n, base + 2 * (n * n), AB, BC, AC⟩, res⟩ : FindInst).Pre μ
      (base + 3 * (n * n)) :=
  ⟨triPre_of_arrays hn hU hAB hBC hAC, by change res + 3 ≤ _; omega, .inr hres,
    .inr (by change res + 3 ≤ base + n * n; omega),
    .inr (by change res + 3 ≤ base + 2 * (n * n); omega)⟩

/-- **Finding a negative triangle**: find(n, U, ab, bc, ac, res, fr) returns 1 if there is a
negative triangle, and then the cells res, res + 1, res + 2 hold the vertices `a`, `b`, `c` of one;
it returns 0 if there is none. -/
noncomputable def findTask : Task where
  Inst := FindInst
  size x := x.n
  bound x := x.U
  args x := [x.n, x.U, x.ab, x.bc, x.ac, x.res]
  Pre := FindInst.Pre
  Post x μ fr r μ' :=
    r = flag (triOf x.n x.AB x.BC x.AC).HasNegativeTriangle ∧
    (r = 1 → ∃ a b c : Fin x.n, μ' x.res = a.val ∧ μ' (x.res + 1) = b.val ∧ μ' (x.res + 2) = c.val ∧
      (triOf x.n x.AB x.BC x.AC).S a b c < 0) ∧
    KeptBut μ μ' fr x.res 3

/-- Three `n × n` matrices, and the place for `n²` flags. -/
structure PairsInst : Type where
  n : ℕ
  U : ℕ
  x : ℕ
  y : ℕ
  v : ℕ
  out : ℕ
  X : List ℤ
  Y : List ℤ
  V : List ℤ

/-- The three matrices and the place for the flags lie below the free pointer; the place for the
flags does not meet the matrices. -/
structure PairsInst.Pre (q : PairsInst) (μ : ℕ → ℤ) (fr : ℕ) : Prop where
  n_pos : 1 ≤ q.n
  U_pos : 1 ≤ q.U
  lenX : q.X.length = q.n * q.n
  lenY : q.Y.length = q.n * q.n
  lenV : q.V.length = q.n * q.n
  segX : Seg μ q.x q.X
  segY : Seg μ q.y q.Y
  segV : Seg μ q.v q.V
  leX : AbsLe q.X q.U
  leY : AbsLe q.Y q.U
  leV : AbsLe q.V q.U
  belowX : q.x + q.n * q.n ≤ fr
  belowY : q.y + q.n * q.n ≤ fr
  belowV : q.v + q.n * q.n ≤ fr
  belowOut : q.out + q.n * q.n ≤ fr
  apartX : Apart q.x (q.n * q.n) q.out (q.n * q.n)
  apartY : Apart q.y (q.n * q.n) q.out (q.n * q.n)
  apartV : Apart q.v (q.n * q.n) q.out (q.n * q.n)

/-- An instance stays where it is if no cell below the free pointer changes, except the flags. -/
theorem PairsInst.Pre.keep {q : PairsInst} {μ μ' : ℕ → ℤ} {fr : ℕ} (h : q.Pre μ fr)
    (hs : KeptBut μ μ' fr q.out (q.n * q.n) := by light_keep) : q.Pre μ' fr := by
  light_facts h
  exact { h with segX := h.segX.keep, segY := h.segY.keep, segV := h.segV.keep }

/-- The flags: cell `i n + j` holds 1 if `X[i,k] + Y[k,j] < V[i,j]` for some `k < n`, and 0 if
not. -/
noncomputable def pairFlags (n : ℕ) (X Y V : List ℤ) : List ℤ :=
  (List.range (n * n)).map fun q =>
    flag (∃ k < n, X.getD (q / n * n + k) 0 + Y.getD (k * n + q % n) 0 < V.getD q 0)

/-- **All pairs**: allPairs(n, U, x, y, v, out, fr) writes the `n²` flags to out. -/
noncomputable def pairsTask : Task where
  Inst := PairsInst
  size q := q.n
  bound q := q.U
  args q := [q.n, q.U, q.x, q.y, q.v, q.out]
  Pre := PairsInst.Pre
  Post q μ fr _ μ' := Seg μ' q.out (pairFlags q.n q.X q.Y q.V) ∧ KeptBut μ μ' fr q.out (q.n * q.n)

end Light.Sec3

end
end

section

/-!
# Bounds of the form "a polylogarithm times a power of √n"

`SoftOSqrtPow F i` says that `F n ≤ K (⌊log₂ n⌋ + 1)^e (⌊√n⌋ + 1)^i` for all `n ≥ 2`, for some
constants `K` and `e`.  In the notation of the paper this is `F(n) = Õ((√n)^i) = Õ(n^{i/2})`
(`SoftOSqrtPow.isPowPolylog`): the index 0 stands for a polylogarithm, 2 for `Õ(n)`, 3 for
`Õ(n^{3/2})`.

It is the calculus `Scale.SoftO` on the scale `sqrtScale`, which counts the powers of `⌊√n⌋ + 1` and
not those of `⌊log₂ n⌋ + 1`.  The logarithm of a function with such a bound is polylogarithmic
(`SoftOSqrtPow.natLog_comp`).  The tactic `growth_sqrt` proves a bound for an explicit expression
in `n`, `⌊√n⌋` and logarithms by following the expression, and no constant is ever written out.
-/

@[expose] public section

namespace ThreeSumApsp

/-- `⌊log₂ n⌋ + 1 ≤ 4 ln n` for `n ≥ 2`. -/
theorem natLog_succ_le {n : ℕ} (hn : 2 ≤ n) : ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ 4 * Real.log n := by
  have hhalf : 1 / 2 ≤ Real.log 2 := Real.one_half_lt_log_two.le
  have hlog2 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hfloor : Nat.log 2 n * Real.log 2 ≤ Real.log n :=
    calc Nat.log 2 n * Real.log 2 = Real.log ((2 ^ Nat.log 2 n : ℕ) : ℝ) := by
          rw [Nat.cast_pow, Real.log_pow, Nat.cast_two]
      _ ≤ Real.log n := Real.log_le_log (by positivity)
          (by exact_mod_cast Nat.pow_log_le_self 2 (by omega))
  have hmul := mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg (α := ℝ) (Nat.log 2 n))
  push_cast
  -- `⌊log₂ n⌋ ≤ 2 ⌊log₂ n⌋ ln 2 ≤ 2 ln n` and `1 ≤ 2 ln 2 ≤ 2 ln n`
  linarith [hmul, hfloor, hhalf, hlog2]

/-- `⌊√n⌋ + 1 ≤ 2 √n` for `n ≥ 1`. -/
theorem natSqrt_succ_le {n : ℕ} (hn : 1 ≤ n) : ((Nat.sqrt n + 1 : ℕ) : ℝ) ≤ 2 * √(n : ℝ) := by
  have hone : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  push_cast
  linarith [Real.nat_sqrt_le_real_sqrt (a := n), hone]

/-- The scale of the bounds `Õ(n^{i/2})`, for `n ≥ 2`: powers of `⌊√n⌋ + 1` are counted, powers of
`⌊log₂ n⌋ + 1` are not. -/
noncomputable def sqrtScale : Scale ℕ (Fin 1) where
  dom n := 2 ≤ n
  hidden n := (Nat.log 2 n + 1 : ℕ)
  base _ n := (Nat.sqrt n + 1 : ℕ)
  one_le_hidden _ _ := Nat.one_le_cast.2 (Nat.le_add_left 1 _)
  one_le_base _ _ _ := Nat.one_le_cast.2 (Nat.le_add_left 1 _)

/-- `F(n) ≤ K (⌊log₂ n⌋ + 1)^e (⌊√n⌋ + 1)^i` for all `n ≥ 2`, for some `K` and `e`. -/
abbrev SoftOSqrtPow (F : ℕ → ℕ) (i : ℕ) : Prop := sqrtScale.SoftO F ![i]

namespace SoftOSqrtPow

variable {F : ℕ → ℕ} {i : ℕ}

/-- The function `⌊log₂ n⌋` is a polylogarithm. -/
theorem natLog : SoftOSqrtPow (fun n => Nat.log 2 n) 0 :=
  (Scale.SoftO.of_le_hidden fun _ _ => Nat.cast_le.2 (Nat.le_succ _)).mono (by decide)

/-- The function `⌊√n⌋` has the first power of `√n`. -/
theorem natSqrt : SoftOSqrtPow (fun n => Nat.sqrt n) 1 :=
  (Scale.SoftO.of_le_base 0 fun _ _ => Nat.cast_le.2 (Nat.le_succ _)).mono (by decide)

/-- `n` itself is at most `(⌊√n⌋ + 1)²`. -/
theorem self : SoftOSqrtPow (fun n => n) 2 :=
  (by growth [natSqrt] : SoftOSqrtPow (fun n => (Nat.sqrt n + 1) ^ 2) 2).of_le fun n _ =>
    (Nat.lt_succ_sqrt n).le.trans (sq _).ge

/-- The logarithm of a function with such a bound is a polylogarithm. -/
theorem natLog_comp {e : Fin 1 → ℕ} (hF : sqrtScale.SoftO F e) :
    SoftOSqrtPow (fun n => Nat.log 2 (F n)) 0 := by
  refine (Scale.SoftO.log2 (fun _ n _ => ?_) hF).mono (by decide)
  have hsqrt : Nat.sqrt n + 1 ≤ 2 ^ (Nat.log 2 n + 1) := by
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
    have := Nat.sqrt_le_self n
    omega
  simp only [sqrtScale, Real.rpow_natCast]
  exact_mod_cast hsqrt

/-- In the notation of the paper: `F(n) = Õ(n^{i/2})`. -/
theorem isPowPolylog (hF : SoftOSqrtPow F i) {a : ℝ} (ha : a = i / 2) :
    IsPowPolylog (fun n => (F n : ℝ)) a := by
  obtain ⟨K, e, hK0, hK⟩ := hF.exists_le
  refine .of_abs_le (K * 4 ^ e * 2 ^ i) e 2 fun n hn => ?_
  have hsqrt : √(n : ℝ) ^ i = (n : ℝ) ^ a := by
    rw [ha, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    congr 1
    ring
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  calc (F n : ℝ)
      ≤ K * (((Nat.log 2 n + 1 : ℕ) : ℝ) ^ e * ((Nat.sqrt n + 1 : ℕ) : ℝ) ^ i) := by
        simpa [sqrtScale, Scale.mon] using hK n hn
    _ ≤ K * ((4 * Real.log n) ^ e * (2 * √(n : ℝ)) ^ i) := by
        gcongr
        exacts [natLog_succ_le hn, natSqrt_succ_le (by omega)]
    _ = K * 4 ^ e * 2 ^ i * ((n : ℝ) ^ a * Real.log n ^ e) := by
        rw [mul_pow, mul_pow, hsqrt]
        ring

end SoftOSqrtPow

/-- Proves `SoftOSqrtPow F i` as `growth` does.  The given facts bound the quantities that occur,
other than `n`, `⌊√n⌋` and binary logarithms. -/
macro "growth_sqrt" "[" hs:term,* "]" : tactic =>
  `(tactic| growth [SoftOSqrtPow.self, SoftOSqrtPow.natLog, SoftOSqrtPow.natSqrt,
    SoftOSqrtPow.natLog_comp, $hs,*])

end ThreeSumApsp

end
end

section

/-!
# Polynomially bounded needs

The need of a program is given by explicit expressions in the size n of the input and the bound U on
its numbers.  `PolyBounded F` says that F(n, U) is at most a polynomial in (n + 1)(U + 1).  It is
the calculus `ThreeSumApsp.Scale.SoftO` on the scale `polyScale`, and the tactic `growth_poly`
proves it by following the expression.

Three such functions make a polynomially bounded need (`PolyBounded.polyNeed`), and the need of a
solver that a host calls has three such parts (`PolyNeed.word`, `PolyNeed.cells`, `PolyNeed.depth`).
So the need of a host is polynomially bounded if the need of its solver is; the tactic `poly_need`
proves this from the definition of the need of the host.
-/

@[expose] public section

namespace Light

open ThreeSumApsp

/-! ## Upper bounds that are polynomial in (n + 1)(U + 1) -/

/-- The scale of the polynomial bounds in a size `n` and a bound `U`: powers of `(n + 1)(U + 1)` are
not counted, and there is no other quantity. -/
noncomputable def polyScale : Scale (ℕ × ℕ) (Fin 0) where
  dom _ := True
  hidden p := ((p.1 + 1) * (p.2 + 1) : ℕ)
  base i := i.elim0
  one_le_hidden p _ := Nat.one_le_cast.2 (Nat.mul_pos p.1.succ_pos p.2.succ_pos)
  one_le_base i := i.elim0

/-- `F(n, U) ≤ K ((n + 1)(U + 1))^e` for some `K` and `e`. -/
abbrev PolyBounded (F : ℕ → ℕ → ℕ) : Prop := polyScale.SoftO (fun p => F p.1 p.2) ![]

namespace PolyBounded

variable {F : ℕ → ℕ → ℕ}

/-- The size `n` is polynomially bounded. -/
theorem fst : PolyBounded (fun n _ => n) :=
  (Scale.SoftO.of_le_hidden fun p _ => Nat.cast_le.2 <|
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ p.2.succ_pos)).mono (by decide)

/-- The bound `U` is polynomially bounded. -/
theorem snd : PolyBounded (fun _ U => U) :=
  (Scale.SoftO.of_le_hidden fun p _ => Nat.cast_le.2 <|
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ p.1.succ_pos)).mono (by decide)

/-- A smaller function has the same bound. -/
theorem of_le {G : ℕ → ℕ → ℕ} (h : PolyBounded G) (hle : ∀ n U, F n U ≤ G n U) : PolyBounded F :=
  Scale.SoftO.of_le h fun _ _ => hle _ _

/-- The bound with natural numbers. -/
theorem exists_nat_le (h : PolyBounded F) :
    ∃ K e : ℕ, ∀ n U, F n U ≤ K * ((n + 1) * (U + 1)) ^ e := by
  obtain ⟨C, e, hC, hle⟩ := h.exists_le
  refine ⟨⌈C⌉₊, e, fun n U => ?_⟩
  have hceil : (F n U : ℝ) ≤ ⌈C⌉₊ * (((n + 1) * (U + 1) : ℕ) : ℝ) ^ e := by
    simpa [polyScale, Scale.mon] using (hle (n, U) trivial).trans
      (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by simp [polyScale, Scale.mon]; positivity))
  exact_mod_cast hceil

end PolyBounded

/-- Proves `PolyBounded F` as `growth` does.  The given facts bound the quantities that occur, other
than `n` and `U`.  A logarithm or a square root is bounded by its argument. -/
macro "growth_poly" "[" hs:term,* "]" : tactic =>
  `(tactic| growth [PolyBounded.fst, PolyBounded.snd, Scale.SoftO.log, Scale.SoftO.sqrt, $hs,*])

namespace PolyBounded

/-- A polynomial bound at polynomially bounded parameters. -/
theorem polyBound {A B : ℕ → ℕ → ℕ} (hA : PolyBounded A) (hB : PolyBounded B) (s k : ℕ) :
    PolyBounded (fun n U => polyBound s k [A n U, B n U]) :=
  of_le (G := fun n U => 2 ^ s * ((A n U + 1) * (B n U + 1)) ^ k) (by growth_poly [hA, hB])
    fun n U => by simp [Light.polyBound]

/-- Three polynomially bounded functions make a polynomially bounded need. -/
theorem polyNeed {need : ℕ → ℕ → Need} (hw : PolyBounded fun n U => (need n U).word)
    (hc : PolyBounded fun n U => (need n U).cells) (hd : PolyBounded fun n U => (need n U).depth) :
    PolyNeed need := by
  obtain ⟨K, e, hK⟩ := exists_nat_le (F := fun n U => (need n U).word + (need n U).cells +
    (need n U).depth) (by growth_poly [hw, hc, hd])
  refine ⟨Nat.size K, e, fun n U => ?_⟩
  have hsum := hK n U
  have hpoly : K * ((n + 1) * (U + 1)) ^ e ≤ Light.polyBound (Nat.size K) e [n, U] := by
    simp only [Light.polyBound, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    exact Nat.mul_le_mul_right _ (Nat.lt_size_self K).le
  exact ⟨by omega, by omega, by omega⟩

end PolyBounded

/-! ## The need of a solver that a host calls

A polynomially bounded need, at a size `A(n, U)` and a bound `B(n, U)` that are polynomially
bounded, has polynomially bounded parts. -/

namespace PolyNeed

variable {need : ℕ → ℕ → Need} {A B : ℕ × ℕ → ℕ} {a b : Fin 0 → ℕ}

private theorem part (h : PolyNeed need) (hA : polyScale.SoftO A a) (hB : polyScale.SoftO B b) :
    ∃ R : ℕ → ℕ → ℕ, PolyBounded R ∧ ∀ n U, (need (A (n, U)) (B (n, U))).word ≤ R n U ∧
      (need (A (n, U)) (B (n, U))).cells ≤ R n U ∧ (need (A (n, U)) (B (n, U))).depth ≤ R n U :=
  let ⟨s, k, hle⟩ := h
  ⟨_, PolyBounded.polyBound (A := fun n U => A (n, U)) (B := fun n U => B (n, U))
    (hA.mono isEmptyElim) (hB.mono isEmptyElim) s k, fun _ _ => hle _ _⟩

/-- The numbers of the solver. -/
theorem word (h : PolyNeed need) (hA : polyScale.SoftO A a) (hB : polyScale.SoftO B b) :
    polyScale.SoftO (fun p => (need (A p) (B p)).word) ![] :=
  let ⟨_, hR, hle⟩ := h.part hA hB
  Scale.SoftO.of_le hR fun p _ => (hle p.1 p.2).1

/-- The cells of the solver. -/
theorem cells (h : PolyNeed need) (hA : polyScale.SoftO A a) (hB : polyScale.SoftO B b) :
    polyScale.SoftO (fun p => (need (A p) (B p)).cells) ![] :=
  let ⟨_, hR, hle⟩ := h.part hA hB
  Scale.SoftO.of_le hR fun p _ => (hle p.1 p.2).2.1

/-- The depth of the calls of the solver. -/
theorem depth (h : PolyNeed need) (hA : polyScale.SoftO A a) (hB : polyScale.SoftO B b) :
    polyScale.SoftO (fun p => (need (A p) (B p)).depth) ![] :=
  let ⟨_, hR, hle⟩ := h.part hA hB
  Scale.SoftO.of_le hR fun p _ => (hle p.1 p.2).2.2

end PolyNeed

/-- Proves `PolyNeed need`, where `need` is a record of three explicit expressions: takes the three
parts out of the record and treats each as `growth_poly` does.  The given facts bound the quantities
that occur, other than `n` and `U`; for a solver whose need `r` occurs, with `hr : PolyNeed r`, they
are `hr.word`, `hr.cells` and `hr.depth`. -/
macro "poly_need" "[" hs:term,* "]" : tactic =>
  `(tactic| (refine PolyBounded.polyNeed ?_ ?_ ?_ <;> dsimp only <;> growth_poly [$hs,*]))

end Light

end
end

section

/-!
# Reading the answers of one instance and scanning for witnesses

Proof of Theorem 17: "For every query pair that the oracle accepts, scan the piece C_k of its
instance for a c with S(a,b,c) = 0 [...].  We stop as soon as a zero triangle is found."

scanPairs(out, qa, qb, w, f, ab, bc, ac, n, c0, len): for every query pair number `i < w` whose
answer `out[i]` is not 0, scan the piece `{c0, …, c0 + len - 1}` for a zero triangle through the
pair `(qa[i], qb[i])`, as long as none has been found (`f = 0`).  The result is the new value of `f`
(`scanPairs_spec`).  No scan is made after the first successful one, so the number of scans is at
most the number of failed scans plus one (`execsUpto_le`).
-/

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

variable {lim : Limits} {P : Program} {d : ℕ}

/-! ## The pure side -/

/-- Whether a zero triangle has been found before the pair number i; acc j: the answer for the pair
j is not 0; hit j: its scan succeeds. -/
def foundAt (acc hit : ℕ → Bool) (f : Bool) (i : ℕ) : Bool :=
  f || (List.range i).any fun j => acc j && hit j

/-- Whether the pair number i is scanned. -/
def execAt (acc hit : ℕ → Bool) (f : Bool) (i : ℕ) : Bool := acc i && !foundAt acc hit f i

/-- The number of scans among the first w pairs. -/
def execsUpto (acc hit : ℕ → Bool) (f : Bool) (w : ℕ) : ℕ :=
  ((List.range w).filter (execAt acc hit f)).length

/-- The number of accepted pairs among the first w whose scan would fail. -/
def failsUpto (acc hit : ℕ → Bool) (w : ℕ) : ℕ :=
  ((List.range w).filter fun i => acc i && !hit i).length

theorem foundAt_zero (acc hit : ℕ → Bool) (f : Bool) : foundAt acc hit f 0 = f := by simp [foundAt]

theorem foundAt_succ (acc hit : ℕ → Bool) (f : Bool) (i : ℕ) :
    foundAt acc hit f (i + 1) = (foundAt acc hit f i || (acc i && hit i)) := by
  simp [foundAt, List.range_succ, Bool.or_assoc]

theorem execsUpto_succ (acc hit : ℕ → Bool) (f : Bool) (w : ℕ) :
    execsUpto acc hit f (w + 1) =
      execsUpto acc hit f w + (if execAt acc hit f w then 1 else 0) := by
  simp only [execsUpto, List.range_succ, List.filter_append, List.length_append, List.filter_cons,
    List.filter_nil]
  split_ifs <;> rfl

theorem failsUpto_succ (acc hit : ℕ → Bool) (w : ℕ) :
    failsUpto acc hit (w + 1) = failsUpto acc hit w + (if acc w && !hit w then 1 else 0) := by
  simp only [failsUpto, List.range_succ, List.filter_append, List.length_append, List.filter_cons,
    List.filter_nil]
  split_ifs <;> rfl

/-- **All scans but one fail.** -/
theorem execsUpto_le (acc hit : ℕ → Bool) (f : Bool) (w : ℕ) :
    execsUpto acc hit f w + f.toNat ≤ failsUpto acc hit w + (foundAt acc hit f w).toNat := by
  induction w with
  | zero => simp [execsUpto, failsUpto, foundAt_zero]
  | succ w ih =>
    rw [execsUpto_succ, failsUpto_succ, foundAt_succ, execAt]
    rcases ha : acc w <;> rcases hh : hit w <;> rcases hf : foundAt acc hit f w <;>
      simp [hf] at ih ⊢ <;> omega

/-! ## The routine -/

namespace ScanPairs

/-- The locals of `scanPairs`.  The arguments: the addresses of the answers and of the rows and the
columns of the query pairs, their number `w`, the flag `f`, the addresses of the three arrays of
weights, `n`, and the first vertex and the number of vertices of the piece.  Then the counter. -/
abbrev Out : ℕ := 0
@[inherit_doc Out] abbrev Rows : ℕ := 1
@[inherit_doc Out] abbrev Cols : ℕ := 2
@[inherit_doc Out] abbrev Num : ℕ := 3
@[inherit_doc Out] abbrev Found : ℕ := 4
@[inherit_doc Out] abbrev AdrAB : ℕ := 5
@[inherit_doc Out] abbrev AdrBC : ℕ := 6
@[inherit_doc Out] abbrev AdrAC : ℕ := 7
@[inherit_doc Out] abbrev Size : ℕ := 8
@[inherit_doc Out] abbrev First : ℕ := 9
@[inherit_doc Out] abbrev Len : ℕ := 10
@[inherit_doc Out] abbrev Cnt : ℕ := 11

end ScanPairs

open ScanPairs in
/-- One query pair: if out[i] ≠ 0 and f = 0 then f := scan(ab, bc, ac, n, qa[i], qb[i], c0, len). -/
def scanPairsStep (pScan : ℕ) : Stmt :=
  .ite (M (v Out +' v Cnt) =' k 0) .skip
    (.ite (v Found =' k 0)
      (.call pScan [v AdrAB, v AdrBC, v AdrAC, v Size, M (v Rows +' v Cnt), M (v Cols +' v Cnt),
        v First, v Len] Found) .skip)

open ScanPairs in
/-- scanPairs(out, qa, qb, w, f, ab, bc, ac, n, c0, len); the parameter is the procedure number of
`scan`. -/
def scanPairsBody (pScan : ℕ) : Stmt :=
  .set Cnt (k 0) ;;
  .while (v Cnt <' v Num) (scanPairsStep pScan ;; .set Cnt (v Cnt +' k 1)) ;;
  .set 0 (v Found)

/-- The time for reading w answers. -/
def tAnswers (w : ℕ) : ℕ := 19 * w + 8

/-- The time of one scan of a piece of len vertices, with its call. -/
def tScanCall (len : ℕ) : ℕ := tScan len + 16

/-- The time of scanPairs, given the number of scans. -/
def tScanPairs (w len execs : ℕ) : ℕ := tAnswers w + tScanCall len * execs

/-- What `scanPairs` assumes about the answers of the solver and the `w` query pairs of an instance:
three arrays in the memory, and the query pairs are pairs of vertices. -/
structure Answers (lim : Limits) (μ : ℕ → ℤ) (out qa qb w n : ℕ) (OUT : List ℤ) (QA QB : List ℕ) :
    Prop where
  arrOUT : ListAt μ out OUT w lim.space
  arrQA : IndexAt μ qa QA w n lim.space
  arrQB : IndexAt μ qb QB w n lim.space
  w_lt : w < lim.space

section

variable {pScan : ℕ} {μ : ℕ → ℤ} {out qa qb w ab bc ac n c0 len U : ℕ} {OUT AB BC AC : List ℤ}
  {QA QB : List ℕ} {f : Bool}

/-- The answer for the query pair number `i` is not 0. -/
abbrev accOf (OUT : List ℤ) (i : ℕ) : Bool := decide (OUT.getD i 0 ≠ 0)

/-- The scan for the query pair number `i` succeeds. -/
abbrev hitOf (n : ℕ) (AB BC AC : List ℤ) (QA QB : List ℕ) (c0 len i : ℕ) : Bool :=
  scanHit n AB BC AC (QA.getD i 0) (QB.getD i 0) c0 len

/-- The state of `scanPairs` when `i` query pairs have been treated and the counter is `j`. -/
def scanPairsState (μ : ℕ → ℤ) (out qa qb w ab bc ac n c0 len : ℕ) (OUT AB BC AC : List ℤ)
    (QA QB : List ℕ) (f : Bool) (i j : ℕ) : State :=
  ⟨frame [out, qa, qb, w, bit (foundAt (accOf OUT) (hitOf n AB BC AC QA QB c0 len) f i), ab, bc, ac,
    n, c0, len, j], μ⟩

/-- One query pair: a scan is made if the pair is accepted and nothing has been found yet. -/
theorem scanPairsStep_spec (hp : P[pScan]? = some scanBody)
    (C : Weights lim μ ab bc ac n U AB BC AC) (A : Answers lim μ out qa qb w n OUT QA QB)
    (hd : d < lim.depth) (hc : c0 + len ≤ n) {i : ℕ} (hi : i < w) :
    Ends lim P d (scanPairsStep pScan)
      (scanPairsState μ out qa qb w ab bc ac n c0 len OUT AB BC AC QA QB f i i)
      (11 + if execAt (accOf OUT) (hitOf n AB BC AC QA QB c0 len) f i then tScanCall len else 0)
      (· = scanPairsState μ out qa qb w ab bc ac n c0 len OUT AB BC AC QA QB f (i + 1) i) := by
  light_facts C C.arrAB C.arrBC C.arrAC
  light_facts A A.arrOUT A.arrQA A.arrQB
  have hreadOUT := A.arrOUT.read hi
  have hreadQA := A.arrQA.read hi
  have hreadQB := A.arrQB.read hi
  have ha := A.arrQA.getD_lt hi
  have hb := A.arrQB.getD_lt hi
  unfold scanPairsStep scanPairsState
  rw [foundAt_succ, execAt, accOf, hitOf]
  -- The answer, the pair, and whether a zero triangle has been found before.
  generalize foundAt (accOf OUT) (hitOf n AB BC AC QA QB c0 len) f i = found
  generalize OUT.getD i 0 = answer at hreadOUT ⊢
  generalize QA.getD i 0 = a at hreadQA ha ⊢
  generalize QB.getD i 0 = b at hreadQB hb ⊢
  -- if out[i] = 0
  by_cases hz : answer = 0
  · exact Ends.iteLast (fun _ => Ends.skip (by simp [hz]))
      (fun h => absurd (by simp [hreadOUT, hz]) h) (by light_side)
  refine Ends.iteLast (fun h => absurd h (by simp [hreadOUT, hz])) (fun _ => ?_)
    (by light_side)
  -- if f = 0
  cases found
  · refine Ends.iteLast (fun _ => ?_) fun h => absurd (by simp [bit]) h
    -- f := scan(ab, bc, ac, n, qa[i], qb[i], c0, len)
    refine Ends.callTo (scan_meets hp C ha hb hc) ?_
      (by light_side [hreadQA, hreadQB])
      (hT := by simp [hz, tScanCall]; omega)
    rintro _ _ ⟨rfl, rfl⟩
    simp [hz, flag_eq_bit]
  · exact Ends.iteLast (fun h => absurd h (by simp [bit])) fun _ => Ends.skip (by simp)

/-- The time of the rounds, added up: 19 steps for each query pair, and the scans. -/
theorem sum_scanPairs_rounds (acc hit : ℕ → Bool) (f : Bool) (len w : ℕ) :
    ∑ i ∈ Finset.range w, (4 + (15 + if execAt acc hit f i then tScanCall len else 0))
      = 19 * w + tScanCall len * execsUpto acc hit f w := by
  induction w with
  | zero => simp [execsUpto]
  | succ w ih =>
    rw [Finset.sum_range_succ, ih, execsUpto_succ]
    split_ifs <;> ring

/-- **scanPairs** returns the new value of `f`; no cell changes; the time depends on the number of
scans that are made. -/
theorem scanPairs_spec (hp : P[pScan]? = some scanBody) (C : Weights lim μ ab bc ac n U AB BC AC)
    (A : Answers lim μ out qa qb w n OUT QA QB) (hd : d < lim.depth) (hc : c0 + len ≤ n) :
    Ends lim P d (scanPairsBody pScan) ⟨frame [out, qa, qb, w, bit f, ab, bc, ac, n, c0, len], μ⟩
      (tScanPairs w len (execsUpto (accOf OUT) (hitOf n AB BC AC QA QB c0 len) f w)) fun σ' =>
      σ'.loc 0 = bit (foundAt (accOf OUT) (hitOf n AB BC AC QA QB c0 len) f w) ∧ σ'.mem = μ := by
  light_facts C C.arrAB C.arrBC C.arrAC
  light_facts A A.arrOUT A.arrQA A.arrQB
  have hsum := sum_scanPairs_rounds (accOf OUT) (hitOf n AB BC AC QA QB c0 len) f len w
  unfold tScanPairs tAnswers
  -- i := 0
  light_set (0 : ℕ)
  -- while i < w
  refine Ends.next _ (Ends.while
    (fun i σ => σ = scanPairsState μ out qa qb w ab bc ac n c0 len OUT AB BC AC QA QB f i i) w
    (fun i => 15 + if execAt (accOf OUT) (hitOf n AB BC AC QA QB c0 len) f i then tScanCall len
      else 0) ?start ?round ?done) (by simp only [Cond.cost, Expr.cost, Nat.reduceAdd]; omega)
  case start => simp [scanPairsState, foundAt_zero]
  case round =>
    rintro i _ hi rfl
    refine ⟨by simp, by simp [scanPairsState]; omega, ?_⟩
    -- the query pair number i; then i := i + 1
    refine Ends.next _ ((scanPairsStep_spec hp C A hd hc hi).mono le_rfl ?_) (by omega)
    rintro _ rfl
    light_set (i + 1 : ℕ)
    exact by simp [scanPairsState]
  case done =>
    rintro _ rfl
    -- return f
    exact ⟨by simp, by simp [scanPairsState],
      Ends.setTo (bit (foundAt (accOf OUT) (hitOf n AB BC AC QA QB c0 len) f w)) ⟨rfl, rfl⟩
        (by simp) (by simp only [Cond.cost, Expr.cost, Nat.reduceAdd]; omega)⟩

end

end Light.Sec3

end
end

section

/-!
# All-edges Exact Triangle: reading the answers of one instance and marking pairs

The all-edges form of the scans of Theorem 17.  The host keeps an array of `n²` marks, one for each
pair `(a, b)`; the mark of `(a, b)` is set once a zero triangle through `(a, b)` has been found.

scanPairsAE(out, qa, qb, w, fl, ab, bc, ac, n, c0, len): for every query pair number `i < w` whose
answer `out[i]` is not 0 and whose pair `(qa[i], qb[i])` is not marked yet, scan the piece
`{c0, …, c0 + len - 1}` for a zero triangle through the pair, and store the result as its mark.

A scan that succeeds sets a mark that was not set before, so over the whole run there are at most
`n²` successful scans; a scan that fails is an accepted pair whose scan fails, as in Theorem 17.
-/

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

variable {lim : Limits} {P : Program} {d : ℕ}

/-! ## The pure side -/

/-- The marks after the first `i` query pairs, starting from the marks `g`: the place `pl j` of an
accepted query pair whose scan succeeds is marked. -/
def marksUpto (acc hit : ℕ → Bool) (pl : ℕ → ℕ) (g : ℕ → Bool) (i : ℕ) : ℕ → Bool :=
  fun q => g q || (List.range i).any fun j => acc j && hit j && decide (pl j = q)

/-- Whether the query pair number `i` is scanned: it is accepted and its place is not marked. -/
def aeExecAt (acc hit : ℕ → Bool) (pl : ℕ → ℕ) (g : ℕ → Bool) (i : ℕ) : Bool :=
  acc i && !marksUpto acc hit pl g i (pl i)

/-- The number of scans among the first `w` query pairs. -/
def aeExecsUpto (acc hit : ℕ → Bool) (pl : ℕ → ℕ) (g : ℕ → Bool) (w : ℕ) : ℕ :=
  ((List.range w).filter (aeExecAt acc hit pl g)).length

theorem marksUpto_zero (acc hit : ℕ → Bool) (pl : ℕ → ℕ) (g : ℕ → Bool) :
    marksUpto acc hit pl g 0 = g := by
  funext q
  simp [marksUpto]

theorem marksUpto_succ (acc hit : ℕ → Bool) (pl : ℕ → ℕ) (g : ℕ → Bool) (i q : ℕ) :
    marksUpto acc hit pl g (i + 1) q =
      (marksUpto acc hit pl g i q || (acc i && hit i && decide (pl i = q))) := by
  simp [marksUpto, List.range_succ, Bool.or_assoc]

theorem aeExecsUpto_succ (acc hit : ℕ → Bool) (pl : ℕ → ℕ) (g : ℕ → Bool) (w : ℕ) :
    aeExecsUpto acc hit pl g (w + 1) =
      aeExecsUpto acc hit pl g w + (if aeExecAt acc hit pl g w then 1 else 0) := by
  simp only [aeExecsUpto, List.range_succ, List.filter_append, List.length_append, List.filter_cons,
    List.filter_nil]
  split_ifs <;> rfl

/-- Marks are never removed. -/
theorem marksUpto_mono (acc hit : ℕ → Bool) (pl : ℕ → ℕ) (g : ℕ → Bool) (i q : ℕ)
    (h : g q = true) : marksUpto acc hit pl g i q = true := by
  simp [marksUpto, h]

/-- The number of marked places among the first `N`. -/
def markCount (N : ℕ) (g : ℕ → Bool) : ℕ := ((List.range N).filter g).length

theorem markCount_le (N : ℕ) (g : ℕ → Bool) : markCount N g ≤ N := by
  unfold markCount
  exact (List.length_filter_le _ _).trans (by simp)

/-- Setting a mark at a place `q < N` that was not marked adds one to the count. -/
theorem markCount_set {N q : ℕ} (hq : q < N) (g : ℕ → Bool) (hg : g q = false) :
    markCount N (fun r => g r || decide (q = r)) = markCount N g + 1 := by
  unfold markCount
  induction N with
  | zero => omega
  | succ N ih =>
    simp only [List.range_succ, List.filter_append, List.length_append, List.filter_cons,
      List.filter_nil]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hq with hlt | rfl
    · rw [ih hlt]
      have hne : ¬ q = N := by omega
      by_cases hgN : g N = true <;> simp [hgN, hne]
    · have hnot : ∀ r ∈ List.range q, (g r || decide (q = r)) = g r := by
        intro r hr
        have : ¬ q = r := by have := List.mem_range.1 hr; omega
        simp [this]
      rw [List.filter_congr hnot]
      simp [hg]

/-- **Scans are failures or new marks**: the number of scans among the first `w` query pairs, plus
the marks among the first `N` places before them, is at most the number of failed scans plus the
marks after them.  Places of the query pairs are below `N`. -/
theorem aeExecsUpto_le (acc hit : ℕ → Bool) (pl : ℕ → ℕ) (g : ℕ → Bool) (N w : ℕ)
    (hpl : ∀ i < w, pl i < N) :
    aeExecsUpto acc hit pl g w + markCount N g
      ≤ failsUpto acc hit w + markCount N (marksUpto acc hit pl g w) := by
  induction w with
  | zero => simp [aeExecsUpto, failsUpto, marksUpto_zero]
  | succ w ih =>
    have ih := ih fun i hi => hpl i (by omega)
    rw [aeExecsUpto_succ, failsUpto_succ]
    have hfun : marksUpto acc hit pl g (w + 1) =
        fun q => marksUpto acc hit pl g w q || (acc w && hit w && decide (pl w = q)) := by
      funext q
      exact marksUpto_succ acc hit pl g w q
    rw [hfun]
    unfold aeExecAt
    set G := marksUpto acc hit pl g w
    have hpw := hpl w (by omega)
    by_cases hb : (acc w && hit w) = true
    · have ha : acc w = true := by simp_all
      have hh : hit w = true := by simp_all
      by_cases hm : G (pl w) = true
      · have hsame : (fun q => G q || (acc w && hit w && decide (pl w = q))) = G := by
          funext q
          by_cases hq : pl w = q
          · subst hq; simp [hm]
          · simp [hq]
        rw [hsame]
        simp [ha, hh, hm]
        omega
      · have hm' : G (pl w) = false := by simpa using hm
        have hset := markCount_set hpw G hm'
        have hfun' : (fun q => G q || (acc w && hit w && decide (pl w = q))) =
            fun r => G r || decide (pl w = r) := by
          funext q; simp [ha, hh]
        rw [hfun', hset]
        simp [ha, hh, hm']
        omega
    · have hsame : (fun q => G q || (acc w && hit w && decide (pl w = q))) = G := by
        funext q
        simp only [Bool.not_eq_true] at hb
        simp [hb]
      rw [hsame]
      rcases ha : acc w <;> rcases hh : hit w <;> simp_all <;> split_ifs <;> omega

/-! ## The marks in the memory -/

/-- The memory `μ` with the `N` cells from `fl` holding the marks `g`. -/
def withMarks (μ : ℕ → ℤ) (fl N : ℕ) (g : ℕ → Bool) : ℕ → ℤ :=
  fun a => if fl ≤ a ∧ a < fl + N then bit (g (a - fl)) else μ a

theorem withMarks_out {μ : ℕ → ℤ} {fl N a : ℕ} (g : ℕ → Bool) (h : a < fl ∨ fl + N ≤ a) :
    withMarks μ fl N g a = μ a := by
  unfold withMarks
  rw [if_neg (by omega)]

theorem withMarks_in {μ : ℕ → ℤ} {fl N q : ℕ} (g : ℕ → Bool) (h : q < N) :
    withMarks μ fl N g (fl + q) = bit (g q) := by
  unfold withMarks
  rw [if_pos (by omega), Nat.add_sub_cancel_left]

/-- Writing the mark of a place. -/
theorem update_withMarks {μ : ℕ → ℤ} {fl N q : ℕ} (g : ℕ → Bool) (hq : q < N) (b : Bool) :
    Function.update (withMarks μ fl N g) (fl + q) (bit b) =
      withMarks μ fl N (fun r => if r = q then b else g r) := by
  funext a
  by_cases ha : a = fl + q
  · subst ha
    rw [Function.update_self, withMarks_in _ hq, if_pos rfl]
  · rw [Function.update_of_ne ha]
    unfold withMarks
    split_ifs with h
    · dsimp only; rw [if_neg (by omega)]
    · rfl

theorem bit_eq_zero_iff (b : Bool) : bit b = 0 ↔ b = false := by
  cases b <;> simp [bit]

/-! ## The routine -/

namespace ScanPairsAE

/-- The locals of `scanPairsAE`.  The arguments: the addresses of the answers and of the rows and
the columns of the query pairs, their number `w`, the address of the marks, the addresses of the
three arrays of weights, `n`, and the first vertex and the number of vertices of the piece.  Then
the counter, the place of the pair, and the result of a scan. -/
abbrev Out : ℕ := 0
@[inherit_doc Out] abbrev Rows : ℕ := 1
@[inherit_doc Out] abbrev Cols : ℕ := 2
@[inherit_doc Out] abbrev Num : ℕ := 3
@[inherit_doc Out] abbrev Fl : ℕ := 4
@[inherit_doc Out] abbrev AdrAB : ℕ := 5
@[inherit_doc Out] abbrev AdrBC : ℕ := 6
@[inherit_doc Out] abbrev AdrAC : ℕ := 7
@[inherit_doc Out] abbrev Size : ℕ := 8
@[inherit_doc Out] abbrev First : ℕ := 9
@[inherit_doc Out] abbrev Len : ℕ := 10
@[inherit_doc Out] abbrev Cnt : ℕ := 11
@[inherit_doc Out] abbrev Pl : ℕ := 12
@[inherit_doc Out] abbrev Res : ℕ := 13

end ScanPairsAE

open ScanPairsAE in
/-- One query pair: if out[i] ≠ 0 then pl := qa[i] n + qb[i]; if fl[pl] = 0 then
fl[pl] := scan(ab, bc, ac, n, qa[i], qb[i], c0, len). -/
def scanPairsAEStep (pScan : ℕ) : Stmt :=
  .ite (M (v Out +' v Cnt) =' k 0) .skip
    (.set Pl (M (v Rows +' v Cnt) *' v Size +' M (v Cols +' v Cnt)) ;;
      .ite (M (v Fl +' v Pl) =' k 0)
        (.call pScan [v AdrAB, v AdrBC, v AdrAC, v Size, M (v Rows +' v Cnt), M (v Cols +' v Cnt),
          v First, v Len] Res ;;
          .store (v Fl +' v Pl) (v Res))
        .skip)

open ScanPairsAE in
/-- scanPairsAE(out, qa, qb, w, fl, ab, bc, ac, n, c0, len); the parameter is the procedure number
of `scan`. -/
def scanPairsAEBody (pScan : ℕ) : Stmt :=
  .set Cnt (k 0) ;;
  .while (v Cnt <' v Num) (scanPairsAEStep pScan ;; .set Cnt (v Cnt +' k 1)) ;;
  .set 0 (k 0)

/-- The time of one round, given whether a scan is made. -/
def tAERound (len : ℕ) (exec : Bool) : ℕ := 60 + if exec then tScanCall len + 20 else 0

/-- The time for reading w answers and marks. -/
def tAEAnswers (w : ℕ) : ℕ := 70 * w + 8

/-- The time of scanPairsAE, given the number of scans. -/
def tScanPairsAE (w len execs : ℕ) : ℕ := tAEAnswers w + (tScanCall len + 20) * execs

section

variable {pScan : ℕ} {μ : ℕ → ℤ} {out qa qb w fl ab bc ac n c0 len U : ℕ} {OUT AB BC AC : List ℤ}
  {QA QB : List ℕ} {g : ℕ → Bool}

/-- The place of the query pair number `i`. -/
abbrev plOf (n : ℕ) (QA QB : List ℕ) (i : ℕ) : ℕ := QA.getD i 0 * n + QB.getD i 0

/-- What `scanPairsAE` assumes about where the arrays lie: everything it reads lies outside the
marks, and the marks lie in the memory. -/
structure MarksApart (lim : Limits) (fl out qa qb w ab bc ac n : ℕ) : Prop where
  out : Apart out w fl (n * n)
  qa : Apart qa w fl (n * n)
  qb : Apart qb w fl (n * n)
  ab : Apart ab (n * n) fl (n * n)
  bc : Apart bc (n * n) fl (n * n)
  ac : Apart ac (n * n) fl (n * n)
  space : fl + n * n ≤ lim.space

/-- The state of `scanPairsAE` when `i` query pairs have been treated and the counter is `j`. -/
def scanPairsAEState (μ : ℕ → ℤ) (out qa qb w fl ab bc ac n c0 len : ℕ) (OUT AB BC AC : List ℤ)
    (QA QB : List ℕ) (g : ℕ → Bool) (i j : ℕ) (pl r : ℤ) : State :=
  ⟨frame [out, qa, qb, w, fl, ab, bc, ac, n, c0, len, j, pl, r],
    withMarks μ fl (n * n)
      (marksUpto (accOf OUT) (hitOf n AB BC AC QA QB c0 len) (plOf n QA QB) g i)⟩

/-- The weights stand in the memory with marks. -/
theorem Weights.marked (C : Weights lim μ ab bc ac n U AB BC AC)
    (H : MarksApart lim fl out qa qb w ab bc ac n) (h : ℕ → Bool) :
    Weights lim (withMarks μ fl (n * n) h) ab bc ac n U AB BC AC := by
  light_facts C C.arrAB C.arrBC C.arrAC H
  have sAB : Seg (withMarks μ fl (n * n) h) ab AB := fun i hi => by
    rw [withMarks_out _ (by omega)]; exact C.arrAB.seg i hi
  have sBC : Seg (withMarks μ fl (n * n) h) bc BC := fun i hi => by
    rw [withMarks_out _ (by omega)]; exact C.arrBC.seg i hi
  have sAC : Seg (withMarks μ fl (n * n) h) ac AC := fun i hi => by
    rw [withMarks_out _ (by omega)]; exact C.arrAC.seg i hi
  exact ⟨C.hw, C.hU, { C.arrAB with seg := sAB }, { C.arrBC with seg := sBC },
    { C.arrAC with seg := sAC }⟩

/-- One query pair: a scan is made if the pair is accepted and not marked; its result becomes the
mark. -/
theorem scanPairsAEStep_spec (hp : P[pScan]? = some scanBody)
    (C : Weights lim μ ab bc ac n U AB BC AC) (A : Answers lim μ out qa qb w n OUT QA QB)
    (H : MarksApart lim fl out qa qb w ab bc ac n) (hd : d < lim.depth) (hc : c0 + len ≤ n)
    {i : ℕ} (hi : i < w) (pl r : ℤ) :
    Ends lim P d (scanPairsAEStep pScan)
      (scanPairsAEState μ out qa qb w fl ab bc ac n c0 len OUT AB BC AC QA QB g i i pl r)
      (tAERound len (aeExecAt (accOf OUT) (hitOf n AB BC AC QA QB c0 len) (plOf n QA QB) g i))
      (fun σ => ∃ pl' r' : ℤ,
        σ = scanPairsAEState μ out qa qb w fl ab bc ac n c0 len OUT AB BC AC QA QB g (i + 1) i
          pl' r') := by
  light_facts C C.arrAB C.arrBC C.arrAC
  light_facts A A.arrOUT A.arrQA A.arrQB
  light_facts H
  have hreadOUT := A.arrOUT.read hi
  have hreadQA := A.arrQA.read hi
  have hreadQB := A.arrQB.read hi
  have ha := A.arrQA.getD_lt hi
  have hb := A.arrQB.getD_lt hi
  have hlenOUT := A.arrOUT.len
  have hlenQA := A.arrQA.len
  have hlenQB := A.arrQB.len
  set G := marksUpto (accOf OUT) (hitOf n AB BC AC QA QB c0 len) (plOf n QA QB) g i with hG
  have hsucc : ∀ q, marksUpto (accOf OUT) (hitOf n AB BC AC QA QB c0 len) (plOf n QA QB) g (i + 1) q
      = (G q || (accOf OUT i && hitOf n AB BC AC QA QB c0 len i && decide (plOf n QA QB i = q))) :=
    marksUpto_succ _ _ _ _ i
  -- the memory with marks reads the same outside the marks
  have rOUT : withMarks μ fl (n * n) G (out + i) = OUT.getD i 0 := by
    rw [withMarks_out _ (by omega)]; exact hreadOUT
  have rQA : withMarks μ fl (n * n) G (qa + i) = (QA.getD i 0 : ℤ) := by
    rw [withMarks_out _ (by omega)]; exact hreadQA
  have rQB : withMarks μ fl (n * n) G (qb + i) = (QB.getD i 0 : ℤ) := by
    rw [withMarks_out _ (by omega)]; exact hreadQB
  have hpl : plOf n QA QB i < n * n := Nat.mul_add_lt_mul ha hb
  have rFL : withMarks μ fl (n * n) G (fl + plOf n QA QB i) = bit (G (plOf n QA QB i)) :=
    withMarks_in _ hpl
  unfold scanPairsAEStep scanPairsAEState tAERound aeExecAt
  rw [← hG]
  generalize hacc : accOf OUT i = acc at hsucc
  have haccv : acc = decide (OUT.getD i 0 ≠ 0) := hacc.symm
  generalize hans : OUT.getD i 0 = answer at rOUT haccv
  have hqv : ((QA.getD i 0 : ℕ) : ℤ) * (n : ℤ) + ((QB.getD i 0 : ℕ) : ℤ) = ((plOf n QA QB i : ℕ) : ℤ) := by
    push_cast; ring
  have hplspace : fl + plOf n QA QB i < lim.space := by omega
  generalize hpq : plOf n QA QB i = q at rFL hpl hsucc hqv hplspace ⊢
  -- if out[i] = 0
  by_cases hz : answer = 0
  · subst haccv
    have hsame : marksUpto (accOf OUT) (hitOf n AB BC AC QA QB c0 len) (plOf n QA QB) g (i + 1)
        = G := by funext q'; rw [hsucc]; simp [hz]
    refine Ends.iteLast (fun _ => Ends.skip ⟨pl, r, ?_⟩) (fun h => absurd ?_ h) (by light_side [rOUT])
    · rw [hsame]
    · simp [rOUT, hz]
  refine Ends.iteLast (fun h => absurd h (by simp [rOUT, hz])) (fun _ => ?_) (by light_side [rOUT])
  have hacc1 : acc = true := by simp [haccv, hz]
  rw [hacc1]
  -- pl := qa[i] n + qb[i]
  have hqv2 : ((QA[i]?.getD 0 : ℕ) : ℤ) * (n : ℤ) + ((QB[i]?.getD 0 : ℕ) : ℤ) = q := by
    simpa [List.getD_eq_getElem?_getD] using hqv
  have hqn : (0 : ℤ) ≤ ((QA[i]?.getD 0 : ℕ) : ℤ) * (n : ℤ) := by positivity
  have hqn2 : ((QA[i]?.getD 0 : ℕ) : ℤ) * (n : ℤ) ≤ q := by omega
  refine Ends.setToThen (q : ℤ) ?_ (by light_side [rQA, rQB, hqv, hqv2, hqn, hqn2])
  -- if fl[pl] = 0
  by_cases hm : G q = true
  · have hsame : marksUpto (accOf OUT) (hitOf n AB BC AC QA QB c0 len) (plOf n QA QB) g (i + 1)
        = G := by
      funext q'
      rw [hsucc]
      by_cases hq : q = q'
      · subst hq; simp [hm]
      · simp [hq]
    refine Ends.iteLast (fun h => absurd h ?_) (fun _ => Ends.skip ⟨q, r, ?_⟩) (by light_side)
    · simp [rFL, hm, bit]
    · simp [hsame, setLocal]
  · have hm' : G q = false := by simpa using hm
    refine Ends.iteLast (fun _ => ?_) (fun h => absurd (by simp [rFL, hm', bit]) h)
      (by light_side [rFL])
    -- res := scan(ab, bc, ac, n, qa[i], qb[i], c0, len)
    refine Ends.callToThen (scan_meets hp (C.marked H G) ha hb hc) ?_
      (by light_side [rQA, rQB]) (by omega)
      (by simp [hm', tScanCall]; omega)
    rintro _ _ ⟨rfl, rfl⟩
    -- fl[pl] := res
    refine Ends.storeTo (fl + q) (flag (scanHit n AB BC AC (QA.getD i 0) (QB.getD i 0) c0 len = true))
      ⟨q, flag (scanHit n AB BC AC (QA.getD i 0) (QB.getD i 0) c0 len = true), ?_⟩
      (by light_side) (by simp [hm', tScanCall]; omega)
    rw [flag_eq_bit, update_withMarks _ hpl]
    congr 2
    funext q'
    rw [hsucc]
    by_cases hq : q' = q
    · subst hq; simp [hm', hitOf, hacc1]
    · simp [hq, Ne.symm hq]


/-- The time of the rounds, added up. -/
theorem sum_scanPairsAE_rounds (acc hit : ℕ → Bool) (pl : ℕ → ℕ) (g : ℕ → Bool) (c a X w : ℕ) :
    ∑ i ∈ Finset.range w, (c + (a + if aeExecAt acc hit pl g i then X else 0))
      = (c + a) * w + X * aeExecsUpto acc hit pl g w := by
  induction w with
  | zero => simp [aeExecsUpto]
  | succ w ih =>
    rw [Finset.sum_range_succ, ih, aeExecsUpto_succ]
    split_ifs <;> ring

/-- **scanPairsAE** sets the marks of the accepted query pairs whose scans succeed; no other cell
changes; the time depends on the number of scans that are made. -/
theorem scanPairsAE_spec (hp : P[pScan]? = some scanBody) (C : Weights lim μ ab bc ac n U AB BC AC)
    (A : Answers lim μ out qa qb w n OUT QA QB) (H : MarksApart lim fl out qa qb w ab bc ac n)
    (hd : d < lim.depth) (hc : c0 + len ≤ n) :
    Ends lim P d (scanPairsAEBody pScan)
      ⟨frame [out, qa, qb, w, fl, ab, bc, ac, n, c0, len], withMarks μ fl (n * n) g⟩
      (tScanPairsAE w len (aeExecsUpto (accOf OUT) (hitOf n AB BC AC QA QB c0 len) (plOf n QA QB) g w))
      fun σ' => σ'.mem = withMarks μ fl (n * n)
        (marksUpto (accOf OUT) (hitOf n AB BC AC QA QB c0 len) (plOf n QA QB) g w) := by
  light_facts C C.arrAB C.arrBC C.arrAC
  light_facts A A.arrOUT A.arrQA A.arrQB
  unfold tScanPairsAE tAEAnswers
  -- i := 0
  light_set (0 : ℕ)
  have hsum := sum_scanPairsAE_rounds (accOf OUT) (hitOf n AB BC AC QA QB c0 len) (plOf n QA QB) g
    4 64 (tScanCall len + 20) w
  -- while i < w
  refine Ends.next _ (Ends.while
    (fun i σ => ∃ pl r : ℤ,
      σ = scanPairsAEState μ out qa qb w fl ab bc ac n c0 len OUT AB BC AC QA QB g i i pl r) w
    (fun i => 64 + if aeExecAt (accOf OUT) (hitOf n AB BC AC QA QB c0 len) (plOf n QA QB) g i
      then tScanCall len + 20 else 0) ?start ?round ?done)
    (by simp only [Cond.cost, Expr.cost, Nat.reduceAdd]; omega)
  case start =>
    refine ⟨0, 0, ?_⟩
    simp only [scanPairsAEState, marksUpto_zero]
    congr 1
    rw [← frame_append_zeros _ 2]
    simp [setLocal]
  case round =>
    rintro i _ hi ⟨pl, r, rfl⟩
    refine ⟨by simp, by simp [scanPairsAEState]; omega, ?_⟩
    -- the query pair number i; then i := i + 1
    refine Ends.next _ ((scanPairsAEStep_spec hp C A H hd hc hi pl r).mono le_rfl ?_)
      (by simp only [tAERound]; split_ifs <;> omega)
    rintro _ ⟨pl', r', rfl⟩
    light_set (i + 1 : ℕ) using tAERound
    exact ⟨pl', r', by simp [scanPairsAEState]⟩
  case done =>
    rintro _ ⟨pl, r, rfl⟩
    exact ⟨by simp, by simp [scanPairsAEState],
      Ends.setTo (0 : ℤ) rfl (by simp; omega) (by simp only [Cond.cost, Expr.cost, Nat.reduceAdd]; omega)⟩

end

end Light.Sec3

end
end

section

/-!
# The host of Theorem 17: the list of its instances, as pure data

Proof of Theorem 17, "For each chunk 𝒬 ⊆ W_ϱ and each piece C_k form the instance".  After the prime
has been chosen, the host runs one loop over all instances: instance number `t` belongs to the piece
number `t / chunkCount` of `C` and to the chunk number `t % chunkCount` of the table of chunks.
This file defines what the host writes (`matX`, `matY`, `WI`, `WJ`), what the solver answers
(`ans`), which query pairs are accepted and which scans succeed (`acc`, `hit`), and whether a zero
triangle has been found before instance `t` (`found`).  The class of a residue `ϱ < p` is the
paper's `W_ϱ`: the pairs `(a, b)` whose weight is congruent to `ϱ` modulo `p`.  The pairs are listed
class after class, in the order of the residues, and a chunk is a segment of a class.
-/

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

/-- The hypotheses of Theorem 17 on its parameters, in natural numbers: "Let 16 ≤ D ≤ n, and let
1 ≤ g ≤ √D be an integer." -/
structure BigCase (n D g : ℕ) : Prop where
  sixteen_le : 16 ≤ D
  le_n : D ≤ n
  one_le_g : 1 ≤ g
  g_le_sqrt : g ≤ Nat.sqrt D

/-- The data on which the loop over the instances depends. -/
structure HostData : Type where
  /-- The number of vertices of each part. -/
  n : ℕ
  /-- The bound on the number of middle vertices of an instance of Lop-AE-SparseTri, that is, the
  inner dimension of its matrices `X` and `Y`. -/
  D : ℕ
  /-- The prime. -/
  p : ℕ
  /-- The number of vertices of a piece of `C`. -/
  q : ℕ
  /-- The largest number of query pairs of an instance. -/
  cap : ℕ
  /-- The weights of the edges `(a, b)`, row by row. -/
  AB : List ℤ
  /-- The weights of the edges `(b, c)`, row by row. -/
  BC : List ℤ
  /-- The weights of the edges `(a, c)`, row by row. -/
  AC : List ℤ

namespace HostData

variable (X : HostData)

/-- The residues modulo `p` of the weights of the edges `(a, b)`. -/
def RAB : List ℕ := residList X.p X.AB
/-- The residues modulo `p` of the weights of the edges `(b, c)`. -/
def RBC : List ℕ := residList X.p X.BC
/-- The residues modulo `p` of the weights of the edges `(a, c)`. -/
def RAC : List ℕ := residList X.p X.AC
/-- The rows `a` of all pairs `(a, b)`, class after class. -/
def QI : List ℕ := queryRows X.n X.p X.RAB
/-- The columns `b` of all pairs `(a, b)`, class after class. -/
def QJ : List ℕ := queryCols X.n X.p X.RAB
/-- The table of the chunks. -/
def CT : List Chunk := chunkTab X.n X.p X.cap X.RAB
/-- The number of chunks. -/
def chunkCount : ℕ := X.CT.length
/-- The number of pieces. -/
def h : ℕ := X.n ⌈/⌉ X.q
/-- The number of instances. -/
def m : ℕ := X.h * X.chunkCount

/-- The first vertex of the piece of instance t. -/
def c0 (t : ℕ) : ℕ := t / X.chunkCount * X.q
/-- The number of vertices of the piece of instance t. -/
def len (t : ℕ) : ℕ := min X.q (X.n - X.c0 t)
/-- The chunk of instance t. -/
def chunk (t : ℕ) : Chunk := X.CT.getD (t % X.chunkCount) ⟨0, 0, 0⟩
/-- The residue `ϱ` of the chunk of instance t. -/
def rho (t : ℕ) : ℕ := (X.chunk t).residue
/-- The first place of the chunk of instance t in the list of all pairs. -/
def lo (t : ℕ) : ℕ := (X.chunk t).start
/-- The number of query pairs of instance t. -/
def w (t : ℕ) : ℕ := (X.chunk t).len

/-- The matrix `X` of instance t. -/
def matX (t : ℕ) : List ℤ := xList X.n X.D X.p (X.c0 t) (X.len t) (X.rho t) X.RAC
/-- The matrix `Y` of instance t. -/
def matY (t : ℕ) : List ℤ := yList X.n X.D X.p (X.c0 t) (X.len t) X.RBC
/-- The rows of the query pairs of instance t. -/
def WI (t : ℕ) : List ℕ := (X.QI.drop (X.lo t)).take (X.w t)
/-- The columns of the query pairs of instance t. -/
def WJ (t : ℕ) : List ℕ := (X.QJ.drop (X.lo t)).take (X.w t)

/-- The answers of a solver of Lop-AE-SparseTri to instance t. -/
def ans (t : ℕ) : List ℤ :=
  (thinOut X.n X.D (X.matX t) (X.matY t) (X.WI t) (X.WJ t)).map fun v => if v = 0 then 0 else 1

/-- The query pair number i of instance t is accepted. -/
def acc (t i : ℕ) : Bool := decide ((X.ans t).getD i 0 ≠ 0)
/-- The scan for the query pair number i of instance t succeeds. -/
def hit (t i : ℕ) : Bool :=
  scanHit X.n X.AB X.BC X.AC ((X.WI t).getD i 0) ((X.WJ t).getD i 0) (X.c0 t) (X.len t)

/-- A zero triangle has been found before instance t. -/
def found : ℕ → Bool
  | 0 => false
  | t + 1 => foundAt (X.acc t) (X.hit t) (found t) (X.w t)

/-- The number of scans made for instance t. -/
def execs (t : ℕ) : ℕ := execsUpto (X.acc t) (X.hit t) (X.found t) (X.w t)
/-- The number of accepted query pairs of instance t whose scan fails or would fail. -/
def fails (t : ℕ) : ℕ := failsUpto (X.acc t) (X.hit t) (X.w t)

end HostData

end Light.Sec3

end
end

section

/-!
# The parameters of Theorems 17 and 19 in integer arithmetic

The proof of Theorem 19 chooses `D` and `g` as rounded real powers of `n`: "Let D be the largest
power of four with D ≤ n^{1/18}, […] and let g := ⌈D^{1/36}⌉" on the route through Theorem 5, and
"Let D := ⌊n^{1/18}⌋ and g := ⌈D^{0.0315}⌉" on the route through Corollary 26.  The reduction of
Theorem 17 cuts each residue class into chunks of at most `n²/√D` query pairs and splits `C` into
pieces of at most `⌈s/g⌉` vertices, where `s = ⌊√D⌋`.  A program finds all these numbers by
operations on natural numbers.

* `rootFloor e t` is `⌊t^{1/e}⌋` and `rootCeil e t` is `⌈t^{1/e}⌉` (`floor_rpow_inv`,
  `ceil_rpow_inv`); they are characterised by `x ≤ rootFloor e t ↔ x^e ≤ t` (`le_rootFloor_iff`) and
  `rootCeil e t ≤ g ↔ t ≤ g^e` (`rootCeil_le_iff`).
* The four functions `paramD₅Nat`, `paramG₅Nat`, `paramD₂₆Nat`, `paramG₂₆Nat` are the parameters
  of the proof of Theorem 19 (`paramD₅Nat_eq`, `paramG₅Nat_eq`, `paramD₂₆Nat_eq`, `paramG₂₆Nat_eq`);
  they are at least 1 and at most `n` or `D` (`paramD₂₆Nat_le`, `paramG₅Nat_le`, `paramG₂₆Nat_le`).
* The sizes of the proof of Theorem 17: `⌊n²/√D⌋ = ⌊√(n⁴/D)⌋` (`queryCapNat_eq`), `s` is the integer
  square root (`sOf_eq_sqrt`), and the rounded quotients are `a ⌈/⌉ b` (`pieceSizeNat_eq`,
  `numPiecesNat_eq`, `numChunks_eq`).  The middle part `C_k × ℤ_p` of an instance has at most `D`
  vertices (`pieceSize_mul_le`).
-/

@[expose] public section

namespace ThreeSumApsp.Spec

/-! ## Roots, rounded down and up -/

/-- The greatest `x ≤ t` with `x^e ≤ t`: `⌊t^{1/e}⌋` for `e ≥ 1`. -/
def rootFloor (e t : ℕ) : ℕ := Nat.findGreatest (fun x => x ^ e ≤ t) t

/-- The least `g` with `g^e ≥ t`, for `t ≥ 1` and `e ≥ 1`: `⌈t^{1/e}⌉`. -/
def rootCeil (e t : ℕ) : ℕ := Nat.findGreatest (fun g => g ^ e < t) t + 1

/-- The power of `rootFloor e t` does not exceed `t`. -/
theorem rootFloor_pow_le {e : ℕ} (he : e ≠ 0) (t : ℕ) : rootFloor e t ^ e ≤ t :=
  Nat.findGreatest_spec (P := fun x => x ^ e ≤ t) (Nat.zero_le t) (by simp [he])

/-- `rootFloor e t` is the greatest `x` with `x^e ≤ t`. -/
theorem le_rootFloor {e : ℕ} (he : e ≠ 0) {t x : ℕ} (h : x ^ e ≤ t) : x ≤ rootFloor e t :=
  Nat.le_findGreatest ((Nat.le_self_pow he x).trans h) h

/-- The characterisation of `rootFloor` by which a program finds it. -/
theorem le_rootFloor_iff {e : ℕ} (he : e ≠ 0) {t x : ℕ} : x ≤ rootFloor e t ↔ x ^ e ≤ t :=
  ⟨fun h => (Nat.pow_le_pow_left h e).trans (rootFloor_pow_le he t), le_rootFloor he⟩

/-- `rootFloor e t` is `⌊t^{1/e}⌋`. -/
theorem floor_rpow_inv {e : ℕ} (he : e ≠ 0) (t : ℕ) :
    ⌊(t : ℝ) ^ ((e : ℝ)⁻¹)⌋₊ = rootFloor e t := by
  refine eq_of_forall_le_iff fun x => ?_
  rw [Nat.le_floor_iff (by positivity), Real.natCast_le_rpow_inv_iff he, le_rootFloor_iff he]

/-- The power of `rootCeil e t` reaches `t`. -/
theorem le_rootCeil_pow {e : ℕ} (he : e ≠ 0) (t : ℕ) : t ≤ rootCeil e t ^ e := by
  unfold rootCeil
  set G := Nat.findGreatest (fun g => g ^ e < t) t
  rcases Nat.lt_or_ge t (G + 1) with h | h
  · exact h.le.trans (Nat.le_self_pow he _)
  · exact not_lt.1 (Nat.findGreatest_is_greatest (P := fun g => g ^ e < t) (Nat.lt_succ_self G) h)

/-- `rootCeil e t` is the least `g` with `t ≤ g^e`, for `t ≥ 1`. -/
theorem rootCeil_le {e : ℕ} (he : e ≠ 0) {t g : ℕ} (ht : 1 ≤ t) (h : t ≤ g ^ e) :
    rootCeil e t ≤ g := by
  have hspec : Nat.findGreatest (fun g => g ^ e < t) t ^ e < t :=
    Nat.findGreatest_spec (P := fun g => g ^ e < t) (Nat.zero_le t)
      (show 0 ^ e < t by rw [zero_pow he]; exact ht)
  exact lt_of_pow_lt_pow_left₀ e (Nat.zero_le g) (hspec.trans_le h)

/-- The characterisation of `rootCeil` by which a program finds it. -/
theorem rootCeil_le_iff {e : ℕ} (he : e ≠ 0) {t g : ℕ} (ht : 1 ≤ t) :
    rootCeil e t ≤ g ↔ t ≤ g ^ e :=
  ⟨fun h => (le_rootCeil_pow he t).trans (Nat.pow_le_pow_left h e), rootCeil_le he ht⟩

/-- `rootCeil e t` is `⌈t^{1/e}⌉`, for `t ≥ 1`. -/
theorem ceil_rpow_inv {e : ℕ} (he : e ≠ 0) {t : ℕ} (ht : 1 ≤ t) :
    ⌈(t : ℝ) ^ ((e : ℝ)⁻¹)⌉₊ = rootCeil e t := by
  refine eq_of_forall_ge_iff fun g => ?_
  rw [Nat.ceil_le, Real.rpow_inv_le_natCast_iff he, rootCeil_le_iff he ht]

/-! ## The parameters of the proof of Theorem 19 -/

/-- "Let D be the largest power of four with D ≤ n^{1/18}". -/
def paramD₅Nat (n : ℕ) : ℕ := 4 ^ Nat.findGreatest (fun k => (4 ^ k) ^ 18 ≤ n) n

/-- "and let g := ⌈D^{1/36}⌉". -/
def paramG₅Nat (D : ℕ) : ℕ := rootCeil 36 D

/-- "Let D := ⌊n^{1/18}⌋". -/
def paramD₂₆Nat (n : ℕ) : ℕ := rootFloor 18 n

/-- "and g := ⌈D^{0.0315}⌉": the least `g` with `g^2000 ≥ D^63`. -/
def paramG₂₆Nat (D : ℕ) : ℕ := rootCeil 2000 (D ^ 63)

/-- `⌊n^{1/18}⌋`, with the exponent as the paper writes it. -/
private theorem floor_rpow_one_div (n : ℕ) : ⌊(n : ℝ) ^ (1 / 18 : ℝ)⌋₊ = rootFloor 18 n := by
  rw [← floor_rpow_inv (by norm_num)]
  norm_num

/-- "Let D := ⌊n^{1/18}⌋". -/
theorem paramD₂₆Nat_eq (n : ℕ) : paramD₂₆Nat n = paramD₂₆ n := (floor_rpow_one_div n).symm

/-- `⌊n^{1/18}⌋ ≤ n`. -/
theorem paramD₂₆Nat_le (n : ℕ) : paramD₂₆Nat n ≤ n := Nat.findGreatest_le n

/-- `⌊n^{1/18}⌋ ≥ 1` for `n ≥ 1`. -/
theorem one_le_paramD₂₆Nat {n : ℕ} (hn : 1 ≤ n) : 1 ≤ paramD₂₆Nat n :=
  le_rootFloor (by norm_num) (by simpa using hn)

/-- The greatest `k` with `(4^k)^18 ≤ n` is `⌊log₄ ⌊n^{1/18}⌋⌋`. -/
theorem findGreatest_four_pow (n : ℕ) :
    Nat.findGreatest (fun k => (4 ^ k) ^ 18 ≤ n) n = Nat.log 4 (rootFloor 18 n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [rootFloor]
  have hroot : rootFloor 18 n ≠ 0 := Nat.one_le_iff_ne_zero.1 (one_le_paramD₂₆Nat hn)
  have hiff : ∀ k, (4 ^ k) ^ 18 ≤ n ↔ k ≤ Nat.log 4 (rootFloor 18 n) := fun k => by
    rw [← le_rootFloor_iff (by norm_num), Nat.le_log_iff_pow_le (by norm_num) hroot]
  refine le_antisymm ?_ (Nat.le_findGreatest ?_ ((hiff _).2 le_rfl))
  · -- the greatest `k` satisfies the condition
    rw [← hiff]
    exact Nat.findGreatest_spec (P := fun k => (4 ^ k) ^ 18 ≤ n) (Nat.zero_le n)
      (show (4 ^ 0) ^ 18 ≤ n by rw [pow_zero, one_pow]; exact hn)
  · -- the logarithm lies within the range `≤ n` of the search
    calc Nat.log 4 (rootFloor 18 n) ≤ rootFloor 18 n := Nat.log_le_self _ _
      _ ≤ rootFloor 18 n ^ 18 := Nat.le_self_pow (by norm_num) _
      _ ≤ n := rootFloor_pow_le (by norm_num) n

/-- "Let D be the largest power of four with D ≤ n^{1/18}". -/
theorem paramD₅Nat_eq (n : ℕ) : paramD₅Nat n = paramD₅ n := by
  rw [paramD₅Nat, paramD₅, floor_rpow_one_div, findGreatest_four_pow]

/-- A power of four is at least 1. -/
theorem one_le_paramD₅Nat (n : ℕ) : 1 ≤ paramD₅Nat n := Nat.one_le_pow _ _ (by norm_num)

/-- The largest power of four below `n^{1/18}` is at most `⌊n^{1/18}⌋`. -/
theorem paramD₅Nat_le_paramD₂₆Nat {n : ℕ} (hn : 1 ≤ n) : paramD₅Nat n ≤ paramD₂₆Nat n := by
  rw [paramD₅Nat, findGreatest_four_pow]
  exact Nat.pow_log_le_self 4 (Nat.one_le_iff_ne_zero.1 (one_le_paramD₂₆Nat hn))

/-- "and let g := ⌈D^{1/36}⌉". -/
theorem paramG₅Nat_eq (n : ℕ) : paramG₅Nat (paramD₅ n) = paramG₅ n := by
  rw [paramG₅Nat, paramG₅, ← ceil_rpow_inv (by norm_num) (paramD₅Nat_eq n ▸ one_le_paramD₅Nat n)]
  norm_num

/-- "and g := ⌈D^{0.0315}⌉". -/
theorem paramG₂₆Nat_eq {n : ℕ} (hn : 1 ≤ n) : paramG₂₆Nat (paramD₂₆ n) = paramG₂₆ n := by
  have hD : 1 ≤ paramD₂₆ n := paramD₂₆Nat_eq n ▸ one_le_paramD₂₆Nat hn
  rw [paramG₂₆Nat, paramG₂₆, ← ceil_rpow_inv (by norm_num) (Nat.one_le_pow _ _ hD)]
  congr 1
  push_cast
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

/-- `⌈D^{1/36}⌉ ≤ D`. -/
theorem paramG₅Nat_le {D : ℕ} (hD : 1 ≤ D) : paramG₅Nat D ≤ D :=
  rootCeil_le (by norm_num) hD (Nat.le_self_pow (by norm_num) D)

/-- `⌈D^{0.0315}⌉ ≤ D`. -/
theorem paramG₂₆Nat_le {D : ℕ} (hD : 1 ≤ D) : paramG₂₆Nat D ≤ D :=
  rootCeil_le (by norm_num) (Nat.one_le_pow _ _ hD) (pow_le_pow_right₀ hD (by norm_num))

/-! ## The sizes of the instances of the proof of Theorem 17 -/

/-- `⌊n²/√D⌋`, the largest number of query pairs of an instance. -/
def queryCapNat (n D : ℕ) : ℕ := Nat.sqrt (n ^ 4 / D)

/-- The number of vertices `⌈s/g⌉` of a piece of `C`, with `s = ⌊√D⌋`. -/
def pieceSizeNat (D g : ℕ) : ℕ := Nat.sqrt D ⌈/⌉ g

/-- The number of pieces. -/
def numPiecesNat (n D g : ℕ) : ℕ := n ⌈/⌉ pieceSizeNat D g

/-- `queryCapNat n D` is `⌊n²/√D⌋`: both are the greatest `c` with `c² D ≤ n⁴`. -/
theorem queryCapNat_eq (n : ℕ) {D : ℕ} (hD : 1 ≤ D) : queryCapNat n D = queryCap n D := by
  refine (eq_of_forall_le_iff fun c => ?_).symm
  have hs : 0 < Real.sqrt D := Real.sqrt_pos.mpr (Nat.cast_pos.2 hD)
  rw [queryCap, Nat.le_floor_iff (by positivity), le_div_iff₀ hs, queryCapNat, Nat.le_sqrt',
    Nat.le_div_iff_mul_le hD, ← sq_le_sq₀ (by positivity) (by positivity), mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg D), ← pow_mul]
  exact_mod_cast Iff.rfl

/-- The test by which a program finds `queryCapNat n D`: `c + 1 ≤ ⌊n²/√D⌋` if and only if
`(c + 1)² D ≤ n⁴`. -/
theorem queryCapNat_succ_le_iff {n D : ℕ} (hD : 1 ≤ D) (c : ℕ) :
    c + 1 ≤ queryCapNat n D ↔ (c + 1) * (c + 1) * D ≤ n ^ 4 := by
  unfold queryCapNat
  rw [Nat.le_sqrt, Nat.le_div_iff_mul_le (by omega)]

/-- The largest number that this test forms. -/
theorem queryCapNat_succ_sq_mul_le {n D : ℕ} (hD : 1 ≤ D) :
    (queryCapNat n D + 1) * (queryCapNat n D + 1) * D ≤ 4 * n ^ 4 + D := by
  rcases Nat.eq_zero_or_pos (queryCapNat n D) with h | h
  · rw [h]
    omega
  · obtain ⟨c, hc⟩ : ∃ c, queryCapNat n D = c + 1 := ⟨queryCapNat n D - 1, by omega⟩
    have hle := (queryCapNat_succ_le_iff hD c).1 hc.ge
    rw [hc]
    calc (c + 1 + 1) * (c + 1 + 1) * D ≤ (2 * (c + 1)) * (2 * (c + 1)) * D :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
      _ = 4 * ((c + 1) * (c + 1) * D) := by ring
      _ ≤ 4 * n ^ 4 + D := by omega

/-- `s = ⌊√D⌋` is the integer square root. -/
theorem sOf_eq_sqrt (D : ℕ) : sOf D = Nat.sqrt D := Real.nat_floor_real_sqrt_eq_nat_sqrt

/-- `pieceSizeNat D g` is the number `⌈s/g⌉` of vertices of a piece, where `s = ⌊√D⌋`. -/
theorem pieceSizeNat_eq (D : ℕ) {g : ℕ} (hg : 1 ≤ g) : pieceSizeNat D g = pieceSize D g := by
  rw [pieceSize, Nat.ceil_div_eq_ceilDiv _ hg, sOf_eq_sqrt]
  rfl

/-- `numPiecesNat n D g` is the number of pieces. -/
theorem numPiecesNat_eq (n D : ℕ) {g : ℕ} (hg : 1 ≤ g) (h : 1 ≤ pieceSize D g) :
    numPiecesNat n D g = numPieces n D g := by
  rw [numPiecesNat, pieceSizeNat_eq D hg, numPieces, Nat.ceil_div_eq_ceilDiv _ h]

/-- The number of chunks of a set of pairs in integer arithmetic. -/
theorem numChunks_eq {n : ℕ} (S : Finset (Fin n × Fin n)) {cap : ℕ} (hcap : 1 ≤ cap) :
    numChunks S cap = S.card ⌈/⌉ cap := by
  rw [numChunks, Nat.ceil_div_eq_ceilDiv _ hcap]

/-- A piece has at least one vertex, and the middle part `C_k × ℤ_p` of an instance has at most `D`
vertices. -/
theorem pieceSize_mul_le {D g p : ℕ} (hD : 16 ≤ D) (hg : 1 ≤ g) (hp : p ∈ primesInRange D) :
    1 ≤ pieceSize D g ∧ pieceSize D g * p ≤ D := by
  rw [primesInRange_eq, List.mem_toFinset] at hp
  have hs : 4 ≤ Nat.sqrt D := Nat.le_sqrt'.2 (by omega)
  rw [← pieceSizeNat_eq D hg]
  refine ⟨(Nat.lt_ceilDiv_iff hg).2 (by omega), ?_⟩
  calc pieceSizeNat D g * p ≤ Nat.sqrt D * Nat.sqrt D :=
        Nat.mul_le_mul ((Nat.ceilDiv_le_iff hg).2 (Nat.le_mul_of_pos_right _ hg))
          (le_sqrt_of_mem_primesList hp)
    _ ≤ D := Nat.sqrt_le D

end ThreeSumApsp.Spec

end
end

section

/-!
# The host of Theorem 17: what is true of the list of its instances

Proof of Theorem 17.  A `HostData` describes the instances that the host forms after the prime has
been chosen, the answers of the solver, and the scans.  This file proves, without any program in
sight:

* the instances are well formed: pieces, chunks, query pairs and matrices have the sizes that the
  solver asks for (`Valid.piece_le`, `Valid.lo_add_le`, `Valid.length_WI`, `length_matX`, …);
* the query pair number `i` of instance `t` is `(rowOf t i, colOf t i)`, read off its place
  `a n + b` (`getD_WI`, `getD_WJ`), which is the entry at position `lo t + i` of the list of all
  pairs; every pair meets every vertex of `C` in some instance (`Valid.exists_query`);
* a query pair `(a, b)` is accepted if and only if the piece has a vertex `c` with `p ∣ S(a,b,c)`,
  where `S(a,b,c) = w(a,b) + w(b,c) + w(a,c)` is `sumAt` (`acc_iff`), and its scan succeeds if and
  only if the piece has a `c` with `S(a,b,c) = 0` (`hit_iff`);
* a zero triangle is found if and only if there is one (`found_m`; for the reduction on finite sets,
  of which `theorem_17` speaks, the same sentence is `TriangleInstance.exists_mem_acceptedPairs`,
  and neither proof uses the other);
* all scans but one fail (`sum_execs_le`);
* the parameters of Theorem 17 give valid data (`valid_of_params`).
-/

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

namespace HostData

/-- What is assumed about the data: positive sizes, a piece with its labels fits into the middle
part, and three lists of `n²` weights. -/
structure Valid (X : HostData) : Prop where
  n_pos : 1 ≤ X.n
  p_pos : 1 ≤ X.p
  q_pos : 1 ≤ X.q
  cap_pos : 1 ≤ X.cap
  qp_le : X.q * X.p ≤ X.D
  lenAB : X.AB.length = X.n * X.n
  lenBC : X.BC.length = X.n * X.n
  lenAC : X.AC.length = X.n * X.n

variable {X : HostData}

/-! ## Residues, pieces and chunks -/

/-- The prime is not 0. -/
theorem Valid.p_ne (hv : X.Valid) : X.p ≠ 0 := Nat.ne_of_gt hv.p_pos

/-- All residues are below `p`. -/
theorem Valid.rab_lt (hv : X.Valid) (i : ℕ) : X.RAB.getD i 0 < X.p := by
  rw [RAB, getD_residList]
  exact resid_lt hv.p_ne _

/-- The list of all pairs has `n²` entries. -/
theorem Valid.length_sortedIdx (hv : X.Valid) : (sortedIdx X.n X.p X.RAB).length = X.n * X.n := by
  rw [length_sortedIdx_eq, classStart_eq_sq fun i _ => hv.rab_lt i]

/-- The number `t / chunkCount` of the piece of an instance `t < m` is below the number of pieces.
-/
theorem div_chunkCount_lt {t : ℕ} (ht : t < X.m) : t / X.chunkCount < X.h :=
  Nat.div_lt_of_lt_mul' ht

/-- The number `t % chunkCount` of the chunk of an instance `t < m` is below the number of chunks.
-/
theorem mod_chunkCount_lt {t : ℕ} (ht : t < X.m) : t % X.chunkCount < X.chunkCount :=
  Nat.mod_lt_of_lt_mul ht

/-- The chunk of an instance is an entry of the table of the chunks. -/
theorem chunk_mem {t : ℕ} (ht : t < X.m) : X.chunk t ∈ chunkTab X.n X.p X.cap X.RAB := by
  rw [chunk, List.getD_eq_getElem _ _ (mod_chunkCount_lt ht)]
  exact List.getElem_mem _

/-- The residue of a chunk is below `p`; a chunk has between 1 and `cap` pairs, and it ends within
the list of all pairs. -/
theorem Valid.chunk_entry (hv : X.Valid) {t : ℕ} (ht : t < X.m) :
    (X.chunk t).Fits X.n X.p X.cap :=
  chunkTab_entry hv.cap_pos (fun i _ => hv.rab_lt i) (chunk_mem ht)

/-- The residue of a chunk is below `p`. -/
theorem Valid.rho_lt (hv : X.Valid) {t : ℕ} (ht : t < X.m) : X.rho t < X.p :=
  (hv.chunk_entry ht).residue_lt

/-- A chunk has at most `cap` pairs. -/
theorem w_le_cap (X : HostData) {t : ℕ} (ht : t < X.m) : X.w t ≤ X.cap := by
  obtain ⟨rho, -, i, -, h⟩ := (mem_chunkTab _).1 (chunk_mem ht)
  rw [w, h]
  exact Nat.min_le_left _ _

/-- A chunk ends within the list of all pairs. -/
theorem Valid.lo_add_le (hv : X.Valid) {t : ℕ} (ht : t < X.m) : X.lo t + X.w t ≤ X.n * X.n :=
  (hv.chunk_entry ht).end_le

/-- A piece starts below `n`. -/
theorem Valid.c0_lt (hv : X.Valid) {t : ℕ} (ht : t < X.m) : X.c0 t < X.n :=
  (Nat.lt_ceilDiv_iff hv.q_pos).1 (div_chunkCount_lt ht)

/-- A piece has at most `q` vertices. -/
theorem len_le (X : HostData) (t : ℕ) : X.len t ≤ X.q := Nat.min_le_left _ _

/-- A piece ends within `C`. -/
theorem Valid.piece_le (hv : X.Valid) {t : ℕ} (ht : t < X.m) : X.c0 t + X.len t ≤ X.n := by
  have := hv.c0_lt ht
  rw [len]
  omega

/-- A piece with its labels fits into the middle part. -/
theorem Valid.len_mul_le (hv : X.Valid) (t : ℕ) : X.len t * X.p ≤ X.D :=
  (Nat.mul_le_mul_right _ (X.len_le t)).trans hv.qp_le

/-! ## The query pairs of an instance -/

/-- The place `a n + b` of the query pair `(a, b)` number `i` of instance `t`: the entry at position
`lo t + i` of the list of all pairs. -/
def place (X : HostData) (t i : ℕ) : ℕ := (sortedIdx X.n X.p X.RAB).getD (X.lo t + i) 0

/-- The vertex `a` of the query pair number `i` of instance `t`. -/
def rowOf (X : HostData) (t i : ℕ) : ℕ := X.place t i / X.n

/-- The vertex `b` of the query pair number `i` of instance `t`. -/
def colOf (X : HostData) (t i : ℕ) : ℕ := X.place t i % X.n

/-- The rows of the query pairs, as the host lists them. -/
theorem getD_WI {t i : ℕ} (hi : i < X.w t) : (X.WI t).getD i 0 = X.rowOf t i := by
  rw [WI, List.getD_take_of_lt _ hi, List.getD_drop, QI, queryRows, rowOf, place]
  simpa using List.getD_map (l := sortedIdx X.n X.p X.RAB) (d := 0) (n := X.lo t + i) (· / X.n)

/-- The columns of the query pairs, as the host lists them. -/
theorem getD_WJ {t i : ℕ} (hi : i < X.w t) : (X.WJ t).getD i 0 = X.colOf t i := by
  rw [WJ, List.getD_take_of_lt _ hi, List.getD_drop, QJ, queryCols, colOf, place]
  simpa using List.getD_map (l := sortedIdx X.n X.p X.RAB) (d := 0) (n := X.lo t + i) (· % X.n)

/-- A place is below `n²`. -/
theorem Valid.place_lt (hv : X.Valid) {t i : ℕ} (ht : t < X.m) (hi : i < X.w t) :
    X.place t i < X.n * X.n := by
  have hend := hv.lo_add_le ht
  have hlen := hv.length_sortedIdx
  rw [place, List.getD_eq_getElem _ _ (by omega)]
  exact lt_of_mem_sortedIdx (List.getElem_mem _)

/-- The row of a query pair is a vertex of `A`. -/
theorem Valid.rowOf_lt (hv : X.Valid) {t i : ℕ} (ht : t < X.m) (hi : i < X.w t) :
    X.rowOf t i < X.n := Nat.div_lt_of_lt_mul' (hv.place_lt ht hi)

/-- The column of a query pair is a vertex of `B`. -/
theorem Valid.colOf_lt (hv : X.Valid) {t i : ℕ} (ht : t < X.m) (hi : i < X.w t) :
    X.colOf t i < X.n := Nat.mod_lt_of_lt_mul (hv.place_lt ht hi)

/-- The pair gives the place back. -/
theorem rowOf_mul_add_colOf (X : HostData) (t i : ℕ) :
    X.rowOf t i * X.n + X.colOf t i = X.place t i := Nat.div_add_mod' _ _

/-- The weight `w(a,b)` of a query pair has the residue of its chunk. -/
theorem Valid.rab_place (hv : X.Valid) {t i : ℕ} (ht : t < X.m) (hi : i < X.w t) :
    X.RAB.getD (X.place t i) 0 = X.rho t := chunkTab_class hv.cap_pos (chunk_mem ht) hi

/-- The query pairs of an instance, from the places. -/
theorem zip_eq (X : HostData) (t : ℕ) :
    (X.WI t).zip (X.WJ t) =
      (((sortedIdx X.n X.p X.RAB).drop (X.lo t)).take (X.w t)).map fun s => (s / X.n, s % X.n) := by
  rw [WI, WJ, QI, QJ, queryRows, queryCols, ← List.map_drop, ← List.map_drop, ← List.map_take,
    ← List.map_take, List.zip_map']

/-- No query pair is listed twice. -/
theorem nodup_zip (X : HostData) (t : ℕ) : ((X.WI t).zip (X.WJ t)).Nodup := by
  rw [zip_eq]
  refine (((sortedIdx_nodup X.n X.p X.RAB).sublist (List.drop_sublist _ _)).sublist
    (List.take_sublist _ _)).map fun s s' h => ?_
  simp only [Prod.mk.injEq] at h
  rw [← Nat.div_add_mod s X.n, ← Nat.div_add_mod s' X.n, h.1, h.2]

/-- The rows of the query pairs are vertices of `A`. -/
theorem lt_of_mem_WI {t a : ℕ} (ha : a ∈ X.WI t) : a < X.n := by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 (List.mem_of_mem_drop (List.mem_of_mem_take ha))
  exact Nat.div_lt_of_lt_mul' (lt_of_mem_sortedIdx hs)

/-- The columns of the query pairs are vertices of `B`. -/
theorem lt_of_mem_WJ {t b : ℕ} (hb : b ∈ X.WJ t) : b < X.n := by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 (List.mem_of_mem_drop (List.mem_of_mem_take hb))
  exact Nat.mod_lt_of_lt_mul (lt_of_mem_sortedIdx hs)

/-- The list of the rows of all pairs has `n²` entries. -/
theorem Valid.length_QI (hv : X.Valid) : X.QI.length = X.n * X.n := by
  rw [QI, queryRows, List.length_map, hv.length_sortedIdx]

/-- The list of the columns of all pairs has `n²` entries. -/
theorem Valid.length_QJ (hv : X.Valid) : X.QJ.length = X.n * X.n := by
  rw [QJ, queryCols, List.length_map, hv.length_sortedIdx]

/-- An instance lists the row of each of its query pairs. -/
theorem Valid.length_WI (hv : X.Valid) {t : ℕ} (ht : t < X.m) : (X.WI t).length = X.w t := by
  have := hv.lo_add_le ht
  rw [WI, List.length_take, List.length_drop, hv.length_QI]
  omega

/-- An instance lists the column of each of its query pairs. -/
theorem Valid.length_WJ (hv : X.Valid) {t : ℕ} (ht : t < X.m) : (X.WJ t).length = X.w t := by
  have := hv.lo_add_le ht
  rw [WJ, List.length_take, List.length_drop, hv.length_QJ]
  omega

/-! ## The two matrices of an instance -/

/-- The matrix `X` has `n` rows and `D` columns. -/
theorem length_matX (X : HostData) (t : ℕ) : (X.matX t).length = X.n * X.D := by simp [matX, xList]

/-- The matrix `Y` has `D` rows and `n` columns. -/
theorem length_matY (X : HostData) (t : ℕ) : (X.matY t).length = X.D * X.n := by simp [matY, yList]

/-- The entries of `X` are 0 and 1. -/
theorem matX_zero_or_one (X : HostData) (t : ℕ) : ∀ e ∈ X.matX t, e = 0 ∨ e = 1 := by
  intro e he
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
  exact (ite_eq_or_eq _ _ _).symm

/-- The entries of `Y` are 0 and 1. -/
theorem matY_zero_or_one (X : HostData) (t : ℕ) : ∀ e ∈ X.matY t, e = 0 ∨ e = 1 := by
  intro e he
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
  exact (ite_eq_or_eq _ _ _).symm

/-- Every place stands at some position of the list of all pairs. -/
theorem Valid.exists_getD_sortedIdx (hv : X.Valid) {s : ℕ} (hs : s < X.n * X.n) :
    ∃ j < X.n * X.n, (sortedIdx X.n X.p X.RAB).getD j 0 = s := by
  have hmem : s ∈ sortedIdx X.n X.p X.RAB :=
    List.mem_flatMap.2 ⟨X.RAB.getD s 0, List.mem_range.2 (hv.rab_lt s), mem_classIdx.2 ⟨hs, rfl⟩⟩
  obtain ⟨j, hj, hjs⟩ := List.getElem_of_mem hmem
  exact ⟨j, hv.length_sortedIdx ▸ hj, (List.getD_eq_getElem _ _ hj).trans hjs⟩

/-- Proof of Theorem 17, "its c lies in some piece": every pair `(a, b)` is a query pair of an
instance whose piece contains a given vertex `c`. -/
theorem Valid.exists_query (hv : X.Valid) {a b c : ℕ} (ha : a < X.n) (hb : b < X.n)
    (hc : c < X.n) :
    ∃ t < X.m, ∃ i < X.w t,
      X.rowOf t i = a ∧ X.colOf t i = b ∧ ∃ c' < X.len t, X.c0 t + c' = c := by
  -- The position `j` of the pair in the list of all pairs, and the chunk `k` of that position.
  obtain ⟨j, hj, hplace⟩ := hv.exists_getD_sortedIdx (Nat.mul_add_lt_mul ha hb)
  obtain ⟨y, hy, hlo, hhi⟩ := chunkTab_cover hv.cap_pos (fun i _ => hv.rab_lt i) hj
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
  -- The instance of that chunk and of the piece of `c`.
  have hpiece : c / X.q < X.h :=
    (Nat.lt_ceilDiv_iff hv.q_pos).2 (lt_of_le_of_lt (Nat.div_mul_le_self c X.q) hc)
  obtain ⟨t, ht, hdiv, hmod⟩ : ∃ t < X.m, t / X.chunkCount = c / X.q ∧ t % X.chunkCount = k :=
    ⟨_, Nat.mul_add_lt_mul hpiece hk, Nat.mul_add_div_of_lt hk, Nat.mul_add_mod_of_lt hk⟩
  have hentry : X.chunk t = (chunkTab X.n X.p X.cap X.RAB)[k] := by
    rw [chunk, hmod]
    exact List.getD_eq_getElem _ _ hk
  have hlo' : X.lo t ≤ j := by rw [lo, hentry]; exact hlo
  have hhi' : j < X.lo t + X.w t := by rw [lo, w, hentry]; exact hhi
  have hpair : X.place t (j - X.lo t) = a * X.n + b := by
    rw [place, Nat.add_sub_cancel' hlo', hplace]
  have hdivmod := Nat.div_add_mod' c X.q
  refine ⟨t, ht, j - X.lo t, by omega, ?_, ?_, c % X.q, ?_, ?_⟩
  · rw [rowOf, hpair, Nat.mul_add_div_of_lt hb]
  · rw [colOf, hpair, Nat.mul_add_mod_of_lt hb]
  · have := Nat.mod_lt c hv.q_pos
    rw [len, c0, hdiv]
    omega
  · rw [c0, hdiv, hdivmod]

/-! ## Acceptance -/

/-- The weight `S(a,b,c) = w(a,b) + w(b,c) + w(a,c)` of the triangle `(a, b, c)`, read from the
three lists. -/
def sumAt (X : HostData) (a b c : ℕ) : ℤ :=
  X.AB.getD (a * X.n + b) 0 + X.BC.getD (b * X.n + c) 0 + X.AC.getD (a * X.n + c) 0

/-- A sum of numbers that are 0 or 1 is not 0 if and only if one of them is 1. -/
private theorem sum_ne_zero_iff (f : ℕ → ℤ) (N : ℕ) (h01 : ∀ k < N, f k = 0 ∨ f k = 1) :
    ((List.range N).map f).sum ≠ 0 ↔ ∃ k < N, f k = 1 := by
  have hnonneg : ∀ k ∈ Finset.range N, 0 ≤ f k := fun k hk => by
    rcases h01 k (Finset.mem_range.1 hk) with h | h <;> omega
  rw [List.sum_map_range, Ne, Finset.sum_eq_zero_iff_of_nonneg hnonneg]
  constructor
  · intro hne
    by_contra hnone
    exact hne fun k hk => (h01 k (Finset.mem_range.1 hk)).resolve_right
      fun hone => hnone ⟨k, Finset.mem_range.1 hk, hone⟩
  · rintro ⟨k, hk, hone⟩ hall
    have := hall k (Finset.mem_range.2 hk)
    omega

/-- Proof of Theorem 17: "the condition S(a,b,c) ≡ 0 (mod p) has become the equality w(a,c) + ϱ ≡
−w(b,c) of a label of (a,c) and a label of (b,c)".  Here `wAC`, `wAB` and `wBC` are the three
weights, and `ϱ` is the residue of `wAB`. -/
private theorem labels_eq_iff {p : ℕ} (hp : p ≠ 0) (wAC wAB wBC : ℤ) :
    (resid p wAC + resid p wAB) % p = (p - resid p wBC) % p ↔ (p : ℤ) ∣ wAB + wBC + wAC := by
  have hleft : ((resid p wAC + resid p wAB : ℕ) : ℤ) ≡ wAC + wAB [ZMOD (p : ℤ)] := by
    push_cast
    rw [resid_cast hp, resid_cast hp]
    exact (Int.mod_modEq wAC p).add (Int.mod_modEq wAB p)
  have hright : ((p - resid p wBC : ℕ) : ℤ) ≡ -wBC [ZMOD (p : ℤ)] := by
    rw [Nat.cast_sub (resid_lt hp wBC).le, resid_cast hp]
    simpa using (Int.modEq_zero_iff_dvd.2 (dvd_refl (p : ℤ))).sub (Int.mod_modEq wBC p)
  have hiff : wAC + wAB ≡ -wBC [ZMOD (p : ℤ)] ↔ (p : ℤ) ∣ wAB + wBC + wAC := by
    rw [Int.modEq_iff_dvd, ← dvd_neg, show -(-wBC - (wAC + wAB)) = wAB + wBC + wAC by ring]
  rw [← hiff, ← Nat.ModEq, ← Int.natCast_modEq_iff]
  exact ⟨fun h => (hleft.symm.trans h).trans hright, fun h => (hleft.trans h).trans hright.symm⟩

/-- An entry of the matrix `X` of an instance. -/
private theorem getD_xList {n D p c0 len rho : ℕ} {RAC : List ℕ} {a k : ℕ} (ha : a < n)
    (hk : k < D) :
    (xList n D p c0 len rho RAC).getD (a * D + k) 0 =
      if k / p < len ∧ k % p = (RAC.getD (a * n + c0 + k / p) 0 + rho) % p then 1 else 0 := by
  rw [xList, List.getD_map_range _ (Nat.mul_add_lt_mul ha hk), Nat.mul_add_mod_of_lt hk,
    Nat.mul_add_div_of_lt hk]

/-- An entry of the matrix `Y` of an instance. -/
private theorem getD_yList {n D p c0 len : ℕ} {RBC : List ℕ} {b k : ℕ} (hb : b < n) (hk : k < D) :
    (yList n D p c0 len RBC).getD (k * n + b) 0 =
      if k / p < len ∧ k % p = (p - RBC.getD (b * n + c0 + k / p) 0) % p then 1 else 0 := by
  rw [yList, List.getD_map_range _ (Nat.mul_add_lt_mul hk hb), Nat.mul_add_mod_of_lt hb,
    Nat.mul_add_div_of_lt hb]

/-- The entry `(XY)[a, b]` of an instance is not 0 if and only if the labels of `a` and `b` agree at
some vertex of the piece. -/
private theorem thinEntry_ne_zero_iff {n D p c0 len rho : ℕ} {RAC RBC : List ℕ} {a b : ℕ}
    (hp : p ≠ 0) (hlen : len * p ≤ D) (ha : a < n) (hb : b < n) :
    thinEntry n D (xList n D p c0 len rho RAC) (yList n D p c0 len RBC) a b ≠ 0 ↔
      ∃ c < len,
        (RAC.getD (a * n + c0 + c) 0 + rho) % p = (p - RBC.getD (b * n + c0 + c) 0) % p := by
  rw [thinEntry, sum_ne_zero_iff]
  · constructor
    · -- The column `k` is the middle vertex `(c, σ)` with `c = k / p` and `σ = k % p`.
      rintro ⟨k, hk, hone⟩
      rw [getD_xList ha hk, getD_yList hb hk] at hone
      split_ifs at hone with hX hY
      · exact ⟨k / p, hX.1, hX.2.symm.trans hY.2⟩
      all_goals simp at hone
    · -- The middle vertex `(c, σ)` with the common label `σ` is the column `c p + σ`.
      rintro ⟨c, hc, hlabel⟩
      have hσ : (RAC.getD (a * n + c0 + c) 0 + rho) % p < p := Nat.mod_lt _ (Nat.pos_of_ne_zero hp)
      have hk := (Nat.mul_add_lt_mul hc hσ).trans_le hlen
      refine ⟨_, hk, ?_⟩
      rw [getD_xList ha hk, getD_yList hb hk, Nat.mul_add_div_of_lt hσ, Nat.mul_add_mod_of_lt hσ,
        if_pos ⟨hc, rfl⟩, if_pos ⟨hc, hlabel⟩, mul_one]
  · intro k hk
    rw [getD_xList ha hk, getD_yList hb hk]
    split_ifs <;> simp

/-- The answer of the solver for a query pair: 1 if `(XY)[a, b] ≠ 0`, and 0 otherwise. -/
theorem Valid.getD_ans (hv : X.Valid) {t i : ℕ} (ht : t < X.m) (hi : i < X.w t) :
    (X.ans t).getD i 0 =
      if thinEntry X.n X.D (X.matX t) (X.matY t) (X.rowOf t i) (X.colOf t i) = 0 then 0 else 1 := by
  have hiI : i < (X.WI t).length := by rw [hv.length_WI ht]; exact hi
  have hiJ : i < (X.WJ t).length := by rw [hv.length_WJ ht]; exact hi
  have hzip : i < ((X.WI t).zip (X.WJ t)).length := by rw [List.length_zip]; omega
  rw [← getD_WI hi, ← getD_WJ hi, ans, thinOut, List.getD_eq_getElem _ _ (by simpa using hzip),
    List.getElem_map, List.getElem_map, List.getElem_zip, List.getD_eq_getElem _ _ hiI,
    List.getD_eq_getElem _ _ hiJ]

/-- Proof of Theorem 17: "a query pair (a,b) ∈ 𝒬 has a common neighbor if and only if some c ∈ C_k
has S(a,b,c) ≡ 0 (mod p)". -/
theorem acc_iff (hv : X.Valid) {t i : ℕ} (ht : t < X.m) (hi : i < X.w t) :
    X.acc t i = true ↔
      ∃ c < X.len t, (X.p : ℤ) ∣ X.sumAt (X.rowOf t i) (X.colOf t i) (X.c0 t + c) := by
  have hentry : X.acc t i = true ↔
      thinEntry X.n X.D (X.matX t) (X.matY t) (X.rowOf t i) (X.colOf t i) ≠ 0 := by
    rw [acc, decide_eq_true_eq, hv.getD_ans ht hi]
    split_ifs with h <;> simp [h]
  rw [hentry, matX, matY, thinEntry_ne_zero_iff hv.p_ne (hv.len_mul_le t) (hv.rowOf_lt ht hi)
    (hv.colOf_lt ht hi)]
  refine exists_congr fun c => and_congr_right fun _ => ?_
  rw [RAC, RBC, getD_residList, getD_residList, ← hv.rab_place ht hi, RAB, getD_residList,
    labels_eq_iff hv.p_ne, ← rowOf_mul_add_colOf, sumAt, Nat.add_assoc, Nat.add_assoc]

/-- Proof of Theorem 17, "scan the piece C_k of its instance for a c with S(a,b,c) = 0": when the
scan succeeds.
-/
theorem hit_iff {t i : ℕ} (hi : i < X.w t) :
    X.hit t i = true ↔ ∃ c < X.len t, X.sumAt (X.rowOf t i) (X.colOf t i) (X.c0 t + c) = 0 := by
  rw [hit, getD_WI hi, getD_WJ hi]
  simp [scanHit, sumAt, Nat.add_assoc]

/-! ## Correctness -/

/-- Brute force finds a zero triangle if and only if there is one. -/
private theorem hasZero_iff_sumAt (X : HostData) :
    hasZero X.n X.AB X.BC X.AC = true ↔ ∃ a < X.n, ∃ b < X.n, ∃ c < X.n, X.sumAt a b c = 0 := by
  simp [hasZero, scanHit, sumAt]

/-- A zero triangle has been found before instance `T` if and only if some accepted query pair of an
earlier instance has a successful scan. -/
theorem found_iff (X : HostData) (T : ℕ) :
    X.found T = true ↔ ∃ t < T, ∃ i < X.w t, X.acc t i = true ∧ X.hit t i = true := by
  induction T with
  | zero => simp [found]
  | succ T ih =>
    rw [found, foundAt, Bool.or_eq_true, ih, List.any_eq_true]
    constructor
    · rintro (⟨t, ht, h⟩ | ⟨i, hi, h⟩)
      · exact ⟨t, by omega, h⟩
      · exact ⟨T, by omega, i, List.mem_range.1 hi, Bool.and_eq_true _ _ ▸ h⟩
    · rintro ⟨t, ht, i, hi, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 ht with hlt | rfl
      · exact Or.inl ⟨t, hlt, i, hi, h⟩
      · exact Or.inr ⟨i, List.mem_range.2 hi, by rw [Bool.and_eq_true]; exact h⟩

/-- Proof of Theorem 17: "A zero triangle is always found, since its c lies in some piece and makes
the oracle accept its pair."  After all instances a zero triangle has been found if and only if
there is one.
-/
theorem found_m (hv : X.Valid) : X.found X.m = hasZero X.n X.AB X.BC X.AC := by
  rw [Bool.eq_iff_iff, found_iff, hasZero_iff_sumAt]
  constructor
  · rintro ⟨t, ht, i, hi, -, hhit⟩
    obtain ⟨c, hc, hzero⟩ := (hit_iff hi).1 hhit
    have hpiece := hv.piece_le ht
    exact ⟨_, hv.rowOf_lt ht hi, _, hv.colOf_lt ht hi, _, by omega, hzero⟩
  · rintro ⟨a, ha, b, hb, c, hc, hzero⟩
    obtain ⟨t, ht, i, hi, rfl, rfl, c', hc', rfl⟩ := hv.exists_query ha hb hc
    exact ⟨t, ht, i, hi, (acc_iff hv ht hi).2 ⟨c', hc', hzero ▸ dvd_zero _⟩,
      (hit_iff hi).2 ⟨c', hc', hzero⟩⟩

/-- Proof of Theorem 17: "We stop as soon as a zero triangle is found", so all scans but one fail.
-/
theorem sum_execs_le (X : HostData) :
    ∑ t ∈ Finset.range X.m, X.execs t ≤ ∑ t ∈ Finset.range X.m, X.fails t + 1 := by
  have key : ∀ T, ∑ t ∈ Finset.range T, X.execs t
      ≤ ∑ t ∈ Finset.range T, X.fails t + (X.found T).toNat := by
    intro T
    induction T with
    | zero => simp
    | succ T ih =>
      have hstep : X.execs T + (X.found T).toNat ≤ X.fails T + (X.found (T + 1)).toNat :=
        execsUpto_le (X.acc T) (X.hit T) (X.found T) (X.w T)
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      omega
  have hone : (X.found X.m).toNat ≤ 1 := Bool.toNat_le _
  have := key X.m
  omega

/-- The parameters of Theorem 17 give valid data. -/
theorem valid_of_params {n D g p : ℕ} {AB BC AC : List ℤ} (h : BigCase n D g)
    (hp : p ∈ primesInRange D) (lenAB : AB.length = n * n) (lenBC : BC.length = n * n)
    (lenAC : AC.length = n * n) :
    (⟨n, D, p, pieceSizeNat D g, queryCapNat n D, AB, BC, AC⟩ : HostData).Valid where
  n_pos := le_trans (by norm_num) (h.sixteen_le.trans h.le_n)
  p_pos := (mem_primesInRange.mp hp).1.one_le
  q_pos := by
    simp only
    rw [pieceSizeNat_eq D h.one_le_g]
    exact (pieceSize_mul_le h.sixteen_le h.one_le_g hp).1
  cap_pos := by
    have hD := h.sixteen_le
    have hDn := h.le_n
    simp only
    rw [queryCapNat, Nat.le_sqrt, Nat.le_div_iff_mul_le (by omega)]
    have : n ≤ n ^ 4 := Nat.le_self_pow (by norm_num) n
    omega
  qp_le := by
    simp only
    rw [pieceSizeNat_eq D h.one_le_g]
    exact (pieceSize_mul_le h.sixteen_le h.one_le_g hp).2
  lenAB := lenAB
  lenBC := lenBC
  lenAC := lenAC

end HostData

end Light.Sec3

end
end

section

/-!
# Cutting a set of pairs into chunks

Corollary 15 splits the query pairs "into sets of at most n²/√D query pairs", and the proof of
Theorem 17 cuts each set `W_ϱ` "into chunks of at most n²/√D query pairs".  In both, the chunk
number `j` of `S` holds the pairs of `S` whose rank in row-major order, divided by `cap`, is `j`.

* A chunk has at most `cap` pairs (`card_chunk_le`), because different pairs of `S` have different
  ranks (`rankIn_injOn`).
* The first `⌈|S|/cap⌉` chunks cover `S` (`biUnion_chunk`).
* In both uses `cap = ⌊n²/√D⌋`, which is at least 1 for `1 ≤ D ≤ n` (`one_le_queryCap`).
-/

public section

namespace ThreeSumApsp

variable {n : ℕ} {S : Finset (Fin n × Fin n)} {cap : ℕ}

/-! ### Ranks -/

/-- The position in row-major order determines the pair. -/
private theorem pairIndex_injective : Function.Injective (pairIndex (n := n)) := fun q r h =>
  finProdFinEquiv.injective (Fin.ext (by simpa [pairIndex, add_comm, mul_comm] using h))

/-- Among the pairs of `S`, a pair that comes earlier in row-major order has a smaller rank. -/
private theorem rankIn_lt_rankIn {q r : Fin n × Fin n} (hq : q ∈ S)
    (h : pairIndex q < pairIndex r) : rankIn S q < rankIn S r := by
  refine Finset.card_lt_card ⟨fun x hx => ?_, fun hsub => ?_⟩
  · rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.trans h⟩
  · exact lt_irrefl _ (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨hq, h⟩))).2

/-- Different pairs of `S` have different ranks. -/
private theorem rankIn_injOn (S : Finset (Fin n × Fin n)) : Set.InjOn (rankIn S) S := by
  intro q hq r hr h
  rcases lt_trichotomy (pairIndex q) (pairIndex r) with hlt | heq | hgt
  · exact absurd h (rankIn_lt_rankIn hq hlt).ne
  · exact pairIndex_injective heq
  · exact absurd h (rankIn_lt_rankIn hr hgt).ne'

/-- The rank of a pair of `S` is less than the number of pairs of `S`. -/
private theorem rankIn_lt_card {q : Fin n × Fin n} (hq : q ∈ S) : rankIn S q < S.card :=
  Finset.card_lt_card ⟨Finset.filter_subset _ _,
    fun hsub => lt_irrefl _ (Finset.mem_filter.mp (hsub hq)).2⟩

/-! ### Chunks -/

/-- A chunk has at most `cap` pairs: their ranks are different numbers in `[j cap, (j + 1) cap)`. -/
theorem card_chunk_le (S : Finset (Fin n × Fin n)) (hcap : 1 ≤ cap) (j : ℕ) :
    (chunk S cap j).card ≤ cap :=
  S.card_filter_div_eq_le (rankIn_injOn S) hcap j

/-- The first `⌈|S|/cap⌉` chunks cover `S`, because `|S| ≤ ⌈|S|/cap⌉ cap`. -/
theorem biUnion_chunk (S : Finset (Fin n × Fin n)) (hcap : 1 ≤ cap) :
    (Finset.range (numChunks S cap)).biUnion (fun j => chunk S cap j) = S := by
  have hcard : S.card ≤ numChunks S cap * cap := by
    rw [numChunks, Nat.ceil_div_eq_ceilDiv _ hcap]
    exact Nat.le_ceilDiv_mul hcap
  ext q
  simp only [Finset.mem_biUnion, Finset.mem_range, chunk, Finset.mem_filter]
  refine ⟨fun ⟨_, _, hq, _⟩ => hq, fun hq => ⟨rankIn S q / cap, ?_, hq, rfl⟩⟩
  exact (Nat.div_lt_iff_lt_mul hcap).mpr ((rankIn_lt_card hq).trans_le hcard)

/-! ### The size of the chunks in Corollary 15 and in Theorem 17 -/

/-- `√D ≤ D ≤ n`. -/
theorem sqrt_le_natCast {D : ℕ} (hD : 1 ≤ D) (hDn : D ≤ n) : Real.sqrt D ≤ n :=
  calc Real.sqrt D ≤ Real.sqrt D * Real.sqrt D :=
        le_mul_of_one_le_left (Real.sqrt_nonneg _) (Real.one_le_sqrt.mpr (by exact_mod_cast hD))
    _ = D := Real.mul_self_sqrt (Nat.cast_nonneg D)
    _ ≤ n := by exact_mod_cast hDn

/-- The bound `⌊n²/√D⌋` on the size of a chunk is at least 1, because `√D ≤ n ≤ n²`. -/
theorem one_le_queryCap {D : ℕ} (hD : 1 ≤ D) (hDn : D ≤ n) : 1 ≤ queryCap n D := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast hD.trans hDn
  refine Nat.le_floor ?_
  rw [Nat.cast_one, le_div_iff₀ (Real.sqrt_pos.mpr (by exact_mod_cast hD)), one_mul]
  exact (sqrt_le_natCast hD hDn).trans (le_self_pow₀ hn two_ne_zero)

end ThreeSumApsp

end
end

section

/-!
# The number of chunks, on lists and on sets of pairs (proof of Theorem 17)

The routines work with lists of places: `classIdx` lists the places `a n + b` of the pairs of a
class, and the table `chunkTab` has one entry for each chunk.  The paper's class `W_ϱ` is a set of
pairs (`residueClass`).  The map `(a, b) ↦ a n + b` is a bijection between the set and the list, so
both have the same number of elements (`length_classIdx_eq_card`), and the table has as many entries
as there are chunks "in all" (`length_chunkTab_eq_totalChunks`).  The instance is
`triOf n AB BC AC`, whose weights `w(a,b)` are read from the list `AB`, row by row.
-/

public section

namespace ThreeSumApsp.Spec

variable (n : ℕ) {p : ℕ} (AB BC AC : List ℤ)

/-- The list of the places of a class has one entry for each pair of the class `W_ϱ`. -/
theorem length_classIdx_eq_card (hp : p ≠ 0) (ϱ : Fin p) :
    (classIdx n (residList p AB) ϱ).length = ((triOf n AB BC AC).residueClass p ϱ).card := by
  have hnodup : (classIdx n (residList p AB) ϱ).Nodup := List.nodup_range.filter _
  have hmem : ∀ q : Fin n × Fin n,
      pairIndex q ∈ (classIdx n (residList p AB) ϱ).toFinset ↔
        q ∈ (triOf n AB BC AC).residueClass p ϱ := fun q => by
    rw [List.mem_toFinset, mem_classIdx, getD_residList, TriangleInstance.residueClass,
      Finset.mem_filter, ← resid_eq_iff hp _ ϱ.isLt, and_iff_right (Finset.mem_univ q)]
    exact and_iff_right (Nat.mul_add_lt_mul q.1.isLt q.2.isLt)
  rw [← List.toFinset_card_of_nodup hnodup]
  refine (Finset.card_bij (fun q _ => pairIndex q) (fun q hq => (hmem q).2 hq)
    (fun q _ q' _ h => ?_) fun x hx => ?_).symm
  · obtain ⟨hrow, hcol⟩ := Nat.mul_add_inj_of_lt q.2.isLt q'.2.isLt h
    exact Prod.ext (Fin.ext hrow) (Fin.ext hcol)
  · obtain ⟨a, ha, b, hb, rfl⟩ :=
    Nat.exists_eq_mul_add_of_lt_mul (mem_classIdx.1 (List.mem_toFinset.1 hx)).1
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), (hmem _).1 hx, rfl⟩

/-- The table has one entry for each chunk. -/
theorem length_chunkTab_eq_totalChunks (hp : p ≠ 0) {D : ℕ} (hD : 1 ≤ D)
    (hcap : 1 ≤ queryCapNat n D) :
    (chunkTab n p (queryCapNat n D) (residList p AB)).length =
      (triOf n AB BC AC).totalChunks D p := by
  rw [length_chunkTab, List.sum_map_range, Finset.sum_range, TriangleInstance.totalChunks]
  refine Finset.sum_congr rfl fun ϱ _ => ?_
  rw [← queryCapNat_eq n hD, numChunks_eq _ hcap, ← length_classIdx_eq_card n AB BC AC hp ϱ]

end ThreeSumApsp.Spec

end
end

section

/-!
# Bounds on finite sums and products

General facts about sums and products over a finite set in an ordered ring or field.

* A sum of `s.card` numbers of absolute value at most `A` is at most `s.card * A` in absolute value
  (`Finset.abs_sum_le_card_mul`), also with coefficients of absolute value at most `1`
  (`Finset.abs_sum_mul_le`).
* A product of numbers of absolute value at most `1` has absolute value at most `1`
  (`Finset.abs_prod_le_one`). For integers, `Int.abs_le_one_iff` says that these are `0`, `1`, `-1`.
* A sum over the indices below `m * n` is a double sum (`Finset.sum_range_mul`).
* A part of a geometric series with ratio `0 < x < 1` is less than the whole series from its first
  term on (`geom_sum_Ico_lt_of_lt_one`).
-/

public section

namespace Finset

variable {ι R : Type*}

/-- If `|f i| ≤ A` for all `i ∈ s`, then `|∑ i ∈ s, f i| ≤ s.card * A`. -/
theorem abs_sum_le_card_mul [Ring R] [LinearOrder R] [IsOrderedRing R] (s : Finset ι) {f : ι → R}
    {A : R} (h : ∀ i ∈ s, |f i| ≤ A) : |∑ i ∈ s, f i| ≤ s.card * A :=
  (abs_sum_le_sum_abs f s).trans ((sum_le_card_nsmul s _ A h).trans_eq (nsmul_eq_mul _ _))

/-- If `|c i| ≤ 1` and `|a i| ≤ A` for all `i ∈ s`, then `|∑ i ∈ s, c i * a i| ≤ s.card * A`. -/
theorem abs_sum_mul_le [Ring R] [LinearOrder R] [IsOrderedRing R] (s : Finset ι) {c a : ι → R}
    {A : R} (hc : ∀ i ∈ s, |c i| ≤ 1) (ha : ∀ i ∈ s, |a i| ≤ A) :
    |∑ i ∈ s, c i * a i| ≤ s.card * A :=
  abs_sum_le_card_mul s fun i hi =>
    (abs_mul (c i) (a i)).trans_le
      ((mul_le_of_le_one_left (abs_nonneg _) (hc i hi)).trans (ha i hi))

/-- If `|f i| ≤ 1` for all `i ∈ s`, then `|∏ i ∈ s, f i| ≤ 1`. -/
theorem abs_prod_le_one [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] (s : Finset ι)
    {f : ι → R} (h : ∀ i ∈ s, |f i| ≤ 1) : |∏ i ∈ s, f i| ≤ 1 :=
  (abs_prod s f).trans_le (prod_le_one (fun _ _ => abs_nonneg _) h)

/-- A sum over the indices below `m * n`, row by row: the index `a * n + b` has row `a` and column
`b`. -/
theorem sum_range_mul {M : Type*} [AddCommMonoid M] (m n : ℕ) (F : ℕ → M) :
    ∑ i ∈ range (m * n), F i = ∑ a ∈ range m, ∑ b ∈ range n, F (a * n + b) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

end Finset

/-- For `0 < x < 1`, `∑ i ∈ Ico m n, x ^ i < x ^ m / (1 - x)`. Mathlib's
`geom_sum_Ico_le_of_lt_one` has `≤`, for `0 ≤ x`. -/
theorem geom_sum_Ico_lt_of_lt_one {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {x : K} (hx : 0 < x) (hx1 : x < 1) (m n : ℕ) :
    ∑ i ∈ Finset.Ico m n, x ^ i < x ^ m / (1 - x) := by
  have hpos : 0 < 1 - x := sub_pos.2 hx1
  rcases le_total m n with hmn | hnm
  · rw [geom_sum_Ico' hx1.ne hmn]
    exact div_lt_div_of_pos_right (sub_lt_self _ (pow_pos hx n)) hpos
  · rw [Finset.Ico_eq_empty_of_le hnm, Finset.sum_empty]
    exact div_pos (pow_pos hx m) hpos

end
end

section

/-!
# Strassen's algorithm on lists, and the count of the proof of Theorem 17

Proof of Theorem 17: "Computing PQ takes […] O(n^{log₂ 7}) with Strassen's algorithm".
`strassenList` multiplies two `2^K × 2^K` matrices over `ℤ[x]/(x^p - 1)`, given as lists in Z-order,
and `countOf` reads the number of triples `(a,b,c)` with `S(a,b,c) = w(a,b) + w(b,c) + w(a,c) ≡ 0
(mod p)` off the product.

1. `zRing hp K α` is the list of the matrix `α` over the ring.  The operations on lists are the
   operations of the ring, entry by entry (`zRing_add`, `zRing_sub`), and the quadrants of a matrix
   are the quarters of its list (`quarter_zRing`, `zRing_succ`).
2. `strassenList_zRing`: the algorithm computes the product.  By induction on `K`; Strassen's seven
   products give the four quadrants of the product by an identity that holds summand by summand.
   It makes `7^K` multiplications in the ring, which is `O(n^{log₂ 7})` (`seven_pow_clog_le`).
3. The lists that the routine fills are the matrices `P` and `Q` of the proof of Theorem 17, padded
   with zeros to `2^K` rows and columns (`matPList_eq_zRing`, `matQList_eq_zRing`), and the padding
   does not change the entries of the product (`sum_padP_mul_padQ`).
4. `countOf_eq`: the count is the count of the proof of Theorem 17.
-/

@[expose] public section

namespace ThreeSumApsp.Spec

open Finset

/-! ## Matrices over the ring, as lists -/

section Ring

variable {p : ℕ} (hp : p ≠ 0) (K : ℕ)

/-- A matrix over the ring as a list in Z-order. -/
noncomputable def zRing (α : ℕ → ℕ → CyclicRing p) : List ℤ :=
  zList K fun a c => cycVec hp (α a c)

/-- The list of a sum of matrices. -/
theorem zRing_add (α β : ℕ → ℕ → CyclicRing p) :
    vadd (zRing hp K α) (zRing hp K β) = zRing hp K fun a c => α a c + β a c := by
  unfold zRing zList vadd
  rw [List.zipWith_flatMap_range _ _ _ _ (fun _ => length_cycVec hp _) fun _ => length_cycVec hp _]
  exact List.flatMap_congr fun z _ => (cycVec_add hp _ _).symm

/-- The list of a difference of matrices. -/
theorem zRing_sub (α β : ℕ → ℕ → CyclicRing p) :
    vsub (zRing hp K α) (zRing hp K β) = zRing hp K fun a c => α a c - β a c := by
  unfold zRing zList vsub
  rw [List.zipWith_flatMap_range _ _ _ _ (fun _ => length_cycVec hp _) fun _ => length_cycVec hp _]
  exact List.flatMap_congr fun z _ => (cycVec_sub hp _ _).symm

/-- The quadrants of a matrix are the quarters of its list. -/
theorem quarter_zRing (α : ℕ → ℕ → CyclicRing p) {t : ℕ} (ht : t < 4) :
    quarter (4 ^ K * p) t (zRing hp (K + 1) α) =
      zRing hp K fun a c => α (a + t / 2 * 2 ^ K) (c + t % 2 * 2 ^ K) :=
  quarter_zList _ (fun _ _ => length_cycVec hp _) ht

/-- A matrix is put together from its four quadrants. -/
theorem zRing_succ (α : ℕ → ℕ → CyclicRing p) :
    zRing hp (K + 1) α =
      zRing hp K (fun a c => α a c) ++ zRing hp K (fun a c => α a (c + 2 ^ K)) ++
      zRing hp K (fun a c => α (a + 2 ^ K) c) ++ zRing hp K fun a c => α (a + 2 ^ K) (c + 2 ^ K) :=
  zList_succ _ fun _ _ => length_cycVec hp _

end Ring

/-! ## Strassen's algorithm -/

/-- Strassen's algorithm [Str69] for `2^j × 2^j` matrices over `ℤ[x]/(x^p - 1)` in Z-order. -/
def strassenList (p : ℕ) : ℕ → List ℤ → List ℤ → List ℤ
  | 0, A, B => cconv p A B
  | j + 1, A, B =>
    let q := 4 ^ j * p
    let a11 := quarter q 0 A; let a12 := quarter q 1 A
    let a21 := quarter q 2 A; let a22 := quarter q 3 A
    let b11 := quarter q 0 B; let b12 := quarter q 1 B
    let b21 := quarter q 2 B; let b22 := quarter q 3 B
    let m1 := strassenList p j (vadd a11 a22) (vadd b11 b22)
    let m2 := strassenList p j (vadd a21 a22) b11
    let m3 := strassenList p j a11 (vsub b12 b22)
    let m4 := strassenList p j a22 (vsub b21 b11)
    let m5 := strassenList p j (vadd a11 a12) b22
    let m6 := strassenList p j (vsub a21 a11) (vadd b11 b12)
    let m7 := strassenList p j (vsub a12 a22) (vadd b21 b22)
    vadd (vsub (vadd m1 m4) m5) m7 ++ vadd m3 m5 ++ vadd m2 m4 ++ vadd (vadd (vsub m1 m2) m3) m6

/-- A sum over twice as many indices. -/
private theorem sum_range_two_pow_succ {R : Type} [AddCommMonoid R] (K : ℕ) (f : ℕ → R) :
    ∑ c ∈ range (2 ^ (K + 1)), f c =
      ∑ c ∈ range (2 ^ K), f c + ∑ c ∈ range (2 ^ K), f (c + 2 ^ K) := by
  rw [pow_succ, Nat.mul_two, Finset.sum_range_add]
  simp only [Nat.add_comm]

/-- **Strassen's algorithm computes the product**, for matrices over the ring. -/
theorem strassenList_zRing {p : ℕ} (hp : p ≠ 0) (K : ℕ) (α β : ℕ → ℕ → CyclicRing p) :
    strassenList p K (zRing hp K α) (zRing hp K β) =
      zRing hp K fun a b => ∑ c ∈ range (2 ^ K), α a c * β c b := by
  induction K generalizing α β with
  | zero => simp [strassenList, zRing, zList, zRow_zero, zCol_zero, cycVec_mul]
  | succ K ih =>
    -- The quarters of the two lists are the quadrants, and the seven products are products.
    have hq0 := fun γ => quarter_zRing hp K γ (show 0 < 4 by norm_num)
    have hq1 := fun γ => quarter_zRing hp K γ (show 1 < 4 by norm_num)
    have hq2 := fun γ => quarter_zRing hp K γ (show 2 < 4 by norm_num)
    have hq3 := fun γ => quarter_zRing hp K γ (show 3 < 4 by norm_num)
    simp only [Nat.reduceDiv, Nat.reduceMod, Nat.zero_mul, Nat.one_mul, Nat.add_zero]
      at hq0 hq1 hq2 hq3
    simp only [strassenList, hq0, hq1, hq2, hq3, zRing_add, zRing_sub, ih]
    -- Strassen's identities, one for each quadrant of the product, summand by summand.
    rw [zRing_succ]
    refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) ?_ ?_) ?_) ?_ <;>
      refine congrArg (zRing hp K) (funext₂ fun a b => ?_) <;>
      rw [sum_range_two_pow_succ] <;>
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib] <;>
      exact Finset.sum_congr rfl fun c _ => by ring

/-- `strassenList p K` calls `cconv` seven times per level, `7^K` times in all.  For `K = ⌈log₂ n⌉`
this is the `O(n^{log₂ 7})` of the proof of Theorem 17: `7^{⌈log₂ n⌉} ≤ 7 n^{log₂ 7}`. -/
theorem seven_pow_clog_le {n : ℕ} (hn : 1 ≤ n) :
    (7 : ℝ) ^ Nat.clog 2 n ≤ 7 * (n : ℝ) ^ Real.logb 2 7 := by
  simpa using Real.pow_clog_le_mul_rpow_logb 2 hn (c := 7) (by norm_num)

/-! ## The count of the proof of Theorem 17 -/

/-- The zero vector. -/
abbrev zeros (len : ℕ) : List ℤ := List.replicate len 0

/-- Proof of Theorem 17: `P[a,c] := x^{w(a,c) mod p}`, padded with zeros to `2^K` rows and columns;
`RAC` holds the residues. -/
def matPList (n p K : ℕ) (RAC : List ℕ) : List ℤ :=
  zList K fun a c => if a < n ∧ c < n then vunit p (RAC.getD (a * n + c) 0) else zeros p

/-- Proof of Theorem 17: `Q[c,b] := x^{w(b,c) mod p}`. -/
def matQList (n p K : ℕ) (RBC : List ℕ) : List ℤ :=
  zList K fun c b => if c < n ∧ b < n then vunit p (RBC.getD (b * n + c) 0) else zeros p

/-- Proof of Theorem 17: "the sum over the pairs (a,b) ∈ A × B of the coefficient of x^{-w(a,b) mod
p} in (PQ)[a,b]"; `RM` is `PQ` in Z-order. -/
def countBy (n p : ℕ) (RM : List ℤ) (RAB : List ℕ) : ℤ :=
  ((List.range (n * n)).map fun i =>
    RM.getD (zIdx (i / n) (i % n) * p + (p - RAB.getD i 0) % p) 0).sum

/-- The number `F(p) + Z₀` of triples with `p ∣ S(a,b,c)`, computed as in the proof of Theorem 17.
-/
def countOf (n p : ℕ) (AB BC AC : List ℤ) : ℤ :=
  let K := Nat.clog 2 n
  countBy n p (strassenList p K (matPList n p K (residList p AC)) (matQList n p K (residList p BC)))
    (residList p AB)

section Count

variable {n : ℕ} (T : TriangleInstance ℤ n) {p : ℕ}

/-- The matrix `P` of the proof of Theorem 17, padded with zeros. -/
noncomputable def padP (p : ℕ) (a c : ℕ) : CyclicRing p :=
  if h : a < n ∧ c < n then T.matP p ⟨a, h.1⟩ ⟨c, h.2⟩ else 0

/-- The matrix `Q` of the proof of Theorem 17, padded with zeros. -/
noncomputable def padQ (p : ℕ) (c b : ℕ) : CyclicRing p :=
  if h : c < n ∧ b < n then T.matQ p ⟨c, h.1⟩ ⟨b, h.2⟩ else 0

/-- The padding does not change the entries of the product. -/
theorem sum_padP_mul_padQ (p : ℕ) {N : ℕ} (hN : n ≤ N) (a b : Fin n) :
    ∑ c ∈ range N, padP T p a c * padQ T p c b = (T.matP p * T.matQ p) a b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  have hpad : ∑ x ∈ range k, padP T p a (n + x) * padQ T p (n + x) b = 0 :=
    Finset.sum_eq_zero fun x _ => by simp [padP]
  rw [Finset.sum_range_add, hpad, add_zero, Matrix.mul_apply, Finset.sum_range]
  exact Finset.sum_congr rfl fun c _ => by simp [padP, padQ]

variable (n) (AB BC AC : List ℤ)

/-- The first list that the routine fills is the matrix `P`, padded. -/
theorem matPList_eq_zRing (hp : p ≠ 0) (K : ℕ) :
    matPList n p K (residList p AC) = zRing hp K (padP (triOf n AB BC AC) p) := by
  refine congrArg (zList K) (funext₂ fun a c => ?_)
  rw [padP]
  split_ifs with h
  · rw [cycVec_matP, getD_residList]
    rfl
  · exact (cycVec_zero hp).symm

/-- The second list that the routine fills is the matrix `Q`, padded. -/
theorem matQList_eq_zRing (hp : p ≠ 0) (K : ℕ) :
    matQList n p K (residList p BC) = zRing hp K (padQ (triOf n AB BC AC) p) := by
  refine congrArg (zList K) (funext₂ fun c b => ?_)
  rw [padQ]
  split_ifs with h
  · rw [cycVec_matQ, getD_residList]
    rfl
  · exact (cycVec_zero hp).symm

/-- **The count of the proof of Theorem 17**: `countOf`, computed with Strassen's algorithm from the
three lists of weights, is the number of triples `(a,b,c)` with `S(a,b,c) ≡ 0 (mod p)`. -/
theorem countOf_eq (hp : p ≠ 0) :
    countOf n p AB BC AC = (triOf n AB BC AC).countZeroMod p := by
  have hnK : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by norm_num) n
  -- The two lists are `P` and `Q`, padded (step 3), and Strassen's algorithm gives their product
  -- (step 2); both sides become sums over the pairs `(a, b)`.
  rw [countZeroMod_eq _ hp, countOf, matPList_eq_zRing n AB BC AC hp,
    matQList_eq_zRing n AB BC AC hp, strassenList_zRing, countBy, List.sum_map_range, sum_range_mul,
    Finset.sum_range]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun b _ => ?_
  -- The place `a n + b` has row `a` and column `b`; `(p - r) % p` is the residue of `-w(a,b)`; the
  -- number read from the list is that coefficient of `(PQ)[a,b]`.
  rw [Nat.mul_add_div_of_lt b.isLt, Nat.mul_add_mod_of_lt b.isLt, getD_residList, ← resid_neg hp,
    zRing,
    getD_zList _ (fun _ _ => length_cycVec hp _) (a.isLt.trans_le hnK) (b.isLt.trans_le hnK)
      (resid_lt hp _),
    sum_padP_mul_padQ _ p hnK a b]
  rfl

end Count

end ThreeSumApsp.Spec

end
end

section

/-!
# The count of the proof of Theorem 17, read off the product PQ

"then F(p) + Z₀ is the sum over the pairs (a,b) ∈ A × B of the coefficient of x^{-w(a,b) mod p} in
(PQ)[a,b]."  Here F(p) is the number of false positives of p, that is, of triples with S(a,b,c) =
w(a,b) + w(b,c) + w(a,c) ≠ 0 and p ∣ S(a,b,c), and Z₀ is the number of zero triangles.

This file proves that the routine countZero returns this sum, `countBy`.  It does not prove that the
sum is F(p) + Z₀: that is `countOf_eq`, a theorem about lists with no program in it.

countZero(rm, rab, mort, n, p): the cells from rm hold the product PQ, a matrix of 4^K vectors of p
coefficients each, in Z-order, where 2^K ≥ n; the cells from rab hold the residues of the weights
w(a,b) mod p, that of (a, b) at place a n + b; the cells from mort hold the table of `spread`, from
which the place of a pair in Z-order is formed.  The routine goes through the pairs (a, b) in the
order of their places a n + b, reads the residue ϱ of w(a,b), forms (p - ϱ) mod p by one test, and
adds the coefficient number (p - ϱ) mod p of the vector of (a, b) (`countTerm`,
`countZeroAdd_spec`); then it steps to the next pair.  The loop is `countZero_spec`.
-/

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

variable {lim : Limits} {P : Program} {d : ℕ}

namespace CountZero

/-- The local variables of countZero.  The arguments: Mat = rm, Residues = rab, Places = mort,
Num = n, Prime = p.  Then Square = n²; Idx = t = a n + b, the number of the pair; Row = a; Col = b;
Total, the sum; Expo, the exponent (p - ϱ) mod p. -/
abbrev Mat : ℕ := 0
@[inherit_doc Mat] abbrev Residues : ℕ := 1
@[inherit_doc Mat] abbrev Places : ℕ := 2
@[inherit_doc Mat] abbrev Num : ℕ := 3
@[inherit_doc Mat] abbrev Prime : ℕ := 4
@[inherit_doc Mat] abbrev Square : ℕ := 5
@[inherit_doc Mat] abbrev Idx : ℕ := 6
@[inherit_doc Mat] abbrev Row : ℕ := 7
@[inherit_doc Mat] abbrev Col : ℕ := 8
@[inherit_doc Mat] abbrev Total : ℕ := 9
@[inherit_doc Mat] abbrev Expo : ℕ := 10

end CountZero

open CountZero in
/-- The term of the pair (a, b) is added to the sum. -/
def countZeroAdd : Stmt :=
  .set Expo (M (v Residues +' v Idx)) ;;
  .ite (v Expo =' k 0) .skip (.set Expo (v Prime -' v Expo)) ;;
  .set Total (v Total
    +' M (v Mat +' (k 2 *' M (v Places +' v Row) +' M (v Places +' v Col)) *' v Prime +' v Expo))

open CountZero in
/-- countZero(rm, rab, mort, n, p).  The sum is returned in local 0. -/
def countZeroBody : Stmt :=
  .set Square (v Num *' v Num) ;;
  .set Row (k 0) ;;
  .set Col (k 0) ;;
  .set Total (k 0) ;;
  .for Idx (v Square) (countZeroAdd ;; nextPair Row Col Num) ;;
  .set 0 (v Total)

/-- An upper bound on the number of steps of countZero. -/
def countZeroTime (n : ℕ) : ℕ := 60 * (n * n) + 30

/-- The term of the pair number i: the coefficient of x^{-w(a,b) mod p} in (PQ)[a,b]. -/
def countTerm (n p : ℕ) (RM : List ℤ) (RAB : List ℕ) (i : ℕ) : ℤ :=
  RM.getD (zIdx (i / n) (i % n) * p + (p - RAB.getD i 0) % p) 0

/-- What countZero needs: where the arrays lie, and what they hold.  RM is the list of the 4^K p
coefficients at rm, of absolute value at most V, and RAB is the list of the n² residues at rab. -/
structure CountZeroPre (lim : Limits) (μ : ℕ → ℤ) (rm rab mort n K p : ℕ) (RM : List ℤ)
    (RAB : List ℕ) (V : ℤ) : Prop where
  space_le : (lim.space : ℤ) ≤ lim.word
  mat : ArrayAt μ rm RM (4 ^ K * p) V lim.space
  res : IndexAt μ rab RAB (n * n) p lim.space
  table : ListAt μ mort (spreadList (2 ^ K)) (2 ^ K) lim.space
  n_le : n ≤ 2 ^ K
  rm_lt : rm + 4 ^ K * p < lim.space
  sum_le : ((n * n : ℕ) : ℤ) * V ≤ lim.word

namespace CountZeroPre

variable {μ : ℕ → ℤ} {rm rab mort n K p : ℕ} {RM : List ℤ} {RAB : List ℕ} {V : ℤ} {t : ℕ}

/-- The place of the term of the pair number t lies in the list RM of the 4^K p coefficients. -/
theorem index_lt (pre : CountZeroPre lim μ rm rab mort n K p RM RAB V) (ht : t < n * n) :
    zIdx (t / n) (t % n) * p + (p - RAB.getD t 0) % p < 4 ^ K * p := by
  have hn := pre.n_le
  have hp := pre.res.getD_lt ht
  have hrow : t / n < n := Nat.div_lt_of_lt_mul' ht
  have hcol : t % n < n := Nat.mod_lt_of_lt_mul ht
  exact Nat.mul_add_lt_mul (zIdx_lt (by omega) (by omega)) (Nat.mod_lt _ (by omega))

/-- The term of the pair number t. -/
theorem readTerm (pre : CountZeroPre lim μ rm rab mort n K p RM RAB V) (ht : t < n * n) :
    μ (rm + (zIdx (t / n) (t % n) * p + (p - RAB.getD t 0) % p)) = countTerm n p RM RAB t :=
  pre.mat.read (pre.index_lt ht)

theorem abs_countTerm_le (pre : CountZeroPre lim μ rm rab mort n K p RM RAB V) (ht : t < n * n) :
    |countTerm n p RM RAB t| ≤ V := by
  rw [← pre.readTerm ht]
  exact pre.mat.abs_read_le (pre.index_lt ht)

end CountZeroPre

variable {μ : ℕ → ℤ} {rm rab mort n K p : ℕ} {RM : List ℤ} {RAB : List ℕ} {V : ℤ}

open CountZero in
/-- **The term of the pair number t is added.** -/
theorem countZeroAdd_spec (pre : CountZeroPre lim μ rm rab mort n K p RM RAB V) {t : ℕ}
    (ht : t < n * n) (S ex : ℤ) (hfits : |S + countTerm n p RM RAB t| ≤ lim.word) :
    Ends lim P d countZeroAdd
      ⟨frame [rm, rab, mort, n, p, (n * n : ℕ), t, (t / n : ℕ), (t % n : ℕ), S, ex], μ⟩ 34
      fun σ' => ∃ ex' : ℤ, σ' = ⟨frame [rm, rab, mort, n, p, (n * n : ℕ), t, (t / n : ℕ),
        (t % n : ℕ), S + countTerm n p RM RAB t, ex'], μ⟩ := by
  light_facts pre pre.mat pre.res pre.table
  have hrow : t / n < n := Nat.div_lt_of_lt_mul' ht
  have hcol : t % n < n := Nat.mod_lt_of_lt_mul ht
  have hreadA : μ (mort + t / n) = (spread (t / n) : ℕ) :=
    seg_spreadList_get pre.table.seg (by omega)
  have hreadB : μ (mort + t % n) = (spread (t % n) : ℕ) :=
    seg_spreadList_get pre.table.seg (by omega)
  have hreadR := pre.res.read ht
  have hrho := pre.res.getD_lt ht
  have hidx := pre.index_lt ht
  have hterm := pre.readTerm ht
  have hp : p ≤ 4 ^ K * p := Nat.le_mul_of_pos_left p (by positivity)
  replace hfits := abs_le.1 hfits
  generalize countTerm n p RM RAB t = term at *
  generalize RAB.getD t 0 = rho at *
  unfold zIdx at hidx hterm
  generalize t / n = a at *
  generalize t % n = b at *
  generalize spread a = sa at *
  generalize spread b = sb at *
  -- ex := rab[t]
  light_set (rho : ℕ) using hreadR
  -- if ex ≠ 0 then ex := p - ex
  have label : Ends lim P d (.ite (v Expo =' k 0) .skip (.set Expo (v Prime -' v Expo)))
      ⟨frame [rm, rab, mort, n, p, (n * n : ℕ), t, a, b, S, (rho : ℕ)], μ⟩ 8 fun σ' =>
        σ' = ⟨frame [rm, rab, mort, n, p, (n * n : ℕ), t, a, b, S, ((p - rho) % p : ℕ)], μ⟩ := by
    refine Ends.iteLast (fun h0 => Ends.skip ?_) fun h0 => Ends.setTo (p - rho : ℕ) ?_
    · obtain rfl : rho = 0 := by simpa using h0
      rw [Nat.sub_zero, Nat.mod_self]
    · have h0 : rho ≠ 0 := by simpa using h0
      rw [Nat.mod_eq_of_lt (by omega)]
      rfl
  refine Ends.next 8 (label.mono le_rfl ?_)
  rintro _ rfl
  generalize (p - rho) % p = s at hidx hterm
  -- sum := sum + rm[(2 mort[a] + mort[b]) p + ex]
  have hidxZ : (2 * (sa : ℤ) + sb) * p + s < (4 ^ K * p : ℕ) := by exact_mod_cast hidx
  have hle : 2 * (sa : ℤ) + sb ≤ (2 * (sa : ℤ) + sb) * p :=
    le_mul_of_one_le_right (by positivity) (by exact_mod_cast (by omega : 1 ≤ p))
  have haddr : ((rm : ℤ) + (2 * (sa : ℤ) + sb) * p + s).toNat = rm + ((2 * sa + sb) * p + s) := by
    rw [show (rm : ℤ) + (2 * (sa : ℤ) + sb) * p + s = ((rm + ((2 * sa + sb) * p + s) : ℕ) : ℤ) by
      push_cast; ring, Int.toNat_natCast]
  light_set (S + term) using hreadA, hreadB, haddr, hterm
  exact ⟨_, rfl⟩

open CountZero in
/-- **countZero** returns the count and leaves the memory as it was. -/
theorem countZero_spec (pre : CountZeroPre lim μ rm rab mort n K p RM RAB V) :
    Ends lim P d countZeroBody ⟨frame [rm, rab, mort, n, p], μ⟩ (countZeroTime n) fun σ' =>
      σ'.loc 0 = countBy n p RM RAB ∧ σ'.mem = μ := by
  light_facts pre pre.mat pre.res pre.table
  unfold countZeroTime
  -- nn := n n; a := 0; b := 0; sum := 0
  light_set (n * n : ℕ)
  light_set (0 : ℕ)
  light_set (0 : ℕ)
  light_set (0 : ℕ)
  -- for t < nn
  refine Ends.next _ (Ends.for (fun t σ => ∃ ex : ℤ,
      σ = ⟨frame [rm, rab, mort, n, p, (n * n : ℕ), t, (t / n : ℕ), (t % n : ℕ),
        ∑ i ∈ Finset.range t, countTerm n p RM RAB i, ex], μ⟩ ∧
      |∑ i ∈ Finset.range t, countTerm n p RM RAB i| ≤ t * V) (n * n) 48
    ?start ?round ?done ?bound (hT := le_rfl))
  case start =>
    refine ⟨0, ?_, by simp⟩
    rw [update_frame_setLocal, ← frame_append_zeros _ 1, Nat.zero_div, Nat.zero_mod]
    rfl
  case bound =>
    rintro t _ - - ⟨ex, rfl, -⟩
    simp
  case round =>
    rintro t _ ht - ⟨ex, rfl, hsum⟩
    have hV := pre.abs_countTerm_le ht
    -- The new sum fits in a word.
    have hnew : |∑ i ∈ Finset.range (t + 1), countTerm n p RM RAB i| ≤ ((t + 1 : ℕ) : ℤ) * V := by
      rw [Finset.sum_range_succ]
      refine (abs_add_le _ _).trans ?_
      push_cast
      linarith
    have hfits := hnew.trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast ht)
      ((abs_nonneg _).trans hV)).trans pre.sum_le)
    rw [Finset.sum_range_succ] at hfits
    refine Ends.next 34 ((countZeroAdd_spec pre ht _ ex hfits).mono le_rfl ?_)
    rintro _ ⟨ex', rfl⟩
    have hn : 0 < n := Nat.pos_of_ne_zero fun e => by simp [e] at ht
    refine Ends.nextPair ?_ hn (by omega) (by omega) rfl rfl rfl
    exact ⟨by simp, ex', by rw [update_frame_setLocal, Finset.sum_range_succ]; rfl, hnew⟩
  case done =>
    rintro _ - ⟨ex, rfl, -⟩
    -- return sum
    light_set (∑ i ∈ Finset.range (n * n), countTerm n p RM RAB i)
    exact ⟨(List.sum_map_range _ _).symm, rfl⟩

/-- **countZero** as a procedure. -/
theorem countZero_meets {μ : ℕ → ℤ} {q rm rab mort n K p : ℕ} {RM : List ℤ} {RAB : List ℕ} {V : ℤ}
    (hP : P[q]? = some countZeroBody) (pre : CountZeroPre lim μ rm rab mort n K p RM RAB V) :
    Meets lim P q d [rm, rab, mort, n, p] μ (countZeroTime n) fun r μ' =>
      r = countBy n p RM RAB ∧ μ' = μ :=
  Meets.of_body hP (countZero_spec pre)

end Light.Sec3

end
end

section

/-!
# Matrices over ℤ[x]/(x^p - 1) in Z-order: the table of places, and P and Q of Theorem 17's proof

spreadTable(dst, N2) writes the table of `spread`: the number with the binary digits of i, read in
base 4.  There is no division: a pointer j = ⌊i/2⌋ and the parity of i are carried along, and
dst[i] = 4 dst[j] + parity (`spreadStep_spec`, `spreadTable_spec`).

buildZ(dst, r, mort, n, N2, p, mx, my), with N2 = 2^K, writes an N2 × N2 matrix of vectors of length
p in Z-order, 4^K p cells in all, whose entry for the pair (x, y), x, y < n, is the unit vector with
its 1 at place r[x n + y], and whose other entries are zero vectors.  Here mort is the address of
the table that spreadTable has written, so that mort[x] = spread x.  The place of the pair (x, y) is
mx · spread x + my · spread y.  With (mx, my) = (2, 1) the pair is (row, column), which gives
"P[a,c] := x^{w(a,c) mod p}"; with (1, 2) it is (column, row), which gives
"Q[c,b] := x^{w(b,c) mod p}" from the residues of w(b,c) stored at b n + c.  (Inside the two quoted
formulas x is the paper's indeterminate, and P and Q are the paper's matrices; in the code `P` is
the program.)  The routine clears the matrix (`buildZClear_spec`) and marks one cell for each pair
(`buildZMark_spec`); `markList_eq_zList` identifies the marked list with the matrix.
-/

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

variable {lim : Limits} {P : Program} {d : ℕ}

/-! ## The table of places -/

namespace SpreadTable

/-- The local variables of spreadTable.  The arguments: Dst = dst, Rows = N2.  Then Idx = i;
Half = j = ⌊i/2⌋; Parity, the parity of i. -/
abbrev Dst : ℕ := 0
@[inherit_doc Dst] abbrev Rows : ℕ := 1
@[inherit_doc Dst] abbrev Idx : ℕ := 2
@[inherit_doc Dst] abbrev Half : ℕ := 3
@[inherit_doc Dst] abbrev Parity : ℕ := 4

end SpreadTable

open SpreadTable in
/-- dst[i] := 4 dst[j] + parity; then i, j and the parity go on to i + 1. -/
def spreadStep : Stmt :=
  .store (v Dst +' v Idx) (k 4 *' M (v Dst +' v Half) +' v Parity) ;;
  .ite (v Parity =' k 0) (.set Parity (k 1)) (.set Parity (k 0) ;; .set Half (v Half +' k 1)) ;;
  .set Idx (v Idx +' k 1)

open SpreadTable in
/-- spreadTable(dst, N2). -/
def spreadTableBody : Stmt :=
  .ite (k 0 <' v Rows) (
    .store (v Dst) (k 0) ;;
    .set Idx (k 1) ;;
    .set Half (k 0) ;;
    .set Parity (k 1) ;;
    .while (v Idx <' v Rows) spreadStep)
    .skip

section spreadTable

variable {μ μ' : ℕ → ℤ} {dst N₂ : ℕ}

open SpreadTable in
/-- **One entry of the table.** -/
theorem spreadStep_spec (hw : (lim.space : ℤ) ≤ lim.word) (h4 : (4 : ℤ) ≤ lim.word)
    (hsq : ((N₂ * N₂ : ℕ) : ℤ) ≤ lim.word) (hdst : dst + N₂ ≤ lim.space) {i : ℕ} (hi0 : 0 < i)
    (hi : i < N₂) (hseg : Seg μ' dst (spreadList i)) :
    Ends lim P d spreadStep ⟨frame [dst, N₂, i, (i / 2 : ℕ), (i % 2 : ℕ)], μ'⟩ 26 fun σ' =>
      σ' = ⟨frame [dst, N₂, (i + 1 : ℕ), ((i + 1) / 2 : ℕ), ((i + 1) % 2 : ℕ)],
        Function.update μ' (dst + i) (spread i : ℕ)⟩ := by
  have hcell : μ' (dst + i / 2) = (spread (i / 2) : ℕ) := seg_spreadList_get hseg (by omega)
  have hspread := spread_eq i
  have hle : spread i ≤ N₂ * N₂ := (spread_le_sq i).trans (Nat.mul_le_mul hi.le hi.le)
  have heven : i % 2 = 0 → (i + 1) / 2 = i / 2 ∧ (i + 1) % 2 = 1 := by omega
  have hodd : i % 2 ≠ 0 → (i + 1) / 2 = i / 2 + 1 ∧ (i + 1) % 2 = 0 := by omega
  have hj : i / 2 < i := by omega
  have hb : i % 2 < 2 := by omega
  generalize i / 2 = j at *
  generalize i % 2 = b at *
  -- dst[i] := 4 dst[j] + parity
  light_store (dst + i) (spread i : ℕ) using hcell
  -- if parity = 0 then parity := 1 else parity := 0; j := j + 1
  -- i := i + 1
  refine Ends.iteThen (fun h0 => ?_) (fun h0 => ?_)
  · have h0 : b = 0 := by simpa using h0
    rw [(heven h0).1, (heven h0).2]
    exact Ends.setToThen (1 : ℕ) (Ends.setTo (i + 1 : ℕ) rfl)
  · have h0 : b ≠ 0 := by simpa using h0
    rw [(hodd h0).1, (hodd h0).2]
    exact Ends.seqAssoc
      (Ends.setToThen (0 : ℕ) (Ends.setToThen (j + 1 : ℕ) (Ends.setTo (i + 1 : ℕ) rfl)))

open SpreadTable in
/-- **spreadTable**: at most 30 N2 + 17 steps. -/
theorem spreadTable_spec (hw : (lim.space : ℤ) ≤ lim.word) (h4 : (4 : ℤ) ≤ lim.word)
    (hsq : ((N₂ * N₂ : ℕ) : ℤ) ≤ lim.word) (hdst : dst + N₂ ≤ lim.space) :
    Ends lim P d spreadTableBody ⟨frame [dst, N₂], μ⟩ (30 * N₂ + 17) fun σ' =>
      Seg σ'.mem dst (spreadList N₂) ∧ SameOutside μ σ'.mem dst N₂ := by
  -- if 0 < N2
  refine Ends.iteLast (fun hpos => ?_) (fun hzero => ?_)
  swap
  · obtain rfl : N₂ = 0 := by simpa using hzero
    exact Ends.skip ⟨by simp [spreadList], .refl⟩
  have hN : 0 < N₂ := by simpa using hpos
  -- dst[0] := 0; i := 1; j := 0; parity := 1
  light_store dst 0
  light_set (1 : ℕ)
  light_set (0 : ℕ)
  light_set (1 : ℕ)
  -- while i < N2; before round r the counter is r + 1
  refine Ends.whileConst (fun r σ => ∃ μ' : ℕ → ℤ,
      σ = ⟨frame [dst, N₂, (r + 1 : ℕ), ((r + 1) / 2 : ℕ), ((r + 1) % 2 : ℕ)], μ'⟩ ∧
      Seg μ' dst (spreadList (r + 1)) ∧ SameOutside μ μ' dst N₂) (N₂ - 1) 26
    ?start ?round ?done (by light_time)
  case start =>
    refine ⟨_, rfl, fun i hi => ?_, SameOutside.refl.update ⟨le_rfl, by omega⟩ _⟩
    obtain rfl : i = 0 := by simpa [spreadList] using hi
    simp [spreadList, spread_zero]
  case done =>
    rintro _ ⟨μ', rfl, hseg, hrest⟩
    rw [show N₂ - 1 + 1 = N₂ by omega] at hseg ⊢
    exact ⟨by light_side, by light_side, hseg, hrest⟩
  case round =>
    rintro r _ hr ⟨μ', rfl, hseg, hrest⟩
    refine ⟨by light_side, by light_side,
      (spreadStep_spec hw h4 hsq hdst (Nat.succ_pos r) (by omega) hseg).mono le_rfl ?_⟩
    rintro _ rfl
    refine ⟨_, rfl, ?_, hrest.update ⟨by omega, by omega⟩ _⟩
    have hsnoc := hseg.snoc (spread (r + 1) : ℕ)
    rw [length_spreadList] at hsnoc
    rwa [spreadList_succ]

end spreadTable

/-- **spreadTable** as a procedure. -/
theorem spreadTable_meets {μ : ℕ → ℤ} {q dst N2 : ℕ} (hP : P[q]? = some spreadTableBody)
    (hw : (lim.space : ℤ) ≤ lim.word) (h4 : (4 : ℤ) ≤ lim.word)
    (hsq : ((N2 * N2 : ℕ) : ℤ) ≤ lim.word) (hdst : dst + N2 ≤ lim.space) :
    Meets lim P q d [dst, N2] μ (30 * N2 + 17) fun _ μ' =>
      Seg μ' dst (spreadList N2) ∧ SameOutside μ μ' dst N2 :=
  Meets.of_body hP (spreadTable_spec hw h4 hsq hdst)

/-! ## The matrices -/

namespace BuildZ

/-- The local variables of buildZ.  The arguments: Dst = dst, Residues = r, Places = mort, Num = n,
Rows = N2, Prime = p, MulX = mx, MulY = my.  Then Ptr, the first cell that is still to be cleared;
Stop, the end of the matrix; Square = n²; Idx = t = x n + y, the number of the pair; Row = x;
Col = y. -/
abbrev Dst : ℕ := 0
@[inherit_doc Dst] abbrev Residues : ℕ := 1
@[inherit_doc Dst] abbrev Places : ℕ := 2
@[inherit_doc Dst] abbrev Num : ℕ := 3
@[inherit_doc Dst] abbrev Rows : ℕ := 4
@[inherit_doc Dst] abbrev Prime : ℕ := 5
@[inherit_doc Dst] abbrev MulX : ℕ := 6
@[inherit_doc Dst] abbrev MulY : ℕ := 7
@[inherit_doc Dst] abbrev Ptr : ℕ := 8
@[inherit_doc Dst] abbrev Stop : ℕ := 9
@[inherit_doc Dst] abbrev Square : ℕ := 10
@[inherit_doc Dst] abbrev Idx : ℕ := 11
@[inherit_doc Dst] abbrev Row : ℕ := 12
@[inherit_doc Dst] abbrev Col : ℕ := 13

end BuildZ

open BuildZ in
/-- The N2 N2 p cells of the matrix are cleared. -/
def buildZClear : Stmt :=
  .set Ptr (v Dst) ;;
  .set Stop (v Dst +' v Rows *' v Rows *' v Prime) ;;
  .while (v Ptr <' v Stop) (.store (v Ptr) (k 0) ;; .set Ptr (v Ptr +' k 1))

open BuildZ in
/-- The pair (x, y) marks its cell: dst[(mx mort[x] + my mort[y]) p + r[t]] := 1. -/
def buildZMark : Stmt :=
  .store
    (v Dst +' (v MulX *' M (v Places +' v Row) +' v MulY *' M (v Places +' v Col)) *' v Prime
      +' M (v Residues +' v Idx))
    (k 1)

open BuildZ in
/-- buildZ(dst, r, mort, n, N2, p, mx, my). -/
def buildZBody : Stmt :=
  buildZClear ;;
  .set Square (v Num *' v Num) ;;
  .set Row (k 0) ;;
  .set Col (k 0) ;;
  .for Idx (v Square) (buildZMark ;; nextPair Row Col Num)

/-- An upper bound on the number of steps of buildZ. -/
def buildZTime (n N2 p : ℕ) : ℕ := 11 * (N2 * N2 * p) + 50 * (n * n) + 40

/-- What buildZ needs: where the arrays lie, and what they hold.  The matrix has N2 = 2^K rows and
columns, so 4^K entries of p cells each, and R is the list of the n² residues that stand at r. -/
structure BuildZPre (lim : Limits) (μ : ℕ → ℤ) (dst r mort n K p : ℕ) (R : List ℕ) : Prop where
  space_le : (lim.space : ℤ) ≤ lim.word
  res : IndexAt μ r R (n * n) p lim.space
  table : ListAt μ mort (spreadList (2 ^ K)) (2 ^ K) lim.space
  n_le : n ≤ 2 ^ K
  p_pos : 0 < p
  dst_le : dst + 4 ^ K * p < lim.space
  apartR : Apart dst (4 ^ K * p) r (n * n)
  apartM : Apart dst (4 ^ K * p) mort (2 ^ K)

/-! ### The pure side: a list of zeros in which places are marked one after the other -/

/-- The list of `len` zeros in which the places `idx 0, …, idx (t - 1)` have been set to 1. -/
def markList (len : ℕ) (idx : ℕ → ℕ) : ℕ → List ℤ
  | 0 => List.replicate len 0
  | t + 1 => (markList len idx t).set (idx t) 1

theorem length_markList (len : ℕ) (idx : ℕ → ℕ) (t : ℕ) : (markList len idx t).length = len := by
  induction t with
  | zero => simp [markList]
  | succ t ih => simp [markList, ih]

open Classical in
/-- An entry of the list is 1 if its place has been marked, and 0 if not. -/
theorem getD_markList {len : ℕ} (idx : ℕ → ℕ) (t : ℕ) {i : ℕ} (hi : i < len) :
    (markList len idx t).getD i 0 = if ∃ s < t, idx s = i then 1 else 0 := by
  induction t with
  | zero => simp [markList, List.getD_eq_getElem?_getD, hi]
  | succ t ih =>
    rw [markList, List.getD_eq_getElem?_getD, List.getElem?_set]
    by_cases h : idx t = i
    · rw [if_pos h, if_pos (by rw [length_markList, h]; exact hi), if_pos
        ⟨t, Nat.lt_succ_self t, h⟩]
      rfl
    · rw [if_neg h, ← List.getD_eq_getElem?_getD, ih]
      refine if_congr ⟨fun ⟨s, hs, e⟩ => ⟨s, by omega, e⟩, fun ⟨s, hs, e⟩ => ⟨s, ?_, e⟩⟩ rfl rfl
      rcases Nat.lt_succ_iff_lt_or_eq.1 hs with h' | h'
      · exact h'
      · exact absurd (h' ▸ e) h

theorem getD_vunit {p k s : ℕ} (hs : s < p) : (vunit p k).getD s 0 = if s = k then 1 else 0 := by
  rw [vunit, List.getD_eq_getElem _ _ (by simpa using hs)]
  simp

theorem getD_zeros (p s : ℕ) : (zeros p).getD s 0 = 0 := by
  rw [zeros, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split_ifs <;> rfl

/-- A unit vector and the zero vector have p entries. -/
theorem length_unitOrZero (c : Prop) [Decidable c] (p k : ℕ) :
    (if c then vunit p k else zeros p).length = p := by
  split_ifs <;> simp [vunit, zeros]

/-- **A matrix of unit vectors, by marking.**  The pairs are numbered by `t < m`; pair number `t`
stands in row `ρ t` and column `κ t`, and `τ` gives the number of the pair in a row and a column. -/
theorem markList_eq_zList {n K p m : ℕ} (R : List ℕ) (ρ κ : ℕ → ℕ) (τ : ℕ → ℕ → ℕ)
    (hR : ∀ t < m, R.getD t 0 < p) (hcoords : ∀ t < m, ρ t < n ∧ κ t < n ∧ τ (ρ t) (κ t) = t)
    (hnumber : ∀ a < n, ∀ c < n, τ a c < m ∧ ρ (τ a c) = a ∧ κ (τ a c) = c) :
    markList (4 ^ K * p) (fun t => zIdx (ρ t) (κ t) * p + R.getD t 0) m
      = zList K fun a c => if a < n ∧ c < n then vunit p (R.getD (τ a c) 0) else zeros p := by
  have hlenM : ∀ a c,
      (if a < n ∧ c < n then vunit p (R.getD (τ a c) 0) else zeros p).length = p :=
    fun _ _ => length_unitOrZero _ _ _
  refine List.ext_getElem (by rw [length_markList, length_zList _ _ hlenM]) fun i hi₁ hi₂ => ?_
  have hi : i < 4 ^ K * p := by rwa [length_markList] at hi₁
  have hp : 0 < p := by
    rcases Nat.eq_zero_or_pos p with h | h
    · rw [h] at hi; omega
    · exact h
  rw [← List.getD_eq_getElem _ 0 hi₁, ← List.getD_eq_getElem _ 0 hi₂, getD_markList _ _ hi]
  have hz : i / p < 4 ^ K := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hi)
  have hs : i % p < p := Nat.mod_lt _ hp
  have hsplit : i = i / p * p + i % p := (Nat.div_add_mod' i p).symm
  have hget :
      (zList K fun a c => if a < n ∧ c < n then vunit p (R.getD (τ a c) 0) else zeros p).getD i 0 =
        (if zRow (i / p) < n ∧ zCol (i / p) < n then
          vunit p (R.getD (τ (zRow (i / p)) (zCol (i / p))) 0) else zeros p).getD (i % p) 0 := by
    conv_lhs => rw [hsplit]
    exact List.getD_flatMap_range _ (fun _ _ => hlenM _ _) hz hs 0
  rw [hget]
  have hplace : ∀ t < m, zIdx (ρ t) (κ t) * p + R.getD t 0 = i → zIdx (ρ t) (κ t) = i / p :=
    fun t ht e => by
      rw [← e, Nat.mul_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt (hR t ht), Nat.add_zero]
  by_cases hac : zRow (i / p) < n ∧ zCol (i / p) < n
  · obtain ⟨g1, g2, g3⟩ := hnumber _ hac.1 _ hac.2
    rw [if_pos hac, getD_vunit hs]
    refine if_congr ⟨?_, fun e => ⟨_, g1, ?_⟩⟩ rfl rfl
    · rintro ⟨t, ht, e⟩
      have hRt := hR t ht
      have e1 := hplace t ht e
      have e2 : R.getD t 0 = i % p := by
        rw [← e, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hRt]
      rw [← e1, zRow_zIdx, zCol_zIdx, (hcoords t ht).2.2, e2]
    · rw [g2, g3, zIdx_zRow_zCol, ← e]
      exact hsplit.symm
  · rw [if_neg hac, getD_zeros, if_neg]
    rintro ⟨t, ht, e⟩
    have e1 := hplace t ht e
    exact hac ⟨by rw [← e1, zRow_zIdx]; exact (hcoords t ht).1,
      by rw [← e1, zCol_zIdx]; exact (hcoords t ht).2.1⟩

/-- The first matrix of the proof of Theorem 17, P, by marking. -/
theorem markList_eq_matPList {n K p : ℕ} (R : List ℕ) (hR : ∀ t < n * n, R.getD t 0 < p) :
    markList (4 ^ K * p) (fun t => (2 * spread (t / n) + 1 * spread (t % n)) * p + R.getD t 0)
      (n * n) = matPList n p K R := by
  have h := markList_eq_zList (K := K) (m := n * n) R (fun t => t / n) (fun t => t % n)
    (fun a c => a * n + c) hR
    (fun t ht => ⟨Nat.div_lt_of_lt_mul' ht, Nat.mod_lt_of_lt_mul ht, Nat.div_add_mod' _ _⟩)
      fun a ha c hc =>
      ⟨Nat.mul_add_lt_mul ha hc, Nat.mul_add_div_of_lt hc, Nat.mul_add_mod_of_lt hc⟩
  simpa only [zIdx, Nat.one_mul, matPList] using h

/-- The second matrix of the proof of Theorem 17, Q, by marking. -/
theorem markList_eq_matQList {n K p : ℕ} (R : List ℕ) (hR : ∀ t < n * n, R.getD t 0 < p) :
    markList (4 ^ K * p) (fun t => (1 * spread (t / n) + 2 * spread (t % n)) * p + R.getD t 0)
      (n * n) = matQList n p K R := by
  have h := markList_eq_zList (K := K) (m := n * n) R (fun t => t % n) (fun t => t / n)
    (fun c b => b * n + c) hR
    (fun t ht => ⟨Nat.mod_lt_of_lt_mul ht, Nat.div_lt_of_lt_mul' ht, Nat.div_add_mod' _ _⟩)
    fun c hc b hb => ⟨Nat.mul_add_lt_mul hb hc, Nat.mul_add_mod_of_lt hc, Nat.mul_add_div_of_lt hc⟩
  simpa only [zIdx, Nat.one_mul, Nat.add_comm (spread (_ / n)), matQList] using h

/-! ### The program -/

section buildZ

variable {μ μ' : ℕ → ℤ} {dst r mort n K p mx my : ℕ} {R : List ℕ}

namespace BuildZPre

/-- The residues lie outside the matrix, so they can be read at any time. -/
theorem readR (pre : BuildZPre lim μ dst r mort n K p R) (h : SameOutside μ μ' dst (4 ^ K * p))
    {t : ℕ} (ht : t < n * n) : μ' (r + t) = (R.getD t 0 : ℕ) := by
  light_facts pre
  exact pre.res.keep.read ht

/-- The table of places lies outside the matrix, so it can be read at any time. -/
theorem readM (pre : BuildZPre lim μ dst r mort n K p R) (h : SameOutside μ μ' dst (4 ^ K * p))
    {x : ℕ} (hx : x < n) : μ' (mort + x) = (spread x : ℕ) := by
  light_facts pre
  exact seg_spreadList_get pre.table.keep.seg (by omega)

end BuildZPre

open BuildZ in
/-- **The matrix is cleared.** -/
theorem buildZClear_spec (hw : (lim.space : ℤ) ≤ lim.word) {N₂ len : ℕ}
    (hlen : N₂ * N₂ * p = len) (hsq : N₂ * N₂ ≤ len) (hspace : dst + len < lim.space) :
    Ends lim P d buildZClear ⟨frame [dst, r, mort, n, N₂, p, mx, my], μ⟩ (11 * len + 14) fun σ' =>
      ∃ μ' : ℕ → ℤ,
        σ' = ⟨frame [dst, r, mort, n, N₂, p, mx, my, (dst + len : ℕ), (dst + len : ℕ)], μ'⟩ ∧
        Seg μ' dst (List.replicate len 0) ∧ SameOutside μ μ' dst len := by
  have hlenZ : (N₂ : ℤ) * N₂ * p = len := by exact_mod_cast hlen
  -- ptr := dst; end := dst + N2 N2 p
  light_set (dst : ℕ)
  light_set (dst + len : ℕ)
  -- while ptr < end
  refine Ends.whileConst (fun i σ => ∃ μ' : ℕ → ℤ,
      σ = ⟨frame [dst, r, mort, n, N₂, p, mx, my, (dst + i : ℕ), (dst + len : ℕ)], μ'⟩ ∧
      Seg μ' dst (List.replicate i 0) ∧ SameOutside μ μ' dst len) len 7
    ⟨μ, rfl, by simp, .refl⟩ ?round ?done (by light_time)
  case done =>
    rintro _ ⟨μ', rfl, hseg, hrest⟩
    exact ⟨by light_side, by light_side, μ', rfl, hseg, hrest⟩
  case round =>
    rintro i _ hi ⟨μ', rfl, hseg, hrest⟩
    refine ⟨by light_side, by light_side, ?_⟩
    -- mem[ptr] := 0; ptr := ptr + 1
    light_store (dst + i) 0
    light_set (dst + (i + 1) : ℕ)
    refine ⟨_, rfl, ?_, hrest.update ⟨by omega, by omega⟩ _⟩
    have hsnoc := hseg.snoc 0
    rw [List.length_replicate] at hsnoc
    rwa [List.replicate_succ']

open BuildZ in
/-- **The pair number t marks its cell.** -/
theorem buildZMark_spec (pre : BuildZPre lim μ dst r mort n K p R)
    (hplace : ∀ x < n, ∀ y < n, mx * spread x + my * spread y < 4 ^ K) {t : ℕ} (ht : t < n * n)
    (ptr e : ℤ) (hrest : SameOutside μ μ' dst (4 ^ K * p)) :
    Ends lim P d buildZMark
      ⟨frame [dst, r, mort, n, (2 ^ K : ℕ), p, mx, my, ptr, e, (n * n : ℕ), t, (t / n : ℕ),
        (t % n : ℕ)], μ'⟩ 24 fun σ' =>
      σ' = ⟨frame [dst, r, mort, n, (2 ^ K : ℕ), p, mx, my, ptr, e, (n * n : ℕ), t, (t / n : ℕ),
        (t % n : ℕ)], Function.update μ'
          (dst + ((mx * spread (t / n) + my * spread (t % n)) * p + R.getD t 0)) 1⟩ := by
  light_facts pre pre.res pre.table
  have hrow : t / n < n := Nat.div_lt_of_lt_mul' ht
  have hcol : t % n < n := Nat.mod_lt_of_lt_mul ht
  have hreadX := pre.readM hrest hrow
  have hreadY := pre.readM hrest hcol
  have hreadR := pre.readR hrest ht
  have hidx := Nat.mul_add_lt_mul (hplace _ hrow _ hcol) (pre.res.getD_lt ht)
  have hz := hplace _ hrow _ hcol
  have h4 : 4 ^ K ≤ 4 ^ K * p := Nat.le_mul_of_pos_right _ pre.p_pos
  generalize R.getD t 0 = rho at *
  generalize t / n = x at *
  generalize t % n = y at *
  generalize spread x = sx at *
  generalize spread y = sy at *
  have hidxZ : ((mx : ℤ) * sx + my * sy) * p + rho < (4 ^ K * p : ℕ) := by exact_mod_cast hidx
  have hzZ : (mx : ℤ) * sx + my * sy < (4 ^ K : ℕ) := by exact_mod_cast hz
  have hx0 : (0 : ℤ) ≤ (mx : ℤ) * sx := by positivity
  have hy0 : (0 : ℤ) ≤ (my : ℤ) * sy := by positivity
  have hp0 : (0 : ℤ) ≤ ((mx : ℤ) * sx + my * sy) * p := by positivity
  exact Ends.storeTo (dst + ((mx * sx + my * sy) * p + rho)) 1 rfl
    (by light_side [hreadX, hreadY, hreadR])

open BuildZ in
/-- **buildZ**, for any two multipliers that keep the places inside the matrix. -/
theorem buildZ_spec (pre : BuildZPre lim μ dst r mort n K p R)
    (hplace : ∀ x < n, ∀ y < n, mx * spread x + my * spread y < 4 ^ K) :
    Ends lim P d buildZBody ⟨frame [dst, r, mort, n, (2 ^ K : ℕ), p, mx, my], μ⟩
      (buildZTime n (2 ^ K) p) fun σ' =>
      Seg σ'.mem dst (markList (4 ^ K * p)
        (fun t => (mx * spread (t / n) + my * spread (t % n)) * p + R.getD t 0) (n * n)) ∧
        SameOutside μ σ'.mem dst (4 ^ K * p) := by
  light_facts pre pre.res pre.table
  have h44 : 2 ^ K * 2 ^ K = 4 ^ K := by rw [← mul_pow]; norm_num
  have h4 : 4 ^ K ≤ 4 ^ K * p := Nat.le_mul_of_pos_right _ pre.p_pos
  have h44p : 2 ^ K * 2 ^ K * p = 4 ^ K * p := by rw [h44]
  unfold buildZTime
  rw [h44]
  -- the matrix is cleared
  light_piece (buildZClear_spec pre.space_le h44p (by omega) pre.dst_le)
    with _ ⟨μ₁, rfl, hzero, hrest⟩
  -- nn := n n; x := 0; y := 0
  light_set (n * n : ℕ)
  light_set (0 : ℕ)
  light_set (0 : ℕ)
  -- for t < nn
  refine Ends.for (fun t σ => ∃ μ' : ℕ → ℤ,
      σ = ⟨frame [dst, r, mort, n, (2 ^ K : ℕ), p, mx, my, (dst + 4 ^ K * p : ℕ),
        (dst + 4 ^ K * p : ℕ), (n * n : ℕ), t, (t / n : ℕ), (t % n : ℕ)], μ'⟩ ∧
      Seg μ' dst (markList (4 ^ K * p)
        (fun t => (mx * spread (t / n) + my * spread (t % n)) * p + R.getD t 0) t) ∧
      SameOutside μ μ' dst (4 ^ K * p)) (n * n) 38 ?start ?round ?done ?bound
  case start =>
    refine ⟨μ₁, ?_, hzero, hrest⟩
    rw [update_frame_setLocal, Nat.zero_div, Nat.zero_mod]
    rfl
  case bound =>
    rintro t _ - - ⟨μ', rfl, -⟩
    simp
  case done =>
    rintro _ - ⟨μ', rfl, hseg, hr⟩
    exact ⟨hseg, hr⟩
  case round =>
    rintro t _ ht - ⟨μ', rfl, hseg, hr⟩
    have hn : 0 < n := Nat.pos_of_ne_zero fun e => by simp [e] at ht
    have hidx :=
      Nat.mul_add_lt_mul (hplace _ (Nat.div_lt_of_lt_mul' ht) _ (Nat.mod_lt_of_lt_mul ht))
      (pre.res.getD_lt ht)
    refine Ends.next 24 ((buildZMark_spec pre hplace ht _ _ hr).mono le_rfl ?_)
    rintro _ rfl
    refine Ends.nextPair ?_ hn (by omega) (by omega) rfl rfl rfl
    exact ⟨by simp, _, by rw [update_frame_setLocal]; rfl,
      hseg.update_in (by rw [length_markList]; exact hidx) 1,
      hr.update ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hidx _⟩ _⟩

/-- **buildZ with (mx, my) = (2, 1)**: the matrix P of the proof of Theorem 17 (not the program
`P`). -/
theorem buildZ_P_spec (pre : BuildZPre lim μ dst r mort n K p R) :
    Ends lim P d buildZBody ⟨frame [dst, r, mort, n, (2 ^ K : ℕ), p, 2, 1], μ⟩
      (buildZTime n (2 ^ K) p) fun σ' =>
      Seg σ'.mem dst (matPList n p K R) ∧ SameOutside μ σ'.mem dst (4 ^ K * p) := by
  have h := buildZ_spec (P := P) (d := d) (mx := 2) (my := 1) pre fun x hx y hy => by
    have := zIdx_lt (K := K) (lt_of_lt_of_le hx pre.n_le) (lt_of_lt_of_le hy pre.n_le)
    simpa [zIdx] using this
  rwa [markList_eq_matPList R fun t ht => pre.res.getD_lt ht] at h

/-- **buildZ with (mx, my) = (1, 2)**: the matrix Q of the proof of Theorem 17. -/
theorem buildZ_Q_spec (pre : BuildZPre lim μ dst r mort n K p R) :
    Ends lim P d buildZBody ⟨frame [dst, r, mort, n, (2 ^ K : ℕ), p, 1, 2], μ⟩
      (buildZTime n (2 ^ K) p) fun σ' =>
      Seg σ'.mem dst (matQList n p K R) ∧ SameOutside μ σ'.mem dst (4 ^ K * p) := by
  have h := buildZ_spec (P := P) (d := d) (mx := 1) (my := 2) pre fun x hx y hy => by
    have := zIdx_lt (K := K) (lt_of_lt_of_le hy pre.n_le) (lt_of_lt_of_le hx pre.n_le)
    simp only [zIdx] at this
    omega
  rwa [markList_eq_matQList R fun t ht => pre.res.getD_lt ht] at h

end buildZ

/-- **buildZ** as a procedure, for the matrix P. -/
theorem buildZ_P_meets {μ : ℕ → ℤ} {q dst r mort n K p : ℕ} {R : List ℕ}
    (hP : P[q]? = some buildZBody) (pre : BuildZPre lim μ dst r mort n K p R) :
    Meets lim P q d [dst, r, mort, n, (2 ^ K : ℕ), p, 2, 1] μ (buildZTime n (2 ^ K) p) fun _ μ' =>
      Seg μ' dst (matPList n p K R) ∧ SameOutside μ μ' dst (4 ^ K * p) :=
  Meets.of_body hP (buildZ_P_spec pre)

/-- **buildZ** as a procedure, for the matrix Q. -/
theorem buildZ_Q_meets {μ : ℕ → ℤ} {q dst r mort n K p : ℕ} {R : List ℕ}
    (hP : P[q]? = some buildZBody) (pre : BuildZPre lim μ dst r mort n K p R) :
    Meets lim P q d [dst, r, mort, n, (2 ^ K : ℕ), p, 1, 2] μ (buildZTime n (2 ^ K) p) fun _ μ' =>
      Seg μ' dst (matQList n p K R) ∧ SameOutside μ μ' dst (4 ^ K * p) :=
  Meets.of_body hP (buildZ_Q_spec pre)

/-! ## The matrices P and Q as lists -/

/-- The matrix P has 4^K vectors of p numbers. -/
theorem length_matPList (n p K : ℕ) (R : List ℕ) : (matPList n p K R).length = 4 ^ K * p :=
  length_zList _ _ fun _ _ => length_unitOrZero _ _ _

/-- The matrix Q has 4^K vectors of p numbers. -/
theorem length_matQList (n p K : ℕ) (R : List ℕ) : (matQList n p K R).length = 4 ^ K * p :=
  length_zList _ _ fun _ _ => length_unitOrZero _ _ _

/-- The entries of a unit vector and of the zero vector are 0 or 1. -/
theorem absLe_unitOrZero (c : Prop) [Decidable c] (p k : ℕ) :
    AbsLe (if c then vunit p k else zeros p) 1 := by
  intro x hx
  split_ifs at hx
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    split_ifs <;> simp
  · rw [zeros, List.mem_replicate] at hx
    simp [hx.2]

/-- The entries of a matrix of unit vectors and zero vectors are 0 or 1. -/
theorem absLe_zList_unit (K : ℕ) (M : ℕ → ℕ → List ℤ) (hM : ∀ a c, AbsLe (M a c) 1) :
    AbsLe (zList K M) 1 := by
  intro x hx
  obtain ⟨z, -, hz⟩ := List.mem_flatMap.1 hx
  exact hM _ _ x hz

/-- The entries of P are 0 or 1. -/
theorem absLe_matPList (n p K : ℕ) (R : List ℕ) : AbsLe (matPList n p K R) 1 :=
  absLe_zList_unit _ _ fun _ _ => absLe_unitOrZero _ _ _

/-- The entries of Q are 0 or 1. -/
theorem absLe_matQList (n p K : ℕ) (R : List ℕ) : AbsLe (matQList n p K R) 1 :=
  absLe_zList_unit _ _ fun _ _ => absLe_unitOrZero _ _ _

end Light.Sec3

end
end

section

/-!
# The prime that is chosen (proof of Theorem 17)

`chosenPrime n D AB BC AC` is the first prime of the window `√D/2 ≤ p < √D` at which the count,
computed with Strassen's algorithm from the three lists of weights, is smallest.  Here
`triOf n AB BC AC` is the instance of Exact Triangle whose weights are read from the three lists:
`w(a,b)` at `a n + b` of `AB`, `w(b,c)` at `b n + c` of `BC`, `w(a,c)` at `a n + c` of `AC`.

* The computed count is the count of the proof of Theorem 17 at every prime of the window
  (`countOf_eq`), so the chosen prime is a selected prime in the sense of the proof of Theorem 17,
  "We select the prime with the smallest count" (`chosenPrime_isSelected`).  It lies between 2 and
  `⌊√D⌋` (`two_le_chosenPrime`, `chosenPrime_le_sqrt`).
* A program finds it in one pass over the primes: `bestOf f L i` is the best of the first `i`
  elements of a list (`bestOf_one`, `bestOf_succ`, `bestOf_length`).
* The paper bounds the weights by `n^ν`; a program has a bound `U`.  `kappaOf n U` is the least
  exponent `κ ≥ 1` with `U ≤ n^κ`, and with it the bound of the proof of Theorem 17 on the number
  `F(p)` of false positives, that is, of triples with `S(a,b,c) ≠ 0` and `p ∣ S(a,b,c)`, holds for
  the chosen prime (`F_chosenPrime_le`).
-/

@[expose] public section

namespace ThreeSumApsp.Spec

/-! ## The chosen prime -/

/-- "We select the prime with the smallest count" (the first such prime; 0 if the window has no
prime). -/
def chosenPrime (n D : ℕ) (AB BC AC : List ℤ) : ℕ :=
  ((primesList D).argmin fun p => (countOf n p AB BC AC).toNat).getD 0

section Chosen

variable {n D : ℕ} (AB BC AC : List ℤ)

/-- **The chosen prime is a selected prime** (proof of Theorem 17: "We select the prime with the
smallest count"). -/
theorem chosenPrime_isSelected (hD : 16 ≤ D) :
    (triOf n AB BC AC).IsSelectedPrime D (chosenPrime n D AB BC AC) := by
  -- The window has a prime `p₀`, so `List.argmin` returns `some m`, and the default 0 of
  -- `chosenPrime` is never used.
  obtain ⟨p₀, hp₀, -⟩ := TriangleInstance.exists_isSelectedPrime (triOf n AB BC AC) D hD
  rw [primesInRange_eq, List.mem_toFinset] at hp₀
  obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1
    (mt (List.argmin_eq_none (f := fun p => (countOf n p AB BC AC).toNat)).1
      (List.ne_nil_of_mem hp₀))
  -- The computed count is the count of the proof of Theorem 17 at every prime of the window.
  have hcount : ∀ q ∈ primesList D,
      (triOf n AB BC AC).countZeroMod q = (countOf n q AB BC AC).toNat := fun q hq => by
    rw [countOf_eq n AB BC AC (mem_primesList.1 hq).1.ne_zero, Int.toNat_natCast]
  rw [chosenPrime, hm, Option.getD_some, TriangleInstance.IsSelectedPrime, primesInRange_eq]
  refine ⟨List.mem_toFinset.2 (List.argmin_mem hm), fun q hq => ?_⟩
  rw [hcount m (List.argmin_mem hm), hcount q (List.mem_toFinset.1 hq)]
  exact List.le_of_mem_argmin (f := fun p => (countOf n p AB BC AC).toNat)
    (List.mem_toFinset.1 hq) hm

/-- The chosen prime is a prime of the window. -/
theorem chosenPrime_mem (hD : 16 ≤ D) : chosenPrime n D AB BC AC ∈ primesInRange D :=
  (chosenPrime_isSelected AB BC AC hD).1

/-- The chosen number is in the list of the primes of the window. -/
private theorem chosenPrime_mem_primesList (hD : 16 ≤ D) :
    chosenPrime n D AB BC AC ∈ primesList D := by
  have hmem := chosenPrime_mem (n := n) AB BC AC hD
  rwa [primesInRange_eq, List.mem_toFinset] at hmem

/-- The chosen prime is at least 2. -/
theorem two_le_chosenPrime (hD : 16 ≤ D) : 2 ≤ chosenPrime n D AB BC AC :=
  (mem_primesList.1 (chosenPrime_mem_primesList AB BC AC hD)).1.two_le

/-- The chosen prime is at most `⌊√D⌋`. -/
theorem chosenPrime_le_sqrt (hD : 16 ≤ D) : chosenPrime n D AB BC AC ≤ Nat.sqrt D :=
  le_sqrt_of_mem_primesList (chosenPrime_mem_primesList AB BC AC hD)

end Chosen

/-! ## The smallest count, by one pass -/

/-- The first of the first `i` elements of a list at which `f` is smallest; 0 for `i = 0`. -/
def bestOf (f : ℕ → ℕ) (L : List ℕ) (i : ℕ) : ℕ := ((L.take i).argmin f).getD 0

/-- The first element is the best of one. -/
theorem bestOf_one (f : ℕ → ℕ) (L : List ℕ) : bestOf f L 1 = L.getD 0 0 := by
  cases L <;> simp [bestOf]

/-- One more element: it is the best so far exactly if `f` is smaller there. -/
theorem bestOf_succ (f : ℕ → ℕ) (L : List ℕ) {i : ℕ} (hi : 1 ≤ i) (hiL : i < L.length) :
    bestOf f L (i + 1) = if f L[i] < f (bestOf f L i) then L[i] else bestOf f L i := by
  rw [bestOf, bestOf, List.take_succ_eq_append_getElem hiL, List.argmin_concat]
  cases h : (L.take i).argmin f with
  | none => exact absurd (List.argmin_eq_none.1 h) (List.ne_nil_of_length_pos (by simp; omega))
  | some c => simp only [Option.getD_some]; split_ifs <;> rfl

/-- The best of all the elements is what `List.argmin` returns. -/
theorem bestOf_length (f : ℕ → ℕ) (L : List ℕ) : (L.argmin f).getD 0 = bestOf f L L.length := by
  rw [bestOf, List.take_length]

/-! ## False positives, in terms of a bound on the weights -/

/-- The least exponent `κ ≥ 1` with `U ≤ n^κ`. -/
noncomputable def kappaOf (n U : ℕ) : ℝ := max 1 (Real.log U / Real.log n)

/-- The exponent is at least 1. -/
theorem one_le_kappaOf (n U : ℕ) : 1 ≤ kappaOf n U := le_max_left _ _

/-- `U ≤ n^κ` for this exponent. -/
theorem le_rpow_kappaOf {n U : ℕ} (hn : 2 ≤ n) (hU : 1 ≤ U) :
    (U : ℝ) ≤ (n : ℝ) ^ kappaOf n U := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hU0 : (0 : ℝ) < (U : ℝ) := by exact_mod_cast hU
  calc (U : ℝ) = (n : ℝ) ^ Real.logb n U := (Real.rpow_logb (by linarith) hn1.ne' hU0).symm
    _ ≤ (n : ℝ) ^ kappaOf n U := Real.rpow_le_rpow_of_exponent_le hn1.le (le_max_right _ _)

/-- It is the least such exponent. -/
theorem kappaOf_le {n U : ℕ} (hn : 2 ≤ n) (hU : 1 ≤ U) {κ' : ℝ} (h1 : 1 ≤ κ')
    (h : (U : ℝ) ≤ (n : ℝ) ^ κ') : kappaOf n U ≤ κ' := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hU0 : (0 : ℝ) < (U : ℝ) := by exact_mod_cast hU
  refine max_le h1 ?_
  rw [div_le_iff₀ (Real.log_pos hn1), ← Real.log_rpow (by linarith)]
  exact Real.log_le_log hU0 h

/-- Weights of absolute value at most `U` are at most `n^κ`. -/
theorem weightsPolyBounded_kappaOf {n U : ℕ} (hn : 2 ≤ n) (hU : 1 ≤ U) {AB BC AC : List ℤ}
    (hAB : AbsLe AB U) (hBC : AbsLe BC U) (hAC : AbsLe AC U) :
    (triOf n AB BC AC).WeightsPolyBounded (kappaOf n U) := by
  have key : ∀ l : List ℤ, AbsLe l U → ∀ i,
      ((|l.getD i 0| : ℤ) : ℝ) ≤ (n : ℝ) ^ kappaOf n U := fun l hl i =>
    le_trans (by exact_mod_cast AbsLe.abs_getD_le (Int.natCast_nonneg U) hl i)
      (le_rpow_kappaOf hn hU)
  exact ⟨fun a b => key AB hAB _, fun b c => key BC hBC _, fun a c => key AC hAC _⟩

/-- **The number of false positives of the chosen prime** (proof of Theorem 17:
"F(p) = O(n³ log(3n^ν)/√D) = O(ν n³ log n/√D)"), with the constant `Hashing.falsePositiveConst`. -/
theorem F_chosenPrime_le {n D U : ℕ} (hD : 16 ≤ D) (hDn : D ≤ n) (hU : 1 ≤ U) {AB BC AC : List ℤ}
    (hAB : AbsLe AB U) (hBC : AbsLe BC U) (hAC : AbsLe AC U) :
    ((triOf n AB BC AC).F (chosenPrime n D AB BC AC) : ℝ) ≤
      Hashing.falsePositiveConst * (kappaOf n U * (n : ℝ) ^ 3 * Real.log n / Real.sqrt D) :=
  Hashing.F_le_falsePositiveConst_mul hD hDn (one_le_kappaOf n U) _
    (weightsPolyBounded_kappaOf (by omega) hU hAB hBC hAC) (chosenPrime_isSelected AB BC AC hD)

end ThreeSumApsp.Spec

end
end

section

/-!
# The parameters of Theorems 17 and 19, without division and without roots

The proof of Theorem 19 chooses D as "the largest power of four with D ≤ n^{1/18}"
and g := ⌈D^{1/36}⌉, or D := ⌊n^{1/18}⌋ and g := ⌈D^{0.0315}⌉; the reduction of Theorem 17 uses
⌊n²/√D⌋ and quotients rounded up.  The language has neither division nor roots, so all of these are
found by counting up.  A power is compared with a bound without forming a number above the bound
times the base.

* powLt(g, e, t), for g ≥ 1, returns 1 if g^e < t, and 0 if not (`powLt_meets`); what it holds after
  i factors is `capPow g t i`.
* rootCeil(e, t) returns the least g with g^e ≥ t (`rootCeil_meets`).
* The four parameters; 5 and 26 stand for the two routes of Theorem 19, through Theorem 5 and
  through Corollary 26.  d5(n) returns the largest power of four that is at most n^{1/18}, g5(D)
  returns ⌈D^{1/36}⌉, d26(n) returns ⌊n^{1/18}⌋, and g26(D) returns ⌈D^{0.0315}⌉; g5 and g26
  are for D ≥ 1 (`d5_spec`, `g5_spec`, `d26_spec`, `g26_spec`).
* queryCapNat(n, D) returns ⌊n²/√D⌋, and ceilDiv(a, b) returns ⌈a/b⌉ (`queryCapNat_meets`,
  `ceilDiv_meets`).

No routine touches the memory.
-/

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

variable {lim : Limits} {P : Program} {d : ℕ}

/-! ## Comparing a power with a bound -/

/-- The powers of g, as long as they are below t: the value stays as it is once it has reached
t. -/
def capPow (g t : ℕ) : ℕ → ℕ
  | 0 => 1
  | i + 1 => if capPow g t i < t then capPow g t i * g else capPow g t i

/-- One more factor. -/
theorem capPow_succ (g t i : ℕ) :
    capPow g t (i + 1) = if capPow g t i < t then capPow g t i * g else capPow g t i := rfl

/-- Below t the value is the power, and a value that has reached t shows that the power has. -/
theorem capPow_spec {g : ℕ} (hg : 1 ≤ g) (t i : ℕ) :
    (capPow g t i < t → capPow g t i = g ^ i) ∧ (t ≤ capPow g t i → t ≤ g ^ i) := by
  induction i with
  | zero => simp [capPow]
  | succ i ih =>
    rw [capPow_succ]
    split_ifs with h
    · rw [ih.1 h, pow_succ]
      exact ⟨fun _ => rfl, fun h' => h'⟩
    · exact ⟨fun h' => absurd h' h,
        fun _ => (ih.2 (not_lt.1 h)).trans (Nat.pow_le_pow_right hg (Nat.le_succ i))⟩

/-- The value is below t exactly if the power is. -/
theorem capPow_lt_iff {g : ℕ} (hg : 1 ≤ g) (t i : ℕ) : capPow g t i < t ↔ g ^ i < t := by
  obtain ⟨hlow, hhigh⟩ := capPow_spec hg t i
  exact ⟨fun h => hlow h ▸ h, fun h => not_le.1 fun hc => absurd (hhigh hc) (not_le.2 h)⟩

namespace PowLt

/-- The local variables of powLt: the arguments g, e, t; the number of factors so far; their
product (Acc). -/
abbrev Base : ℕ := 0
@[inherit_doc Base] abbrev Exp : ℕ := 1
@[inherit_doc Base] abbrev Bound : ℕ := 2
@[inherit_doc Base] abbrev Cnt : ℕ := 3
@[inherit_doc Base] abbrev Acc : ℕ := 4

end PowLt

open PowLt in
/-- powLt(g, e, t). -/
def powLtBody : Stmt :=
  .set Cnt (k 0) ;;
  .set Acc (k 1) ;;
  .while (v Cnt <' v Exp) (
    .ite (v Acc <' v Bound) (.set Acc (v Acc *' v Base)) .skip ;;
    .set Cnt (v Cnt +' k 1)) ;;
  .ite (v Acc <' v Bound) (.set Base (k 1)) (.set Base (k 0))

/-- **powLt**, for g ≥ 1, returns 1 if g^e < t and 0 if not, in at most 16 e + 14 steps.  It forms
no number above t g + e + 1. -/
theorem powLt_meets {μ : ℕ → ℤ} {pPow g e t : ℕ} (hP : P[pPow]? = some powLtBody) (hg : 1 ≤ g)
    (hword : ((t * g + e + 1 : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P pPow d [g, e, t] μ (16 * e + 14) fun r μ' =>
      r = (if g ^ e < t then 1 else 0) ∧ μ' = μ := by
  refine .of_body hP ?_
  push_cast at hword
  have htg : (0 : ℤ) ≤ (t : ℤ) * g := by positivity
  -- cnt := 0; prod := 1
  light_set (0 : ℕ)
  light_set (1 : ℕ)
  -- while cnt < e.  Before round i, cnt = i and prod = capPow g t i.
  refine Ends.next _ (Ends.whileBlock
    (fun i σ => σ = ⟨frame [g, e, t, i, (capPow g t i : ℕ)], μ⟩) e (by simp [capPow]) ?round ?done
    le_rfl) (by simp; omega)
  case round =>
    rintro i _ hi rfl
    rw [capPow_succ]
    generalize capPow g t i = c
    -- if prod < t then prod := prod * g; cnt := cnt + 1
    by_cases hlt : c < t
    · have hmul : (c : ℤ) * g ≤ t * g := by exact_mod_cast Nat.mul_le_mul_right g hlt.le
      have hmul0 : (0 : ℤ) ≤ (c : ℤ) * g := by positivity
      exact ⟨by light_side, by light_side, by light_side [hlt],
        by simp [update_frame_setLocal, hlt]⟩
    · exact ⟨by light_side, by light_side, by simp [abs_le, hlt]; omega,
        by simp [update_frame_setLocal, hlt]⟩
  case done =>
    rintro _ rfl
    have hiff := capPow_lt_iff hg t e
    -- return 1 if prod < t, and 0 if not
    refine ⟨by light_side, by light_side,
      Ends.iteLast (fun h => ?_) (fun h => ?_) (hT := by simp; omega)⟩
    · have hlt : g ^ e < t := hiff.1 (by simpa using h)
      exact Ends.setTo 1 (by simp [hlt]) (hT := by simp; omega)
    · have hlt : ¬ g ^ e < t := fun h' => h (by simpa using hiff.2 h')
      exact Ends.setTo 0 (by simp [hlt]) (hT := by simp; omega)

/-! ## Roots, rounded up -/

namespace RootCeil

/-- The local variables of rootCeil: the arguments e, t; the candidate g; whether g^e < t. -/
abbrev Exp : ℕ := 0
@[inherit_doc Exp] abbrev Bound : ℕ := 1
@[inherit_doc Exp] abbrev Cand : ℕ := 2
@[inherit_doc Exp] abbrev More : ℕ := 3

end RootCeil

open RootCeil in
/-- rootCeil(e, t), over the procedure pPow (powLt). -/
def rootCeilBody (pPow : ℕ) : Stmt :=
  .set Cand (k 1) ;;
  .call pPow [v Cand, v Exp, v Bound] More ;;
  .while (v More =' k 1) (
    .set Cand (v Cand +' k 1) ;;
    .call pPow [v Cand, v Exp, v Bound] More) ;;
  .set Exp (v Cand)

/-- The time of rootCeil. -/
def tRootCeil (e t : ℕ) : ℕ := rootCeil e t * (16 * e + 27)

/-- **rootCeil** returns the least g with g^e ≥ t, for e ≥ 1 and t ≥ 1.  It forms no number above t
times the result plus e + 1. -/
theorem rootCeil_meets {μ : ℕ → ℤ} {pRoot pPow e t : ℕ} (hR : P[pRoot]? = some (rootCeilBody pPow))
    (hP : P[pPow]? = some powLtBody) (he : e ≠ 0) (ht : 1 ≤ t)
    (hword : ((t * rootCeil e t + e + 1 : ℕ) : ℤ) ≤ lim.word) (hd : d < lim.depth) :
    Meets lim P pRoot d [e, t] μ (tRootCeil e t) fun r μ' => r = (rootCeil e t : ℕ) ∧ μ' = μ := by
  refine .of_body hR ?_
  have key : ∀ g, g ^ e < t ↔ g < rootCeil e t := fun g => by
    rw [← not_le, ← not_le, rootCeil_le_iff he ht]
  have hpos : 1 ≤ rootCeil e t := Nat.succ_le_succ (Nat.zero_le _)
  unfold tRootCeil
  generalize rootCeil e t = G at key hpos hword
  obtain ⟨y, rfl⟩ : ∃ y, G = y + 1 := ⟨G - 1, by omega⟩
  have hyt : y + 1 ≤ t * (y + 1) := Nat.le_mul_of_pos_left _ ht
  -- The test of a candidate g ≤ y + 1.
  have test : ∀ g, 1 ≤ g → g ≤ y + 1 → Meets lim P pPow (d + 1) [g, e, t] μ (16 * e + 14)
      fun r μ' => r = (if g < y + 1 then 1 else 0) ∧ μ' = μ := fun g hg hgy => by
    have hle : t * g + e + 1 ≤ t * (y + 1) + e + 1 := by
      have := Nat.mul_le_mul_left t hgy
      omega
    simpa only [key] using powLt_meets hP hg ((Int.ofNat_le.2 hle).trans hword)
  -- cand := 1; more := powLt(cand, e, t)
  light_set (1 : ℕ)
  light_call (test 1 le_rfl hpos) with _ μ' ⟨rfl, hμ⟩
  rw [hμ]
  -- while more = 1.  Before round i, cand = i + 1.
  refine Ends.next _ (Ends.whileConst
    (fun i σ => σ = ⟨frame [e, t, (i + 1 : ℕ), if i + 1 < y + 1 then 1 else 0], μ⟩) y (16 * e + 23)
    (by simp) ?round ?done le_rfl) (by simp; ring_nf; omega)
  case round =>
    rintro i _ hi rfl
    -- cand := cand + 1; more := powLt(cand, e, t)
    refine ⟨by light_side, by simp [hi], Ends.setToThen (i + 1 + 1 : ℕ)
      (Ends.callTo (test (i + 1 + 1) (by omega) (by omega)) ?_)⟩
    rintro _ μ' ⟨rfl, hμ⟩
    simp [hμ]
  case done =>
    rintro _ rfl
    -- return cand
    exact ⟨by light_side, by simp, Ends.setTo (y + 1 : ℕ) (by simp) (hT := by simp; ring_nf; omega)⟩

/-- Rounding a root down is rounding the root of the next number up, minus one. -/
theorem rootCeil_succ {e : ℕ} (he : e ≠ 0) (t : ℕ) : rootCeil e (t + 1) = rootFloor e t + 1 := by
  have h : ∀ g, rootCeil e (t + 1) ≤ g ↔ rootFloor e t + 1 ≤ g := fun g => by
    rw [rootCeil_le_iff he (by omega), Nat.succ_le_iff, Nat.succ_le_iff, ← not_le, ← not_le,
      le_rootFloor_iff he]
  exact le_antisymm ((h _).2 le_rfl) ((h _).1 le_rfl)

/-! ## The four parameters of the proof of Theorem 19 -/

/-- d26(n), over the procedure pRoot (rootCeil): ⌊n^{1/18}⌋.  Local 0 is the argument, local 1 takes
⌈(n + 1)^{1/18}⌉. -/
def d26Body (pRoot : ℕ) : Stmt :=
  .call pRoot [k 18, v 0 +' k 1] 1 ;;
  .set 0 (v 1 -' k 1)

/-- The time of d26. -/
def tD26 (n : ℕ) : ℕ := (paramD₂₆Nat n + 1) * 315 + 10

/-- **d26** returns ⌊n^{1/18}⌋. -/
theorem d26_spec {μ : ℕ → ℤ} {pRoot pPow n : ℕ} (hR : P[pRoot]? = some (rootCeilBody pPow))
    (hP : P[pPow]? = some powLtBody)
    (hword : (((n + 1) * (paramD₂₆Nat n + 1) + 19 : ℕ) : ℤ) ≤ lim.word) (hd : d + 1 < lim.depth) :
    Ends lim P d (d26Body pRoot) ⟨frame [n], μ⟩ (tD26 n) fun σ' =>
      σ'.loc 0 = (paramD₂₆Nat n : ℕ) ∧ σ'.mem = μ := by
  have hroot : rootCeil 18 (n + 1) = paramD₂₆Nat n + 1 := rootCeil_succ (by norm_num) n
  have hn : n + 1 ≤ (n + 1) * (paramD₂₆Nat n + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hD : paramD₂₆Nat n + 1 ≤ (n + 1) * (paramD₂₆Nat n + 1) := Nat.le_mul_of_pos_left _ (by omega)
  -- root := rootCeil(18, n + 1)
  refine Ends.callToThen (rootCeil_meets (e := 18) (t := n + 1) hR hP (by norm_num) (by omega)
    (by rw [hroot]; exact hword) (by omega)) ?_ (hT := by simp [tD26, tRootCeil, hroot]; omega)
  rintro _ μ' ⟨rfl, hμ⟩
  -- return root - 1
  rw [hroot, hμ]
  exact Ends.setTo (paramD₂₆Nat n) (by simp) (hT := by simp [tD26, tRootCeil, hroot]; omega)

/-- **d26** as a procedure. -/
theorem d26_meets {μ : ℕ → ℤ} {pD26 pRoot pPow n : ℕ} (hD : P[pD26]? = some (d26Body pRoot))
    (hR : P[pRoot]? = some (rootCeilBody pPow)) (hP : P[pPow]? = some powLtBody)
    (hword : (((n + 1) * (paramD₂₆Nat n + 1) + 19 : ℕ) : ℤ) ≤ lim.word) (hd : d + 1 < lim.depth) :
    Meets lim P pD26 d [n] μ (tD26 n) fun r μ' => r = (paramD₂₆Nat n : ℕ) ∧ μ' = μ :=
  Meets.of_body hD (d26_spec hR hP hword hd)

/-- d5(n), over the procedure pD26: the largest power of four that is at most n^{1/18}.  Local 0 is
the argument, local 1 is ⌊n^{1/18}⌋, local 2 the power of four. -/
def d5Body (pD26 : ℕ) : Stmt :=
  .call pD26 [v 0] 1 ;;
  .set 2 (k 1) ;;
  .while (k 4 *' v 2 ≤' v 1) (.set 2 (k 4 *' v 2)) ;;
  .set 0 (v 2)

/-- The time of d5. -/
def tD5 (n : ℕ) : ℕ := tD26 n + 12 * Nat.log 4 (paramD₂₆Nat n) + 15

/-- The test of the loop of d5: 4^(i+1) ≤ y if and only if i < ⌊log₄ y⌋. -/
theorem four_mul_pow_le_iff (y i : ℕ) : 4 * 4 ^ i ≤ y ↔ i < Nat.log 4 y := by
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp
  · rw [Nat.mul_comm, ← pow_succ, ← Nat.le_log_iff_pow_le (by norm_num) hy.ne', Nat.succ_le_iff]

/-- **d5** returns the largest power of four that is at most n^{1/18}. -/
theorem d5_spec {μ : ℕ → ℤ} {pD26 pRoot pPow n : ℕ} (hD : P[pD26]? = some (d26Body pRoot))
    (hR : P[pRoot]? = some (rootCeilBody pPow)) (hP : P[pPow]? = some powLtBody)
    (hword : (((n + 1) * (paramD₂₆Nat n + 1) + 19 : ℕ) : ℤ) ≤ lim.word)
    (hword4 : ((4 * (paramD₂₆Nat n + 1) : ℕ) : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth) :
    Ends lim P d (d5Body pD26) ⟨frame [n], μ⟩ (tD5 n) fun σ' =>
      σ'.loc 0 = (paramD₅Nat n : ℕ) ∧ σ'.mem = μ := by
  rw [show paramD₅Nat n = 4 ^ Nat.log 4 (paramD₂₆Nat n) by
    rw [paramD₅Nat, findGreatest_four_pow, paramD₂₆Nat]]
  unfold tD5
  -- root := d26(n)
  light_call (d26_meets hD hR hP hword (by omega)) with _ μ' ⟨rfl, hμ⟩
  rw [hμ]
  have test := four_mul_pow_le_iff (paramD₂₆Nat n)
  generalize paramD₂₆Nat n = y at hword4 test
  generalize Nat.log 4 y = L at test
  -- pow := 1
  light_set (1 : ℕ)
  -- while 4 pow ≤ root: pow := 4 pow.  Before round i, pow = 4^i.
  refine Ends.next _ (Ends.whileBlock (fun i σ => σ = ⟨frame [n, y, (4 ^ i : ℕ)], μ⟩) L (by simp)
    ?round ?done le_rfl)
  case round =>
    rintro i _ hi rfl
    have hle := (test i).2 hi
    rw [pow_succ, Nat.mul_comm]
    generalize 4 ^ i = q at hle
    exact ⟨by light_side, by light_side, by light_side, by simp [update_frame_setLocal]⟩
  case done =>
    rintro _ rfl
    have hnot := mt (test L).1 (lt_irrefl L)
    have hprev : L = 0 ∨ 4 ^ L ≤ y := by
      rcases Nat.eq_zero_or_pos L with h | h
      · exact Or.inl h
      · obtain ⟨i, rfl⟩ : ∃ i, L = i + 1 := ⟨L - 1, by omega⟩
        exact Or.inr (by rw [pow_succ, Nat.mul_comm]; exact (test i).2 (Nat.lt_succ_self i))
    have hsmall : 4 ^ L ≤ y + 1 := by
      rcases hprev with rfl | h
      · simp
      · omega
    generalize 4 ^ L = q at hnot hsmall
    -- return pow
    exact ⟨by light_side, by light_side, Ends.setTo q (by simp)⟩

/-- g5(D), over the procedure pRoot: ⌈D^{1/36}⌉. -/
def g5Body (pRoot : ℕ) : Stmt := .call pRoot [k 36, v 0] 0

/-- The time of g5. -/
def tG5 (D : ℕ) : ℕ := paramG₅Nat D * 603 + 4

/-- **g5** returns ⌈D^{1/36}⌉, for D ≥ 1. -/
theorem g5_spec {μ : ℕ → ℤ} {pRoot pPow D : ℕ} (hR : P[pRoot]? = some (rootCeilBody pPow))
    (hP : P[pPow]? = some powLtBody) (hD : 1 ≤ D)
    (hword : ((D * paramG₅Nat D + 37 : ℕ) : ℤ) ≤ lim.word) (hd : d + 1 < lim.depth) :
    Ends lim P d (g5Body pRoot) ⟨frame [D], μ⟩ (tG5 D) fun σ' =>
      σ'.loc 0 = (paramG₅Nat D : ℕ) ∧ σ'.mem = μ := by
  have hpos : (0 : ℤ) ≤ ((D * paramG₅Nat D : ℕ) : ℤ) := Int.natCast_nonneg _
  rw [Nat.cast_add] at hword
  refine Ends.callTo (rootCeil_meets (e := 36) (t := D) hR hP (by norm_num) hD
    (by exact_mod_cast hword) (by omega)) (fun r μ' h => by simpa [paramG₅Nat] using h)
    (hT := by simp [tG5, tRootCeil, paramG₅Nat]; omega)

/-- g26(D), over the procedure pRoot: ⌈D^{0.0315}⌉, the least g with g^2000 ≥ D^63.  Local 0 is the
argument, local 1 counts the factors, local 2 is their product. -/
def g26Body (pRoot : ℕ) : Stmt :=
  .set 1 (k 0) ;;
  .set 2 (k 1) ;;
  .while (v 1 <' k 63) (
    .set 2 (v 2 *' v 0) ;;
    .set 1 (v 1 +' k 1)) ;;
  .call pRoot [k 2000, v 2] 0

/-- The time of g26. -/
def tG26 (D : ℕ) : ℕ := paramG₂₆Nat D * 32027 + 768

/-- **g26** returns ⌈D^{0.0315}⌉, for D ≥ 1. -/
theorem g26_spec {μ : ℕ → ℤ} {pRoot pPow D : ℕ} (hR : P[pRoot]? = some (rootCeilBody pPow))
    (hP : P[pPow]? = some powLtBody) (hD : 1 ≤ D)
    (hword : ((D ^ 63 * paramG₂₆Nat D + 2001 : ℕ) : ℤ) ≤ lim.word) (hd : d + 1 < lim.depth) :
    Ends lim P d (g26Body pRoot) ⟨frame [D], μ⟩ (tG26 D) fun σ' =>
      σ'.loc 0 = (paramG₂₆Nat D : ℕ) ∧ σ'.mem = μ := by
  have hpos : 1 ≤ paramG₂₆Nat D := Nat.succ_le_succ (Nat.zero_le _)
  have hfits : ((D ^ 63 + 2001 : ℕ) : ℤ) ≤ lim.word := le_trans
    (by exact_mod_cast Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hpos) 2001) hword
  rw [Nat.cast_add] at hfits
  have hpow0 : (0 : ℤ) ≤ ((D ^ 63 : ℕ) : ℤ) := Int.natCast_nonneg _
  unfold tG26
  -- cnt := 0; prod := 1
  light_set (0 : ℕ)
  light_set (1 : ℕ)
  -- while cnt < 63: prod := prod * D; cnt := cnt + 1.  Before round i, prod = D^i.
  refine Ends.next _ (Ends.whileBlock (fun i σ => σ = ⟨frame [D, i, (D ^ i : ℕ)], μ⟩) 63 (by simp)
    ?round ?done le_rfl)
  case round =>
    rintro i _ hi rfl
    have hle : ((D ^ (i + 1) : ℕ) : ℤ) ≤ ((D ^ 63 : ℕ) : ℤ) := by
      exact_mod_cast Nat.pow_le_pow_right hD hi
    have hmul : ((D ^ i : ℕ) : ℤ) * D = ((D ^ (i + 1) : ℕ) : ℤ) := by push_cast; ring
    have hmul0 : (0 : ℤ) ≤ ((D ^ (i + 1) : ℕ) : ℤ) := Int.natCast_nonneg _
    generalize ((D ^ (i + 1) : ℕ) : ℤ) = q' at hle hmul hmul0
    generalize ((D ^ i : ℕ) : ℤ) = q at hmul
    exact ⟨by light_side, by light_side, by light_side [hmul],
      by simp [update_frame_setLocal, hmul]⟩
  case done =>
    rintro _ rfl
    -- return rootCeil(2000, prod)
    exact ⟨by light_side, by light_side,
      Ends.callTo (rootCeil_meets (e := 2000) (t := D ^ 63) hR hP (by norm_num)
        (Nat.one_le_pow _ _ hD) hword (by omega)) (fun r μ' h => by simpa [paramG₂₆Nat] using h)
        (hT := by simp [tRootCeil, paramG₂₆Nat]; omega)⟩

/-! ## ⌊n²/√D⌋ and quotients rounded up -/

/-- queryCapNat(n, D).  Locals 0 and 1 are the arguments, local 2 is n⁴, local 3 the candidate. -/
def queryCapNatBody : Stmt :=
  .set 2 (v 0 *' v 0 *' v 0 *' v 0) ;;
  .set 3 (k 0) ;;
  .while ((v 3 +' k 1) *' (v 3 +' k 1) *' v 1 ≤' v 2) (.set 3 (v 3 +' k 1)) ;;
  .set 0 (v 3)

/-- The time of queryCapNat. -/
def tQueryCapNat (n D : ℕ) : ℕ := 18 * queryCapNat n D + 26

/-- The numbers that the test of queryCapNat forms for a candidate c that is at most the result
C. -/
private theorem queryCapNat_test_bounds {n D C c : ℕ} (hD : 1 ≤ D)
    (hmax : (C + 1) * (C + 1) * D ≤ 4 * n ^ 4 + D) (hc : c ≤ C) :
    (c : ℤ) + 1 ≤ ((c : ℤ) + 1) * ((c : ℤ) + 1) ∧
      ((c : ℤ) + 1) * ((c : ℤ) + 1) ≤ ((c : ℤ) + 1) * ((c : ℤ) + 1) * D ∧
      ((c : ℤ) + 1) * ((c : ℤ) + 1) * D ≤ 4 * ((n ^ 4 : ℕ) : ℤ) + D := by
  have hmono : (c + 1) * (c + 1) * D ≤ (C + 1) * (C + 1) * D :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
  exact ⟨by exact_mod_cast Nat.le_mul_of_pos_right (c + 1) (Nat.succ_pos c),
    by exact_mod_cast Nat.le_mul_of_pos_right ((c + 1) * (c + 1)) hD,
    by exact_mod_cast hmono.trans hmax⟩

/-- **queryCapNat** returns ⌊n²/√D⌋, for D ≥ 1. -/
theorem queryCapNat_meets {μ : ℕ → ℤ} {q n D : ℕ} (hP : P[q]? = some queryCapNatBody) (hD : 1 ≤ D)
    (hword : ((4 * n ^ 4 + D + 2 : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P q d [n, D] μ (tQueryCapNat n D) fun r μ' => r = (queryCapNat n D : ℕ) ∧ μ' = μ := by
  refine .of_body hP ?_
  have test : ∀ c : ℕ, c + 1 ≤ queryCapNat n D ↔
      ((c : ℤ) + 1) * ((c : ℤ) + 1) * D ≤ ((n ^ 4 : ℕ) : ℤ) := fun c =>
    (queryCapNat_succ_le_iff hD c).trans (by exact_mod_cast Iff.rfl)
  have bounds := fun c =>
    queryCapNat_test_bounds (c := c) hD (queryCapNat_succ_sq_mul_le (n := n) hD)
  unfold tQueryCapNat
  generalize queryCapNat n D = C at test bounds
  rw [show ((4 * n ^ 4 + D + 2 : ℕ) : ℤ) = 4 * ((n ^ 4 : ℕ) : ℤ) + D + 2 by push_cast; ring]
    at hword
  have hsq : (n : ℤ) * n ≤ ((n ^ 4 : ℕ) : ℤ) := by
    exact_mod_cast (show n * n ≤ n ^ 4 by
      rw [show n ^ 4 = n * n * (n * n) by ring]; exact Nat.le_mul_self (n * n))
  have hcube : (n : ℤ) * n * n ≤ ((n ^ 4 : ℕ) : ℤ) := by
    exact_mod_cast (show n * n * n ≤ n ^ 4 by
      rw [show n ^ 4 = n * n * (n * n) by ring]
      exact Nat.mul_le_mul_left _ (Nat.le_mul_self n))
  have hfour : (n : ℤ) * n * n * n = ((n ^ 4 : ℕ) : ℤ) := by push_cast; ring
  have hsq0 : (0 : ℤ) ≤ (n : ℤ) * n := by positivity
  have hcube0 : (0 : ℤ) ≤ (n : ℤ) * n * n := by positivity
  generalize ((n ^ 4 : ℕ) : ℤ) = N at *
  -- n4 := n⁴; cand := 0
  light_set N using hfour
  light_set (0 : ℕ)
  -- while (cand + 1)² D ≤ n4: cand := cand + 1
  refine Ends.next _ (Ends.whileBlock (fun c σ => σ = ⟨frame [n, D, N, c], μ⟩) C (by simp) ?round
    ?done le_rfl)
  case round =>
    rintro c _ hc rfl
    have hb := bounds c hc.le
    have hle := (test c).1 hc
    exact ⟨by light_side, by light_side, by light_side, by simp [update_frame_setLocal]⟩
  case done =>
    rintro _ rfl
    have hb := bounds C le_rfl
    have hnot := mt (test C).2 (Nat.not_succ_le_self C)
    -- return cand
    exact ⟨by light_side, by light_side, Ends.setTo C (by simp)⟩

/-- ceilDiv(a, b).  Locals 0 and 1 are the arguments, local 2 is the candidate q, local 3 is
q b. -/
def ceilDivBody : Stmt :=
  .set 2 (k 0) ;;
  .set 3 (k 0) ;;
  .while (v 3 <' v 0) (
    .set 3 (v 3 +' v 1) ;;
    .set 2 (v 2 +' k 1)) ;;
  .set 0 (v 2)

/-- The time of ceilDiv. -/
def tCeilDiv (a b : ℕ) : ℕ := 12 * (a ⌈/⌉ b) + 10

/-- **ceilDiv** returns ⌈a/b⌉, for b ≥ 1. -/
theorem ceilDiv_meets {μ : ℕ → ℤ} {q a b : ℕ} (hP : P[q]? = some ceilDivBody) (hb : 1 ≤ b)
    (hword : ((a + b + 1 : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P q d [a, b] μ (tCeilDiv a b) fun r μ' => r = (a ⌈/⌉ b : ℕ) ∧ μ' = μ := by
  refine .of_body hP ?_
  have test : ∀ i, i < a ⌈/⌉ b ↔ i * b < a := fun i => Nat.lt_ceilDiv_iff hb
  unfold tCeilDiv
  generalize a ⌈/⌉ b = q at test
  -- cand := 0; prod := 0
  light_set (0 : ℕ)
  light_set (0 : ℕ)
  -- while prod < a: prod := prod + b; cand := cand + 1.  Before round i, prod = i b.
  refine Ends.next _ (Ends.whileBlock (fun i σ => σ = ⟨frame [a, b, i, (i * b : ℕ)], μ⟩) q (by simp)
    ?round ?done le_rfl)
  case round =>
    rintro i _ hi rfl
    have hlt := (test i).1 hi
    have hle : i ≤ i * b := Nat.le_mul_of_pos_right i hb
    rw [Nat.succ_mul]
    generalize i * b = m at hlt hle
    exact ⟨by light_side, by light_side, by light_side, by simp [update_frame_setLocal]⟩
  case done =>
    rintro _ rfl
    have hnot := mt (test q).2 (lt_irrefl q)
    generalize q * b = m at hnot
    -- return cand
    exact ⟨by light_side, by light_side, Ends.setTo q (by simp)⟩

end Light.Sec3

end
end

section

/-!
# Theorem 17 as a claim about programs of the light language

`Claim.Theorem_17 M MM D g` says: from every solver of Lop-AE-SparseTri with running time `T` there
is a solver of Exact Triangle whose running time is at most
`4ng (T + C n²/√D) + C (κ n³ log n/g + MM(n) D^{3/2} + n² D g)` (`bound17`, with the three terms
`termScans`, `termPrime`, `termBuild` of the additional time).  Here `κ` is the exponent in
`|w(e)| ≤ n^κ` (the paper's ν), `D` and `g` are the parameters of the reduction as functions of
`n`, `MM(n)` is the number of ring operations of the matrix multiplication, and `M` says what
"solved in time" means.
This file reduces the claim, for the interpretation by programs of the light language, to two facts
about a host: it turns solvers into solvers and keeps their need (word size, cells, depth of calls)
polynomial, and its time function obeys the bound (`ObeysBound17`, `claim17_of_host`).
-/

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp

/-- The right-hand side of `Claim.Theorem_17`. -/
noncomputable def bound17 (MM : ℕ → ℝ) (D g : ℕ → ℕ) (C : ℝ) (T : ℕ → ℕ → ℕ → ℝ) (n : ℕ)
    (κ : ℝ) : ℝ :=
  4 * (n : ℝ) * (g n : ℝ) * (T n (D n) (queryCap n (D n)) + C * ((n : ℝ) ^ 2 / Real.sqrt (D n))) +
    C * (termScans n (g n) κ + termPrime MM n (D n) + termBuild n (D n) (g n))

/-- The time of a host, as a function `time` of the time of the solver, obeys the bound of
Theorem 17 with some constant: whenever `T` bounds the time `Tn` of the solver, `bound17` with `T`
bounds `time Tn`, under the hypotheses of the theorem. -/
def ObeysBound17 (MM : ℕ → ℝ) (D g : ℕ → ℕ) (time : (List ℕ → ℕ) → ℕ → ℕ → ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (Tn : List ℕ → ℕ) (T : ℕ → ℕ → ℕ → ℝ),
    (∀ m d w w' : ℕ, 1 ≤ m → 1 ≤ d → w ≤ w' → (Tn [m, d, w] : ℝ) ≤ T m d w') →
    ∀ (n U : ℕ) (κ : ℝ), 16 ≤ D n → D n ≤ n → 1 ≤ g n → (g n : ℝ) ≤ Real.sqrt (D n) → 1 ≤ κ →
      (U : ℝ) ≤ (n : ℝ) ^ κ → (time Tn n U : ℝ) ≤ bound17 MM D g C T n κ

/-- **From a host to the claim.**  `time` and `need` are the host's time and need as functions of
those of the solver.  A program has a natural number `U` as the bound on the weights and the claim a
real number `u`; the time for `u` is the largest time for a `U ≤ u`. -/
theorem claim17_of_host (MM : ℕ → ℝ) (D g : ℕ → ℕ) (time : (List ℕ → ℕ) → ℕ → ℕ → ℕ)
    (need : (List ℕ → Need) → ℕ → ℕ → Need)
    (host : ∀ (Q : Program) (pS : ℕ) (Tn : List ℕ → ℕ) (r : List ℕ → Need), PolyNeedN r →
      SolvesN lopDetectTask Q pS Tn r →
      ∃ (R : Program) (p' : ℕ), Solves etTask (Q ++ R) p' (time Tn) (need r) ∧ PolyNeed (need r))
    (bound : ObeysBound17 MM D g time) :
    Claim.Theorem_17 lightModel MM D g := by
  obtain ⟨C, hC, bound⟩ := bound
  refine ⟨C, hC, fun T hT => ?_⟩
  obtain ⟨Q, pS, Tn, r, hpoly, hsolves, hle⟩ := hT
  obtain ⟨R, p', hs, hp⟩ := host Q pS Tn r hpoly hsolves
  exact ⟨timeUpTo (time Tn), hs.solvedIn hp, fun n κ u h16 hDn hg1 hg hκ hu =>
    timeUpTo_le fun U hU =>
      bound Tn T hle n U κ h16 hDn hg1 hg hκ (hU.trans (max_le hu (by positivity)))⟩

end Light.Sec3

end
end

section

/-!
# Two algorithms for Exact Triangle and a threshold on the number of vertices

For every threshold n₀ there is a constant C₀ such that, if Exact Triangle is solved in time T₁ and
in time T₂, then it is solved in time T₁ + C₀ for n < n₀ and T₂ + C₀ for n ≥ n₀.  This is
`Closure.ChooseBySize`, with "Exact Triangle is solved in time T" read as `SolvedIn etTask T`
(`closure_chooseBySize`).  It is used in the proof of Theorem 19, where the bounds hold
for large n only.

Two solvers are put into one program, the second behind the first (`solves_behind`), and one more
procedure looks at the number of vertices and calls the first solver below a fixed threshold n₀ and
the second one from the threshold on (`bySize_spec`).  The need stays polynomial
(`polyNeed_bySize`).
-/

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

variable {lim : Limits} {d : ℕ}

/-- choose(n, U, ab, bc, ac, fr): calls procedure p₁ if n < n₀, and procedure p₂ if not, on the same
arguments: the number n of vertices in a part, the bound U on the weights, the addresses ab, bc, ac
of the three matrices of weights, and the free pointer fr. -/
def bySizeBody (n₀ p₁ p₂ : ℕ) : Stmt :=
  .ite (v 0 <' k n₀) (.call p₁ [v 0, v 1, v 2, v 3, v 4, v 5] 0)
    (.call p₂ [v 0, v 1, v 2, v 3, v 4, v 5] 0)

/-- The number of steps of choose. -/
def bySizeTime (n₀ : ℕ) (T₁ T₂ : ℕ → ℕ → ℕ) (n U : ℕ) : ℕ := (if n < n₀ then T₁ n U else T₂ n U) +
    12

/-- What choose needs: a word for the threshold, one more level of calls, and what the two solvers
need. -/
def bySizeNeed (n₀ : ℕ) (r₁ r₂ : ℕ → ℕ → Need) (n U : ℕ) : Need :=
  ⟨n₀ + (r₁ n U).word + (r₂ n U).word, (r₁ n U).cells + (r₂ n U).cells, 1 + (r₁ n U).depth +
    (r₂ n U).depth⟩

namespace ChooseHost

/-- A solver stays a solver, with its number shifted, when its program is placed behind another
program. -/
theorem solves_behind {task : Task} {P : Program} {p : ℕ} {T : ℕ → ℕ → ℕ} {need : ℕ → ℕ → Need}
    (h : Solves task P p T need)
    (Q : Program) : Solves task (Program.behind Q P) (p + Q.length) T need := by
  obtain ⟨body, hp, hb⟩ := h
  refine ⟨body.shift Q.length, Program.getElem?_behind_right Q hp, fun R lim d x μ fr hpre hok =>
    ?_⟩
  have := hb [] lim d x μ fr hpre hok
  rw [List.append_nil] at this
  exact this.shift_append Q R

/-- **choose** solves Exact Triangle. -/
theorem bySize_spec {P₀ R : Program} {n₀ p₁ p₂ : ℕ} {T₁ T₂ : ℕ → ℕ → ℕ} {r₁ r₂ : ℕ → ℕ → Need}
    (h₁ : Solves etTask P₀ p₁ T₁ r₁) (h₂ : Solves etTask P₀ p₂ T₂ r₂) {x : TriInst} {μ : ℕ → ℤ}
    {fr : ℕ} (hpre : x.Pre μ fr) (hok : (bySizeNeed n₀ r₁ r₂ x.n x.U).Ok lim fr d) :
    Ends lim (P₀ ++ R) d (bySizeBody n₀ p₁ p₂) ⟨frame (etTask.args x ++ [(fr : ℤ)]), μ⟩
      (bySizeTime n₀ T₁ T₂ x.n x.U) fun σ' => etTask.Post x μ fr (σ'.loc 0) σ'.mem := by
  have hword : ((n₀ + (r₁ x.n x.U).word + (r₂ x.n x.U).word : ℕ) : ℤ) ≤ lim.word := hok.word
  have hdep : d + (1 + (r₁ x.n x.U).depth + (r₂ x.n x.U).depth) ≤ lim.depth := hok.depth
  have hok₁ : (r₁ x.n x.U).Ok lim fr (d + 1) := hok.mono (by simp only [bySizeNeed]; omega)
    (by simp only [bySizeNeed]; omega) (by simp only [bySizeNeed]; omega)
  have hok₂ : (r₂ x.n x.U).Ok lim fr (d + 1) := hok.mono (by simp only [bySizeNeed]; omega)
    (by simp only [bySizeNeed]; omega) (by simp only [bySizeNeed]; omega)
  have hm₁ : Meets lim (P₀ ++ R) p₁ (d + 1) [x.n, x.U, x.ab, x.bc, x.ac, fr] μ (T₁ x.n x.U)
      (etTask.Post x μ fr) := h₁.meets R x fr hpre hok₁
  have hm₂ : Meets lim (P₀ ++ R) p₂ (d + 1) [x.n, x.U, x.ab, x.bc, x.ac, fr] μ (T₂ x.n x.U)
      (etTask.Post x μ fr) := h₂.meets R x fr hpre hok₂
  change Ends lim (P₀ ++ R) d (bySizeBody n₀ p₁ p₂) ⟨frame [x.n, x.U, x.ab, x.bc, x.ac, fr], μ⟩ _ _
  unfold bySizeTime
  -- if n < n₀ then the first solver else the second
  refine Ends.iteLast (fun hc => ?_) (fun hc => ?_)
  · rw [if_pos (show x.n < n₀ by simp at hc; omega)]
    exact Ends.callTo hm₁ fun _ _ h => h
  · rw [if_neg (show ¬ x.n < n₀ by simp at hc; omega)]
    exact Ends.callTo hm₂ fun _ _ h => h

/-- The need of choose is polynomially bounded if the needs of the two solvers are. -/
theorem polyNeed_bySize (n₀ : ℕ) {r₁ r₂ : ℕ → ℕ → Need} (h₁ : PolyNeed r₁) (h₂ : PolyNeed r₂) :
    PolyNeed (bySizeNeed n₀ r₁ r₂) := by
  unfold bySizeNeed
  poly_need [h₁.word, h₁.cells, h₁.depth, h₂.word, h₂.cells, h₂.depth]

end ChooseHost

open ChooseHost

/-- **Two algorithms, chosen by the size of the instance.** -/
theorem closure_chooseBySize : Closure.ChooseBySize lightModel := by
  refine fun n₀ => ⟨12, fun T₁ T₂ hT₁ hT₂ => ?_⟩
  obtain ⟨Q₁, p₁, Tn₁, r₁, hr₁, hs₁, ht₁⟩ := hT₁
  obtain ⟨Q₂, p₂, Tn₂, r₂, hr₂, hs₂, ht₂⟩ := hT₂
  have g₁ : Solves etTask (Program.behind Q₁ Q₂) p₁ Tn₁ r₁ := hs₁.append _
  have g₂ : Solves etTask (Program.behind Q₁ Q₂) (p₂ + Q₁.length) Tn₂ r₂ := solves_behind hs₂ Q₁
  refine ⟨Program.behind Q₁ Q₂ ++ [bySizeBody n₀ p₁ (p₂ + Q₁.length)],
    (Program.behind Q₁ Q₂).length, bySizeTime n₀ Tn₁ Tn₂,
    bySizeNeed n₀ r₁ r₂, polyNeed_bySize n₀ hr₁ hr₂, ?_, fun n U u hn hU hu => ?_⟩
  · refine ⟨bySizeBody n₀ p₁ (p₂ + Q₁.length), by simp, fun R lim d x μ fr hpre hok => ?_⟩
    rw [List.append_assoc]
    exact bySize_spec g₁ g₂ hpre hok
  · simp only [bySizeTime]
    push_cast
    split_ifs
    · linarith [ht₁ n U u hn hU hu]
    · linarith [ht₂ n U u hn hU hu]

end Light.Sec3

end
end

section

/-!
# 4.4 Choosing the parameters: the entropy function, the exponents `γ` and `q`, equation (11)

Section 4.4 chooses the parameters `L` and `t` of Theorem 30. This file has the facts that its
proofs use about `D = 4^m` and about the notions with which Corollary 31 is stated ("Other choices
of the parameters"). The notation of the paper: `entropy` is `H`, `rhoC c` is `ρ_c = 9/(c-1)`,
`gammaOf c θ` is `γ = θ ln(1/ρ_c)/ln 4`, `qOf θ` is `q = (H(θ) + θ ln 9)/ln 4`, `lnΛ c γ` is the
denominator `ln Λ` of (11), `Rc c γ` is `R_c(γ) = ln 4/ln Λ`, and `D m` is `D = 4^m`.

* The entropy function `H` is Mathlib's `Real.binEntropy` (`entropy_eq_binEntropy`); continuity,
  concavity and the derivative come from there.
* Powers and logarithms of `D = 4^m` (`cast_D_pos`, `one_le_cast_D`, `log_cast_D`,
  `cast_le_log_cast_D`, `cast_D_rpow`).
* The bound `binom(n, k) ≥ e^{n H(k/n)}/(n+1)` (`exp_entropy_div_le_choose`): it is the standard
  bound `binom(n, k) ≥ 1/(n+1) · n^n/(k^k (n-k)^{n-k})`, as `e^{n H(k/n)} = n^n/(k^k (n-k)^{n-k})`.
* One section for each of `ρ_c`, `γ`, `q`, and `ln Λ` with `R_c(γ)`: signs, monotonicity and
  continuity, and the three facts that tie them to the costs: `ρ_c^{θm} = D^{-γ}`
  (`rhoC_rpow_eq_D_rpow`), `e^{m(H(θ) + θ ln 9)} = D^q` (`exp_entropy_eq_D_rpow_qOf`), and
  `Λ < 4^{1/ε}` if and only if `ε < R_c(γ)` (`eq_11_iff`).
-/

public section

open Finset

namespace ThreeSumApsp

/-! ### The entropy function: the link with Mathlib's `Real.binEntropy` -/

/-- The entropy function of Section 4.4 is Mathlib's binary entropy function. -/
theorem entropy_eq_binEntropy : entropy = Real.binEntropy := by
  funext x
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, entropy, Real.negMulLog, Real.negMulLog]
  ring

/-- The entropy function is continuous on the whole real line. -/
theorem entropy_continuous : Continuous entropy := by
  rw [entropy_eq_binEntropy]
  exact Real.binEntropy_continuous

/-- `H(x) ≥ 0` for `0 ≤ x ≤ 1`. -/
theorem entropy_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ entropy x := by
  rw [entropy_eq_binEntropy]
  exact Real.binEntropy_nonneg hx0 hx1

/-- `H(x) ≤ ln 2`. -/
private lemma entropy_le_log_two (x : ℝ) : entropy x ≤ Real.log 2 := by
  rw [entropy_eq_binEntropy]
  exact Real.binEntropy_le_log_two

/-- `H(0) = 0`. -/
theorem entropy_zero : entropy 0 = 0 := by simp [entropy]

/-- The entropy function is concave on `[0, 1]`. -/
theorem entropy_concaveOn : ConcaveOn ℝ (Set.Icc 0 1) entropy := by
  rw [entropy_eq_binEntropy]
  exact Real.strictConcave_binEntropy.concaveOn

/-- The derivative of the entropy function, `H'(x) = ln((1-x)/x)` for `0 < x < 1`. -/
theorem hasDerivAt_entropy (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt entropy (Real.log ((1 - x) / x)) x := by
  rw [entropy_eq_binEntropy, Real.log_div (by linarith) hx0.ne']
  exact Real.hasDerivAt_binEntropy hx0.ne' hx1.ne

/-! ### Powers and logarithms of `D = 4^m` -/

/-- `ln 4 > 0`. -/
theorem log_four_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)

/-- `D = 4^m` as a real number. -/
theorem cast_D_eq (m : ℕ) : (D m : ℝ) = (4 : ℝ) ^ m := by
  simp [D]

/-- `D > 0`. -/
theorem cast_D_pos (m : ℕ) : (0 : ℝ) < (D m : ℝ) := by
  rw [cast_D_eq]
  positivity

/-- `D ≥ 1`. -/
theorem one_le_cast_D (m : ℕ) : (1 : ℝ) ≤ (D m : ℝ) := by
  rw [cast_D_eq]
  exact one_le_pow₀ (by norm_num)

/-- `ln D = m ln 4`. -/
theorem log_cast_D (m : ℕ) : Real.log (D m : ℝ) = (m : ℝ) * Real.log 4 := by
  rw [cast_D_eq, Real.log_pow]

/-- `m ≤ ln D`. -/
theorem cast_le_log_cast_D (m : ℕ) : (m : ℝ) ≤ Real.log (D m : ℝ) := by
  rw [log_cast_D]
  exact le_mul_of_one_le_right (Nat.cast_nonneg m) Real.one_le_log_four

/-- `D^x = e^{x m ln 4}`. -/
theorem cast_D_rpow (m : ℕ) (x : ℝ) :
    (D m : ℝ) ^ x = Real.exp (x * ((m : ℝ) * Real.log 4)) := by
  rw [Real.rpow_def_of_pos (cast_D_pos m), log_cast_D]
  ring_nf

/-! ### The lower bound on binomial coefficients by the entropy function -/

/-- `x^j = e^{j ln x}` for `x ≥ 0`, provided that `x = 0` forces `j = 0`. -/
private lemma pow_eq_exp_mul_log (x : ℝ) (j : ℕ) (hx : 0 ≤ x) (h : x = 0 → j = 0) :
    x ^ j = Real.exp (j * Real.log x) := by
  rcases hx.eq_or_lt with hx0 | hx'
  · subst hx0
    simp [h rfl]
  · rw [Real.exp_nat_mul, Real.exp_log hx']

/-- `e^{b H(a/b)} = 1 / (p^a (1-p)^{b-a})` with `p = a/b`. -/
private lemma exp_entropy_eq (a b : ℕ) (hab : a ≤ b) (hb : 1 ≤ b) :
    Real.exp ((b : ℝ) * entropy ((a : ℝ) / (b : ℝ)))
      = (((a : ℝ) / b) ^ a * (1 - (a : ℝ) / b) ^ (b - a))⁻¹ := by
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  set p : ℝ := (a : ℝ) / b with hp
  have hbp : (b : ℝ) * p = a := by rw [hp]; field_simp
  have hpa : p ^ a = Real.exp (a * Real.log p) := by
    refine pow_eq_exp_mul_log p a (by positivity) fun h0 => ?_
    rw [hp, div_eq_zero_iff] at h0
    rcases h0 with h0 | h0
    · exact_mod_cast h0
    · exact absurd h0 hb0
  have h1pa : (1 - p) ^ (b - a) = Real.exp ((b - a : ℕ) * Real.log (1 - p)) := by
    refine pow_eq_exp_mul_log (1 - p) (b - a) ?_ fun h0 => ?_
    · rw [hp, sub_nonneg, div_le_one (by positivity)]
      exact_mod_cast hab
    · have hp1 : p = 1 := by linarith
      have hab' : a = b := by exact_mod_cast (by rw [← hbp, hp1, mul_one] : (a : ℝ) = b)
      omega
  rw [hpa, h1pa, ← Real.exp_add, ← Real.exp_neg]
  congr 1
  unfold entropy
  rw [Nat.cast_sub hab, ← hbp]
  ring

/-- Proof of Corollary 31: "the same bound on the binomial coefficient, binom(n, k) ≥ e^{n
H(k/n)}/(n+1)", for `k ≤ n`. -/
theorem exp_entropy_div_le_choose (k n : ℕ) (hkn : k ≤ n) :
    Real.exp ((n : ℝ) * entropy ((k : ℝ) / (n : ℝ))) / ((n : ℝ) + 1) ≤ (Nat.choose n k : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain rfl : k = 0 := by omega
    simp
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  -- `e^{n H(k/n)} = 1/T` for `T = p^k (1-p)^{n-k}`, `p = k/n`, and `T n^n = k^k (n-k)^{n-k}`
  set T : ℝ := ((k : ℝ) / n) ^ k * (1 - (k : ℝ) / n) ^ (n - k) with hTdef
  have hexp : Real.exp ((n : ℝ) * entropy ((k : ℝ) / (n : ℝ))) = T⁻¹ := exp_entropy_eq k n hkn hn
  have hT : 0 < T := inv_pos.1 (hexp ▸ Real.exp_pos _)
  have hTn : T * (n : ℝ) ^ n = (k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k) := by
    rw [hTdef, show 1 - (k : ℝ) / n = ((n - k : ℕ) : ℝ) / n by rw [Nat.cast_sub hkn]; field_simp,
      div_pow, div_pow, ← Nat.add_sub_cancel' hkn, pow_add, Nat.add_sub_cancel_left]
    field_simp
  have hstd : (n : ℝ) ^ n
      ≤ ((n : ℝ) + 1) * ((n.choose k : ℝ) * (k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k)) := by
    exact_mod_cast Nat.pow_self_le_mul_choose_mul_pow_mul_pow hkn
  rw [hexp, inv_eq_one_div, div_div, div_le_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ (pow_pos hn0 n)
  calc 1 * (n : ℝ) ^ n
      ≤ ((n : ℝ) + 1) * ((n.choose k : ℝ) * (k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k)) := by
        rwa [one_mul]
    _ = (n.choose k : ℝ) * (T * ((n : ℝ) + 1)) * (n : ℝ) ^ n := by
        rw [mul_assoc (n.choose k : ℝ), ← hTn]
        ring

/-! ### The decay rate `ρ_c` -/

/-- `ρ_c = 9/(c-1) > 0` for `c > 10`. -/
theorem rhoC_pos {c : ℝ} (hc : 10 < c) : 0 < rhoC c := div_pos (by norm_num) (by linarith)

/-- `ρ_c = 9/(c-1) < 1` for `c > 10`. -/
theorem rhoC_lt_one {c : ℝ} (hc : 10 < c) : rhoC c < 1 :=
  (div_lt_one (by linarith)).2 (by linarith)

/-- `1/ρ_c = (c - 1)/9`. -/
theorem one_div_rhoC (c : ℝ) : 1 / rhoC c = (c - 1) / 9 := by
  rw [rhoC, one_div_div]

/-- `ln(1/ρ_c) = ln((c - 1)/9)` is positive for `c > 10`. -/
theorem log_inv_rhoC_pos {c : ℝ} (hc : 10 < c) : 0 < Real.log (1 / rhoC c) :=
  Real.log_pos (by rw [one_div_rhoC]; linarith)

/-- `ln(1/ρ_c)` increases with `c`. -/
theorem log_inv_rhoC_lt {c c' : ℝ} (hc : 10 < c) (h : c < c') :
    Real.log (1 / rhoC c) < Real.log (1 / rhoC c') := by
  rw [one_div_rhoC, one_div_rhoC]
  exact Real.log_lt_log (by linarith) (by linarith)

/-! ### The exponent `γ` -/

/-- `γ` is proportional to `θ`. -/
theorem gammaOf_eq_mul (c θ : ℝ) : gammaOf c θ = θ * gammaOf c 1 := by
  unfold gammaOf
  ring

/-- Corollary 31: "γ := θ ln(1/ρ_c)/ln 4 > 0". -/
theorem corollary_31_gamma_pos (c θ : ℝ) (hc : 10 < c) (hθ0 : 0 < θ) : 0 < gammaOf c θ :=
  div_pos (mul_pos hθ0 (log_inv_rhoC_pos hc)) log_four_pos

/-- `γ` increases with `θ` (for fixed `c > 10`). -/
theorem gammaOf_strictMono (c : ℝ) (hc : 10 < c) : StrictMono (fun θ : ℝ => gammaOf c θ) :=
  fun _ _ hab => div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hab (log_inv_rhoC_pos hc))
    log_four_pos

/-- At a fixed `θ > 0`, `γ` increases with the ratio `c > 10`, because `1/ρ_c = (c - 1)/9`. -/
theorem gammaOf_lt_gammaOf {θ c₁ c₂ : ℝ} (hθ : 0 < θ) (h1 : 10 < c₁) (h12 : c₁ < c₂) :
    gammaOf c₁ θ < gammaOf c₂ θ :=
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (log_inv_rhoC_lt h1 h12) hθ) log_four_pos

/-- Proof of Corollary 31: "ρ_c^{θm} = D^{-γ}", with `D = 4^m` and `γ = θ ln(1/ρ_c)/ln 4`. -/
theorem rhoC_rpow_eq_D_rpow (c θ : ℝ) (hc : 10 < c) (m : ℕ) :
    rhoC c ^ (θ * (m : ℝ)) = (D m : ℝ) ^ (-gammaOf c θ) := by
  rw [cast_D_rpow, Real.rpow_def_of_pos (rhoC_pos hc)]
  congr 1
  have hfour := log_four_pos.ne'
  unfold gammaOf
  rw [one_div, Real.log_inv]
  field_simp

/-! ### The exponent `q` -/

/-- `q` is a continuous function of `θ`. -/
theorem continuous_qOf : Continuous qOf :=
  (entropy_continuous.add (continuous_id.mul continuous_const)).div_const _

/-- The exponent `q` is strictly increasing in `θ` on `[0, 0.9]`: the derivative of `H(θ) + θ ln 9`
is `ln(9(1-θ)/θ)`, which is positive for `0 < θ < 0.9`. -/
theorem qOf_strictMonoOn : StrictMonoOn qOf (Set.Icc 0 0.9) := by
  have hnum : StrictMonoOn (fun θ : ℝ => entropy θ + θ * Real.log 9) (Set.Icc 0 0.9) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 0.9)
      (entropy_continuous.add (continuous_id.mul continuous_const)).continuousOn fun θ hθ => ?_
    rw [interior_Icc] at hθ
    obtain ⟨hθ0, hθ1⟩ : 0 < θ ∧ θ < 0.9 := hθ
    have hderiv : HasDerivAt (fun θ : ℝ => entropy θ + θ * Real.log 9)
        (Real.log ((1 - θ) / θ) + 1 * Real.log 9) θ :=
      (hasDerivAt_entropy θ hθ0 (by linarith)).add ((hasDerivAt_id θ).mul_const (Real.log 9))
    rw [hderiv.deriv, one_mul, ← Real.log_mul (div_pos (by linarith) hθ0).ne' (by norm_num)]
    refine Real.log_pos ?_
    rw [div_mul_eq_mul_div, lt_div_iff₀ hθ0]
    linarith
  exact fun x hx y hy hxy => div_lt_div_of_pos_right (hnum hx hy hxy) log_four_pos

/-- The exponent `q` is not negative for `0 < θ < 0.9`. -/
theorem qOf_nonneg (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 0.9) : 0 ≤ qOf θ :=
  div_nonneg (add_nonneg (entropy_nonneg hθ0.le (by linarith))
    (mul_nonneg hθ0.le (Real.log_nonneg (by norm_num)))) log_four_pos.le

/-- `q` increases with `θ` from 0 to `log_4 10` on `(0, 0.9)`: the value at `θ = 0`. That `q`
increases is `qOf_strictMonoOn`. -/
theorem qOf_zero : qOf 0 = 0 := by
  simp [qOf, entropy]

/-- `q` increases with `θ` from 0 to `log_4 10` on `(0, 0.9)`: the value at `θ = 0.9`. Indeed
`H(0.9) + 0.9 ln 9 = ln 10`, because `ln 0.9 = ln 9 - ln 10` and `ln 0.1 = -ln 10`. -/
theorem qOf_nine_tenths : qOf 0.9 = Real.logb 4 10 := by
  have hnine : Real.log 0.9 = Real.log 9 - Real.log 10 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  have htenth : Real.log (1 - 0.9) = -Real.log 10 := by
    rw [← Real.log_inv]
    norm_num
  rw [qOf, entropy, Real.logb, hnine, htenth]
  congr 1
  ring

/-- The sum `γ + q`, which is `κ` at the `θ` of an entry of the right half of Table 2, is continuous
in `θ`. -/
theorem continuous_gammaOf_add_qOf (c : ℝ) : Continuous fun θ : ℝ => gammaOf c θ + qOf θ := by
  refine Continuous.add ?_ continuous_qOf
  unfold gammaOf
  fun_prop

/-- `e^{m(H(θ) + θ ln 9)} = D^q` with `D = 4^m` and `q = (H(θ) + θ ln 9)/ln 4`. -/
theorem exp_entropy_eq_D_rpow_qOf (θ : ℝ) (m : ℕ) :
    Real.exp ((m : ℝ) * (entropy θ + θ * Real.log 9)) = (D m : ℝ) ^ qOf θ := by
  rw [cast_D_rpow]
  congr 1
  have hfour := log_four_pos.ne'
  unfold qOf
  field_simp

/-! ### The denominator `ln Λ` of equation (11), and `R_c(γ)` -/

/-- `ln Λ` depends on `γ` through the summand `γ ln 4` only. -/
theorem lnΛ_eq_add (c γ : ℝ) : lnΛ c γ = lnΛ c 0 + γ * Real.log 4 := by
  simp only [lnΛ]
  ring

/-- The denominator `ln Λ` of (11) is positive for `c ≥ 10` and `γ ≥ 0`. (Implicit in the paper,
which divides by it. Here it follows from `H ≤ ln 2` and `ln 10 = ln 2 + ln 5`.) -/
theorem lnΛ_pos (c γ : ℝ) (hc : 10 ≤ c) (hγ : 0 ≤ γ) : 0 < lnΛ c γ := by
  have hc0 : 0 ≤ c := by linarith
  have hthree : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hten : Real.log 10 = Real.log 2 + Real.log 5 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hγ4 : 0 ≤ γ * Real.log 4 := mul_nonneg hγ log_four_pos.le
  have hcH : c * entropy (1 / c) ≤ c * Real.log 2 :=
    mul_le_mul_of_nonneg_left (entropy_le_log_two (1 / c)) hc0
  have hc2 : 0 ≤ c * Real.log 2 := mul_nonneg hc0 (Real.log_nonneg (by norm_num))
  have hc53 : 0 ≤ c * (Real.log 5 - Real.log 3) :=
    mul_nonneg hc0 (sub_nonneg.2 (Real.log_le_log (by norm_num) (by norm_num)))
  -- `ln Λ ≥ c (ln 2 + ln 5) - c ln 2/2 - (c - 1) ln 3 = c ln 2/2 + c (ln 5 - ln 3) + ln 3`
  unfold lnΛ
  rw [hten]
  linarith

/-- Equation (11) defines `R_c(γ) := ln 4/ln Λ` (the definition `Rc`, where `lnΛ c γ` is `ln Λ`).
The proof of Corollary 31 uses it in this form: "ε < R_c(γ) says that Λ < 4^{1/ε}".  Here `c ≥ 10`,
`γ ≥ 0`, and `ε > 0`, which the hypothesis 2 ≤ D ≤ N^ε of the corollary implies; for `ε ≤ 0`,
ε < R_c(γ) holds and Λ < 4^{1/ε} does not. -/
theorem eq_11_iff (c γ ε : ℝ) (hc : 10 ≤ c) (hγ : 0 ≤ γ) (hε : 0 < ε) :
    Real.exp (lnΛ c γ) < (4 : ℝ) ^ (1 / ε) ↔ ε < Rc c γ := by
  have hB := lnΛ_pos c γ hc hγ
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), Real.exp_lt_exp, Rc, lt_div_iff₀ hB,
    mul_one_div, lt_div_iff₀ hε, mul_comm]

/-- `R_c(γ)` is continuous in `γ`, which the proof of Theorem 24 uses ("as θ → 0, the first
expression tends to 0 and the second to R_c(0)"). -/
theorem Rc_continuousOn (c : ℝ) (hc : 10 ≤ c) : ContinuousOn (fun γ : ℝ => Rc c γ) (Set.Ici 0) := by
  refine ContinuousOn.div continuousOn_const ?_ fun γ hγ => (lnΛ_pos c γ hc hγ).ne'
  unfold lnΛ
  fun_prop

/-- `R_c(γ)` decreases as `γ` increases; so in "The ε of a row of the table is the smallest R_c(γ)
over its entries" (Section 4.4) the smallest is at the largest `γ` of the row. -/
theorem Rc_strictAntiOn_right (c : ℝ) (hc : 10 ≤ c) :
    StrictAntiOn (fun γ : ℝ => Rc c γ) (Set.Ici 0) := by
  intro γ₁ h₁ γ₂ _ h
  refine div_lt_div_of_pos_left log_four_pos (lnΛ_pos c γ₁ hc h₁) ?_
  rw [lnΛ_eq_add c γ₁, lnΛ_eq_add c γ₂]
  linarith [mul_lt_mul_of_pos_right h log_four_pos]

end ThreeSumApsp

end
end

section

/-!
# Strings, vertices and the coefficients of the encoding

Section 2.3.1. The recursion `Full` works on arrays indexed by strings of variables. This file has
the counts that the later cost estimates use: `7^L` left strings and `7^L` right strings of length
`L`, `10^k` vertices at depth `k` of the recursion tree, and coefficients `φ_λ(s)` and `ψ_λ(t)` in
`{0, ±1}`. The first three follow from the sizes of the alphabets; the last is a finite check. So is
the sentence that each form has at most three nonzero coefficients (`card_support_phi_le`,
`card_support_psi_le`), which no later proof uses. The example in the caption of Figure 3 is
`figure_3`.
-/

public section

open Finset

namespace ThreeSumApsp

/-- Section 2.3.1: an array on the left strings of length `L` "has 7^L entries in total". -/
theorem card_leftStr (L : ℕ) : Fintype.card (LeftStr L) = 7 ^ L := by
  rw [Fintype.card_fun, card_leftVar, Fintype.card_fin]

/-- Section 2.3.1: an array on the right strings of length `L` has `7^L` entries. -/
theorem card_rightStr (L : ℕ) : Fintype.card (RightStr L) = 7 ^ L := by
  rw [Fintype.card_fun, card_rightVar, Fintype.card_fin]

/-- Section 2.3.1: "At depth k there are 10^k vertices"; in particular there are `10^L` leaves. -/
theorem card_vertex (k : ℕ) : Fintype.card (Vertex k) = 10 ^ k := by
  rw [Fintype.card_fun, card_term, Fintype.card_fin]

/-- Section 2.3.1: "φ_λ(s) ∈ {0, ±1}". -/
theorem abs_phi_le_one (lam : Term) (s : LeftVar) : |phi lam s| ≤ 1 := by
  decide +revert

/-- Section 2.3.1: `ψ_λ(t) ∈ {0, ±1}`. -/
theorem abs_psi_le_one (lam : Term) (t : RightVar) : |psi lam t| ≤ 1 := by
  decide +revert

/-- Section 2.3.1: "for each term λ, at most three of the seven values φ_λ(s) are nonzero". -/
theorem card_support_phi_le (lam : Term) : (univ.filter fun s => phi lam s ≠ 0).card ≤ 3 := by
  decide +revert

/-- Section 2.3.1: "and similarly for the seven values ψ_λ(t)". -/
theorem card_support_psi_le (lam : Term) : (univ.filter fun t => psi lam t ≠ 0).card ≤ 3 := by
  decide +revert

/-- A sum over the seven left variables, split into the `x` and the `p`. -/
private theorem sum_leftVar {A : Type*} [AddCommMonoid A] (f : LeftVar → A) :
    ∑ s, f s = ∑ i, f (.x i) + ∑ i, ∑ j, f (.p i j) := by
  rw [← LeftVar.equiv.symm.sum_comp f, Fintype.sum_sum_type, Fintype.sum_prod_type]
  rfl

/-- Figure 3: "For instance, A_{P₃₁} = a_{x₃} - a_{p₁₁} - a_{p₂₁} and
A_{P₀} = -a_{x₁} - a_{x₂} - a_{x₃}."  (Indices are counted from 0 in Lean.) -/
theorem figure_3 {L : ℕ} (a : LeftStr (L + 1) → ℤ) (u' : LeftStr L) :
    encodeStepL (.P 2 0) a u' = sliceAt a (.x 2) u' - sliceAt a (.p 0 0) u' - sliceAt a (.p 1 0) u'
      ∧ encodeStepL .P0 a u'
        = -sliceAt a (.x 0) u' - sliceAt a (.x 1) u' - sliceAt a (.x 2) u' := by
  constructor
  · simp [encodeStepL, sum_leftVar, phi, pHat, xForm, pForm, Fin.sum_univ_two, Pi.single_apply,
      sub_eq_add_neg, add_assoc]
  · simp [encodeStepL, sum_leftVar, phi, xForm, Fin.sum_univ_three, Pi.single_apply,
      sub_eq_add_neg]

end ThreeSumApsp

end
end

section

/-!
# Reading the trusted layout

Matrices are written row by row (`rowMajor`), and an input is a concatenation of lists.  This file
says which number is in which cell (`getD_rowMajor`, `seg_memOf`, `matAt_of_seg`).
-/

public section

namespace Light

open ThreeSumApsp ThreeSumApsp.WordRam

private theorem rowMajor_succ {n m : ℕ} (A : Fin (n + 1) → Fin m → ℤ) :
    rowMajor A = (List.finRange m).map (A 0) ++ rowMajor fun i : Fin n => A i.succ := by
  simp [rowMajor, List.finRange_succ, List.flatMap_map]

theorem length_rowMajor : ∀ {n m : ℕ} (A : Fin n → Fin m → ℤ), (rowMajor A).length = n * m
  | 0, m, A => by simp [rowMajor]
  | n + 1, m, A => by
    rw [rowMajor_succ, List.length_append, length_rowMajor, List.length_map, List.length_finRange]
    ring

/-- The entry `(i, j)` of an `n × m` matrix is at place `i m + j`. -/
theorem getD_rowMajor : ∀ {n m : ℕ} (A : Fin n → Fin m → ℤ) (i : Fin n) (j : Fin m),
    (rowMajor A).getD ((i : ℕ) * m + (j : ℕ)) 0 = A i j
  | 0, _, _, i, _ => i.elim0
  | n + 1, m, A, i, j => by
    rw [rowMajor_succ]
    refine Fin.cases ?_ (fun i' => ?_) i
    · rw [Fin.val_zero, Nat.zero_mul, Nat.zero_add, List.getD_append _ _ _ _ (by simp)]
      simp [List.getD_eq_getElem?_getD]
    · rw [List.getD_append_right _ _ _ _ (by simp [Fin.val_succ, Nat.add_mul]; omega)]
      have : ((i'.succ : Fin (n + 1)) : ℕ) * m + (j : ℕ) - ((List.finRange m).map (A 0)).length =
          (i' : ℕ) * m + (j : ℕ) := by
        simp [Fin.val_succ, Nat.add_mul]
        omega
      rw [this]
      exact getD_rowMajor (fun i : Fin n => A i.succ) i' j

theorem mem_rowMajor {n m : ℕ} {A : Fin n → Fin m → ℤ} {x : ℤ} (h : x ∈ rowMajor A) :
    ∃ i j, A i j = x := by
  simp only [rowMajor, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at h
  exact h

/-- Every entry of a matrix stands in the list of its rows. -/
theorem mem_rowMajor_self {n m : ℕ} (A : Fin n → Fin m → ℤ) (i : Fin n) (j : Fin m) :
    A i j ∈ rowMajor A := by
  simp only [rowMajor, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  exact ⟨i, j, rfl⟩

/-- A cell in the first part of a concatenation. -/
theorem memOf_append_left {l₁ : List ℤ} (l₂ : List ℤ) {a : ℕ} (h : a < l₁.length) :
    memOf (l₁ ++ l₂) a = memOf l₁ a := by
  unfold memOf
  rw [List.getD_append _ _ _ _ h]

/-- A cell after the first part of a concatenation. -/
theorem memOf_append_right (l₁ l₂ : List ℤ) (a : ℕ) :
    memOf (l₁ ++ l₂) (l₁.length + a) = memOf l₂ a := by
  unfold memOf
  rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]

/-- A part of a concatenation is a segment of the memory. -/
theorem seg_memOf (l₁ l l₂ : List ℤ) : Seg (memOf (l₁ ++ l ++ l₂)) l₁.length l := by
  intro i hi
  rw [List.append_assoc, memOf_append_right, memOf_append_left _ hi]
  exact List.getD_eq_getElem _ _ hi

/-- The first of two lists after the size. -/
theorem seg_first (n : ℤ) (l₁ l₂ : List ℤ) : Seg (memOf (n :: (l₁ ++ l₂))) 1 l₁ := by
  simpa using seg_memOf [n] l₁ l₂

/-- The second of two lists after the size. -/
theorem seg_second (n : ℤ) (l₁ l₂ : List ℤ) :
    Seg (memOf (n :: (l₁ ++ l₂))) (1 + l₁.length) l₂ := by
  have := seg_memOf (n :: l₁) l₂ []
  simpa [Nat.add_comm] using this

/-- A matrix written row by row. -/
theorem matAt_of_seg {n k : ℕ} {μ : ℕ → ℤ} {a : ℕ} {A : Matrix (Fin n) (Fin k) ℤ}
    (h : Seg μ a (rowMajor A)) : MatAt μ a A := by
  intro i j
  have hlt : (i : ℕ) * k + (j : ℕ) < (rowMajor A).length :=
    (Nat.mul_add_lt_mul i.isLt j.isLt).trans_eq (length_rowMajor _).symm
  rw [Nat.add_assoc, h _ hlt, ← List.getD_eq_getElem _ 0 hlt]
  exact getD_rowMajor A i j

/-- A square matrix written row by row: the two definitions agree. -/
theorem rowByRow_eq {n : ℕ} (w : Fin n → Fin n → ℤ) : EndStatement.rowByRow w = rowMajor w := by
  simp [EndStatement.rowByRow, rowMajor, List.ofFn_eq_map, List.flatMap_def]

end Light

end
end

section

/-!
# The input of a thin matrix product in the memory

The trusted layout of the data structures of Section 4 is N, D, further parameters, X, Y, written
from cell 0 on. This file says where each part stands (`thinPair_cellN`, `thinPair_cellD`,
`thinPair_matAt_X`, `thinPair_matAt_Y`), how long the input is
(`length_thinPair_input`), and that all its numbers fit in a word if N, D, the parameters and the
bound on the entries do (`abs_thinPair_input_le`).

The offline problems have the layout N, D, |W|, further parameters, X, Y, the rows of the wanted
positions, their columns. The lemmas `thinInstance_…` say the same about it.
-/

public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.WordRam

variable (x : ThinPair) (extra : List ℤ)

theorem length_thinPair_input :
    (x.input extra).length = 2 + extra.length + x.N * x.D + x.N * x.D := by
  have lX : (rowMajor x.X).length = x.N * x.D := length_rowMajor _
  have lY : (rowMajor x.Y).length = x.D * x.N := length_rowMajor _
  simp only [ThinPair.input, List.length_append, List.length_cons, List.length_nil, lX, lY]
  rw [Nat.mul_comm x.D x.N]

theorem thinPair_cellN : memOf (x.input extra) 0 = x.N := rfl

theorem thinPair_cellD : memOf (x.input extra) 1 = x.D := rfl

/-- X stands behind the parameters. -/
theorem thinPair_matAt_X : MatAt (memOf (x.input extra)) (2 + extra.length) x.X :=
  matAt_of_seg (by
    have h := seg_memOf ([(x.N : ℤ), (x.D : ℤ)] ++ extra) (rowMajor x.X) (rowMajor x.Y)
    simp only [List.length_append, List.length_cons, List.length_nil] at h
    exact h)

/-- Y stands behind X. -/
theorem thinPair_matAt_Y : MatAt (memOf (x.input extra)) (2 + extra.length + x.N * x.D) x.Y :=
  matAt_of_seg (by
    have lX : (rowMajor x.X).length = x.N * x.D := length_rowMajor _
    have h := seg_memOf ([(x.N : ℤ), (x.D : ℤ)] ++ extra ++ rowMajor x.X) (rowMajor x.Y) []
    simp only [List.length_append, List.length_cons, List.length_nil, lX, List.append_nil] at h
    exact h)

variable {x extra}

/-- All numbers of the input fit in a word. -/
theorem abs_thinPair_input_le {w : ℤ} (hN : (x.N : ℤ) ≤ w) (hD : (x.D : ℤ) ≤ w) (hU : (x.U : ℤ) ≤ w)
    (hextra : ∀ v ∈ extra, |v| ≤ w) : ∀ v ∈ x.input extra, |v| ≤ w := by
  intro v hv
  simp only [ThinPair.input, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with (((rfl | rfl) | hv) | hv) | hv
  · rwa [abs_of_nonneg (by positivity)]
  · rwa [abs_of_nonneg (by positivity)]
  · exact hextra v hv
  · obtain ⟨i, j, rfl⟩ := mem_rowMajor hv
    exact (x.boundX i j).trans hU
  · obtain ⟨i, j, rfl⟩ := mem_rowMajor hv
    exact (x.boundY i j).trans hU

/-! ## The offline layout -/

section
variable (x : ThinInstance) (extra : List ℤ)

theorem length_thinInstance_input : (x.input extra).length
    = 3 + extra.length + x.N * x.D + x.N * x.D + x.W.length + x.W.length := by
  have lX : (rowMajor x.X).length = x.N * x.D := length_rowMajor _
  have lY : (rowMajor x.Y).length = x.D * x.N := length_rowMajor _
  simp only [ThinInstance.input, List.length_append, List.length_cons, List.length_nil,
    List.length_map, lX, lY]
  rw [Nat.mul_comm x.D x.N]

/-- X stands behind the parameters. -/
theorem thinInstance_matAt_X : MatAt (memOf (x.input extra)) (3 + extra.length) x.X :=
  matAt_of_seg (by
    have h := seg_memOf ([(x.N : ℤ), (x.D : ℤ), (x.W.length : ℤ)] ++ extra) (rowMajor x.X)
      (rowMajor x.Y ++ x.W.map (fun q => (q.1.val : ℤ)) ++ x.W.map (fun q => (q.2.val : ℤ)))
    simp only [List.length_append, List.length_cons, List.length_nil] at h
    simpa only [ThinInstance.input, List.append_assoc] using h)

/-- Y stands behind X. -/
theorem thinInstance_matAt_Y : MatAt (memOf (x.input extra)) (3 + extra.length + x.N * x.D) x.Y :=
  matAt_of_seg (by
    have lX : (rowMajor x.X).length = x.N * x.D := length_rowMajor _
    have h := seg_memOf ([(x.N : ℤ), (x.D : ℤ), (x.W.length : ℤ)] ++ extra ++ rowMajor x.X)
      (rowMajor x.Y) (x.W.map (fun q => (q.1.val : ℤ)) ++ x.W.map (fun q => (q.2.val : ℤ)))
    simp only [List.length_append, List.length_cons, List.length_nil, lX] at h
    simpa only [ThinInstance.input, List.append_assoc] using h)

/-- The rows of the wanted positions stand behind Y. -/
theorem thinInstance_seg_rows : Seg (memOf (x.input extra))
    (3 + extra.length + x.N * x.D + x.N * x.D) (x.W.map fun q => ((q.1 : ℕ) : ℤ)) := by
  have lX : (rowMajor x.X).length = x.N * x.D := length_rowMajor _
  have lY : (rowMajor x.Y).length = x.N * x.D := by rw [Nat.mul_comm]; exact length_rowMajor _
  have h := seg_memOf ([(x.N : ℤ), (x.D : ℤ), (x.W.length : ℤ)] ++ extra ++ rowMajor x.X ++
    rowMajor x.Y) (x.W.map (fun q => (q.1.val : ℤ))) (x.W.map (fun q => (q.2.val : ℤ)))
  simp only [List.length_append, List.length_cons, List.length_nil, lX, lY] at h
  exact h

/-- Their columns stand behind the rows. -/
theorem thinInstance_seg_cols : Seg (memOf (x.input extra))
    (3 + extra.length + x.N * x.D + x.N * x.D + x.W.length) (x.W.map fun q => ((q.2 : ℕ) : ℤ)) := by
  have lX : (rowMajor x.X).length = x.N * x.D := length_rowMajor _
  have lY : (rowMajor x.Y).length = x.N * x.D := by rw [Nat.mul_comm]; exact length_rowMajor _
  have h := seg_memOf ([(x.N : ℤ), (x.D : ℤ), (x.W.length : ℤ)] ++ extra ++ rowMajor x.X ++
    rowMajor x.Y ++ x.W.map (fun q => (q.1.val : ℤ))) (x.W.map (fun q => (q.2.val : ℤ))) []
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_map, lX, lY,
    List.append_nil] at h
  exact h

variable {x extra}

/-- All numbers of the input fit in a word. -/
theorem abs_thinInstance_input_le {w : ℤ} (hN : (x.N : ℤ) ≤ w) (hD : (x.D : ℤ) ≤ w)
    (hW : (x.W.length : ℤ) ≤ w) (hU : (x.U : ℤ) ≤ w) (hextra : ∀ v ∈ extra, |v| ≤ w) :
    ∀ v ∈ x.input extra, |v| ≤ w := by
  have hlt : ∀ i : Fin x.N, |((i : ℕ) : ℤ)| ≤ w := fun i => by
    rw [abs_of_nonneg (by positivity)]
    exact le_trans (by exact_mod_cast i.isLt.le) hN
  intro v hv
  simp only [ThinInstance.input, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map] at hv
  rcases hv with (((((rfl | rfl | rfl) | hv) | hv) | hv) | ⟨q, -, rfl⟩) | ⟨q, -, rfl⟩
  · rwa [abs_of_nonneg (by positivity)]
  · rwa [abs_of_nonneg (by positivity)]
  · rwa [abs_of_nonneg (by positivity)]
  · exact hextra v hv
  · obtain ⟨i, j, rfl⟩ := mem_rowMajor hv
    exact (x.boundX i j).trans hU
  · obtain ⟨i, j, rfl⟩ := mem_rowMajor hv
    exact (x.boundY i j).trans hU
  · exact hlt q.1
  · exact hlt q.2

end

end Light.Sec4

end
end

section

/-!
# The table of subsets: how a row is made from the row before it

Section 2.3.4: "We fix K₀² ≤ K distinct subsets of {1, …, L} of size m, one for each block product
of the grid, the same in every tile."  The programs keep them in a table.  Row number `s` of the
table is the mask `Spec.unrank L m s`, as `L` cells 1 and 0 (`bit`).  No program occurs here.

* The first row is `m` ones followed by zeros (`bit_unrank_zero`).
* Two consecutive masks are `pre 1 0 0^a 1^b` and `pre 0 1 1^b 0^a` (`Spec.unrank_succ_shape`).  So
  one pass from the end of the old row finds `b` and the length of `pre`: `scanAt` is the state of
  this scan after a number of rounds, and `scanAt_shape` is what it has found after all rounds.
* A second pass writes the new row: `newCell` is the cell that it writes (`bit_unrank_succ`), and
  the numbers that it computes on the way are small (`scanAt_fits`).
-/

@[expose] public section

namespace ThreeSumApsp.Spec.Subsets

/-- A truth value as a cell. -/
def bit (b : Bool) : ℤ := if b then 1 else 0

/-- Row 0 of the table is `m` ones followed by `L - m` zeros. -/
theorem bit_unrank_zero {L m q : ℕ} (hm : m ≤ L) (hq : q < L) :
    bit ((Spec.unrank L m 0).getD q false) = if q < m then 1 else 0 := by
  rw [Spec.unrank_zero hm]
  grind [bit]

/-- The entries of a list of the form `pre ++ x :: y :: (u^a ++ v^b)`. -/
private theorem getD_shape (pre : List Bool) (x y u v : Bool) (a b q : ℕ) :
    (pre ++ x :: y :: (List.replicate a u ++ List.replicate b v)).getD q false =
      if q < pre.length then pre.getD q false
      else if q = pre.length then x
      else if q = pre.length + 1 then y
      else if q < pre.length + 2 + a then u
      else if q < pre.length + 2 + a + b then v else false := by
  grind

/-! ## The backward scan -/

/-- The state of the scan: the phase (0 while the ones at the end of the row are counted, 1 while
the zeros before them are passed, 2 when the 1 before these zeros has been found), the number of
ones at the end of the row, and the position of the 1 that was found.  The three fields are the
contents of three local variables of the routine, so they are integers, and `scanStep` and `newCell`
compare them by `<`, the comparison of the language. -/
structure Scan where
  /-- The phase: 0, 1 or 2. -/
  phase : ℤ
  /-- The number of ones at the end of the row. -/
  ones : ℤ
  /-- The position of the last 1 that is followed by a 0. -/
  pos : ℤ

/-- The result of a scan fits into a row of `L` cells: the position `p` and the number `b` of ones
are natural numbers with `p + 2 + b ≤ L`. -/
def Scan.Fits (S : Scan) (L : ℕ) : Prop := 0 ≤ S.pos ∧ 0 ≤ S.ones ∧ S.pos + 2 + S.ones ≤ L

/-- One round of the scan: `x` is the cell that is read, and `q` its position. -/
def scanStep (x q : ℤ) (S : Scan) : Scan :=
  if S.phase < 1 then (if x < 1 then { S with phase := 1 } else { S with ones := S.ones + 1 })
  else if S.phase < 2 then (if x < 1 then S else { S with phase := 2, pos := q })
  else S

/-- The state of the scan of a row of length `L` after `j` rounds. -/
def scanAt (row : ℕ → ℤ) (L : ℕ) : ℕ → Scan
  | 0 => ⟨0, 0, 0⟩
  | j + 1 => scanStep (row (L - 1 - j)) ((L : ℤ) - 1 - (j : ℤ)) (scanAt row L j)

/-- One round counts at most one more 1. -/
private theorem scanStep_ones (x q : ℤ) (S : Scan) :
    (scanStep x q S).ones = S.ones ∨ (scanStep x q S).ones = S.ones + 1 := by
  unfold scanStep
  split_ifs <;> simp

/-- After `j` rounds at most `j` ones have been counted. -/
theorem scanAt_ones_le (row : ℕ → ℤ) (L j : ℕ) :
    0 ≤ (scanAt row L j).ones ∧ (scanAt row L j).ones ≤ j := by
  induction j with
  | zero => simp [scanAt]
  | succ j ih =>
    have hstep := scanStep_ones (row (L - 1 - j)) ((L : ℤ) - 1 - (j : ℤ)) (scanAt row L j)
    rw [scanAt]
    push_cast
    omega

section shape
variable {pre : List Bool} {a b L : ℕ} {row : ℕ → ℤ} (hL : L = pre.length + 2 + a + b)
  (hrow : ∀ q < L, row q =
    bit ((pre ++ true :: false :: (List.replicate a false ++ List.replicate b true)).getD q false))
include hL hrow

/-- The cell that round `j` reads: 1 for the `b` ones at the end of the row, 0 for the `a + 1` zeros
before them, and 1 for the cell before these. -/
private theorem row_sub (j : ℕ) (hj : j ≤ b + a + 1) :
    row (L - 1 - j) = if j < b then 1 else if j < b + a + 1 then 0 else 1 := by
  rw [hrow _ (by omega), getD_shape]
  grind [bit]

/-- Phase 0: the `b` ones at the end of the row are counted. -/
private theorem scanAt_count (j : ℕ) (hj : j ≤ b) : scanAt row L j = ⟨0, j, 0⟩ := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [scanAt, ih (by omega), row_sub hL hrow j (by omega), if_pos (by omega)]
    simp [scanStep]

/-- Phase 1: the `a + 1` zeros before the ones are passed. -/
private theorem scanAt_pass (i : ℕ) (hi : i ≤ a) : scanAt row L (b + 1 + i) = ⟨1, b, 0⟩ := by
  induction i with
  | zero =>
    rw [Nat.add_zero, scanAt, scanAt_count hL hrow b le_rfl, row_sub hL hrow b (by omega),
      if_neg (by omega), if_pos (by omega)]
    simp [scanStep]
  | succ i ih =>
    rw [← Nat.add_assoc, scanAt, ih (by omega), row_sub hL hrow _ (by omega), if_neg (by omega),
      if_pos (by omega)]
    simp [scanStep]

/-- Phase 2: the 1 before the `a + 1` zeros is found, at the position after `pre`, and from then on
the state stays as it is. -/
private theorem scanAt_found (i : ℕ) (hi : i ≤ pre.length) :
    scanAt row L (b + 1 + a + 1 + i) = ⟨2, b, pre.length⟩ := by
  induction i with
  | zero =>
    rw [Nat.add_zero, scanAt, scanAt_pass hL hrow a le_rfl, row_sub hL hrow _ (by omega),
      if_neg (by omega), if_neg (by omega),
      show (L : ℤ) - 1 - ((b + 1 + a : ℕ) : ℤ) = pre.length by omega]
    simp [scanStep]
  | succ i ih =>
    rw [← Nat.add_assoc, scanAt, ih (by omega)]
    rfl

/-- The scan of a row of the shape `pre 1 0 0^a 1^b` finds `b` and the length of `pre`. -/
private theorem scanAt_shape : scanAt row L L = ⟨2, b, pre.length⟩ := by
  rw [← scanAt_found hL hrow pre.length le_rfl]
  congr 1
  omega

end shape

/-! ## The writing pass -/

/-- The cell number `q` of the new row, from the cell of the old row and the result of the scan. -/
def newCell (S : Scan) (old q : ℤ) : ℤ :=
  if q < S.pos then old else if q < S.pos + 1 then 0 else if q < S.pos + 2 + S.ones then 1 else 0

section next
variable {L m s : ℕ} (hs : s + 1 < L.choose m) {row : ℕ → ℤ}
  (hrow : ∀ q < L, row q = bit ((Spec.unrank L m s).getD q false))
include hs hrow

/-- **From one row to the next.**  If row number `s` has a successor, the cells of row `s + 1` are
given by `newCell`, from the cells of row `s` and the result of its scan. -/
theorem bit_unrank_succ {q : ℕ} (hq : q < L) :
    bit ((Spec.unrank L m (s + 1)).getD q false) = newCell (scanAt row L L) (row q) q := by
  obtain ⟨pre, a, b, hL, hthis, hnext⟩ := Spec.unrank_succ_shape hs
  rw [hthis] at hrow
  rw [scanAt_shape hL hrow, hrow q hq, hnext, getD_shape, getD_shape, newCell]
  dsimp only
  split_ifs <;> first | rfl | (exfalso; omega)

/-- The result of the scan of a row that has a successor fits into a row. -/
theorem scanAt_fits : (scanAt row L L).Fits L := by
  obtain ⟨pre, a, b, hL, hthis, -⟩ := Spec.unrank_succ_shape hs
  rw [hthis] at hrow
  rw [scanAt_shape hL hrow, Scan.Fits]
  dsimp only
  omega

end next

end ThreeSumApsp.Spec.Subsets

end
end
