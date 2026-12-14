# Unit-distance final grid: trusted statement

Board: https://bigospeedrun.com/other/unit-distance-grid

`Statement.lean` is the trusted statement of the `unit-distance-grid` profile. It is not a proof of a
bound. For a whole number `v`, the race target is:

```lean
theorem Race.bound : GridRefinement.Bound.{0} v := by
  -- proof supplied by a contributor
```

A smaller `v` is better. The verifier supplies the statement and puts the submitted number in place of
`v`. The contributor does not choose the board or the definitions. The target is at universe `0`.

## What `Bound v` says

`Bound v` says: there are grid dimensions `n` and `m` (both at least 1) with `n * m ≤ v`, and the
final algebraic step holds on the `n × m` grid of indexed edges. The step is `GridObstruction n m`, for
every constant field `k` and every algebraically closed field `F` of characteristic 0. It says:

- left points `(z i, w i)` and anchors `(a j, b j)` are in `GeneralPosition` over a subfield `B`
  (joint algebraic independence, with the plane and curve cases);
- the distance labels `labels i j` are transcendental over `k`, and
  `(z i - a j) * (w i - b j) = 2 - labels i j - (labels i j)⁻¹` for every edge;
- then the labels do not satisfy all the rectangle relations
  `labels i j * labels 0 0 = labels i 0 * labels 0 j * c` with `c` in `k`.

The score is the least `n * m` for which that holds. The grid counts the base vertex at index 0 in each
direction. The 32 of the board is the 8×4 grid.

## Source

The file is a copy of `lean/TrustedStatement.lean` at commit
`084b2f3d2ffafab9f0c341eab72e6c438b19ebd2` of https://github.com/mvp593/math (Max Petersen, with Codex
assistance; branch `unit-distance-grid-32`), blob `5e92f060`, with one word removed: `private` at line 28
(`mapLocus`). A private name carries its module name, so a copy in a submission could not match the challenge in
Comparator. A submission copies this file, not the file of the source repository. The mathematics is Rohan Arun's 8×4 refinement.
The framework is OpenAI's planar unit-distance Lean library (https://github.com/openai/math at
`4eaee87548250b2682affda7d05d947c05554bae`). See `provenance.json` and `NOTICE`. The review is in
verifier issue #244.

## Review points

- `Bound v` has no method selection: it takes any positive shape with a proof of the obstruction, so the
  board is open below 32. A claim below 32 needs a proof of `GridObstruction n m` with `n * m < 32`.
- The statement imports only Mathlib and defines the grid, the positions, the rectangle relation and the
  score. It has no proof and no `sorry`.
- `GeneralPosition` asks for joint algebraic independence of the left and right coordinates. OpenAI's own
  grid lemmas use separate independence. The author's package connects them: `no_rectangles_of_grid`
  and `no_rectangles_of_bound` turn a proof of `Bound v` into OpenAI's `no_rectangles` at any dimensions.
  `PartialAudit.lean` of the package checks that `@no_rectangles_of_bound 32 Race.bound` has the exact
  type of OpenAI's `no_rectangles`. That connection is in the package, not in the trusted statement: it
  shows that the statement is the right one. The verifier does not check it for each submission; the maintainer smoke
  builds it once (see its `lean.log`).
- Controls of the author (in his package, not trusted): `grid_hypotheses_satisfiable n m` builds a model of
  all the hypotheses for any shape. `no_grid_obstruction_of_single_side` shows the obstruction fails when
  `n = 1` or `m = 1`, and `not_bound_three` shows `Bound 3` is false. They show that the hypotheses are
  consistent and that the target is not trivial.
- No control rules out bounds below 32. That needs the symmetry classification, which is not formalized.

## Pins

Lean `leanprover/lean4:v4.34.1` and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`
(`profiles/lake-manifest.json`, the DFT pin). Range `0 ≤ v ≤ 100`: the board baseline is 100 (the 20·5
grid of the preprint).
