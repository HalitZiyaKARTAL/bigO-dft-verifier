# Big O Speedrun verifier

This repository runs public Lean proof checks on a fresh GitHub-hosted VM.
A maintainer starts **Verify a Lean proof** from the Actions tab. The workflow
uploads full logs and a JSON receipt, including failed and incomplete checks.
No leaderboard file is changed by a run.

## Start a run

The workflow has five inputs:

| Input | Meaning |
|---|---|
| `repo_url` | Public `https://github.com/OWNER/REPO` submission URL |
| `commit` | Complete 40-digit commit SHA; branch names are rejected |
| `challenge_file` | Registered statement file in **this verifier repository** |
| `theorem_names` | Comma-separated names allowed by that statement's profile |
| `lean_toolchain` | Toolchain pinned by the reviewed profile |

The first profile is `challenges/dft/UniformFourier233.lean`, Lean 4.34.1.
It checks `OAI.PowerSaving.transform_mainY` and
`OAI.PowerSaving.convolution_mainY` at saving `7547360/10^10`.
The dispatch defaults pin Chafik Boukhalfa's (`chafreaky`) [PR #2](https://github.com/jacobalansussman/wht-power-saving-lean/pull/2)
head `837dc3130adc79f7b7ab4ddd56c15576bbd766b0`, observed 2026-10-10.
The repository `chafreaky/wht-power-saving-lean` is gone (404 since 2026-12-20), so the dispatch default and the
dft smoke (`smoke.REPO`) fetch the same commit from `https://github.com/bigospeedrun/verifier-smoke-dft`, our
unmodified public mirror (Apache-2.0, LICENSE and NOTICE kept; task ee96ac98).
A new challenge or toolchain requires a reviewed repository change.

## Patched lean4export

`profiles/tools.json` pins lean4export `076e8e5` plus two patches, each pinned by sha256 in
`lean4export_patches` and applied in order with `git apply --check` first. `profiles/anthropic-tools.json`
(3SUM, APSP, average sensitivity, prime gaps, integer-factoring-sqrtlog, all on Lean v4.33.1) applies the same two
files to its lean4export `15f6055` since 2026-12-16:

- `patches/lean4export-pr52-natlit-print.patch`: [lean4export PR #52](https://github.com/leanprover/lean4export/pull/52)
  by lordwilsonDev as is (upstream head `21deacbe`). `Nat.repr` prints a natural number one digit at a time,
  which is quadratic; the PR prints by divide and conquer, byte for byte the same output.
- `patches/lean4export-natlit-parse.patch`: [lean4export PR #60](https://github.com/leanprover/lean4export/pull/60),
  the parse side of #52 (our PR). Comparator parses the export with `String.toNat?`, also quadratic;
  `parseDecNat?` gives the same result on every string.

Why: verifier#187 has natVal literals of 1.9 M digits. Without the patches, its export did not end in 5 h 14 min
(about 810 s per literal); with them, the export took 19-28 min and the full Lean check passed in 3 h 13 min
(task b1457f08, Measurements 1b-1d, 2026-11-11/12). After `build-comparator`, setup builds
`tests/lean/NatTest.lean` against a copy of the patched source and runs it (`nattest`): both functions must equal
Lean's own on edge cases, values next to powers of ten and random digit strings, and a 1.9 M-digit value must
print and parse in at most 60 s each. A failure stops setup before any submission code.

The patches on `anthropic-tools.json` (Lead GO, 2026-12-16): verifier#384 (3SUM) timed out in its Lean unit while
the unpatched lean4export `15f6055` exported the solution for 5 h 27 min on one CPU (run 49746528802). Both patch
files apply cleanly to `15f6055`. We built them as setup does, with Comparator `3927ad3` (which imports
`Export.Parse`) and `lake build lean4export comparator` on Lean v4.33.1 on the desktop (leanprover sources only,
21 jobs), and `nattest` passed (1,893,865 digits: print 196 ms, parse 250 ms). A test holds that every board on
`anthropic-tools.json` uses Lean v4.33.1; a board there on another toolchain needs this build repeated first.
`tools-v4.36.0.json` (union-closed, task
66e56b49) patches lean4export `5a9a355`, the revision in Comparator `e3dcf30`'s own lake-manifest, whose `Export.lean` is
the one of `076e8e5`, with the same two files; the patched build and NatTest passed on Lean v4.36.0 on the desktop
(2026-12-19), and a test holds that every board on that file uses Lean v4.36.0. Since 2026-12-19 `tools-v4.35.0.json`
(grh-measure and the maintainer-only integer-factoring profile, Lean v4.35.0) has them too, on the same lean4export
`5a9a355`; the patched build and NatTest passed on Lean v4.35.0 on the desktop, and a test holds that file to v4.35.0.
`tools-v4.33.0-rc2.json` (critical-line zeros and its maintainer profile, lean4export `9fb131b`) had them from verifier
`96dfabe` until its confirm smoke (issue #410): it has no lean4export patches again, exactly as before (see Hash-consed
lean4export, Where the patch does not go). The two files apply cleanly to `9fb131b` and the patched build and NatTest
passed on Lean v4.33.0-rc2 on the desktop (2026-12-19), for a later return. When upstream merges both PRs,
move the pins past them and delete the patches, the `lean4export_patches` entries and the self-test.

## Hash-consed lean4export

`profiles/anthropic-tools.json` (Lean v4.33.1, lean4export `15f6055`), `profiles/tools.json` and
`profiles/tools-chain.json` (Lean v4.34.1, lean4export `076e8e5`) apply `patches/lean4export-expr-hashcons.patch` (ours)
after the two natlit patches, under its own key `lean4export_identity_patches`, pinned by sha256 like the others (Lead:
adopted, narrow pin first on anthropic-tools.json, 2026-12-18; the two v4.34.1 files after the prime-gaps silent smoke on
it passed, run 50449149914). `tools-v4.36.0.json` has it from the start (task 66e56b49).
`tools-v4.33.0-rc2.json` (critical-line zeros) and `tools-v4.35.0.json` (grh-measure, integer-factoring) do not have it
(see below). The same patch file applies to the lean4export pins `15f6055`, `076e8e5` and `5a9a355`. It changes how lean4export finds an expression it has already written, never what it
writes.

Why: lean4export `15f6055` keeps the expressions it has written in hash maps keyed by the expression itself, so each
lookup compares whole expression trees (`lean_expr_eqv`). The solution export of verifier#384 (3SUM) ran 5 h 27 min
and did not end (run 49746528802); stack samples showed the time in that comparison. The patch gives each expression a
canonical id: first by address, then by the node's shape with the ids of its children, so two expressions get the same
id exactly when `lean_expr_eqv` holds (binder names, binder info and let names ignored; mdata entries compared in order).
The address map is emptied at each top-level expression, so it does not keep every expression alive for the whole export.
Measured on GitHub (run 50438439964, the restored builds of run 50385262225): #384's export ended in 322.5 s (4.03 GB,
exporter peak 7.02 GB without page cache, 1.98 GB swap), and #390's export (Lean Verified with the unpatched exporter)
was byte-identical (738,153,030 bytes, sha256 `ab744e86...a902`) in 45 s instead of 115 s. On the desktop the output was
byte-identical on all of Init (with and without `--export-mdata`), Std and Lean; the exporter's own peak memory there is
25-33% higher on ordinary exports, which the Lead accepted: the export ends before the replay, and the replay sets the
peak of the unit.

Setup keeps a copy of the exporter source before this patch (the reference, `tools/lean4export-reference`), builds
both, and after NatTest runs the identity self-test: both exporters export all of Init, all of Init with
`--export-mdata`, and a generated fixture (2,000 Nat literals with the same low 64 bits, so the same Lean hash, and
definitions that differ only in binder names). Each pair must have the same sha256 and size
(`artifacts/exporter-identity.json`); a difference stops setup before any submission code. On GitHub the self-test
adds about 65 s to each setup (prime-gaps smoke); a split run sets up in each job.

Build evidence for v4.34.1 (desktop, leanprover sources and our code only, `verifier.build_comparator_tools` on the pins
of each file): every step passed, including NatTest on the patched source and, on `tools-chain.json`, the segmented-check
self-test; all of Init (347,555,345 bytes), Init with `--export-mdata`, the fixture, all of Std (574,243,913 bytes) and
all of Lean (751,594,857 bytes) were byte-identical between the reference and the patched exporter.
`tools-v4.35.0.json` and `tools-v4.33.0-rc2.json` had the patch from 2026-12-19 (verifier `96dfabe`, after their natlit
patches) until the smokes below; the build evidence stays valid for a later return. Build evidence (desktop, 2026-12-19, the same method), all byte-identical between the reference and the patched
exporter: on v4.35.0, all of Init (345,690,182 bytes), Init with `--export-mdata` (348,259,701 bytes), the fixture
(859,612 bytes), all of Std (562,170,995 bytes) and all of Lean (741,729,630 bytes); on v4.33.0-rc2, all of Init
(347,714,183 bytes), Init with `--export-mdata` (350,258,531 bytes), the fixture (859,616 bytes), all of Std (572,265,392
bytes) and all of Lean (747,809,051 bytes).

**Where the patch does not go.** The patch helps an export with heavy sharing (3SUM #384: the solution export stalled
for more than 5 h without it, and took 322 s with it). It costs memory: the exporter needs 25-38% more on ordinary
exports (desktop, all of Init, Std and Lean). A profile whose Lean unit already runs at the memory cap stays without it
(Lead, 2026-12-19). The critical-line zeros smoke on `tools-v4.33.0-rc2.json` with the patch (issue #407, run
50528792841, verifier `96dfabe`) passed, but its export took 728 s with a peak of 14.59 GB and 19.25 GB of swap, against
395 s, 12.43 GB and 16.79 GB for the same proof on the old tools (issue #364, run 49195099783); its Lean unit is at 100%
of the cap without page cache. So that file kept only the natlit patches. Its confirm smoke with the natlit patches alone
(issue #410, run 50573296310, verifier `136b8c4`) passed, but its export took 628 s with a peak of 13.58 GB and 16.10 GB
of swap, and its Lean unit 3,497 s: not back near #364's 395 s and 12.43 GB. So the natlit patches came off that file
too, and it is exactly as before (Lead, 2026-12-19). These are single runs and GitHub runners vary (#410's Lean unit
without the hash-consing patch was longer than #407's with it); the decision keeps the last measured state. The GRH smoke on
`tools-v4.35.0.json` with the patch (issue #409, run 50558592681, verifier `96dfabe`) passed faster (export 435 s against
477 s, Lean unit 2,539 s against 3,096 s for issue #386, run 49754436802, which had no lean4export patches), but its peak
at the end of the export rose from 12.41 to 13.79 GB, its swap from 4.21 to 5.89 GB, and its no-cache peak from 94% to
100% of the cap. An out-of-memory failure costs more than the 9 minutes gained, so that file also keeps only the natlit
patches (Lead, 2026-12-19).
`tools-v4.36.0.json` (task 66e56b49) has the natlit patches and the hash-consing patch from the start. Build evidence for
v4.36.0 (desktop, 2026-12-19, the same method): every step passed, and all of Init (347,772,063 bytes), Init with
`--export-mdata` (350,035,369 bytes), the fixture (859,612 bytes), all of Std (557,816,663 bytes) and all of Lean
(746,379,144 bytes) were byte-identical between the reference and the patched exporter.

**Before the in-core comparator move (task 49290141).** Lean v4.35.0 merged Comparator and lean4export into
Lean core (`lake comparator`, `lake check`), and the standalone tools are deprecated. Our patches to the standalone
tools cannot ride along. The move must answer each of them again: the two lean4export natlit patches above, the
hash-consing patch, the nanoda thread and stack patch (`patches/comparator-nanoda-threads.patch`), and the replay-marker flush
(`patches/comparator-flush-replay-marker.patch`, Known limits, the `-mid` bundle). Without that flush, or an
in-core tool that flushes the marker itself, the `-mid` bundle is never written and a runner lost in the replay
leaves the `-pre` bundle only.
The first slice of the move is in the next section (In-core check): it keeps our lean4export and its natlit patches,
and writes the `-mid` record itself before the Lean kernel unit starts.

## In-core check

A tools file with `"checker": "incore"` (task 49290141, Lead GO 2026-12-20) has no Comparator, nanoda or landrun.
The Lean check is then Lean's own `lake comparator --challenge-from-export C --solution-from-export S` (Lean v4.35.0
and later), split in two units so that each has its own 14G cap. In one process, `lake` keeps the memory of the two
parsed exports while `leanchecker` runs: on GRH (run 49831583523) that was 6.94 GB next to leanchecker's 6.70 GB, with
about 3.7 GB left under the cap, and a desktop test showed that lake does not give that memory back (2026-12-20).
`profiles/tools-incore-v4.35.0.json` has the lean4export pin and the two natlit patches of `tools-v4.35.0.json`. Its
only board is grh-measure. `profiles/tools-incore-v4.36.0.json` has the lean4export, elan and nanoda pins and the two
natlit patches of `tools-v4.36.0.json`. Its only board is union-closed (the Lead's pick for the first open board,
2026-12-20: its standalone Comparator `e3dcf30` is the last one, and the board had no submission yet). Desktop run of
setup's in-core path for that profile (our code and the self-test fixtures only, 2026-12-20): lean4export build, NatTest,
primitiveTargets, bos-compare, the exporter leg (all 7 sources byte-equal to v4.36.0's `leanexport`), the 7 verdict
cases equal to upstream, and the nanoda build passed in 37 s.
`tools-v4.36.0.json` stays for a rollback (one profile line). The in-core check runs on a `github-split` or plain
`github` profile, never in a check chain; a profile with the nanoda pass on needs a `nanoda` pin in its in-core file;
and an in-core file may have no other keys (`checker`, `lean4export`, `lean4export_patches`, `nanoda`, the elan pins):
prepare and setup refuse anything else. Another board moves only on the Lead's pick, with a smoke on that board's own
fixture.

**Setup.** Our lean4export at its pin with its patches, built alone (`tools/lean4export`), and NatTest as before.
`bos-compare` (`scripts/incore/BosCompare.lean`) is built against the toolchain's own Lake library. It is upstream
`verifyCompare` (`lake/Lake/CLI/Check.lean`, `verifyMatch`): it parses both exports with `LeanExport.parseStream`, then
calls `compareAt` with the theorem names and permitted axioms, the definition names and `primitiveTargets`, then
`checkAxioms`, in that order, and it prints upstream's `error: ...` line when it rejects. Its copy of
`primitiveTargets` must be the toolchain's: setup compares the lines of the list with the toolchain's `Check.lean`
source, byte for byte, and stops when they differ or when the source is not there. Then the differential self-test
(`incore-selftest.json`): fixtures in `tests/lean/incore`, exported by our lean4export as in a real check, go through
upstream `lake comparator --challenge-from-export --solution-from-export --inadvisably-no-sandbox` and through
bos-compare + `leanchecker --silent --from-export`. The good proof must pass both; a wrong statement, an extra axiom,
a sorry, a changed definition and a changed primitive (`Nat.add` with another reducibility height, made from the good
export) must fail bos-compare with upstream's error line; a theorem with another theorem's proof (made from the good
export) must pass bos-compare and fail leanchecker, as it fails upstream. Any difference stops setup. On the desktop
(Lean v4.35.0, 2026-12-20) the setup steps took about 25 s and all 7 cases gave upstream's verdict.

**Our exporter against upstream's** (slice 2, Reviewer note 1). Upstream `lake comparator` exports with the toolchain's
bundled `leanexport`; the in-core check keeps our lean4export with its natlit patches, because the bundled exporter
prints and parses a Nat literal in quadratic time (about 15 min for one 1.9 M-digit literal on the desktop, Gate 1 in
the task notes). So the self-test first exports each fixture, and `BigLiteral.lean` (a 4,772-digit literal, so the natlit
print patch runs), with both exporters, and stops setup unless the bytes are equal (`incore-selftest.json`, key
`exporters`). Then the verdict cases above are also upstream's verdicts on upstream's own exports. Desktop evidence
(Lean v4.35.0, 2026-12-20): our lean4export `5a9a355` + natlit and `leanexport` gave byte-identical exports of every
fixture and of all of Init (345,690,182 bytes), all of Std (562,170,995 bytes) and all of Lean (741,729,630 bytes), at the
same speed (Lean: 20.7 s against 21.2 s).

**The check: four units** (`verifier.verify_incore`), each a `launch_github` unit with its own caps in the offline
sandbox, in this order. A unit that is missing or does not exit 0 fails the whole check; no unit is skipped.

1. `incore-challenge`: build the challenge (its old `.olean` removed first, as before) and export it with our
   lean4export to `/tmp/challenge.export`. The controller then moves the file out of the scratch folder into
   `exports/`, which no unit can write, and records its sha256. The export names are upstream's export targets
   (the Quot constants when `Quot.sound` is permitted, the theorems, the axioms, `primitiveTargets`, the definitions).
2. `incore-solution`: build the solution (a no-op after the split restore) and export it the same way. The export
   file is opened with `O_EXCL | O_NOFOLLOW`, and the controller moves only a regular file.
3. `compare`: bos-compare on the two exports.
4. `lean`: `leanchecker --silent --from-export` on the solution export, with `LEAN_ABORT_ON_PANIC=1`, as upstream runs
   it. The controller writes `lean-partial.json` (the `-mid` bundle) just before this unit starts.

Units 3 and 4 get a new empty scratch folder each and the exports folder read-only, and the controller checks the
sha256 of both exports before and after each of them: a changed export fails the check (`export_changed`). The
compare unit and the Lean kernel unit together are the upstream comparator, and no submission code runs in them.
All four units have the swap of the Lean unit, and its reserve weights where the profile has `large_check_swap`.

**The receipt.** `kernels.lean` has `checker: incore`, the outcome, `summary` (which units ran, in plain words, and
that compare + lean together are the upstream comparator), `units` (one record per unit with its own peaks and log),
`export_sha256`, the highest peaks and the summed wall time; the resource report lists each unit. The outcome
(`verdicts.incore_outcome`): passed only when all four units ran in order with exit 0 and both exports are
unchanged; an oom-kill, timeout or disk stop of any unit is incomplete; a statement or definition mismatch comes only
from the compare unit's log (`statement_mismatch`, as before), and so does upstream's axiom check ("Illegal axiom
detected: 'X'" gives `pending_review` `illegal_axiom` with `axiom` X, the status class of the standalone path; the axiom
audit then decides the final result; Lead, 2026-12-20); a compile error comes only from the solution export's
log; a failed Lean kernel unit is `pending_review` (`ambiguous_failure`), not rejected, because a leanchecker crash
must not read as a final rejection; the summary then says that the statement already matched.

**The site** reads an in-core receipt like any other: the importer also requires the log of each unit in the archive,
and the receipt page names the comparator built into Lean. Its tests use the receipt of the first in-core run, the
GRH smoke (issue #413, run 50613272947: all four units passed, the highest at 46% of the cap). No open board uses the
in-core check yet: the Lead picks the first one after slice 2, with a smoke on that board's own fixture.

**The plain github runner** (slice 2). Without the split build, the solution export unit builds the solution itself.
An oom-kill during that build (fewer finished Lake chains in the unit's log than chain targets) starts the unit again
with the next Lake worker count (4, 3, 2, 1), as the Lean unit of the standalone check does; Lake keeps each finished
module, and the controller removes a partial `solution.export` before the next attempt. The record of that unit then
has its `attempts`. The challenge export unit still runs before any submission code.

**The nanoda unit** (slice 2). When the profile has the nanoda pass on, the verify job's nanoda step runs our pinned
nanoda (`nanoda_bin`, the same pin as before, built in setup when the in-core file has a `nanoda` pin) on the solution
export that the Lean stage pinned (`kernels.lean.export_sha256`), in its own unit with a new empty scratch folder and the
exports read-only. The sha256 is checked before and after each attempt. The controller writes the config
(`control/nanoda-incore.json`, read-only in the sandbox) as Comparator did, with the thread count and the stack size of
the attempt (the two fields of our Comparator nanoda patch): an oom-kill starts again with fewer threads (4, 2, 1), a
stack overflow with a larger stack (256, 1024, 4096 MiB), under the same time rule as before. We keep
`unpermitted_axiom_hard_error: true` as before (upstream's in-core comparator sets false). The outcome
(`verdicts.incore_nanoda_outcome`) stays advisory: exit 0 passes, nanoda's own `self.def_eq(u, v)` assertion is a
rejection as before, a resource stop is incomplete, anything else is `pending_review`. The unit runs only when the Lean
check passed; otherwise nanoda is incomplete (`lean_not_passed`), so a receipt never shows nanoda passed next to a
rejected Lean check (Reviewer note, slice 2). With no pinned solution export, nanoda is incomplete
(`no_solution_export`). The record's `export_unchanged` says if the solution export kept its sha256 to the end, also
when the last attempt ended with an oom-kill or a timeout (that outcome is incomplete, not `export_changed`). Desktop evidence (nanoda `8de7e0c4`, the
self-test fixture exports, 2026-12-20): with this config at 4 threads / 256 MiB and at 1 thread / 4096 MiB, the good proof
and `BigLiteral` exit 0; the kernel-reject fixture exits 101 with `assertion failed: self.def_eq(u, v)`; the sorry fixture
exits 1 with `export file declares unpermitted axiom "sorryAx"` (`pending_review`; the compare step already rejects it).

**Not in the in-core check yet:** the check chain (`CHAIN_TOOLS` has only v4.34.1 and v4.33.1, and prepare refuses an in-core
file on a chain profile). The chain cuts the kernel replay into segments with our Comparator patch, whose
`Segment.lean` is a copy of that release's `Replay.lean`; `leanchecker` has no segment mode. The in-core tools ignore our
nanoda thread and stack patch (the nanoda unit sets those fields itself) and the replay-marker flush patch: the
in-core check does not need the flush, because the replay is its own unit.

## What the workflow checks

1. Fetch the pinned submission without running its scripts or Lake file.
2. Build pinned Comparator, exporter, nanoda, and landrun tools. Fetch the
   pinned Mathlib cache in a separate trusted setup step.
3. Copy regular Lean source files into a fresh project with our Lake config.
   Comparator first builds and exports our trusted challenge. Its solution
   build then compiles dependency chains from source, one new module at a time.
4. Compare the solution statement and its dependencies with our challenge,
   check permitted axioms, and replay the proof in Lean's kernel.
5. Run `#print axioms` for each target. Run Comparator again with nanoda enabled;
   that pass also repeats Lean's kernel check.
6. Upload `receipt.json`, source/tool hashes, per-stage logs, times, and
   sampled cgroup memory peaks (with and without page cache) as `verifier-receipt-and-logs-…`.

The receipt reports each theorem and kernel separately. The theorems in one
request share a proof closure, so their time and memory measurements are shared.
A complete pass requires both kernels and the axiom audit. A failed workflow
can still contain a completed Lean-kernel pass; read the per-kernel receipt.
A timeout or resource limit gives no mathematical verdict.

The trusted statement is built as the library `VerifierChallenge` (and the axiom audit as `VerifierAudit`) of our own
lakefile, with only the package option `autoImplicit = false`. A profile whose statement is a copy of an upstream
file may set `challenge_lean_options` (task 49290141, 2026-12-15): those two libraries then get these Lean options.
`prepare` refuses the key unless it names only reviewed options (`LEAN_OPTION_NAMES`) and EQUALS the options of one
of the profile's own submission or dependency roots, so the statement can only elaborate as an upstream file of the
same build does; the key adds no option of its own. It keeps option-dependent elaboration equal to upstream. It was
NOT the cause of the GRH mismatch below (a local test gave equal constants with and without the options). Only
`grh-measure` has the key.

A trusted statement whose TARGET constant comes from an upstream file (the GRH measuring run; integer factoring)
is a byte copy of that whole file, header included, with nothing inserted before or between its declarations, or
Comparator refuses it. Lean moves a proof subterm of a definition into an auxiliary constant
`<decl>._proof_1` and reuses an identical one of an earlier definition in the same module, so the same definition
text names another constant when the definitions before it differ. The GRH smokes #373 (run 49411373007) and #382
(run 49705572597) refused "Const does not match between challenge and target 'DirichletLZerosOnLine'" for a copy of
that one definition; a copy of the whole `src/Statements.lean` gave an equal constant (desktop test 2026-12-15, Lean
v4.34.1; repro in the BOS notes). An upstream `Challenge.lean` that imports its statement file never meets this. A race challenge is not affected:
the submission's own statement file is a byte copy of our challenge file, so both sides have the same module order.

The trusted DFT statement is based on our saved OpenAI challenge, not the
submission's challenge. It covers every positive length and every complex
input in the same exact scalar/index RAM, including root-order selection,
supplied canonical root, preparation cost, and polynomial integer/work bounds.
It is an operation-count theorem, not a bit-complexity claim.

## Isolation and resource limits

- `permissions: contents: read`; checkout does not retain credentials. The
  workflow uses no repository secrets and no Actions cache upload/save action.
- A new VM runs each job. Network access is used only for public source fetches
  and trusted tool/dependency setup. No submission code runs during setup.
  Setup loads Ubuntu's packaged `bwrap-userns-restrict` AppArmor profile so
  bubblewrap can create its namespaces; global userns restrictions stay enabled.
- Submission compilation, export, kernel checks, and audit run in a bwrap
  namespace with no network, a private process namespace, and an empty
  environment except for explicit tool paths. Comparator also retains landrun
  and its AF_UNIX restriction. Missing isolation causes a failure.
- Only public system executables/libraries, the toolchain/tools, the fixed
  dependency cache, staged sources, and trusted control files are readable.
  Only the run's build directory and temporary directory are writable.
  The workflow checkout, credentials, host process tree, receipts, and cache
  are outside the submission's writable namespace.
- Submission Lake files, hooks, generators, submodules and compiled objects are
  not used. The trusted challenge imports only fixed Mathlib. Its compiled
  outputs are removed inside the sandbox before each Comparator call so an
  earlier submission build cannot replace the statement used for comparison.
- One workflow runs at a time. New modules compile in dependency order using
  four Lean threads, nice 10, a 4-CPU quota and a 14 GiB RAM cgroup maximum. Builds and the Lean
  check of a one-job run have no swap, so an oom-kill during a build still restarts it with fewer Lake
  workers (a chain's build gets swap for one last try, see Check chain). The nanoda phase, and the Lean check of a split run (its build is done in job 1), get 16 GiB of
  swap on the disposable VM: Comparator retains its parsed proof while the external kernel runs, and the
  builtin replay of one large declaration can pass the 14 GiB cap (verifier#187: one declaration took
  Comparator to 11.6 GB, unit peak 13.2 GB, 0.3 GB swap used). The swap file is on the runner's /mnt disk
  when it has room, else on the work disk, outside the submission mounts; receipts record sampled swap
  use separately. This uses the standard free public runner.
  There is no soft memory limit that would force prolonged reclaim.
- **nanoda threads** (task be5e47b3). The pinned Comparators of `profiles/tools.json` (`d03acab`) and
  `profiles/tools-v4.35.0.json` and `profiles/tools-v4.36.0.json` (both `e3dcf30`) write `"num_threads": 4` into the nanoda config; the patch
  `patches/comparator-nanoda-threads.patch` (key `comparator_nanoda_patches`, applied in setup) reads
  `COMPARATOR_NANODA_THREADS` (1, 2 or 3; anything else keeps 4) and prints `nanoda kernel num_threads: N`, so the
  receipt's `nanoda.log` shows it. The same key of `profiles/tools.json`, `profiles/tools-v4.35.0.json` and
  `profiles/tools-v4.36.0.json` also lists the replay-marker flush patch (see Known limits, the `-mid` bundle). `inside.py` sets the variable only from `control/nanoda-threads.txt`, which the
  controller writes (1 to 4, any other content stops the check). After an `oom-kill` of the nanoda check with the build
  finished, the check starts again in a new unit with 2, then 1 threads (`NANODA_THREADS`), if the time left is at least the
  wall time of the killed attempt: each attempt repeats the export and the Lean replay, and a retry that cannot end would
  hold the queue lease to the deadline. A submission cannot set the count. The profile key `nanoda_threads_start`
  (4, 2 or 1, a reviewed file) starts lower, for a maintainer smoke run or a board whose nanoda keeps being killed.
  `dft` starts at 2 (task bfb78433): on the verifier#208 proof, a test_only rerun (run 46169957487) peaked at 13.86 GB
  without page cache (92% of the cap) from 4 threads and at 9.46 GB (63%) from 2 threads; nanoda took 122 and 134 min.
  `profiles/dft233.json` (the `dft233` entrypoint of the dft smoke fixture) starts at 2 too (task ee96ac98): its smoke
  #428 (run 50873969621) ran nanoda at 4 threads at 98.6% of the cap without page cache.
  `nanoda.attempts` records `nanoda_threads` of each attempt; the receipt has the last as `nanoda_threads`. A nanoda unit that
  dies of memory or time is still incomplete, which never stops Lean Verified. The pin of `tools-v4.33.0-rc2.json`
  writes no `num_threads`, so nanoda runs one worker there (that profile has nanoda off). `anthropic-tools.json` (3SUM,
  prime gaps, APSP, average sensitivity; Comparator `3927ad3`) has its own patch since task bf4c5245 (Lead GO B+,
  2026-12-20), `patches/comparator-3927ad3-nanoda.patch` under the same key: its Comparator wrote no `num_threads` and
  no `stack_size_bytes` (nanoda ran one worker with a 32 MiB stack, and the thread and stack retries did nothing), and
  with `enable_nanoda` it replayed the solution in the Lean kernel a second time after nanoda (on #393, run
  50029619219, the Lean unit's replay took about 148 min, and the nanoda unit was cut at the deadline after 178 min).
  The patch reads `COMPARATOR_NANODA_THREADS` (2, 3 or 4; anything else keeps nanoda's one worker) and
  `COMPARATOR_NANODA_STACK_MIB` (256, 1024 or 4096; anything else keeps 32 MiB) and prints both; with `enable_nanoda` it
  runs no second Lean replay and prints `BOS nanoda unit: no second Lean kernel replay (the Lean unit runs it)`, which
  `verdicts.kernel_outcome` then accepts in place of the Lean kernel's line for the nanoda unit only. The Lean unit's
  config always has `enable_nanoda` false, so its Comparator always replays, and Lean Verified still needs the Lean
  unit's own acceptance. 3SUM starts at 2 threads (`nanoda_threads_start`, Lead: an oom-kill late in a multi-hour
  nanoda run would throw hours away); APSP, average sensitivity and prime gaps start at 1, as before. Its stack
  overflow ends with `uncaught exception: Child exited with 134` (landrun), which `nanoda_stack_overflow` also reads.
  Smokes (Lead): `smoke.TS_FIXTURE` (#393's 3SUM proof, silent, test_only) for nanoda's time and peak at 2 threads, and
  the average-sensitivity fixture (`smoke.AS_FIXTURE`) for no verdict change on a short unit. Results (verifier
  `7ecd7a97`): #419 average-sensitivity passed, nanoda 49 s (93-119 s before); #420 passed, nanoda finished at 2 threads
  in 3,179 s at 8.15 GB without page cache (54% of the cap), no swap, and the verify job ended after 234 of its 335 min.
  The same skip for Comparator `d03acab` and `e3dcf30` (`tools.json`, `tools-v4.35.0.json`, `tools-v4.36.0.json`; the
  same `Main.lean`) is `patches/comparator-no-second-replay.patch` (task 0319641f), the last entry of their
  `comparator_nanoda_patches`: those Comparators ran every external kernel (nanoda) and then always
  `runBuiltinKernel`; with the patch, `runBuiltinKernel` runs only when no external kernel is configured (the Lean unit,
  `enable_nanoda` false), and the nanoda unit prints the same marker. Thread counts do not change with it.
  A chain runs no nanoda, and neither does a profile with `"nanoda": false` (critical-line zeros only,
  `not_run_profile`).
- **nanoda stack** (verifier#226). nanoda runs each checking worker with `stack_size_bytes` from its config (32 MiB by
  default), so `RUST_MIN_STACK` and `ulimit -s` do not change it. The same patch reads `COMPARATOR_NANODA_STACK_MIB`
  (256, 1024 or 4096; anything else keeps 32 MiB), writes it into the nanoda config and prints
  `nanoda kernel stack_size_bytes: N`. `inside.py` sets the variable only from `control/nanoda-stack.txt` (256, 1024 or
  4096; any other content stops the check), which the controller writes. Every nanoda check starts at 256 MiB. After a
  stack overflow (Rust's "has overflowed its stack" abort, then Comparator's `nanoda exited with 134`) the check starts
  again with 1024, then 4096 MiB and the same thread count, under the same time rule as the thread retry; an oom-kill
  after that keeps the larger stack and takes fewer threads. `nanoda.attempts` records `nanoda_stack_mib`; the receipt has
  the last as `nanoda_stack_mib`. A forged overflow line in proof output only costs one more attempt: no result reads it.
- The job timeout is **350 minutes**. Verification stops at a 335-minute total
  deadline, leaving time to save artifacts. Tool setup has a 45-minute limit.
  The controller also stops a check if free disk falls below 1 GiB.
- The runner package steps of setup (`apt-get update` and `apt-get install`) retry a short mirror or network
  failure: up to 3 tries, 15 s and 45 s apart, each with its own log (`apt-update`, `apt-update-try2`, ...). Only
  these steps retry; no submission code has run at that point. A build job (`build` to `build4`) whose setup
  fails uploads `artifacts/` as `verifier-setup-logs-<run>-<attempt>-<issue>-<job>` (2026-12-15, #360 run
  49546539366: the build job's apt error was lost, because it kept only its pack).
- Setup removes only known preinstalled SDK folders on the disposable runner
  to make room for Lean and Mathlib. It does not reuse proof objects or publish
  cache entries from an untrusted build.

## Split build for large proofs

A profile with `"runner": "github-split"` runs in two hosted jobs of one
workflow run. Today `3sum`, `directed-sssp` and `dft` have it (and `prime-gaps` and `critical-line-zeros`). DFT runs split since task 8e55f343: verifier#208 (run 45012852925) built 771 chain targets one after the other in one job, 259 minutes (median 17.6 s per target, shortest 1.3 s: the cost is compile time, not Lake start-up), and the 335-minute deadline killed the Lean unit before the export and the kernel replay. Directed shortest paths run split since task 4be721f7: in one job the Comparator unit built the pinned fork (`Frontier`, about 2,000 Lake jobs) inside the 14 GiB unit and peaked at 14.2 GB (94%) for 54-62 min; split (branch test, run 44929651659) the build job takes 26 min and the Lean check job peaks at 3.0 GB for 8 min. Catalan opened on 2026-10-27, after
the maintainer smoke below passed (run 40497685416, issue #68). 3SUM issues run split
since 2026-11-02: issue #99 compiled one module at a time for 5 h 16 min in one job
and ran out of time (run 41393097953). Each job has the 350-minute job timeout and its
own 335-minute deadline from its own `prepare`. Both issue jobs set `BOS_SPLIT`
from the matrix entry; their unit-test steps clear it, and the suite also passes with
`BOS_SPLIT=true` (rerun 41494392206 of #99 failed there). The PR route has no
build job and never splits: a 3SUM PR runs as one job, as before, and keeps the chain build. The chain targets build one after the other, so a PR tree
is bounded by its compile seconds plus its kernel and nanoda seconds, not by a count. The PR file limit (500 files)
keeps a tree under a third of #208 (1,551 files). Measured: PR #209 (`dft`, 42 files, 16 chain targets, run
45079620824) took 2,436 s in one job: the Lean unit 1,394 s (chain targets 747 s) and nanoda 820 s, peaks 4.5 GB and
9.5 GB. A PR that does not fit the 335-minute deadline stays open with `verification-needs-review`; no verdict is lost.
Add a build job to the PR route only when a real PR times out. A Catalan PR starts no job
(the PR route admits only `dft`, `3sum` and `apsp` folders).

1. Job `build` (`contents: read`, `issues: read`, no secrets) runs the same
   gate, tests, `prepare` and `setup`. Then `verifier.py build` runs one
   parallel `lake build <solution module>` with the real Lake (not the chain
   shim) in the same bwrap sandbox, in the unit `bos-verifier-build`. The unit
   has the same caps as the checks and no swap. It stops 15 minutes before the
   deadline. A failed or partial build does not stop the job. The receipt
   records the exit code, the unit result and the sampled peak memory.
   Lake builds 4 modules at once (`LEAN_NUM_THREADS=4` for Lake), or the profile's
   `lake_workers_start` (Catalan: 1; on verifier#187 the 4, 3 and 2 attempts cost 85 min, darkhipo. 3SUM: 3 since
   task 16c74d17; at 4 workers its build was oom-killed on #408, #420 and #421, about 19 min lost each time). After an
   `oom-kill`, the build continues in a new unit with 3, then 2, then 1
   modules at once, until it stops for another reason or the deadline comes.
   Lake keeps each finished module. The receipt records each attempt
   (`build.attempts`), and `build.log` holds all of them (verifier#182).
   Job 2 uses the same rule when its Lean or nanoda check continues the build:
   the shim reads the count from `control/lake-workers.txt`, which the
   verifier writes before each check. The first check starts at the count of
   job 1's last attempt, and the nanoda check at that of the Lean check. After
   an `oom-kill` before the shim reports each chain done (`exit=0`), the check
   starts again in a new unit with the next count, inside the job's deadline.
   The check record keeps each attempt (`attempts`), and its outcome comes
   from the last attempt only.
2. `verifier.py pack` (trusted, rule S2) runs after the unit has stopped. It
   walks `.lake/build` with `lstat` and never follows a symlink. It keeps only
   the allow-list below (regular files with one link, and directories) and
   records the count and the first 20 names of the other paths. It refuses more
   than 40 GiB of file bytes (`BUILD_MAX_RAW_BYTES`) or 200,000 members. It writes a sorted tar with fixed owners and
   modes and the real mtimes, to the nanosecond, as a stream into `zstd -3 -T4`
   (`build.tar.zst`; Lead, 2026-11-11: `ir/` travels in the pack, and the generated C
   compresses about 36 times). It refuses a compressed file over 8 GiB (`BUILD_MAX_BYTES`).
   The job uploads that file, never the raw folder, as `verifier-build-<run>-<attempt>-<issue>` (1 day). Its
   sha256 is the job output `build_sha256`. That hash covers only `build.tar.zst`.
   `build.json` and `build.log` are data from a trusted step of the same run, and they go
   to the receipt as data only. They are pinned too (Lead, 2026-11-14): `build.json` holds
   the sha256 of `build.log`, and the sha256 of `build.json` is the job output
   `build_record_sha256`. `unpack` refuses a mismatch of either file before it reads them.
   More build jobs (task 3a0d2fb4, 2026-12-14): a split profile may set `"chain": {"max_build_jobs": N}`, N from 1
   to 4 (default 1; `prepare` refuses any other `chain` key on a split profile, and `chain` on a one-job profile).
   The last step of each build job, `verifier.py build_leg` (always, never fails the job), writes the job output
   `next`: true when the build reached the job's deadline (or an OOM back-off that the deadline cut), the job made a
   new pack, and fewer than N build jobs ran. Then job `build2` (and `build3`, `build4`) runs: it has no gate (as
   `chain_build2`), runs `prepare` and `setup`, downloads the pack of the job before it, unpacks it, continues the
   build with the Lake worker count of that job's last attempt, packs and uploads
   `verifier-build-<run>-<attempt>-<issue>-build2` (and so on), and runs `build_leg` again. The build record of
   each job keeps the records of the earlier jobs in order (`build.previous_jobs`). These jobs need no Comparator
   patch, so any toolchain (the check chain's v4.34.1 rule is for its export and check jobs). Critical-line zeros
   has N = 3: #360 (run 49225767824) built 9,871 of 10,094 Lake jobs in its build job, and its check job then spent
   the whole deadline on the rest of the build in the swap of the check unit; the export and the replay never ran.
   To test this path on a fixture that fits one build job, a maintainer smoke may set the dispatch input
   `smoke_build_minutes` (30 to 300, a silent issue smoke only, `smoke.dispatch`): each build job then stops its
   build after that many minutes (`smoke_build_seconds` in the request; `prepare` refuses it off a `test_only` run).
3. Job `verify` has `needs: [build, build2, build3, build4]`; its step `verifier.py build_pick` takes the last of
   them that succeeded with a pack (from `toJSON(needs)`; the jobs that ran must be build..buildK, each before the
   last with `next`), and the download and `unpack` use that job's artifact and outputs. Its gate also stops (claimed only) when
   job 1's gate said `false`. Its `if:` uses `!cancelled()`, because
   GitHub skips a job whose needed job was skipped unless a status function is
   used. So a run without split works as before. After `setup`, a split run
   downloads the tar and runs `verifier.py unpack` (trusted, rule S1). The build
   job must have succeeded, the file must be at most 8 GiB, and `BOS_BUILD_SHA256` must equal its
   sha256. Unpack then decompresses it to a tar on the work disk and stops when the output passes
   the raw cap plus the tar headers (a decompression bomb cannot fill the disk). It checks every member before it writes a file. Only regular files
   and directories with relative UTF-8 names in the allow-list are permitted.
   One other member refuses the whole archive. A source root may not have the
   name of an entry in the toolchain's `lib/lean`. Unpack writes into the empty
   build folder from `prepare`, with `O_EXCL` and `O_NOFOLLOW`, and sets the
   mtimes. If unpack fails, no check runs, and the receipt ends as
   `setup_failed`. The report job runs as before.
4. In a split run (`BOS_SPLIT`), `prepare` writes one chain target, the solution module.
   So Comparator's solution build is one Lake call through the shim. It finds
   the restored files up to date, or rebuilds at the submission's own time cost.
   The kernel checks, the audit and the nanoda pass do not change. Nanoda gets
   the time that is left. For Catalan it can end incomplete (time or memory limit);
   that does not prevent Lean Verified.

The allow-list (`verifier.build_allowed`, one function for pack and unpack),
for each source root R of the profile and its solution dependencies:
`lib/lean/R.<ext>`, `lib/lean/R/…`, `ir/R.<ext>` and `ir/R/…`. Nothing else:
no `VerifierChallenge*`, no `VerifierAudit*`, no `Mathlib/…`, no other folder.
A source root cannot be `Init`, `Std`, `Lean`, `Lake` or `Verifier*`.
The pack never holds a `*.setup.json` file. Lake writes it as the input of a
`lean` call and writes it again at each rebuild. The up-to-date check does not
read it (Lake v4.34.1 and v4.33.1, `Module.buildLean`). It holds the absolute path of each
transitive import. In the 3-SAT smoke (run 43624031679) these files were 21.2 GB
of the 25.1 GB pack, and the export job had 8.2 GB of free disk.

### Why the restore is safe: the LEAN_PATH order

In one job, Comparator builds and exports the challenge before submission code
runs. In job 2, the restored files are there before the challenge build. Lake
source at Lean v4.34.1 and v4.33.1 (the same lines in both tags):

- `src/lake/Lake/Config/Workspace.lean:356-357`: `leanPath` is
  `packages.foldl (fun dirs pkg => pkg.leanLibDir :: dirs) []`. The root package
  is `packages[0]` (line 105; `Load/Workspace.lean:37` makes it with index 0).
  So the root's `.lake/build/lib/lean` comes after every dependency package's
  lib folder.
- `Workspace.lean:391-392` and `:422`: `lake env` sets `LEAN_PATH` to
  `leanPath ++ lakeEnv.leanPath`. `Config/Env.lean:255` puts Lake's `libDir`
  first in `lakeEnv.leanPath`. For the toolchain's own Lake,
  `Config/InstallPath.lean:195-199` (`LakeInstall.ofLean`, used at :423-427)
  sets it to the toolchain's `lib/lean`. So the root's lib folder comes before the
  toolchain's lib folder (`Init`, `Std`, `Lean`, `Lake`).
- `src/Lean/Util/Path.lean:61-64` (`SearchPath.findWithExt`) takes the first
  entry that has a folder or `.olean` file named after the first component of
  the module name. `findOLean` (line 117) uses it and does not check that the
  module file exists. `Path.lean:102` and `:109` put `LEAN_PATH` before the
  built-in toolchain path.

So files in the root build folder cannot shadow Mathlib or another dependency
package. They can shadow the toolchain's own modules: a `lib/lean/Init/` folder
there would replace `Init` for every later Lean process. Rule S1 is the reason
that the split is safe: job 2 restores only the solution's own roots, and a
root cannot be `Init`, `Std`, `Lean`, `Lake` or `Verifier*`. The challenge
imports only Mathlib. Before it restores a file, unpack runs `lake env printenv
LEAN_PATH` in the sandbox (our Lake config only, no submission code) and saves
the result as `lean_path` in the receipt, so each split run records the order.

Shared libraries: `lake env` also sets `LD_LIBRARY_PATH`
(`Workspace.lean:372-373`, `:409-410`, `:431`; `Package.lean:374-375`;
`InstallPath.lean:160-164`). The order is the toolchain's `lib/lean` and `lib`,
then each package's `.lake/build/lib` (the root first), then the initial value.
The root folder comes after the toolchain, but the Linux loader reads
`LD_LIBRARY_PATH` before `/etc/ld.so.cache` and the system folders. So a
library that the toolchain does not ship, for example `libc.so.6`, in the root
`.lake/build/lib` would load in each later process that `lake env` starts. S1
also keeps shared libraries out of those folders: it restores nothing directly
in `lib/` or `lib/lean/`.

Note on the existing single-job path (not changed here): the nanoda pass and
the axiom audit start after the submission build of the same job. So their
processes can load a planted library or a shadowed `Init`. The Lean pass verdict
is not affected: Comparator exports the challenge before the solution build,
and it checks the axioms and replays the kernel in its own process, which
started before the build. The same applies to job 2 when its one Lake call
rebuilds a module.

### Catalan smoke (maintainers only)

A `test_only` artifact makes the site exclude the claim of its issue, so the
smoke must never run on another person's issue. A maintainer opens a test
issue with the form of `smoke.CATALAN_FIXTURE`: problem `catalan`, the fixture
repository URL, commit `a3d48494df743e8dbf2dd5acb70dbe27759069e0`, bound
`1091`, and the label `test` (a label needs triage rights). Then dispatch
**Verify direct submissions** with `smoke_route: issue` and that issue number.
Dispatch refuses an issue without the label, and an issue whose author is not
the user who dispatches the run (`GITHUB_ACTOR`). It does not check the author
association: the job token sees a private organization member as
`CONTRIBUTOR` (issue #68, 2026-10-27). The acknowledgement pass
and the scan skip issues with the label `test`, so only the dispatch runs a test
issue. The run is `test_only` and never imported. It posts no result comment,
no Lean checkpoint comment and no label. Read the artifacts.

The smoke of 2026-10-27 (verifier 6032768): job 1 built in 6178 s with a peak of
9.79 GB and packed 23,792 files (2.94 GB, 0 skipped). In job 2, the Lean kernel
and the axiom audit ended 142 minutes after `prepare`, so 178 minutes of the
320-minute deadline were left for nanoda.

### Subset Sum smoke (removed)

The Subset Sum smoke (`smoke.SS_FIXTURE`, darkhipo's proof of `3/4`, verifier issue #94) passed before that problem
opened. Task ee96ac98 removed it: the repository `darkhipo/subset-sum-mitm` is gone (404 since 2026-12-20) and has
no license, so no copy can replace it. The unit-distance-grid smoke is the short silent smoke on
`profiles/tools.json` now.

### Snaky statement-mismatch runs (maintainers only)

Snaky opened on 2026-11-03 after these runs and the Snaky smoke with a real proof
(issue #113, run 41548037272). They run as a silent smoke (a test issue with the label `test`, then a dispatch), one test
issue per entry of `smoke.SNAKY_MUTATIONS`, on the repository
`https://github.com/bigospeedrun/verifier-smoke-snaky` (our own files; the
proofs are `sorry`). Every run must be refused. Comparator compares the
statement before it checks axioms, so:

- the control (commit `c89f809`, bound `20`: an exact statement copy) must fail
  on the axiom check (`sorryAx`), not on the statement;
- each other entry must end with the Lean reason `statement_mismatch`: the
  bound `19` for the theorem about 20 (`c89f809`), one Snaky cell moved
  (`eca2430`), one symmetry dropped (`73041ba`), the freshness condition removed
  (`299e232`), and Breaker's reply legality for `k < N` (`9ddfaee`).

Comparator refuses a changed theorem type with "Challenge and solution theorem
statement do not match", and a changed definition that the theorem uses with
"Const does not match between challenge and target '<name>'". Both are the
compare step, and both give the reason `statement_mismatch` (a changed
definition also has `mismatch: definition`). The runs of 2026-11-02 were made
before the second message had this reason: their receipts say
`ambiguous_failure`, so read their `lean.log` (Lead, 2026-11-02: those runs are
accepted from the log line).

They post nothing. Read the receipts.

The Snaky smoke itself must pass: a test issue with the form of
`smoke.SNAKY_FIXTURE` (problem `snaky`, repository
`https://github.com/darkhipo/snaky-twenty`, commit
`f6248dc39a05a6c5665240d860d2dbb95db707d9`, bound `20`, label `test`). The run
clones the author's repository (verifier issue #106, Apache-2.0). It posts
nothing. Read the artifacts, and check the log for `autoImplicit` errors (the
profile builds with `autoImplicit = false`).

### Heilbronn triangle runs (maintainers only)

Heilbronn opened on 2026-11-03 after these runs (smoke: issue #123, run
41571110767), all on our own
repository `https://github.com/bigospeedrun/verifier-smoke-heilbronn`, one test
issue per entry, as for Snaky:

- the smoke (`smoke.HB_FIXTURE`, commit `42a4e7a`, bound `0`) must pass: the
  classical saving from `bound_zero` of `challenges/heilbronn-triangle/Validation.lean`.
  The public form refuses `0` (`submissions.ZERO_REFUSED`); only this pinned
  smoke reads it, and its result is `test_only` and never imported;
- the control (`c471bc6`, bound `1/50893237`, an exact statement copy and
  `sorry`) must fail on the axiom check (`sorryAx`);
- each mutation (`smoke.HB_MUTATIONS`) must end with the Lean reason
  `statement_mismatch`: the bound `1/50893238` for the theorem about
  `1/50893237` (`c471bc6`), the area divided by 3 (`c869f25`), the square
  `[0,1] x [0,2]` (`27734ae`), the condition `0 < c` removed (`6c77d88`), and the
  distinctness `q ≠ r` removed (`9a86923`).

They post nothing. Read the receipts.

### Prime gaps runs (maintainers only)

Prime gaps opened on 2026-11-07 after these runs (smoke: issue #172, run
42305726764 at verifier 2d44726), all on our own repository
`https://github.com/bigospeedrun/verifier-smoke-prime-gaps` (darkhipo's
`prime-gaps-246-lean` at `ac0eb01b` under `Submission/`, with only the imports
renamed), one test issue per entry, as for Snaky:

- the smoke (`smoke.PG_FIXTURE`, commit `abc6a6e`, bound `246`) must pass. It
  passed as a split run: build job 34 minutes, Lean 890 s (peak 6.6 GB), nanoda
  1211 s. Its first run (42301733703 at 18158dd) failed to build LeanArchitect,
  which needs Lean's default `autoImplicit = true` (fixed in 2d44726);
- the control (`1b31b82`, bound `246`, an exact statement copy and `sorry`)
  must fail on the axiom check (`sorryAx`);
- each mutation (`smoke.PG_MUTATIONS`) must end with the Lean reason
  `statement_mismatch`: the bound `245` for the theorem about `246` (`1b31b82`),
  `<` for `≤` (`ff005c1`), `∀ᶠ` for `∃ᶠ` (`f707281`), `m + 2` for `m + 1`
  (`ce76e48`), and `Prime` for `Nat.Prime` (`de38d4d`).

They post nothing. Read the receipts.

### Unit-distance final grid runs (maintainers only)

Unit-distance final grid (verifier #244) opened on 2026-12-05 after these runs, all on our own repository
`https://github.com/bigospeedrun/verifier-smoke-unit-distance-grid` (Max Petersen's `mvp593/math` at `084b2f3d`, Apache-2.0 since `b5e7f576`, which changes no Lean file, under
`Submission/`, converted by a script: see its `NOTICE.md`), one test issue per entry, as for Prime gaps:

- the smoke (`smoke.UDG_FIXTURE`, commit `1c08d4a`, bound `32`) must pass. Check its `lean.log`: the `PartialAudit`
  type equation with OpenAI's `no_rectangles` must elaborate, and `Race.bound`, the bridge theorems and the controls
  must use only `propext`, `Classical.choice` and `Quot.sound`. The profile builds the submission root with `autoImplicit = true` (`source_lean_options`): the package of
  the author was built with Lean's default, and the first smoke (run 47431261754 at 049cd2d8, with `false`) failed in
  `Submission/NormalizedGrid.lean` (`Unknown identifier n`, `m`), a profile question and not a proof failure. The trusted statement still builds with the verifier's own options (`autoImplicit = false`): only the `Submission` root gets `true`, and `VerifierChallenge` and `VerifierAudit` get none (`tests/test_unit_distance_grid.py`). The second smoke (run 47434873112 at
  05d20a17) built and passed the axiom audit, but Comparator ended with `statement_mismatch` on
  `GridRefinement.GeneralPosition.curveCurve`: `Statement.lean` had `private noncomputable abbrev mapLocus`, and a private name
  carries its module name (`_private.VerifierChallenge.0...` against `_private.Submission.UnitDistanceStatement.0...`). The
  statement has no `private` now (Max's file with that one word removed), and so has the copy in the fixture (commit `1c08d4a`);
  the tags are `-v2`. A real `statement_mismatch` of the mutation names the theorem `Race.bound`, not a constructor;
- the mutation `smoke.UDG_MUTATIONS` (bound `31` against the proof of `32`, `1c08d4a`) must end with the Lean reason
  `statement_mismatch`.

Results (tags `-v2`): the smoke (issue #250, run 47439959523) passed in one job of 17 min 20 s. `Race.bound` uses only
`propext`, `Classical.choice` and `Quot.sound`; Comparator was accepted by Lean (513 s, peak 2.25 GB) and by nanoda (141 s).
The mutation (issue #251, run 47442513581, 16 min 5 s) ended `not_verified` with `statement_mismatch` on theorem `Race.bound`
(Comparator attempt 460 s, peak 2.25 GB), not on a constructor.

They post nothing. Read the receipts.

### Simple zeta zeros on the critical line runs (maintainers only)

The critical-line-zeros route (verifier #264) opened on 2026-12-10 after these runs passed (Lead, 2026-12-09:
it stayed in `submissions.CLOSED` until then). The author's package is in the `Submission/` layout
with a `NOTICE` since Max Petersen's `mvp593/math@4983217` (issue #264, 2026-12-09). The runs use our own repository
`https://github.com/bigospeedrun/verifier-smoke-critical-line-zeros`: branch `main` at `99c7ec6` is that commit unchanged
(Apache-2.0, his LICENSE and NOTICE) plus `FIXTURE.md`; branch `m2-statement` at `e7f6e80` changes the `Bound`
definition of the statement copy (it ends in `+ 0`). One test issue per entry of `smoke.CLZ_FIXTURE` and
`smoke.CLZ_MUTATIONS`, as for the van der Waerden runs. They post nothing. Read the receipts.

- the statement build: `challenges/other-critical-line-zeros/Statement.lean` and its `Validation.lean` built on
  the profile pins (Lean `v4.33.0-rc2`, Mathlib `51e6992`, `autoImplicit = false`) on 2026-12-09, and
  `challenge_iff_bound_below`, `bound_mono` and `bound_zero` use only `propext`, `Classical.choice` and
  `Quot.sound` (the file prints the axioms of all three). `challenge_iff_bound_below` is the control to
  Anthropic's published statement, so a build failure there is a statement question, not a proof question;
- the smoke (the author's package at the submitted coefficient) must pass, with only the three axioms on
  `Race.bound`, and Comparator accepted by Lean and by nanoda. Note the time and the peak memory of both jobs: the
  profile runs split (below), and the package is large (915 source files, 9,612 Lake jobs, one file of 79,000
  lines). The author's own lakefile
  builds the GRH part with `--tstack=400000`, which no profile key carries (Lead, 2026-12-09: no new command-line
  surface without a real reason). If the smoke fails with a stack overflow, a reviewed, allowlisted and capped key
  comes first; any other failure is a proof or package question;
- the mutation M1 (`20/27`, a larger coefficient, against the proof of `19/27`, `99c7ec6`) must end with the Lean
  reason `statement_mismatch` on theorem `Race.bound`, not on a constructor;
- the mutation M2 (`19/27` on `e7f6e80`, a changed statement) must build the proof and then end with
  `statement_mismatch` on the changed constant `BigOSpeedrun.CriticalLineZeros.Bound`: Comparator compares the
  definitions the trusted statement depends on, so a changed definition is caught there, not on `Race.bound` (as the
  van der Waerden M2, #268). A build failure there is not the reason we look for;
- a coefficient of `0` or one below the floor needs no run: the form refuses it (offline tests).

Smoke v1 (issue #271, run 48297613493, verifier `9aa9cfc`, one job): not verified, `axiom_audit_incomplete`. No
stack overflow. The Lean unit built the 301 source chains one after the other (16,611 s; Lake's 4 workers do not
help there, because each chain target waits for the one before it), and was then OOM-killed in the export and
Comparator step at 17,826 s (sampled peak 15.03 GB with page cache, 13.9 GB without, at the 14 GiB cap). nanoda then
ran on swap and stopped at the 335-minute deadline. M1 and M2 did not run. So the profile runs split
(`"runner": "github-split"`, Lead, 2026-12-09): the build job runs one parallel `lake build Submission` with the
real Lake, and the check job restores the pack, finds it up to date and only exports, compares, audits and replays,
with its own 335-minute deadline. The challenge file and the pins do not change.

Smoke v2 (issue #271, run 48396510876, verifier `ba42993`, split): not verified, `incomplete (out_of_memory)` for
both kernels. Split fixed the build time, not the memory. The build job passed in 7,933 s (2 h 12 min; one parallel
Lake build of the 9,612 jobs, 4 workers, sampled peak 11.7 GB without page cache, no swap), and v4.33.0-rc2 did not
rebuild in the check job (`source chain 0: exit=0` after 4.6 s). The check job's Lean unit was then OOM-killed in
the export and Comparator step at 598 s: 14.8 GB RAM with the 16 GiB swap file full. The receipt's peak is for the
whole unit, and the log does not show whether the export or the replay held it. nanoda was OOM-killed the same way
at 4, 2 and 1 threads (14.9 GB with the swap full, about 580 to 605 s each). So the check needs more than about
31 GB, and this is a memory question, not a proof question. M1 and M2 did not run.

So the profile has `"large_check_swap": true` (Lead, 2026-12-09; only this profile): in a split run, the check
job's `lean` and `nanoda` units get a chain unit's swap file, sized from the free disk of `/mnt` less 10 GiB, from
16 up to 64 GiB (`verifier.chain_swap_bytes`), in place of the 16 GiB file. The build unit keeps no swap, and a
one-job run of the profile keeps the old rule. `prepare` refuses the key off a `github-split` profile, and any
value but `true`. The receipt records the size (`swap_limit_bytes`); a disk with too little room gives the 16 GiB
file again. The risk is time: a unit that works in swap runs slower, against the same 335-minute deadline (the
OOM-kills of smoke v2 came after about 10 minutes). The chain route (segmented replay) would also fit, but
`prepare` accepts it only on Lean v4.34.1.

Smoke v3 (issue #271, run 48437075506, verifier `f8820f1`, split, `large_check_swap`): passed, with only
`propext`, `Classical.choice` and `Quot.sound` on `Race.bound`. The check job's swap file was 64 GiB (`/mnt` had
room after the pack). Lean: `comparator_acceptance` in 3,111 s (52 min), sampled peak 15.0 GB RAM and 17.2 GiB
swap. nanoda: `comparator_acceptance` at 4 threads in 4,830 s (80 min), 14.9 GB RAM and 25.2 GiB swap. The build
job took 3 h 55 min (one attempt at 4 Lake workers, 13,739 s, peak 12.5 GB, no OOM-kill: a slower runner than in
v2, where the same build took 2 h 12 min). The check job took 2 h 19 min (setup and pack download about 13 min,
then Lean and nanoda). The whole run took 6 h 16 min. So a submission run takes about 5 to 6.5 hours, and it holds
the verifier queue for that time. nanoda passes, so the profile needs no nanoda time cap.

M1 (issue #272, run 48487267252) ended `not_verified` (`lean_not_passed`), as designed: the fixture proves 19/27
while its `Race.bound` states 20/27, so the compare marked `Race.bound` `pending_review` with `statement_mismatch`.
Lean ran 931 s and nanoda 868 s, both at the 15.03 GB cap with about 16.8 GiB swap; nanoda reported
`ambiguous_failure`. The whole run took 3 h 11 min (06:25 to 09:36 UTC).

M2 (issue #273, run 48525775703) ended `not_verified` (`lean_not_passed`), as designed: the fixture changes the
`BigOSpeedrun.CriticalLineZeros.Bound` definition, so the compare marked that theorem `pending_review` with
`statement_mismatch` and `mismatch: definition`. Lean ran 906 s at 4 Lake workers (peak 15.03 GB and 16.7 GiB swap)
and nanoda stayed `pending` (`advisory_queued`), so a changed definition costs one kernel run, not two. The build
job took 3 h 57 min and the whole run 4 h 21 min (10:30 to 14:52 UTC).

No nanoda since 2026-12-13 (task 8a7e3fa9, Lead): the profile has `"nanoda": false`, so the check job runs no nanoda
pass and the receipt says `nanoda: incomplete (not_run_profile)`; Lean Verified still holds, as on a chain
(`not_run_chain`). Why: nanoda needed 15 GB RAM and 27 to 35 GB swap at 4, 2 and 1 threads alike (smoke v2 above, run
48396510876), and it grew with each record: #330 26.8 GB, #331 32.2 GB, #348 (run 49024319793, 1,325 source files)
35.4 GB when the check job's deadline cut it after 128 min, behind a Lean check of 200 min that swapped 28.6 GB. So
fewer threads do not help (as they did for DFT), and the pass took time from the Lean check that shares the job.
Without it, #348's check job would take about 205 of its 335 minutes. `prepare` accepts the key only as `false`;
only this profile has it. A larger proof still needs more room for the Lean check (the chain's segmented replay, which
runs only on Lean v4.34.1 today).

Room for the runner since 2026-12-15 (task 8a7e3fa9, Lead option A'): in a split run of a `large_check_swap`
profile, the `lean` and `nanoda` units run with `CPUWeight=20` and `IOWeight=10` (`verifier.host_reserve`). These
units fill their 14 GiB RAM cap and swap for the whole check (#360, run 49554798198: the Lean unit at the cap for
305 min, swap peak 32.2 GiB), and two check jobs of this profile ended with no receipt, the runner lost (#334; #360,
run 49161785215). The weights give the runner agent and the OS their share of CPU and I/O under swap I/O. The RAM cap
stays 14G: a lower cap moves more to swap, and #360's Lean check already used 91% of the job deadline. GRH (#386, run
49754436802) held 13.17 GB without page cache in its Lean unit (94% of the cap): a 12G cap would not fit it, so the
cap stays 14G for grh-measure too (Lead, 2026-12-16). The cause of
the lost runners is not recorded (GitHub reports only "lost communication"; the job logs and receipts are gone), and
memory pressure is one named cause, so the same units also get `OOMScoreAdjust=500`: a host-wide OOM kill takes the
check, not the runner agent. The weights act only when the kernel's CPU and I/O controllers are on for the unit, so
the unit's usage record has `host_reserve_applied`: the `cpu.weight` and `io.weight` files of its cgroup and the
`oom_score_adj` of one of its processes, read while it runs (null when the file does not exist). The weights do not
protect the agent's memory from being swapped out. Other units and other profiles get none of these settings.

The textual check that our statement still carries Anthropic's definition layer, and that the control still states
their published theorem, is in `tests/test_critical_line_zeros.py` (`DirectRouteTests`) and runs in every job,
offline: the upstream file is in this repository as `challenges/critical-line-zeros/Challenge.lean`, pinned to
anthropics/formal-math `16a5ce41` by `provenance.json`.

### Contingency-table sampling runs (maintainers only)

The contingency-tables route (verifier #321) opened on 2026-12-14 after these runs passed (Lead, 2026-12-13: it stayed
in `submissions.CLOSED` until then). The runs use our own repository
`https://github.com/bigospeedrun/verifier-smoke-contingency-tables`. Branch `main` at `5aa1727` is Max Petersen's
`mvp593/math@6f0043b6` repacked in the `Submission/` layout (Apache-2.0, his LICENSE, NOTICE and README, plus
`FIXTURE.md`): his files import `Submission/ContingencyTablesStatement.lean`, our `Statement.lean` byte for byte,
instead of defining its names again, and each changed Lean file says so in its first line. One test issue per entry of
`smoke.CT_FIXTURE` and `smoke.CT_MUTATIONS`. They post nothing. Read the receipts.

- the statement build: `challenges/other-contingency-tables/Statement.lean` and its `Validation.lean` build on the
  profile pins (Lean `v4.34.1`, Mathlib `d13f23b`), and `bound_mono`, `bound_80000_iff` and `not_bound_zero` use only
  `propext`, `Classical.choice` and `Quot.sound` (built on the maintainer's desktop, 2026-12-13). The byte check
  against the two pinned upstream repositories is `challenges/other-contingency-tables/check_copy.py`. The statement
  imports all of `Mathlib` where some upstream files import less; a fingerprint check (2026-12-13, desktop) built the
  pinned upstream closure and our file, and found every definition, inductive type, constructor and recursor of the
  statement (151 constants besides `Bound`) identical to upstream by type and value hash once references to theorems are replaced by
  one placeholder (Lean numbers its auxiliary `_proof_N` theorems differently in one file);
- the smoke (`smoke.CT_FIXTURE`, `5aa1727`, constant `20400`) must pass, with only the three axioms on `Race.bound`,
  and Comparator accepted by Lean and by nanoda. Note the time and the peak memory: the profile runs in one job;
- the control (`20400` on `44a0949`, branch `control-sorry`: `Race.bound` by `sorry` on an exact statement copy) must
  fail the axiom audit on `sorryAx`;
- the mutation M1 (`20400` on `20629e6`, branch `m1-bound18`: `Bound` of the statement copy says `d ^ 18`, a weaker
  claim that the proof still builds) must end with `statement_mismatch` on the changed constant
  `BigOSpeedrun.ContingencyTables.Bound`;
- the mutation M2 (`20400` on `86b014d`, branch `m2-idealU`: the copy says `idealU d := 5 * d ^ 3 + 0`, and the proof
  still builds) must end with `statement_mismatch` on the changed constant `Math115.IdealOracleScales.idealU`. A build
  failure in M1 or M2 is not the reason we look for;
- a constant of `0` needs no run: the form refuses it (`submissions.ZERO_REFUSED`, offline test).

Results (verifier `58471a6`, then `6a7355f` for #352 to #354; the two differ only in `submissions/`; generated challenge
sha256 `81cf74bc` in all four):

- the smoke (issue #351, run 49162478646) passed, with only `propext`, `Classical.choice` and `Quot.sound` on
  `Race.bound`. Lean: `comparator_acceptance` in 1,060 s, sampled peak 4.67 GB, no swap. nanoda:
  `comparator_acceptance` in 286 s, peak 1.38 GB. The whole run took 28 min in one job;
- the control (issue #352, run 49165763753) ended `not_verified` (`axiom_audit_incomplete`), as designed: the audit
  found `sorryAx` on `Race.bound`;
- M1 (issue #353, run 49168980745) ended `not_verified` (`lean_not_passed`), as designed: Lean and nanoda both
  reported `statement_mismatch` on `BigOSpeedrun.ContingencyTables.Bound`, after a complete build and a passing axiom
  audit;
- M2 (issue #354, run 49173304672) ended `not_verified` (`lean_not_passed`), as designed: Lean and nanoda both reported
  `statement_mismatch` on `Math115.IdealOracleScales.idealU`, after a complete build and a passing axiom audit.

The exponent `p` (verifier #371, Lead 2026-12-14): the statement is now `Bound (p : ℕ) (A : ℚ)` with `d ^ p`, and the
form takes `A*d^p` or a bare `A` for `p = 17` (`submissions.ct_bound`). The gate compares `(p, A)`
lexicographically, a smaller `p` first (`qualifies_for_run`); the record of the board names the exponent of its best
claim (`degree`, `other_record`); the range ends at `80000 d^17`. `Validation.lean` adds `bound_mono_exp` (a larger
exponent is a weaker claim) and states `not_bound_zero` for every `p` and `bound_17_80000_iff`; all four controls use
only `propext`, `Classical.choice` and `Quot.sound` (desktop build 2026-12-14). Each fixture branch has one more
commit with the new statement copy and `Race.bound : Bound 17 ((20400 : ℚ) / 1)`: `main` `068d620`, `control-sorry`
`5256dca`, `m2-idealU` `5c204a7`, and `m1-bound18` `f5b3c37`, where the copy's `Bound` says `d ^ (p + 1)` (so `Bound 17`
means `d ^ 18` there). The four runs are the same as above, with the same expected results.

### Union-closed sets runs (maintainers only)

The union-closed route (task 66e56b49, Lead GO 2026-12-19) opened on 2026-12-19 after these runs passed (it stayed in
`submissions.CLOSED` until then). They are
the first runs on `profiles/tools-v4.36.0.json` (Lean v4.36.0, Comparator `e3dcf30`, the last standalone Comparator,
whose repository is archived). The runs use our own repository `https://github.com/bigospeedrun/verifier-smoke-union-closed`.
Branch `main` at `821cf05` holds the ten proof files of hhmm-umr's `union-closed-lean@14fbe629` (Apache-2.0, their
LICENSE; the README credits hhmm-umr) that `BeyondLiu.lean` needs, under `Submission/UnionClosed/` with imports renamed
and one comment line added, our `Statement.lean` byte for byte as `Submission/UnionClosedStatement.lean`, and a bridge
`Submission.lean` from their `union_closed_038272_formal` to `Race.bound` at `1196/3125` (= `38272/100000`). One test
issue per entry of `smoke.UC_FIXTURE` and `smoke.UC_MUTATIONS`. They post nothing. Read the receipts.

- the statement build (desktop, 2026-12-19, Lean `v4.36.0`, Mathlib `fc4f59e`): `Statement.lean`, `Validation.lean` and
  the generated challenge build; `target_zero`, `target_mono`, `not_target_of_half_lt` and `yu_constant` use only
  `propext`, `Classical.choice` and `Quot.sound`. The generated `Race.bound` at `19117/50000`, printed with `pp.all`, is
  formal-conjectures' `union_closed.variants.yu` (its lines typed into a file of ours, Mathlib only) except for three
  lines: the name, `BigOSpeedrun.UnionClosed.IsUnionClosed` for `UnionClosed.IsUnionClosed` (whose values are equal
  except for that name), and `HDiv.hDiv 19117 50000` for `OfScientific.ofScientific 38234 true 5`. A contributor's
  explicit-binder form (the README) prints the same type as the generated target, universe `u_1` included. The bridges
  of all four branches built against a statement-only stub of hhmm-umr's two declarations (no outside proof ran), and
  the `main` bridge's `Race.bound` printed the same type as the generated target at `1196/3125`;
- the smoke (`smoke.UC_FIXTURE`, `821cf05`, `1196/3125`) must pass, with only the three axioms on `Race.bound`, and
  Comparator accepted by Lean and by nanoda. It is also the first full Comparator run on Lean v4.36.0. Note the time and
  the peak memory: the profile runs in one job;
- M1 (`1197/3125` on `821cf05`, above the proof) must end with `statement_mismatch` on `Race.bound`;
- the control (`1196/3125` on `7287a5c`, branch `control-sorry`: `Race.bound` by `sorry` on an exact statement copy)
  must fail the axiom audit on `sorryAx`;
- M2 (`1196/3125` on `5c02846`, branch `m2-isunionclosed`: the copy's `IsUnionClosed` asks `X ∪ Y ∈ A ∧ X ∪ Y ∈ A`, and
  the bridge still builds) must end with `statement_mismatch` on `BigOSpeedrun.UnionClosed.IsUnionClosed`;
- M3 (`1196/3125` on `00abe89`, branch `m3-hypothesis`: `Race.bound` has one more hypothesis, `2 ≤ #A`) must end with
  `statement_mismatch` on `Race.bound`. A build failure in M1, M2 or M3 is not the reason we look for;
- a constant of `0` or above `1/2` needs no run: the form refuses it (offline tests).

Results (verifier `3adedf2`; generated challenge sha256 `ae6c4c8b` at `1196/3125` in the smoke, the control, M2 and M3,
and `a89e270a` at `1197/3125` in M1):

- the smoke (issue #402, run 50506775307) passed, with only `propext`, `Classical.choice` and `Quot.sound` on
  `Race.bound`. Lean: `comparator_acceptance` in 573 s, sampled peak 2.61 GB. nanoda: `comparator_acceptance` in 352 s,
  peak 3.27 GB. The whole run took 24 min in one job;
- M1 (issue #403, run 50509365486) ended `not_verified` (`lean_not_passed`), as designed: Lean reported
  `statement_mismatch` on `Race.bound`, after a complete build and a passing axiom audit;
- the control (issue #404, run 50511482700) ended `not_verified` (`axiom_audit_incomplete`), as designed: the audit
  found `sorryAx` on `Race.bound`;
- M2 (issue #405, run 50512454444) ended `not_verified` (`lean_not_passed`), as designed: Lean reported
  `statement_mismatch` on `BigOSpeedrun.UnionClosed.IsUnionClosed`, after a complete build and a passing axiom audit;
- M3 (issue #406, run 50513908471) ended `not_verified` (`lean_not_passed`), as designed: Lean reported
  `statement_mismatch` on `Race.bound`, after a complete build and a passing axiom audit.

In M1, M2 and M3, nanoda stops on the same changed declaration, but its receipt says `ambiguous_failure`; the
contingency-table mutations (#353, #354) and #379 show the same, so it is not new to this route.

### Van der Waerden runs (maintainers only)

The van der Waerden route (verifier #259) opened on 2026-12-08 after these runs passed. The author's package is in the
`Submission/` layout with a `NOTICE` since Max Petersen's `mvp593/math@3ae1e6e1` (issue #259). The runs use our own
repository `https://github.com/bigospeedrun/verifier-smoke-van-der-waerden`: branch `main` at `e3ee6d1` is that commit
unchanged (Apache-2.0, his LICENSE and NOTICE) plus `FIXTURE.md`; branch `m2-statement` at `27fec59` changes the `Bound`
definition of the statement copy (it ends in `+ 0`). One test issue per entry of `smoke.VDW_FIXTURE` and
`smoke.VDW_MUTATIONS`, as for the matroid prophet runs. They post nothing. Read the receipts.

- the statement build: `challenges/other-van-der-waerden/Statement.lean` and its `Validation.lean` build on the profile
  pins (Lean `v4.34.1`, Mathlib `d13f23b`), and `bound_iff_challenge` and `bound_mono` use only `propext`,
  `Classical.choice` and `Quot.sound` (the file prints the axioms of both; built on the maintainer's desktop, job
  20261208T121343Z, exit 0). `bound_iff_challenge` is the control to OpenAI's published statement, so a build failure
  there is a statement question, not a proof question;
- the smoke (`smoke.VDW_FIXTURE`, `e3ee6d1`, bound `47/400`) must pass, with only the three axioms on `Race.bound`, and
  Comparator accepted by Lean and by nanoda. Note the time and the peak memory: the profile runs in one job;
- the mutation M1 (`3/25`, the next coefficient up, against the proof of `47/400`, `e3ee6d1`) must end with the Lean
  reason `statement_mismatch` on theorem `Race.bound`, not on a constructor;
- the mutation M2 (`47/400` on `27fec59`, a changed statement) must build the proof and then end with
  `statement_mismatch` on the changed constant `BigOSpeedrun.VanDerWaerden.Bound`: Comparator compares the definitions
  the trusted statement depends on, so a changed definition is caught there, not on `Race.bound`;
- a coefficient of `0` needs no run: the form refuses it (`submissions.ZERO_REFUSED`, offline test).

Results (verifier `8acf55de`, fixture `e3ee6d1`): the smoke (issue #266, run 48172588917) passed in one job of 21 min
47 s. `Race.bound` uses only `propext`, `Classical.choice` and `Quot.sound`; Comparator was accepted by Lean (724 s,
peak 2.16 GB of 15 GB) and by nanoda (221 s, peak 1.63 GB). 139 source files, 9,063 Lake jobs. The `lean.log` warning
"declaration uses `sorry`" is the trusted challenge file, not the proof. M1 (issue #267, run 48177087186) ended
`not_verified` with `statement_mismatch` on theorem `Race.bound` ("Challenge and solution theorem statement do not
match"; Lean attempt 684 s, peak 2.18 GB), and its nanoda check ended `ambiguous_failure` after 144 s, as for the
matroid prophet mutation. M2 (issue #268, run 48181455306) built the proof (Lean 536 s, peak 2.13 GB) and ended
`statement_mismatch` on the constant `BigOSpeedrun.VanDerWaerden.Bound` ("Const does not match between challenge and
target"); nanoda `ambiguous_failure` after 109 s.

Note for the first public submission: the package of Max Petersen sets `maxHeartbeats 0` at three places
(`Record/OneNinthOuterChoice.lean` lines 568 and 724, `Record/OneNinthSharpEvents.lean` line 86); the smoke ran with them.

The textual check that our statement still carries OpenAI's definitions, and that the control still states their
published theorem, is in `tests/test_van_der_waerden.py` (`DirectRouteTests`) and runs in every job, offline: the
upstream file is in this repository as `challenges/van-der-waerden/Challenge.lean`, pinned to openai/math
`1581d4cb` by `provenance.json`.

### Matroid prophet runs (maintainers only)

The matroid prophet route (verifier #249) opened on 2026-12-05 after these runs passed, all on our own
repository `https://github.com/bigospeedrun/verifier-smoke-matroid-prophet` (Max Petersen's `mvp593/math` at `01e3b98c`,
Apache-2.0: the 200 modules of the import closure of `Submission.lean`, converted by a script, see its `NOTICE.md`),
one test issue per entry, as for the unit-distance final grid. The profile runs in one job first; the smoke measures it
(about 200 modules, one `decide +kernel` on a 1,264-digit numerator and a 1,274-digit denominator, and OpenAI's
`ExitDual` module with `maxHeartbeats 10000000`). The profile runs in one job: the smoke fits it (see the results below).

- the smoke (`smoke.MP_FIXTURE`, commit `c1e3afa`, bound `N/D` with the improved exact fraction) must pass. Check its
  `lean.log` and `audit.log`: `Race.bound` must use only `propext`, `Classical.choice` and `Quot.sound`. The verifier
  audits the one target theorem; `lean.log` shows `Submission.Controls` built (the author's one-element control
  `not_bound_of_one_lt`, not audited by the verifier). The receipt must show Comparator accepted by Lean and by nanoda.
  Note the time and the peak memory.
- the mutation `smoke.MP_MUTATIONS` (`N + 1` over `D`, reduced, against the proof of `N/D`) must end with the Lean reason
  `statement_mismatch` on theorem `Race.bound`, not on a constructor.

Results (verifier `d46674ad`, fixture `c1e3afa`): the smoke (issue #252, run 47455108141) passed in one job of 24 min 10 s.
`Race.bound` uses only `propext`, `Classical.choice` and `Quot.sound`; Comparator was accepted by Lean (824 s, peak
2.65 GB of 15 GB) and by nanoda (256 s, peak 1.78 GB). The mutation (issue #253, run 47458301339) ended `not_verified` with
`statement_mismatch` on theorem `Race.bound` (Comparator attempt 785 s, peak 2.65 GB), not on a constructor; its nanoda
check ended `ambiguous_failure`, as for the unit-distance final grid.

They post nothing. Read the receipts.

### 3-SAT runs (maintainers only)

3-SAT stayed closed (`submissions.CLOSED`) until these runs passed, all on our own
repository `https://github.com/bigospeedrun/verifier-smoke-3sat` (OpenAI's
`exact_count_and_sat` at openai/math `7ef5c0cc`: 3091 byte copies under `OAI/`,
with our bridge under `Submission/`), one test issue per entry, as for Snaky.
The profile runs on the check chain (`runner` `github-chain`):

- the smoke (`smoke.SAT_FIXTURE`, commit `f76c997`, bound `1/2`) must pass. Its
  run is also the memory measurement of the chain on free runners. On Nil's
  desktop (2026-11-14) one Lean process took up to 9.5 GiB (resident) to
  build the largest OpenAI module (`SqrtLogSpace.HighQuerySetup`); six modules
  took more than 7.5 GiB each. A build with `LEAN_NUM_THREADS=8` was killed at
  its 15 GB memory limit; with 3 it finished;
- the control (`a11e206`, bound `1/2`, the statement over a copy of OpenAI's
  definitions and `sorry`) must fail on the axiom check (`sorryAx`);
- each mutation with `sorry` (`smoke.SAT_MUTATIONS`) must be refused: the
  bound `3/5` for the theorem about `1/2` (`a11e206`), width 2 for 3
  (`e92f108`), `→` for `↔` in the verdict (`2639f4c`), one machine per `ε`
  (`1872c8e`), and `∀` for `∃` in OpenAI's `Clause.eval` (`667994f`). On the
  chain the axiom audit runs before Comparator's compare, so these stop on
  `sorryAx` and do not reach the compare;
- each mutation without `sorry` must end with the Lean reason
  `statement_mismatch`: `SolvedInTime` redefined as `True` (`523fb6e`), and
  `Race.bound` that states `True` (`22c4657`).

They post nothing. Read the receipts.

3-SAT opened on 2026-11-15, on verifier `1c83d79` and `90989c8`: the smoke
passed (#195, run 43624031679: Lean kernel check in 5 segments, standard
axioms); the control and m1-m5 were refused at the axiom audit on `sorryAx`
(#196-#201, runs 43647680751, 43648774339, 43649844999, 43650818185,
43651996260, 43652807015); m6 and m7 were refused at the compare with
`statement_mismatch` (#202, run 43653959573; #203, run 43654809086).

### Known limits

- The Lean checkpoint watcher (`live_publish.watch`, 330 minutes) cannot see the
  Lean checkpoint of a split run, which comes about 6-7 hours after the start.
  So only the final report posts. At its deadline the watcher ends without an
  error (task 66e344fc). It does not wait for an issue on a check chain: a chain
  uploads no Lean checkpoint, so only the final report posts for it too.
- GitHub lists a new artifact before its download answers (1 to 3 seconds, four 404s from
  2026-11-26 to 2026-12-15). The watcher reads it again at the next poll. The final
  publisher of a PR reads it again after 5, 15 and 30 seconds, and then fails.
- A watcher prints a heartbeat every 10 minutes ("watching run R attempt A for the Lean checkpoint of [N]; deadline
  T"), and its step is named "Watch for the Lean checkpoint ..." on an in_progress event (Lead, 2026-12-16: three
  silent watchers of #384, one per in_progress event, read as a hang for ~4 h). GitHub sends an in_progress event at
  the start of the run and again as its jobs start, so several watchers of one run are normal; comment_once keeps one
  comment.
- The queue lease is held for the whole split run: `queue_lease.acquire` has no
  time limit, and the run takes up to about 2 x 350 minutes.
- GitHub can lose the runner of a check job ("The hosted runner lost communication with
  the server"). The job then stops at once: it runs no further step, GitHub keeps no job
  log, and nothing is uploaded at the end. Seen on #334 (run 48870734047), #360 (run
  49161785215) and #383 (run 49728670034). Before the kernels, the check job therefore
  uploads `artifacts/` once as `verifier-receipt-and-logs-<run>-<attempt>-<issue>-pre`.
  The report job takes that bundle when the full one is absent
  (`submissions.receipt_artifact`), posts one comment that says the run ended without a
  receipt, most likely because GitHub lost its runner (the report job sees the missing
  receipt, not the cause), keeps the issue open, and stores no result envelope: there is no
  result. The site reads only `bos-direct-v1` comments, so this comment changes nothing
  there, and a requeue stays possible. The `-pre` bundle is kept 30 days: in a normal run
  the full bundle replaces it within the hour, and after a lost run 30 days is more than a
  contributor needs. The envelope's `receipt_artifact` keeps exactly `id`, `name`, `digest`
  and `archive_url` (`RECEIPT_ARTIFACT_KEYS`): the site compares that dict for equality.
  **Not covered:** the `github-chain` profiles (catalan, 3sat). Their chain jobs upload no
  `-pre` bundle, so a lost runner there still leaves nothing, and the report job still
  fails with no comment. The `github-split` profiles (grh-measure, critical-line-zeros) and
  the single-job issue runs are covered.
  **What the `-pre` bundle can and cannot tell us.** It holds the setup logs, the tool and
  dependency pins, the profile, the request, the source hashes and the build provenance,
  and its receipt still has prepare's status. So it says that the run reached the kernels
  and which inputs it had. It holds **no** measurement of the check itself: no peak memory,
  no swap, no phase timing, because the sampling loop writes those into the receipt while
  the check runs, and that receipt dies with the runner. It therefore does **not** say
  whether the host ran out of memory. That question needs the peak of a run that ends
  normally, or a run with a lower `MemoryMax` to compare against one without.
- **The `-mid` bundle: a partial receipt from a runner lost in the replay** (task
  49290141, Lead 2026-12-16). The three lost runners died long after the statement check
  (#383: 48.5 minutes into the check, where #382's statement mismatch had stopped after
  10.5 minutes), so the `-pre` bundle could not say whether the statement matched.
  Comparator checks in this order: build and export both sides, the statement match
  (`compareAt`), the axiom check, and then the Lean kernel replay, which it starts by
  printing `Running Lean default kernel on solution.` (the replay marker). The check job
  of the issue route therefore runs `verify_lean` in three steps: `verify_lean_start`
  starts the unchanged `verifier.py verify_lean` in the background (GitHub stops a job's
  leftover processes only at the end of the job) and returns when the sampler of the Lean
  unit has seen the marker in `lean.log`, or when `verify_lean` has ended first. At the
  marker the sampler writes `lean-partial.json`, and the job uploads `artifacts/` as
  `verifier-receipt-and-logs-<run>-<attempt>-<issue>-mid` (30 days, as `-pre`; a failed
  upload does not end the job, because `verify_lean` still runs and `finalize` would hash
  a growing `lean.log`; the stronger fix, if a transient ever ends the job between the two
  steps, is a `finalize` that waits for or stops the process in `verify-lean.pid` before
  it hashes).
  `verify_lean_wait` then waits for the exit code of `verify_lean` and ends with it. The
  check, its sampler, its disk guard and its deadline stay in the one `verify_lean`
  process; `launch_github` still starts each unit with `systemd-run --wait`. The report
  job takes the bundles in the order full, `-mid`, `-pre`.
  **Why we patch a trusted tool for this.** Comparator prints the marker with
  `IO.println` and does not flush it. A test on the desktop (our own five-line Lean
  program, Lean v4.35.0 and v4.34.1, stdout to a file and to a pipe) showed 0 bytes in
  the file until the program ended. The replay runs in the same process, so without a
  flush the marker reaches `lean.log` only after the replay. The earlier lines are in
  order in old logs only because a child process starts after each of them.
  `patches/comparator-flush-replay-marker.patch` adds one line after the marker,
  `(← IO.getStdout).flush`, and nothing else: it changes no check and no result, only
  when the line reaches the log. It is pinned by sha256, after the nanoda patch (key
  `comparator_nanoda_patches`), in `profiles/tools-v4.35.0.json` (grh-measure, the
  maintainer-only integer-factoring profile), `profiles/tools-v4.36.0.json` (union-closed; its patched Comparator built
  on Lean v4.36.0 on the desktop, 2026-12-19) and `profiles/tools.json` (every contributor
  board on it; a profile with no `tools_file` also takes `tools.json`, today `dft-e8`,
  `dft233` and `matrix-nine-fourths`). Both pinned Comparators (`e3dcf30`, `d03acab`) have the same `Main.lean`.
  The build we hold for `tools.json` (Lead's wide GO, 2026-12-16): the patched Comparator
  itself, built as setup builds it (lean4export `076e8e5` with both natlit patches, the
  nanoda patch, the flush patch, `lake build lean4export comparator`) on Lean v4.34.1 on
  the desktop: build completed, 21 jobs. v4.34.1 is the toolchain of every board on that
  file, and a test holds that. **A later board on a NEW toolchain needs this build
  repeated before it inherits the patch**: a patched Comparator that does not compile
  stops every run of its tools file at setup. On the tools files without the patch
  (`anthropic-tools.json`, `tools-v4.33.0-rc2.json` for critical-line-zeros,
  `tools-chain.json`) the marker arrives at the end, the start step returns when
  `verify_lean` ends, and the job runs as before, with
  no `-mid` bundle. The in-core comparator cannot take our patch (see Patched
  lean4export, the in-core move).
  **What the partial receipt does and does not prove.** `lean-partial.json` holds the
  unit time of the marker and the peaks UP TO the marker: memory, swap, memory without
  page cache, tasks, and the process phases, which cover the challenge build, both
  exports, the statement match and the axiom check. If the runner dies in the replay, the
  replay peak is still lost. So for a lower `MemoryMax` it tells whether the phases before
  the replay fit, not whether the replay does. The marker in the log says that this run
  passed the statement match and the axiom check, but it is a measurement for us and
  never evidence: the submission's own build writes into the same log and can print the
  same line, and no verdict, comment or site row reads `lean-partial.json`. A runner lost
  before the marker still leaves the `-pre` bundle only: setup and provenance, no
  measurement. Not covered: `pr_verify` (its verify step is not the same code path: it
  continues on error and reports through `pr_submissions`, with no `-pre` bundle) and the
  `github-chain` profiles.
- Nanoda can end incomplete (time or memory limit); that does not prevent Lean
  Verified. Before tasks bf4c5245 and 0319641f, Comparator replayed the proof again in the nanoda pass. In the smoke,
  nanoda passed in 9164 s with a peak of 11.69 GB of the 14 GiB limit, and 25
  minutes of the deadline were left.

GitHub's [runner reference](https://docs.github.com/en/actions/reference/runners/github-hosted-runners)
lists the public standard Linux runner as **4 vCPU, 16 GB RAM and 14 GB SSD**, checked
2026-10-10. These are the documented standard-runner specifications; receipts
record the run's measured usage. A proof can exceed those resources.

Every job pins `runs-on: ubuntu-24.04`, never `ubuntu-latest` (2026-11-14, verifier #195:
`ubuntu-latest` became Ubuntu 26.04 with AppArmor 5, where
`/usr/share/apparmor/extra-profiles/bwrap-userns-restrict` is missing, and setup failed).
`verifier.py setup` checks the image first (`/etc/os-release` must say Ubuntu 24.04) and
the bwrap profile file before it loads it. On another image, setup stops with the reason
"unsupported runner image" before any submission file is built: the run fails closed, and
the issue stays open as a setup failure that a maintainer looks at. A port to 26.04 is a
separate reviewed change.

## Check chain for proofs that need more than one job

A profile with `"runner": "github-chain"` runs as a chain of hosted jobs in one workflow
run (task b1457f08): `build1`..`build4`, `export`, `check1`..`check6` and `final`
(`.github/workflows/submission-check.yml`, `scripts/chain.py`). `3sat` uses it since 2026-11-15 and `catalan` since task 135cf916 (2026-11-21; before, Catalan ran split: 1 of 8 runs from 2026-11-03 to 2026-11-14 ended Lean Verified (#187, run 43148643813: the Lean kernel passed, nanoda was OOM-killed); the other 7 ended with build OOM-kills at 4, 3 and 2 Lake workers or Lean kernel timeouts at 320 min). The Catalan profile has `lake_workers_start` 1 and `chain` 4 build jobs, 6 check jobs, 30 hours and `segment_parts` 5 (since 2026-12-02; before, 4 check jobs, as 3-SAT still has). The walk needs 5 segments, so 2 check jobs are spare. Why: on verifier#235 (run 46760273840) the five segments of 23,745 declarations took 106, 186, 794 and 1,817 s, and the last one was still running after 3.4 times that. A segment that reaches its job deadline stops at a linked point, and the next check job continues from there.
It is for proofs whose build, or whose kernel check, does not fit one 350-minute job
(verifier#182: about 14 h of single-stream build left; the OpenAI 3-SAT proof: 3,091
modules, 23 GB of build output). Every job is a standard free `ubuntu-24.04` runner with
read-only permissions, the 14 GiB unit cap and its own 335-minute deadline from its own
`prepare`. Each job runs its own `prepare` and `setup` (about 5 minutes) before any
submission file is built or loaded, so no tool comes from a job where submission code ran.

- **Build jobs.** `build1` gates like a split run's build job. Each later build job
  restores the pack of the job before it (`unpack`, the pin is that job's `build_sha256`
  output), continues the Lake build from the Lake worker count of the last attempt before it,
  and packs again. Lake keeps each finished module, so a job loses at most the modules
  that were in progress at its deadline. A job starts the next one only when its build
  reached the deadline (or the deadline cut the out-of-memory back-off), it made a new
  pack, and the caps allow it.
  After an oom-kill at one Lake worker, the build continues one time with the swap file of a
  chain unit (`verifier.chain_swap_bytes`), in the same job (task 21644015, Lead 2026-12-26;
  verifier#322, run 48533342374, was oom-killed at one worker after 35 minutes). Lake keeps the
  finished modules, the job deadline stays the same, and the unit has the CPU and I/O weights of
  `verifier.host_reserve`. The receipt marks that attempt with `swap_retry`, with its swap limit
  and sampled swap peak. It is the last build attempt of the chain: when it reaches the
  deadline the chain ends `incomplete` (`build_swap_deadline`), and after another oom-kill
  `incomplete` (`out_of_memory`). When the disk has no room for the swap file, the chain ends
  `out_of_memory` as before.
- **Export job.** It gates again (as a split run's check job). Before any submission build
  file is on the machine (the build folder is the empty one from `prepare`), it runs
  Comparator `--bos-export-challenge` in its own unit: the challenge build (it imports only
  Mathlib) and export, written to a file in the sandbox `/tmp`. The controller moves that
  file to `control/export` (read-only in every later unit) and empties the build folder and
  `/tmp` (Lead, 2026-11-14: a submission must not be able to change the challenge export).
  Then it restores the pack of the build job that says `done` (`chain.py pick`: the build
  jobs that ran are `build1`..`buildK` in order, and only the last one is done) and runs
  `--bos-export-solution`: the solution build (Lake finds it up to date) and export. No
  comparison and no kernel runs in these units. The controller moves the solution file to
  `control/export` and empties `/tmp` before the axiom audit unit starts: the audit imports
  the submission modules, so submission code (an `initialize` block) runs in it, and it must
  not be able to change the export (Integrations F1, 2026-11-14). Then the audit runs as usual.
  The controller compresses both files (`zstd -3`) and
  uploads them; the sha256 of each compressed file is a job output. The tools in every unit
  are read-only (`--ro-bind`); the sandbox can write only the build folder and `/tmp`.
- **Segments.** The export job and each check job run one segment of the kernel check:
  Comparator `--bos-check` (patches/comparator-segmented-check.patch, in
  `profiles/tools-chain.json`) in a new unit with a new empty `/tmp`. No Lake, no build and
  no submission code runs in it. The segment at 0 parses both files and runs Comparator's
  statement and axiom checks (`compareAt`, `checkAxioms`) first, so the bytes that it
  compares are the bytes that every segment replays. The replay is a copy of Lean
  v4.34.1's `Kernel.Environment.replay` (src/Lean/Replay.lean) with an index for each
  `addDecl` call in the fixed walk order. A segment adds the declarations before its start
  with `addDeclWithoutChecking`, sends each later one to `addDeclCore` (the full kernel
  check), and stops between two declarations at its deadline, after at least one check. A
  segment whose start is past the end of the walk fails with no receipt. The
  kernel adds an inductive type or the quotient in full in both cases (src/kernel/environment.cpp,
  `environment::add`). The segment that ends the walk runs the postponed constructor and
  recursor checks and Comparator's quotient post-check. A running hash of the added names
  links the segments. Each segment writes one JSON receipt.
- **Why the result is the same as one replay.** A full replay checks declaration *i*
  against the environment of declarations 0..*i*−1. A chain checks declaration *i* in exactly
  one segment, against declarations 0..*i*−1 added from the same export bytes (one sha256)
  in the same order, and each of those was checked in an earlier segment of the same chain.
  `prepare` refuses a `github-chain` profile on a toolchain that is not in `verifier.CHAIN_TOOLS`
  (Lean v4.34.1 and v4.33.1), with another tools file than the one of that toolchain, or with a tools
  file without `comparator_patches`.
  `setup` tests this before any submission code (`--bos-selftest`): on an export of about 630
  constants of Lean's `Init`, Lean's own `replay` and the segmented replay with one segment
  and with segments of 7, 23 and 97 declarations accept the export as it is and reject three
  tampered copies (a theorem with another theorem's proof, a definition with an ill-typed
  value, a constructor with a wrong field count), at the same declaration. It also tests a
  deadline stop after one declaration and its continuation, and that a segment from past the
  end of the walk is refused.
- **Final job.** It reads each chain job's receipt by the `leg_sha256` that the job wrote
  as an output (only receipts of this run and this verifier commit count), and accepts the kernel check only when the segments, in job order, all
  replay the export with the export job's sha256, each starts where the one before it
  stopped and with its hash, the first one ran the statement checks, and the last one ended
  the walk with the postponed and quotient checks. Any gap, overlap or mismatch gives
  `incomplete` (`chain_coverage`), never `passed`. It writes one receipt with the provenance
  of the chain (`chain.legs`; darkhipo's merged-receipt idea from PR #191) and uploads it
  under the normal receipt name, so the report job does not change. It copies `gate.json`
  of the export job (else of `build1`) only by the sha256 that the job's receipt holds
  (`chain_leg.gate_sha256`). Each chain job's receipt lists the sha256 of every file that the
  job uploads (`artifact_sha256`, written by `chain.py leg`). The final job copies into its
  archive, each only by that pin: the files of the export job (else of the last build job),
  as a normal run's archive has them (the step logs, `build.log`, `audit.log`,
  `challenge.log`, `export.log`, ...); each job's segment log as `check-<job>.log`
  (`segments_detail[].log`); and each job's receipt as `chain-<job>-receipt.json`
  (`chain.legs[].receipt`). `finalize` then lists every file of the archive in
  `artifact_sha256`, so every log that the final receipt names is in the archive with its
  hash, as the site's import requires (#204, run 43669454457: the archive had only
  `gate.json` and `receipt.json`, and the receipt named `audit.log`). An export job whose export and audit passed but that wrote no
  segment record gives `incomplete` (`no_segment_record`), not "Not verified".
- **Caps.** The profile's `chain` object: `max_build_jobs` (1 to 4) and `max_check_jobs` (1 to 6),
  default 1, and `max_hours` (at most 30, from the start of `build1`). No job starts when
  the job before it ends after `max_hours`; this includes the export job. The queue lease has
  no time expiry, so a chain holds the queue for all its time: at most `max_hours` plus one
  job (350 minutes), plus the queue wait of each job and the final and report jobs. A chain
  that reaches a cap ends `incomplete` (`build_chain_cap`, `check_chain_cap`), never rejected.
- **Memory.** The peak of a segment is the high-water mark of the heaviest part of its range. It does
  not grow with the number of declarations the segment checks. On #187 (run 43564338682, 2026-11-14)
  segment 0 checked 93,664 declarations at a peak of 14.0 GB RAM and 0.2 GB swap; the last segment
  checked 17,514 after an unchecked prefix of 93,664 at 8.7 GB. In the measure run 44945639361
  (2026-11-21) check3 checked 22,765 declarations, four times fewer than that segment 0, at the same
  demand (13.78 GB RAM and 0.40 GB swap), and check4 peaked at 8.7 GB again. More parts therefore do
  not lower the peak of the heaviest segment. The profile's `chain.segment_parts` (0 to 7, default 0 =
  none) sets the size of a segment: each segment checks at most ⌈constants / segment_parts⌉
  declarations (Comparator `--bos-check` last argument). It is limited to `max_check_jobs` + 1,
  because the export job and the check jobs are the segments: with 7 parts the export job and six
  check jobs can cover the walk. A segment that comes near its job's deadline stops between two declarations: none starts in the
  last `chain.segment_margin_seconds` (180 to 7200, default 180). A declaration that runs longer than this margin over that
  point ends the chain (`timeout`), so a proof with long declarations needs a longer margin. A segment starts only with 17
  minutes or more besides its margin; else the next job runs it. The units of the export and
  check jobs get a swap file sized from the free disk of `/mnt`, less 10 GiB, from 16 to 64 GiB
  (`verifier.chain_swap_bytes`), and each job records the free disk of `/` and `/mnt` at its end
  (`chain_leg.disk_free_bytes`). Other units keep the 16 GiB file.
  Measured with the final Catalan profile on #187's request (measure run 44945639361, 2026-11-21, old
  receipt code: raw peaks with page cache): 7 h 01 min of the 30 h cap; one build job at 1 Lake worker
  (228 min, 11.0 GB raw, no OOM-kill; build pack 627 MiB), then the export job (22 min, 5.4 GB) and 4
  check jobs; the segments peaked at 2.1, 2.1, 4.4, 13.78 (92% of the cap) and 8.7 GB raw. Only
  check3 warned. Its no-cache peak is not known from that run (`sampled_peak_nocache_bytes`, task 393f7f42).
- **nanoda (a policy change, chain profiles only).** A chain runs no nanoda pass. On #187 it
  needed more than 26 GB. The receipt says `nanoda: incomplete (not_run_chain)`, and the
  verdict rule treats it like its other incomplete reasons (advisory), so a chain admits on
  the Lean kernel check and the axiom audit alone. Every other profile runs nanoda as before.
- **Lean v4.33.1 (task 752c443d, Lead GO 2026-12-27, verifier #444).** `profiles/tools-chain-v4.33.1.json` has the
  pins of `anthropic-tools.json` (Comparator `3927ad3`, lean4export `15f6055`) and
  `patches/comparator-3927ad3-segmented-check.patch`, the port of the segmented check. The code that the port adds is the
  code of the v4.34.1 patch except for one line: the self-test calls v4.33.1's own `replay`, which takes an
  `Environment` (a test in `tests/test_tool_pins.py` holds this). The walk is the same in both releases:
  `src/Lean/Replay.lean` differs only in the namespace, in comments and in the environment type that `replay` takes and
  returns, and `src/Lean/Environment.lean` and `src/kernel/environment.cpp` are byte-identical. The statement and axiom
  checks (`Comparator/Compare.lean`, `Comparator/Axioms.lean`) are the same in both Comparator pins. `3927ad3` has no
  quotient post-check; the segmented check brings its own, so a chain is stricter there than a normal run on this
  Comparator. Its export targets and primitive targets are those of `3927ad3`, as in a normal 3SUM or APSP run. Build
  evidence (desktop, 2026-12-27, `verifier.build_comparator_tools`, leanprover sources and our code only): every step
  passed on Lean v4.33.1, with NatTest, the exporter identity test and the segmented-check self-test.
- **Pinned sources (`profiles/pinned.json`).** No board on Lean v4.33.1 runs on the chain. The file lists reviewed
  sources of the issue route, each by problem, repository and full commit, with the four execution keys that change for
  this source only: `runner`, `tools_file`, `lake_workers_start` and `chain` (`submissions.pinned_execution`). A pin can
  also name `source_subdir`, the folder `submissions/<problem>/<name>`: an issue can then name the fork and head commit of
  a pull request, so both have the same files, and the derivation report reads only that folder. The
  statement, theorem names, toolchain, manifest and range stay those of the board's profile. Any other repository,
  commit or problem, and every pull request, gets its board's profile unchanged. Adding a source is a reviewed change of
  the verifier; the site's trust file needs the same pin before it accepts the receipt. Both pins stay
  as long as the row is on the site. The one entry is the source of pull request #444 (APSP 2.85320838, Joseph Bebel).
  Its numbers: 1 Lake worker, because the build of a chain runs modules in parallel and this proof has modules of 9.5 to
  13.9 GB (the author's measurement; the cap is 15.03 GB). One at a time they fit: the author's build of the same tree under the
  same cap passed, and the one-job run 52212004573 (2026-12-27), which builds one module at a time, peaked at 13.6 GB without
  page cache and did 48% of the source in 5 h 22 min. So 4 build jobs and 30 hours. It has 5 parts,
  so most segments end long before the deadline, and two of the seven segments stay free. But the parts can be very
  unequal (the smoke of this chain had 98% of its replay time in the last of 3 parts), so one segment can reach its deadline.
  Its margin is therefore one hour (`segment_margin_seconds`): the slowest module in that one-job run, which built 196 of the 381
  modules, took 1,094 s, and a declaration is checked once inside its module's build. The
  smokes of this chain ran on verifier `821a83ef` with 3SUM sources; their pins and mutations are only in that commit.
- **Re-runs.** The queue lease belongs to one run attempt (`queue_lease.assert_owner`), and the
  artifact names hold the run attempt. So "Re-run failed jobs" never continues a chain: the
  re-run ends `incomplete`, by design (fail-closed). A failed chain runs again as a whole.

## Trust and credit

OpenAI wrote the exact RAM formalization and all-length DFT reduction at
`openai/math` commit `fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb`.
Our challenge changes seven names with suffix `Y` and changes the decimal
saving. All machine definitions and quantifiers remain unchanged. See `NOTICE`.

The submitted proof builds on Jacob Sussman's checker and framework and the
community circuit credited in PR #2. Authorship of that proof stays with its
authors. Comparator, Lean, nanoda, landrun, bwrap, the OS, and the pinned
Mathlib cache are part of the checking environment. Tool and source hashes
are included for audit. This runner does not perform line-by-line human review.

Logs can contain untrusted submission output. The controller does not stream
that output as Actions workflow commands. The authoritative gate is the exit
status of the pinned Comparator plus its completed acceptance output.

Local controller tests require only Python:

```sh
python3 -m unittest discover -s tests -v
```

Lean compilation runs in GitHub Actions, not on the office host.
