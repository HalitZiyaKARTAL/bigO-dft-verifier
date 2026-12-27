# Direct submissions: local review, 2026-10-10

## Repository choice and input

Use issues or proof-file PRs in `bigospeedrun/verifier`. One repository owns the
statement, workflow, receipt, and discussion. This document describes the issue
route. See [PR submissions](pr-submissions.md) for the second route and its
version 2 receipt contract. All changes remain local.

The issue form has exactly four fields, in this order: Problem, Repository
URL, Commit SHA, Bound. `scripts/submissions.py` accepts only the exact generated
headings and one-line values. Unknown, duplicate, missing, multiline, or prose
fields fail validation. Bound strings must already be reduced exact rationals.
On dft, a Bound can also be a rate `sqrtloglog:C` (Nil, Ask 97536155, 2026-12-02),
such as `sqrtloglog:168/25`: one program with work O(n sqrt(log n) e^{C sqrt(log log n)}).
C is a positive integer or a reduced fraction p/q. The row has score 1/2 with
relation strict-upper-bound. Its gate key adds C rounded up to 4 decimals (Nil, Ask
4e460e8c): an attained 1/2 ranks first, then the rate rows (a smaller rounded C first),
then an open 1/2 with no C. An equal rounded C is a tie. The record snapshot gives
`rate_constant`, the rounded C of its leaders, when they have one.
On dft, a Bound can also be a k bound (Nil, ask 3a41d3fe, 2026-12-16; the form is agreed
with the site): `loglogpow:K` states one program with work O(n sqrt(log n) (log log n)^K)
(attained K), and `loglogpow:K+` states one program with work O(n sqrt(log n) (log log n)^(K+e))
for every e > 0 (endpoint K, such as `loglogpow:5/2+`). K is a positive integer or a reduced
fraction p/q, with the digit limit of dft; K = 0 only as `loglogpow:0+`. The row has score 1/2
with relation strict-upper-bound. The Lean target is the rate target's shape with
`Real.log (Real.log (n : ℝ)) ^ ((p : ℝ) / q)`, and for the endpoint `∀ e : ℝ, 0 < e →` after
the program and `+ e` in the exponent. The gate key uses the EXACT K (Nil, ask 811868e2,
2026-12-16; 4 decimals are for display only): a k row ranks above every rate row, a smaller K
first, and at an equal K the attained row before the endpoint row. An equal K and relation is a
tie. The record snapshot gives `k_exponent` (exact) and `k_relation` of its leaders.
The parser always selects `Race.bound`; users cannot select a toolchain,
challenge, theorem, dependency, author credit, or verification policy.

The normalized object has `schema_version: 1`, `problem` (`dft|3sum|apsp`),
`repo_url`, `commit`, `bound`, and `authors: []`. No author credit is inferred
from the authenticated issue submitter. Source credit needs separate evidence.
The historical `dft233` entry point is only a local receipt-test/manual profile.

## Record and account gates

The selector reads `data/{problem}.json` from `bigospeedrun/site`, at a resolved
immutable main-branch commit. It checks the same problem/model and exact score
order. It excludes the candidate issue itself, classical-baseline, and rows with
`record_metadata[id].reproduction_of`. Of the other rows it keeps only the Lean
Verified ones: metadata `site_tier: verified`, `rerun_status.state: passed`, and a
nonempty `receipt_path` (Nil ruling 2026-10-20). A Claimed or Human Verified row,
even a better one, never blocks a proof run. With no Lean Verified row, every
bound in the profile range runs: the gate is the end of the range (the profile
maximum; 0 on dft), with leader `profile-range` (Nil ruling 2026-11-02, issue #94:
the best Lean Verified bound is listed even when it is worse than the classical
baseline, as a stepping stone). Only a Lean Verified row may be worse than the
classical baseline: a Claimed row there is not listed (Lead, 2026-11-02). An Other
bounds row works the same way.
The receipt records the board commit, data hash, leader IDs, verified-tie evidence, score, relation, and
observation time.

A bound that beats the best Lean Verified row gets a proof job. A tie
with a Lean Verified leader is skipped. While no Lean Verified row exists, every bound in the range runs, its end included. The snapshot records all `leader_ids`
and `any_lean_verified_at_bound`. A passing equal-bound proof creates its own
row; it never changes credit or evidence on another author’s row. An attained saving at the same
value as a strict frontier compares according to the site's score relation.
A lower-ranked bound or an already verified tie receives a bot reply and remains Claimed
(not listed when it is worse than the classical baseline). The verifier
checks the board and unchanged issue body again immediately before compilation.
If either changed, no Lean run starts and the result remains Claimed.

Issue batches select at most nine public requests and one per authenticated login.
Both routes share a trusted Git-ref lease that admits one batch at a time.
The manual verifier uses the same lease. When it cannot get the lease, the
dispatched run fails with "not admitted: lease held by run X"; dispatch it again
when that run is completed. Thus at most ten proof/report branches
run together on standard runners. Additional submissions remain Claimed for a
later scan. The scan has entry, API and time budgets, persists its page cursor,
and writes selections incrementally. See the PR design for lease and scan details.

The schedule rescans open issues. The trusted state ref reserves each issue
number with its normalized submission hash and raw issue body hash before
dispatch. A direct bounded file lookup prevents repeat proof jobs, regardless
of comment count. Comment markers are display data, not deduplication authority.
Reservations remain after proof or infrastructure failure; review handles an
interrupted admission without an automatic retry loop.

### Requeue after a failure on our side

When a check ended in `timeout`, `setup_failed` or `chain_stopped`, or with no final receipt, because of our own profile, runner or tooling (verifier#208: one job ran out
of time, fixed by the split build), a maintainer starts the workflow `Verify direct submissions` by hand on the default branch with
`requeue_issue` (the issue number) and `requeue_reason` (1 to 200 printable ASCII characters). That run does nothing else: it takes the
lease (it is refused while a proof run holds it) and removes the one admission record of that version of the issue, so that the next scan
admits it again. It is refused, with nothing changed, unless all of these hold:

- the public site trust file (`data/direct-trust.json` of the site repository) lists the controller blobs of this verifier commit, so the
  importer accepts the receipt of the rerun (push the site trust commit first);
- the issue is open, has the submission form, is not a maintainer test issue, and its current version has an admission record (an edited
  form is a new version and needs no requeue; a PR has its own key with the head sha);
- the receipt of the run that the record names ended without a verdict on the proof, by the one rule that the site importer uses for its
  decisions `timeout`, `chain` and `setup` (`verdicts.no_verdict`: a total or Lean time limit, a check chain cap or verifier fault, or a setup
  failure that is not the submission's own fault). A pass, a rejection, a forbidden axiom, an out-of-memory stop and an axiom audit that did not
  complete are verdicts or other results and are never requeued. One more case, for the requeue only (verifier#226): the Lean kernel and the
  axiom audit passed and the advisory nanoda check ended in a stack overflow (`verdicts.nanoda_stack_candidate`, then Rust's overflow abort in
  the last nanoda attempt of the run's `nanoda.log`) on a stack smaller than the largest; the rerun starts nanoda with a larger stack
  (decision `nanoda_stack`). Or, for the requeue only (verifier#334): the run attempt is completed and has no final receipt artifact at
  all, because its runner was lost or it was cancelled before the final upload; it gave no result, so it counts as unrun (decision
  `no_final_receipt`). An expired final receipt is refused: its result is unknown. And that run used another verifier commit than this one
  (our code changed since);
- the issue was not requeued before at this verifier commit: the lease tree keeps `requeued/<issue>-<commit>.json` with the issue, the old run
  and its decision, both verifier commits, the reason, the account and the run.

Run order: first the site trust commit of the new verifier commit (the run refuses otherwise), then the dispatch. The scan still never retries by itself. The change is one commit of the lease ref (`force: false`), with a read-back in the run.

## Security boundary

Every job runs trusted default-branch code at the event SHA. No job checks out
a PR branch. User values enter no shell script or executable path.

The select job has contents write permission for the state-only admission lease
and issue write permission for gate replies. It parses data only and executes no submitted code. The proof job has
only contents/issue read permission. Its preflight token is scoped to the
trusted data-reading step. The source fetch pins the complete public commit;
trusted setup builds reviewed tools and fixed dependencies.

Proof elaboration, export, kernels, and axiom audit run offline inside the
existing bubblewrap plus landrun sandbox. That environment cannot read the
GitHub token, host process tree, controller checkout, or receipt, and cannot
write trusted source or dependency files. Submitted Lake files and hooks do
not run. Existing timeout, memory, CPU, and disk limits remain in force.

The report job runs on a fresh VM with issue write permission. It reads only
request/receipt artifacts from the same run and issue branch. It executes no
submitted code. It validates the source request, generated target hash, theorem
names, Lean result, reported axiom sets, and run/commit binding. It stores the
result, and then posts the receipt link. Review outcomes tag the maintainer.
No repository secrets are referenced. Checkout retains no credentials, and
actions use full commit SHA pins.

GitHub's [secure use guidance](https://docs.github.com/en/actions/reference/security/secure-use)
describes least privilege, script injection, and privileged workflow risks.

## Lean Verified policy

Lead policy, 2026-10-10: Comparator must accept the exact trusted target with
the Lean kernel. The axiom audit must pass and report every target, using only
`propext`, `Classical.choice`, and `Quot.sound`. A claimed audit status alone is
insufficient. The gate does not require workflow success or nanoda success.

Nanoda runs after the first Lean-and-axiom receipt is published. An explicit
`verification_stage: lean` checkpoint with `pending/advisory_queued` qualifies
while that advisory check is pending. See the PR design for early artifacts. Its receipt outcome
has an explicit `status` and `reason`. A pass is `passed/comparator_acceptance`.
A timeout, OOM, disk limit, or total deadline is `incomplete` with the specific
reason. Resource classification uses the host service manager or controller;
proof log text cannot fabricate an OOM or timeout. These resource outcomes do
not prevent admission after the Lean and axiom checks pass.

A confirmed nanoda type-check rejection is `rejected` and blocks the row.
Other nonzero exits, generic rejection messages, crashes, and missing acceptance
output remain `pending_review/ambiguous_failure` (or `missing_acceptance`).
They cannot be treated as incomplete passes. Both blocked and ambiguous outcomes
require maintainer review. The comment tags `@nmamano`; the full receipt keeps
the Lean result, nanoda result, exit code, host service result, and logs.

## Import contract

Result artifact name: `direct-submission-RUN_ID-RUN_ATTEMPT-ISSUE_NUMBER`.
It contains `direct-submission.json`, schema version 1:

- `submission`: normalized fields described above.
- `submission_sha256`: SHA-256 of the normalized object's UTF-8 JSON, keys sorted,
  separators `,` and `:`, ASCII escapes enabled, no whitespace or trailing newline.
  This is Python `json.dumps(value, sort_keys=True, separators=(',', ':'), ensure_ascii=True)`.
- `issue_body_sha256`: SHA-256 of the exact UTF-8 body returned by GitHub, before
  newline normalization. `issue_submitter_login` comes from GitHub issue metadata.
- `issue_number`, `issue_url`, `issue_created_at`, `issue_updated_at`.
- `problem_id`: `exact-dft/uniform-exact-arithmetic`, `3sum/word-ram`, or `apsp/word-ram`.
  `score_relation` is always `attained`; strict-frontier submissions are unsupported.
- `model_revision` and `model_sha256`: upstream definition pin and fixed statement hash.
  `challenge` also gives file, upstream commit, base hash, and exact generated hash.
- `theorem_names`, UTC `checked_at`, and `source_published_at` (null unless separately
  established; neither issue creation nor check time is a publication date).
- `run_id`, `run_attempt`, `run_url`, `verifier_commit`, `receipt_url`.
- `receipt_artifact`: GitHub artifact ID, name, digest, and URL; `receipt_sha256`
  hashes the downloaded receipt bytes. Log hashes remain in `receipt.artifact_sha256`.
- `status` and `verification_status`: `passed`, `not_verified`, `blocked`, or
  `pending_review`, with `reason`. Test envelopes instead use `status: fixture_only`.
- `test_only` and `importable` are explicit booleans. Production requests require
  `test_only: false`; fixtures set `test_only: true` and `importable: false`.
- `workflow_conclusion` is null in the producer envelope. The importer gets the
  final workflow conclusion from GitHub API metadata and keeps it separate.
- `receipt`: full verifier receipt, with separate kernel outcomes, axiom sets,
  theorem results, source/tool hashes, resource measurements, and finish time.
  Its own `status` uses the same rule as the verdict (`admission()` in
  `scripts/verdicts.py`), with `status_reason`; only `setup_failed` and a `timeout`
  that the rule does not pass stay as they are. `check_summary` gives the outcome of
  each check (Lean kernel, axiom audit, nanoda) with its reason, for example
  `nanoda: incomplete (out_of_memory)` (verifier#194).
  `resource_report` gives, for each build attempt, kernel, chain segment, audit and export that has
  the numbers, `memory_peak_ratio` (the sampled `memory.peak` over the unit's memory cap, 14 GiB; it counts
  page cache, so a build job sits near 1 on every run), `memory_nocache_ratio` (the sampled peak of anonymous
  and shared memory plus the kernel memory that cannot be dropped, from `memory.stat`; the unit's
  `sampled_peak_nocache_bytes`), `swap_peak_ratio` and `wall_ratio` (over the job deadline), and lists in
  `warnings` each ratio of 0.8 or more (`warn_ratio`, `warning` true). The memory warning reads
  `memory_nocache_ratio` and says "without page cache"; a unit that has no no-cache peak (a receipt from before
  task 393f7f42) warns on the raw peak and says "peak with page cache". A unit that the kernel killed
  for memory (`systemd_result` `oom-kill`) always has the warning "out-of-memory kill", whatever its ratios, because the
  no-cache peak is a 1-second sample and can miss the last climb. The peaks are samples. The job summary
  repeats the warnings (tasks c46608b8, 393f7f42).
  The Lean unit (`kernels.lean` and each of its `attempts`) also has `process_phases`: for each process name in the
  unit (at most 16; for example `lean4export` for the export and `comparator` for the kernel replay), the first and
  the last 1-second sample that saw it (`first_seconds`, `last_seconds`, from the unit start), the unit's
  `memory.peak` and swap peak so far at those two samples, and the number of processes. The peak so far when
  `lean4export` was last seen is the peak of the build and the export; a higher final peak comes from the replay.
  The sampler reads process names, not the log, because a printed line can wait in a buffer (task 8a7e3fa9).
  A submission can name its own processes, so `process_phases` is a measurement for the maintainers, never
  evidence: no verdict and no site import reads it.
- `record_gate`: the snapshot of the best Lean Verified row (or the end of the profile range) used for the admission-to-run check.

The importer independently binds repository, approved verifier revision, workflow
`.github/workflows/submissions.yml` and its reusable `submission-check.yml`, run,
attempt, issue, source SHA, model, score, current body hash, and artifact identity.
Issue-provided links and bot comments are not trust anchors. Imports are idempotent
by issue/request and pinned result. Open unmatched claims stay Claimed. Fixtures
must never enter production records. Accepted receipt evidence must be retained
because GitHub artifacts expire after 90 days.

## Layout and local validation

The README and AGENTS.md explain submission. `docs/targets.md` gives exact targets.
`.github/ISSUE_TEMPLATE/lean-submission.yml` supplies the four-field form.
`submissions.yml` selects the matrix and runs one report job per issue after every
check leg; `submission-check.yml` runs the proof jobs. (The report job was inside
`submission-check.yml` until run 42648121034, where GitHub never created it for
#190 in a two-issue matrix.) `scripts/submissions.py` parses, queues, generates targets, and
publishes; `scripts/verdicts.py` contains the independent evidence policy.
The existing controller and sandbox entry support each profile's Lean version.

`challenges/3sum-apsp/EndStatement.lean` matches the official Anthropic pin byte
for byte. SHA-256: `4291e3f05781cea42f9d672ff73ceac1f6d1a0c3021038e94372fa8f7e1ad987`.
Both upstream notices remain beside the statement. `profiles/direct.json` binds
the three models; the Anthropic manifest/tool files pin the Lean 4.33 environment.

The test-only legacy DFT fixture pins `837dc3130adc79f7b7ab4ddd56c15576bbd766b0`
and saving `47171/62500000`. Its unchanged real receipt comes from
[run 38050668997](https://github.com/bigospeedrun/verifier/actions/runs/38050668997),
artifact 11672731981, verifier `6551945e441b57c1b14f9ad8942ee5db1e05eb96`.
The replay checks the original request and challenge before adding fixture-only
metadata. It cannot start a production run, and its tied bound fails the record
gate when the matching leader is already Lean Verified. `generic-envelope.json` is a synthetic contract fixture, not a proof check.

On 2026-10-10, source fetch/staging for the historical pin passed: 396 sources,
82 chains, expected challenge hash, no Lean execution. Python tests cover input
injection, exact targets, bound/account/concurrency caps, raw/canonical binding,
axiom sets, resource evidence, nanoda policy, stale issues, and fixture rejection.
Workflow lint passes. No new GitHub workflow or generic profile has run. Hosted
end-to-end validation still requires publication approval. Nothing was pushed,
no public issue was opened, and no Lean ran on the office box.

## Routes for Other bounds boards

A route lets the verifier check Lean proofs for one board. Each route needs a trusted
statement in `challenges/`, a profile, and a smoke test.

1. **Ask first.** To ask for a route, open an issue. Do not open a statement pull request
   until a maintainer asks for one. We close statement pull requests that nobody asked for.
2. **Maintainers decide.** Maintainers decide which boards get a route, and in which order.
   We review one route at a time. We may open our own route first, for example to rerun a
   Lean proof that a row already has.
3. **We open a route when** all of these are true:
   - The board has no review repository. On a board with a review repository (for example
     GTimG/QuasiRiemannTracker), that repository gives the evidence levels.
   - A faithful statement exists: preferably a pinned upstream statement, byte for byte,
     with no hypothesis that a submission adds (see #140).
   - The statement is not vacuous, and a bound that is too strong cannot be proved.
   - The pins are those of an existing profile, or a maintainer approves new pins.
   - A proof fits the limits of the GitHub Actions runner.
   - A Lean Verified row adds information to the board.
4. **The verifier owns `challenges/`.** Maintainers write or adopt each trusted statement
   and merge it. A statement does not give credit or priority to the person who proposed it.
5. **Credit follows the public record.** A proof that reuses another author's construction
   or Lean proof names that author first on the row. The person who files it is credited
   for the Lean package (as in #142). A rerun at the same value as an existing row is
   listed with the authors of that row.
