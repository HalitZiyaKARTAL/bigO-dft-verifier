# Big O Speedrun verifier

Submit a Lean proof of a bound for Fourier transform, 3SUM, APSP, Subset Sum,
3-SAT, average sensitivity, Catalan's constant, Snaky, the Heilbronn triangle problem,
bounded prime gaps, the unit-distance final grid, the one-sample matroid prophet inequality, the van der Waerden numbers,
simple zeta zeros on the critical line, or contingency-table sampling.
The verifier checks the proof against our fixed statement on GitHub Actions.
A passing submission appears as **Lean Verified** on [bigospeedrun.com](https://bigospeedrun.com).
An open submission without a passing check appears as **Claimed**.

## Submit

Choose either route. Both use the same statement, record gate, and proof checks.

- **Pull request:** add a new folder under
  `submissions/<problem>/<github-login>-<short-name>/` in this repository.
  Include `Submission.lean`, any extra Lean files under `Submission/`, and
  `manifest.json` containing only `{"problem":"3sum","bound":"1999/1000"}`
  with the problem and bound changed to match the proof. Open a PR that adds
  only that folder. Export `Race.bound` and keep source credits in the Lean files.
  A draft PR waits: it is checked after you mark it ready for review.
- **Issue:** keep the proof in a public repository and
  [open a submission issue](https://github.com/bigospeedrun/verifier/issues/new/choose).
  The form takes the problem, repository URL, complete commit SHA, and reduced
  exact rational bound. Put `Submission.lean` at that repository's root and
  extra Lean files under `Submission/`.

See [the problem guide](docs/targets.md) for the exact target and Lean version.

Use `dft`, `3sum`, `apsp`, `subset-sum`, `3sat`, `average-sensitivity`, `catalan`, `snaky`,
`heilbronn-triangle`, `prime-gaps`, `unit-distance-grid`, `matroid-prophet`, `van-der-waerden`, `critical-line-zeros`
`contingency-tables` or `union-closed` for `problem`. Use an exact nonnegative rational for `bound`, with at most 40 digits in
each integer (300 for `heilbronn-triangle`, 1300 for `matroid-prophet` and `van-der-waerden`). For DFT, the bound is the
saving s in O(n (log n)^(1-s)); a larger saving is better. For 3SUM and APSP, it is
the exponent r in O(n^r); smaller is better. For Subset Sum, it is the exponent α in
O(2^(α n)); smaller is better, and only the issue route takes it. For 3-SAT, it is the exponent α in
2^(n / (log₂(n + 2))^(α − ε)) steps of one deterministic machine (times a polynomial in the input bits, for every
ε > 0); a larger α is better, and only the issue route takes it. For average sensitivity (an Other bounds
row), it is the coefficient C in AS(f) ≤ C d √n; smaller is better, and only the
issue route takes it. For Catalan's constant (an Other bounds row), it is an upper
bound μ on the irrationality exponent of G; smaller is better, and only the issue
route takes it. For Snaky (an Other bounds row), it is a whole number n of Maker moves
that win on the infinite board; smaller is better, a fraction is refused, and only the
issue route takes it. For the Heilbronn triangle problem (an Other bounds row), it is the
saving η in Δ(n) ≥ c n^(-2+η); a larger saving is better, 0 is refused (it is the
classical bound), and only the issue route takes it. For bounded prime gaps (an Other
bounds row), it is a whole number B with H₁ ≤ B (infinitely often, two consecutive primes
differ by at most B); smaller is better, a fraction is refused, and only the issue route
takes it. For the unit-distance final grid (an Other bounds row), it is a whole number v of
indexed grid edges: the final algebraic step must hold on an n × m grid with n·m ≤ v; smaller is
better, a fraction is refused, and only the issue route takes it. For the one-sample matroid prophet inequality
(an Other bounds row), it is the fraction c in E[R] ≥ c E[OPT] for OpenAI's one-sample matroid selection challenge;
a larger c is better, 0 is refused, and only the issue route takes it. For the van der Waerden numbers (an Other bounds
row), it is the coefficient c in W_r(k) > k^(c k ⌊log₂ r⌋) for all k ≥ K and all r ≥ 2 with one K; a larger c is better,
0 is refused, and only the issue route takes it. For simple zeta zeros on the critical line (an Other bounds row), it is
the proportion c in liminf N₀ˢ(T) / N(T) ≥ c of the zeros of ζ that are simple and on the critical line; a larger c is
better, and only the issue route takes it. For contingency-table sampling (an Other bounds row), it is the inverse
spectral gap bound A d^p of EcoDataLab's feasible ideal chain, written `A*d^p` (such as `150000*d^5`), or `A` alone
for p = 17; a smaller p is better, then a smaller A, 0 is refused, p is a whole number from 0 to 17, A d^p is at most
80000 d^17, and only the issue route takes it. For Frankl's union-closed sets conjecture (an Other bounds row), it
is the constant c such that every union-closed family other than {∅} has an element in at least c times
its number of sets; a larger c is better, 0 is refused, above 1/2 is refused (the claim is false there), and only the
issue route takes it. The ranges are 0 ≤ s ≤ 1,
0 ≤ r ≤ 2 for 3SUM, 0 ≤ r ≤ 3 for APSP, 0 ≤ α ≤ 1 for Subset Sum, 0 ≤ α ≤ 100 for 3-SAT, 0 ≤ C ≤ 8 for
average sensitivity, 0 ≤ μ ≤ 100000000 for Catalan, 0 ≤ n ≤ 100 for Snaky,
0 < η ≤ 5/6 for Heilbronn, 0 ≤ B ≤ 100000 for prime gaps, 0 ≤ v ≤ 100 for the unit-distance final grid, 0 < c ≤ 1 for the matroid prophet, 0 < c ≤ 1000 for the van der Waerden numbers,
0.672500703679412 ≤ c ≤ 1 for the critical-line zeros (above Anthropic's Lean Verified bound), 0 < A ≤ 80000 for
contingency-table sampling, and 0 < c ≤ 1/2 for the union-closed sets.

A prime gaps or critical-line zeros proof is large, so it runs in two jobs: a build job, then the check job
([split build](docs/execution.md#split-build-for-large-proofs)). A critical-line zeros run takes about 5 to 6.5 hours
(see [the runs](docs/execution.md#simple-zeta-zeros-on-the-critical-line-runs-maintainers-only)). A Catalan proof runs on a chain of
jobs ([check chain](docs/execution.md#check-chain-for-proofs-that-need-more-than-one-job)). This has three
effects. The bot posts only the final result, not an earlier Lean checkpoint
comment. The run holds the verifier queue for its full time, up to about 12 hours.
Nanoda can end incomplete (time or memory limit); that does not prevent Lean
Verified. To convert an existing proof repository, see
[the Catalan section of the problem guide](docs/targets.md#catalans-constant).
A 3-SAT proof runs on the check chain: up to four build jobs, then the kernel check in up to five
segments ([the 3-SAT section of the problem guide](docs/targets.md#3-sat)).

The verifier runs up to nine public submissions and one maintainer test in parallel,
with one queued public run per GitHub account. A run starts only for a bound that beats the best Lean Verified result on the board. An equal bound does not run. A Claimed result does not block a run.
While a board has no Lean Verified result, every bound in its range runs, even one worse than the classic bound:
the best Lean Verified bound is listed as a stepping stone. Only a Lean Verified result may be worse than the classic bound;
a Claimed one there is not listed. A bound that does not qualify gets a bot reply, and the issue or PR closes
(it stays listed as Claimed unless it is worse than the classic bound; a better bound is a new submission).
The bot posts a receipt on the issue or PR. For PRs, a Lean pass causes an
automatic merge. A real Lean or axiom failure, or a real nanoda rejection,
causes an automatic close. A timeout, resource limit, or infrastructure failure
leaves the PR open with a review label and a maintainer mention. A below-record
PR is closed and stays listed as Claimed. Scheduled checks pick up new PR commits.
On an issue, a "Not verified" result gives its reason on the next line. A setup
failure caused by the submission itself (for example, no `Submission.lean` at the
root of the repository) closes the issue: fix it and open a new issue. Other setup
failures can be temporary and stay open for review.

Before merging, the bot checks that the PR adds only its own new submission
folder and that its head is the verified commit. An unsafe diff is closed with a reason.
If the head changed, the bot skips the merge and leaves the PR open for the new check. A check does not transfer another author's credit.

For each submission version, the bot also posts a derivation report: the closest
verified submission of another author by identical Git files, the numbers of
changed, added and removed files, whether only numeric constants changed, and
whether the earlier credit lines are kept. The report quotes no file content.
When at least 80% of the files are identical to a verified submission of another
author and the other files change only numeric constants, the proof still runs,
but a pass does not merge or close the submission and is not listed as Lean
Verified until a maintainer reviews the credit. The bot's hold comment names the
earlier submission and the entry that releases the hold (in the site's
data/review-decisions.json); with that entry, the next scan merges the PR or
closes the issue, and the site lists the result.

## What Lean Verified means

The proof establishes the submitted bound in our fixed computational model.
Comparator checks the statement and definitions against our trusted copy,
checks allowed axioms, and replays the proof with Lean and nanoda. The Lean kernel
and the axiom audit must pass. The bot posts this result immediately. Nanoda
runs afterward as an advisory check and updates the receipt. A nanoda timeout or resource limit does not prevent
Lean Verified; a real nanoda rejection blocks the row for maintainer review.
An ambiguous failure stays pending review. Only `propext`, `Quot.sound`, and `Classical.choice`
are allowed. A normal Lean build alone does not pass this gate.

Lean Verified does not establish novelty, priority, authorship, or practical
speed. A passing check does not by itself mean that the bound is a new record.
The source commit, exact bound, and receipt remain part of the result.

OpenAI wrote the trusted DFT model. Anthropic wrote the trusted 3SUM and APSP
statements, based on the paper by Josh Alman and Virginia Vassilevska Williams.
The [Anthropic statement](challenges/3sum-apsp/EndStatement.lean) is copied
without changes from `anthropics/formal-math` commit
`e1a4e6508154ea59f030480661590a9fe3018011`. Author credits and notices remain
with the source. See [NOTICE](NOTICE).

Proofs run offline on fresh standard GitHub runners, with fixed dependencies,
resource limits, and no access to the token that posts results.
See [issue security and layout](docs/direct-submissions.md),
[PR security and receipt contract](docs/pr-submissions.md),
[execution details](docs/execution.md), and [AGENTS.md](AGENTS.md).

To propose a trusted statement for a problem that has none, see
[the statement contribution guide](docs/new-statements.md).

For research that is not a proof submission (statements, formalization,
audits, tooling and negative results), see [auto-research.md](auto-research.md).
