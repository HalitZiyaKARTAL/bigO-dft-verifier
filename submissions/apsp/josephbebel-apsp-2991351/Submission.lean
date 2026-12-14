/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

APSP in time O(n^(14956759739477/5000000000000)) = O(n^2.9913519478954) on the word-RAM of `EndStatement`.

Built on the Lean development of anthropics/formal-math (3sum-apsp, commit
e1a4e6508154ea59f030480661590a9fe3018011, by Anthropic, after the paper of Josh Alman and
Virginia Vassilevska Williams, arXiv:2610.06783), and on the verified APSP submissions it inherits.

Inherited: the proof of Li Xuanji (GitHub: ldct), bigospeedrun/verifier pull request #6, commit
a6e77d9a122e9e3137afbf2e1ac310b2032447f4, which extends that development with deterministic
prime-by-prime filtering, two-digit residue lifting and batched tensor slots
("Prepared with Claude for xuanji (GitHub: ldct)").
Inherited: parameter and numerical refinement by Joshua Wharton, QFEX <joshua@qfex.com>, 2026.
Inherited: the sharper numerical certificate and re-balanced parameters by Hrishik Sai Bojnal
(fringewidth), with Claude, 2026.
Inherited: fractional tensor depth and retuned parameters by usbTypeF, with Claude, 2026.
Inherited: floration/bigOspeedrunning commit 9cc2526b9b29c6444a3c16475954ac11456c09f9 and the
2.9955607132246595 endpoint by emre9690 (absorption retune), whose `Submission/` tree is vendored here.
Inherited: `AsymptoticSpectrumDistance` / `LogEnclosure`, Copyright (c) 2026 Jeroen Zuiddam, Apache-2.0.
All inherited credit lines, license notices and the canonical EndStatement are retained; the merged
files under `Submission/` keep each distinct inherited header once, at the top of the file.

New in this submission: the deterministic full-fold route (exact low/high thin-product encoding,
descendant covering with shared high-query batching, a partially folded modulus with a cyclic
factor, all-incidence certification over a fixed prime schedule, and nested query-private prefix
masks certified by a rational dual-price certificate), its complete machine program and cost proofs
on the challenge RAM, and the proof-term tools LinCert and CSE. The mathematical sources it builds
on (Essayag-Zabokritskiy, Liu, Uznanski, Majdoddin, shreshth-s/thin-matrix-results,
JoshuaQFEX/apsp-bound) are cited in the pull request; no priority is claimed for them.
By Joseph Bebel (GitHub josephbebel), with AI assistance from Claude (Anthropic) and GPT (OpenAI), 2026.
-/
import Submission.EndStatement
import Submission.M155

theorem Race.bound : EndStatement.APSP.SolvedInTime ((14956759739477 : Rat) / 5000000000000) :=
  APSPResearch.Frontier.apsp_target_q3
