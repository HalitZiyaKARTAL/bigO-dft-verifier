"""The GRH measuring run (Lead, 2026-12-14, verifier #327). It is not a race and it opens no route: the key
'grh-measure' is in submissions.CLOSED, it has no board, no model id and no record gate, and only the pinned
maintainer smoke (test_only, silent) can run it. It exists to measure what the Generalized Riemann Hypothesis
proof costs in our own jobs, because a deterministic-factoring submission imports that proof.

The statement file starts with a byte copy of the WHOLE src/Statements.lean of leanprover-community/riemann-hypothesis
at 2d39be8e (Apache-2.0), then states `LFunction_eq_zero_re` with sorry, as that repository's own Challenge.lean does
for Comparator. A copy of the one definition alone was refused (smokes #373, #382): Lean shares auxiliary proof
constants with the definitions before it in the same module (task 49290141)."""
import hashlib
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'scripts'))
import submissions as s
import verifier as v

KEY = 'grh-measure'
COMMIT = '2d39be8e0f21c2e58b067f6e70e6d21dc63a4c99'
PROFILE = json.loads((v.ROOT / 'profiles/direct.json').read_text())[KEY]
CHALLENGE = v.ROOT / 'challenges/grh-measure/Statement.lean'
# src/Statements.lean of the GRH repository at that commit: its sha256 and size (fetched 2026-12-15 from
# raw.githubusercontent.com/leanprover-community/riemann-hypothesis/2d39be8e.../src/Statements.lean).
UPSTREAM_STATEMENTS_SHA256 = '79ef7ca776e42abe1f46caee13ea09bd19f1e2d0b1620d8d5d200258f33b47bf'
UPSTREAM_STATEMENTS_BYTES = 783
UPSTREAM_DEFS = ['def RiemannZetaZerosOnLine : Prop :=', 'def DirichletLNonvanishingRightOfHalf : Prop :=',
                 'def DirichletLZerosOnLine : Prop :=', 'def PrimitiveDirichletLZerosOnLine : Prop :=']
UPSTREAM_DEF = ('def DirichletLZerosOnLine : Prop :=\n'
                '  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),\n'
                '    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2\n')
# src/Main.lean of that commit states the theorem; its Challenge.lean states it with sorry, as we do.
UPSTREAM_THEOREM = 'theorem LFunction_eq_zero_re : DirichletLZerosOnLine := by\n  sorry\n'


class StatementTests(unittest.TestCase):
    def test_the_file_is_the_whole_upstream_statement_file_then_the_stub(self):
        data = CHALLENGE.read_bytes()
        # The statement part is byte-equal to the pinned upstream file: every definition before the target, in the
        # same order, so Lean shares the same auxiliary proof constants as upstream (task 49290141).
        head = data[:UPSTREAM_STATEMENTS_BYTES]
        # Byte-equal to the WHOLE upstream file, its header (imports and any namespace, open or variable lines)
        # included: an auxiliary proof name can depend on every declaration before it (Reviewer, 2026-12-15).
        self.assertEqual(hashlib.sha256(head).hexdigest(), UPSTREAM_STATEMENTS_SHA256)
        self.assertEqual(len(data) > UPSTREAM_STATEMENTS_BYTES, True)
        text = data.decode()
        self.assertTrue(text.startswith('import Mathlib\n'))
        self.assertIn(UPSTREAM_DEF, head.decode())
        self.assertTrue(text.endswith(UPSTREAM_THEOREM))
        # After the copy: one comment block and the stub only. Nothing else is declared, claimed or proved here.
        tail = text[len(head.decode()):]
        self.assertEqual(tail.count('-/'), 1)
        self.assertEqual(tail.split('-/')[1].strip(), UPSTREAM_THEOREM.strip())
        lines = text.splitlines()
        self.assertEqual([l for l in lines if l.startswith('theorem ')], [UPSTREAM_THEOREM.splitlines()[0]])
        self.assertEqual([l for l in lines if l.startswith('def ')], UPSTREAM_DEFS)
        self.assertNotIn('axiom', text)

    def test_the_profile_pins_the_file_by_hash(self):
        self.assertEqual(PROFILE['challenge_sha256'], hashlib.sha256(CHALLENGE.read_bytes()).hexdigest())
        self.assertEqual(PROFILE['challenge_file'], 'challenges/grh-measure/Statement.lean')
        self.assertEqual(PROFILE['theorem_names'], ['LFunction_eq_zero_re'])

    def test_the_run_substitutes_no_bound_into_the_statement(self):
        # Every race target is generated from the submitted bound; this one has no bound to substitute, so the
        # file travels unchanged. A changed file would be a different statement than the one reviewed here.
        submission = {'schema_version': 1, 'problem': KEY, 'bound': '1', 'repo_url': PROFILE_REPO,
                      'commit': COMMIT, 'authors': ['nmamano']}
        self.assertEqual(s.challenge_source(submission), CHALLENGE.read_text())


PROFILE_REPO = 'https://github.com/leanprover-community/riemann-hypothesis'


class ProfileTests(unittest.TestCase):
    def test_the_pins_are_the_ones_we_already_have(self):
        self.assertEqual(PROFILE['lean_toolchain'], 'leanprover/lean4:v4.35.0')
        # Task 49290141 slice 1: GRH is the first board on the in-core check (its tools file is tools-v4.35.0.json's
        # lean4export pin and patches, without Comparator; test_incore.py).
        self.assertEqual(PROFILE['tools_file'], 'profiles/tools-incore-v4.35.0.json')
        # The GRH repository's own lake-manifest.json at 2d39be8e is equal, package for package, to this file, so
        # the run needs no new pin. Checked against the clone on 2026-12-14 (Mathlib 56a00585).
        self.assertEqual(PROFILE['manifest_file'], 'profiles/factoring-lake-manifest.json')
        manifest = json.loads((v.ROOT / PROFILE['manifest_file']).read_text())
        mathlib = next(p for p in manifest['packages'] if p['name'] == 'mathlib')
        self.assertEqual(mathlib['rev'], '56a005855ea17e0b0958f73ec801ae140b0a1679')
        self.assertEqual(PROFILE['upstream_commit'], COMMIT)

    def test_the_sources_are_the_repositorys_own_src_folder(self):
        # Every top-level name under src/ of that commit: src/Main.lean, src/Statements.lean and the folders
        # src/Lib and src/New. A name that is not a source root is not staged, and the build would then miss the
        # proof: src/Main.lean imports New.Main.
        self.assertEqual((PROFILE['source_subdir'], PROFILE['source_roots'], PROFILE['solution_module']),
                         ('src', ['Lib', 'Main', 'New', 'Statements'], 'Main'))
        # A direct profile carries no permitted_axioms: the audit uses our own three for every one of them.
        self.assertNotIn('permitted_axioms', PROFILE)
        self.assertEqual(v.AXIOMS, ['propext', 'Quot.sound', 'Classical.choice'])

    def test_the_lean_options_are_the_packages_own_and_land_on_its_library_only(self):
        # The values of the GRH lakefile.toml at 2d39be8e, equal to it, not merely under our cap.
        self.assertEqual(PROFILE['source_lean_options'], {'autoImplicit': False, 'relaxedAutoImplicit': False,
                                                          'maxSynthPendingDepth': 3, 'pp.unicode.fun': True,
                                                          'maxHeartbeats': 4_000_000})
        low, high = v.LEAN_OPTION_BOUNDS['maxHeartbeats']
        self.assertTrue(low <= PROFILE['source_lean_options']['maxHeartbeats'] <= high)
        text = v.lakefile(PROFILE['source_roots'] + ['VerifierChallenge', 'VerifierAudit'], PROFILE['manifest_file'], False,
                          v.source_root_options(PROFILE))
        # The challenge and audit libraries get the same options (task 49290141, 2026-12-15), so option-dependent
        # elaboration stays equal to upstream. They were not the cause of the #373 mismatch (see StatementTests).
        self.assertEqual(PROFILE['challenge_lean_options'], PROFILE['source_lean_options'])
        for root in PROFILE['source_roots'] + ['VerifierChallenge', 'VerifierAudit']:
            self.assertIn('[[lean_lib]]\nname = "%s"\n[lean_lib.leanOptions]\n' % root, text)
        self.assertEqual(text.count('maxHeartbeats = 4000000\n'), len(PROFILE['source_roots']) + 2)
        self.assertEqual(text.count('maxSynthPendingDepth = 3\n'), len(PROFILE['source_roots']) + 2)
        # That lakefile also sets moreLeanArgs ["--tstack=400000"]; we carry no --tstack (Lead, 2026-12-09), so a
        # stack overflow in this run is reported, never worked around.
        self.assertNotIn('tstack', text)
        self.assertNotIn('moreLeanArgs', text)

    def test_the_run_shape_is_split_with_the_large_swap_and_no_nanoda(self):
        self.assertEqual(PROFILE['runner'], 'github-split')
        self.assertIs(PROFILE['large_check_swap'], True)
        self.assertIs(PROFILE['nanoda'], False)
        v.check_large_check_swap(PROFILE)
        v.check_nanoda_profile(PROFILE)
        self.assertEqual(s.runner({'problem': KEY}), 'github-split')
        # The check chain is not an option here: it runs only on the releases of CHAIN_TOOLS (Comparator/Segment.lean is
        # a copy of Replay.lean of that release), and this package is v4.35.0.
        self.assertEqual(set(v.CHAIN_TOOLS), {'leanprover/lean4:v4.34.1', 'leanprover/lean4:v4.33.1'})
        self.assertNotIn(PROFILE['lean_toolchain'], v.CHAIN_TOOLS)


class ClosedTests(unittest.TestCase):
    def test_the_key_is_closed_to_the_form_issues_and_pull_requests(self):
        self.assertIn(KEY, s.CLOSED)
        with self.assertRaises(ValueError) as caught:
            s.validate_submission({'schema_version': 1, 'problem': 'not-a-problem', 'bound': '1',
                                   'repo_url': PROFILE_REPO, 'commit': COMMIT, 'authors': ['nmamano']})
        self.assertNotIn(KEY, str(caught.exception))

    def test_the_pull_request_route_cannot_reach_a_closed_key(self):
        # The PR route reads its own allowlist, not CLOSED, so CLOSED alone does not shut it (Reviewer, 2026-12-14).
        # This test fails as soon as that allowlist grows, so the next agent must add the CLOSED check there.
        import pr_submissions as pr
        self.assertEqual(pr.PR_PROBLEMS, ('dft', '3sum', 'apsp'))
        self.assertFalse(set(pr.PR_PROBLEMS) & s.CLOSED)
        self.assertNotIn(KEY, pr.PR_FOLDER)
        self.assertIsNone(__import__('re').fullmatch(pr.PR_FOLDER + r'[a-z0-9-]+', 'submissions/%s/nmamano-run' % KEY))

    def test_it_is_not_a_race(self):
        for table in [s.MODEL_IDS, s.BOARDS, s.OTHER, s.HIGHER, s.WHOLE, s.FLOOR]:
            self.assertNotIn(KEY, table)
        self.assertEqual(s.board_line(KEY), '')


if __name__ == '__main__':
    unittest.main()
