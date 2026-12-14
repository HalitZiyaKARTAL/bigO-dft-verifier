import hashlib
import json
import re
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'scripts'))
import submissions as s
import verifier as v

CHALLENGE = ROOT / 'challenges/other-unit-distance-grid'
STATEMENT_SHA256 = '05831fea087f8b380f6a825ef0f6af52935dd6a5007f67431d79ed233ccec83b'
ORIGINAL_STATEMENT_SHA256 = '418fa85c221fa1ba5050262600a9af993be8226b4324c0c14e472c78d1cc7b49'


class UnitDistanceGridStatementTests(unittest.TestCase):
    def test_the_statement_is_the_reviewed_file_with_private_removed(self):
        # mvp593/math@084b2f3d lean/TrustedStatement.lean (verifier issue #244, revision 2, accepted by BOS Reviewer), with
        # the word `private` removed at line 28 (Lead and BOS Reviewer, 2026-12-04): a private name carries its module
        # name, so the copy of a submission could not match the challenge (smoke run 47434873112, Const does not match
        # for GridRefinement.GeneralPosition.curveCurve).
        provenance = json.loads((CHALLENGE / 'provenance.json').read_text())
        self.assertEqual(provenance['source_commit'], '084b2f3d2ffafab9f0c341eab72e6c438b19ebd2')
        self.assertEqual(provenance['original_path'], 'lean/TrustedStatement.lean')
        self.assertIs(provenance['local_is_byte_identical'], False)
        data = (CHALLENGE / 'Statement.lean').read_bytes()
        self.assertEqual(hashlib.sha256(data).hexdigest(), STATEMENT_SHA256)
        self.assertEqual(provenance['local_sha256'], STATEMENT_SHA256)
        blob = hashlib.sha1(b'blob %d\0' % len(data) + data).hexdigest()
        self.assertEqual(blob, provenance['local_git_blob'])
        self.assertEqual(blob, 'ca91c2e4fb76aa9ef502e2f38911e13eab9e54cb')
        # The original file is the reviewed one; the only difference is the word at line 28.
        self.assertEqual(provenance['original_sha256'], ORIGINAL_STATEMENT_SHA256)
        self.assertEqual(provenance['original_git_blob'], '5e92f060528df06d8e512319afd7d7f64d961ff2')
        original = data.replace(b'noncomputable abbrev mapLocus', b'private noncomputable abbrev mapLocus')
        self.assertEqual(hashlib.sha256(original).hexdigest(), ORIGINAL_STATEMENT_SHA256)
        self.assertEqual(hashlib.sha1(b'blob %d\0' % len(original) + original).hexdigest(), provenance['original_git_blob'])
        self.assertEqual(len(original) - len(data), len('private '))

    def test_no_private_name_in_any_challenge_file(self):
        # BOS Reviewer, 2026-12-04: Comparator compares constants by name, and a private name carries its module
        # (_private.VerifierChallenge.0.X against _private.Submission.Y.0.X), so a submission's copy of a challenge file can
        # never match a private constant of the challenge, whatever the proof is (smoke run 47434873112: Const does not
        # match for GridRefinement.GeneralPosition.curveCurve). A challenge file has no `private` word at all.
        files = sorted((ROOT / 'challenges').rglob('*.lean'))
        self.assertGreater(len(files), 20)
        self.assertEqual([str(f.relative_to(ROOT)) for f in files if re.search(r'\bprivate\b', f.read_text(encoding='utf-8'))], [])
        self.assertIn(CHALLENGE / 'Statement.lean', files)

    def test_the_statement_imports_only_mathlib_and_has_no_proof(self):
        text = (CHALLENGE / 'Statement.lean').read_text()
        self.assertEqual([line for line in text.splitlines() if line.startswith('import')], ['import Mathlib'])
        for word in ['sorry', 'admit', 'axiom', 'native_decide', 'unsafe', 'macro', 'elab', 'run_cmd', 'set_option']:
            self.assertNotIn(word, text)

    def test_the_score_has_no_method_selection(self):
        # BOS Reviewer, issue #244: RankTwoSelection made Bound v false below 32 by arithmetic; it is gone.
        text = (CHALLENGE / 'Statement.lean').read_text()
        self.assertNotIn('RankTwoSelection', text)
        self.assertIn('def Bound (v : ℕ) : Prop :=\n  ∃ (n m : ℕ) (_ : NeZero n) (_ : NeZero m),\n'
                      '    Fintype.card (Fin n × Fin m) ≤ v ∧ UniversalGridObstruction.{u} n m\n', text)
        self.assertIn('namespace GridRefinement', text)
        self.assertTrue(text.endswith('end GridRefinement\n'))

    def test_the_obstruction_keeps_the_reviewed_conclusion(self):
        text = (CHALLENGE / 'Statement.lean').read_text()
        for part in ['∀ i j, ∃ c : k, labels i j * labels 0 0 = labels i 0 * labels 0 j * algebraMap k F c',
                     '(∀ i j, Transcendental k (labels i j))',
                     '(∀ i j, (P.z i - P.a j) * (P.w i - P.b j) = 2 - labels i j - (labels i j)⁻¹)',
                     '¬ Rectangular (k := k) labels',
                     '∀ (k F : Type u) [Field k] [CharZero k] [Field F] [CharZero F]\n    [Algebra k F] [IsAlgClosed F], GridObstruction (k := k) (F := F) n m']:
            self.assertIn(part, text)


def body(bound='32', problem='unit-distance-grid'):
    return (f'### Problem\n\n{problem}\n\n### Repository URL\n\nhttps://github.com/someone/udg-lean\n\n'
            f'### Commit SHA\n\n{"a" * 40}\n\n### Bound\n\n{bound}\n')


def submission(bound='32'):
    return {'schema_version': 1, 'problem': 'unit-distance-grid', 'bound': bound,
            'repo_url': 'https://github.com/someone/udg-lean', 'commit': 'a' * 40, 'authors': []}


class ProfileTests(unittest.TestCase):
    PROFILE = json.loads((ROOT / 'profiles/direct.json').read_text())['unit-distance-grid']

    def test_the_profile_pins_the_reviewed_statement(self):
        # Lead, 2026-12-03 (verifier #244): Lean v4.34.1 + Mathlib d13f23b (the DFT pin), whole edge counts up to 100
        # (the board baseline 20*5), a single job (first; the smoke measures it).
        p = self.PROFILE
        self.assertEqual(p['challenge_file'], 'challenges/other-unit-distance-grid/Statement.lean')
        self.assertEqual(p['challenge_sha256'], STATEMENT_SHA256)
        self.assertEqual(p['challenge_sha256'], hashlib.sha256((ROOT / p['challenge_file']).read_bytes()).hexdigest())
        self.assertEqual((p['lean_toolchain'], p['manifest_file'], p['tools_file']),
                         ('leanprover/lean4:v4.34.1', 'profiles/lake-manifest.json', 'profiles/tools.json'))
        self.assertEqual((p['solution_module'], p['source_roots'], p['theorem_names']), ('Submission', ['Submission'], ['Race.bound']))
        self.assertEqual((p['bound_kind'], p['maximum']), ('edges', '100'))
        self.assertEqual(p['upstream_commit'], '4eaee87548250b2682affda7d05d947c05554bae')
        self.assertNotIn('runner', p)
        self.assertNotIn('solution_dependencies', p)
        # The package of the author builds with Lean's default autoImplicit = true (its lakefile sets nothing); the smoke
        # run 47431261754 failed in NormalizedGrid.lean (Unknown identifier n, m) under the verifier's false. A reviewed
        # option of the submission root, as for prime-gaps (source_lean_options).
        self.assertEqual(p['source_lean_options'], {'autoImplicit': True})

    def test_only_the_submission_root_gets_auto_implicit_and_the_trusted_statement_keeps_the_verifier_options(self):
        # Lead, 2026-12-04: the trusted statement builds with the verifier's own options (autoImplicit = false).
        # The package option is false; only the submission root gets true; VerifierChallenge (Statement.lean plus the
        # target theorem) and VerifierAudit have no options of their own.
        p = self.PROFILE
        text = v.lakefile(p['source_roots'] + ['VerifierChallenge', 'VerifierAudit'], p['manifest_file'], False,
                          v.source_root_options(p))
        self.assertTrue(text.startswith('name = "Verifier"\nversion = "0.1.0"\n[leanOptions]\nautoImplicit = false\n'))
        self.assertEqual(text.count('autoImplicit = true'), 1)
        self.assertIn('[[lean_lib]]\nname = "Submission"\n[lean_lib.leanOptions]\nautoImplicit = true\n', text)
        self.assertIn('[[lean_lib]]\nname = "VerifierChallenge"\n\n[[lean_lib]]\nname = "VerifierAudit"\n', text)
        self.assertEqual(v.source_root_options(p), {'Submission': {'autoImplicit': True}})
        # Statement.lean sets no option itself, so no file of the trusted statement turns auto-implicit on.
        self.assertNotIn('autoImplicit', (CHALLENGE / 'Statement.lean').read_text())
        with self.assertRaises(ValueError):
            v.source_root_options(dict(p, source_lean_options={'maxHeartbeats': 0}))

    def test_the_target_is_the_bound_at_universe_zero(self):
        source = s.challenge_source(submission())
        self.assertTrue(source.startswith((CHALLENGE / 'Statement.lean').read_text()))
        self.assertTrue(source.endswith('theorem Race.bound : GridRefinement.Bound.{0} 32 := by\n  sorry\n'))
        self.assertTrue(s.challenge_source(submission('31')).endswith('GridRefinement.Bound.{0} 31 := by\n  sorry\n'))

    def test_whole_numbers_in_the_range(self):
        for good, reduced in [('32', '32'), ('1', '1'), ('100', '100'), ('64/2', '32')]:
            self.assertEqual(s.validate_submission(submission(good))['bound'], reduced)
        for bad in ['63/2', '32.5', '101', '-1']:
            with self.assertRaises(ValueError):
                s.validate_submission(submission(bad))
        with self.assertRaisesRegex(ValueError, 'whole number of indexed grid edges for unit-distance-grid'):
            s.validate_submission(submission('65/2'))
        with self.assertRaisesRegex(ValueError, 'whole number of indexed grid edges'):
            s.challenge_source(dict(submission(), bound='65/2'))

    def test_the_board_the_gate_and_the_model(self):
        self.assertEqual(s.board_line('unit-distance-grid'),
                         'Unit-distance final grid board: https://bigospeedrun.com/other/unit-distance-grid')
        self.assertIn('unit-distance-grid', s.OTHER)
        self.assertNotIn('unit-distance-grid', s.HIGHER)
        self.assertEqual(s.MODEL_IDS['unit-distance-grid'], 'other/unit-distance-grid')
        # The gate is the end of the range (100) until the board has a Lean Verified row: smaller is better.
        self.assertEqual(s.range_end('unit-distance-grid'), 100)

    def test_the_route_is_open_after_its_smoke_passed(self):
        # Smoke #250 (run 47439959523) passed and the mutation #251 (run 47442513581) was refused with statement_mismatch.
        self.assertNotIn('unit-distance-grid', s.CLOSED)
        form = (ROOT / '.github/ISSUE_TEMPLATE/lean-submission.yml').read_text()
        self.assertIn('prime-gaps, 3sat, unit-distance-grid, matroid-prophet, van-der-waerden, critical-line-zeros, contingency-tables]', form)
