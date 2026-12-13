from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'scripts'))
import smoke
import submissions as s

CHALLENGE = ROOT / 'challenges/other-matroid-prophet'
STATEMENT_SHA256 = '9feca02b11f2b3760bb2de164bd87a6074d5caa1f36a5fe5b384b2c00e73efd7'
STATEMENT_BLOB = '95c504795da569725bfd4144af434f63457e2e32'


class MatroidProphetStatementTests(unittest.TestCase):
    def test_the_statement_is_the_reviewed_file_byte_for_byte(self):
        # mvp593/math@01e3b98c TrustedStatement.lean, the same blob as at 95f799b1 (verifier issue #249, revision 2, accepted by BOS Reviewer).
        provenance = json.loads((CHALLENGE / 'provenance.json').read_text())
        self.assertEqual(provenance['source_commit'], '01e3b98c1278d04fc6d9bc0b2b9fa7c7c2633fcf')
        self.assertEqual(provenance['original_path'], 'TrustedStatement.lean')
        self.assertTrue(provenance['local_is_byte_identical'])
        data = (CHALLENGE / 'Statement.lean').read_bytes()
        self.assertEqual(hashlib.sha256(data).hexdigest(), STATEMENT_SHA256)
        self.assertEqual(provenance['original_sha256'], STATEMENT_SHA256)
        self.assertEqual(provenance['local_sha256'], STATEMENT_SHA256)
        blob = hashlib.sha1(b'blob %d\0' % len(data) + data).hexdigest()
        self.assertEqual(blob, STATEMENT_BLOB)
        self.assertEqual(provenance['original_git_blob'], STATEMENT_BLOB)
        self.assertEqual(provenance['local_git_blob'], STATEMENT_BLOB)

    def test_the_statement_imports_only_mathlib_has_no_proof_and_no_private_name(self):
        # A private name carries its module name, so a submission's copy could not match it in Comparator (verifier #244, run 47434873112).
        text = (CHALLENGE / 'Statement.lean').read_text()
        self.assertEqual([line for line in text.splitlines() if line.startswith('import')], ['import Mathlib'])
        for word in ['private', 'sorry', 'admit', 'axiom', 'native_decide', 'unsafe', 'macro', 'elab', 'run_cmd', 'set_option', 'protected']:
            self.assertNotIn(word, text)

    def test_the_score_is_the_published_challenge_with_a_rational_constant(self):
        text = (CHALLENGE / 'Statement.lean').read_text()
        self.assertTrue(text.endswith('end MatroidProphet\n\nend OAI\n'))
        self.assertIn('def Bound (c : ℚ) : Prop := OneSampleAtAnySeed.{0} (c : ℝ)\n', text)
        challenge = text.split('def OneSampleChallenge.{u} : Prop :=\n')[1].split('\n\ndef ')[0]
        any_seed = text.split('def OneSampleAtAnySeed.{u} (c : ℝ) : Prop :=\n')[1].split('\n\ndef ')[0]
        # The two bodies differ only by the constant.
        self.assertEqual(challenge.replace('((2 : ℝ) ^ 310)⁻¹', 'c'), any_seed)
        self.assertIn('c * (∫ ω, optimum M (V ω) ∂μ) ≤', any_seed)
        self.assertIn('M.E = Set.univ', any_seed)

    def test_the_provenance_pins(self):
        provenance = json.loads((CHALLENGE / 'provenance.json').read_text())
        self.assertEqual(provenance['lean'], 'leanprover/lean4:v4.34.1')
        self.assertEqual(provenance['mathlib'], 'd13f23b723b8a846827a245b89c10fc7d3f11612')
        self.assertEqual(provenance['upstream_framework_commit'], '4eaee87548250b2682affda7d05d947c05554bae')
        lake = json.loads((ROOT / 'profiles/lake-manifest.json').read_text())
        self.assertIn('d13f23b723b8a846827a245b89c10fc7d3f11612', [p.get('rev') for p in lake['packages']])


# The improved exact fraction of mvp593/math@01e3b98c (1,264 and 1,274 digits, reduced).
NUMERATOR = smoke.MP_NUMERATOR
DENOMINATOR = smoke.MP_DENOMINATOR


def body(bound, problem='matroid-prophet'):
    return (f'### Problem\n\n{problem}\n\n### Repository URL\n\nhttps://github.com/someone/matroid-lean\n\n'
            f'### Commit SHA\n\n{"a" * 40}\n\n### Bound\n\n{bound}\n')


def submission(bound):
    return {'schema_version': 1, 'problem': 'matroid-prophet', 'bound': bound,
            'repo_url': 'https://github.com/someone/matroid-lean', 'commit': 'a' * 40, 'authors': []}


class ProfileTests(unittest.TestCase):
    PROFILE = json.loads((ROOT / 'profiles/direct.json').read_text())['matroid-prophet']

    def test_the_profile_pins_the_reviewed_statement(self):
        # Lead, 2026-12-04 (verifier #249): Lean v4.34.1 + Mathlib d13f23b (the DFT pin), one job first (the smoke measures it).
        p = self.PROFILE
        self.assertEqual(p['challenge_file'], 'challenges/other-matroid-prophet/Statement.lean')
        self.assertEqual(p['challenge_sha256'], STATEMENT_SHA256)
        self.assertEqual(p['challenge_sha256'], hashlib.sha256((ROOT / p['challenge_file']).read_bytes()).hexdigest())
        self.assertEqual((p['lean_toolchain'], p['manifest_file'], p['tools_file']),
                         ('leanprover/lean4:v4.34.1', 'profiles/lake-manifest.json', 'profiles/tools.json'))
        self.assertEqual((p['solution_module'], p['source_roots'], p['theorem_names']), ('Submission', ['Submission'], ['Race.bound']))
        self.assertEqual((p['bound_kind'], p['maximum']), ('fraction', '1'))
        self.assertEqual(p['upstream_commit'], '4eaee87548250b2682affda7d05d947c05554bae')
        self.assertEqual(p['source_lean_options'], {'autoImplicit': True})
        self.assertNotIn('runner', p)
        self.assertNotIn('solution_dependencies', p)

    def test_the_target_is_the_exact_fraction(self):
        bound = f'{NUMERATOR}/{DENOMINATOR}'
        source = s.challenge_source(submission(bound))
        self.assertTrue(source.startswith((CHALLENGE / 'Statement.lean').read_text()))
        self.assertTrue(source.endswith(f'theorem Race.bound : OAI.MatroidProphet.Bound (({NUMERATOR} : ℚ) / {DENOMINATOR}) := by\n  sorry\n'))
        self.assertTrue(s.challenge_source(submission('1/3')).endswith('OAI.MatroidProphet.Bound ((1 : ℚ) / 3) := by\n  sorry\n'))

    def test_the_fixture_proof_states_the_same_fraction(self):
        # The fixture's Submission.lean (bigospeedrun/verifier-smoke-matroid-prophet@c1e3afa) proves Bound (N / D) with these integers.
        self.assertEqual((len(str(NUMERATOR)), len(str(DENOMINATOR))), (1264, 1274))
        self.assertEqual(math.gcd(NUMERATOR, DENOMINATOR), 1)
        self.assertEqual(smoke.MP_BOUND, f'{NUMERATOR}/{DENOMINATOR}')
        self.assertEqual(s.validate_submission(submission(smoke.MP_BOUND))['bound'], smoke.MP_BOUND)
        self.assertEqual(str(s.parse_body(body(smoke.MP_BOUND))['bound']), smoke.MP_BOUND)
        # 2,539 characters of bound fit the 4,096 bytes of an issue form.
        self.assertLess(len(body(smoke.MP_BOUND).encode()), 4096)

    def test_a_matroid_bound_has_up_to_1300_digits_per_integer(self):
        # Lead, 2026-12-04 (verifier #249): Max Petersen's exact fraction has 1,264 and 1,274 digits; every other problem keeps 40.
        self.assertEqual((s.bound_digits('matroid-prophet'), s.bound_digits('catalan')), (1300, 40))
        good = '1/' + '9' * 1300
        self.assertEqual(s.validate_submission(submission(good))['bound'], good)
        with self.assertRaisesRegex(ValueError, 'at most 1300 digits in each for matroid-prophet'):
            s.validate_submission(submission('1/1' + '0' * 1300))

    def test_a_positive_fraction_up_to_one(self):
        for good in ['1/1000', '1/2', '1', '2/4']:
            self.assertEqual(s.validate_submission(submission(good))['bound'], str(Fraction(good)))
        for bad in ['3/2', '2', '-1/2', '0.5']:
            with self.assertRaises(ValueError):
                s.validate_submission(submission(bad))
        # 0 is the trivial bound (Bound 0 holds for any rule): the form refuses it, only the pinned smoke tuple could read it.
        with self.assertRaisesRegex(ValueError, 'bound must be positive for matroid-prophet'):
            s.parse_body(body('0'))
        self.assertEqual(s.parse_body(body('1/3'))['bound'], '1/3')

    def test_the_board_the_gate_and_the_model(self):
        self.assertEqual(s.board_line('matroid-prophet'),
                         'One-sample matroid prophet inequality board: https://bigospeedrun.com/other/matroid-prophet')
        self.assertIn('matroid-prophet', s.OTHER)
        self.assertIn('matroid-prophet', s.HIGHER)
        self.assertEqual(s.MODEL_IDS['matroid-prophet'], 'other/matroid-prophet')
        self.assertEqual(s.range_end('matroid-prophet'), 0)

    def gate(self, claims=()):
        rows = {'families': [{'slug': 'matroid-prophet', 'direction': 'higher', 'claims': list(claims)}]}
        files = {'src/lib/other-bounds.json': json.dumps(rows).encode(), 'data/direct-other.json': None, 'data/prove2me.json': None}
        with patch.object(s, 'site_files', return_value=('c' * 40, files)):
            return s.current_record('matroid-prophet', 'https://github.com/bigospeedrun/verifier/issues/999')

    def test_a_higher_fraction_is_better_and_claimed_rows_never_gate(self):
        claimed = [{'handle': 'mvp593', 'value': f'{NUMERATOR}/{DENOMINATOR}', 'evidence': 'claimed', 'url': 'x'},
                   {'handle': 'darkhipo', 'value': '\\ge5.114935688794994675\\cdot10^{-10}', 'evidence': 'claimed', 'url': 'y'}]
        record = self.gate(claimed)
        self.assertEqual((record['score'], record['leader_ids'], record['any_lean_verified_at_bound'], record['problem_id']),
                         ('0', ['profile-range'], False, 'other/matroid-prophet'))
        self.assertTrue(s.qualifies_for_run({'problem': 'matroid-prophet', 'bound': '1/' + '9' * 1300}, record))
        # A Lean Verified row at the improved fraction gates: the same fraction ties and runs, a smaller one does not, a larger one does.
        verified = [{'handle': 'direct-issue-1', 'value': f'{NUMERATOR}/{DENOMINATOR}', 'evidence': 'lean-verified', 'url': 'z'}]
        record = self.gate(claimed + verified)
        self.assertEqual((record['score'], record['leader_ids'], record['any_lean_verified_at_bound']),
                         (f'{NUMERATOR}/{DENOMINATOR}', ['direct-issue-1'], True))
        run = lambda bound: s.qualifies_for_run({'problem': 'matroid-prophet', 'bound': bound}, record)
        self.assertFalse(run(f'{NUMERATOR}/{DENOMINATOR}'))
        self.assertFalse(run('1/10000000000'))
        self.assertTrue(run(smoke.MP_BOUND_PLUS))

    def test_the_route_is_open_after_its_smoke_passed(self):
        # Smoke #252 (run 47455108141) passed and the mutation #253 (run 47458301339) was refused with statement_mismatch.
        self.assertNotIn('matroid-prophet', s.CLOSED)
        form = (ROOT / '.github/ISSUE_TEMPLATE/lean-submission.yml').read_text()
        self.assertIn('unit-distance-grid, matroid-prophet, van-der-waerden, critical-line-zeros, contingency-tables]', form)


if __name__ == '__main__':
    unittest.main()
