"""Contingency tables (verifier #321): the trusted statement, profile, target and gates of the direct route.

Nil opened the route on 2026-12-12 (ask 7deb7b20). The statement copies the definition closure of EcoDataLab's
feasible ideal chain from two pinned repositories (openai/math fd4aeeb2, EcoDataLab d851f005). Those sources are not
in this repository, so the byte check against them is challenges/other-contingency-tables/check_copy.py; these
tests pin our file, its 53 source markers, the parameterization and the controls, offline, in every job."""

from fractions import Fraction
import hashlib
import json
from pathlib import Path
import re
import sys
import unittest
import unittest.mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'scripts'))
import submissions as s
import verifier as v


def body(bound='20400'):
    return ('### Problem\n\ncontingency-tables\n\n### Repository URL\n\nhttps://github.com/mvp593/math\n\n'
            f'### Commit SHA\n\n{"a" * 40}\n\n### Bound\n\n{bound}\n')


FOLDER = v.ROOT / 'challenges/other-contingency-tables'
DIRECT = json.loads((v.ROOT / 'profiles/direct.json').read_text())['contingency-tables']
PROVENANCE = json.loads((FOLDER / 'provenance.json').read_text())
OAI = ('openai/math', 'fd4aeeb2')
ECO = ('EcoDataLab', 'd851f005')
BOUND = ('def Bound (p : ℕ) (A : ℚ) : Prop :=\n'
         '  ∀ {I J : Type} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]\n'
         '    (r : I → ℕ) (c : J → ℕ) (htotal : ∑ i, r i = ∑ j, c j) (H : IdealStates r c → ℝ),\n'
         '    (feasibleChain r c htotal).variance H ≤\n'
         '      ((A : ℝ) * (dimensionAllowance (I := I) (J := J) : ℝ) ^ p) * (feasibleChain r c htotal).energy H\n')


class StatementTests(unittest.TestCase):
    def setUp(self):
        self.statement = (FOLDER / 'Statement.lean').read_text()
        self.copied, self.ours = self.statement.split('namespace BigOSpeedrun.ContingencyTables\n', 1)

    def test_the_copied_part_is_53_marked_blocks_from_the_two_pins(self):
        markers = re.findall(r'^-- source: (\S+) (\w+) (\S+), lines ', self.copied, re.M)
        self.assertEqual(len(markers), 53)
        for repo, rev, path in markers:
            self.assertIn((repo, rev), [OAI, ECO])
            self.assertTrue(path.startswith('lean/OAI/' if repo == 'openai/math' else 'formal/Math115/'), path)
        self.assertEqual([(f['original_path']) for f in PROVENANCE['files']], [m[2] for m in markers])
        self.assertEqual({src['commit'][:8] for src in PROVENANCE['sources']}, {OAI[1], ECO[1]})
        self.assertEqual(DIRECT['upstream_commit'][:8], OAI[1])
        # Each block is its own section, so opens and variables do not leak into the next block.
        self.assertEqual(len(re.findall(r'^-- source: [^\n]*\nsection\n', self.copied, re.M)), 53)

    def test_the_trusted_statement_adds_only_the_parameterization(self):
        self.assertIn(BOUND, self.ours)
        self.assertEqual(self.ours.count('def '), 1)
        for word in ['theorem ', 'lemma ', 'instance ', 'axiom ', 'sorry']:
            self.assertNotIn(word, self.ours)
        self.assertEqual([line for line in self.statement.splitlines() if line.startswith('import')], ['import Mathlib'])
        for word in ['sorry', 'axiom ', 'native_decide', 'implemented_by', '@[extern', 'unsafe ', '#eval', 'run_cmd',
                     'elab ', 'macro ', 'syntax ', 'initialize ', 'ofReduceBool']:
            self.assertNotIn(word, self.statement)

    def test_the_controls(self):
        validation = (FOLDER / 'Validation.lean').read_text()
        self.assertTrue(validation.startswith('import Statement\n'))
        self.assertNotIn('sorry', validation)
        self.assertIn('theorem bound_mono {p : ℕ} {A B : ℚ} (hAB : A ≤ B) (h : Bound p A) : Bound p B', validation)
        self.assertIn('theorem bound_17_80000_iff : Bound 17 80000 ↔', validation)
        self.assertIn('((128 * 5^4 : ℝ) * (dimensionAllowance (I := I) (J := J) : ℝ)^17) *', validation)
        self.assertIn('theorem not_bound_zero (p : ℕ) : ¬ Bound p 0', validation)
        self.assertIn('theorem bound_mono_exp {p q : ℕ} {A : ℚ} (hpq : p ≤ q) (h : Bound p A) : Bound q A', validation)
        for name in ['bound_mono', 'bound_17_80000_iff', 'not_bound_zero', 'bound_mono_exp']:
            self.assertIn(f'#print axioms BigOSpeedrun.ContingencyTables.Validation.{name}', validation)

    def test_the_direct_profile_pins_that_statement(self):
        self.assertEqual(DIRECT['challenge_file'], 'challenges/other-contingency-tables/Statement.lean')
        self.assertEqual(DIRECT['challenge_sha256'], v.digest(v.ROOT / DIRECT['challenge_file']))
        self.assertEqual(DIRECT['challenge_sha256'], PROVENANCE['local_sha256'])
        # The provenance pins the file itself (Reviewer, #371: local_git_blob was stale): the sha256 and the git blob of
        # the bytes on disk (git hash-object: sha1 of "blob <size>\0" + bytes).
        raw = (FOLDER / PROVENANCE['local_path']).read_bytes()
        self.assertEqual(PROVENANCE['local_sha256'], hashlib.sha256(raw).hexdigest())
        self.assertEqual(PROVENANCE['local_git_blob'], hashlib.sha1(b'blob %d\0' % len(raw) + raw).hexdigest())
        self.assertIn('Bound (p : N) (A : Q)', PROVENANCE['local_change'])
        self.assertEqual((DIRECT['lean_toolchain'], DIRECT['manifest_file'], DIRECT['tools_file']),
                         ('leanprover/lean4:v4.34.1', 'profiles/lake-manifest.json', 'profiles/tools.json'))
        self.assertEqual((DIRECT['solution_module'], DIRECT['source_roots']), ('Submission', ['Submission']))
        self.assertEqual((DIRECT['bound_kind'], DIRECT['maximum'], DIRECT['theorem_names']),
                         ('coefficient', '80000', ['Race.bound']))
        self.assertNotIn('source_lean_options', DIRECT)


class RouteTests(unittest.TestCase):
    def test_the_target_and_the_gates(self):
        sub = s.parse_body(body())
        source = s.challenge_source(sub)
        self.assertTrue(source.startswith((FOLDER / 'Statement.lean').read_text()))
        # A bare A keeps its #321 meaning, p = 17 (verifier #371).
        self.assertTrue(source.endswith(
            'theorem Race.bound : BigOSpeedrun.ContingencyTables.Bound 17 ((20400 : ℚ) / 1) := by\n  sorry\n'))
        for bound, target in [('150000*d^5', 'Bound 5 ((150000 : ℚ) / 1)'), ('7/2*d^0', 'Bound 0 ((7 : ℚ) / 2)'),
                              ('20400*d^17', 'Bound 17 ((20400 : ℚ) / 1)')]:
            with self.subTest(bound=bound):
                self.assertTrue(s.challenge_source(s.parse_body(body(bound))).endswith(
                    f'theorem Race.bound : BigOSpeedrun.ContingencyTables.{target} := by\n  sorry\n'))
        # A smaller p is better, then a smaller A; with no Lean Verified row every (p, A) up to 80000 d^17 runs.
        self.assertNotIn('contingency-tables', s.HIGHER)
        self.assertIn('contingency-tables', s.OTHER)
        self.assertEqual(s.range_end('contingency-tables'), Fraction(80000))
        self.assertEqual(s.CT_DEGREE, 17)
        self.assertEqual(s.MODEL_IDS['contingency-tables'], 'other/contingency-tables')
        self.assertEqual(s.BOARDS['contingency-tables'], ('Contingency-table sampling', 'other/contingency-tables'))

    def test_zero_negative_unreduced_and_above_80000_are_refused(self):
        with self.assertRaisesRegex(ValueError, 'must be positive'):
            s.parse_body(body('0'))
        self.assertIn('not_bound_zero', s.ZERO_NOTE['contingency-tables'])
        for bad in ['-1', '0.5', '1/0', '20400 / 1', '40800/2', '0*d^5', '020', '5*d^05', '5*d^-1', '5*d^p', '5 * d^5',
                    '5*d^5.0', '5d^5', 'd^5', '4/2*d^3', '1.5*d^3', '5*d^100']:
            with self.subTest(bad=bad), self.assertRaisesRegex(ValueError, 'bound must be A or A\\*d\\^p'):
                s.parse_body(body(bad))
        for bad in ['80001', '80001*d^17', '1*d^18']:
            with self.subTest(bad=bad), self.assertRaisesRegex(ValueError, 'outside the problem range'):
                s.parse_body(body(bad))
        for good in ['80000', '80000*d^17', '1*d^0', '99999999*d^16', '3/7*d^9']:
            self.assertEqual(s.parse_body(body(good))['bound'], good)

    def test_the_gate_is_lexicographic_in_p_then_a(self):
        record = lambda degree, score, lean=True: {'degree': str(degree), 'score': str(score), 'score_relation': 'attained',
                                                   'any_lean_verified_at_bound': lean}
        run = lambda bound, rec: s.qualifies_for_run(s.parse_body(body(bound)), rec)
        self.assertTrue(run('150000*d^5', record(17, 20400)))      # a smaller p wins whatever A
        self.assertFalse(run('1*d^17', record(5, 150000)))         # a larger p loses whatever A
        self.assertTrue(run('20399', record(17, 20400)))           # same p: a smaller A wins
        self.assertFalse(run('20401', record(17, 20400)))
        self.assertFalse(run('20400*d^17', record(17, 20400)))      # a tie with a Lean Verified leader
        self.assertTrue(run('80000', record(17, 80000, lean=False)))  # a tie with the profile range end runs
        with self.assertRaisesRegex(ValueError, 'no exponent'):     # a record without its exponent stops the run
            s.qualifies_for_run(s.parse_body(body('20400')), {'score': '80000', 'score_relation': 'attained',
                                                              'any_lean_verified_at_bound': False})

    def test_the_record_reads_direct_claims_as_p_and_a(self):
        families = {'families': [{'slug': 'contingency-tables', 'direction': 'lower', 'claims': [
            {'handle': 'EcoDataLab', 'value': '80{,}000d^{17}', 'evidence': 'lean-verified'}]}]}
        direct = {'boards': {'other-contingency-tables': {'claims': [
            {'handle': 'direct-issue-1', 'value': '20400', 'evidence': 'lean-verified', 'url': 'u1'},
            {'handle': 'direct-issue-2', 'value': '900000*d^9', 'evidence': 'lean-verified', 'url': 'u2'},
            {'handle': 'direct-issue-3', 'value': '1*d^3', 'evidence': 'claimed', 'url': 'u3'}]}}}
        files = {'src/lib/other-bounds.json': json.dumps(families).encode(), 'data/direct-other.json': json.dumps(direct).encode(),
                 'data/prove2me.json': None}
        with unittest.mock.patch.object(s, 'site_files', return_value=('f' * 40, files)):
            record = s.other_record('contingency-tables', 'u-new')
            self.assertEqual((record['degree'], record['score'], record['leader_ids'], record['any_lean_verified_at_bound']),
                             ('9', '900000', ['direct-issue-2'], True))
            # Without its own row (the issue being judged), the best is the bare 20400 = 20400 d^17.
            record = s.other_record('contingency-tables', 'u2')
            self.assertEqual((record['degree'], record['score'], record['leader_ids']), ('17', '20400', ['direct-issue-1']))
            # No Lean Verified claim: the range end 80000 d^17.
            direct['boards']['other-contingency-tables']['claims'] = []
            files['data/direct-other.json'] = json.dumps(direct).encode()
            record = s.other_record('contingency-tables', 'u-new')
            self.assertEqual((record['degree'], record['score'], record['leader_ids'], record['any_lean_verified_at_bound']),
                             ('17', '80000', ['profile-range'], False))

    def test_a_statement_mismatch_names_the_exponent(self):
        import verdicts
        receipt = {'kernels': {'lean': {'status': 'rejected', 'reason': 'statement_mismatch', 'theorem': 'Race.bound'}},
                   'profile': {'challenge_file': DIRECT['challenge_file']}}
        self.assertIn('`Bound p A` with the exponent of this submission', verdicts.compile_error_comment(receipt))
        receipt['profile'] = {'challenge_file': 'challenges/other-catalan/Statement.lean'}
        self.assertNotIn('exponent', verdicts.compile_error_comment(receipt))

    def test_the_route_is_open_after_its_smoke(self):
        self.assertNotIn('contingency-tables', s.CLOSED)
        options = (v.ROOT / '.github/ISSUE_TEMPLATE/lean-submission.yml').read_text().split('options: [')[1].split(']')[0]
        self.assertIn('contingency-tables', [name.strip() for name in options.split(',')])


if __name__ == '__main__':
    unittest.main()
