"""Contingency tables (verifier #321): the trusted statement, profile, target and gates of the direct route.

Nil opened the route on 2026-12-12 (ask 7deb7b20). The statement copies the definition closure of EcoDataLab's
feasible ideal chain from two pinned repositories (openai/math fd4aeeb2, EcoDataLab d851f005). Those sources are not
in this repository, so the byte check against them is challenges/other-contingency-tables/check_copy.py; these
tests pin our file, its 53 source markers, the parameterization and the controls, offline, in every job."""

from fractions import Fraction
import json
from pathlib import Path
import re
import sys
import unittest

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
BOUND = ('def Bound (A : ℚ) : Prop :=\n'
         '  ∀ {I J : Type} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]\n'
         '    (r : I → ℕ) (c : J → ℕ) (htotal : ∑ i, r i = ∑ j, c j) (H : IdealStates r c → ℝ),\n'
         '    (feasibleChain r c htotal).variance H ≤\n'
         '      ((A : ℝ) * (dimensionAllowance (I := I) (J := J) : ℝ) ^ 17) * (feasibleChain r c htotal).energy H\n')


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
        self.assertIn('theorem bound_80000_iff : Bound 80000 ↔', validation)
        self.assertIn('((128 * 5^4 : ℝ) * (dimensionAllowance (I := I) (J := J) : ℝ)^17) *', validation)
        self.assertIn('theorem not_bound_zero : ¬ Bound 0', validation)
        for name in ['bound_mono', 'bound_80000_iff', 'not_bound_zero']:
            self.assertIn(f'#print axioms BigOSpeedrun.ContingencyTables.Validation.{name}', validation)

    def test_the_direct_profile_pins_that_statement(self):
        self.assertEqual(DIRECT['challenge_file'], 'challenges/other-contingency-tables/Statement.lean')
        self.assertEqual(DIRECT['challenge_sha256'], v.digest(v.ROOT / DIRECT['challenge_file']))
        self.assertEqual(DIRECT['challenge_sha256'], PROVENANCE['local_sha256'])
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
        self.assertTrue(source.endswith(
            'theorem Race.bound : BigOSpeedrun.ContingencyTables.Bound ((20400 : ℚ) / 1) := by\n  sorry\n'))
        # A smaller constant is better; with no Lean Verified row every A in (0, 80000] runs.
        self.assertNotIn('contingency-tables', s.HIGHER)
        self.assertIn('contingency-tables', s.OTHER)
        self.assertEqual(s.range_end('contingency-tables'), Fraction(80000))
        self.assertEqual(s.MODEL_IDS['contingency-tables'], 'other/contingency-tables')
        self.assertEqual(s.BOARDS['contingency-tables'], ('Contingency-table sampling', 'other/contingency-tables'))

    def test_zero_negative_unreduced_and_above_80000_are_refused(self):
        with self.assertRaisesRegex(ValueError, 'must be positive'):
            s.parse_body(body('0'))
        self.assertIn('not_bound_zero', s.ZERO_NOTE['contingency-tables'])
        for bad in ['-1', '0.5', '1/0', '20400 / 1']:
            with self.assertRaisesRegex(ValueError, 'bound must be an integer or a fraction'):
                s.parse_body(body(bad))
        with self.assertRaisesRegex(ValueError, 'reduced exact rational'):
            s.parse_body(body('40800/2'))
        with self.assertRaisesRegex(ValueError, 'outside the problem range'):
            s.parse_body(body('80001'))
        self.assertEqual(s.parse_body(body('80000'))['bound'], '80000')

    def test_the_route_is_open_after_its_smoke(self):
        self.assertNotIn('contingency-tables', s.CLOSED)
        options = (v.ROOT / '.github/ISSUE_TEMPLATE/lean-submission.yml').read_text().split('options: [')[1].split(']')[0]
        self.assertIn('contingency-tables', [name.strip() for name in options.split(',')])


if __name__ == '__main__':
    unittest.main()
