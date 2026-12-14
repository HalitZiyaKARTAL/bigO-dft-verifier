"""Integer factoring, the scored route for the regime 2^(b^(theta+o(1))) (verifier #327, assessment 2026-12-14).
The statement is challenges/integer-factoring/Challenge.lean, byte for byte, with two added imports that the
scored target needs, and the target BigOSpeedrun.IntegerFactoring.Bound appended. The parameter of Bound is the
BOARD SCORE s, not the exponent: theta = 101 - s, and a larger score is better. The range 100 < s <= 101 is part
of the claim; without it, score 100 reads 2^(b^(1+eps)), which a brute-force machine meets.
The route is NOT open: no profile, no form option, no entry in profiles/direct.json."""
import hashlib
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'scripts'))
import verifier as v

FOLDER = v.ROOT / 'challenges/integer-factoring-twothirds'
CHALLENGE = FOLDER / 'Statement.lean'
FROZEN = v.ROOT / 'challenges/integer-factoring/Challenge.lean'
PROVENANCE = json.loads((FOLDER / 'provenance.json').read_text())
RUDICH_COMMIT = 'c91cc3f4947caca8977e81a5d14244f73b5ae2b1'
ANCHOR = 'public import Mathlib.Data.Nat.Log\n'
ADDED_IMPORTS = ('public import Mathlib.Analysis.SpecialFunctions.Pow.Real\n'
                 'public import Mathlib.Order.Filter.AtTopBot.Basic\n')
APPENDED = "\n/- Big O Speedrun, direct-submission route of the Integer Factoring board. Everything above this comment is\n`challenges/integer-factoring/Challenge.lean`, which is Isaac Rudich and Louis-Martin Rousseau's `Challenge.lean`\nat `c91cc3f4947caca8977e81a5d14244f73b5ae2b1`, byte for byte, with exactly two lines added: lines 6 and 7,\n`public import Mathlib.Analysis.SpecialFunctions.Pow.Real` and\n`public import Mathlib.Order.Filter.AtTopBot.Basic`, which the scored target below needs. Remove those two lines\nfrom the 81 lines above this comment and the result is that file, byte for byte (provenance.json has the hash).\nOnly the scored target below is added. -/\n\n/-! ### The scored target -/\n\nnamespace BigOSpeedrun.IntegerFactoring\n\nopen Factoring Filter\n\n/-- **Race target** of the [Integer Factoring board](https://bigospeedrun.com/integer-factoring).\n\nThe parameter `s` is the BOARD SCORE, not the exponent. On the board's subexponential scale, time\n`2 ^ (b ^ (θ + o(1)))` scores `101 - θ`, so `θ = 101 - s`. A LARGER `s` is a better result.\n\n`Bound s` says two things. First, `s` is in the range of that regime: `100 < s ≤ 101`, which is `0 ≤ θ < 1`.\nSecond, one machine, with every stack alphabet finite, factors every `N` of `b` bits within\n`2 ^ (b ^ (101 - s + ε))` steps for all large `b`, for every fixed `ε > 0`.\n\nThe range is part of the claim, not decoration. At `s = 100` the inequality reads `2 ^ (b ^ (1 + ε))`, which\na brute-force machine already satisfies; that reading is not a result on this board, and this board ranks a\nlarger score first, so without the range such a proof would take the record. -/\ndef Bound (s : ℚ) : Prop :=\n  100 < s ∧ s ≤ 101 ∧\n    ∃ M : FactoringMachine, M.FiniteAlphabets ∧\n      ∀ ε : ℝ, 0 < ε → ∀ᶠ b : ℕ in atTop,\n        (M.time b : ℝ) ≤ (2 : ℝ) ^ ((b : ℝ) ^ ((101 - (s : ℝ)) + ε))\n\nend BigOSpeedrun.IntegerFactoring\n"


def git_blob(path):
    data = path.read_bytes()
    return hashlib.sha1(b'blob %d\0' % len(data) + data).hexdigest()


class FrozenStatementTests(unittest.TestCase):
    def test_the_statement_is_the_frozen_file_plus_two_imports_and_the_target(self):
        frozen = FROZEN.read_text()
        self.assertIn(ANCHOR, frozen)
        self.assertEqual(CHALLENGE.read_text(), frozen.replace(ANCHOR, ANCHOR + ADDED_IMPORTS, 1) + APPENDED)

    def test_the_provenance_recipe_gives_the_frozen_file(self):
        # The recipe an auditor runs: the first 81 lines without lines 6 and 7.
        lines = CHALLENGE.read_text().splitlines(keepends=True)
        self.assertEqual(''.join(l for i, l in enumerate(lines[:81]) if i not in (5, 6)), FROZEN.read_text())
        self.assertEqual([l.rstrip('\n') for i, l in enumerate(lines[:81]) if i in (5, 6)],
                         PROVENANCE['added_imports'])
        self.assertEqual(PROVENANCE['added_imports'], ADDED_IMPORTS.splitlines())
        self.assertEqual(v.digest(FROZEN), PROVENANCE['prefix_sha256'])
        self.assertEqual(git_blob(FROZEN), PROVENANCE['prefix_git_blob'])
        self.assertIs(PROVENANCE['prefix_byte_identical'], True)
        self.assertEqual(v.digest(CHALLENGE), PROVENANCE['sha256'])
        self.assertEqual(git_blob(FOLDER / 'LICENSE'), PROVENANCE['license_git_blob'])
        self.assertEqual((PROVENANCE['source_commit'], PROVENANCE['local_path']), (RUDICH_COMMIT, 'Statement.lean'))
        self.assertEqual(PROVENANCE['appended_definition'], 'BigOSpeedrun.IntegerFactoring.Bound')

    def test_the_target_states_the_score_and_its_range(self):
        text = CHALLENGE.read_text()
        self.assertIn('namespace BigOSpeedrun.IntegerFactoring', text)
        self.assertIn('def Bound (s : \u211a) : Prop :=\n'
                      '  100 < s \u2227 s \u2264 101 \u2227\n'
                      '    \u2203 M : FactoringMachine, M.FiniteAlphabets \u2227\n'
                      '      \u2200 \u03b5 : \u211d, 0 < \u03b5 \u2192 \u2200\u1da0 b : \u2115 in atTop,\n'
                      '        (M.time b : \u211d) \u2264 (2 : \u211d) ^ ((b : \u211d) ^ ((101 - (s : \u211d)) + \u03b5))\n', text)

    def test_the_route_is_not_open(self):
        direct = json.loads((v.ROOT / 'profiles/direct.json').read_text())
        self.assertFalse([k for k, p in direct.items() if 'integer-factoring' in p.get('challenge_file', '')])
        self.assertNotIn('integer-factoring', direct)
        profiles = [json.loads(p.read_text()) for p in (v.ROOT / 'profiles').glob('*.json') if p.name != 'direct.json']
        self.assertFalse([p for p in profiles if isinstance(p, dict)
                          and p.get('challenge_file', '').startswith('challenges/integer-factoring-twothirds/')])


if __name__ == '__main__':
    unittest.main()
