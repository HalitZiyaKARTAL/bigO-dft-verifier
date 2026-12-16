"""Exact DFT k rows (Nil, ask 3a41d3fe, 2026-12-16): the bound "loglogpow:K" (ATTAINED K) or "loglogpow:K+" (ENDPOINT K,
every K+e) (submissions.KPOW). The form is agreed with the site (BOS DFT Key): the site rebuilds the same target bytes."""
from fractions import Fraction
import json
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'scripts'))
import submissions as s

HEADER = '\n-- Big O Speedrun exact-bound target; generated from validated integers.\n'
# The targets, byte for byte (the site's challenge_bytes rebuilds them). Desktop check 2026-12-16: each elaborates on the
# dft profile (UniformFourier233.lean, Mathlib d13f23b, Lean v4.34.1).
ATTAINED_3 = '''open OAI.PowerSaving Filter Asymptotics

theorem Race.bound :
    ∃ order solve W, DFTProgram order solve W ∧
      (fun n : ℕ => (W n : ℝ)) =O[atTop]
        (fun n : ℕ => (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) *
          Real.log (Real.log (n : ℝ)) ^ ((3 : ℝ) / 1)) := by
  sorry
'''
ENDPOINT_5_2 = '''open OAI.PowerSaving Filter Asymptotics

theorem Race.bound :
    ∃ order solve W, DFTProgram order solve W ∧
      ∀ e : ℝ, 0 < e →
        (fun n : ℕ => (W n : ℝ)) =O[atTop]
          (fun n : ℕ => (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) *
            Real.log (Real.log (n : ℝ)) ^ ((5 : ℝ) / 2 + e)) := by
  sorry
'''


def body(bound, problem='dft'):
    return f'### Problem\n\n{problem}\n\n### Repository URL\n\nhttps://github.com/example/proof\n\n### Commit SHA\n\n{"1" * 40}\n\n### Bound\n\n{bound}\n'


ISSUE = 'https://github.com/bigospeedrun/verifier/issues/42'


def board(rows):
    """A dft board, all Lean Verified: rows (id, score, relation, third), third None, {'rate_constant': C} or
    {'k_exponent': K, 'k_relation': R}."""
    records, meta = [], {}
    for rid, score, relation, third in rows:
        records.append({'id': rid, 'score': score, 'score_relation': relation, 'submission_url': f'https://example.org/{rid}',
                        'rerun_status': {'state': 'passed', 'receipt_path': f'sources/{rid}.json'}, **(third or {})})
        meta[rid] = {'site_tier': 'verified'}
    return {'problem_id': s.MODEL_IDS['dft'], 'records': records, 'record_metadata': meta}


def gate(rows):
    with patch.object(s, 'site_snapshot', return_value=('a' * 40, json.dumps(board(rows)).encode())):
        return s.current_record('dft', ISSUE)


def k(text, relation):
    return ('1/2', 'strict-upper-bound', {'k_exponent': text, 'k_relation': relation})


def runs(bound, record):
    return s.qualifies_for_run(s.parse_body(body(bound)), record)


OPEN = [('open', '1/2', 'strict-upper-bound', None)]
RATE = [('c6', '1/2', 'strict-upper-bound', {'rate_constant': '6'})]


class DftKFormTests(unittest.TestCase):
    def test_spelling(self):
        for bound, k in [('loglogpow:3', (3, False)), ('loglogpow:5/2+', (Fraction(5, 2), True)), ('loglogpow:0+', (0, True)),
                         ('loglogpow:7/3', (Fraction(7, 3), False)), ('loglogpow:' + '9' * 40 + '+', (int('9' * 40), True)),
                         ('loglogpow:1/' + '9' * 40, (Fraction(1, int('9' * 40)), False))]:
            sub = s.parse_body(body(bound))
            self.assertEqual(sub['bound'], bound)
            self.assertEqual(s.dft_k(sub), k)
        for bound in ['loglogpow:0', 'loglogpow:-1', 'loglogpow:-1+', 'loglogpow:10/4', 'loglogpow:5/2++', 'loglogpow:+',
                      'loglogpow:', 'loglogpow:2.5', 'loglogpow:2.5+', 'loglogpow: 3', 'loglogpow:3 +', 'loglogpow :3',
                      'LOGLOGPOW:3', 'loglogpow:0/1+', 'loglogpow:00+', 'loglogpow:03', 'loglogpow:6/1', 'loglogpow:3/0',
                      'loglogpow:+3', 'loglogpow:3+e', 'loglogpow:' + '9' * 41, 'loglogpow:3,', 'loglogpow:5/2+ ']:
            with self.assertRaises(ValueError, msg=bound):
                s.parse_body(body(bound))
        for problem in ['3sum', 'apsp', 'catalan', 'heilbronn-triangle', '3sat', 'directed-sssp', 'contingency-tables']:
            with self.assertRaises(ValueError, msg=problem):
                s.parse_body(body('loglogpow:3', problem))
        with self.assertRaises(ValueError):
            s.validate_submission(dict(s.parse_body(body('loglogpow:3')), entrypoint='dft233'))
        # The rate form is unchanged and is not a k bound.
        self.assertIsNone(s.dft_k(s.parse_body(body('sqrtloglog:168/25'))))
        self.assertIsNone(s.dft_rate(s.parse_body(body('loglogpow:3'))))
        form = (ROOT / '.github/ISSUE_TEMPLATE/lean-submission.yml').read_text()
        self.assertIn('(dft k: loglogpow:K, or loglogpow:K+ for every K+e, such as loglogpow:5/2+)', form)

    def test_the_targets_byte_for_byte(self):
        base = (ROOT / 'challenges/dft/UniformFourier233.lean').read_text()
        self.assertEqual(s.challenge_source(s.parse_body(body('loglogpow:3'))), base + HEADER + ATTAINED_3)
        self.assertEqual(s.challenge_source(s.parse_body(body('loglogpow:5/2+'))), base + HEADER + ENDPOINT_5_2)
        self.assertIn('^ ((0 : ℝ) / 1 + e)) := by', s.challenge_source(s.parse_body(body('loglogpow:0+'))))
        self.assertIn('^ ((7 : ℝ) / 3)) := by', s.challenge_source(s.parse_body(body('loglogpow:7/3'))))
        # Same profile as every dft bound: no new challenge file, toolchain or theorem.
        sub = s.parse_body(body('loglogpow:5/2+'))
        self.assertEqual(s.make_request(sub), dict(s.make_request(s.parse_body(body('1/1000'))), direct_submission=sub))


class DftKGateTests(unittest.TestCase):
    """Nil, ask 811868e2 (2026-12-16): the gate key is the EXACT K; 4 decimals are for display only. Key order as the
    site's dft_key: k (2) > C (1) > none (0); a smaller K; at an equal K, attained before endpoint."""

    def test_k_runs_above_rate_and_open_rows(self):
        for rows in [OPEN, OPEN + RATE]:
            record = gate(rows)
            self.assertNotIn('k_exponent', record)
            for bound in ['loglogpow:3', 'loglogpow:' + '9' * 40 + '+', 'loglogpow:0+']:
                self.assertTrue(runs(bound, record), bound)
        # An attained 1/2 Lean Verified row is better than every k row.
        record = gate(OPEN + [('attained', '1/2', 'attained', None), ('k1', *k('1', 'attained'))])
        self.assertEqual((record['leader_ids'], record['score_relation']), (['attained'], 'attained'))
        self.assertNotIn('k_exponent', record)
        self.assertFalse(runs('loglogpow:0+', record))

    def test_k_leader(self):
        record = gate(OPEN + RATE + [('k3', *k('3', 'attained')), ('k52e', *k('5/2', 'endpoint')), ('k4', *k('4', 'attained'))])
        self.assertEqual((record['score'], record['score_relation'], record['leader_ids'], record['k_exponent'], record['k_relation']),
                         ('1/2', 'strict-upper-bound', ['k52e'], '5/2', 'endpoint'))
        self.assertNotIn('rate_constant', record)
        # A smaller K runs; at K = 5/2 attained beats endpoint; a tie with a Lean Verified leader and a larger K do not.
        for bound, expect in [('loglogpow:5/2', True), ('loglogpow:5/2+', False), ('loglogpow:12/5+', True),
                              ('loglogpow:3', False), ('loglogpow:0+', True), ('sqrtloglog:1/1000', False), ('1/2', True),
                              ('499/1000', False)]:
            self.assertEqual(runs(bound, record), expect, bound)
        self.assertTrue(runs('loglogpow:5/2+', dict(record, any_lean_verified_at_bound=False)))
        # Attained leads endpoint at an equal K; equal rows lead together.
        record = gate(OPEN + [('e', *k('5/2', 'endpoint')), ('a', *k('5/2', 'attained')), ('b', *k('5/2', 'attained'))])
        self.assertEqual((record['leader_ids'], record['k_relation']), (['a', 'b'], 'attained'))
        self.assertFalse(runs('loglogpow:5/2', record))
        self.assertFalse(runs('loglogpow:5/2+', record))

    def test_the_key_is_k_exact(self):
        # No rounding: an endpoint 2.00001 is better than an attained 2.0001 (Lead, 2026-12-16), and K values that agree
        # to 4 or more decimals are not a tie.
        record = gate(OPEN + [('a20001', *k(str(Fraction('2.0001')), 'attained')), ('e200001', *k(str(Fraction('2.00001')), 'endpoint'))])
        self.assertEqual((record['leader_ids'], record['k_exponent'], record['k_relation']),
                         (['e200001'], str(Fraction('2.00001')), 'endpoint'))
        big = '9' * 39 + '7/' + '7' * 39 + '9'
        record = gate(OPEN + [('big', *k(big, 'attained'))])
        self.assertEqual(record['k_exponent'], big)
        for bound, expect in [(big, False), (big + '+', False), ('9' * 39 + '4/' + '7' * 39 + '9', True)]:
            self.assertEqual(runs('loglogpow:' + bound, record), expect, bound)

    def test_bad_k_row_on_the_board_fails(self):
        for third in [{'k_exponent': '0', 'k_relation': 'attained'}, {'k_exponent': '10/4', 'k_relation': 'attained'},
                      {'k_exponent': '5/2', 'k_relation': 'open'}, {'k_exponent': '5/2'}, {'k_relation': 'attained'},
                      {'k_exponent': '5/2+', 'k_relation': 'endpoint'}, {'k_exponent': 3, 'k_relation': 'attained'},
                      {'k_exponent': '2.5', 'k_relation': 'attained'}, {'k_exponent': '-1', 'k_relation': 'endpoint'},
                      {'k_exponent': '3', 'k_relation': 'attained', 'rate_constant': '6'}]:
            with self.assertRaises(ValueError, msg=str(third)):
                gate([('bad', '1/2', 'strict-upper-bound', third)])
        self.assertEqual(gate([('zero', *k('0', 'endpoint'))])['k_exponent'], '0')


if __name__ == '__main__':
    unittest.main()
