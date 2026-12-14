"""Exact DFT rate rows (Nil, Ask 97536155, 2026-12-02; verifier#237): the bound "sqrtloglog:C" (submissions.RATE)."""
from fractions import Fraction
import json
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'scripts'))
import submissions as s

ISSUE = 'https://github.com/bigospeedrun/verifier/issues/42'
# The target of challenges/dft/Quant237.lean (branch measure/dft-quant-237, b8246e77), after its comment line: the
# statement that run 46785611468 checked for verifier#237.
QUANT237_TARGET = '''open OAI.PowerSaving Filter Asymptotics

theorem Race.bound :
    ∃ order solve W, DFTProgram order solve W ∧
      (fun n : ℕ => (W n : ℝ)) =O[atTop]
        (fun n : ℕ => (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) *
          Real.exp (((168 : ℝ) / 25) * Real.sqrt (Real.log (Real.log (n : ℝ))))) := by
  sorry
'''


def body(bound, problem='dft'):
    return f'### Problem\n\n{problem}\n\n### Repository URL\n\nhttps://github.com/example/proof\n\n### Commit SHA\n\n{"1" * 40}\n\n### Bound\n\n{bound}\n'


def board(rows):
    """A dft board: rows (id, score, relation, rate_constant or None), all Lean Verified."""
    records, meta = [], {}
    for rid, score, relation, rate in rows:
        r = {'id': rid, 'score': score, 'score_relation': relation, 'submission_url': f'https://example.org/{rid}',
             'rerun_status': {'state': 'passed', 'receipt_path': f'sources/{rid}.json'}}
        if rate is not None:
            r['rate_constant'] = rate
        records.append(r); meta[rid] = {'site_tier': 'verified'}
    return {'problem_id': s.MODEL_IDS['dft'], 'records': records, 'record_metadata': meta}


def gate(rows):
    with patch.object(s, 'site_snapshot', return_value=('a' * 40, json.dumps(board(rows)).encode())):
        return s.current_record('dft', ISSUE)


OPEN = [('halit-dft-routeb-228', '1/2', 'strict-upper-bound', None), ('ananasclassic-dft-frontier223', '1/2', 'strict-upper-bound', None)]


class DftRateTests(unittest.TestCase):
    def test_spelling(self):
        for bound in ['sqrtloglog:168/25', 'sqrtloglog:6', 'sqrtloglog:1/3', 'sqrtloglog:' + '9' * 40]:
            self.assertEqual(s.parse_body(body(bound))['bound'], bound)
        for bound in ['sqrtloglog:0', 'sqrtloglog:-1', 'sqrtloglog:336/50', 'sqrtloglog:6/1', 'sqrtloglog:6.72',
                      'sqrtloglog: 168/25', 'sqrtloglog:168 / 25', 'sqrtloglog :6', 'sqrtloglog:', 'SQRTLOGLOG:6',
                      'sqrtloglog:0/5', 'sqrtloglog:06', 'sqrtloglog:' + '9' * 41, 'sqrtloglog:6/0']:
            with self.assertRaises(ValueError, msg=bound):
                s.parse_body(body(bound))
        for problem in ['3sum', 'apsp', 'catalan', 'heilbronn-triangle', '3sat', 'directed-sssp']:
            with self.assertRaises(ValueError, msg=problem):
                s.parse_body(body('sqrtloglog:6', problem))
        with self.assertRaises(ValueError):
            s.validate_submission(dict(s.parse_body(body('sqrtloglog:6')), entrypoint='dft233'))
        form = (ROOT / '.github/ISSUE_TEMPLATE/lean-submission.yml').read_text()
        self.assertIn('(dft rate: sqrtloglog:C, such as sqrtloglog:168/25)', form)

    def test_challenge_is_the_quant237_statement(self):
        sub = s.parse_body(body('sqrtloglog:168/25'))
        base = (ROOT / 'challenges/dft/UniformFourier233.lean').read_text()
        source = s.challenge_source(sub)
        self.assertEqual(source, base + '\n-- Big O Speedrun exact-bound target; generated from validated integers.\n' + QUANT237_TARGET)
        # Same profile as every dft bound: no new challenge file, toolchain or theorem.
        self.assertEqual(s.make_request(sub), dict(s.make_request(s.parse_body(body('1/1000'))), direct_submission=sub))
        self.assertIn('Real.exp (((6 : ℝ) / 1) * ', s.challenge_source(s.parse_body(body('sqrtloglog:6'))))

    def test_gate_order(self):
        # Today's Lean Verified leaders are open 1/2 rows: a rate row runs above them.
        record = gate(OPEN)
        self.assertNotIn('rate_constant', record)
        self.assertTrue(s.qualifies_for_run(s.parse_body(body('sqrtloglog:168/25')), record))
        # No run against an attained 1/2 Lean Verified row.
        record = gate(OPEN + [('attained', '1/2', 'attained', None), ('rate', '1/2', 'strict-upper-bound', '6')])
        self.assertEqual((record['leader_ids'], record['score_relation']), (['attained'], 'attained'))
        self.assertNotIn('rate_constant', record)
        self.assertFalse(s.qualifies_for_run(s.parse_body(body('sqrtloglog:1/1000')), record))
        # A rate leader: a smaller C runs; an equal C with a Lean Verified leader and a larger C do not.
        record = gate(OPEN + [('c6', '1/2', 'strict-upper-bound', '6'), ('c672', '1/2', 'strict-upper-bound', '168/25')])
        self.assertEqual((record['score'], record['score_relation'], record['leader_ids'], record['rate_constant']),
                         ('1/2', 'strict-upper-bound', ['c6'], '6'))
        self.assertTrue(s.qualifies_for_run(s.parse_body(body('sqrtloglog:59/10')), record))
        self.assertFalse(s.qualifies_for_run(s.parse_body(body('sqrtloglog:6')), record))
        self.assertTrue(s.qualifies_for_run(s.parse_body(body('sqrtloglog:6')), dict(record, any_lean_verified_at_bound=False)))
        self.assertFalse(s.qualifies_for_run(s.parse_body(body('sqrtloglog:168/25')), record))
        # A saving below 1/2 does not beat a rate row; an attained 1/2 does.
        self.assertFalse(s.qualifies_for_run(s.parse_body(body('499/1000')), record))
        self.assertTrue(s.qualifies_for_run(s.parse_body(body('1/2')), record))
        # Equal C on two rows: both lead.
        self.assertEqual(gate(OPEN + [('a', '1/2', 'strict-upper-bound', '6'), ('b', '1/2', 'strict-upper-bound', '6')])['leader_ids'], ['a', 'b'])

    def test_the_key_is_c_rounded_up_to_4_decimals(self):
        # Nil, Ask 4e460e8c (2026-12-02): rank by C rounded up to 4 decimals; an equal rounded C is a tie.
        c239, c6595, c6594 = str(Fraction('6.59549558657')), str(Fraction('6.5955')), str(Fraction('6.5954'))
        self.assertEqual([s.rate_rounded(Fraction(c)) for c in [c239, c6595, c6594, '168/25', '6']],
                         [Fraction('6.5955'), Fraction('6.5955'), Fraction('6.5954'), Fraction('6.72'), Fraction(6)])
        self.assertEqual(s.rate_rounded(Fraction(1, 30000)), Fraction(1, 10000))  # a positive C never rounds to 0
        # Reviewer parity vectors: exact rationals (Fraction.__ceil__ is integer arithmetic, no float), also at 40 digits.
        for c, key in [('168/25', '168/25'), ('6595499999/1000000000', '13191/2000'), ('32977/5000', '32977/5000'),
                       ('1/1024', '1/1000'), ('9' * 39 + '7/' + '7' * 39 + '9', '12858/10000'), ('1' * 40, '1' * 40)]:
            self.assertEqual(s.rate_rounded(s.rate_constant(c)), Fraction(key), c)
        # Tied rows lead together; the record gives the rounded C.
        record = gate(OPEN + [('r239', '1/2', 'strict-upper-bound', c239), ('r6595', '1/2', 'strict-upper-bound', c6595),
                              ('r238', '1/2', 'strict-upper-bound', '168/25')])
        self.assertEqual((record['leader_ids'], record['rate_constant']), (['r239', 'r6595'], str(Fraction('6.5955'))))
        # An equal rounded C against a Lean Verified leader does not run; a smaller rounded C does.
        for bound, runs in [(c239, False), (c6595, False), (str(Fraction('6.59541')), False), (c6594, True),
                            (str(Fraction('6.59539')), True), ('168/25', False)]:
            self.assertEqual(s.qualifies_for_run(s.parse_body(body('sqrtloglog:' + bound)), record), runs, bound)
        # Today's rows: 239 (6.5955) leads 238 (6.7200).
        self.assertEqual(gate(OPEN + [('r239', '1/2', 'strict-upper-bound', c239), ('r238', '1/2', 'strict-upper-bound', '168/25')])['leader_ids'], ['r239'])

    def test_bad_rate_constant_on_the_board_fails(self):
        for rate in ['0', '336/50', '6.72', 6]:
            with self.assertRaises(ValueError, msg=rate):
                gate([('bad', '1/2', 'strict-upper-bound', rate)])


if __name__ == '__main__':
    unittest.main()
