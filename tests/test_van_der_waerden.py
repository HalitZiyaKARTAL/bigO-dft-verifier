"""Van der Waerden numbers: the closed maintainer profile for OpenAI's own solution (Lead, 2026-11-06, task 55f01df6).
OpenAI's lean/ComparatorChallenges/QuantitativeVanDerWaerden.lean at 1581d4cb, byte for byte, with one target,
OAI.QuantitativeVanDerWaerden.uniform_lower_bound (W_r(k) > k^{k floor(log2 r)/100000}), on our default pins (Lean v4.34.1,
Mathlib d13f23b7), which are also theirs. Closed: only a maintainer dispatch of verify.yml runs it.

The direct route of the board (verifier #259, Lead 2026-12-08) has its own trusted statement,
challenges/other-van-der-waerden/Statement.lean: the same definitions, byte for byte, with the coefficient as a
parameter (BigOSpeedrun.VanDerWaerden.Bound) and without OpenAI's theorem, whose proof there is `sorry`.
DirectRouteTests below is the standing check that both parts still match the pinned upstream file."""
from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'scripts'))
import submissions as s
import verifier as v


def body(bound='47/400'):
    return ('### Problem\n\nvan-der-waerden\n\n### Repository URL\n\nhttps://github.com/mvp593/math\n\n'
            f'### Commit SHA\n\n{"a" * 40}\n\n### Bound\n\n{bound}\n')

PROFILE = json.loads((v.ROOT / 'profiles/van-der-waerden.json').read_text())
PROVENANCE = json.loads((v.ROOT / 'challenges/van-der-waerden/provenance.json').read_text())
FOLDER = v.ROOT / 'challenges/van-der-waerden'
TARGET = 'OAI.QuantitativeVanDerWaerden.uniform_lower_bound'
REQUEST = {'repo_url': 'https://github.com/openai/math',
           'commit': '1581d4cbdd69a0faf34b2089614fe2a814316a6a',
           'challenge_file': 'challenges/van-der-waerden/Challenge.lean',
           'theorem_names': TARGET,
           'lean_toolchain': 'leanprover/lean4:v4.34.1'}


def git_blob(path):
    data = path.read_bytes()
    return hashlib.sha1(b'blob %d\0' % len(data) + data).hexdigest()


class FrozenFilesTests(unittest.TestCase):
    def test_challenge_and_license_are_the_upstream_bytes(self):
        challenge = v.ROOT / PROFILE['challenge_file']
        self.assertEqual(v.digest(challenge), PROFILE['challenge_sha256'])
        self.assertEqual(v.digest(challenge), PROVENANCE['sha256'])
        self.assertEqual(git_blob(challenge), PROVENANCE['git_blob'])
        self.assertEqual(git_blob(FOLDER / 'LICENSE'), PROVENANCE['license_git_blob'])
        self.assertEqual(PROVENANCE['source_commit'], PROFILE['upstream_commit'])
        self.assertEqual(PROVENANCE['source_commit'], REQUEST['commit'])

    def test_the_target_is_the_uniform_bound_at_one_over_100000(self):
        text = (v.ROOT / PROFILE['challenge_file']).read_text()
        self.assertIn('theorem uniform_lower_bound :\n    ∃ K : ℕ, ∀ k ≥ K, ∀ r ≥ 2,\n'
                      '      (k : ℝ) ^ ((1 / 100000 : ℝ) * k * (Nat.log 2 r : ℝ)) < (W r k : ℝ) := by\n  sorry', text)
        self.assertIn('noncomputable def W (r k : ℕ) : ℕ :=\n  sInf {N : ℕ | 0 < N ∧ IsRamsey (Fin r) k N}', text)
        self.assertIn('def MonoAP {α : Type u} (c : ℕ → α) (k a d : ℕ) : Prop :=\n  ∀ j < k, c (a + j * d) = c a', text)
        self.assertIn('def HasMonoAP {α : Type u} (c : ℕ → α) (k N : ℕ) : Prop :=\n'
                      '  ∃ a d, 0 < d ∧ a + (k - 1) * d < N ∧ MonoAP c k a d', text)
        # One theorem, no structure (Comparator #68 needs a structure), Mathlib only.
        self.assertEqual(text.count('theorem '), 1)
        self.assertNotIn('structure ', text)
        self.assertEqual([line for line in text.splitlines() if line.startswith('import')], ['import Mathlib'])
        self.assertEqual(PROFILE['theorem_names'], [TARGET])
        self.assertEqual(set(PROFILE['permitted_axioms']), set(v.AXIOMS))
        self.assertEqual(PROFILE['bound'], '1/100000')

    def test_default_pins_and_tools(self):
        self.assertEqual(PROFILE['lean_toolchain'], 'leanprover/lean4:v4.34.1')
        self.assertEqual(PROFILE['manifest_file'], 'profiles/lake-manifest.json')
        self.assertEqual(PROFILE['tools_file'], 'profiles/tools.json')
        revs = {p['name']: p['rev'] for p in json.loads((v.ROOT / PROFILE['manifest_file']).read_text())['packages']}
        self.assertEqual(revs['mathlib'], PROVENANCE['mathlib'])
        self.assertNotIn('solution_dependencies', PROFILE)
        self.assertNotIn('auto_implicit', PROFILE)


class RequestTests(unittest.TestCase):
    def test_the_maintainer_request_selects_this_profile(self):
        profile, names = v.validate_request(dict(REQUEST))
        self.assertEqual(profile, PROFILE)
        self.assertEqual(names, [TARGET])

    def test_other_toolchains_and_names_are_refused(self):
        for toolchain in ['leanprover/lean4:v4.33.1', 'leanprover/lean4:v4.35.0']:
            with self.assertRaisesRegex(ValueError, 'toolchain'):
                v.validate_request(dict(REQUEST, lean_toolchain=toolchain))
        # The other theorems of their Main.lean are not targets.
        for name in ['OAI.QuantitativeVanDerWaerden.uniform_lower_bound_floor',
                     'OAI.QuantitativeVanDerWaerden.exists_uniform_lower_bound', 'Race.bound']:
            with self.assertRaisesRegex(ValueError, 'theorem_names'):
                v.validate_request(dict(REQUEST, theorem_names=name))

    def test_the_maintainer_profile_is_not_the_direct_profile(self):
        # The direct profile has its own statement file and the Race.bound target; this one stays maintainer-only.
        direct = json.loads((v.ROOT / 'profiles/direct.json').read_text())['van-der-waerden']
        self.assertNotEqual(direct['challenge_file'], PROFILE['challenge_file'])
        self.assertEqual(direct['theorem_names'], ['Race.bound'])


class PrepareTests(unittest.TestCase):
    def test_only_their_progression_coloring_folder_stages(self):
        files = {'README.md': 'outside the folder',
                 'lean/OAI.lean': 'theorem untrusted : False := sorry\n',
                 'lean/OAI/Analysis/Other.lean': 'theorem untrusted : False := sorry\n',
                 'lean/ComparatorChallenges/QuantitativeVanDerWaerden.lean': 'theorem untrusted : False := sorry\n',
                 'lean/OAI/Combinatorics/ProgressionColoring/Main.lean':
                     'import OAI.Combinatorics.ProgressionColoring.Model\n',
                 'lean/OAI/Combinatorics/ProgressionColoring/Model.lean': 'import Mathlib\n',
                 'lean/lakefile.lean': 'untrusted build file', 'lean/lake-manifest.json': '{}',
                 'lean/patches/x.patch': 'untrusted'}
        def clone(url, sha, dest, label, **kwargs):
            self.assertEqual((url, sha, label), (REQUEST['repo_url'], REQUEST['commit'], 'submission'))
            self.assertEqual(kwargs, {'sparse_paths': ['/lean/OAI/Combinatorics/ProgressionColoring/']})
            for name, data in files.items():
                p = dest / name; p.parent.mkdir(parents=True, exist_ok=True); p.write_text(data)
        def tree(args, **kwargs):
            root = Path(args[2])
            return b''.join(f'100644 blob {"a"*40}\t{p.relative_to(root)}\0'.encode()
                            for p in root.rglob('*') if p.is_file())
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp); event = root / 'event.json'; event.write_text(json.dumps({'inputs': REQUEST}))
            with patch.object(v, 'ART', root / 'artifacts'), patch.object(v, 'WORK', root / 'work'), \
                 patch.object(v, 'command'), patch.object(v, 'clone', side_effect=clone), \
                 patch.object(v.subprocess, 'check_output', side_effect=tree), \
                 patch.dict(os.environ, GITHUB_EVENT_PATH=str(event), BOS_REQUEST_PATH=str(event), BOS_SPLIT=''):
                v.prepare()
                hashes = json.loads((root / 'artifacts/source-sha256.json').read_text())
                self.assertEqual(set(hashes), {'OAI/Combinatorics/ProgressionColoring/Main.lean',
                                               'OAI/Combinatorics/ProgressionColoring/Model.lean'})
                stage = root / 'work/stage'
                self.assertEqual((stage / 'VerifierChallenge.lean').read_bytes(), (v.ROOT / PROFILE['challenge_file']).read_bytes())
                self.assertEqual((stage / 'lean-toolchain').read_text(), 'leanprover/lean4:v4.34.1\n')
                control = json.loads((root / 'work/control/lean.json').read_text())
                self.assertEqual((control['challenge_module'], control['solution_module'], control['theorem_names']),
                                 ('VerifierChallenge', 'OAI.Combinatorics.ProgressionColoring.Main', [TARGET]))


DIRECT = json.loads((v.ROOT / 'profiles/direct.json').read_text())['van-der-waerden']
DIRECT_FOLDER = v.ROOT / 'challenges/other-van-der-waerden'
DIRECT_PROVENANCE = json.loads((DIRECT_FOLDER / 'provenance.json').read_text())
# The definitions of the upstream file: everything up to and including the `open Filter` line after W.
UPSTREAM = (FOLDER / 'Challenge.lean').read_text()
DEFINITIONS = UPSTREAM[:UPSTREAM.index('open Filter\n') + len('open Filter\n')]
# The right-hand side of OpenAI's theorem, which Validation.lean's control copies.
PUBLISHED = UPSTREAM[UPSTREAM.index('theorem uniform_lower_bound :') + len('theorem uniform_lower_bound :'):UPSTREAM.index(':= by')]


class DirectRouteTests(unittest.TestCase):
    """Reviewer, 2026-12-06, item (b): a standing check, not a one-time read. The upstream file is in this repository
    byte for byte (FrozenFilesTests pins it to openai/math 1581d4cb), so no network is needed: an edit of our statement,
    of the control, or a new upstream pin that moves either, fails here."""

    def test_the_definitions_are_the_pinned_upstream_definitions(self):
        statement = (DIRECT_FOLDER / 'Statement.lean').read_text()
        self.assertTrue(statement.startswith(DEFINITIONS))
        self.assertEqual(DIRECT_PROVENANCE['commit'], PROFILE['upstream_commit'])
        self.assertEqual(DIRECT_PROVENANCE['files'][0]['bytes'], len(DEFINITIONS.encode()))
        self.assertEqual(hashlib.sha256(DEFINITIONS.encode()).hexdigest(), DIRECT_PROVENANCE['files'][0]['part_sha256'])
        self.assertEqual(hashlib.sha256(UPSTREAM.encode()).hexdigest(), DIRECT_PROVENANCE['files'][0]['original_sha256'])

    def test_the_control_right_hand_side_is_the_published_theorem(self):
        # bound_iff_challenge is the control to OpenAI's published statement: its right-hand side must stay their text.
        validation = (DIRECT_FOLDER / 'Validation.lean').read_text()
        self.assertIn('theorem bound_iff_challenge :\n    Bound (1 / 100000) ↔ ∃ K : ℕ,' + PUBLISHED.split('∃ K : ℕ,', 1)[1].rstrip() + ' := by',
                      validation)
        self.assertTrue(validation.startswith('import Statement\n'))
        self.assertNotIn('sorry', validation)
        for name in ['bound_iff_challenge', 'bound_mono']:
            self.assertIn(f'#print axioms BigOSpeedrun.VanDerWaerden.{name}', validation)

    def test_the_trusted_statement_adds_only_the_parameterization(self):
        statement = (DIRECT_FOLDER / 'Statement.lean').read_text()
        self.assertEqual(statement[len(DEFINITIONS):].count('def '), 1)
        self.assertIn('def Bound (c : ℚ) : Prop :=\n  ∃ K : ℕ, ∀ k ≥ K, ∀ r ≥ 2,\n'
                      '    (k : ℝ) ^ ((c : ℝ) * k * (Nat.log 2 r : ℝ)) < (W r k : ℝ)', statement)
        # The parameter sits where OpenAI's literal sits: the two inequality lines differ only in the coefficient.
        ours = next(line for line in statement.splitlines() if '(k : ℝ) ^' in line)
        theirs = next(line for line in PUBLISHED.splitlines() if '(k : ℝ) ^' in line)
        self.assertEqual(ours.strip().replace('(c : ℝ)', '(1 / 100000 : ℝ)'), theirs.strip())
        # No theorem and no `sorry` in the trusted file: a `sorry` would put sorryAx in every submission's audit.
        self.assertEqual([line for line in statement.splitlines() if line.startswith(('theorem ', 'lemma ', 'example'))], [])
        self.assertNotIn('sorry', statement)
        self.assertEqual([line for line in statement.splitlines() if line.startswith('import')], ['import Mathlib'])
        self.assertNotIn('private', statement)
        self.assertNotIn('set_option', statement)

    def test_the_direct_profile_pins_that_statement(self):
        self.assertEqual(DIRECT['challenge_file'], 'challenges/other-van-der-waerden/Statement.lean')
        self.assertEqual(DIRECT['challenge_sha256'], v.digest(v.ROOT / DIRECT['challenge_file']))
        self.assertEqual(DIRECT['challenge_sha256'], DIRECT_PROVENANCE['local_sha256'])
        self.assertEqual((DIRECT['lean_toolchain'], DIRECT['manifest_file'], DIRECT['tools_file']),
                         ('leanprover/lean4:v4.34.1', 'profiles/lake-manifest.json', 'profiles/tools.json'))
        self.assertEqual((DIRECT['solution_module'], DIRECT['source_roots']), ('Submission', ['Submission']))
        self.assertEqual((DIRECT['bound_kind'], DIRECT['maximum']), ('coefficient', '1000'))
        # OpenAI's lakefile and ours both set autoImplicit = false: the profile keeps the default.
        self.assertNotIn('source_lean_options', DIRECT)
        self.assertNotIn('runner', DIRECT)

    def test_the_target_and_the_gates(self):
        sub = s.parse_body(body())
        self.assertEqual(sub['bound'], '47/400')
        source = s.challenge_source(sub)
        self.assertTrue(source.startswith((DIRECT_FOLDER / 'Statement.lean').read_text()))
        self.assertTrue(source.endswith('theorem Race.bound : BigOSpeedrun.VanDerWaerden.Bound ((47 : ℚ) / 400) := by\n  sorry\n'))
        self.assertTrue(s.challenge_source(dict(sub, bound='1/9')).endswith('Bound ((1 : ℚ) / 9) := by\n  sorry\n'))
        # A larger coefficient is better, and the board has no Lean Verified row yet, so every positive c runs.
        self.assertIn('van-der-waerden', s.HIGHER)
        self.assertIn('van-der-waerden', s.OTHER)
        self.assertEqual(s.range_end('van-der-waerden'), Fraction(0))
        self.assertEqual(s.bound_digits('van-der-waerden'), 1300)
        self.assertEqual(s.MODEL_IDS['van-der-waerden'], 'other/van-der-waerden')
        self.assertEqual(s.BOARDS['van-der-waerden'], ('Van der Waerden numbers', 'other/van-der-waerden'))

    def test_zero_negative_and_unreduced_coefficients_are_refused(self):
        # Lead and Reviewer, 2026-12-08: c > 0 strictly (Bound 0 is the trivial 1 < W r k), an exact reduced rational,
        # and no upper gate below the profile range.
        with self.assertRaisesRegex(ValueError, 'must be positive'):
            s.parse_body(body('0'))
        self.assertIn('the trivial 1 < W r k', s.ZERO_NOTE['van-der-waerden'])
        for bad in ['-1', '-1/8', '0.125', '1/0', '47 / 400']:
            with self.assertRaisesRegex(ValueError, 'bound must be an integer or a fraction'):
                s.parse_body(body(bad))
        for unreduced in ['2/8', '0/1', '94/800']:
            with self.assertRaisesRegex(ValueError, 'reduced exact rational'):
                s.parse_body(body(unreduced))
        with self.assertRaisesRegex(ValueError, 'outside the problem range'):
            s.parse_body(body('1001'))
        # The smoke path may read 0 (as Heilbronn), the public form may not.
        self.assertEqual(s.parse_body(body('47/400'), smoke=True)['bound'], '47/400')

    def test_the_route_is_open_after_its_smoke_passed(self):
        # Smoke #266 (run 48172588917) passed; M1 #267 (run 48177087186) and M2 #268 (run 48181455306) were refused with
        # statement_mismatch.
        self.assertNotIn('van-der-waerden', s.CLOSED)
        options = (v.ROOT / '.github/ISSUE_TEMPLATE/lean-submission.yml').read_text().split('options: [')[1].split(']')[0]
        self.assertIn('van-der-waerden', [name.strip() for name in options.split(',')])


if __name__ == '__main__':
    unittest.main()
