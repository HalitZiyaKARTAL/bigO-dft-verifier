"""Zeta zeros on the critical line: the upstream rerun profile (Lead, 2026-11-05, task 5caf7b44). Anthropic's
zeta23/Challenge.lean, byte for byte, with one target, montgomery_taylor_simple_on_critical_line_mult_cumulative
(kappa* >= 2 - 1/cMT = 3/2 - cot(1/sqrt 2)/sqrt 2), on their pins Lean v4.33.0-rc2 and Mathlib 51e6992e. Closed: only a
maintainer dispatch of verify.yml runs it; the issue and PR routes do not list the problem.

The direct route of the board (verifier #264, Lead 2026-12-09) has its own trusted statement,
challenges/other-critical-line-zeros/Statement.lean: the same definition layer, byte for byte, with the constant as a
parameter (BigOSpeedrun.CriticalLineZeros.Bound) and without Anthropic's seventeen theorems, whose proofs there are
`sorry`. DirectRouteTests below is the standing check that both parts still match the pinned upstream file."""
from decimal import Decimal, getcontext
from fractions import Fraction
import hashlib
import json
import os
import re
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'scripts'))
import submissions as s
import verifier as v

PROFILE = json.loads((v.ROOT / 'profiles/critical-line-zeros.json').read_text())
PROVENANCE = json.loads((v.ROOT / 'challenges/critical-line-zeros/provenance.json').read_text())
FOLDER = v.ROOT / 'challenges/critical-line-zeros'
MATHLIB = '51e6992efd06126df61a496bebf8f49482a4e129'
TARGET = 'montgomery_taylor_simple_on_critical_line_mult_cumulative'
REQUEST = {'repo_url': 'https://github.com/anthropics/formal-math',
           'commit': '16a5ce41304fcdaea4e0be7c132e1c361dc26da5',
           'challenge_file': 'challenges/critical-line-zeros/Challenge.lean',
           'theorem_names': TARGET,
           'lean_toolchain': 'leanprover/lean4:v4.33.0-rc2'}


def git_blob(path):
    data = path.read_bytes()
    return hashlib.sha1(b'blob %d\0' % len(data) + data).hexdigest()


class FrozenFilesTests(unittest.TestCase):
    def test_challenge_license_notice_and_manifest_are_the_upstream_bytes(self):
        challenge = v.ROOT / PROFILE['challenge_file']
        self.assertEqual(v.digest(challenge), PROFILE['challenge_sha256'])
        self.assertEqual(v.digest(challenge), PROVENANCE['sha256'])
        self.assertEqual(git_blob(challenge), PROVENANCE['git_blob'])
        self.assertEqual(git_blob(FOLDER / 'LICENSE'), PROVENANCE['license_git_blob'])
        self.assertEqual(git_blob(FOLDER / 'NOTICE'), PROVENANCE['notice_git_blob'])
        self.assertEqual(git_blob(v.ROOT / PROFILE['manifest_file']), PROVENANCE['manifest_git_blob'])
        self.assertEqual(PROVENANCE['source_commit'], PROFILE['upstream_commit'])
        self.assertEqual(PROVENANCE['source_commit'], REQUEST['commit'])

    def test_the_target_is_the_cumulative_simple_theorem_with_the_constant_cMT(self):
        text = (v.ROOT / PROFILE['challenge_file']).read_text()
        self.assertIn(f'theorem {TARGET} :\n    ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀, (2 - 1 / cMT - ε) * (Ncount 0 T : ℝ) '
                      '≤ N0simple 0 T := by\n  sorry', text)
        self.assertIn('def cMT : ℝ :=\n  Real.sqrt 2 * Real.tan (1 / Real.sqrt 2) / '
                      '(1 + 1 / Real.sqrt 2 * Real.tan (1 / Real.sqrt 2))', text)
        self.assertIn('def Ncount (T₁ T₂ : ℝ) : ℕ := ∑ᶠ ρ ∈ zerosIn T₁ T₂, zeroMult ρ', text)
        self.assertIn('def N0simple (T₁ T₂ : ℝ) : ℕ := (zerosIn T₁ T₂ ∩ {ρ | ρ.re = 1 / 2} ∩ {ρ | zeroMult ρ = 1}).ncard',
                      text)
        # The trusted file imports Mathlib only.
        self.assertEqual([line for line in text.splitlines() if line.startswith('import')], ['import Mathlib'])
        self.assertEqual(PROFILE['theorem_names'], [TARGET])
        self.assertEqual(set(PROFILE['permitted_axioms']), set(v.AXIOMS))

    def test_two_minus_one_over_cMT_is_the_board_constant_H(self):
        # 1/cMT = (1 + t tan t)/(sqrt2 tan t) = cot(t)/sqrt2 + 1/2 at t = 1/sqrt2, so 2 - 1/cMT = 3/2 - cot(t)/sqrt2.
        getcontext().prec = 60
        t = 1 / Decimal(2).sqrt()
        def series(x, n, term):
            total = Decimal(0)
            while abs(term) > Decimal(10) ** -58:
                total += term; term *= -x * x / ((n + 1) * (n + 2)); n += 2
            return total
        sin, cos = series(t, 1, t), series(t, 0, Decimal(1))
        tan = sin / cos
        c_mt = Decimal(2).sqrt() * tan / (1 + t * tan)
        h = Decimal(3) / 2 - t * cos / sin
        self.assertLess(abs((2 - 1 / c_mt) - h), Decimal(10) ** -50)
        self.assertEqual(str(h)[:16], '0.67250070367941')

    def test_manifest_pins_their_mathlib_and_full_revisions(self):
        manifest = json.loads((v.ROOT / PROFILE['manifest_file']).read_text())
        revs = {p['name']: p['rev'] for p in manifest['packages']}
        self.assertEqual(revs['mathlib'], MATHLIB)
        self.assertTrue(all(v.SHA.fullmatch(r) for r in revs.values()))
        self.assertIn(f'rev = "{MATHLIB}"', v.lakefile(PROFILE['source_roots'], PROFILE['manifest_file']))

    def test_rc2_tools_change_only_comparator_and_lean4export(self):
        new = json.loads((v.ROOT / PROFILE['tools_file']).read_text())
        old = json.loads((v.ROOT / 'profiles/anthropic-tools.json').read_text())
        self.assertEqual({k for k in new if new[k] != old[k]}, {'comparator', 'lean4export'})
        # Comparator 7892797 (the merge of #65, fix #64) is the last comparator commit on Lean v4.33.0-rc2, and its
        # manifest pins lean4export 9fb131bb (tag v4.33.0-rc2). Their CI pin 57567492 is on v4.34.0-rc1 and does not
        # build with rc2 (run 41964266185, 2026-11-05: no Lean.Kernel.Environment.replay).
        self.assertEqual(new['comparator'], '789279735fe44c1c05dc54bb9f46ba4d9b8c7611')
        self.assertEqual(new['lean4export'], '9fb131bb100eb32ccf6836f14e4f8328d13b6792')


class RequestTests(unittest.TestCase):
    def test_the_maintainer_request_selects_this_profile(self):
        profile, names = v.validate_request(dict(REQUEST))
        self.assertEqual(profile, PROFILE)
        self.assertEqual(names, [TARGET])

    def test_other_toolchains_and_names_are_refused(self):
        for toolchain in ['leanprover/lean4:v4.33.1', 'leanprover/lean4:v4.34.1']:
            with self.assertRaisesRegex(ValueError, 'toolchain'):
                v.validate_request(dict(REQUEST, lean_toolchain=toolchain))
        # The other 16 theorems of the file are not targets: the dyadic form, 2/3, Dirichlet, and Race.bound.
        for name in ['montgomery_taylor_simple_on_critical_line_mult', 'two_thirds_simple_on_critical_line_cumulative',
                     'dirichlet_montgomery_taylor_simple_on_critical_line_mult', 'Race.bound']:
            with self.assertRaisesRegex(ValueError, 'theorem_names'):
                v.validate_request(dict(REQUEST, theorem_names=name))

    def test_the_maintainer_profile_is_not_the_direct_profile(self):
        # The direct profile has its own statement file and the Race.bound target; this one stays maintainer-only.
        direct = json.loads((v.ROOT / 'profiles/direct.json').read_text())['critical-line-zeros']
        self.assertNotEqual(direct['challenge_file'], PROFILE['challenge_file'])
        self.assertEqual(direct['theorem_names'], ['Race.bound'])

    def test_their_lean_default_auto_implicit(self):
        # Their lakefile leaves autoImplicit at Lean's default (true).
        self.assertIs(PROFILE['auto_implicit'], True)
        self.assertIn('autoImplicit = true', v.lakefile(PROFILE['source_roots'], PROFILE['manifest_file'], True))


class PrepareTests(unittest.TestCase):
    def test_their_folder_stages_without_their_challenge_or_build_files(self):
        files = {'README.md': 'outside the folder',
                 'eth/Other.lean': 'theorem untrusted : False := sorry\n',
                 'zeta23/Challenge.lean': 'theorem untrusted : False := sorry\n',
                 'zeta23/Solution.lean': 'import ChallengeDeps\nimport Zeta23.ThmD.Mult\n',
                 'zeta23/Solution/XiPrime.lean': 'import Mathlib\n',
                 'zeta23/ChallengeDeps.lean': 'import Mathlib\n',
                 'zeta23/Zeta23/ThmD/Mult.lean': 'import Zeta23.ThmD.Functional\n',
                 'zeta23/Zeta23/ThmD/Functional.lean': 'import Mathlib\n',
                 'zeta23/scripts/PrintAxioms.lean': 'theorem untrusted : False := sorry\n',
                 'zeta23/lakefile.toml': 'untrusted build file', 'zeta23/lake-manifest.json': '{}',
                 'zeta23/comparator.json': '{}',
                 # A submission-side copy of the statement never becomes the target.
                 'zeta23/VerifierChallenge.lean': f'theorem {TARGET} : True := trivial\n'}
        def clone(url, sha, dest, label, **kwargs):
            self.assertEqual((url, sha, label), (REQUEST['repo_url'], REQUEST['commit'], 'submission'))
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
                self.assertEqual(set(hashes), {'Solution.lean', 'Solution/XiPrime.lean', 'ChallengeDeps.lean',
                                               'Zeta23/ThmD/Mult.lean', 'Zeta23/ThmD/Functional.lean'})
                stage = root / 'work/stage'
                self.assertEqual((stage / 'VerifierChallenge.lean').read_bytes(), (v.ROOT / PROFILE['challenge_file']).read_bytes())
                self.assertEqual((stage / 'lean-toolchain').read_text(), 'leanprover/lean4:v4.33.0-rc2\n')
                self.assertEqual((stage / 'lake-manifest.json').read_bytes(), (v.ROOT / PROFILE['manifest_file']).read_bytes())
                self.assertIn(f'rev = "{MATHLIB}"', (stage / 'lakefile.toml').read_text())
                chains = json.loads((root / 'work/control/chains.json').read_text())
                self.assertEqual(sorted(m for chain in chains for m in chain),
                                 ['ChallengeDeps', 'Solution', 'Zeta23.ThmD.Functional', 'Zeta23.ThmD.Mult'])
                control = json.loads((root / 'work/control/lean.json').read_text())
                self.assertEqual((control['challenge_module'], control['solution_module'], control['theorem_names']),
                                 ('VerifierChallenge', 'Solution', [TARGET]))


def body(bound='19/27'):
    return ('### Problem\n\ncritical-line-zeros\n\n### Repository URL\n\nhttps://github.com/mvp593/math\n\n'
            f'### Commit SHA\n\n{"a" * 40}\n\n### Bound\n\n{bound}\n')


DIRECT = json.loads((v.ROOT / 'profiles/direct.json').read_text())['critical-line-zeros']
DIRECT_FOLDER = v.ROOT / 'challenges/other-critical-line-zeros'
DIRECT_PROVENANCE = json.loads((DIRECT_FOLDER / 'provenance.json').read_text())
# The definition layer of the upstream file: everything up to and including the `end end` that closes its sections.
UPSTREAM = (FOLDER / 'Challenge.lean').read_text()
DEFINITIONS = UPSTREAM[:UPSTREAM.index('end\nend\n') + len('end\nend\n')]
# The statement of Anthropic's theorem, which Bound parameterizes and Validation.lean's control copies.
PUBLISHED = UPSTREAM.split(f'theorem {TARGET} :\n    ', 1)[1].split(' := by', 1)[0]


class DirectRouteTests(unittest.TestCase):
    """Reviewer, 2026-12-09, item (b): a standing check, not a one-time read. The upstream file is in this repository
    byte for byte (FrozenFilesTests pins it to anthropics/formal-math 16a5ce41), so no network is needed: an edit of our
    statement, of the control, or a new upstream pin that moves either, fails here."""

    def test_the_definitions_are_the_pinned_upstream_definition_layer(self):
        statement = (DIRECT_FOLDER / 'Statement.lean').read_text()
        self.assertTrue(statement.startswith(DEFINITIONS))
        # The cut is after the whole definition layer and before the first theorem.
        self.assertIn('def cMT : ℝ :=', DEFINITIONS)
        self.assertNotIn('theorem ', DEFINITIONS.split('import Mathlib', 1)[1])
        self.assertEqual((len(DEFINITIONS), len(DEFINITIONS.encode())), (6749, 7294))
        self.assertEqual(DIRECT_PROVENANCE['commit'], PROFILE['upstream_commit'])
        self.assertEqual(DIRECT_PROVENANCE['files'][0]['bytes'], len(DEFINITIONS.encode()))
        self.assertEqual(hashlib.sha256(DEFINITIONS.encode()).hexdigest(), DIRECT_PROVENANCE['files'][0]['part_sha256'])
        self.assertEqual(hashlib.sha256(UPSTREAM.encode()).hexdigest(), DIRECT_PROVENANCE['files'][0]['original_sha256'])

    def test_the_control_left_hand_side_is_the_published_theorem(self):
        # challenge_iff_bound_below is the control to Anthropic's published statement: its left side must stay their text.
        validation = (DIRECT_FOLDER / 'Validation.lean').read_text()
        self.assertEqual(PUBLISHED, '∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀, (2 - 1 / cMT - ε) * (Ncount 0 T : ℝ) ≤ N0simple 0 T')
        self.assertIn('theorem challenge_iff_bound_below :\n    (' + PUBLISHED + ') ↔\n'
                      '      ∀ c : ℚ, (c : ℝ) < 2 - 1 / cMT → Bound c := by', validation)
        self.assertTrue(validation.startswith('import Statement\n'))
        self.assertNotIn('sorry', validation.split('-/', 1)[1])
        for name in ['challenge_iff_bound_below', 'bound_mono', 'bound_zero']:
            self.assertIn(f'#print axioms BigOSpeedrun.CriticalLineZeros.{name}', validation)

    def test_the_trusted_statement_adds_only_the_parameterization(self):
        statement = (DIRECT_FOLDER / 'Statement.lean').read_text()
        added = statement[len(DEFINITIONS):]
        self.assertEqual(added.count('def '), 1)
        self.assertIn('def Bound (c : ℚ) : Prop :=\n'
                      '  ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀, ((c : ℝ) - ε) * (Ncount 0 T : ℝ) ≤ N0simple 0 T', added)
        # The parameter sits where Anthropic's constant sits: the two statements differ only there.
        ours = next(line for line in added.splitlines() if '∀ ε > 0' in line).strip()
        self.assertEqual(ours.replace('((c : ℝ) - ε)', '(2 - 1 / cMT - ε)'), PUBLISHED)
        # No theorem and no `sorry` in the added part: a `sorry` would put sorryAx in every submission's audit. The
        # header comment is Anthropic's and names their `sorry`s; the code has none.
        self.assertEqual([line for line in statement.splitlines() if line.startswith(('theorem ', 'lemma ', 'example'))], [])
        self.assertNotIn('sorry', re.sub(r'/-.*?-/', '', added, flags=re.S))
        self.assertEqual([line for line in statement.splitlines() if line.startswith('import')], ['import Mathlib'])
        self.assertNotIn('private', statement)
        self.assertNotIn('set_option', statement)

    def test_the_direct_profile_pins_that_statement(self):
        self.assertEqual(DIRECT['challenge_file'], 'challenges/other-critical-line-zeros/Statement.lean')
        self.assertEqual(DIRECT['challenge_sha256'], v.digest(v.ROOT / DIRECT['challenge_file']))
        self.assertEqual(DIRECT['challenge_sha256'], DIRECT_PROVENANCE['local_sha256'])
        # Anthropic's pins, as the maintainer profile.
        self.assertEqual((DIRECT['lean_toolchain'], DIRECT['manifest_file'], DIRECT['tools_file']),
                         (PROFILE['lean_toolchain'], PROFILE['manifest_file'], PROFILE['tools_file']))
        self.assertEqual(DIRECT['upstream_commit'], PROFILE['upstream_commit'])
        self.assertEqual((DIRECT['solution_module'], DIRECT['source_roots']), ('Submission', ['Submission']))
        self.assertEqual((DIRECT['bound_kind'], DIRECT['maximum']), ('coefficient', '1'))
        # Split since the maintainer smoke #271 (run 48297613493): in one job the Lean unit built the 301 source chains one
        # after the other (16,611 s) and was then OOM-killed in the export/Comparator step (peak 15.03 GB). Split, the build
        # job runs one parallel Lake build and the check job only exports, compares and replays (docs/execution.md).
        self.assertEqual(DIRECT['runner'], 'github-split')
        # Smoke v2 (#271, run 48396510876): the split build passed (2 h 12 min), but the check job's Lean unit was
        # OOM-killed at 14.8 GB with the 16 GiB swap full, and nanoda at 4, 2 and 1 threads. So the check units get a
        # chain unit's swap (free /mnt less 10 GiB, up to 64 GiB). Only this profile has the key (Lead, 2026-12-09).
        self.assertIs(DIRECT['large_check_swap'], True)
        others = json.loads((v.ROOT / 'profiles/direct.json').read_text())
        # Lead, 2026-12-14 (verifier #327): the closed GRH measuring key is the second holder. It is not a race, it
        # measures a proof of the same size, and its check job needs the same swap.
        self.assertEqual([k for k, p in others.items() if 'large_check_swap' in p],
                         ['critical-line-zeros', 'grh-measure'])
        v.check_large_check_swap(DIRECT)
        submission = {'problem': 'critical-line-zeros'}
        self.assertEqual(s.runner(submission), 'github-split')
        self.assertEqual(s.matrix_entry(271, 'nmamano', 'issue', submission),
                         {'issue_number': 271, 'login': 'nmamano', 'route': 'issue', 'split': True})
        self.assertNotIn('auto_implicit', DIRECT)
        # The statement and the audit build with autoImplicit = false. The Submission root keeps Lean's default
        # autoImplicit = true (Anthropic's lakefile and the author's Submission library), and maxSynthPendingDepth = 3 of
        # the author's GRH library, a reviewed option name (prime gaps, 2026-11-06).
        self.assertEqual(DIRECT['source_lean_options'], {'autoImplicit': True, 'maxSynthPendingDepth': 3})
        text = v.lakefile(DIRECT['source_roots'] + ['VerifierChallenge'], DIRECT['manifest_file'], False,
                          v.source_root_options(DIRECT))
        self.assertIn('[leanOptions]\nautoImplicit = false\n', text)
        self.assertIn('[[lean_lib]]\nname = "Submission"\n[lean_lib.leanOptions]\nautoImplicit = true\nmaxSynthPendingDepth = 3\n',
                      text)
        self.assertIn('[[lean_lib]]\nname = "VerifierChallenge"\n', text)
        self.assertNotIn('[[lean_lib]]\nname = "VerifierChallenge"\n[lean_lib.leanOptions]', text)

    def test_the_target_and_the_gates(self):
        sub = s.parse_body(body())
        self.assertEqual(sub['bound'], '19/27')
        source = s.challenge_source(sub)
        self.assertTrue(source.startswith((DIRECT_FOLDER / 'Statement.lean').read_text()))
        self.assertTrue(source.endswith('theorem Race.bound : BigOSpeedrun.CriticalLineZeros.Bound ((19 : ℚ) / 27) := by\n  sorry\n'))
        self.assertTrue(s.challenge_source(dict(sub, bound='1')).endswith('Bound ((1 : ℚ) / 1) := by\n  sorry\n'))
        # A larger coefficient is better. The site row of Anthropic's constant H is irrational and its maintainer binding is
        # not a claim of the row file, so the gate is the weakest bound of the range: every c in (0, 1] runs.
        self.assertIn('critical-line-zeros', s.HIGHER)
        self.assertIn('critical-line-zeros', s.OTHER)
        self.assertEqual(s.range_end('critical-line-zeros'), Fraction(0))
        self.assertEqual(s.bound_digits('critical-line-zeros'), 40)
        self.assertEqual(s.MODEL_IDS['critical-line-zeros'], 'other/critical-line-zeros')
        self.assertEqual(s.BOARDS['critical-line-zeros'], ('Zeta zeros on the critical line', 'other/critical-line-zeros'))

    def test_zero_negative_unreduced_and_above_one_are_refused(self):
        # Lead and Reviewer, 2026-12-09: 0 < c <= 1 (Bound 0 needs no proof; N0simple <= Ncount and N(T) grows, so c > 1 is
        # false), an exact reduced rational with at most 40 digits in each integer.
        with self.assertRaisesRegex(ValueError, 'must be positive'):
            s.parse_body(body('0'))
        self.assertIn('bound_zero', s.ZERO_NOTE['critical-line-zeros'])
        for bad in ['-1', '-19/27', '0.7', '1/0', '19 / 27']:
            with self.assertRaisesRegex(ValueError, 'bound must be an integer or a fraction'):
                s.parse_body(body(bad))
        for unreduced in ['38/54', '0/1', '2/2']:
            with self.assertRaisesRegex(ValueError, 'reduced exact rational'):
                s.parse_body(body(unreduced))
        for above in ['2', '28/27', '1000000000000000000000000000000000000001/1000000000000000000000000000000000000000']:
            with self.assertRaisesRegex(ValueError, 'outside the problem range'):
                s.parse_body(body(above))
        with self.assertRaises(ValueError):
            s.parse_body(body('1/' + '9' * 41))
        self.assertEqual(s.parse_body(body('1'))['bound'], '1')

    def test_the_floor_is_just_above_anthropics_lean_verified_H(self):
        # Reviewer and Lead, 2026-12-09: Anthropic's row H is Lean Verified on the site (maintainer binding), and the gate
        # cannot read it. No rational equals H, so the rule is c > H, checked as c >= FLOOR with FLOOR = H rounded UP to 15
        # decimals: every accepted c is above H.
        floor = s.FLOOR['critical-line-zeros']
        self.assertEqual(floor, Fraction(672500703679412, 10 ** 15))
        getcontext().prec = 60
        t = 1 / Decimal(2).sqrt()
        def series(x, n, term):
            total = Decimal(0)
            while abs(term) > Decimal(10) ** -58:
                total += term; term *= -x * x / ((n + 1) * (n + 2)); n += 2
            return total
        h = Decimal(3) / 2 - t * series(t, 0, Decimal(1)) / series(t, 1, t)
        # A 50-digit decimal of H, not a float.
        self.assertEqual(str(h)[:32], '0.672500703679411645734379790803')
        gap = Decimal(floor.numerator) / floor.denominator - h
        # The floor is above H, by less than 10^-15: every accepted c beats H, and the floor refuses almost nothing else.
        self.assertTrue(Decimal(3) * Decimal(10) ** -16 < gap < Decimal(4) * Decimal(10) ** -16, gap)
        # 672500703679412/10^15 reduces to 168125175919853/250000000000000.
        for low in ['672500703679411/1000000000000000',
                    '6725007036794113/10000000000000000', '1/2', '2/3', '1/1000000']:
            with self.assertRaisesRegex(ValueError, 'must be at least 168125175919853/250000000000000'):
                s.parse_body(body(low))
        for ok in ['168125175919853/250000000000000', '19/27', '27/40', '1']:
            self.assertEqual(s.parse_body(body(ok))['bound'], ok)
        # The smoke path has the same floor.
        with self.assertRaisesRegex(ValueError, r'must be at least .*checked as at least 0\.672500703679412\)$'):
            s.parse_body(body('2/3'), smoke=True)

    def test_the_route_is_open_after_its_smoke_passed(self):
        # Smoke v3 #271 (run 48437075506) passed; M1 #272 (run 48487267252) and M2 #273 (run 48525775703) were refused with
        # statement_mismatch.
        self.assertNotIn('critical-line-zeros', s.CLOSED)
        options = (v.ROOT / '.github/ISSUE_TEMPLATE/lean-submission.yml').read_text().split('options: [')[1].split(']')[0]
        self.assertIn('critical-line-zeros', [name.strip() for name in options.split(',')])


if __name__ == '__main__':
    unittest.main()


class NanodaOffTests(unittest.TestCase):
    """Task 8a7e3fa9 (Lead, 2026-12-13): critical-line zeros runs no nanoda pass ("nanoda": false). Its nanoda needed
    15 GB RAM and 27-35 GB swap at 4, 2 and 1 threads alike (smoke v2, run 48396510876; #348, run 49024319793: cut by
    the check job's deadline). The receipt says nanoda incomplete (not_run_profile), and Lean Verified still holds."""
    NAME = 'Race.bound'

    def setUp(self):
        tmp = tempfile.TemporaryDirectory(); self.addCleanup(tmp.cleanup)
        for target, value in [('WORK', Path(tmp.name) / 'bos-verifier'), ('ART', Path(tmp.name) / 'artifacts')]:
            p = patch.object(v, target, value); p.start(); self.addCleanup(p.stop)
        v.ART.mkdir()
        v.save({'schema_version': 1, 'status': 'not_verified', 'started_unix': 0, 'profile': dict(DIRECT),
                'theorem_names': [self.NAME], 'verification_stage': 'lean',
                'kernels': {'lean': {'status': 'passed', 'reason': 'comparator_acceptance'}, 'nanoda': {'status': 'not_started'}},
                'axiom_audit': {'status': 'passed', 'reported_axioms': {self.NAME: ['propext']}}})

    def test_only_this_profile_turns_nanoda_off_and_only_with_false(self):
        self.assertIs(DIRECT['nanoda'], False)
        others = json.loads((v.ROOT / 'profiles/direct.json').read_text())
        # Lead, 2026-12-14 (verifier #327): the closed GRH measuring key is the second holder, and for the same
        # reason it is false there: Lean alone decides whether that proof fits our jobs.
        self.assertEqual([k for k, p in others.items() if 'nanoda' in p], ['critical-line-zeros', 'grh-measure'])
        self.assertIs(others['grh-measure']['nanoda'], False)
        v.check_nanoda_profile(DIRECT)
        v.check_nanoda_profile({'runner': 'github-split'})
        for value in [True, 'false', 0, None, 'off']:
            with self.subTest(value=value), self.assertRaises(ValueError):
                v.check_nanoda_profile({'nanoda': value})

    def test_no_nanoda_unit_starts_and_the_receipt_says_not_run_profile(self):
        with patch.object(v, 'sandbox_preflight', side_effect=AssertionError('verify_nanoda needs no sandbox')):
            v.verify_nanoda()
        # The all-kernels path (verify with no list) skips it too: no unit command is built for nanoda.
        with patch.object(v, 'sandbox_preflight'), patch.object(v, 'sandbox_args', side_effect=AssertionError('no unit may start')):
            v.verify(['nanoda'])
        data = v.receipt()
        self.assertEqual(data['kernels']['nanoda'], {'status': 'incomplete', 'reason': 'not_run_profile'})
        self.assertEqual(data['verification_stage'], 'final')
        # finalize writes each theorem's kernel outcomes from the kernels.
        data['theorems'] = {self.NAME: {'lean_kernel': 'passed', 'nanoda_kernel': data['kernels']['nanoda']['status'],
                                        'reported_axioms': ['propext']}}
        v.receipt_status(data)
        self.assertEqual((data['status'], data['status_reason']), ('passed', 'lean_and_axiom_passed_nanoda_incomplete'))
        self.assertEqual(data['check_summary']['nanoda'], 'incomplete (not_run_profile)')

    def test_the_lean_stage_already_says_not_run_profile(self):
        with patch.object(v, 'verify'):
            v.verify_lean()
        self.assertEqual(v.receipt()['kernels']['nanoda'], {'status': 'incomplete', 'reason': 'not_run_profile'})

    def test_a_profile_without_the_key_still_runs_nanoda(self):
        data = v.receipt(); data['profile'] = {k: x for k, x in DIRECT.items() if k != 'nanoda'}; v.save(data)
        self.assertFalse(v.nanoda_off(v.receipt()))
        with patch.object(v, 'verify') as run:
            v.verify_nanoda()
        run.assert_called_once_with(['nanoda'])
