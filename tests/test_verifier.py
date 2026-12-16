import importlib.util
import json
from pathlib import Path
import tempfile
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
# verifier.py imports verdicts from scripts/, as when it runs there; the test then also runs alone.
sys.path.insert(0, str(ROOT / 'scripts'))
spec = importlib.util.spec_from_file_location('verifier', ROOT / 'scripts/verifier.py')
v = importlib.util.module_from_spec(spec); spec.loader.exec_module(v)


class RequestTests(unittest.TestCase):
    def request(self):
        return {'repo_url': 'https://github.com/chafreaky/wht-power-saving-lean',
                'commit': '837dc3130adc79f7b7ab4ddd56c15576bbd766b0',
                'challenge_file': 'challenges/dft/UniformFourier233.lean',
                'theorem_names': 'OAI.PowerSaving.transform_mainY,OAI.PowerSaving.convolution_mainY',
                'lean_toolchain': 'leanprover/lean4:v4.34.1'}

    def test_reviewed_request(self):
        profile, names = v.validate_request(self.request())
        self.assertEqual(len(names), 2)
        self.assertEqual(profile['saving'], '7547360/10000000000')

    def test_untrusted_inputs_rejected(self):
        for key, value in [('repo_url', 'file:///etc/passwd'),
                           ('repo_url', 'https://user:secret@github.com/a/b'),
                           ('repo_url', 'https://github.com/a/b?x=y'),
                           ('commit', 'main'), ('commit', '-oops'),
                           ('challenge_file', '../submission/Challenge.lean'),
                           ('challenge_file', 'Work/Fourier233/UniformFourierChallenge.lean'),
                           ('theorem_names', 'True'),
                           ('theorem_names', 'OAI.PowerSaving.transform_mainY\n#eval IO.println "x"'),
                           ('lean_toolchain', 'nightly')]:
            with self.subTest(key=key, value=value):
                req = self.request(); req[key] = value
                with self.assertRaises(ValueError): v.validate_request(req)

    def test_trusted_challenge_is_independent(self):
        s = (ROOT / self.request()['challenge_file']).read_text()
        self.assertIn('import Mathlib', s)
        self.assertNotIn('import Work.', s)
        self.assertIn('def DFTProgram', s)
        self.assertIn('7547360/(10^(10:ℕ))', s)


class ChainTests(unittest.TestCase):
    def stage(self, files):
        tmp = tempfile.TemporaryDirectory(); self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        for name, text in files.items():
            p = root / (name.replace('.', '/') + '.lean'); p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(text)
        return root

    def test_branches_stay_separate(self):
        root = self.stage({'X.A': 'import Mathlib\n', 'X.B': 'import X.A\n',
                           'X.C': 'import X.A\n', 'X.D': 'import X.B X.C\n'})
        self.assertEqual(v.plan_sources(root, 'X.D'), [['X.A', 'X.B'], ['X.C', 'X.D']])

    def test_nested_comments(self):
        root = self.stage({'X.A': '/- import Fake /- nested -/ -/\nimport Mathlib -- comment\n',
                           'X.B': 'import X.A\ntheorem b : True := by trivial\n'})
        self.assertEqual(v.plan_sources(root, 'X.B'), [['X.A', 'X.B']])

    def test_cycle_and_reserved_import(self):
        for files, target in [({'A': 'import B\n', 'B': 'import A\n'}, 'A'),
                              ({'A': 'import VerifierChallenge\n'}, 'A')]:
            with self.assertRaises(ValueError): v.plan_sources(self.stage(files), target)


class ReceiptStatusTests(unittest.TestCase):
    """verifier#194 (darkhipo): the receipt's status is the verdict's own rule, with each check's outcome apart."""
    NAME = 'BigOSpeedrun.Catalan.bound'

    def receipt(self, status='not_verified', lean='passed', nanoda=None, axioms=('propext',), stage='final'):
        nanoda = nanoda or {'status': 'incomplete', 'reason': 'out_of_memory'}
        data = {'status': status, 'theorem_names': [self.NAME], 'verification_stage': stage,
                'kernels': {'lean': {'status': lean, 'reason': 'comparator_acceptance'}, 'nanoda': nanoda},
                'axiom_audit': {'status': 'passed', 'reported_axioms': {self.NAME: list(axioms)}}}
        data['theorems'] = {self.NAME: {'lean_kernel': lean, 'nanoda_kernel': nanoda['status'], 'reported_axioms': list(axioms)}}
        return data

    def test_nanoda_out_of_memory_matches_the_verdict(self):
        # Run 43148643813 (#187): Lean and the audit passed, nanoda was OOM-killed; the receipt said not_verified.
        data = self.receipt(); v.receipt_status(data)
        self.assertEqual((data['status'], data['status_reason']), ('passed', 'lean_and_axiom_passed_nanoda_incomplete'))
        self.assertEqual(data['check_summary'], {'lean': 'passed (comparator_acceptance)', 'axiom_audit': 'passed',
                                                 'nanoda': 'incomplete (out_of_memory)'})

    def test_lean_checkpoint_passes_with_nanoda_queued(self):
        data = self.receipt(nanoda={'status': 'pending', 'reason': 'advisory_queued'}, stage='lean'); v.receipt_status(data)
        self.assertEqual((data['status'], data['status_reason']), ('passed', 'lean_and_axiom_passed_nanoda_pending'))

    def test_blocked_is_not_not_verified(self):
        data = self.receipt(axioms=('sorryAx',)); v.receipt_status(data)
        self.assertEqual((data['status'], data['status_reason']), ('blocked', 'unpermitted_axiom'))
        data = self.receipt(nanoda={'status': 'rejected'}); v.receipt_status(data)
        self.assertEqual(data['status'], 'blocked')

    def test_failed_lean_check_stays_not_verified(self):
        data = self.receipt(status='passed', lean='rejected'); v.receipt_status(data)
        self.assertEqual((data['status'], data['status_reason']), ('not_verified', 'lean_not_passed'))

    def test_setup_failure_and_timeout_keep_their_status(self):
        data = self.receipt(status='setup_failed'); v.receipt_status(data)
        self.assertEqual(data['status'], 'setup_failed'); self.assertNotIn('status_reason', data)
        data = self.receipt(status='timeout', lean='incomplete'); v.receipt_status(data)
        self.assertEqual(data['status'], 'timeout'); self.assertNotIn('status_reason', data)
        # A total deadline that only stopped the advisory nanoda check is the verdict's pass.
        data = self.receipt(status='timeout', nanoda={'status': 'incomplete', 'reason': 'total_deadline'}); v.receipt_status(data)
        self.assertEqual(data['status'], 'passed')


class ResourceReportTests(unittest.TestCase):
    GIB = 1024**3

    def test_3sat_build_at_the_cap_warns_and_a_78_percent_segment_does_not(self):
        # Run 43624031679 (#195): the 2-worker build peaked at the cap and was killed; the 1-worker retry peaked there too;
        # the longest Lean segment peaked at 11.8 GB (78%).
        cap = 14 * self.GIB
        data = {'build': {'sampled_peak_cgroup_bytes': cap, 'wall_seconds': 11371.3, 'attempts': [
                    {'lake_jobs': 2, 'sampled_peak_cgroup_bytes': cap, 'memory_limit_bytes': cap, 'wall_seconds': 10549.8},
                    {'lake_jobs': 1, 'sampled_peak_cgroup_bytes': cap, 'memory_limit_bytes': cap, 'wall_seconds': 821.4}]},
                'chain_export': {'sampled_peak_cgroup_bytes': 9.93e9, 'memory_limit_bytes': cap, 'wall_seconds': 160},
                'kernels': {'lean': {'status': 'passed', 'segments_detail': [
                    {'leg': 'check3', 'sampled_peak_cgroup_bytes': 5948358656, 'wall_seconds': 294},
                    {'leg': 'check4', 'sampled_peak_cgroup_bytes': 11765760000, 'wall_seconds': 1074}]}}}
        report = v.resource_report(data)
        self.assertTrue(report['warning'])
        self.assertEqual(report['warnings'], ['build attempt 1 (2 Lake workers): memory peak with page cache at 100% of its cap',
                                              'build attempt 2 (1 Lake workers): memory peak with page cache at 100% of its cap'])
        rows = {row['unit']: row for row in report['units']}
        self.assertEqual(rows['build attempt 1 (2 Lake workers)']['memory_peak_ratio'], 1.0)
        self.assertEqual(rows['lean segment check4']['memory_peak_ratio'], 0.783)
        self.assertEqual(rows['lean segment check4']['warn'], [])
        self.assertEqual(rows['chain_export']['memory_peak_ratio'], 0.661)
        self.assertEqual(rows['build attempt 1 (2 Lake workers)']['wall_ratio'], 0.525)

    def test_the_warning_reads_memory_without_page_cache(self):
        # Task 393f7f42: the split build peaks at the cap in memory.peak (page cache) on every run. With the no-cache peak
        # in the receipt the warning is silent at 40% and the raw ratio stays in the row.
        cap = 14 * self.GIB
        data = {'build': {'sampled_peak_cgroup_bytes': cap, 'sampled_peak_nocache_bytes': 5.6 * self.GIB, 'memory_limit_bytes': cap,
                          'wall_seconds': 100, 'attempts': [
                              {'lake_jobs': 2, 'sampled_peak_cgroup_bytes': cap, 'sampled_peak_nocache_bytes': 5.6 * self.GIB,
                               'memory_limit_bytes': cap, 'wall_seconds': 100}]}}
        report = v.resource_report(data)
        self.assertFalse(report['warning']); self.assertEqual(report['warnings'], [])
        row = report['units'][0]
        self.assertEqual((row['memory_peak_ratio'], row['memory_nocache_ratio'], row['warn']), (1.0, 0.4, []))
        # Anonymous memory near the cap does warn, and the text says what it counts.
        data['build']['attempts'][0]['sampled_peak_nocache_bytes'] = 12 * self.GIB
        self.assertEqual(v.resource_report(data)['warnings'],
                         ['build attempt 1 (2 Lake workers): memory without page cache at 86% of its cap'])

    def test_an_out_of_memory_kill_always_warns(self):
        # The no-cache peak is a 1-second sample, so a kill can show a low ratio (#195 and #205 killed the 2-worker 3-SAT build).
        cap = 14 * self.GIB
        attempts = [{'lake_jobs': 2, 'systemd_result': 'oom-kill', 'sampled_peak_cgroup_bytes': cap,
                     'sampled_peak_nocache_bytes': 7 * self.GIB, 'memory_limit_bytes': cap, 'wall_seconds': 100},
                    {'lake_jobs': 1, 'systemd_result': 'success', 'sampled_peak_cgroup_bytes': cap,
                     'sampled_peak_nocache_bytes': 7 * self.GIB, 'memory_limit_bytes': cap, 'wall_seconds': 100}]
        report = v.resource_report({'build': {'attempts': attempts}})
        self.assertEqual(report['warnings'], ['build attempt 1 (2 Lake workers): out-of-memory kill'])
        self.assertEqual(report['units'][0]['memory_nocache_ratio'], 0.5)
        self.assertEqual(report['units'][0]['warn'], ['oom']); self.assertEqual(report['units'][1]['warn'], [])
        # A segment, and a unit with no numbers at all, warn too; a high ratio gives both lines.
        data = {'kernels': {'lean': {'segments_detail': [{'leg': 'check2', 'systemd_result': 'oom-kill'}]}},
                'chain_export': {'systemd_result': 'oom-kill', 'sampled_peak_nocache_bytes': 13 * self.GIB, 'memory_limit_bytes': cap}}
        self.assertEqual(v.resource_report(data)['warnings'],
                         ['chain_export: memory without page cache at 93% of its cap', 'chain_export: out-of-memory kill',
                          'lean segment check2: out-of-memory kill'])
        self.assertEqual(v.resource_report({'build': {'attempts': [{'lake_jobs': 1, 'systemd_result': ['oom-kill']}]}})['warnings'], [])

    def test_process_phases_note_first_and_last_sample_of_each_name(self):
        # Task 8a7e3fa9 step 2: the export (lean4export) and the replay (comparator) of the Lean unit, from cgroup.procs.
        with tempfile.TemporaryDirectory() as tmp:
            root, procs = Path(tmp) / 'proc', Path(tmp) / 'cgroup.procs'
            for pid, name in [('10', 'comparator'), ('11', 'lean4export'), ('12', 'lean4export')]:
                (root / pid).mkdir(parents=True); (root / pid / 'comm').write_text(name + '\n')
            phases = {}
            procs.write_text('10\n11\n')
            v.sample_processes(procs, 5.04, 100, 0, phases, root)
            procs.write_text('10\n12\n99\n')  # 99 ended between the two reads: skipped
            v.sample_processes(procs, 9.0, 300, 7, phases, root)
            procs.write_text('10\n')
            v.sample_processes(procs, 20.0, 900, 50, phases, root)
            v.sample_processes(Path(tmp) / 'gone', 21.0, 950, 50, phases, root)  # the unit has ended: no change
            self.assertEqual(v.process_phases(phases), {
                'comparator': {'first_seconds': 5.0, 'first_peak_cgroup_bytes': 100, 'first_peak_swap_bytes': 0,
                               'last_seconds': 20.0, 'last_peak_cgroup_bytes': 900, 'last_peak_swap_bytes': 50, 'processes': 1},
                'lean4export': {'first_seconds': 5.0, 'first_peak_cgroup_bytes': 100, 'first_peak_swap_bytes': 0,
                                'last_seconds': 9.0, 'last_peak_cgroup_bytes': 300, 'last_peak_swap_bytes': 7, 'processes': 2}})
            # At most PHASE_NAMES_MAX names.
            many = {}
            for i in range(v.PHASE_NAMES_MAX + 3):
                (root / str(100 + i)).mkdir(); (root / str(100 + i) / 'comm').write_text(f'p{i}\n')
            procs.write_text('\n'.join(str(100 + i) for i in range(v.PHASE_NAMES_MAX + 3)))
            v.sample_processes(procs, 1.0, 1, 0, many, root)
            self.assertEqual(len(many), v.PHASE_NAMES_MAX)
            # A submission process can set any name: bytes that are not UTF-8, or control characters, are made safe.
            (root / '200').mkdir(); (root / '200' / 'comm').write_bytes(b'\xff\xfeab\n')
            (root / '201').mkdir(); (root / '201' / 'comm').write_bytes(b'\n\x1b[31mred\n')
            procs.write_text('200\n201\n')
            odd = {}
            v.sample_processes(procs, 1.0, 1, 0, odd, root)
            self.assertEqual(sorted(odd), ['??ab', '?[31mred'])

    def test_nocache_bytes_sums_what_the_kernel_cannot_drop(self):
        text = '\n'.join(['anon 1000', 'file 99999', 'kernel 5000', 'kernel_stack 10', 'pagetables 20', 'sec_pagetables 0',
                          'percpu 30', 'sock 40', 'vmalloc 50', 'shmem 60', 'file_mapped 777', 'slab_reclaimable 888',
                          'slab_unreclaimable 70', 'slab 958', ''])
        self.assertEqual(v.nocache_bytes(text), 1000 + 10 + 20 + 0 + 30 + 40 + 50 + 60 + 70)
        self.assertEqual(v.nocache_bytes('anon 7\nfile 9\n'), 7)
        for bad in ['', 'file 9\n', 'anon x\n', 'anon \n']:
            self.assertIsNone(v.nocache_bytes(bad), bad)

    def test_sssp_peak_and_wall_and_swap_warn(self):
        # SSSP (#127): the Lean kernel peaked at 14.2 GB, 94% of the cap. Swap at its limit and a wall near the deadline too.
        data = {'kernels': {'lean': {'sampled_peak_cgroup_bytes': 14.2e9, 'wall_seconds': 335 * 60 * 0.9,
                                     'sampled_peak_swap_bytes': 16 * self.GIB, 'swap_limit_bytes': 16 * self.GIB}}}
        report = v.resource_report(data)
        self.assertEqual(report['warnings'], ['lean: memory peak with page cache at 94% of its cap', 'lean: swap at 100% of its cap',
                                              'lean: wall at 90% of the job deadline'])

    def test_a_receipt_without_numbers_or_with_bad_ones_has_no_warning(self):
        for data in [{}, {'build': None, 'kernels': {'lean': None, 'nanoda': {'status': 'incomplete'}}},
                     {'kernels': {'lean': {'sampled_peak_cgroup_bytes': 'x', 'wall_seconds': -1, 'segments_detail': [None, 3]}}}]:
            report = v.resource_report(data)
            self.assertFalse(report['warning']); self.assertEqual(report['warnings'], [])

    def test_values_that_are_not_finite_numbers_are_skipped(self):
        # json.loads reads Infinity, NaN and an integer of any size; a bool is not a number here.
        for bad in [float('inf'), float('nan'), 10**400, True, -1, 2**64, 'x', None]:
            data = {'build': {'sampled_peak_cgroup_bytes': bad, 'memory_limit_bytes': bad, 'wall_seconds': bad,
                              'sampled_peak_swap_bytes': bad, 'swap_limit_bytes': bad, 'attempts': [
                                  {'lake_jobs': bad, 'sampled_peak_cgroup_bytes': bad, 'wall_seconds': bad}]},
                    'kernels': {'lean': {'segments_detail': [{'leg': bad, 'sampled_peak_cgroup_bytes': bad, 'wall_seconds': bad}]}}}
            report = v.resource_report(data)
            self.assertFalse(report['warning'], bad); self.assertEqual(report['warnings'], [])
        # A bad limit falls back to the cap; a bad peak skips the ratio.
        report = v.resource_report({'build': {'sampled_peak_cgroup_bytes': 14 * self.GIB, 'memory_limit_bytes': float('inf')}})
        self.assertEqual(report['warnings'], ['build: memory peak with page cache at 100% of its cap'])

    def test_unit_names_from_receipt_values_are_plain(self):
        data = {'build': {'attempts': [{'lake_jobs': '[x](http://e)', 'sampled_peak_cgroup_bytes': 14 * self.GIB}]},
                'kernels': {'a b\n#': {'segments_detail': [{'leg': '<img src=x>', 'sampled_peak_cgroup_bytes': 14 * self.GIB}]}}}
        self.assertEqual(v.resource_report(data)['warnings'], ['build attempt 1 (? Lake workers): memory peak with page cache at 100% of its cap',
                                                               '? segment ?: memory peak with page cache at 100% of its cap'])

    def test_finalize_survives_a_report_that_fails(self):
        import os
        from unittest import mock
        old = (v.ART, os.environ.get('GITHUB_STEP_SUMMARY'))
        with tempfile.TemporaryDirectory() as folder, mock.patch.object(v, 'resource_report', side_effect=OverflowError('x')):
            try:
                v.ART = Path(folder)
                os.environ.pop('GITHUB_STEP_SUMMARY', None)
                v.save({'schema_version': 1, 'status': 'setup_failed', 'steps': [], 'kernels': {}})
                v.finalize()
                data = v.receipt()
            finally:
                v.ART = old[0]
                if old[1] is not None: os.environ['GITHUB_STEP_SUMMARY'] = old[1]
        self.assertEqual(data['status'], 'setup_failed'); self.assertIn('artifact_sha256', data)
        self.assertEqual(data['resource_report']['error'], 'resource_report_failed')

    def test_the_finalized_receipt_carries_the_report(self):
        import os
        old = (v.ART, os.environ.get('GITHUB_STEP_SUMMARY'))
        with tempfile.TemporaryDirectory() as folder:
            try:
                v.ART = Path(folder)
                os.environ.pop('GITHUB_STEP_SUMMARY', None)
                v.save({'schema_version': 1, 'status': 'setup_failed', 'steps': [], 'kernels': {},
                        'build': {'sampled_peak_cgroup_bytes': 14 * self.GIB, 'wall_seconds': 60}})
                v.finalize()
                data = v.receipt()
            finally:
                v.ART = old[0]
                if old[1] is not None: os.environ['GITHUB_STEP_SUMMARY'] = old[1]
        self.assertTrue(data['resource_report']['warning'])
        self.assertEqual(data['resource_report']['warnings'], ['build: memory peak with page cache at 100% of its cap'])


class AptRetryTests(unittest.TestCase):
    """2026-12-15 (#360, run 49546539366): the runner apt steps retry a short failure; every try keeps its own label."""

    def run_with(self, fails):
        calls, sleeps = [], []

        def command(args, label, cwd=None, env=None):
            calls.append((label, list(args)))
            if len(calls) <= fails:
                raise RuntimeError(f'{label} failed with exit 100; see artifact log')

        with patch.object(v, 'command', side_effect=command), patch.object(v.time, 'sleep', side_effect=sleeps.append):
            try:
                v.command_retry(['sudo', 'apt-get', 'update'], 'apt-update')
            except RuntimeError as e:
                return calls, sleeps, str(e)
        return calls, sleeps, None

    def test_a_first_pass_runs_once(self):
        self.assertEqual(self.run_with(0), ([('apt-update', ['sudo', 'apt-get', 'update'])], [], None))

    def test_a_short_failure_passes_on_a_later_try(self):
        calls, sleeps, error = self.run_with(2)
        self.assertEqual([label for label, _ in calls], ['apt-update', 'apt-update-try2', 'apt-update-try3'])
        self.assertEqual((sleeps, error), ([15, 45], None))
        self.assertTrue(all(args == ['sudo', 'apt-get', 'update'] for _, args in calls))

    def test_three_failures_stop_setup(self):
        calls, sleeps, error = self.run_with(3)
        self.assertEqual((len(calls), sleeps), (3, [15, 45]))
        self.assertEqual(error, 'apt-update-try3 failed with exit 100; see artifact log')

    def test_only_the_apt_steps_retry(self):
        source = (Path(__file__).resolve().parents[1] / 'scripts/verifier.py').read_text()
        self.assertEqual(source.count('command_retry(['), 2)
        self.assertIn("command_retry(['sudo', 'apt-get', 'update'], 'apt-update')", source)
        self.assertIn("command_retry(['sudo', 'apt-get', 'install', '-y',", source)


class LeanOptionBoundsTests(unittest.TestCase):
    """maxHeartbeats is a bounded, reviewed option (Lead, 2026-12-14, verifier #327): a dependency may keep its
    upstream elaboration budget, but only inside the reviewed range. It changes no check: Comparator, the kernel
    replay and the axiom audit are the same, and the job deadline still bounds the real cost."""

    def test_a_value_inside_the_range_is_written(self):
        low, high = v.LEAN_OPTION_BOUNDS['maxHeartbeats']
        self.assertEqual((low, high), (1, 8_000_000))
        for value in [low, 400_000, 4_000_000, high]:
            self.assertEqual(v.lean_options({'maxHeartbeats': value}), f'maxHeartbeats = {value}\n')
        # The GRH proof an integer-factoring submission imports sets exactly this in its own lakefile.
        self.assertIn('maxHeartbeats = 4000000', v.lakefile(['New'], root_options={'New': {
            'autoImplicit': False, 'relaxedAutoImplicit': False, 'maxSynthPendingDepth': 3,
            'pp.unicode.fun': True, 'maxHeartbeats': 4_000_000}}))

    def test_zero_and_values_above_the_cap_are_refused(self):
        low, high = v.LEAN_OPTION_BOUNDS['maxHeartbeats']
        # 0 means "no limit" in Lean, so it is not a budget at all.
        for value in [0, high + 1, 10 ** 9]:
            with self.assertRaisesRegex(ValueError, 'reviewed range'):
                v.lean_options({'maxHeartbeats': value})
        for value in [-1, 1.5]:
            with self.assertRaises(ValueError):
                v.lean_options({'maxHeartbeats': value})
        # A boolean has no stated meaning for a budget, so a bounded option refuses both.
        for value in [True, False]:
            with self.assertRaisesRegex(ValueError, 'not a boolean'):
                v.lean_options({'maxHeartbeats': value})
        # An unbounded boolean option keeps its booleans.
        self.assertEqual(v.lean_options({'autoImplicit': False, 'pp.unicode.fun': True}),
                         'autoImplicit = false\npp.unicode.fun = true\n')

    def test_the_bound_applies_only_to_bounded_options(self):
        self.assertEqual(set(v.LEAN_OPTION_BOUNDS), {'maxHeartbeats'})
        self.assertTrue(set(v.LEAN_OPTION_BOUNDS) <= v.LEAN_OPTION_NAMES)
        # An unbounded reviewed option keeps its old rule: any non-negative integer, 0 included.
        self.assertEqual(v.lean_options({'exponentiation.threshold': 0}), 'exponentiation.threshold = 0\n')

    def test_challenge_lean_options_equal_a_root_and_reach_only_the_challenge_and_audit(self):
        # Task 49290141 (Lead, 2026-12-15): the challenge may elaborate only as a root of the same build does.
        base = {'source_roots': ['Submission'], 'source_lean_options': {'maxSynthPendingDepth': 3}}
        options = v.source_root_options(dict(base, challenge_lean_options={'maxSynthPendingDepth': 3}))
        self.assertEqual(options, {'Submission': {'maxSynthPendingDepth': 3}, 'VerifierChallenge': {'maxSynthPendingDepth': 3},
                                   'VerifierAudit': {'maxSynthPendingDepth': 3}})
        text = v.lakefile(['Submission', 'VerifierChallenge', 'VerifierAudit'], root_options=options)
        self.assertEqual(text.count('maxSynthPendingDepth = 3\n'), 3)
        for bad in [{'maxSynthPendingDepth': 2}, {'autoImplicit': True}, {'maxSynthPendingDepth': 3, 'autoImplicit': True},
                    {'notAnOption': True}, {}]:
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                v.source_root_options(dict(base, challenge_lean_options=bad))
        # Without root options there is nothing to equal.
        with self.assertRaises(ValueError):
            v.source_root_options({'source_roots': ['Submission'], 'challenge_lean_options': {'autoImplicit': True}})
        # Without the key the challenge and audit keep the package options only.
        self.assertEqual(set(v.source_root_options(base)), {'Submission'})
        # Only grh-measure has the key today.
        direct = json.loads((v.ROOT / 'profiles/direct.json').read_text())
        self.assertEqual({k for k, p in direct.items() if isinstance(p, dict) and 'challenge_lean_options' in p}, {'grh-measure'})

    def test_no_profile_gets_the_option_by_default(self):
        self.assertNotIn('maxHeartbeats', v.lakefile(['Submission']))
        profiles = [json.loads(p.read_text()) for p in (v.ROOT / 'profiles').glob('*.json')]
        profiles += list(json.loads((v.ROOT / 'profiles/direct.json').read_text()).values())
        for profile in profiles:
            if not isinstance(profile, dict) or 'challenge_file' not in profile:
                continue
            options = [profile.get('source_lean_options', {})]
            options += [d.get('lean_options', {}) for d in profile.get('solution_dependencies', [])]
            holders = [o for o in options if 'maxHeartbeats' in o]
            if profile['challenge_file'] == 'challenges/grh-measure/Statement.lean':
                # The one reviewed holder (Lead, 2026-12-14, verifier #327): the closed GRH measuring profile, with
                # exactly the value of that package's own lakefile. The cap is the ceiling of the range, not a licence.
                self.assertEqual([o['maxHeartbeats'] for o in holders], [4_000_000])
                continue
            self.assertFalse(holders, profile['challenge_file'])


if __name__ == '__main__': unittest.main()
