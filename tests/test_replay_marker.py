#!/usr/bin/env python3
"""Task 49290141 (Lead, 2026-12-16): a partial receipt from a check whose runner dies in the replay. The sampler of the Lean
unit writes lean-partial.json when Comparator's replay marker is in lean.log, and the check job runs verify_lean in the
background so that it can upload that bundle ('-mid') and then wait."""
import json
import os
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch, Mock

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'scripts'))
import verifier as v

LINE = b'Running Lean default kernel on solution.\n'


class Base(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(); self.addCleanup(tmp.cleanup)
        self.work, self.art = Path(tmp.name) / 'bos-verifier', Path(tmp.name) / 'artifacts'
        self.work.mkdir(); self.art.mkdir()
        for target, value in [('WORK', self.work), ('ART', self.art)]:
            p = patch.object(v, target, value); p.start(); self.addCleanup(p.stop)
        p = patch.dict(os.environ); p.start(); self.addCleanup(p.stop)
        os.environ.pop('GITHUB_OUTPUT', None)


class ScanTests(Base):
    def test_the_marker_counts_only_as_a_whole_line_and_across_two_reads(self):
        log = self.art / 'lean.log'
        log.write_bytes(b'Building VerifierChallenge\nExporting #[Race.bound] from Submission\nRunning Lean def')
        found, offset, tail = v.scan_for_marker(log, 0, b'')
        self.assertFalse(found)
        self.assertEqual(offset, log.stat().st_size)
        with log.open('ab') as f:
            f.write(b'ault kernel on solution.\n')
        found, offset, tail = v.scan_for_marker(log, offset, tail)
        self.assertTrue(found)
        self.assertEqual(offset, log.stat().st_size)
        # A line with a prefix (a Lake message) or without its end is not the marker.
        for text in [b'x\ninfo: Running Lean default kernel on solution.\n', b'x\nRunning Lean default kernel on solution.']:
            log.write_bytes(text)
            self.assertFalse(v.scan_for_marker(log, 0, b'')[0], text)

    def test_one_sample_reads_at_most_the_limit(self):
        log = self.art / 'lean.log'
        log.write_bytes(b'a' * 100 + b'\n' + LINE)
        with patch.object(v, 'MARKER_READ_MAX', 60):
            found, offset, tail = v.scan_for_marker(log, 0, b'')
            self.assertEqual((found, offset), (False, 60))
            found, offset, tail = v.scan_for_marker(log, offset, tail)
            self.assertEqual((found, offset), (False, 120))
            found, offset, tail = v.scan_for_marker(log, offset, tail)
            self.assertTrue(found)


class LaunchTests(Base):
    def launch(self, kernel, lines):
        """launch_github with a fake unit that writes lines into its log, one per sample, then ends."""
        state = {'polls': 0}

        def popen(args, stdout=None, **kwargs):
            def poll():
                if state['polls'] < len(lines):
                    stdout.write(lines[state['polls']].decode()); stdout.flush()
                    state['polls'] += 1
                    return None
                return 0
            return Mock(poll=Mock(side_effect=poll), wait=Mock(return_value=0))
        with patch.object(v.subprocess, 'Popen', side_effect=popen), \
             patch.object(v.subprocess, 'run', return_value=Mock(stdout='success\n', returncode=0)), \
             patch.object(v, 'kernel_swap_limit', return_value=0), patch.object(v, 'host_reserve', return_value=False), \
             patch.object(v.shutil, 'disk_usage', return_value=Mock(free=100 * 1024**3)), patch.object(v.time, 'sleep'):
            return v.launch_github(kernel, ['true'], 10**10)

    def test_the_lean_unit_writes_the_partial_record_once_at_the_marker(self):
        code = self.launch('lean', [b'Building VerifierChallenge\n', LINE, b'Lean default kernel accepts the solution\n'])[0]
        self.assertEqual(code, 0)
        record = json.loads((self.art / v.LEAN_PARTIAL).read_text())
        self.assertEqual(record['stage'], 'replay_started')
        self.assertEqual((record['memory_limit_bytes'], record['tasks_limit']), (14 * 1024**3, v.TASKS_MAX))
        for key in ['marker_seconds', 'sampled_peak_cgroup_bytes', 'sampled_peak_swap_bytes', 'sampled_peak_tasks']:
            self.assertIn(key, record)
        self.assertEqual([p.name for p in self.art.iterdir() if p.name.startswith('.')], [])

    def test_no_partial_record_without_the_marker_or_off_the_lean_unit(self):
        self.launch('lean', [b'Building VerifierChallenge\n', b'error: statement mismatch\n'])
        self.assertFalse((self.art / v.LEAN_PARTIAL).exists())
        self.launch('audit', [b'x\n', LINE])
        self.assertFalse((self.art / v.LEAN_PARTIAL).exists())

    def test_a_later_attempt_keeps_the_first_record(self):
        # The Lean unit starts again after an oom-kill in the build: the record of the attempt that reached the
        # replay stays, and a later attempt never writes a second one.
        v.write_lean_partial({'stage': 'replay_started', 'marker_seconds': 1.0})
        self.launch('lean', [b'x\n', LINE])
        self.assertEqual(json.loads((self.art / v.LEAN_PARTIAL).read_text())['marker_seconds'], 1.0)


class DetachedTests(Base):
    def run_start(self, script):
        out = self.work / 'github-output'; out.write_text(''); os.environ['GITHUB_OUTPUT'] = str(out)
        command = lambda exit_file: ['/bin/sh', '-c', '(' + script + '); echo $? > "$1.tmp" && mv "$1.tmp" "$1"',
                                     'sh', str(exit_file)]
        with patch.object(v, 'detached_command', side_effect=command), patch.object(v, 'LEAN_POLL_SECONDS', 0.05):
            v.verify_lean_start()
        return out.read_text()

    def wait(self):
        with patch.object(v, 'LEAN_POLL_SECONDS', 0.05):
            v.verify_lean_wait()

    def test_the_start_step_returns_at_the_marker_and_the_wait_step_ends_with_the_exit_code(self):
        partial = self.art / v.LEAN_PARTIAL
        output = self.run_start(f'echo checking; touch {partial}; sleep 1; echo done; exit 3')
        self.assertEqual(output, 'mid=true\n')
        self.assertFalse((self.work / v.LEAN_EXIT).exists())
        with self.assertRaises(SystemExit) as end:
            self.wait()
        self.assertEqual(end.exception.code, 3)
        self.assertEqual((self.work / v.LEAN_OUT).read_text(), 'checking\ndone\n')

    def test_a_check_that_ends_before_the_marker_uploads_nothing_and_passes_its_code_on(self):
        self.assertEqual(self.run_start('echo short; exit 0'), 'mid=false\n')
        self.wait()
        self.assertEqual(self.run_start('exit 1'), 'mid=false\n')
        with self.assertRaises(SystemExit) as end:
            self.wait()
        self.assertEqual(end.exception.code, 1)

    def test_a_stale_record_of_an_earlier_step_is_removed_first(self):
        v.write_lean_partial({'stage': 'replay_started'})
        self.assertEqual(self.run_start('sleep 0.2; exit 0'), 'mid=false\n')

    def test_a_check_that_vanished_without_an_exit_code_fails_the_wait(self):
        (self.work / v.LEAN_PID).write_text('999999999\n')
        with self.assertRaisesRegex(RuntimeError, 'without an exit code'):
            self.wait()

    def test_the_real_command_runs_the_unchanged_verify_lean_phase(self):
        command = v.detached_command(self.work / v.LEAN_EXIT)
        self.assertEqual(command[:2], ['/bin/sh', '-c'])
        self.assertIn('python3 "$0" verify_lean;', command[2])
        self.assertEqual(command[3:], [str(ROOT / 'scripts/verifier.py'), str(self.work / v.LEAN_EXIT)])


if __name__ == '__main__':
    unittest.main()
