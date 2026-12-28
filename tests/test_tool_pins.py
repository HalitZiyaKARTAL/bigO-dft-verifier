"""Tool pins shared by every profile. nanoda 8de7e0c4 (2026-10-29) replaced 3a240721 in all tool files on 2026-10-30
(Lead): it adds the nested-inductive recursor, inductive-block parser and Quot hardening fixes."""
import json
from pathlib import Path
import re
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'scripts'))
import verifier as v
import verdicts

NANODA = '8de7e0c4ed3052745a7f8725164efd9e76d84c56'


def profiles():
    found = []
    for path in sorted((v.ROOT / 'profiles').glob('*.json')):
        data = json.loads(path.read_text())
        if path.name == 'direct.json':
            found += list(data.values())
        elif isinstance(data, dict) and 'challenge_file' in data:
            found.append(data)
    return found


class ToolPinTests(unittest.TestCase):
    def test_every_profile_uses_a_tool_file_with_the_one_nanoda_pin(self):
        files = {p.get('tools_file', 'profiles/tools.json') for p in profiles()}
        self.assertEqual(files, {'profiles/tools.json', 'profiles/anthropic-tools.json', 'profiles/tools-v4.35.0.json', 'profiles/tools-chain.json',
                                 'profiles/tools-v4.33.0-rc2.json', 'profiles/tools-incore-v4.35.0.json',
                                 'profiles/tools-incore-v4.36.0.json'})
        # tools-v4.36.0.json has no board since union-closed moved to the in-core check (task 49290141); it stays for a
        # rollback (one profile line).
        for name in files | {'profiles/tools-v4.36.0.json'}:
            pins = json.loads((v.ROOT / name).read_text())
            if pins.get('checker') == 'incore':
                # An in-core tools file builds no Comparator or landrun; nanoda only for a board with nanoda on (test_incore.py).
                self.assertEqual(pins.get('nanoda', NANODA), NANODA, name)
                continue
            self.assertEqual(pins['nanoda'], NANODA, name)
            self.assertTrue(all(v.SHA.fullmatch(pins[k]) for k in ['comparator', 'lean4export', 'landrun', 'nanoda']), name)


    def test_lean4export_patches_match_their_pins(self):
        """profiles/tools.json patches lean4export 076e8e5 with PR #52 (print) and PR #60 (parse); docs/execution.md,
        Patched lean4export. Since 2026-12-16 (Lead GO, #384) profiles/anthropic-tools.json patches its lean4export
        15f6055 with the same two files. Since 2026-12-19 tools-v4.35.0.json (lean4export 5a9a355) has them too.
        tools-v4.33.0-rc2.json (critical-line zeros) had them from 96dfabe to the confirm smoke #410, whose export was not
        back near the unpatched #364, so it is exactly as before again: no lean4export patches (Lead, 2026-12-19).
        Drop them when upstream merges both and the pins move past them."""
        for name, pin in [('profiles/tools.json', '076e8e57707e813375e8f9da8bf989799ace9680'),
                          ('profiles/anthropic-tools.json', '15f6055e299ad5b89345e533cc2192f4cc00f659'),
                          ('profiles/tools-v4.36.0.json', '5a9a355dc6c5fd82b69058d433e2ae2e8dfbf8fe'),
                          ('profiles/tools-v4.35.0.json', '5a9a355dc6c5fd82b69058d433e2ae2e8dfbf8fe'),
                          ('profiles/tools-incore-v4.36.0.json', '5a9a355dc6c5fd82b69058d433e2ae2e8dfbf8fe')]:
            pins = json.loads((v.ROOT / name).read_text())
            self.assertEqual(pins['lean4export'], pin, name)
            self.assertEqual([x['file'] for x in pins['lean4export_patches']],
                             ['patches/lean4export-pr52-natlit-print.patch', 'patches/lean4export-natlit-parse.patch'], name)
            for item in pins['lean4export_patches']:
                self.assertEqual(v.digest(v.ROOT / item['file']), item['sha256'], item['file'])
        rc2 = json.loads((v.ROOT / 'profiles/tools-v4.33.0-rc2.json').read_text())
        self.assertEqual(rc2['lean4export'], '9fb131bb100eb32ccf6836f14e4f8328d13b6792')
        self.assertNotIn('lean4export_patches', rc2)
        # The patched 15f6055 + Comparator 3927ad3 was built and its NatTest passed on Lean v4.33.1 only (desktop,
        # 2026-12-16). A board on that tool file with another toolchain needs that build repeated first.
        self.assertEqual({p['lean_toolchain'] for p in profiles() if p.get('tools_file') == 'profiles/anthropic-tools.json'},
                         {'leanprover/lean4:v4.33.1'})
        self.assertTrue((v.ROOT / 'tests/lean/NatTest.lean').is_file())
        # Task 66e56b49: tools-v4.36.0.json (union-closed) patches lean4export 5a9a355, whose Export.lean is the one of
        # 076e8e5. The patched build and its NatTest passed on Lean v4.36.0 only (desktop, 2026-12-19).
        self.assertLessEqual({p['lean_toolchain'] for p in profiles() if p.get('tools_file') == 'profiles/tools-v4.36.0.json'},
                             {'leanprover/lean4:v4.36.0'})
        # tools-v4.35.0.json (grh-measure): the patched build and its NatTest passed on Lean v4.35.0 only (desktop,
        # 2026-12-19; also on v4.33.0-rc2 for the file that has dropped them since).
        # tools-incore-v4.35.0.json (task 49290141) has the same lean4export pin and patches.
        # tools-incore-v4.36.0.json (union-closed, task 49290141) too, on the build of tools-v4.36.0.json.
        for name, toolchain in [('profiles/tools-v4.35.0.json', 'leanprover/lean4:v4.35.0'),
                                ('profiles/tools-incore-v4.35.0.json', 'leanprover/lean4:v4.35.0'),
                                ('profiles/tools-incore-v4.36.0.json', 'leanprover/lean4:v4.36.0')]:
            self.assertEqual({p['lean_toolchain'] for p in profiles() if p.get('tools_file') == name}, {toolchain}, name)

    def test_the_hash_consing_patch_is_on_every_tool_file_after_the_natlit_patches(self):
        """verifier#384: profiles/anthropic-tools.json (Lean v4.33.1, Lead: v3 adopted, narrow pin first, 2026-12-18), then
        tools.json and tools-chain.json (Lean v4.34.1, Lead GO after the prime-gaps smoke, 2026-12-18) apply the
        hash-consing patch after the natlit patches, under lean4export_identity_patches, so setup compares the exporter
        with and without it (verifier.exporter_identity_test). tools-v4.36.0.json has it since it was made (task 66e56b49),
        tools-v4.33.0-rc2.json (critical-line zeros) and tools-v4.35.0.json (grh-measure, integer-factoring) do not: their
        Lean units run at the memory cap. With the patch, the critical-line smoke's export took 728 s instead of 395 s, with
        2.2 GB more memory (#407 against #364), and the GRH smoke's no-cache peak rose from 94% to 100% of the cap (#409
        against #386; Lead, 2026-12-19). Both keep the natlit patches."""
        for name in ['profiles/anthropic-tools.json', 'profiles/tools.json', 'profiles/tools-chain.json', 'profiles/tools-v4.36.0.json']:
            items = json.loads((v.ROOT / name).read_text())['lean4export_identity_patches']
            self.assertEqual([x['file'] for x in items], ['patches/lean4export-expr-hashcons.patch'], name)
            self.assertEqual(v.digest(v.ROOT / items[0]['file']), items[0]['sha256'], name)
            self.assertEqual(items[0]['sha256'], 'e6989f990da1daa8f92b66d0ca54833239e6925bd2ea8b92c5b490ce1db301ba', name)
        for name in ['profiles/tools-v4.33.0-rc2.json', 'profiles/tools-v4.35.0.json']:
            self.assertNotIn('lean4export_identity_patches', json.loads((v.ROOT / name).read_text()), name)
        # The identity evidence covers these toolchains only (desktop builds, 2026-12-18): a board on another toolchain
        # needs that build repeated first. tools.json boards are held to v4.34.1 by the replay-marker test below.
        # tools-v4.36.0.json: the identity self-test passed on Lean v4.36.0 (desktop, 2026-12-19, task 66e56b49).
        for name, toolchain in [('profiles/anthropic-tools.json', 'leanprover/lean4:v4.33.1'),
                                ('profiles/tools-chain.json', 'leanprover/lean4:v4.34.1'),
                                ('profiles/tools-v4.36.0.json', 'leanprover/lean4:v4.36.0')]:
            self.assertLessEqual({p['lean_toolchain'] for p in profiles() if p.get('tools_file') == name}, {toolchain}, name)
        # It edits Export.lean only.
        text = (v.ROOT / 'patches/lean4export-expr-hashcons.patch').read_text()
        self.assertEqual([line for line in text.splitlines() if line.startswith('diff --git')], ['diff --git a/Export.lean b/Export.lean'])

    def test_the_chain_tool_file_is_tools_json_plus_the_comparator_patch(self):
        """profiles/tools-chain.json (runner github-chain, docs/execution.md, Segmented check): the same pins as
        profiles/tools.json, and the reviewed Comparator patch. No other tool file patches Comparator."""
        chain = json.loads((v.ROOT / 'profiles/tools-chain.json').read_text())
        patches = chain.pop('comparator_patches')
        plain = json.loads((v.ROOT / 'profiles/tools.json').read_text())
        plain.pop('comparator_nanoda_patches')  # a chain runs no nanoda (docs/execution.md), so it needs no thread patch
        self.assertEqual(chain, plain)
        self.assertNotIn('comparator_nanoda_patches', chain)
        self.assertEqual([x['file'] for x in patches], ['patches/comparator-segmented-check.patch'])
        for item in patches:
            self.assertEqual(v.digest(v.ROOT / item['file']), item['sha256'], item['file'])
        for name in ['profiles/tools.json', 'profiles/anthropic-tools.json', 'profiles/tools-v4.35.0.json', 'profiles/tools-v4.33.0-rc2.json',
                     'profiles/tools-v4.36.0.json']:
            self.assertNotIn('comparator_patches', json.loads((v.ROOT / name).read_text()), name)

    def test_the_v4_33_1_chain_tool_file_is_anthropic_tools_plus_the_ported_patch(self):
        """Task 752c443d: profiles/tools-chain-v4.33.1.json (only for a source of profiles/pinned.json) has the pins of
        anthropic-tools.json and the port of the segmented check to Comparator 3927ad3. The port adds the same code as
        comparator-segmented-check.patch: the added lines differ only in comments and in the one line of the self-test
        that calls Lean's own replay, which takes an Environment in v4.33.1."""
        chain = json.loads((v.ROOT / 'profiles/tools-chain-v4.33.1.json').read_text())
        patches = chain.pop('comparator_patches')
        plain = json.loads((v.ROOT / 'profiles/anthropic-tools.json').read_text())
        plain.pop('comparator_nanoda_patches')  # a chain runs no nanoda
        self.assertEqual(chain, plain)
        self.assertEqual([x['file'] for x in patches], ['patches/comparator-3927ad3-segmented-check.patch'])
        self.assertEqual(v.digest(v.ROOT / patches[0]['file']), patches[0]['sha256'])

        def added(name):
            text = (v.ROOT / 'patches' / name).read_text()
            text = '\n'.join(l[1:] for l in text.splitlines() if l.startswith('+') and not l.startswith('+++'))
            return [l for l in re.sub(r'/-.*?-/', '', text, flags=re.S).splitlines() if l.strip()]
        old, new = added('comparator-segmented-check.patch'), added('comparator-3927ad3-segmented-check.patch')
        self.assertGreater(len(new), 300)
        self.assertEqual(len(old), len(new))
        self.assertEqual([(a, b) for a, b in zip(old, new) if a != b],
                         [('    let _ ← (← emptyKernelEnv).replay m', '    let _ ← (← mkEmptyEnvironment).replay m')])

    def test_the_3927ad3_nanoda_patch(self):
        """Task bf4c5245 (Lead GO B+, 2026-12-20): Comparator 3927ad3 (anthropic-tools.json: 3sum, apsp, average-sensitivity,
        prime-gaps) wrote no num_threads and no stack_size_bytes, so nanoda ran one worker with a 32 MiB stack, and with
        enable_nanoda it replayed the solution in the Lean kernel a second time after nanoda (about 148 min on #393). The
        patch reads the thread count and the stack from the controller's variables and, only when nanoda is enabled, runs
        no Lean replay and prints the marker that kernel_outcome reads instead. Without nanoda (the Lean unit), runKernel
        always runs."""
        pins = json.loads((v.ROOT / 'profiles/anthropic-tools.json').read_text())
        self.assertEqual(pins['comparator'], '3927ad383f208ae977c340a91c48ac9b497d2097')
        items = pins['comparator_nanoda_patches']
        self.assertEqual([x['file'] for x in items], ['patches/comparator-3927ad3-nanoda.patch'])
        self.assertEqual(v.digest(v.ROOT / items[0]['file']), items[0]['sha256'])
        text = (v.ROOT / items[0]['file']).read_text()
        added = [l[1:] for l in text.splitlines() if l.startswith('+') and not l.startswith('+++')]
        removed = [l[1:] for l in text.splitlines() if l.startswith('-') and not l.startswith('---')]
        self.assertEqual([l for l in text.splitlines() if l.startswith('diff --git')], ['diff --git a/Main.lean b/Main.lean'])
        # The only removed line is the unconditional second replay; it comes back only in the else branch of the nanoda test.
        self.assertEqual(removed, ['  result := result <|> (← runKernel solution)'])
        code = [l for l in added if l.strip() and not l.strip().startswith('--')]
        self.assertEqual(code[-3:], ['    IO.println "BOS nanoda unit: no second Lean kernel replay (the Lean unit runs it)"', '  else',
                                     '    result := result <|> (← runKernel solution)'])
        self.assertIn(f'    IO.println "{verdicts.NANODA_NO_SECOND_REPLAY}"', added)
        self.assertEqual(sum('runKernel' in l for l in code), 1)
        self.assertIn('      ("num_threads", nanodaThreads),', added)
        self.assertIn('      ("stack_size_bytes", nanodaStackBytes),', added)
        self.assertEqual([text.count(f'+      | some "{n}" => {n}') for n in v.NANODA_STACK_MIB], [1, 1, 1])
        self.assertEqual([text.count(f'+      | some "{n}" => {n}') for n in [2, 3, 4]], [1, 1, 1])
        self.assertIn('+      | _ => 1', text)  # unset keeps nanoda's own default: one worker
        # Per board start (Lead): 3sum at 2 threads, the other three at 1 (as before). The 4, 2, 1 retry stays.
        direct = json.loads((v.ROOT / 'profiles/direct.json').read_text())
        users = {k: p.get('nanoda_threads_start') for k, p in direct.items()
                 if isinstance(p, dict) and p.get('tools_file') == 'profiles/anthropic-tools.json'}
        self.assertEqual(users, {'3sum': 2, 'apsp': 1, 'average-sensitivity': 1, 'prime-gaps': 1})

    def test_the_no_second_replay_patch(self):
        """Task 0319641f (Lead GO, 2026-12-20, the same conditions as bf4c5245): Comparator d03acab and e3dcf30 (the same
        Main.lean) ran every external kernel (nanoda) and then always runBuiltinKernel, so the nanoda unit replayed the
        solution in the Lean kernel a second time. The patch, last under comparator_nanoda_patches, runs runBuiltinKernel
        only when no external kernel is configured (the Lean unit: enable_nanoda false) and prints the marker that
        kernel_outcome reads for the nanoda unit otherwise. Thread counts are unchanged."""
        text = (v.ROOT / 'patches/comparator-no-second-replay.patch').read_text()
        self.assertEqual([l for l in text.splitlines() if l.startswith('diff --git')], ['diff --git a/Main.lean b/Main.lean'])
        added = [l[1:] for l in text.splitlines() if l.startswith('+') and not l.startswith('+++')]
        removed = [l[1:] for l in text.splitlines() if l.startswith('-') and not l.startswith('---')]
        self.assertEqual(removed, ['  for (kernelName, kernelCommand) in ← getExternalKernels do',
                                   '  result := result <|> (← runBuiltinKernel solution)'])
        code = [l for l in added if l.strip() and not l.strip().startswith('--')]
        self.assertEqual(code, ['  let externalKernels ← getExternalKernels',
                                '  for (kernelName, kernelCommand) in externalKernels do',
                                '  if externalKernels.isEmpty then',
                                '    result := result <|> (← runBuiltinKernel solution)',
                                '  else',
                                f'    IO.println "{verdicts.NANODA_NO_SECOND_REPLAY}"'])
        # The Lean unit's config has no external kernel: prepare writes enable_nanoda false and no external_kernels.
        self.assertNotIn('external_kernels', (v.ROOT / 'scripts/verifier.py').read_text())
        # No thread count changes with it: the profiles on these tools files keep their nanoda_threads_start.
        direct = json.loads((v.ROOT / 'profiles/direct.json').read_text())
        starts = {k: p.get('nanoda_threads_start') for k, p in direct.items() if isinstance(p, dict)
                  and p.get('tools_file', 'profiles/tools.json') in ['profiles/tools.json', 'profiles/tools-v4.35.0.json', 'profiles/tools-v4.36.0.json']
                  and 'nanoda_threads_start' in p}
        self.assertEqual(starts, {'dft': 2})

    def test_the_nanoda_thread_patch_is_pinned_for_the_two_comparators_that_hard_code_four_threads(self):
        """Task be5e47b3: Comparator d03acab and e3dcf30 (profiles/tools.json, tools-v4.35.0.json) write "num_threads": 4 for
        nanoda; the patch reads COMPARATOR_NANODA_THREADS. The older Comparator pins (anthropic-tools.json,
        tools-v4.33.0-rc2.json) write no num_threads, so nanoda runs one worker there already: no patch. It is its own key,
        because comparator_patches also starts the segmented-check self-test (verifier.setup)."""
        for name in ['profiles/tools.json', 'profiles/tools-v4.35.0.json', 'profiles/tools-v4.36.0.json']:
            items = json.loads((v.ROOT / name).read_text())['comparator_nanoda_patches']
            self.assertEqual(items[0]['file'], 'patches/comparator-nanoda-threads.patch', name)
            self.assertEqual(len(items), 3, name)  # threads, replay-marker flush, no second replay (task 0319641f)
            self.assertEqual(v.digest(v.ROOT / items[0]['file']), items[0]['sha256'], name)
        for name in ['profiles/tools-v4.33.0-rc2.json', 'profiles/tools-chain.json']:
            self.assertNotIn('comparator_nanoda_patches', json.loads((v.ROOT / name).read_text()), name)
        # anthropic-tools.json (Comparator 3927ad3) has its own patch since task bf4c5245 (test_the_3927ad3_nanoda_patch).
        text = (v.ROOT / 'patches/comparator-nanoda-threads.patch').read_text()
        self.assertEqual((text.count('+      | some "1" => 1'), text.count('-      ("num_threads", 4),')), (1, 1))
        # verifier#226: the same patch passes nanoda's worker stack size, from COMPARATOR_NANODA_STACK_MIB (verifier.py NANODA_STACK_MIB).
        self.assertEqual([text.count(f'+      | some "{n}" => {n}') for n in v.NANODA_STACK_MIB], [1, 1, 1])
        self.assertEqual(text.count('+      ("stack_size_bytes", nanodaStackBytes),'), 1)
        # The two pinned Main.lean files are the same, so one patch fits both (checked on the clones, 2026-11-23).
        self.assertEqual(json.loads((v.ROOT / 'profiles/tools.json').read_text())['comparator'], 'd03acab154d269c06e60e4de7e4cc85deebff94b')
        self.assertEqual(json.loads((v.ROOT / 'profiles/tools-v4.35.0.json').read_text())['comparator'], 'e3dcf3083fc53d44b27a4431fabf7d43181583f5')
        self.assertEqual(json.loads((v.ROOT / 'profiles/tools-v4.36.0.json').read_text())['comparator'], 'e3dcf3083fc53d44b27a4431fabf7d43181583f5')


    def test_the_replay_marker_flush_patch_adds_one_flush_and_nothing_else(self):
        """Task 49290141 (Lead, 2026-12-16): Comparator prints "Running Lean default kernel on solution." with no flush, so
        the line stayed in the buffer until exit (desktop test, Lean v4.35.0 and v4.34.1). The patch adds one flush after
        it, after the nanoda patch, in the two tools files that carry that patch (Comparator d03acab and e3dcf30, the same
        Main.lean). tools.json since the Lead's wide GO (2026-12-16), on a desktop build of the patched Comparator on Lean
        v4.34.1, the toolchain of every board on it. It removes no line and adds no other code."""
        for name in ['profiles/tools.json', 'profiles/tools-v4.35.0.json', 'profiles/tools-v4.36.0.json']:
            items = json.loads((v.ROOT / name).read_text())['comparator_nanoda_patches']
            self.assertEqual([x['file'] for x in items], ['patches/comparator-nanoda-threads.patch',
                                                          'patches/comparator-flush-replay-marker.patch',
                                                          'patches/comparator-no-second-replay.patch'], name)
            self.assertEqual(v.digest(v.ROOT / items[1]['file']), items[1]['sha256'], name)
        # The build covers v4.34.1 only: a board on another toolchain must not reach this tools file unbuilt. A profile
        # with no tools_file takes tools.json too (verifier.setup: profile.get('tools_file', 'profiles/tools.json');
        # Reviewer: dft-e8, dft233, matrix-nine-fourths).
        direct = json.loads((v.ROOT / 'profiles/direct.json').read_text())
        others = [json.loads(p.read_text()) for p in (v.ROOT / 'profiles').glob('*.json')]
        on_tools = [profile for profile in [*direct.values(), *others] if isinstance(profile, dict) and 'lean_toolchain' in profile
                    and profile.get('tools_file', 'profiles/tools.json') == 'profiles/tools.json']
        self.assertGreaterEqual(len(on_tools), 13)
        for profile in on_tools:
            self.assertEqual(profile['lean_toolchain'], 'leanprover/lean4:v4.34.1', profile.get('challenge_file'))
        for name in ['profiles/anthropic-tools.json', 'profiles/tools-v4.33.0-rc2.json', 'profiles/tools-chain.json']:
            self.assertNotIn('comparator-flush-replay-marker', (v.ROOT / name).read_text(), name)
        lines = (v.ROOT / items[1]['file']).read_text().splitlines()
        changed = [line for line in lines if line[:1] in '+-' and not line.startswith(('+++', '---'))]
        code = [line for line in changed if not line.startswith('+  --')]
        self.assertEqual(code, ['+  (\u2190 IO.getStdout).flush'])
        self.assertTrue(all(line.startswith('+') for line in changed))
        self.assertEqual(len(changed), 3)
        at = lines.index('+  (\u2190 IO.getStdout).flush')
        self.assertEqual(lines[at - 3], '   IO.println "Running Lean default kernel on solution."')
        self.assertIn('def runBuiltinKernel', lines[at - 4])
        self.assertEqual(v.REPLAY_MARKER, b'\nRunning Lean default kernel on solution.\n')



class NoSecondReplayTests(unittest.TestCase):
    """Task bf4c5245 (Lead: the Lean unit always runs its own replay; no receipt can lack a Lean kernel replay)."""
    ACCEPT = ('Running nanoda kernel on solution\nnanoda kernel num_threads: 2\nnanoda kernel stack_size_bytes: 268435456\n'
              'Nanoda kernel accepts the solution\n' + verdicts.NANODA_NO_SECOND_REPLAY + '\nYour solution is okay!\n')

    def test_the_nanoda_unit_passes_without_a_second_replay_only_with_the_marker(self):
        self.assertEqual(verdicts.kernel_outcome('nanoda', 0, self.ACCEPT), {'status': 'passed', 'reason': 'comparator_acceptance'})
        no_marker = self.ACCEPT.replace(verdicts.NANODA_NO_SECOND_REPLAY + '\n', '')
        self.assertNotEqual(verdicts.kernel_outcome('nanoda', 0, no_marker)['status'], 'passed')
        # An unpatched Comparator (its second replay) still passes as before.
        old = no_marker.replace('Your solution', 'Running Lean default kernel on solution.\nLean default kernel accepts the solution\nYour solution')
        self.assertEqual(verdicts.kernel_outcome('nanoda', 0, old)['status'], 'passed')
        self.assertNotEqual(verdicts.kernel_outcome('nanoda', 1, self.ACCEPT)['status'], 'passed')

    def test_the_lean_unit_never_passes_on_the_marker(self):
        # The marker (or nanoda's lines) cannot stand in for the Lean kernel's own acceptance in the Lean unit.
        self.assertNotEqual(verdicts.kernel_outcome('lean', 0, self.ACCEPT)['status'], 'passed')
        lean = 'Running Lean default kernel on solution.\nLean default kernel accepts the solution\nYour solution is okay!\n'
        self.assertEqual(verdicts.kernel_outcome('lean', 0, lean)['status'], 'passed')
        self.assertNotEqual(verdicts.kernel_outcome('lean', 0, lean.replace('Lean default kernel accepts the solution\n', ''))['status'], 'passed')
        # So a passed receipt still needs kernels.lean passed from the Lean unit (admission), whatever nanoda says.
        receipt = {'axiom_audit': {'status': 'passed', 'reported_axioms': {'Race.bound': ['propext']}},
                   'theorems': {'Race.bound': {'reported_axioms': ['propext'], 'lean_kernel': 'pending_review', 'nanoda_kernel': 'passed'}},
                   'kernels': {'lean': {'status': 'pending_review'}, 'nanoda': {'status': 'passed'}}}
        self.assertEqual(verdicts.admission(receipt, ['Race.bound']), ('not_verified', 'lean_not_passed'))

    def test_a_3927ad3_stack_overflow_starts_a_larger_stack(self):
        # 3927ad3 runs nanoda under landrun and reports "Child exited with 134" (Main.lean runNanoda), not "nanoda exited".
        text = ("Running nanoda kernel on solution\nthread 'thread_1' (3054) has overflowed its stack\n"
                'fatal runtime error: stack overflow, aborting\nNanoda kernel rejected the solution\n'
                + verdicts.NANODA_NO_SECOND_REPLAY + '\nuncaught exception: Child exited with 134\n')
        self.assertTrue(verdicts.nanoda_stack_overflow('exit-code', text))
        self.assertFalse(verdicts.nanoda_stack_overflow('exit-code', text.replace('with 134', 'with 1')))


if __name__ == '__main__':
    unittest.main()
