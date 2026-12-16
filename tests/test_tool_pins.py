"""Tool pins shared by every profile. nanoda 8de7e0c4 (2026-10-29) replaced 3a240721 in all tool files on 2026-10-30
(Lead): it adds the nested-inductive recursor, inductive-block parser and Quot hardening fixes."""
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'scripts'))
import verifier as v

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
                                 'profiles/tools-v4.33.0-rc2.json'})
        for name in files:
            pins = json.loads((v.ROOT / name).read_text())
            self.assertEqual(pins['nanoda'], NANODA, name)
            self.assertTrue(all(v.SHA.fullmatch(pins[k]) for k in ['comparator', 'lean4export', 'landrun', 'nanoda']), name)


    def test_lean4export_patches_match_their_pins(self):
        """profiles/tools.json patches lean4export 076e8e5 with PR #52 (print) and PR #60 (parse); docs/execution.md,
        Patched lean4export. Since 2026-12-16 (Lead GO, #384) profiles/anthropic-tools.json patches its lean4export
        15f6055 with the same two files. Drop them when upstream merges both and the pins move past them."""
        for name, pin in [('profiles/tools.json', '076e8e57707e813375e8f9da8bf989799ace9680'),
                          ('profiles/anthropic-tools.json', '15f6055e299ad5b89345e533cc2192f4cc00f659')]:
            pins = json.loads((v.ROOT / name).read_text())
            self.assertEqual(pins['lean4export'], pin, name)
            self.assertEqual([x['file'] for x in pins['lean4export_patches']],
                             ['patches/lean4export-pr52-natlit-print.patch', 'patches/lean4export-natlit-parse.patch'], name)
            for item in pins['lean4export_patches']:
                self.assertEqual(v.digest(v.ROOT / item['file']), item['sha256'], item['file'])
        for name in ['profiles/tools-v4.35.0.json', 'profiles/tools-v4.33.0-rc2.json']:
            self.assertNotIn('lean4export_patches', json.loads((v.ROOT / name).read_text()), name)
        # The patched 15f6055 + Comparator 3927ad3 was built and its NatTest passed on Lean v4.33.1 only (desktop,
        # 2026-12-16). A board on that tool file with another toolchain needs that build repeated first.
        self.assertEqual({p['lean_toolchain'] for p in profiles() if p.get('tools_file') == 'profiles/anthropic-tools.json'},
                         {'leanprover/lean4:v4.33.1'})
        self.assertTrue((v.ROOT / 'tests/lean/NatTest.lean').is_file())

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
        for name in ['profiles/tools.json', 'profiles/anthropic-tools.json', 'profiles/tools-v4.35.0.json', 'profiles/tools-v4.33.0-rc2.json']:
            self.assertNotIn('comparator_patches', json.loads((v.ROOT / name).read_text()), name)

    def test_the_nanoda_thread_patch_is_pinned_for_the_two_comparators_that_hard_code_four_threads(self):
        """Task be5e47b3: Comparator d03acab and e3dcf30 (profiles/tools.json, tools-v4.35.0.json) write "num_threads": 4 for
        nanoda; the patch reads COMPARATOR_NANODA_THREADS. The older Comparator pins (anthropic-tools.json,
        tools-v4.33.0-rc2.json) write no num_threads, so nanoda runs one worker there already: no patch. It is its own key,
        because comparator_patches also starts the segmented-check self-test (verifier.setup)."""
        for name in ['profiles/tools.json', 'profiles/tools-v4.35.0.json']:
            items = json.loads((v.ROOT / name).read_text())['comparator_nanoda_patches']
            self.assertEqual(items[0]['file'], 'patches/comparator-nanoda-threads.patch', name)
            self.assertEqual(len(items), 2, name)
            self.assertEqual(v.digest(v.ROOT / items[0]['file']), items[0]['sha256'], name)
        for name in ['profiles/anthropic-tools.json', 'profiles/tools-v4.33.0-rc2.json', 'profiles/tools-chain.json']:
            self.assertNotIn('comparator_nanoda_patches', json.loads((v.ROOT / name).read_text()), name)
        text = (v.ROOT / 'patches/comparator-nanoda-threads.patch').read_text()
        self.assertEqual((text.count('+      | some "1" => 1'), text.count('-      ("num_threads", 4),')), (1, 1))
        # verifier#226: the same patch passes nanoda's worker stack size, from COMPARATOR_NANODA_STACK_MIB (verifier.py NANODA_STACK_MIB).
        self.assertEqual([text.count(f'+      | some "{n}" => {n}') for n in v.NANODA_STACK_MIB], [1, 1, 1])
        self.assertEqual(text.count('+      ("stack_size_bytes", nanodaStackBytes),'), 1)
        # The two pinned Main.lean files are the same, so one patch fits both (checked on the clones, 2026-11-23).
        self.assertEqual(json.loads((v.ROOT / 'profiles/tools.json').read_text())['comparator'], 'd03acab154d269c06e60e4de7e4cc85deebff94b')
        self.assertEqual(json.loads((v.ROOT / 'profiles/tools-v4.35.0.json').read_text())['comparator'], 'e3dcf3083fc53d44b27a4431fabf7d43181583f5')


    def test_the_replay_marker_flush_patch_adds_one_flush_and_nothing_else(self):
        """Task 49290141 (Lead, 2026-12-16): Comparator prints "Running Lean default kernel on solution." with no flush, so
        the line stayed in the buffer until exit (desktop test, Lean v4.35.0 and v4.34.1). The patch adds one flush after
        it, after the nanoda patch, in the two tools files that carry that patch (Comparator d03acab and e3dcf30, the same
        Main.lean). tools.json since the Lead's wide GO (2026-12-16), on a desktop build of the patched Comparator on Lean
        v4.34.1, the toolchain of every board on it. It removes no line and adds no other code."""
        for name in ['profiles/tools.json', 'profiles/tools-v4.35.0.json']:
            items = json.loads((v.ROOT / name).read_text())['comparator_nanoda_patches']
            self.assertEqual([x['file'] for x in items], ['patches/comparator-nanoda-threads.patch',
                                                          'patches/comparator-flush-replay-marker.patch'], name)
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


if __name__ == '__main__':
    unittest.main()
