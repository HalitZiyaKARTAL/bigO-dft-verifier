#!/usr/bin/env python3
"""Trusted controller. Never execute this file from a submission."""
import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import re
import shutil
import signal
import stat
import subprocess
import sys
import tarfile
import threading
import time
import urllib.parse
from datetime import datetime, timezone
from verdicts import (admission, chain_receipt, incore_nanoda_outcome, incore_nanoda_stack_overflow, incore_outcome, INCORE_UNITS,
                      kernel_outcome, NANODA_STACK_MIB, nanoda_stack_overflow)
import incore

ROOT = Path(__file__).resolve().parents[1]
ART = ROOT / 'artifacts'
WORK = Path(os.environ.get('RUNNER_TEMP', str(ROOT / '.work'))) / 'bos-verifier'
NAME = re.compile(r'[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*\Z')
SHA = re.compile(r'[0-9a-f]{40}\Z')
AXIOMS = ['propext', 'Quot.sound', 'Classical.choice']
# Total check deadline from prepare, in each job. Every job has timeout-minutes 350; after the deadline, finalize and the
# uploads took about 10 s on #187 (run 43148643813: finalize 0-1 s, receipt uploads 2 s each) and the build pack and its
# upload about 2 min. Was 320 min; darkhipo proposed about 348 min on verifier#187 (task b1457f08, Lead: about 335).
DEADLINE_SECONDS = 335 * 60


def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(path.suffix + '.tmp')
    tmp.write_text(json.dumps(value, indent=2, sort_keys=True) + '\n')
    tmp.replace(path)


def digest(path):
    h = hashlib.sha256()
    with path.open('rb') as f:
        for block in iter(lambda: f.read(1024 * 1024), b''):
            h.update(block)
    return h.hexdigest()


def receipt():
    return json.loads((ART / 'receipt.json').read_text())


def save(data):
    write_json(ART / 'receipt.json', data)


def command(args, label, cwd=None, env=None):
    print(f'{label}: started', flush=True)
    start = time.monotonic()
    with (ART / f'{label}.log').open('w') as log:
        p = subprocess.run([str(x) for x in args], cwd=cwd, env=env,
                           stdout=log, stderr=subprocess.STDOUT, check=False)
    data = receipt()
    data['steps'].append({'name': label, 'exit_code': p.returncode,
                          'wall_seconds': round(time.monotonic() - start, 3)})
    save(data)
    if p.returncode:
        raise RuntimeError(f'{label} failed with exit {p.returncode}; see artifact log')
    print(f'{label}: passed', flush=True)


# apt-get on the GitHub runner can fail for a short time (a mirror or network error): the build job of #360's requeue
# run 49546539366 stopped at apt-update with exit 100 (2026-12-15), and the verify job of the same run passed it a
# minute later. Only the runner package steps retry, before any submission code runs: up to APT_TRIES tries, with
# APT_WAITS seconds before try 2 and try 3. Every try keeps its own log and receipt step (label, label-try2, ...).
APT_TRIES = 3
APT_WAITS = (15, 45)


def command_retry(args, label, tries=APT_TRIES, waits=APT_WAITS):
    for n in range(1, tries + 1):
        name = label if n == 1 else f'{label}-try{n}'
        try:
            command(args, name)
            return
        except RuntimeError:
            if n == tries:
                raise
            print(f'{name}: failed; try {n + 1} of {tries} in {waits[n - 1]} s', flush=True)
            time.sleep(waits[n - 1])


def validate_request(request):
    url = request['repo_url']
    if not re.fullmatch(r'https://github\.com/[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+(?:\.git)?', url):
        raise ValueError('repo_url must be a public https://github.com/OWNER/REPO URL')
    if not SHA.fullmatch(request['commit']):
        raise ValueError('commit must be a complete lowercase 40-digit Git SHA')
    if 'direct_submission' in request:
        from submissions import resolve_request
        profile, names = resolve_request(request)
        return profile, names
    profile = None
    for p in sorted((ROOT / 'profiles').glob('*.json')):
        candidate = json.loads(p.read_text())
        if isinstance(candidate, dict) and candidate.get('challenge_file') == request['challenge_file']:
            profile = candidate
    if profile is None:
        raise ValueError('challenge_file is not a registered verifier-owned challenge')
    if request['lean_toolchain'] != profile['lean_toolchain']:
        raise ValueError('toolchain does not match the reviewed challenge profile')
    names = [n for n in re.split(r'[\s,]+', request['theorem_names'].strip()) if n]
    if not names or len(names) != len(set(names)) or any(
            not NAME.fullmatch(n) or n not in profile['theorem_names'] for n in names):
        raise ValueError('theorem_names must be distinct names from the challenge profile')
    if digest(ROOT / profile['challenge_file']) != profile['challenge_sha256']:
        raise ValueError('trusted challenge digest does not match its reviewed profile')
    return profile, names


def clone(url, sha, dest, label, sparse_paths=None):
    dest.mkdir(parents=True)
    # No submodules, hooks, credential helper, or submission build commands.
    command(['git', 'init', dest], label + '-init')
    common = ['git', '-C', dest, '-c', 'core.hooksPath=/dev/null',
              '-c', 'credential.helper=', '-c', 'protocol.file.allow=never',
              '-c', 'filter.lfs.required=false', '-c', 'filter.lfs.smudge=', '-c', 'filter.lfs.process=']
    command(common + ['fetch', '--depth=1', url, sha], label + '-fetch')
    if sparse_paths:
        command(common + ['sparse-checkout', 'set', '--no-cone', *sparse_paths], label + '-sparse')
    command(common + ['checkout', '--detach', 'FETCH_HEAD'], label + '-checkout')
    actual = subprocess.check_output(['git', '-C', dest, 'rev-parse', 'HEAD'], text=True).strip()
    if actual != sha:
        raise ValueError('fetched commit does not match the requested pin')


def strip_comments(text):
    """Lean nested block comments and line comments, preserving newlines."""
    out, depth, i = [], 0, 0
    while i < len(text):
        if text.startswith('/-', i):
            depth += 1; out.append('  '); i += 2
        elif depth and text.startswith('-/', i):
            depth -= 1; out.append('  '); i += 2
        elif not depth and text.startswith('--', i):
            end = text.find('\n', i)
            i = len(text) if end < 0 else end
        else:
            out.append(text[i] if not depth or text[i] == '\n' else ' '); i += 1
    if depth:
        raise ValueError('unclosed block comment in source')
    return ''.join(out)


def plan_sources(stage, root):
    """Only ordinary import headers are supported. Reject ambiguous planning."""
    done, visiting, order, closures = set(), set(), [], {}
    def visit(module):
        if module in done:
            return closures[module]
        if module in visiting:
            raise ValueError('cyclic submission imports')
        path = stage / (module.replace('.', '/') + '.lean')
        if not path.is_file():
            return set()  # fixed external package (checked by Lake)
        visiting.add(module)
        deps = set()
        for line in strip_comments(path.read_text()).splitlines():
            s = line.strip()
            if not s or s in ['prelude', 'module']:
                continue
            header = re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(.+)', s)
            if not header:
                break
            imports = header[1].split()
            if not imports or any(not NAME.fullmatch(n) for n in imports):
                raise ValueError('unsupported import header')
            for name in imports:
                if name.startswith('VerifierChallenge') or name.startswith('VerifierAudit'):
                    raise ValueError('submission imports a reserved verifier module')
                deps.add(name); deps.update(visit(name))
        visiting.remove(module); done.add(module); closures[module] = deps; order.append(module)
        return deps
    visit(root)
    if root not in done:
        raise ValueError('solution module is missing')
    chains = []
    for module in order:
        if chains and chains[-1][-1] in closures[module]:
            chains[-1].append(module)
        else:
            chains.append([module])
    seen = set()
    for chain in chains:
        for module in chain:
            if not (closures[module] & done) <= seen:
                raise ValueError('build order has an unmet local dependency')
            seen.add(module)
    return chains


def chain_targets(profile, chains, split):
    # Split run (BOS_SPLIT, the issue jobs of a split profile): job 1 built the solution, so the shim makes one Lake call
    # (docs/execution.md). A PR or maintainer run of a split profile has no build job and keeps the chains.
    if split:
        if profile.get('runner') not in ['github-split', 'github-chain']:
            raise ValueError('a split run needs a split profile')
        return profile['solution_module'] + '\n'
    return ''.join(chain[-1] + '\n' for chain in chains)


# The Lean options that a solution dependency, or a profile for its submission roots (source_lean_options), may set:
# those of a reviewed upstream build (eth, integer factoring; maxSynthPendingDepth = 3 of Axiom Math's PrimeGapsLib,
# 2026-11-06). A new option needs review; Comparator and nanoda re-check every exported term in any case.
LEAN_OPTION_NAMES = {'autoImplicit', 'relaxedAutoImplicit', 'exponentiation.threshold', 'pp.unicode.fun',
                     'maxSynthPendingDepth', 'maxHeartbeats'}
# An option whose value must stay inside a reviewed range (Lead, 2026-12-14, verifier #327). maxHeartbeats is an
# elaboration resource limit, not a soundness option: Comparator, the kernel replay and the axiom audit are
# unchanged by it, and the job deadline still bounds the real cost. The GRH proof that an integer-factoring
# submission imports sets 4000000 in its own lakefile and sets it in none of its 803 files, so a dependency must be
# able to keep its upstream value. 0 means "no limit" in Lean and is refused; the cap is the reviewed maximum.
# A profile's value must EQUAL the value in the dependency's own upstream lakefile (4000000 for the GRH package); the
# cap is the ceiling of the reviewed range, not a licence to raise a budget. A bounded option takes no boolean.
LEAN_OPTION_BOUNDS = {'maxHeartbeats': (1, 8_000_000)}
# A data file that a profile admits in the submission roots (source_data_suffixes): a regular file read by the
# submission's own build code (the prime gaps certificate JSON that Axiom Math's PrimeGapsCert reads with
# IO.FS.readFile), never built or run. Each path part is an ordinary name; the size cap is per file.
DATA_SUFFIXES = {'.json'}
DATA_PART = re.compile(r'[A-Za-z0-9_][A-Za-z0-9_.-]{0,127}')
DATA_MAX_BYTES = 1_000_000


def lean_options(options):
    """Lake [leanOptions] lines: reviewed option names, and boolean or non-negative integer values only."""
    if not isinstance(options, dict) or not options:
        raise ValueError('lean_options must be a non-empty object')
    lines = ''
    for name, value in sorted(options.items()):
        if not isinstance(name, str) or name not in LEAN_OPTION_NAMES:
            raise ValueError('Lean option name is not in LEAN_OPTION_NAMES')
        if isinstance(value, bool) and name in LEAN_OPTION_BOUNDS:
            raise ValueError('a bounded Lean option takes an integer inside its reviewed range, not a boolean')
        if isinstance(value, bool):
            lines += f'{name} = {"true" if value else "false"}\n'
        elif type(value) is int and value >= 0:
            low, high = LEAN_OPTION_BOUNDS.get(name, (0, None))
            if value < low or (high is not None and value > high):
                raise ValueError('Lean option value is outside its reviewed range')
            lines += f'{name} = {value}\n'
        else:
            raise ValueError('a Lean option value must be a boolean or a non-negative integer')
    return lines


def lakefile(roots, manifest_file='profiles/lake-manifest.json', auto_implicit=False, root_options=None):
    # A profile may keep Lean's default autoImplicit=true when its upstream build does
    # (integer factoring). It only changes how sources elaborate; Comparator checks the result.
    # root_options gives a root the Lean options of its own upstream build (a solution dependency's
    # lean_options); Lake applies a library's leanOptions after the package's.
    result = '''name = "Verifier"
version = "0.1.0"
[leanOptions]
autoImplicit = false
[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4.git"
rev = "d13f23b723b8a846827a245b89c10fc7d3f11612"
'''
    manifest = json.loads((ROOT / manifest_file).read_text())
    mathlib = next(p for p in manifest['packages'] if p['name'] == 'mathlib')
    result = result.replace('d13f23b723b8a846827a245b89c10fc7d3f11612', mathlib['rev'])
    if auto_implicit is not False:
        if auto_implicit is not True:
            raise ValueError('auto_implicit must be a boolean')
        result = result.replace('autoImplicit = false', 'autoImplicit = true')
    root_options = root_options or {}
    if set(root_options) - set(roots):
        raise ValueError('Lean options for a root that is not built')
    for name in roots:
        if not NAME.fullmatch(name):
            raise ValueError('invalid library name')
        result += f'\n[[lean_lib]]\nname = {json.dumps(name)}\n'
        if name in root_options:
            result += '[lean_lib.leanOptions]\n' + lean_options(root_options[name])
    return result


def source_root_options(profile):
    """The Lean options of the profile's own submission roots (source_lean_options), merged with those of its
    solution dependencies. The profile is trusted; the submission cannot set an option."""
    dependencies = profile.get('solution_dependencies', [])
    options = dependency_root_options(dependencies, profile['source_roots'])
    if 'source_lean_options' in profile:
        lean_options(profile['source_lean_options'])
        for root in profile['source_roots']:
            options[root] = profile['source_lean_options']
    if 'challenge_lean_options' in profile:
        options.update(dict.fromkeys(CHALLENGE_ROOTS, challenge_lean_options(profile, options)))
    return options


# The challenge and audit libraries of our own lakefile (Lead, 2026-12-15, task 49290141). By default they get only the
# package options (autoImplicit = false). A statement that is a copy of an upstream file must elaborate as that file
# does upstream, and option-dependent elaboration (maxSynthPendingDepth = 3 can change which instance terms the
# elaborator finds) needs the upstream options. They were not the cause of the GRH mismatch of #373/#382: that was a
# copy of one definition without the definitions before it (docs/execution.md, copied statements).
CHALLENGE_ROOTS = ['VerifierChallenge', 'VerifierAudit']


def challenge_lean_options(profile, root_options):
    """A profile's challenge_lean_options: reviewed names and values (lean_options), and EQUAL to the options of one
    of its own submission or dependency roots, so the challenge can only elaborate as an upstream file of the same
    build does. It adds no option of its own."""
    options = profile['challenge_lean_options']
    lean_options(options)
    if options not in root_options.values():
        raise ValueError('challenge_lean_options must equal the Lean options of a submission or dependency root')
    return options


def data_suffixes(profile):
    suffixes = profile.get('source_data_suffixes', [])
    if not isinstance(suffixes, list) or not set(suffixes) <= DATA_SUFFIXES:
        raise ValueError('source_data_suffixes must name reviewed data suffixes only')
    return set(suffixes)


def dependency_root_options(dependencies, source_roots):
    """Each root of a solution dependency with lean_options gets those options.
    A dependency root must not be a submission root, a Verifier* root or a reserved root: this fails at
    prepare, before the build (build_roots refuses the last two again in pack and unpack)."""
    options = {}
    for dep in dependencies:
        for root in dep['source_roots']:
            if root in source_roots or root.startswith('Verifier') or root in RESERVED_ROOTS:
                raise ValueError('a solution dependency root must not be a submission, Verifier or reserved root')
        if 'lean_options' not in dep:
            continue
        lean_options(dep['lean_options'])
        for root in dep['source_roots']:
            if root in options and options[root] != dep['lean_options']:
                raise ValueError('two solution dependencies give one root different Lean options')
            options[root] = dep['lean_options']
    return options


def prepare():
    ART.mkdir(exist_ok=True)
    selected_path = os.environ.get('BOS_REQUEST_PATH')
    selected_flags = json.loads(Path(selected_path).read_text()) if selected_path else {}
    data = {'schema_version': 1, 'test_only': selected_flags.get('test_only', False), 'started_unix': time.time(), 'status': 'preparing',
            'verifier_commit': os.environ.get('BOS_VERIFIER_COMMIT', os.environ.get('GITHUB_SHA')),
            'run_url': f"https://github.com/{os.environ.get('GITHUB_REPOSITORY', '')}/actions/runs/{os.environ.get('GITHUB_RUN_ID', '')}",
            'steps': [], 'kernels': {'lean': {'status': 'not_started'}, 'nanoda': {'status': 'not_started'}},
            'axiom_audit': {'status': 'not_started'}}
    # A maintainer smoke's short build deadline (smoke.dispatch, smoke_build_minutes; task 3a0d2fb4): only on a
    # test_only run, never on a real submission.
    if 'smoke_build_seconds' in selected_flags:
        seconds = selected_flags['smoke_build_seconds']
        if selected_flags.get('test_only') is not True or type(seconds) is not int or not 1800 <= seconds <= 18000:
            raise ValueError('smoke_build_seconds is only for a test_only smoke, from 1800 to 18000')
        data['smoke_build_seconds'] = seconds
    save(data)
    request_path = os.environ.get('BOS_REQUEST_PATH')
    event = json.loads(Path(request_path or os.environ['GITHUB_EVENT_PATH']).read_text())
    request = event['inputs']
    profile, names = validate_request(request)
    if 'lake_workers_start' in profile and (type(profile['lake_workers_start']) is not int
                                            or profile['lake_workers_start'] not in LAKE_WORKERS):
        raise ValueError('lake_workers_start must be one of the Lake worker counts')
    if 'nanoda_threads_start' in profile and (type(profile['nanoda_threads_start']) is not int
                                              or profile['nanoda_threads_start'] not in NANODA_THREADS):
        raise ValueError('nanoda_threads_start must be one of the nanoda thread counts')
    check_large_check_swap(profile)
    check_nanoda_profile(profile)
    check_chain_profile(profile, request)
    check_incore_profile(profile)
    WORK.mkdir(parents=True, exist_ok=False)
    (WORK / 'control').mkdir(); (WORK / 'tools').mkdir()
    write_json(WORK / 'control/request.json', {'request': request, 'profile': profile, 'names': names})
    data.update(request=request, profile=profile, theorem_names=names)
    save(data)
    clone_options = {'sparse_paths': profile['sparse_paths']} if profile.get('sparse_paths') else {}
    clone(request['repo_url'], request['commit'], WORK / 'clone', 'submission', **clone_options)
    sources = [(WORK / 'clone', request.get('source_subdir', profile.get('source_subdir', '')),
                profile['source_roots'], profile.get('source_prefixes', []), data_suffixes(profile))]
    dependencies = profile.get('solution_dependencies', [])
    for index, dep in enumerate(dependencies):
        location = WORK / f'solution-dependency-{index}'
        clone(dep['repo_url'], dep['commit'], location, f'solution-dependency-{index}')
        if dep.get('patch_file'):
            patch_file = ROOT / dep['patch_file']
            if digest(patch_file) != dep['patch_sha256']:
                raise ValueError('solution compatibility patch digest mismatch')
            command(['git', '-C', location, 'apply', '--check', patch_file], f'solution-dependency-{index}-patch-check')
            command(['git', '-C', location, 'apply', patch_file], f'solution-dependency-{index}-patch')
        sources.append((location, dep.get('source_subdir', ''), dep['source_roots'], [], set()))
    data = receipt(); data['solution_dependencies'] = dependencies; save(data)
    stage = WORK / 'stage'; stage.mkdir()
    hashes, total = {}, 0
    for location, subdir, roots, prefixes, allowed in sources:
        tracked = subprocess.check_output(['git', '-C', location, 'ls-tree', '-rz', 'HEAD'])
        for entry in tracked.split(b'\0'):
            if not entry:
                continue
            meta, rawpath = entry.split(b'\t', 1); mode = meta.split()[0]
            source_rel = Path(rawpath.decode('utf-8'))
            rel = source_rel
            if subdir:
                try:
                    rel = source_rel.relative_to(subdir)
                except ValueError:
                    continue
            if not rel.parts or rel.parts[0].removesuffix('.lean') not in roots or rel.suffix not in {'.lean'} | allowed:
                continue
            if prefixes and not any(rel.is_relative_to(prefix) for prefix in prefixes):
                continue
            source = location / source_rel
            if rel.suffix != '.lean':
                # A data file inside a submission root (source_data_suffixes), not a module: never built or run.
                if mode != b'100644' or len(rel.parts) < 2 or not all(DATA_PART.fullmatch(part) for part in rel.parts):
                    raise ValueError('only regular data files with ordinary names inside a source root are admitted')
                if source.stat().st_size > DATA_MAX_BYTES:
                    raise ValueError('individual data file exceeds 1 MB')
            else:
                module = '.'.join(rel.with_suffix('').parts)
                if mode != b'100644' or not NAME.fullmatch(module):
                    raise ValueError('only regular Lean source files with ordinary module names are admitted')
                if source.stat().st_size > 20_000_000:
                    raise ValueError('individual Lean source exceeds 20 MB')
            total += source.stat().st_size
            if total > 150_000_000:
                raise ValueError('Lean source input exceeds 150 MB')
            target = stage / rel
            if target.exists():
                raise ValueError('solution dependency collides with a staged source module')
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source, target); hashes[str(rel)] = digest(target)
    write_json(ART / 'source-sha256.json', hashes)
    chains = plan_sources(stage, profile['solution_module'])
    write_json(WORK / 'control/chains.json', chains)
    (WORK / 'control/chain-targets.txt').write_text(chain_targets(profile, chains, os.environ.get('BOS_SPLIT') == 'true'))
    if 'direct_submission' in request:
        from submissions import challenge_source
        (stage / 'VerifierChallenge.lean').write_text(challenge_source(request['direct_submission']))
    else:
        shutil.copyfile(ROOT / profile['challenge_file'], stage / 'VerifierChallenge.lean')
    data = receipt(); data['generated_challenge_sha256'] = digest(stage / 'VerifierChallenge.lean'); save(data)
    (stage / 'VerifierAudit.lean').write_text('import ' + profile['solution_module'] + '\n' +
                                           ''.join('#print axioms ' + n + '\n' for n in names))
    (stage / 'lakefile.toml').write_text(lakefile(profile['source_roots'] + [root for dep in dependencies for root in dep['source_roots']] + ['VerifierChallenge', 'VerifierAudit'], profile.get('manifest_file', 'profiles/lake-manifest.json'), profile.get('auto_implicit', False), source_root_options(profile)))
    (stage / 'lean-toolchain').write_text(request['lean_toolchain'] + '\n')
    shutil.copyfile(ROOT / profile.get('manifest_file', 'profiles/lake-manifest.json'), stage / 'lake-manifest.json')
    (stage / '.lake/build').mkdir(parents=True); (stage / '.lake/packages').mkdir()
    (stage / '.lake/config').mkdir()
    (WORK / 'scratch').mkdir()
    for kernel in ['lean', 'nanoda']:
        write_json(WORK / f'control/{kernel}.json', {'challenge_module': 'VerifierChallenge',
                   'solution_module': profile['solution_module'], 'theorem_names': names,
                   'definition_names': [], 'permitted_axioms': AXIOMS, 'enable_nanoda': kernel == 'nanoda'})
    data = receipt(); data['status'] = 'prepared'; data['source_file_count'] = len(hashes); save(data)


def apply_exporter_patches(pins, exporter, key='lean4export_patches', label='tool-exporter'):
    """The reviewed lean4export patches of this tool file, in order (docs/execution.md, Patched lean4export). Each
    patch file must match its pinned sha256; `git apply --check` first, so a patch that does not fit stops setup.
    The same for the Comparator patches (key comparator_patches: the segmented check, docs/execution.md)."""
    for item in pins.get(key, []):
        patch = ROOT / item['file']
        if patch.parent != ROOT / 'patches' or digest(patch) != item['sha256']:
            raise ValueError(f'{key} checksum mismatch: {item["file"]}')
        command(['git', '-C', exporter, 'apply', '--check', patch], f'{label}-patch-check-' + patch.stem)
        command(['git', '-C', exporter, 'apply', patch], f'{label}-patch-' + patch.stem)


# The self-test export of the segmented check: these constants of Lean's own Init and their closure (about 630
# constants, theorems, definitions, inductive types, the quotient and the three axioms), and the primitive targets that
# Comparator's statement check needs in a challenge export (Main.lean primitiveTargets).
SELFTEST_TARGETS = ['Nat.add_comm', 'Nat.lt_irrefl', 'List.length', 'List.length_append', 'funext', 'Classical.em',
                    'List.map_append', 'Nat.mod_lt', 'Nat.add', 'Nat.sub', 'Nat.mul', 'Nat.pow', 'Nat.gcd', 'Nat.div',
                    'Nat.mod', 'Nat.beq', 'Nat.ble', 'Nat.land', 'Nat.lor', 'Nat.xor', 'Nat.shiftLeft', 'Nat.shiftRight',
                    'String.ofList', 'Char.ofNat', 'List', 'eagerReduce', 'Nat', 'String', 'String.mk', 'Char', 'optParam',
                    'autoParam', 'semiOutParam', 'outParam', 'Quot', 'Quot.mk', 'Quot.lift', 'Quot.ind', 'propext',
                    'Quot.sound', 'Classical.choice']


def segment_self_test(tools, lean, env):
    """Trusted, before any submission code: the segmented check gives the same result as Lean's own replay
    (`--bos-selftest`: one segment and segments of 7, 23 and 97 declarations, on the export as it is and on three
    tampered copies), and the CLI mode stops at its deadline and continues (docs/execution.md, Segmented check)."""
    folder = WORK / 'control/selftest'; folder.mkdir()
    exporter = tools / 'comparator/.lake/packages/lean4export/.lake/build/bin/lean4export'
    comparator = tools / 'comparator/.lake/build/bin/comparator'
    export = folder / 'init.export'
    print('segment-selftest-export: started', flush=True)
    with export.open('wb') as out:
        subprocess.run([str(lean / 'lake'), 'env', str(exporter), 'Init', '--', *SELFTEST_TARGETS],
                       cwd=tools / 'comparator', env=env, stdout=out, check=True)
    command([comparator, '--bos-selftest', export, '7', '23', '97'], 'segment-selftest', tools / 'comparator', env)
    write_json(folder / 'config.json', {'challenge_module': 'Init', 'solution_module': 'Init',
                                         'theorem_names': ['Nat.add_comm', 'List.length_append'], 'definition_names': [],
                                         'permitted_axioms': AXIOMS, 'enable_nanoda': False})
    # A budget of 1 ms: the parse takes longer, so the segment checks one declaration and stops.
    first, rest = folder / 'first.json', folder / 'rest.json'
    command([comparator, '--bos-check', folder / 'config.json', export, export, first, '0', '1', '0', '0'],
            'segment-selftest-deadline', tools / 'comparator', env)
    command([comparator, '--bos-check', folder / 'config.json', export, '-', rest, '1', '0', '0', '0'],
            'segment-selftest-continue', tools / 'comparator', env)
    # segment_parts: 3 parts stop after at most a third of the constants, at a linked point.
    part = folder / 'part.json'
    command([comparator, '--bos-check', folder / 'config.json', export, '-', part, '1', '0', '0', '3'],
            'segment-selftest-parts', tools / 'comparator', env)
    a, b, c = json.loads(first.read_text()), json.loads(rest.read_text()), json.loads(part.read_text())
    if not (a['status'] == 'stopped' and a['compare'] == 'passed' and (a['from'], a['to']) == (0, 1)
            and b['status'] == 'passed' and b['complete'] is True and b['from'] == 1 and b['hash_from'] == a['hash_to']
            and b['quot_post_check'] == 'passed' and b['to'] > 100):
        raise ValueError('segmented check self-test: the deadline stop or the continuation is wrong')
    if not (c['status'] == 'stopped' and c['from'] == 1 and c['hash_from'] == a['hash_to'] and 1 < c['to'] == c['stop_at']
            and c['stop_at'] == 1 + -(-c['constants'] // 3) and c['to'] < b['to']):
        raise ValueError('segmented check self-test: the segment_parts stop is wrong')
    write_json(ART / 'segment-selftest.json', {'first': a, 'rest': b, 'parts': c})


def exporter_self_test(exporter, folder, lean, env):
    """tests/lean/NatTest.lean in a copy of the patched exporter source: the patched natVal print and parse must
    give the same results as Lean's own, and stay fast on a 1.9 M-digit value. Runs before any submission code."""
    shutil.copytree(exporter, folder, ignore=shutil.ignore_patterns('.lake', '.git'))
    shutil.copyfile(ROOT / 'tests/lean/NatTest.lean', folder / 'NatTest.lean')
    with (folder / 'lakefile.toml').open('a') as f:
        f.write('\n[[lean_exe]]\nname = "nattest"\nroot = "NatTest"\n')
    command([lean / 'lake', 'build', 'nattest'], 'build-nattest', folder, env)
    command([folder / '.lake/build/bin/nattest'], 'nattest', folder, env)


# The identity self-test of lean4export_identity_patches (verifier#384): such a patch changes how lean4export finds an
# expression it has already written, never what it writes. IDENTITY_LITERALS Nat literals with the same low 64 bits
# (so the same Lean hash, as in #384's export) and pairs of definitions that differ only in binder names.
IDENTITY_LITERALS = 2000
IDENTITY_TWINS = 50


def identity_fixture(folder, toolchain):
    """Writes the fixture package (own code, generated here) and returns the names to export."""
    lines, names, x = ['-- Generated by scripts/verifier.py identity_fixture: the lean4export identity self-test.'], [], 1
    for i in range(IDENTITY_LITERALS):
        x = (x * 6364136223846793005 + 1442695040888963407) % 2 ** 64
        lines.append(f'def lit{i} : Nat := {((x | 1) * 10 ** 40 + i) << 64}')
        names.append(f'lit{i}')
    for i in range(IDENTITY_TWINS):
        lines.append(f'def twinA{i} : Nat -> Nat -> Nat := fun a b => a + b * lit{i}')
        lines.append(f'def twinB{i} : Nat -> Nat -> Nat := fun x y => x + y * lit{i}')
        lines.append(f'theorem twinT{i} (n : Nat) : twinA{i} n 0 = twinB{i} n 0 := rfl')
        names += [f'twinA{i}', f'twinB{i}', f'twinT{i}']
    (folder / 'IdentityFixture.lean').write_text('\n'.join(lines) + '\n')
    (folder / 'lakefile.toml').write_text('name = "identityfixture"\n\n[[lean_lib]]\nname = "IdentityFixture"\n')
    (folder / 'lean-toolchain').write_text(toolchain + '\n')
    return names


def export_digest(lean, exporter, args, cwd, env, label):
    """One export to a pipe: sha256 and size only, no file. A receipt step and a log, as command()."""
    print(f'{label}: started', flush=True)
    start, h, size = time.monotonic(), hashlib.sha256(), 0
    with (ART / f'{label}.log').open('w') as log:
        p = subprocess.Popen([str(lean / 'lake'), 'env', str(exporter), *args], cwd=cwd, env=env,
                             stdout=subprocess.PIPE, stderr=log)
        for block in iter(lambda: p.stdout.read(1 << 20), b''):
            h.update(block)
            size += len(block)
        code = p.wait()
    data = receipt()
    data['steps'].append({'name': label, 'exit_code': code, 'wall_seconds': round(time.monotonic() - start, 3)})
    save(data)
    if code:
        raise RuntimeError(f'{label} failed with exit {code}; see artifact log')
    print(f'{label}: passed', flush=True)
    return {'sha256': h.hexdigest(), 'bytes': size}


def exporter_identity_test(exporter, reference, tools, toolchain, lean, env):
    """Trusted, before any submission code: the exporter with lean4export_identity_patches and the reference (the same
    source without them) must write the same bytes for all of Init, with and without --export-mdata, and for the
    fixture. A difference stops setup (docs/execution.md, Hash-consed lean4export)."""
    command([lean / 'lake', 'build', 'lean4export'], 'build-exporter-reference', reference, env)
    fixture = tools / 'identity-fixture'; fixture.mkdir()
    names = identity_fixture(fixture, toolchain)
    command([lean / 'lake', 'build', 'IdentityFixture'], 'build-identity-fixture', fixture, env)
    bins = {'reference': reference / '.lake/build/bin/lean4export', 'patched': exporter / '.lake/build/bin/lean4export'}
    cases = [('init', tools / 'comparator', ['Init']), ('init-mdata', tools / 'comparator', ['--export-mdata', 'Init']),
             ('fixture', fixture, ['IdentityFixture', '--', *names])]
    results = {}
    for case, cwd, args in cases:
        results[case] = {kind: export_digest(lean, path, args, cwd, env, f'exporter-identity-{case}-{kind}')
                         for kind, path in bins.items()}
        write_json(ART / 'exporter-identity.json', results)
        if results[case]['reference'] != results[case]['patched']:
            raise ValueError(f'lean4export identity self-test: the {case} export differs from the reference exporter')


# The reviewed runner image (task 07840cc3, 2026-11-14): every job pins runs-on ubuntu-24.04. On ubuntu-26.04
# (AppArmor 5) the bwrap profile below is not at this path, and setup failed with exit 2 (verifier #195, run
# 43622382618). Another image stops setup with a clear reason, before any build: fail closed.
RUNNER_UBUNTU = '24.04'
OS_RELEASE = Path('/etc/os-release')
BWRAP_PROFILE = Path('/usr/share/apparmor/extra-profiles/bwrap-userns-restrict')


def require_runner_image():
    fields = dict(line.split('=', 1) for line in OS_RELEASE.read_text().splitlines() if '=' in line)
    found = (fields.get('ID', '').strip('"'), fields.get('VERSION_ID', '').strip('"'))
    if found != ('ubuntu', RUNNER_UBUNTU):
        raise RuntimeError(f'unsupported runner image: {found[0][:20]} {found[1][:20]} (the verifier runs on Ubuntu {RUNNER_UBUNTU} only)')


def require_bwrap_profile():
    if not BWRAP_PROFILE.is_file():
        raise RuntimeError(f'unsupported runner image: {BWRAP_PROFILE} is missing (the verifier runs on Ubuntu {RUNNER_UBUNTU} only)')


def build_comparator_tools(pins, tools, toolchain, lean, env):
    """Setup's Comparator and lean4export: clone the pins, apply the reviewed patches, build, and run the self-tests of
    the patches. Its own function so the desktop build evidence runs the same code (docs/execution.md)."""
    clone('https://github.com/leanprover/comparator.git', pins['comparator'], tools / 'comparator', 'tool-comparator')
    exporter = tools / 'comparator/.lake/packages/lean4export'
    exporter.parent.mkdir(parents=True)
    clone('https://github.com/leanprover/lean4export.git', pins['lean4export'], exporter, 'tool-exporter')
    apply_exporter_patches(pins, exporter)
    # The output-neutral patches (docs/execution.md, Hash-consed lean4export) come last; a copy of the source before
    # them is the reference exporter of their self-test.
    reference = tools / 'lean4export-reference' if pins.get('lean4export_identity_patches') else None
    if reference:
        shutil.copytree(exporter, reference, ignore=shutil.ignore_patterns('.lake', '.git'))
        apply_exporter_patches(pins, exporter, 'lean4export_identity_patches', 'tool-exporter-identity')
    apply_exporter_patches(pins, tools / 'comparator', 'comparator_patches', 'tool-comparator')
    apply_exporter_patches(pins, tools / 'comparator', 'comparator_nanoda_patches', 'tool-comparator-nanoda')
    for folder in [tools / 'comparator', exporter, *([reference] if reference else [])]:
        (folder / 'lean-toolchain').write_text(toolchain + '\n')
    command([lean / 'lake', 'build', 'lean4export', 'comparator'], 'build-comparator', tools / 'comparator', env)
    if pins.get('lean4export_patches'):
        exporter_self_test(exporter, tools / 'nattest', lean, env)
    if reference:
        exporter_identity_test(exporter, reference, tools, toolchain, lean, env)
    if pins.get('comparator_patches'):
        segment_self_test(tools, lean, env)


# The in-core check (task 49290141, Lead GO 2026-12-20, option A; docs/execution.md, In-core check). A tools file with
# "checker": "incore" has no Comparator: the check is Lean's own `lake comparator --challenge-from-export
# --solution-from-export` (v4.35.0+), split in two units so that each has its own memory cap. Our lean4export (with its
# reviewed patches) makes the two exports. Slice 1 runs only on a github-split profile with nanoda off.
INCORE_TOOL_KEYS = {'checker', 'lean4export', 'elan_version', 'elan_tar_sha256', 'lean4export_patches', 'nanoda'}
INCORE_REQUIRED_KEYS = {'checker', 'lean4export', 'elan_version', 'elan_tar_sha256'}


def tool_pins(profile):
    return json.loads((ROOT / profile.get('tools_file', 'profiles/tools.json')).read_text())


def check_incore_profile(profile):
    """prepare (and setup again) refuse an in-core tools file with another checker value or any key outside
    INCORE_TOOL_KEYS (a Comparator, nanoda or identity patch key would be ignored, so it must not be there), and an
    in-core tools file on a chain profile, or on a profile with the nanoda pass on when the file has no nanoda pin
    (slice 2: the plain github runner and the nanoda unit)."""
    pins = tool_pins(profile)
    if 'checker' not in pins:
        return
    if pins['checker'] != 'incore' or set(pins) - INCORE_TOOL_KEYS or not INCORE_REQUIRED_KEYS <= set(pins):
        raise ValueError('an in-core tools file has checker "incore" and only the keys of the in-core check')
    if profile.get('runner', 'github') not in ['github', 'github-split']:
        raise ValueError('the in-core check runs only on a github or github-split profile, not in a check chain')
    if profile.get('nanoda') is not False and 'nanoda' not in pins:
        raise ValueError('an in-core tools file needs the nanoda pin for a profile with the nanoda pass on')


def incore_check():
    """True when this job's profile (control/request.json, written by prepare) uses an in-core tools file."""
    profile = json.loads((WORK / 'control/request.json').read_text())['profile']
    return tool_pins(profile).get('checker') == 'incore'


def exporter_binary():
    """Our lean4export: built alone for the in-core check, as a Comparator package otherwise."""
    alone = WORK / 'tools/lean4export'
    if alone.is_dir():
        return alone / '.lake/build/bin/lean4export'
    return WORK / 'tools/comparator/.lake/packages/lean4export/.lake/build/bin/lean4export'


def incore_compare_binary():
    return WORK / 'tools/bos-compare/.lake/build/bin/bos-compare'


def incore_primitives():
    """The names of primitiveTargets in our BosCompare.lean, after the exact compare with the toolchain's Check.lean."""
    upstream = toolchain_dir() / incore.UPSTREAM_CHECK
    if not upstream.is_file():
        raise ValueError('the toolchain has no lake/Lake/CLI/Check.lean source: the in-core check cannot start')
    return incore.check_primitives(upstream.read_text(), (ROOT / incore.COMPARE_SOURCE).read_text())


def build_incore_tools(pins, tools, toolchain, lean, env):
    """Setup of the in-core check: our lean4export alone at its pin with its reviewed patches (NatTest as before), and
    bos-compare built from scripts/incore against the toolchain's own Lake library. Then the self-tests: our copy of
    primitiveTargets is the toolchain's, and our two units give upstream's verdict on every fixture."""
    exporter = tools / 'lean4export'
    clone('https://github.com/leanprover/lean4export.git', pins['lean4export'], exporter, 'tool-exporter')
    apply_exporter_patches(pins, exporter)
    (exporter / 'lean-toolchain').write_text(toolchain + '\n')
    command([lean / 'lake', 'build', 'lean4export'], 'build-exporter', exporter, env)
    if pins.get('lean4export_patches'):
        exporter_self_test(exporter, tools / 'nattest', lean, env)
    incore_primitives()
    compare = tools / 'bos-compare'
    compare.mkdir()
    for name in ['BosCompare.lean', 'lakefile.toml']:
        shutil.copyfile(ROOT / 'scripts/incore' / name, compare / name)
    (compare / 'lean-toolchain').write_text(toolchain + '\n')
    command([lean / 'lake', 'build', 'bos-compare'], 'build-bos-compare', compare, env)
    incore_self_test(lean, env)


def incore_self_test(lean, env):
    """Trusted, before any submission code: upstream `lake comparator --challenge-from-export --solution-from-export
    --inadvisably-no-sandbox` and our compare unit + Lean kernel unit give the same verdict on each fixture
    (incore.SELFTEST_CASES), exports made by our lean4export as in a real check. A rejection by the compare step must
    print upstream's error line, byte for byte. Any difference stops setup."""
    folder = WORK / 'control/incore-selftest'; folder.mkdir()
    empty = folder / 'empty'; empty.mkdir()
    for name in incore.EXPORTER_SOURCES:
        shutil.copyfile(ROOT / 'tests/lean/incore' / (name + '.lean'), folder / (name + '.lean'))
    config = {'challenge_module': 'Challenge', 'solution_module': 'Good', 'theorem_names': ['goal'],
              'definition_names': [], 'permitted_axioms': AXIOMS}
    write_json(folder / 'config.json', config)
    names = incore.export_names(config, incore_primitives())
    test_env = dict(env, LEAN_PATH=f'{toolchain_dir() / "lib/lean"}:{folder}')
    # The exporter leg: our lean4export and the toolchain's bundled leanexport (upstream's exporter) must write the same
    # bytes for every source, so the verdicts below are also upstream's verdicts on upstream's own exports.
    exporters = {}
    for name in incore.EXPORTER_SOURCES:
        command([lean / 'lean', '-o', folder / (name + '.olean'), folder / (name + '.lean')], 'incore-selftest-lean-' + name,
                folder, test_env)
        for path, exporter in [(folder / (name + '.export'), exporter_binary()), (folder / (name + '.leanexport'), lean / 'leanexport')]:
            with path.open('wb') as out:
                subprocess.run([str(exporter), name, '--', *names], cwd=folder, env=test_env, stdout=out, check=True)
        exporters[name] = {'bytes': (folder / (name + '.export')).stat().st_size, 'sha256': digest(folder / (name + '.export')),
                           'leanexport_sha256': digest(folder / (name + '.leanexport'))}
        if exporters[name]['sha256'] != exporters[name]['leanexport_sha256']:
            write_json(ART / 'incore-selftest.json', {'exporters': exporters})
            raise ValueError(f'in-core self-test: our lean4export and leanexport differ on {name}')
    good = (folder / 'Good.export').read_text()
    (folder / 'ChangedPrimitive.export').write_text(incore.changed_primitive(good))
    (folder / 'KernelReject.export').write_text(incore.kernel_reject(good))
    results = {'exporters': exporters}
    for case, expected in incore.SELFTEST_CASES:
        solution = folder / (case + '.export')
        up = subprocess.run([str(lean / 'lake'), 'comparator', '--config', str(folder / 'config.json'),
                             '--challenge-from-export', str(folder / 'Challenge.export'), '--solution-from-export', str(solution),
                             '--inadvisably-no-sandbox'], cwd=empty, env=env, capture_output=True, text=True, timeout=600)
        c1 = subprocess.run([str(incore_compare_binary()), str(folder / 'config.json'), str(folder / 'Challenge.export'),
                             str(solution)], cwd=empty, env=env, capture_output=True, text=True, timeout=600)
        c2 = subprocess.run([str(lean / 'leanchecker'), '--silent', '--from-export', str(solution)], cwd=empty,
                            env=dict(env, LEAN_ABORT_ON_PANIC='1'), capture_output=True, text=True,
                            timeout=600) if c1.returncode == 0 else None
        ours = 'accept' if c1.returncode == 0 and c2.returncode == 0 else 'compare' if c1.returncode != 0 else 'kernel'
        row = {'upstream_exit': up.returncode, 'compare_exit': c1.returncode,
               'leanchecker_exit': c2.returncode if c2 else None, 'expected': expected, 'ours': ours,
               'upstream_error': incore.error_line(up.stdout + up.stderr), 'compare_error': incore.error_line(c1.stdout + c1.stderr)}
        results[case] = row
        upstream_verdict = 'accept' if up.returncode == 0 else 'reject'
        # Exit 2 (upstream) is 'could not start', never a verdict; bos-compare uses the same codes.
        if (ours != expected or upstream_verdict != ('accept' if expected == 'accept' else 'reject')
                or up.returncode not in [0, 1] or c1.returncode not in [0, 1]):
            write_json(ART / 'incore-selftest.json', results)
            raise ValueError(f'in-core self-test: {case} gave upstream exit {up.returncode} and ours {ours}, expected {expected}')
        if expected == 'compare' and (row['compare_error'] is None or row['compare_error'] != row['upstream_error']):
            write_json(ART / 'incore-selftest.json', results)
            raise ValueError(f'in-core self-test: {case}: the compare error line is not upstream\'s')
    write_json(ART / 'incore-selftest.json', results)
    print('in-core self-test: our exports equal leanexport\'s, and all cases give upstream\'s verdict', flush=True)


def setup():
    profile = json.loads((WORK / 'control/request.json').read_text())['profile']
    pins = json.loads((ROOT / profile.get('tools_file', 'profiles/tools.json')).read_text())
    request = json.loads((WORK / 'control/request.json').read_text())['request']
    tools = WORK / 'tools'
    require_runner_image()
    command_retry(['sudo', 'apt-get', 'update'], 'apt-update')
    command_retry(['sudo', 'apt-get', 'install', '-y', 'bubblewrap', 'build-essential', 'pkg-config', 'libssl-dev', 'apparmor', 'apparmor-profiles'], 'apt-tools')
    # Ubuntu ships the bwrap policy in the optional profiles package.
    # Load its exact packaged file; keep global userns restrictions enabled.
    require_bwrap_profile()
    command(['sudo', 'apparmor_parser', '-r', str(BWRAP_PROFILE)], 'bwrap-apparmor-policy')
    # Only preinstalled SDKs on this disposable GitHub VM; never user/source paths.
    command(['sudo', 'rm', '-rf', '--', '/usr/share/dotnet', '/usr/local/lib/android', '/opt/ghc',
             '/usr/local/.ghcup'], 'runner-sdk-space')
    url = f"https://github.com/leanprover/elan/releases/download/{pins['elan_version']}/elan-x86_64-unknown-linux-gnu.tar.gz"
    command(['curl', '--fail', '--location', '--output', tools / 'elan.tar.gz', url], 'elan-download')
    if digest(tools / 'elan.tar.gz') != pins['elan_tar_sha256']:
        raise ValueError('elan archive checksum mismatch')
    command(['tar', '-xzf', tools / 'elan.tar.gz', '-C', tools], 'elan-unpack')
    env = dict(os.environ, ELAN_HOME=str(tools / 'elan'), LEAN_NUM_THREADS='4')
    command([tools / 'elan-init', '-y', '--no-modify-path', '--default-toolchain', 'none'], 'elan-install', env=env)
    command([tools / 'elan/bin/elan', 'toolchain', 'install', request['lean_toolchain']], 'lean-install', env=env)
    lean = toolchain_dir() / 'bin'
    if not (lean / 'lean').is_file():
        raise ValueError('reviewed toolchain layout is unavailable')
    env['PATH'] = str(lean) + ':' + env['PATH']
    if pins.get('checker') == 'incore':
        # The in-core check (docs/execution.md, In-core check): no Comparator, nanoda or landrun.
        check_incore_profile(profile)
        build_incore_tools(pins, tools, request['lean_toolchain'], lean, env)
        if 'nanoda' in pins:
            clone('https://github.com/ammkrn/nanoda_lib.git', pins['nanoda'], tools / 'nanoda', 'tool-nanoda')
            command(['cargo', 'build', '--release', '--locked', '-j', '2'], 'build-nanoda', tools / 'nanoda', env)
    else:
        build_comparator_tools(pins, tools, request['lean_toolchain'], lean, env)
        clone('https://github.com/ammkrn/nanoda_lib.git', pins['nanoda'], tools / 'nanoda', 'tool-nanoda')
        command(['cargo', 'build', '--release', '--locked', '-j', '2'], 'build-nanoda', tools / 'nanoda', env)
        clone('https://github.com/Zouuup/landrun.git', pins['landrun'], tools / 'landrun', 'tool-landrun')
        command(['go', 'build', '-o', str(tools / 'landrun/landrun'), 'cmd/landrun/main.go'], 'build-landrun', tools / 'landrun', env)
    cache = WORK / 'cache'; cache.mkdir()
    (cache / 'lakefile.toml').write_text(lakefile([], profile.get('manifest_file', 'profiles/lake-manifest.json')))
    (cache / 'lean-toolchain').write_text(request['lean_toolchain'] + '\n')
    shutil.copyfile(ROOT / profile.get('manifest_file', 'profiles/lake-manifest.json'), cache / 'lake-manifest.json')
    packages = cache / '.lake/packages'; packages.mkdir(parents=True)
    for item in json.loads((cache / 'lake-manifest.json').read_text())['packages']:
        clone(item['url'], item['rev'], packages / item['name'], 'dependency-' + item['name'])
    env['MATHLIB_CACHE_DIR'] = str(WORK / 'mathlib-downloads')
    command([lean / 'lake', 'exe', 'cache', 'get'], 'mathlib-cache', cache, env)
    inputs = {}
    for h in packages.glob('**/.lake/build/**/*.hash'):
        if not re.fullmatch('[0-9a-fA-F]{16}', h.read_text()):
            target = Path(str(h)[:-5])
            if target.is_file():
                inputs[target] = 'binary'
    lock = packages / 'proofwidgets/widget/package-lock.json'
    if lock.is_file(): inputs[lock] = 'text'
    hash_inputs = WORK / 'control/cache-hash-inputs.txt'
    hash_inputs.write_text(''.join(f'{kind}\t{path}\n' for path, kind in sorted(inputs.items())))
    command([lean / 'lean', '--run', ROOT / 'scripts/CacheHashes.lean', hash_inputs], 'cache-hash-metadata', ROOT, env)
    # The shim only serializes dependency chains; it uses the unchanged real Lake.
    bin_dir = WORK / 'control/bin'; bin_dir.mkdir()
    profile = json.loads((WORK / 'control/request.json').read_text())['profile']
    command(['cc', '-O2', '-Wall', '-Wextra',
             '-DREAL_LAKE=' + json.dumps(str(lean / 'lake')),
             '-DCONTROL=' + json.dumps(str(WORK / 'control')),
             '-DSOLUTION_MODULE=' + json.dumps(profile['solution_module']),
             ROOT / 'scripts/lake-shim.c', '-o', bin_dir / 'lake'], 'build-lake-adapter')
    shutil.copyfile(ROOT / 'scripts/inside.py', WORK / 'control/inside.py')
    if pins.get('checker') == 'incore':
        binaries = {'lean': lean / 'lean', 'lean4export': exporter_binary(), 'bos-compare': incore_compare_binary(),
                    'leanchecker': lean / 'leanchecker',
                    **({'nanoda': tools / 'nanoda/target/release/nanoda_bin'} if 'nanoda' in pins else {})}
    else:
        binaries = {'lean': lean / 'lean', 'comparator': tools / 'comparator/.lake/build/bin/comparator',
                    'lean4export': exporter_binary(),
                    'nanoda': tools / 'nanoda/target/release/nanoda_bin', 'landrun': tools / 'landrun/landrun'}
    write_json(ART / 'tool-sha256.json', {name: digest(path) for name, path in binaries.items()})
    # Compile only our Lake configuration before making its cache immutable.
    # `lean --version` elaborates no submission source. This stays offline.
    command(sandbox_args(config_write=True) + [str(lean / 'lake'), 'env', 'lean', '--version'],
            'trusted-lake-config')
    data = receipt(); data['tool_pins'] = pins; data['status'] = 'tools_ready'; save(data)


def toolchain_dir():
    request = json.loads((WORK / 'control/request.json').read_text())['request']
    return WORK / 'tools/elan/toolchains' / request['lean_toolchain'].replace('/', '--').replace(':', '---')


def sandbox_args(config_write=False, scratch=None, exports=None):
    """scratch: the folder that the sandbox sees as /tmp (default WORK/scratch). A segmented check gets a new empty one
    (chain.py), so that nothing an earlier unit of the job left there reaches it. exports: a folder bound read-only at its
    own path (the in-core check's compare and Lean kernel units, verify_incore)."""
    tools, stage, control = WORK / 'tools', WORK / 'stage', WORK / 'control'
    lean = toolchain_dir()
    args = ['/usr/bin/bwrap', '--unshare-all', '--die-with-parent', '--new-session',
            '--ro-bind', '/usr', '/usr', '--symlink', 'usr/bin', '/bin',
            '--symlink', 'usr/lib', '/lib', '--symlink', 'usr/lib64', '/lib64',
            '--ro-bind', '/etc/ld.so.cache', '/etc/ld.so.cache',
            '--proc', '/proc', '--dev', '/dev', '--ro-bind', str(stage), str(stage),
            '--bind', str(stage / '.lake/build'), str(stage / '.lake/build'),
            '--ro-bind', str(WORK / 'cache/.lake/packages'), str(stage / '.lake/packages'),
            '--ro-bind', str(tools), str(tools), '--ro-bind', str(control), str(control),
            '--bind', str(scratch or WORK / 'scratch'), '/tmp', '--chdir', str(stage), '--clearenv']
    if config_write:
        args += ['--bind', str(stage / '.lake/config'), str(stage / '.lake/config')]
    if exports:
        args += ['--ro-bind', str(exports), str(exports)]
    if Path('/etc/alternatives/which').exists():
        args += ['--ro-bind', '/etc/alternatives/which', '/etc/alternatives/which']
    env = {'PATH': f'{control}/bin:{lean}/bin:/usr/bin:/bin', 'HOME': '/tmp', 'TMPDIR': '/tmp',
           'LEAN_NUM_THREADS': '4', 'COMPARATOR_LANDRUN': str(tools / 'landrun/landrun'),
           'COMPARATOR_LEAN4EXPORT': str(exporter_binary()),
           'COMPARATOR_NANODA': str(tools / 'nanoda/target/release/nanoda_bin')}
    for k, v in env.items(): args += ['--setenv', k, v]
    return args


# Lean starts one more worker thread each time a pool task waits on another task (Task.get,
# IO.wait), with no upper bound (src/runtime/object.cpp, task_manager::wait_for). One large
# module can so need hundreds of threads: on 2026-10-21 PR #29 (one 1.8 MB module of 694
# decide theorems) failed with "failed to create thread" at TasksMax=512. MemoryMax still
# bounds the memory of these threads.
TASKS_MAX = 4096

# Lake starts one Lean process per worker of its task pool, and LEAN_NUM_THREADS sets the size of that pool
# (Lean v4.34.1 src/runtime/object.cpp get_lean_num_threads; that Lake has no -j option). A Lean process
# ignores the variable (src/Lean/Shell.lean defaultNumThreads), so it only sets how many modules build at once.
# The 14G cap is for the whole unit: on verifier#182 four large modules at once hit it (oom-kill at Lake job
# 4214/6130, and again after 124 s when job 2 continued at 4). After an oom-kill during the build, the build
# continues in a new unit with the next count. Lake keeps each finished module.
LAKE_WORKERS = (4, 3, 2, 1)


# nanoda threads (task be5e47b3, Lead 2026-11-23): Comparator hard-codes 4 threads for nanoda (Main.lean runExternalKernel,
# "num_threads": 4). With patches/comparator-nanoda-threads.patch it reads COMPARATOR_NANODA_THREADS. After an oom-kill of
# the nanoda check, with the build finished, the check starts again in a new unit with the next count, as the build does with
# Lake workers. Every attempt repeats the export and the Lean replay, so a retry starts only when the time left is at least
# the wall time of the attempt that was killed (a retry that cannot end would hold the queue lease to the deadline). A
# submission never sets it: the controller writes control/nanoda-threads.txt, outside the submission's writable namespace.
# Only the Comparator pins with the patch read it (key comparator_nanoda_patches: tools.json, tools-v4.35.0.json,
# tools-v4.36.0.json, and since task bf4c5245 anthropic-tools.json with its own 3927ad3 patch); tools-v4.33.0-rc2.json
# gives nanoda no num_threads, which means one worker.
# The profile's nanoda_threads_start (a reviewed file, like lake_workers_start) starts the sequence lower: for a maintainer
# smoke run, or for a board whose nanoda keeps being killed. Any other value starts at 4.
NANODA_THREADS = (4, 2, 1)

# nanoda stack (verifier#226, Lead 2026-11-26): NANODA_STACK_MIB and nanoda_stack_overflow are in verdicts.py, because the
# requeue (queue_lease.py) reads the same rule. The patch (patches/comparator-nanoda-threads.patch) reads
# COMPARATOR_NANODA_STACK_MIB, which inside.py sets only from control/nanoda-stack.txt (controller-written, like the thread
# count). Every nanoda check starts at the first size; after a stack overflow it starts again with the next size and the same
# thread count, under the same time rule as the thread retry.


def first_nanoda_threads(data):
    profile = data.get('profile')
    start = profile.get('nanoda_threads_start') if isinstance(profile, dict) else None
    return start if type(start) is int and start in NANODA_THREADS else NANODA_THREADS[0]


def first_lake_workers(data):
    """The count that the last build attempt of this run used: the earlier stage of this job (lake_workers),
    else the build job before this one (build.attempts, restored by unpack). Else the profile's lake_workers_start
    (task b1457f08: darkhipo measured on verifier#187 that the 4, 3 and 2 worker attempts of Catalan 295 cost 85 min
    before 1 worker passed). Any other value starts at 4."""
    jobs = data.get('lake_workers')
    if jobs is None:
        build = data.get('build')
        attempts = build.get('attempts') if isinstance(build, dict) else None
        jobs = attempts[-1].get('lake_jobs') if isinstance(attempts, list) and attempts and isinstance(attempts[-1], dict) else None
    if jobs is None:
        profile = data.get('profile')
        jobs = profile.get('lake_workers_start') if isinstance(profile, dict) else None
    return jobs if type(jobs) is int and jobs in LAKE_WORKERS else LAKE_WORKERS[0]


def build_unfinished(text):
    """True when the log of one check shows fewer finished Lake chains (the shim's 'exit=0' lines) than chain targets."""
    targets = [line for line in (WORK / 'control/chain-targets.txt').read_text().splitlines() if line]
    return len(re.findall(r'^VERIFIER source chain \d+: exit=0 seconds=', text, re.M)) < len(targets)


SWAP_BYTES = 16 * 1024**3
SWAP_DIR = Path('/mnt')  # The runner's spare disk; tests point it elsewhere.
# A chain's export and check units (chain.py): the swap file takes the free disk of SWAP_DIR less
# CHAIN_SWAP_DISK_RESERVE, from SWAP_BYTES up to CHAIN_SWAP_MAX_BYTES, in whole GiB (Lead, 2026-11-14: the 3-SAT
# export is larger than #187's, whose one-job check peaked at 13.5 GB RAM + 3.1 GB swap). Other units keep SWAP_BYTES.
CHAIN_SWAP_MAX_BYTES = 64 * 1024**3
CHAIN_SWAP_DISK_RESERVE = 10 * 1024**3


def kernel_swap_limit(kernel):
    """MemorySwapMax of a check unit. nanoda: Comparator retains its parsed proof while the external kernel runs.
    lean, in a split run only: the build is done in job 1, and the builtin replay of one large declaration can pass
    the 14G cap (task b1457f08, verifier#187: one declaration took RSS to 11.6 GB, unit peak 13.2 GB, 0.3 GB swap).
    Builds keep no swap, so an oom-kill during a build still restarts it with fewer Lake workers. Only a chain's build
    gets swap, once, after an oom-kill at one Lake worker (build, swap_retry)."""
    split = os.environ.get('BOS_SPLIT') == 'true'
    # A split profile with large_check_swap (critical-line zeros, verifier#264 smoke v2, run 48396510876: the Lean unit
    # peaked at 14.8 GB RAM with the 16 GiB swap full and was oom-killed at 598 s; nanoda too, at 4, 2 and 1 threads):
    # the check job's lean and nanoda units get a chain unit's swap, sized from the free disk.
    # The units of the in-core check (verify_incore) get the swap of the Lean unit: together they are its check.
    if split and kernel in ['lean', 'nanoda', *INCORE_UNITS] and large_check_swap():
        return chain_swap_bytes()
    if kernel == 'nanoda' or (kernel in ['lean', *INCORE_UNITS] and split):
        return SWAP_BYTES
    # A chain (chain.py): the export unit holds the whole export in memory, and a check unit replays it.
    if kernel in ['export', 'check']:
        return chain_swap_bytes()
    return 0


# Task 8a7e3fa9 (Lead, 2026-12-15, option A'): the check units that get the large swap (critical-line zeros) fill their
# 14 GiB RAM cap and swap for the whole check (#360, run 49554798198: Lean unit at the cap for 305 min, swap 32.2 GiB).
# Two such check jobs ended with no receipt, the runner lost (#334; #360, run 49161785215). These units get low CPU and
# I/O weights, so the runner agent and the OS keep their share under swap I/O. The RAM cap stays 14G: a lower cap would
# move more to swap, and #360's Lean check already used 91% of the job deadline. With no other load the weights cost
# no time. The runner-lost cause is not in the logs (GitHub: "lost communication", no job log, no receipt), and
# memory pressure on the host is one named cause: OOMScoreAdjust=500 makes a host-wide OOM kill take the check, not the
# runner agent. The receipt records what the kernel applied (host_reserve_applied): a weight whose controller is off
# has no cgroup file there, and shows null.
HOST_RESERVE_PROPERTIES = ['--property=CPUWeight=20', '--property=IOWeight=10', '--property=OOMScoreAdjust=500']


def host_reserve_applied(cgroup):
    """What the kernel applied to a running unit: cpu.weight, io.weight and the oom_score_adj of one of its processes.
    None for a file that does not exist (controller off) or cannot be read."""
    def read(path):
        try: return path.read_text().strip()[:100]
        except (OSError, ValueError): return None
    pids = (read(cgroup / 'cgroup.procs') or '').split()
    return {'cpu.weight': read(cgroup / 'cpu.weight'), 'io.weight': read(cgroup / 'io.weight'),
            'oom_score_adj': read(Path('/proc') / pids[0] / 'oom_score_adj') if pids and pids[0].isdigit() else None}


def host_reserve(kernel):
    """True for the units that kernel_swap_limit gives the large swap of a large_check_swap profile."""
    return os.environ.get('BOS_SPLIT') == 'true' and kernel in ['lean', 'nanoda', *INCORE_UNITS] and large_check_swap()

def check_large_check_swap(profile):
    """prepare refuses a large_check_swap that is not true, or on a profile that does not run split."""
    if 'large_check_swap' in profile and (profile['large_check_swap'] is not True or profile.get('runner') != 'github-split'):
        raise ValueError('large_check_swap must be true, and only on a github-split profile')


def large_check_swap():
    """True when this job's profile (a reviewed file, saved in the receipt by prepare) sets large_check_swap."""
    try:
        profile = receipt().get('profile')
    except (OSError, ValueError):
        return False
    return isinstance(profile, dict) and profile.get('large_check_swap') is True


# Task 8a7e3fa9 (Lead, 2026-12-13): a profile with "nanoda": false runs no nanoda pass. Only critical-line zeros has it:
# its nanoda needed 15 GB RAM and 27-35 GB swap at 4, 2 and 1 threads alike (verifier#271 smoke v2, run 48396510876; #348,
# run 49024319793: cut by the check job's deadline after 128 min), and it slowed the Lean check that shares the job. A
# nanoda that does not run never stops Lean Verified (as a chain, which runs none: not_run_chain); the receipt says
# nanoda incomplete (not_run_profile).
NANODA_OFF = {'status': 'incomplete', 'reason': 'not_run_profile'}


def check_nanoda_profile(profile):
    """prepare refuses a nanoda key that is not false: the key can only turn the advisory nanoda pass off."""
    if 'nanoda' in profile and profile['nanoda'] is not False:
        raise ValueError('nanoda must be false when a profile sets it')


def nanoda_off(data):
    """True when the receipt's profile (a reviewed file, saved in the receipt by prepare) sets nanoda false."""
    profile = data.get('profile')
    return isinstance(profile, dict) and profile.get('nanoda') is False


def chain_swap_bytes():
    """The swap size of a chain unit: SWAP_DIR's free disk less CHAIN_SWAP_DISK_RESERVE, in whole GiB, from
    SWAP_BYTES to CHAIN_SWAP_MAX_BYTES. A swap file that this job made already counts as free."""
    if not SWAP_DIR.is_dir():
        return SWAP_BYTES
    free = shutil.disk_usage(SWAP_DIR).free
    made = SWAP_DIR / 'bos-kernel.swap'
    if made.is_file() and not made.is_symlink():
        free += made.stat().st_size
    size = (free - CHAIN_SWAP_DISK_RESERVE) // 1024**3 * 1024**3
    return max(SWAP_BYTES, min(CHAIN_SWAP_MAX_BYTES, size))


class NoSwapDisk(RuntimeError):
    pass


def active_swaps():
    """The swap files and devices the kernel uses now (`swapon --show`)."""
    out = subprocess.run(['/usr/sbin/swapon', '--show=NAME', '--noheadings', '--raw'], capture_output=True, text=True, check=False)
    return {line.strip() for line in out.stdout.splitlines() if line.strip()}


def prepare_kernel_swap(size=SWAP_BYTES):
    """Swap lets idle pages leave RAM on the standard hosted runner. The file is outside every submission mount and
    exists only on the VM: /mnt when it has room, else the work disk. Returns the size of the active file: one file per
    job, so a later unit of the same job uses the file of the first one."""
    active = active_swaps()
    for folder in [SWAP_DIR, WORK]:
        swap = folder / 'bos-kernel.swap'
        if str(swap) in active:
            return swap.stat().st_size  # An earlier attempt or stage of this job made it.
        if swap.exists():
            # An earlier attempt stopped between fallocate and swapon: make the file again.
            command(['sudo', 'rm', '-f', '--', swap], 'kernel-swap-remove')
    if size % 1024**3 or size < SWAP_BYTES:
        raise ValueError('the swap size must be whole GiB and at least SWAP_BYTES')
    need = size + 4 * 1024**3
    folder = SWAP_DIR if SWAP_DIR.is_dir() and shutil.disk_usage(SWAP_DIR).free >= need else WORK
    swap = folder / 'bos-kernel.swap'
    if shutil.disk_usage(folder).free < need:
        if size > SWAP_BYTES:
            return prepare_kernel_swap(SWAP_BYTES)
        raise NoSwapDisk('kernel swap needs at least 20 GiB free disk')
    command(['sudo', 'fallocate', '-l', f'{size // 1024**3}G', swap], 'kernel-swap-allocate')
    command(['sudo', 'chmod', '600', swap], 'kernel-swap-permissions')
    command(['sudo', 'mkswap', swap], 'kernel-swap-format')
    command(['sudo', 'swapon', swap], 'kernel-swap-enable')
    return size


def sandbox_preflight():
    # Probe real namespace separation and read-only mounts before loading submission code.
    probe = '''import os, pathlib, sys
assert os.readlink('/proc/self/ns/net') != sys.argv[1]
assert os.readlink('/proc/self/ns/pid') != sys.argv[2]
assert not pathlib.Path(sys.argv[3]).exists()
assert not any(k.startswith(('GITHUB_', 'ACTIONS_')) for k in os.environ)
for path in sys.argv[4:]:
    try:
        open(path, 'ab').close()
    except PermissionError:
        continue
    except OSError as e:
        if e.errno == 30: continue
        raise
    raise AssertionError('read-only mount allowed a write')
print('Network/process namespaces, credential visibility, and read-only mounts passed')
'''
    command(sandbox_args() + ['/usr/bin/python3', '-c', probe,
            os.readlink('/proc/self/ns/net'), os.readlink('/proc/self/ns/pid'),
            str(ROOT / '.git/config'), str(WORK / 'stage/lakefile.toml'),
            str(WORK / 'stage/.lake/packages/mathlib/lean-toolchain')], 'sandbox-preflight')


NOCACHE_KEYS = ['anon', 'shmem', 'kernel_stack', 'pagetables', 'sec_pagetables', 'percpu', 'sock', 'vmalloc', 'slab_unreclaimable']


def nocache_bytes(stat_text):
    """Task 393f7f42. The memory of a cgroup that the kernel cannot drop under pressure, from its memory.stat: anonymous and
    shared memory plus the kernel memory that is not reclaimable (NOCACHE_KEYS). Page cache and reclaimable slab are left
    out: memory.peak counts them, and they fill a job up to its cap on every run (the 3-SAT and SSSP builds), also on runs
    without a kill.
    None when memory.stat has no anon line."""
    fields = {}
    for line in stat_text.splitlines():
        name, _, value = line.partition(' ')
        if name in NOCACHE_KEYS and value.strip().isdigit():
            fields[name] = int(value)
    return sum(fields.values()) if 'anon' in fields else None


# Task 8a7e3fa9 step 2 (critical-line zeros): a unit has one memory peak, so a receipt cannot say whether the export
# (lean4export) or Comparator's kernel replay holds the peak of the Lean unit. In the Lean unit, the sampler notes for
# each process name when it was first and last seen, and the unit's peaks so far at those two samples. It reads the
# process names, not the log: a line that the unit prints can stay in a buffer until the process ends. A submission can
# name its own processes (for example lean4export): process_phases is a measurement for us, never evidence, and no
# verdict reads it.
PHASE_NAMES_MAX = 16


def sample_processes(procs, seconds, peak, swap_peak, phases, proc_root=Path('/proc')):
    """Adds this sample to phases ({name: record}) from the unit's cgroup.procs. At most PHASE_NAMES_MAX names."""
    try:
        pids = procs.read_text().split()
    except (FileNotFoundError, OSError):
        return
    for pid in pids:
        try:
            raw = (proc_root / pid / 'comm').read_bytes()
        except (FileNotFoundError, OSError):
            continue
        # A submission process can set its own name: printable ASCII only, at most 16 characters.
        name = ''.join(c if c.isascii() and c.isprintable() else '?' for c in raw.decode('utf-8', 'replace').strip())[:16]
        if name not in phases:
            if len(phases) >= PHASE_NAMES_MAX:
                continue
            phases[name] = {'first_seconds': round(seconds, 1), 'first_peak_cgroup_bytes': peak,
                            'first_peak_swap_bytes': swap_peak, 'pids': set()}
        phases[name].update(last_seconds=round(seconds, 1), last_peak_cgroup_bytes=peak, last_peak_swap_bytes=swap_peak)
        phases[name]['pids'].add(pid)


def process_phases(phases):
    """The receipt form of phases: the number of processes in place of their ids."""
    return {name: {**{k: v for k, v in record.items() if k != 'pids'}, 'processes': len(record['pids'])}
            for name, record in phases.items()}


# Task 49290141 (Lead, 2026-12-16): a partial receipt from a check whose runner dies in the replay. GitHub lost the
# runner of three check jobs (#334, #360, #383), each long after the statement check, and a lost runner runs no further
# step. Comparator prints REPLAY_MARKER after the statement match (compareAt) and the axiom check passed, right before
# the Lean kernel replay (Main.lean runBuiltinKernel); patches/comparator-flush-replay-marker.patch flushes it, so it is
# in lean.log while the replay runs. When the sampler of the Lean unit sees it, it writes LEAN_PARTIAL: the peaks so far
# and the unit time of the marker. The check job runs verify_lean in the background (verify_lean_start), uploads
# artifacts/ as '-mid' when LEAN_PARTIAL exists, and then waits (verify_lean_wait). LEAN_PARTIAL is a measurement for
# us, never evidence, and no verdict reads it: the submission's own build writes into the same log and can print the
# same line.
REPLAY_MARKER = b'\nRunning Lean default kernel on solution.\n'
LEAN_PARTIAL = 'lean-partial.json'
MARKER_READ_MAX = 4 * 1024**2


def scan_for_marker(path, offset, tail):
    """Reads at most MARKER_READ_MAX new bytes of the log from offset. Returns (found, next offset, tail to keep)."""
    with path.open('rb') as f:
        f.seek(offset)
        chunk = f.read(MARKER_READ_MAX)
    data = tail + chunk
    return REPLAY_MARKER in data, offset + len(chunk), data[-(len(REPLAY_MARKER) - 1):]


def write_lean_partial(record):
    """Writes LEAN_PARTIAL in one rename, so the '-mid' upload never takes half a file."""
    temporary = ART / ('.' + LEAN_PARTIAL + '.tmp')
    temporary.write_text(json.dumps(record, indent=2, sort_keys=True) + '\n')
    temporary.replace(ART / LEAN_PARTIAL)


def launch_github(kernel, command_args, deadline, log_mode='w', build_swap=0):
    """One systemd-run unit per stage with its own caps; returns exit code, unit result, guard stop, start, usage.
    build_swap: the bytes of the active swap file that a chain's swap build may use (build); that unit also leaves room for
    the runner, as every unit that can swap for a long time (host_reserve)."""
    swap_limit = build_swap or kernel_swap_limit(kernel)
    if swap_limit and not build_swap:
        try:
            # The unit may use the whole file that is active (a later unit of a job keeps the first one's file).
            swap_limit = prepare_kernel_swap(swap_limit)
        except NoSwapDisk:
            if kernel not in ['lean', 'export', 'check', *INCORE_UNITS]:
                raise
            # The split Lean check ran without swap before 9ea7a5a; a small proof does not need it.
            print('kernel swap: not enough disk, lean runs without swap', flush=True)
            swap_limit = 0
    unit = 'bos-verifier-' + kernel
    reserve = bool(build_swap) or host_reserve(kernel)  # once: it reads the receipt (Reviewer, 2026-12-15)
    remaining = max(1, int(deadline - time.time()))
    args = ['sudo', 'systemd-run', '--wait', '--pipe', '--unit=' + unit,
            '--uid=' + str(os.getuid()), '--gid=' + str(os.getgid()),
            '--property=RestrictAddressFamilies=~AF_UNIX', '--property=Nice=10',
            '--property=CPUQuota=400%', '--property=MemoryMax=14G', '--property=MemorySwapMax=' + str(swap_limit),
            *(HOST_RESERVE_PROPERTIES if reserve else []),
            '--property=RuntimeMaxSec=' + str(remaining), '--property=TasksMax=' + str(TASKS_MAX), *command_args]
    print(f'{kernel}: isolated check started', flush=True)
    start, peak, swap_peak, tasks_peak, guard_stop = time.monotonic(), 0, 0, 0, None
    nocache_peak, phases, applied = None, {}, None
    with (ART / f'{kernel}.log').open(log_mode) as log:
        # The replay marker (task 49290141): only in the Lean unit, only once, from this attempt's part of the log.
        marker = {'offset': (ART / f'{kernel}.log').stat().st_size, 'tail': b'',
                  'done': kernel != 'lean' or (ART / LEAN_PARTIAL).exists()}
        proc = subprocess.Popen(args, stdout=log, stderr=subprocess.STDOUT)
        while proc.poll() is None:
            memory = Path('/sys/fs/cgroup/system.slice') / (unit + '.service') / 'memory.peak'
            try: peak = max(peak, int(memory.read_text()))
            except (FileNotFoundError, ValueError): pass
            try: swap_peak = max(swap_peak, int(memory.with_name('memory.swap.current').read_text()))
            except (FileNotFoundError, ValueError): pass
            try:
                nocache = nocache_bytes(memory.with_name('memory.stat').read_text())
                if nocache is not None: nocache_peak = max(nocache_peak or 0, nocache)
            except (FileNotFoundError, ValueError, OSError): pass
            for name in ['pids.peak', 'pids.current']:
                try: tasks_peak = max(tasks_peak, int(memory.with_name(name).read_text()))
                except (FileNotFoundError, ValueError): pass
            if reserve and (applied is None or applied['oom_score_adj'] is None):
                applied = host_reserve_applied(memory.parent)
            if kernel in ['lean', *INCORE_UNITS]:
                try:  # a measurement only: no error in it may stop this loop and its disk guard
                    sample_processes(memory.with_name('cgroup.procs'), time.monotonic() - start, peak, swap_peak, phases)
                except Exception:
                    pass
            if not marker['done']:
                try:  # a measurement only, as above
                    found, marker['offset'], marker['tail'] = scan_for_marker(ART / f'{kernel}.log', marker['offset'], marker['tail'])
                    if found:
                        marker['done'] = True
                        write_lean_partial({
                            'stage': 'replay_started', 'marker_seconds': round(time.monotonic() - start, 1),
                            'sampled_peak_cgroup_bytes': peak, 'memory_limit_bytes': 14 * 1024**3,
                            'sampled_peak_swap_bytes': swap_peak, 'swap_limit_bytes': swap_limit,
                            'sampled_peak_tasks': tasks_peak, 'tasks_limit': TASKS_MAX,
                            **({'sampled_peak_nocache_bytes': nocache_peak} if nocache_peak is not None else {}),
                            **({'process_phases': process_phases(phases)} if phases else {})})
                        print(f'{kernel}: replay marker seen at {round(time.monotonic() - start)} s, {LEAN_PARTIAL} written', flush=True)
                except Exception:
                    pass
            if shutil.disk_usage(WORK).free < 1024**3:
                guard_stop = 'disk space below 1 GiB'
                subprocess.run(['sudo', 'systemctl', 'stop', unit], check=False, stdout=log, stderr=log)
            time.sleep(1)
        code = proc.wait()
    systemd_result = subprocess.run(['sudo', 'systemctl', 'show', unit, '--property=Result', '--value'],
                                     capture_output=True, text=True, check=False).stdout.strip()
    usage = {'sampled_peak_cgroup_bytes': peak, 'memory_limit_bytes': 14 * 1024**3,
             'sampled_peak_swap_bytes': swap_peak, 'swap_limit_bytes': swap_limit,
             'sampled_peak_tasks': tasks_peak, 'tasks_limit': TASKS_MAX}
    if nocache_peak is not None:
        usage['sampled_peak_nocache_bytes'] = nocache_peak
    if phases:
        usage['process_phases'] = process_phases(phases)
    if reserve:
        usage['host_reserve_applied'] = applied
    return code, systemd_result, guard_stop, start, usage


def verify(kernels=None):
    sandbox_preflight()
    # No submission elaboration has run before Comparator exports the trusted challenge.
    deadline = receipt()['started_unix'] + DEADLINE_SECONDS
    for kernel in kernels or ['lean', 'audit', 'nanoda']:
        data = receipt()
        if kernel == 'nanoda' and nanoda_off(data):
            data['kernels']['nanoda'] = dict(NANODA_OFF); save(data); continue
        if time.time() >= deadline:
            data['status'] = 'timeout'
            if kernel == 'nanoda':
                data['kernels']['nanoda'] = {'status': 'incomplete', 'reason': 'total_deadline'}
            save(data); return
        if kernel == 'nanoda' and incore_check():
            record = verify_incore_nanoda(deadline)
            data = receipt(); data['kernels']['nanoda'] = record
            data['nanoda_threads'] = record.get('nanoda_threads'); data['nanoda_stack_mib'] = record.get('nanoda_stack_mib')
            save(data)
            print(f'nanoda: {record["status"]} (in-core check)', flush=True)
            continue
        if kernel == 'lean' and incore_check():
            record = verify_incore(deadline)
            data = receipt(); data['kernels']['lean'] = record; save(data)
            print(f'lean: {record["status"]} (in-core check)', flush=True)
            if record.get('guard_stop') or record.get('systemd_result') in ['oom-kill', 'timeout']:
                break
            continue
        command_args = sandbox_args() + ['/usr/bin/python3', str(WORK / 'control/inside.py'), str(WORK), kernel]
        log = ART / f'{kernel}.log'
        if kernel == 'audit':
            code, systemd_result, guard_stop, start, usage = launch_github(kernel, command_args, deadline)
            text = log.read_text(errors='replace')
        else:
            # The shim reads the Lake worker count (lake-shim.c). Start at the count of the last build attempt.
            workers = LAKE_WORKERS[LAKE_WORKERS.index(first_lake_workers(data)):]
            attempts, offset = [], 0
            if kernel == 'nanoda':
                first_threads = first_nanoda_threads(data)
                (WORK / 'control/nanoda-threads.txt').write_text(f'{first_threads}\n')
                (WORK / 'control/nanoda-stack.txt').write_text(f'{NANODA_STACK_MIB[0]}\n')
            for jobs in workers:
                if attempts:
                    subprocess.run(['sudo', 'systemctl', 'reset-failed', 'bos-verifier-' + kernel], check=False,
                                   stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
                    with log.open('a') as f:
                        f.write(f'VERIFIER {kernel}: oom-kill during the build, the check starts again with {jobs} Lake workers\n')
                    offset = log.stat().st_size
                (WORK / 'control/lake-workers.txt').write_text(f'{jobs}\n')
                code, systemd_result, guard_stop, start, usage = launch_github(kernel, command_args, deadline,
                                                                               'a' if attempts else 'w')
                with log.open('rb') as f:
                    f.seek(offset); text = f.read().decode(errors='replace')
                attempts.append({'lake_jobs': jobs, 'exit_code': code, 'systemd_result': systemd_result,
                                 'wall_seconds': round(time.monotonic() - start, 3), **usage, 'guard_stop': guard_stop,
                                 **({'nanoda_threads': first_threads, 'nanoda_stack_mib': NANODA_STACK_MIB[0]} if kernel == 'nanoda' else {})})
                data = receipt(); data['lake_workers'] = jobs; save(data)
                if (systemd_result != 'oom-kill' or guard_stop or not build_unfinished(text)
                        or jobs == workers[-1] or time.time() >= deadline):
                    break
            if kernel == 'nanoda':
                # After the build: an oom-kill starts again with fewer threads (same stack), a stack overflow with a larger
                # stack (same threads). Each list is walked once, so the attempts are bounded.
                threads, stack = first_threads, NANODA_STACK_MIB[0]
                while True:
                    if systemd_result == 'oom-kill' and threads != NANODA_THREADS[-1]:
                        threads = NANODA_THREADS[NANODA_THREADS.index(threads) + 1]
                        why = f'oom-kill, the check starts again with {threads} nanoda threads'
                    elif nanoda_stack_overflow(systemd_result, text) and stack != NANODA_STACK_MIB[-1]:
                        stack = NANODA_STACK_MIB[NANODA_STACK_MIB.index(stack) + 1]
                        why = f'stack overflow, the check starts again with a {stack} MiB nanoda stack'
                    else:
                        break
                    if guard_stop or build_unfinished(text) or deadline - time.time() < attempts[-1]['wall_seconds']:
                        break
                    subprocess.run(['sudo', 'systemctl', 'reset-failed', 'bos-verifier-nanoda'], check=False,
                                   stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
                    with log.open('a') as f:
                        f.write(f'VERIFIER nanoda: {why}\n')
                    offset = log.stat().st_size
                    (WORK / 'control/nanoda-threads.txt').write_text(f'{threads}\n')
                    (WORK / 'control/nanoda-stack.txt').write_text(f'{stack}\n')
                    code, systemd_result, guard_stop, start, usage = launch_github(kernel, command_args, deadline, 'a')
                    with log.open('rb') as f:
                        f.seek(offset); text = f.read().decode(errors='replace')
                    attempts.append({'lake_jobs': attempts[-1]['lake_jobs'], 'exit_code': code, 'systemd_result': systemd_result,
                                     'wall_seconds': round(time.monotonic() - start, 3), **usage, 'guard_stop': guard_stop,
                                     'nanoda_threads': threads, 'nanoda_stack_mib': stack})
                data = receipt(); data['nanoda_threads'] = attempts[-1]['nanoda_threads']
                data['nanoda_stack_mib'] = attempts[-1]['nanoda_stack_mib']; save(data)
        record = {'systemd_result': systemd_result, 'status': 'passed' if code == 0 else 'not_completed_or_rejected',
                  'exit_code': code, 'wall_seconds': round(time.monotonic() - start, 3),
                  **usage, 'guard_stop': guard_stop, 'log': kernel + '.log'}
        if kernel != 'audit':
            # The outcome comes from the last attempt's part of the log only.
            record.update(kernel_outcome(kernel, code, text, systemd_result, guard_stop))
            record['attempts'] = attempts
            data = receipt(); data['kernels'][kernel] = record
        else:
            reported = {}
            for name in data['theorem_names']:
                hits = re.findall(re.escape("'" + name + "' depends on axioms: [") + r'([^\]]*)\]', text)
                if hits: reported[name] = [x.strip() for x in hits[-1].split(',') if x.strip()]
            record['reported_axioms'] = reported
            if code == 0 and (set(reported) != set(data['theorem_names']) or
                             any(set(v) - set(AXIOMS) for v in reported.values())):
                record['status'] = 'invalid_output'
            data = receipt(); data['axiom_audit'] = record
        save(data)
        print(f'{kernel}: {record["status"]}', flush=True)
        # A failed check never admits a theorem. Still try the independent audit.
        if guard_stop or systemd_result in ['oom-kill', 'timeout']:
            break
    data = receipt()
    data['status'] = ('passed' if all(v['status'] == 'passed' for v in data['kernels'].values())
                      and data['axiom_audit']['status'] == 'passed' else 'not_verified')
    save(data)



INCORE_SUMMARY = ('In-core check: Lean\'s own `lake comparator --challenge-from-export --solution-from-export` in two units. '
                  'Units: {ran}. The compare unit (bos-compare: parse both exports, compare the statements and the '
                  'definitions they use, check the axioms) and the Lean kernel unit (leanchecker on the solution export) '
                  'together are the upstream comparator. {state}')


def incore_summary(units, outcome):
    ran = ', '.join(f"{u['unit']} (exit {u['exit_code']})" for u in units) or 'none'
    if outcome['status'] == 'passed':
        state = 'All four units passed.'
    elif [u['unit'] for u in units][-1:] == ['lean'] and units[-1]['exit_code'] != 0 and outcome['reason'] == 'ambiguous_failure':
        state = ('The compare unit passed, so the statement matches the challenge and the axioms are permitted; the Lean '
                 'kernel unit did not accept the solution.')
    elif outcome['reason'] == 'illegal_axiom':
        state = f"The compare unit found an axiom that is not permitted: {outcome['axiom']}. A later unit did not run."
    else:
        state = f"The check stopped at {units[-1]['unit'] if units else 'the start'}; a later unit did not run."
    return INCORE_SUMMARY.format(ran=ran, state=state)


def verify_incore(deadline):
    """The in-core check (docs/execution.md, In-core check), in four units, each a launch_github unit (own caps) in our
    offline sandbox: incore-challenge (build and export the challenge), incore-solution (build, a no-op after the split
    restore, and export the solution), compare (bos-compare on the two exports) and lean (leanchecker on the solution
    export). After each export unit, the controller moves its export out of the scratch folder into WORK/exports, which
    no unit can write, and records its sha256. compare and lean get a new empty scratch folder and the exports read-only;
    the sha256 of both exports is checked before and after each of them. A unit that is missing, did not exit 0, or an
    export that changed, fails the whole check (verdicts.incore_outcome). Returns the kernels.lean record."""
    exports = WORK / 'exports'
    exports.mkdir()
    config = json.loads((WORK / 'control/lean.json').read_text())
    write_json(WORK / 'control/export-names.json', incore.export_names(config, incore_primitives()))
    (WORK / 'control/lake-workers.txt').write_text(f'{first_lake_workers(receipt())}\n')
    units, texts, hashes = [], {}, {}

    def unchanged():
        return all(digest(exports / f'{which}.export') == sha for which, sha in hashes.items())

    def run(name, args, retry_build=False):
        """One unit. retry_build (the solution export unit): an oom-kill during the build starts the unit again with the
        next Lake worker count, as the Lean unit of the standalone check does (LAKE_WORKERS, build_unfinished); Lake keeps
        each finished module. Its record then has the attempts."""
        if time.time() >= deadline:
            return False
        workers = LAKE_WORKERS[LAKE_WORKERS.index(first_lake_workers(receipt())):] if retry_build else [None]
        log, attempts, offset = ART / f'{name}.log', [], 0
        for jobs in workers:
            if attempts:
                subprocess.run(['sudo', 'systemctl', 'reset-failed', 'bos-verifier-' + name], check=False,
                               stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
                with log.open('a') as f:
                    f.write(f'VERIFIER {name}: oom-kill during the build, the unit starts again with {jobs} Lake workers\n')
                offset = log.stat().st_size
                stale = WORK / 'scratch/solution.export'
                if stale.exists() or stale.is_symlink():
                    stale.unlink()  # never follows a link
            if jobs is not None:
                (WORK / 'control/lake-workers.txt').write_text(f'{jobs}\n')
            code, systemd_result, guard_stop, start, usage = launch_github(name, args, deadline, 'a' if attempts else 'w')
            with log.open('rb') as f:
                f.seek(offset); text = f.read().decode(errors='replace')
            attempts.append({'exit_code': code, 'systemd_result': systemd_result, 'wall_seconds': round(time.monotonic() - start, 3),
                             **usage, 'guard_stop': guard_stop, **({'lake_jobs': jobs} if jobs is not None else {})})
            if jobs is not None:
                data = receipt(); data['lake_workers'] = jobs; save(data)
            if (systemd_result != 'oom-kill' or guard_stop or not build_unfinished(text) or jobs == workers[-1]
                    or time.time() >= deadline):
                break
        record = {'unit': name, **attempts[-1], 'log': name + '.log'}
        if len(attempts) > 1:
            record['wall_seconds'] = round(sum(a['wall_seconds'] for a in attempts), 3)
            record['attempts'] = attempts
        units.append(record)
        texts[name] = text
        return code == 0 and systemd_result == 'success' and not guard_stop

    ok, intact = True, True
    for name, which in [('incore-challenge', 'challenge'), ('incore-solution', 'solution')]:
        out = WORK / 'scratch' / f'{which}.export'
        if out.exists() or out.is_symlink():
            raise ValueError(f'{which}.export exists before its export unit')
        ok = run(name, sandbox_args() + ['/usr/bin/python3', str(WORK / 'control/inside.py'), str(WORK), name],
                 retry_build=name == 'incore-solution')
        if not ok:
            break
        if not stat.S_ISREG(os.lstat(out).st_mode):
            units[-1]['exit_code'] = units[-1]['exit_code'] or 1
            units[-1]['export_error'] = 'not a regular file'
            ok = False
            break
        os.replace(out, exports / f'{which}.export')
        hashes[which] = digest(exports / f'{which}.export')
    compare_args = [str(incore_compare_binary()), str(WORK / 'control/lean.json'),
                    str(exports / 'challenge.export'), str(exports / 'solution.export')]
    kernel_args = ['/usr/bin/env', 'LEAN_ABORT_ON_PANIC=1', str(toolchain_dir() / 'bin/leanchecker'), '--silent',
                   '--from-export', str(exports / 'solution.export')]
    for name, command_args in [('compare', compare_args), ('lean', kernel_args)]:
        if not ok:
            break
        intact = unchanged()
        if not intact:
            break
        scratch = WORK / f'scratch-{name}'
        scratch.mkdir()
        if name == 'lean':
            # The '-mid' bundle (verify_lean_start): the replay starts now, in its own unit.
            write_lean_partial({'stage': 'replay_started', 'checker': 'incore', 'units': units})
        ok = run(name, sandbox_args(scratch=scratch, exports=exports) + command_args)
        intact = unchanged()
        if not intact:
            break
    outcome = incore_outcome(units, texts, intact)
    last = units[-1] if units else {}
    record = {'checker': 'incore', **outcome, 'summary': incore_summary(units, outcome),
              'exit_code': 0 if outcome['status'] == 'passed' else (last.get('exit_code') or 1),
              'systemd_result': last.get('systemd_result', ''),
              'wall_seconds': round(sum(u['wall_seconds'] for u in units), 3),
              'guard_stop': next((u['guard_stop'] for u in units if u.get('guard_stop')), None),
              'units': units, 'export_sha256': hashes, 'log': 'lean.log'}
    for key in ['sampled_peak_cgroup_bytes', 'sampled_peak_swap_bytes', 'sampled_peak_tasks', 'sampled_peak_nocache_bytes']:
        values = [u[key] for u in units if isinstance(u.get(key), int)]
        if values:
            record[key] = max(values)
    for key in ['memory_limit_bytes', 'swap_limit_bytes', 'tasks_limit']:
        if units and key in units[-1]:
            record[key] = units[-1][key]
    if time.time() >= deadline and len(units) < len(INCORE_UNITS) and outcome['status'] != 'passed':
        record.update(status='incomplete', reason='total_deadline')
    return record



def verify_incore_nanoda(deadline):
    """The advisory nanoda pass of the in-core check (slice 2, docs/execution.md, In-core check): our pinned nanoda_bin on
    the solution export that the Lean stage pinned (kernels.lean.export_sha256), in its own unit with a new empty scratch
    folder and the exports read-only; the sha256 is checked before and after each attempt. The controller writes the
    config (control/nanoda-incore.json, read-only in the sandbox) as Comparator did, with the thread count and stack size of
    the attempt: an oom-kill starts again with fewer threads, a stack overflow with a larger stack, under the same time rule
    as before (NANODA_THREADS, NANODA_STACK_MIB). It runs only when the Lean check passed. Returns the kernels.nanoda
    record, with export_unchanged (the outcome of a resource stop does not show an export change)."""
    exports = WORK / 'exports'
    solution = exports / 'solution.export'
    lean = receipt()['kernels'].get('lean') or {}
    # Reviewer note a (slice 2): nanoda runs only after the Lean check passed, so a receipt never shows nanoda passed
    # next to a rejected or failed Lean check.
    if lean.get('status') != 'passed':
        return {'checker': 'incore', 'status': 'incomplete', 'reason': 'lean_not_passed'}
    pinned = lean.get('export_sha256', {}).get('solution')
    if not pinned or not solution.is_file() or solution.is_symlink():
        return {'checker': 'incore', 'status': 'incomplete', 'reason': 'no_solution_export'}
    nanoda = WORK / 'tools/nanoda/target/release/nanoda_bin'
    threads, stack = first_nanoda_threads(receipt()), NANODA_STACK_MIB[0]
    log, attempts, offset, unchanged = ART / 'nanoda.log', [], 0, True
    while True:
        if digest(solution) != pinned:
            unchanged = False
            outcome = incore_nanoda_outcome(1, '', None, '', False)
            break
        write_json(WORK / 'control/nanoda-incore.json', {
            'use_stdin': False, 'export_file_path': str(solution), 'permitted_axioms': AXIOMS,
            'unpermitted_axiom_hard_error': True, 'num_threads': threads, 'stack_size_bytes': stack * 1024 * 1024,
            'nat_extension': True, 'string_extension': True})
        scratch = WORK / f'scratch-nanoda-{len(attempts) + 1}'
        scratch.mkdir()
        if attempts:
            subprocess.run(['sudo', 'systemctl', 'reset-failed', 'bos-verifier-nanoda'], check=False,
                           stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        code, systemd_result, guard_stop, start, usage = launch_github(
            'nanoda', sandbox_args(scratch=scratch, exports=exports) + [str(nanoda), str(WORK / 'control/nanoda-incore.json')],
            deadline, 'a' if attempts else 'w')
        with log.open('rb') as f:
            f.seek(offset); text = f.read().decode(errors='replace')
        attempts.append({'exit_code': code, 'systemd_result': systemd_result, 'wall_seconds': round(time.monotonic() - start, 3),
                         **usage, 'guard_stop': guard_stop, 'nanoda_threads': threads, 'nanoda_stack_mib': stack})
        unchanged = digest(solution) == pinned
        outcome = incore_nanoda_outcome(code, systemd_result, guard_stop, text, unchanged)
        if systemd_result == 'oom-kill' and threads != NANODA_THREADS[-1]:
            threads = NANODA_THREADS[NANODA_THREADS.index(threads) + 1]
            why = f'oom-kill, the check starts again with {threads} nanoda threads'
        elif incore_nanoda_stack_overflow(systemd_result, text) and stack != NANODA_STACK_MIB[-1]:
            stack = NANODA_STACK_MIB[NANODA_STACK_MIB.index(stack) + 1]
            why = f'stack overflow, the check starts again with a {stack} MiB nanoda stack'
        else:
            break
        if guard_stop or deadline - time.time() < attempts[-1]['wall_seconds'] or outcome['reason'] == 'export_changed':
            break
        with log.open('a') as f:
            f.write(f'VERIFIER nanoda: {why}\n')
        offset = log.stat().st_size
    last = attempts[-1] if attempts else {}
    record = {'checker': 'incore', **outcome, 'exit_code': last.get('exit_code', 1),
              'systemd_result': last.get('systemd_result', ''),
              'wall_seconds': round(sum(a['wall_seconds'] for a in attempts), 3), 'guard_stop': last.get('guard_stop'),
              'attempts': attempts, 'log': 'nanoda.log', 'export_unchanged': unchanged,
              'nanoda_threads': last.get('nanoda_threads', threads), 'nanoda_stack_mib': last.get('nanoda_stack_mib', stack),
              'summary': ('In-core check: nanoda, a proof checker written separately from Lean, on the solution export that '
                          f"the Lean check used (sha256 {pinned[:12]}). {len(attempts)} attempt(s); outcome {outcome['status']}.")}
    for key in ['sampled_peak_cgroup_bytes', 'sampled_peak_swap_bytes', 'sampled_peak_tasks', 'sampled_peak_nocache_bytes']:
        values = [a[key] for a in attempts if isinstance(a.get(key), int)]
        if values:
            record[key] = max(values)
    for key in ['memory_limit_bytes', 'swap_limit_bytes', 'tasks_limit']:
        if key in last:
            record[key] = last[key]
    return record


# The reviewed pairs of a github-chain profile, toolchain and tools file: the Comparator patch of each tools file copies
# Replay.lean of that release. v4.33.1 (task 752c443d, verifier #444) is the port of the v4.34.1 patch to Comparator 3927ad3.
CHAIN_TOOLS = {'leanprover/lean4:v4.34.1': 'profiles/tools-chain.json',
               'leanprover/lean4:v4.33.1': 'profiles/tools-chain-v4.33.1.json'}

def check_chain_profile(profile, request):
    """prepare: a github-chain profile runs only on a toolchain of CHAIN_TOOLS with the tools file of that toolchain, which has
    the Comparator patches (the segmented check, a copy of Replay.lean of that release), and with chain caps in range
    (chain.caps). A
    github-split profile may set only chain.max_build_jobs (SPLIT_BUILD_JOBS: the build continues in more jobs); the build
    jobs need no Comparator patch, so any toolchain."""
    if profile.get('runner') == 'github-split' and 'chain' in profile:
        if not isinstance(profile['chain'], dict) or set(profile['chain']) != {'max_build_jobs'}:
            raise ValueError('a github-split profile may set only chain.max_build_jobs')
        import chain  # chain.py imports this module; import it only here.
        chain.caps(profile)
        return
    if profile.get('runner') != 'github-chain':
        if 'chain' in profile:
            raise ValueError('chain is only for a github-chain or github-split profile')
        return
    tools_file = CHAIN_TOOLS.get(profile.get('lean_toolchain'))
    if tools_file is None or profile.get('tools_file') != tools_file \
            or request.get('lean_toolchain') != profile['lean_toolchain'] \
            or not json.loads((ROOT / tools_file).read_text()).get('comparator_patches'):
        raise ValueError('a github-chain profile needs a chain toolchain and the tools file of that toolchain')
    import chain  # chain.py imports this module; import it only here.
    chain.caps(profile)


# Split build (docs/execution.md). Job 1 stops its build in time to pack and upload.
BUILD_PACK_SECONDS = 15 * 60
# The build jobs of a split run (submission-check.yml job ids), in order. A profile's chain.max_build_jobs (default 1) says
# how many may run: a job continues the build of the one before it when that one reached its deadline (task 3a0d2fb4,
# 2026-12-14: #360, run 49225767824, built 9,871 of 10,094 Lake jobs in one job, and the check job then spent its whole
# deadline on the rest of the build).
SPLIT_BUILD_JOBS = ['build', 'build2', 'build3', 'build4']
BUILD_ARTIFACT = ROOT / 'build-artifact'
# The pack is a tar stream compressed with zstd -3 (Lead, 2026-11-11, task b1457f08: ir/ travels in the pack, and the
# generated C compresses about 36x). BUILD_MAX_BYTES caps the compressed file (the artifact). BUILD_MAX_RAW_BYTES caps
# the sum of the member sizes, in pack and again in unpack, and the decompressed stream, so that a decompression bomb
# cannot fill the runner disk. The 3-SAT build is about 23 GB raw (20 GB of it ir/).
BUILD_PACK = 'build.tar.zst'
BUILD_MAX_BYTES = 8 * 1024**3
BUILD_MAX_RAW_BYTES = 40 * 1024**3
BUILD_MAX_MEMBERS = 200_000
# Tar headers and padding: at most three 512-byte blocks per member (pax header, header, last data block), and the end.
TAR_OVERHEAD_PER_MEMBER = 3 * 512
ZSTD_PACK = ['zstd', '-3', '-T4', '-q', '-c']
# Folders that hold the allowed paths. They are walked, but they are not members.
BUILD_PREFIXES = {'lib', 'lib/lean', 'ir'}
# Roots that would shadow the toolchain's own modules (docs/execution.md, LEAN_PATH order).
RESERVED_ROOTS = {'Init', 'Std', 'Lean', 'Lake'}


def build_roots(profile):
    roots = list(profile['source_roots']) + [r for dep in profile.get('solution_dependencies', []) for r in dep['source_roots']]
    for root in roots:
        if not NAME.fullmatch(root) or '.' in root or root in RESERVED_ROOTS or root.startswith('Verifier'):
            raise ValueError('source root cannot come from a build artifact')
    return roots


def build_allowed(rel, is_dir, roots):
    """Rule S1, shared by pack and unpack: only the solution's own build files in .lake/build.
    rel is a relative path with '/' separators."""
    try:
        rel.encode('utf-8')
    except UnicodeEncodeError:
        return False
    parts = rel.split('/')
    if '\0' in rel or any(x in ['', '.', '..'] for x in parts):
        return False
    # Lake's <module>.setup.json is the input file of a lean call, written again at each rebuild; the up-to-date check
    # does not read it (Lake src/lake/Lake/Build/Module.lean, v4.34.1:989 and v4.33.1:977, only in Module.buildLean). It holds the
    # absolute path of every transitive import: 21.2 GB of the 25.1 GB 3-SAT pack (run 43624031679). Never packed.
    if not is_dir and parts[-1].endswith('.setup.json'):
        return False
    if parts[:2] == ['lib', 'lean'] and len(parts) > 2:
        rest = parts[2:]
    elif parts[0] == 'ir' and len(parts) > 1:
        rest = parts[1:]
    else:
        return False
    if len(rest) == 1 and not is_dir:
        return any(rest[0].startswith(root + '.') and len(rest[0]) > len(root) + 1 for root in roots)
    return rest[0] in roots


def chain_build_swap():
    """The bytes of an active swap file for a chain's swap build, or 0 when the disk or a swap command refuses it: the build
    then ends out of memory, as without this try."""
    try:
        return prepare_kernel_swap(chain_swap_bytes())
    except (RuntimeError, OSError) as exc:  # NoSwapDisk too
        print(f'build: no swap file ({exc})', flush=True)
        return 0


def build():
    """Split job 1: one parallel Lake build of the solution in the sandbox. A failed or partial build is
    not fatal: pack keeps what exists, and job 2 continues or fails as one job would.
    A check chain only (task 21644015, verifier#322, run 48533342374: oom-kill at one Lake worker after 35 min): after an
    oom-kill at one Lake worker the build continues one time with the swap file, in the same job and to the same deadline.
    The attempt has swap_retry true. It is the last one of the chain: chain.build_state never continues after it."""
    sandbox_preflight()
    deadline = receipt()['started_unix'] + DEADLINE_SECONDS - BUILD_PACK_SECONDS
    if receipt().get('test_only') is True and receipt().get('smoke_build_seconds'):
        deadline = min(deadline, receipt()['started_unix'] + receipt()['smoke_build_seconds'])
    attempts = []

    def attempt(jobs, swap=0):
        if attempts:
            # A failed transient unit stays loaded, and systemd-run refuses its name until it is reset.
            subprocess.run(['sudo', 'systemctl', 'reset-failed', 'bos-verifier-build'], check=False,
                           stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            with (ART / 'build.log').open('a') as log:
                log.write(f'VERIFIER build: oom-kill, the build continues with {jobs} Lake workers'
                          + (f' and {swap // 1024**3} GiB of swap' if swap else '') + '\n')
        command_args = sandbox_args() + ['/usr/bin/python3', str(WORK / 'control/inside.py'), str(WORK), 'build', str(jobs)]
        code, systemd_result, guard_stop, start, usage = launch_github('build', command_args, deadline,
                                                                       'a' if attempts else 'w', swap)
        attempts.append({'lake_jobs': jobs, **({'swap_retry': True} if swap else {}), 'exit_code': code, 'systemd_result': systemd_result,
                         'wall_seconds': round(time.monotonic() - start, 3), **usage, 'guard_stop': guard_stop})
        print(f'build: {jobs} Lake workers{", swap" if swap else ""}, exit {code}, {systemd_result}', flush=True)
        return systemd_result == 'oom-kill' and not guard_stop

    for jobs in LAKE_WORKERS[LAKE_WORKERS.index(first_lake_workers(receipt())):]:
        if attempts and time.time() >= deadline:
            break
        if not attempt(jobs):
            break
    else:
        # An oom-kill at one Lake worker: fewer workers cannot help.
        if chain_receipt(receipt()) and time.time() < deadline:
            swap = chain_build_swap()
            if swap:
                attempt(LAKE_WORKERS[-1], swap)
    # The top-level fields are those of the last attempt, with the total time and the highest samples. A build that
    # continues the one of an earlier job (unpack restored its record) keeps the records of the earlier jobs in order.
    data = receipt()
    prior = data.get('build') if data.get('unpack') and isinstance(data.get('build'), dict) else None
    earlier = ([*prior.get('previous_jobs', []), {k: v for k, v in prior.items() if k != 'previous_jobs'}]
               if prior else [])
    data['build'] = {**({'previous_jobs': earlier} if earlier else {}),**{k: v for k, v in attempts[-1].items() if k != 'lake_jobs'},
                     'wall_seconds': round(sum(a['wall_seconds'] for a in attempts), 3),
                     'sampled_peak_cgroup_bytes': max(a['sampled_peak_cgroup_bytes'] for a in attempts),
                     'sampled_peak_swap_bytes': max(a['sampled_peak_swap_bytes'] for a in attempts),
                     **({'sampled_peak_nocache_bytes': max(a['sampled_peak_nocache_bytes'] for a in attempts if 'sampled_peak_nocache_bytes' in a)}
                        if any('sampled_peak_nocache_bytes' in a for a in attempts) else {}),
                     'sampled_peak_tasks': max(a['sampled_peak_tasks'] for a in attempts),
                     'log': 'build.log', 'attempts': attempts}
    save(data)


def pack():
    """Split job 1, rule S2: trusted code writes a deterministic tar of the allowed build files after the build unit has ended,
    compressed with zstd (BUILD_PACK). It never follows a symlink. The sha256 of the compressed file goes to the job output;
    job 2 checks it."""
    state = subprocess.run(['systemctl', 'is-active', 'bos-verifier-build'], capture_output=True, text=True, check=False).stdout.strip()
    if state not in ['inactive', 'failed']:
        raise RuntimeError('build unit is not stopped: ' + (state or 'unknown'))
    roots = build_roots(json.loads((WORK / 'control/request.json').read_text())['profile'])
    BUILD_ARTIFACT.mkdir(exist_ok=True)
    data = receipt()
    # Job 1's record and log go to job 2's receipt as data, also when the pack fails below.
    write_json(BUILD_ARTIFACT / 'build.json', {'build': data.get('build')})
    if (ART / 'build.log').is_file():
        shutil.copyfile(ART / 'build.log', BUILD_ARTIFACT / 'build.log')
    base = WORK / 'stage/.lake/build'
    if not stat.S_ISDIR(os.lstat(base).st_mode):
        raise RuntimeError('build folder is not a directory')
    members, skipped, total, setup_files = [], [], 0, 0
    for top, dirs, files in os.walk(base, followlinks=False):
        prefix = os.path.relpath(top, base)
        keep = []
        for name in dirs + files:
            rel = name if prefix == '.' else prefix + '/' + name
            st = os.lstat(os.path.join(top, name))
            is_dir = stat.S_ISDIR(st.st_mode)
            if is_dir and rel in BUILD_PREFIXES:
                keep.append(name)
            elif (is_dir or (stat.S_ISREG(st.st_mode) and st.st_nlink == 1)) and build_allowed(rel, is_dir, roots):
                members.append((rel, st))
                total += 0 if is_dir else st.st_size
                if is_dir:
                    keep.append(name)
            elif not is_dir and name.endswith('.setup.json'):
                setup_files += 1  # Counted apart, so that skipped_first still shows an unexpected file.
            else:
                skipped.append(rel)
        dirs[:] = [d for d in dirs if d in keep]
        if len(members) > BUILD_MAX_MEMBERS or total > BUILD_MAX_RAW_BYTES:
            raise RuntimeError('build files exceed the pack caps')
    target = BUILD_ARTIFACT / BUILD_PACK
    try:
        with target.open('wb') as out:
            zstd = subprocess.Popen(ZSTD_PACK, stdin=subprocess.PIPE, stdout=out)
            try:
                write_pack(zstd.stdin, base, members)
            finally:
                zstd.stdin.close()
                code = zstd.wait()
        if code:
            raise RuntimeError(f'zstd failed with exit {code}')
        if target.stat().st_size > BUILD_MAX_BYTES:
            raise RuntimeError('the compressed pack exceeds BUILD_MAX_BYTES')
    except BaseException:
        target.unlink(missing_ok=True)
        raise
    sha = digest(target)
    data = receipt()
    data['pack'] = {'sha256': sha, 'members': len(members), 'files': sum(not stat.S_ISDIR(m[1].st_mode) for m in members),
                    'bytes': total, 'compressed_bytes': target.stat().st_size,
                    'skipped_count': len(skipped), 'skipped_first': sorted(skipped)[:20], 'setup_json_skipped': setup_files}
    save(data)
    # The record and the log are pinned too (Lead, 2026-11-14): build.json holds the log's sha256, and its own sha256
    # goes to the job output build_record_sha256. unpack checks both before it reads them.
    record = {'build': data.get('build'), 'pack': data['pack']}
    if (BUILD_ARTIFACT / 'build.log').is_file():
        record['log_sha256'] = digest(BUILD_ARTIFACT / 'build.log')
    write_json(BUILD_ARTIFACT / 'build.json', record)
    if os.environ.get('GITHUB_OUTPUT'):
        with open(os.environ['GITHUB_OUTPUT'], 'a') as out:
            out.write('build_sha256=' + sha + '\n')
            out.write('build_record_sha256=' + digest(BUILD_ARTIFACT / 'build.json') + '\n')
    print(f"pack: {len(members)} members, {total} bytes, {target.stat().st_size} compressed, {len(skipped)} skipped, sha256 {sha}", flush=True)


def write_pack(stream, base, members):
    """The tar stream of pack(): fixed owner, modes and order, the real mtime to the nanosecond."""
    with tarfile.open(fileobj=stream, mode='w|', format=tarfile.PAX_FORMAT) as tar:
        for rel, st in sorted(members, key=lambda m: m[0]):
            info = tarfile.TarInfo(rel)
            info.uid = info.gid = 0
            info.uname = info.gname = ''
            # Keep the real mtime to the nanosecond: Lake can compare mtimes.
            ns = max(0, st.st_mtime_ns)
            info.mtime = ns // 10**9
            info.pax_headers = {'mtime': f'{ns // 10**9}.{ns % 10**9:09d}'}
            if stat.S_ISDIR(st.st_mode):
                info.type, info.mode = tarfile.DIRTYPE, 0o755
                tar.addfile(info)
                continue
            info.type, info.mode, info.size = tarfile.REGTYPE, 0o644, st.st_size
            with os.fdopen(os.open(base / rel, os.O_RDONLY | os.O_NOFOLLOW | os.O_CLOEXEC), 'rb') as f:
                now = os.fstat(f.fileno())
                if not stat.S_ISREG(now.st_mode) or (now.st_dev, now.st_ino, now.st_size) != (st.st_dev, st.st_ino, st.st_size):
                    raise RuntimeError('build file changed while packing')
                tar.addfile(info, f)


def decompress(source, target, limit):
    """zstd -d of a pinned file into a new file, stopped when the output passes `limit` bytes (a decompression bomb)."""
    total = 0
    try:
        with target.open('xb') as out, subprocess.Popen(['zstd', '-d', '-q', '-c', '--', str(source)],
                                                        stdout=subprocess.PIPE) as zstd:
            try:
                for block in iter(lambda: zstd.stdout.read(1024 * 1024), b''):
                    total += len(block)
                    if total > limit:
                        raise ValueError('a pinned artifact decompresses to more than its size cap')
                    out.write(block)
            except BaseException:
                zstd.kill()
                raise
        if zstd.returncode:
            raise ValueError('a pinned artifact does not decompress')
    except BaseException:
        target.unlink(missing_ok=True)
        raise
    return total


def write_outputs(**values):
    if os.environ.get('GITHUB_OUTPUT'):
        with open(os.environ['GITHUB_OUTPUT'], 'a') as out:
            for key, value in values.items():
                out.write(f'{key}={value}\n')


def build_leg():
    """Last step of each build job of a split run (always): the job output next = true when the next build job must
    continue this build: the build reached the job's deadline (or a back-off that the deadline cut), this job made a
    new pack, and fewer than the profile's chain.max_build_jobs build jobs ran. Never fails the job."""
    import chain  # chain.py imports this module; import it only here.
    name = os.environ.get('BOS_BUILD_JOB', '')
    out = {'next': 'false'}
    try:
        if name not in SPLIT_BUILD_JOBS:
            raise ValueError('BOS_BUILD_JOB must name a build job')
        data = receipt() if (ART / 'receipt.json').is_file() else {}
        profile = data.get('profile') if isinstance(data.get('profile'), dict) else None
        if profile and data.get('status') != 'setup_failed':
            result, _ = chain.build_state(data)
            pack = data.get('pack', {}).get('sha256', '')
            new_pack = bool(pack) and pack != data.get('unpack', {}).get('sha256')
            more = SPLIT_BUILD_JOBS.index(name) + 1 < chain.caps(profile)['max_build_jobs']
            out['next'] = 'true' if result == 'continue' and new_pack and more else 'false'
            out['build'] = result
    except Exception as exc:  # The output says stop; the check job continues the build, as with one build job.
        out = {'next': 'false', 'error': str(exc)[:200].replace('\n', ' ')}
    write_outputs(**out)
    print('build leg ' + name + ': ' + json.dumps(out, sort_keys=True), flush=True)


def build_pick():
    """The check job of a split run: the build job whose pack it restores. The build jobs that ran are build..buildK in
    order (BOS_BUILD_NEEDS, toJSON(needs)), each one before the last said next. It takes the last one that succeeded with
    a pack (the check job continues the build from there, as after a partial build); with none, the last one, and unpack
    then refuses it as before."""
    needs = json.loads(os.environ['BOS_BUILD_NEEDS'])
    job = lambda n: needs.get(n) if isinstance(needs.get(n), dict) else None
    ran = [n for n in SPLIT_BUILD_JOBS if job(n) and job(n).get('result') != 'skipped']
    if not ran or ran != SPLIT_BUILD_JOBS[:len(ran)]:
        raise ValueError('the build jobs that ran are not build..buildK')
    if any((job(n).get('outputs') or {}).get('next') != 'true' for n in ran[:-1]):
        raise ValueError('a build job ran without the one before it saying next')
    usable = [n for n in ran if job(n).get('result') == 'success'
              and re.fullmatch('[0-9a-f]{64}', (job(n).get('outputs') or {}).get('build_sha256', ''))]
    pick = usable[-1] if usable else ran[-1]
    outputs = job(pick).get('outputs') or {}
    write_outputs(job=pick, suffix='' if pick == 'build' else '-' + pick, result=job(pick).get('result', ''),
                  build_sha256=outputs.get('build_sha256', ''), build_record_sha256=outputs.get('build_record_sha256', ''))
    print(f'build pick: {pick} of {", ".join(ran)}', flush=True)


def unpack():
    """Split job 2, rule S1: check job 1's tar against BOS_BUILD_SHA256, then restore only the allowed
    members into the empty build folder. Any other member refuses the whole archive."""
    data = receipt()
    # Job 1's record and log, by the sha256 that job 1 wrote as an output (BOS_BUILD_RECORD_SHA256), before anything
    # reads them; also when job 1 failed, so that this receipt shows how its build ended.
    expected_record = os.environ.get('BOS_BUILD_RECORD_SHA256', '')
    if not re.fullmatch('[0-9a-f]{64}', expected_record):
        raise ValueError('BOS_BUILD_RECORD_SHA256 must be 64 lowercase hex digits')
    record = BUILD_ARTIFACT / 'build.json'
    if record.is_symlink() or not record.is_file() or record.stat().st_size > 64 * 1024 or digest(record) != expected_record:
        raise ValueError('build record is missing or its sha256 does not match')
    job1 = json.loads(record.read_text())
    if not isinstance(job1, dict):
        raise ValueError('build record is not an object')
    data.update({k: job1[k] for k in ['build', 'pack'] if k in job1})
    log = BUILD_ARTIFACT / 'build.log'
    if job1.get('log_sha256') is not None:
        if log.is_symlink() or not log.is_file() or digest(log) != job1['log_sha256']:
            raise ValueError('build log is missing or its sha256 does not match')
        # The site accepts at most 128 MB of receipt files; a larger log stays in job 1's artifact only.
        if log.stat().st_size <= 32 * 1024**2:
            shutil.copyfile(log, ART / 'build.log')
    save(data)
    if os.environ.get('BOS_BUILD_RESULT') != 'success':
        raise RuntimeError('build job did not succeed')
    expected = os.environ.get('BOS_BUILD_SHA256', '')
    if not re.fullmatch('[0-9a-f]{64}', expected):
        raise ValueError('BOS_BUILD_SHA256 must be 64 lowercase hex digits')
    packed = BUILD_ARTIFACT / BUILD_PACK
    if packed.is_symlink() or not packed.is_file() or packed.stat().st_size > BUILD_MAX_BYTES or digest(packed) != expected:
        raise ValueError('build artifact is missing or its sha256 does not match')
    roots = build_roots(json.loads((WORK / 'control/request.json').read_text())['profile'])
    # Also refuse a root that names a module folder or file of the toolchain itself (fails if the folder is missing).
    toolchain = {name.split('.')[0] for name in os.listdir(toolchain_dir() / 'lib/lean')}
    if set(roots) & toolchain:
        raise ValueError('source root has the name of a toolchain module')
    base = WORK / 'stage/.lake/build'
    if not stat.S_ISDIR(os.lstat(base).st_mode) or os.listdir(base):
        raise RuntimeError('build folder is not the empty folder from prepare')
    # Record the LEAN_PATH that Lake gives Comparator, before any restored file exists.
    # Trusted: our Lake config only, no submission code.
    command(sandbox_args() + [str(toolchain_dir() / 'bin/lake'), 'env', 'printenv', 'LEAN_PATH'], 'lean-path')
    lines = (ART / 'lean-path.log').read_text(errors='replace').split()
    data = receipt(); data['lean_path'] = lines[-1].split(':') if lines else []; save(data)
    path = BUILD_ARTIFACT / 'build.tar'
    decompress(packed, path, BUILD_MAX_RAW_BYTES + BUILD_MAX_MEMBERS * TAR_OVERHEAD_PER_MEMBER + 20 * 512)
    packed.unlink()  # Disk space: the raw tar and the restored files exist at the same time below.
    try:
        with tarfile.open(path, 'r:') as tar:
            checked, names, total = [], set(), 0
            for m in tar:
                mtime = re.fullmatch(r'([0-9]{1,12})\.([0-9]{9})', m.pax_headers.get('mtime', ''))
                if (m.type not in [tarfile.REGTYPE, tarfile.DIRTYPE] or set(m.pax_headers) - {'mtime', 'path'} or not mtime
                        or m.name in names or not build_allowed(m.name, m.isdir(), roots) or (m.isdir() and m.size)):
                    raise ValueError('build artifact has a member outside the allow-list')
                names.add(m.name)
                total += m.size
                checked.append((m, int(mtime[1]) * 10**9 + int(mtime[2])))
                if len(checked) > BUILD_MAX_MEMBERS or total > BUILD_MAX_RAW_BYTES:
                    raise ValueError('build artifact exceeds the pack caps')
            for prefix in sorted(BUILD_PREFIXES):
                os.mkdir(base / prefix, 0o755)
            dirs = []
            for m, ns in checked:
                if m.isdir():
                    os.mkdir(base / m.name, 0o755); os.chmod(base / m.name, 0o755)
                    dirs.append((base / m.name, ns))
                    continue
                fd = os.open(base / m.name, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW | os.O_CLOEXEC, 0o644)
                with os.fdopen(fd, 'wb') as out, tar.extractfile(m) as src:
                    shutil.copyfileobj(src, out, 1024 * 1024)
                    out.flush(); os.fchmod(fd, 0o644); os.utime(fd, ns=(ns, ns))
            for folder, ns in reversed(dirs):
                os.utime(folder, ns=(ns, ns), follow_symlinks=False)
    finally:
        path.unlink(missing_ok=True)  # Disk space for the checks and the kernel swap; also after a refusal.
    data = receipt()
    data['unpack'] = {'sha256': expected, 'members': len(checked), 'files': sum(not m.isdir() for m, _ in checked), 'bytes': total}
    save(data)


def verify_lean():
    verify(['lean', 'audit'])
    data = receipt()
    data['verification_stage'] = 'lean'
    data['kernels']['nanoda'] = dict(NANODA_OFF) if nanoda_off(data) else {'status': 'pending', 'reason': 'advisory_queued'}
    save(data)


# Task 49290141: the check job runs verify_lean in three steps, so that a runner lost in the replay still leaves the
# '-mid' bundle. verify_lean_start starts `verifier.py verify_lean` (the same phase as before, unchanged) in its own
# session; GitHub stops a job's leftover processes only when the job ends, not at the end of a step. It returns when
# LEAN_PARTIAL exists (step output mid=true: the workflow uploads artifacts/) or when verify_lean has ended (mid=false).
# verify_lean_wait waits for the exit code file and ends with that code. The check, its sampler, its disk guard and its
# deadline stay in the one verify_lean process.
LEAN_EXIT = 'verify-lean.exit'
LEAN_PID = 'verify-lean.pid'
LEAN_OUT = 'verify-lean.out'
LEAN_POLL_SECONDS = 5


def detached_command(exit_file):
    """verify_lean in a shell that writes its exit code in one rename when it ends."""
    return ['/bin/sh', '-c', 'python3 "$0" verify_lean; echo $? > "$1.tmp" && mv "$1.tmp" "$1"',
            str(Path(__file__).resolve()), str(exit_file)]


def process_alive(pid):
    """False when the process is gone or a zombie."""
    try:
        state = Path(f'/proc/{pid}/stat').read_text().rsplit(')', 1)[1].split()[0]
    except (FileNotFoundError, IndexError, OSError):
        return False
    return state != 'Z'


def verify_lean_start():
    for path in [WORK / LEAN_EXIT, WORK / LEAN_PID, WORK / LEAN_OUT, ART / LEAN_PARTIAL]:
        path.unlink(missing_ok=True)
    with (WORK / LEAN_OUT).open('wb') as out:
        proc = subprocess.Popen(detached_command(WORK / LEAN_EXIT), stdin=subprocess.DEVNULL, stdout=out,
                                stderr=subprocess.STDOUT, start_new_session=True)
    (WORK / LEAN_PID).write_text(f'{proc.pid}\n')
    print(f'verify_lean started in the background (pid {proc.pid})', flush=True)
    while proc.poll() is None and not (ART / LEAN_PARTIAL).exists():
        time.sleep(LEAN_POLL_SECONDS)
    mid = proc.poll() is None
    print('replay marker seen: the job uploads the partial bundle, then waits' if mid else
          'verify_lean ended before the replay marker', flush=True)
    if os.environ.get('GITHUB_OUTPUT'):
        with open(os.environ['GITHUB_OUTPUT'], 'a') as out:
            out.write(f"mid={'true' if mid else 'false'}\n")


def verify_lean_wait():
    pid = int((WORK / LEAN_PID).read_text())
    while not (WORK / LEAN_EXIT).exists():
        if not process_alive(pid) and not (WORK / LEAN_EXIT).exists():
            raise RuntimeError('verify_lean ended without an exit code')
        time.sleep(LEAN_POLL_SECONDS)
    sys.stdout.write((WORK / LEAN_OUT).read_text(errors='replace')); sys.stdout.flush()
    code = int((WORK / LEAN_EXIT).read_text())
    if code:
        raise SystemExit(code)


def verify_nanoda():
    if nanoda_off(receipt()):
        data = receipt()
        data['kernels']['nanoda'] = dict(NANODA_OFF)
    else:
        verify(['nanoda'])
        data = receipt()
    data['verification_stage'] = 'final'
    save(data)


# Task c46608b8. A unit (a build attempt, a kernel, a chain segment, the audit, the export) that peaks at this share of its
# memory cap, or runs this share of the job deadline, gets a warning in the receipt (resource_report): SSSP peaks at 94% and
# the 3-SAT build at 100% of the cap, and nothing in the receipt said so. Task 393f7f42: the memory ratio of the warning
# leaves out page cache (nocache_bytes), which fills every job to its cap.
WARN_RATIO = 0.8
MEMORY_LIMIT_BYTES = 14 * 1024**3
RATIO_KEYS = {'memory': 'memory_peak_ratio', 'swap': 'swap_peak_ratio', 'wall': 'wall_ratio'}


def number(value):
    """A finite number from 0 to 2**63, else None: a receipt value comes from a leg's artifact, and Python's json reads
    Infinity, NaN and integers of any size."""
    if type(value) not in (int, float) or not 0 <= value <= 2**63:
        return None
    return value if math.isfinite(value) else None


def label(value):
    """Part of a unit name, from receipt values: a small integer or a short plain word, else '?'."""
    if type(value) is int and 0 <= value < 10000 or isinstance(value, str) and re.fullmatch(r'[A-Za-z0-9_-]{1,32}', value):
        return str(value)
    return '?'


def resource_units(data):
    """(name, usage) pairs of the receipt: a unit with attempts counts by attempt, since the top-level fields of the
    unit repeat the last attempt and the highest samples."""
    units = []

    def add(name, value):
        attempts = [a for a in value.get('attempts') or [] if isinstance(a, dict)] if isinstance(value, dict) else []
        if attempts:
            units.extend((f'{name} attempt {i + 1}' + (f' ({label(a["lake_jobs"])} Lake workers)' if name == 'build' and 'lake_jobs' in a else '')
                          + (' (swap)' if name == 'build' and a.get('swap_retry') is True else '')
                          + (f' ({label(a["nanoda_threads"])} nanoda threads)' if name == 'nanoda' and 'nanoda_threads' in a else '')
                          # The first stack size is every run's own, so only a larger one is named.
                          + (f' ({label(a["nanoda_stack_mib"])} MiB nanoda stack)' if name == 'nanoda' and a.get('nanoda_stack_mib', NANODA_STACK_MIB[0]) != NANODA_STACK_MIB[0] else ''), a)
                         for i, a in enumerate(attempts))
        elif isinstance(value, dict):
            units.append((name, value))
    add('build', data.get('build'))
    for name in ['axiom_audit', 'chain_challenge', 'chain_export']:
        add(name, data.get(name))
    kernels = data.get('kernels') if isinstance(data.get('kernels'), dict) else {}
    for kernel, result in kernels.items():
        add(label(kernel), result)
        for segment in (result.get('segments_detail') or []) if isinstance(result, dict) else []:
            if isinstance(segment, dict):
                units.append((f'{label(kernel)} segment {label(segment.get("leg"))}', segment))
        # The in-core check (verify_incore): each of its units has its own caps.
        for unit in (result.get('units') or []) if isinstance(result, dict) and result.get('checker') == 'incore' else []:
            if isinstance(unit, dict):
                units.append((f'{label(kernel)} unit {label(unit.get("unit"))}', unit))
    return units


def resource_report(data):
    """memory_peak_ratio (sampled raw peak, page cache included, over the unit's memory cap), memory_nocache_ratio (the
    sampled peak without page cache over the cap, when the unit has it), swap_peak_ratio and wall_ratio (over this job's
    deadline) of every unit that has the numbers, and the ones that reach WARN_RATIO. The memory warning reads the no-cache
    ratio (task 393f7f42); a unit without it (a receipt from before that change) warns on the raw peak and says so.
    A unit with systemd_result oom-kill always warns (out-of-memory kill), whatever its ratios.
    A ratio is a sample, as the peaks are."""
    rows, warnings = [], []
    for name, usage in resource_units(data):
        row = {'unit': name}
        peak, limit = number(usage.get('sampled_peak_cgroup_bytes')), number(usage.get('memory_limit_bytes')) or MEMORY_LIMIT_BYTES
        nocache = number(usage.get('sampled_peak_nocache_bytes'))
        if peak is not None:
            row['memory_peak_ratio'] = round(peak / limit, 3)
        if nocache is not None:
            row['memory_nocache_ratio'] = round(nocache / limit, 3)
        swap, swap_limit = number(usage.get('sampled_peak_swap_bytes')), number(usage.get('swap_limit_bytes'))
        if swap is not None and swap_limit:
            row['swap_peak_ratio'] = round(swap / swap_limit, 3)
        wall = number(usage.get('wall_seconds'))
        if wall is not None:
            row['wall_ratio'] = round(wall / DEADLINE_SECONDS, 3)
        oom = usage.get('systemd_result') == 'oom-kill'
        if len(row) == 1 and not oom:
            continue  # no numbers: a kernel that did not run
        memory_key = 'memory_nocache_ratio' if 'memory_nocache_ratio' in row else 'memory_peak_ratio'
        row['warn'] = [what for what, key in RATIO_KEYS.items() if row.get(memory_key if what == 'memory' else key, 0) >= WARN_RATIO]
        if oom:
            # The no-cache peak is a 1-second sample (memory.peak is the kernel's high-water mark), so the last climb before
            # a kill can fall between two samples. A kill always warns, whatever the ratios say.
            row['warn'].append('oom')
        for what in row['warn']:
            if what == 'oom':
                warnings.append(f'{name}: out-of-memory kill')
            elif what == 'memory':
                warnings.append(f'{name}: memory ' + ('without page cache' if memory_key == 'memory_nocache_ratio' else 'peak with page cache')
                                + f' at {round(row[memory_key] * 100)}% of its cap')
            else:
                warnings.append(f'{name}: {what} at {round(row[RATIO_KEYS[what]] * 100)}% of ' + ('the job deadline' if what == 'wall' else 'its cap'))
        rows.append(row)
    return {'warn_ratio': WARN_RATIO, 'warning': bool(warnings), 'warnings': warnings, 'units': rows}


def receipt_status(data):
    """The receipt's status comes from the verdict's own rule (verdicts.admission), so the receipt and the result say the
    same: before, a run whose advisory nanoda check did not finish said not_verified here and Lean Verified in the result
    (verifier#194, reported by darkhipo). blocked (a rejection or an unpermitted axiom) stays apart from not_verified.
    A setup failure keeps its status, and so does a timeout that the rule does not pass: the result comment and the
    site importer read both. check_summary gives each check's own outcome, with its reason."""
    checks = dict(data.get('kernels', {}))
    if 'axiom_audit' in data:
        checks = {'lean': checks.pop('lean', {}), 'axiom_audit': data['axiom_audit'], **checks}
    data['check_summary'] = {name: str(c.get('status', 'not_started')) + (f" ({c['reason']})" if c.get('reason') else '')
                             for name, c in checks.items() if isinstance(c, dict)}
    data.pop('status_reason', None)
    names = data.get('theorem_names') or []
    if data.get('status') == 'setup_failed' or not names:
        return
    status, reason = admission(data, names)
    if data.get('status') == 'timeout' and status != 'passed':
        return
    data['status'], data['status_reason'] = status, reason


def finalize():
    ART.mkdir(exist_ok=True)
    if not (ART / 'receipt.json').exists():
        save({'schema_version': 1, 'status': 'setup_failed', 'steps': [], 'kernels': {}})
    data = receipt()
    stage = os.environ.get('BOS_RECEIPT_STAGE')
    if stage in ['lean', 'final']:
        data['verification_stage'] = stage
        if stage == 'lean' and data.get('kernels', {}).get('nanoda', {}).get('status') in [None, 'not_started']:
            data.setdefault('kernels', {})['nanoda'] = {'status': 'pending', 'reason': 'advisory_queued'}
    data['finished_unix'] = time.time()
    data['checked_at'] = datetime.fromtimestamp(data['finished_unix'], timezone.utc).isoformat().replace('+00:00', 'Z')
    # blocked and pending_review come from an earlier finalize (the split run's Lean stage).
    if data.get('status') not in ['passed', 'not_verified', 'blocked', 'pending_review', 'timeout']:
        data['status'] = 'setup_failed'
    data['total_wall_seconds'] = round(data['finished_unix'] - data.get('started_unix', data['finished_unix']), 3)
    data['theorems'] = {name: {
        'lean_kernel': data.get('kernels', {}).get('lean', {}).get('status', 'not_started'),
        'nanoda_kernel': data.get('kernels', {}).get('nanoda', {}).get('status', 'not_started'),
        'reported_axioms': data.get('axiom_audit', {}).get('reported_axioms', {}).get(name),
        'timing_group': 'shared theorem closure'} for name in data.get('theorem_names', [])}
    receipt_status(data)
    try:
        data['resource_report'] = resource_report(data)
    except Exception:  # a warning field never stops the receipt
        data['resource_report'] = {'warn_ratio': WARN_RATIO, 'warning': False, 'warnings': [], 'units': [],
                                   'error': 'resource_report_failed'}
    data['artifact_sha256'] = {p.name: digest(p) for p in ART.iterdir() if p.is_file() and p.name != 'receipt.json'}
    save(data)
    summary = [f'# Verifier result: {data["status"]}', '',
               *([f'Reason: `{data["status_reason"]}`', ''] if data.get('status_reason') else []),
               *[f'- {name}: {outcome}' for name, outcome in data.get('check_summary', {}).items()], '',
               f'Commit: `{data.get("request", {}).get("commit", "unknown")}`',
               f'Challenge: `{data.get("request", {}).get("challenge_file", "unknown")}`', '',
               '| Kernel | Result | Seconds | Sampled peak GiB |', '|---|---|---:|---:|']
    for name, result in data.get('kernels', {}).items():
        summary.append(f'| {name} | {result["status"]} | {result.get("wall_seconds", "—")} | {result.get("sampled_peak_cgroup_bytes", 0)/1024**3:.2f} |')
    summary += ['', *[f'Resource warning, {w}.' for w in data['resource_report']['warnings']]]
    summary += ['', 'Read the receipt and logs artifact for axiom output, provenance, and limits.',
                'A timeout, cancelled run, or incomplete kernel check is not a proof rejection.']
    if os.environ.get('GITHUB_STEP_SUMMARY'):
        with open(os.environ['GITHUB_STEP_SUMMARY'], 'a') as f: f.write('\n'.join(summary) + '\n')
    print(json.dumps({'status': data['status'], 'artifact': 'verifier-receipt-and-logs'}))


def main():
    parser = argparse.ArgumentParser(); parser.add_argument('phase', choices=['prepare', 'setup', 'build', 'pack', 'verify', 'unpack', 'verify_lean', 'verify_lean_start', 'verify_lean_wait', 'verify_nanoda', 'finalize',
                                                                'build_leg', 'build_pick'])
    phase = parser.parse_args().phase
    try:
        globals()[phase]()
    except Exception as exc:
        if (ART / 'receipt.json').exists():
            data = receipt(); data['error'] = str(exc); save(data)
        print(f'{phase}: {exc}', file=sys.stderr); raise SystemExit(1)
    if phase == 'verify' and receipt()['status'] != 'passed': raise SystemExit(1)


if __name__ == '__main__': main()
