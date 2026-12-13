"""usage: python3 -I check_copy.py Statement.lean ECO_GITDIR OAI_GITDIR  (clones of EcoDataLab/contingency-tables and openai/math)
Checks every block of Statement.lean against the pinned upstream file named in its marker, read from git objects:
each kept line must equal the upstream line at the next listed line number. Lines that differ are reported (the only
allowed ones are `open` lines with namespaces removed); lines with no upstream number (the block's `section`/`end`
wrapper and closing `end <scope>` lines) are counted."""
import re, subprocess, sys
st, eco, oai = sys.argv[1:4]
G = {'EcoDataLab': (eco, 'd851f00508840e5182fe5e9328446e65626f6e6b'), 'openai/math': (oai, 'fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb')}
lines = open(st, encoding='utf-8').read().split('\n')
i = 0; same = changed = added = blocks = dropped = unprivate = 0; report = []
while i < len(lines):
    m = re.match(r'^-- source: (\S+) (\w+) (\S+), lines (.*)$', lines[i])
    if not m: i += 1; continue
    blocks += 1
    repo, rev8, rel, spec = m.groups(); g, rev = G[repo]; assert rev.startswith(rev8)
    up = subprocess.run(['git', '-C', g, 'show', f'{rev}:{rel}'], capture_output=True, text=True, check=True).stdout.split('\n')
    nums = []
    for part in spec.split(', '):
        a, _, b = part.partition('-'); nums += list(range(int(a), int(b or a) + 1))
    assert lines[i + 1] == 'section'; j = i + 2; k = 0
    while not (lines[j] == 'end' and (j + 1 >= len(lines) or lines[j + 1] == '' )):
        while k < len(nums) and lines[j] != up[nums[k] - 1] and up[nums[k] - 1].startswith('open') and \
                k + 1 < len(nums) and lines[j] == up[nums[k + 1] - 1]:
            dropped += 1; report.append(f'{rel}:{nums[k]}: {up[nums[k]-1]!r} dropped (no closure namespace)'); k += 1
        if k < len(nums) and lines[j] == up[nums[k] - 1]: same += 1; k += 1
        elif k < len(nums) and up[nums[k] - 1].startswith('private ') and lines[j] == up[nums[k] - 1][len('private '):]:
            unprivate += 1; report.append(f'{rel}:{nums[k]}: `private ` removed'); k += 1
        elif k < len(nums) and lines[j].startswith('open') and up[nums[k] - 1].startswith('open'):
            changed += 1; report.append(f'{rel}:{nums[k]}: {up[nums[k]-1]!r} -> {lines[j]!r}'); k += 1
        elif re.match(r'^end( \S+)?$', lines[j]): added += 1
        else: raise SystemExit(f'MISMATCH at Statement line {j+1}: {lines[j]!r} (upstream {rel}:{nums[k] if k < len(nums) else "?"})')
        j += 1
    assert k == len(nums), (rel, k, len(nums))
    i = j + 1
print(f'blocks {blocks}: {same} lines byte-identical to upstream, {changed} open lines with namespaces removed, {dropped} open lines dropped, {added} closing end lines added, {unprivate} `private` words removed')
for r in report: print('  ' + r)
