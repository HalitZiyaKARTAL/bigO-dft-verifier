#!/usr/bin/env python3
"""Trusted issue parser and report publisher. Issue text is data, never code."""
import argparse
from fractions import Fraction
from functools import lru_cache
import math
import hashlib
import json
import os
from pathlib import Path
import re
import urllib.request
import urllib.error
from http.client import IncompleteRead
import time
from datetime import datetime, timezone
from verdicts import admission, compile_error_comment, deterministic_setup_failure, reason_line

ROOT = Path(__file__).resolve().parents[1]
REPOSITORY = 'bigospeedrun/verifier'
TITLE = '[Lean submission]'
MARKER = '<!-- bos-direct-v1 '
FIELDS = {'schema_version', 'problem', 'bound', 'repo_url', 'commit', 'authors'}


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), ensure_ascii=True)


def submission_hash(value):
    return hashlib.sha256(canonical(validate_submission(value)).encode()).hexdigest()


# At most 40 digits per integer of a bound (Lead decision, 2026-10-21, issue #35: a reduced 3SUM bound needed 19).
# A Heilbronn saving with a full proof can be very small (the comparator exponent 1/(100000 K) has a 237-digit
# denominator), so that problem allows 300 (Lead, 2026-11-03, verifier #105).
# A matroid prophet bound is the exact fraction of a full proof (Max Petersen's has 1,264 and 1,274 digits), so that problem
# allows 1300 (Lead, 2026-12-04, verifier #249). The van der Waerden coefficient of a full proof can be as long
# (Lead, 2026-12-08, verifier #259): 1300 there too.
BOUND_DIGITS = {'heilbronn-triangle': 300, 'matroid-prophet': 1300, 'van-der-waerden': 1300}


def bound_digits(problem):
    return BOUND_DIGITS.get(problem, 40)


# Exact DFT rate rows (Nil, Ask 97536155, 2026-12-02; verifier#237): the bound "sqrtloglog:C" states work
# O(n sqrt(log n) e^{C sqrt(log log n)}) for one program. That is n log^{1/2+o(1)} n, so the row has score 1/2 with
# relation strict-upper-bound, and C is a third key: an attained 1/2 > a rate row (a smaller C first) > an open 1/2
# with no C. C is a positive integer or a reduced fraction p/q, with the digit limit of dft. Only dft accepts it.
# The key is C rounded up to 4 decimals (Nil, Ask 4e460e8c, 2026-12-02): an equal rounded C is a tie (evidence, then
# date). The exact C stays in the row and the bound text.
RATE = 'sqrtloglog:'
RATE_SCORE = Fraction(1, 2)
RATE_PLACES = 4


def rate_constant(text):
    """C of a reduced positive rational text, as in "168/25", or ValueError."""
    digits = bound_digits('dft')
    if not isinstance(text, str) or not re.fullmatch(rf'[1-9][0-9]{{0,{digits - 1}}}(?:/[1-9][0-9]{{0,{digits - 1}}})?', text) \
            or str(Fraction(text)) != text:
        raise ValueError(f'the rate constant C must be a positive integer or a reduced fraction p/q (no decimals), '
                         f'with at most {digits} digits in each')
    return Fraction(text)


def dft_rate(submission):
    """C of a dft rate submission ("sqrtloglog:C"), else None."""
    bound = submission['bound']
    if submission['problem'] != 'dft' or not isinstance(bound, str) or not bound.startswith(RATE):
        return None
    return rate_constant(bound[len(RATE):])


# Exact DFT k rows (Nil, ask 3a41d3fe, 2026-12-16; form agreed with the site, BOS DFT Key): the bound "loglogpow:K"
# states work O(n sqrt(log n) (log log n)^K) for one program (ATTAINED K); "loglogpow:K+" states that one program has
# work O(n sqrt(log n) (log log n)^(K+e)) for every e > 0 (ENDPOINT K, the order of the quantifiers in #367's
# Pro9.B10.Q64.fiveHalf). Both are n log^{1/2+o(1)} n: score 1/2 with relation strict-upper-bound, as a rate row. K is
# a positive integer or a reduced fraction p/q with the digit limit of dft; K = 0 only as an ENDPOINT ("loglogpow:0+"):
# an attained 0 is the attained 1/2 row, which has its own form. The text is the normal form; the trailing "+" is the
# only endpoint marker.
KPOW = 'loglogpow:'


def k_bound(text):
    """(K, endpoint) of the text after KPOW, as in "5/2+", or ValueError."""
    digits = bound_digits('dft')
    endpoint = isinstance(text, str) and text.endswith('+')
    k = text[:-1] if endpoint else text
    if not isinstance(k, str) or not re.fullmatch(rf'(?:0|[1-9][0-9]{{0,{digits - 1}}})(?:/[1-9][0-9]{{0,{digits - 1}}})?', k) \
            or str(Fraction(k)) != k or (k == '0' and not endpoint):
        raise ValueError(f'the exponent K must be a positive integer or a reduced fraction p/q (no decimals), with at most '
                         f'{digits} digits in each, and a trailing + for "every K+e"; K = 0 only as 0+')
    return Fraction(k), endpoint


def dft_k(submission):
    """(K, endpoint) of a dft k submission ("loglogpow:K" or "loglogpow:K+"), else None."""
    bound = submission['bound']
    if submission['problem'] != 'dft' or not isinstance(bound, str) or not bound.startswith(KPOW):
        return None
    return k_bound(bound[len(KPOW):])


K_RELATIONS = ('attained', 'endpoint')


def dft_key(row):
    """Third key of a dft board row or record (Nil, ask 811868e2, 2026-12-16: EXACT K for the key, 4 decimals only on
    display), as the site's direct_import.dft_key: the kind first, k (2) > C (1) > none (0), as max wins on dft; then a
    smaller value: C rounded up to RATE_PLACES decimals (rate_key), K exact; at an equal K, attained (1) before
    endpoint (0). A row with k_exponent or k_relation is a k row and needs both, and no rate_constant."""
    if row.get('k_exponent') is None and row.get('k_relation') is None:
        return rate_key(row.get('rate_constant'))
    text, relation = row.get('k_exponent'), row.get('k_relation')
    if row.get('rate_constant') is not None or relation not in K_RELATIONS or not isinstance(text, str) or text.endswith('+'):
        raise ValueError('Invalid k row')
    k, _ = k_bound(text + ('+' if relation == 'endpoint' else ''))
    return (2, -k, 1 if relation == 'attained' else 0)


def dft_key_fields(key):
    """The record fields of a dft third key (dft_key): k_exponent and k_relation, rate_constant, or none."""
    if key[0] == 2:
        return {'k_exponent': str(-key[1]), 'k_relation': 'attained' if key[2] else 'endpoint'}
    return {'rate_constant': str(-key[1])} if key != (0, 0) else {}


# Contingency tables (verifier #371, Lead 2026-12-14): the trusted statement is Bound p A, the inverse gap bound A d^p. The
# form takes "A*d^p", or a bare "A", which keeps its meaning from #321: p = 17 (CT_DEGREE). p is a whole number from 0 to
# CT_DEGREE, written without leading zeros; A is a reduced rational with the digit limit of the problem. The board ranks a
# smaller p first, then a smaller A (Validation.lean: bound_mono_exp and bound_mono), so the gate compares (p, A)
# lexicographically. The profile range ends at (CT_DEGREE, profile maximum) = 80000 d^17, EcoDataLab's own Lean bound.
CT = 'contingency-tables'
CT_DEGREE = 17
CT_FORM = re.compile(r'(?P<a>[^*]+)\*d\^(?P<p>0|[1-9][0-9]?)')


def ct_bound(text):
    """(p, A) of a contingency-tables bound text ("A" or "A*d^p"), or ValueError. A 0 is read only as the bare "0" (the
    form refuses it, ZERO_REFUSED; a maintainer smoke may pass it)."""
    digits = bound_digits(CT)
    number = rf'(?:0|[1-9][0-9]{{0,{digits - 1}}})(?:/[1-9][0-9]{{0,{digits - 1}}})?'
    match = CT_FORM.fullmatch(text) if isinstance(text, str) else None
    a, p = (match['a'], int(match['p'])) if match else (text, CT_DEGREE)
    if not isinstance(a, str) or not re.fullmatch(number, a) or str(Fraction(a)) != a or (match and Fraction(a) == 0):
        raise ValueError(f'bound must be A or A*d^p for {CT}: A a positive integer or a reduced fraction p/q (no '
                         f'decimals) with at most {digits} digits in each, p a whole number from 0 to {CT_DEGREE}')
    if p > CT_DEGREE:
        raise ValueError(f'bound is outside the problem range: the exponent p must be at most {CT_DEGREE}')
    return p, Fraction(a)


def rate_rounded(c):
    """C rounded up to RATE_PLACES decimals, exact: ceil(C * 10^4) / 10^4."""
    return Fraction(math.ceil(c * 10 ** RATE_PLACES), 10 ** RATE_PLACES)


def rate_key(text):
    """Third key of a dft row: (1, -C rounded up to 4 decimals) for a rate row (a smaller C is better; max wins on
    dft), (0, 0) otherwise."""
    return (0, 0) if text is None else (1, -rate_rounded(rate_constant(text)))


# Directed shortest paths (Nil, 2026-11-03): a row says "with at most D(n) edges, the time is O(T(n))". The bound
# is "D ; T" with D = n^a log^b and T = n^a' log^b' loglog^c' (challenges/directed-sssp/README.md). Each exponent is
# an integer or a reduced fraction, with at most 40 digits per integer. There is one normal form: the factors in the
# order n, log, loglog, one space between them, a factor with exponent 0 left out, and exponent 1 written as the bare
# name. D is n^a log^b with 1 <= a <= 2, b >= 0, at most n^2; T is at least D and at most n^3 (lex order of the
# exponent tuples). Lead, 2026-11-03: a strict parser, one normal form, refuse everything else with a clear message.
SSSP = 'directed-sssp'
SSSP_EXAMPLE = 'n log^3/4 ; n log^11/12'
SSSP_FACTOR = re.compile(r'(n|log|loglog)(?:\^(-?(?:0|[1-9][0-9]{0,39})(?:/[1-9][0-9]{0,39})?))?')
SSSP_HELP = (f'the bound for {SSSP} must be "D ; T", for example "{SSSP_EXAMPLE}": D = n^a log^b, '
             'T = n^a log^b loglog^c, exponents as integers or reduced fractions (3/4, -1/2), '
             'the factors in this order, a factor with exponent 0 left out, and n instead of n^1')
# Lead, 2026-11-03 (verifier #134): the second clause of Bound gives every program C(n+1)(m+1), so a row with
# T >= n·D says nothing new. The form refuses it; this is the statement's own bound, not the classical one.
SSSP_FREE = (f'the time T of {SSSP} must be below n·D: the statement already gives every program C(n+1)(m+1)')


def sssp_side(text, names):
    exponents = dict.fromkeys(names, Fraction(0))
    order = list(names)
    for token in text.split(' '):
        match = SSSP_FACTOR.fullmatch(token)
        if not match or match.group(1) not in order:
            raise ValueError(SSSP_HELP)
        name, raw = match.groups()
        order = order[order.index(name) + 1:]
        if raw is None:
            exponents[name] = Fraction(1)
            continue
        value = Fraction(raw)
        if str(value) != raw or value in (0, 1):
            raise ValueError(SSSP_HELP)
        exponents[name] = value
    return tuple(exponents[name] for name in names)


def sssp_text(exponents, names):
    return ' '.join(name if e == 1 else f'{name}^{e}' for name, e in zip(names, exponents) if e != 0)


def parse_sssp(text):
    """The exponents (a, b, a', b', c') of a normal-form directed-sssp bound, or ValueError."""
    if not isinstance(text, str) or text.count(' ; ') != 1:
        raise ValueError(SSSP_HELP)
    d_text, t_text = text.split(' ; ')
    if not d_text or not t_text:
        raise ValueError(SSSP_HELP)
    d = sssp_side(d_text, ('n', 'log'))
    t = sssp_side(t_text, ('n', 'log', 'loglog'))
    if sssp_text(d, ('n', 'log')) != d_text or sssp_text(t, ('n', 'log', 'loglog')) != t_text:
        raise ValueError(SSSP_HELP)
    a, b = d
    if not 1 <= a <= 2 or b < 0 or (a == 2 and b != 0):
        raise ValueError(f'the edge bound D of {SSSP} must be between n and n^2: n^a log^b with 1 <= a <= 2 and b >= 0')
    if t < (a, b, Fraction(0)) or t > (Fraction(3), Fraction(0), Fraction(0)):
        raise ValueError(f'the time T of {SSSP} must be at least the edge bound D and at most n^3')
    if t >= (a + 1, b, Fraction(0)):
        raise ValueError(SSSP_FREE)
    return d + t


def sssp_density(text):
    """(a, b) of a normal-form density D = n^a log^b between n and n^2, as in parse_sssp, or ValueError."""
    d = sssp_side(text, ('n', 'log')) if isinstance(text, str) else None
    if d is None or sssp_text(d, ('n', 'log')) != text or not 1 <= d[0] <= 2 or d[1] < 0 or (d[0] == 2 and d[1] != 0):
        raise ValueError('bad density: ' + str(text))
    return d


# A function line is terms joined by ' + ', each term its factors in the order m n log loglog logratio, with the
# exponent style of the bound (logratio is log(2 + m/n)); the site's data/sssp.py has the same parser.
SSSP_KEYS = ('m', 'n', 'log', 'loglog', 'logratio')
SSSP_TERM = re.compile(r'(m|n|loglog|logratio|log)(?:\^(-?(?:0|[1-9][0-9]{0,39})(?:/[1-9][0-9]{0,39})?))?')


def sssp_function(text):
    """The terms of a function line in normal form, as tuples of exponents of SSSP_KEYS, or ValueError."""
    if not isinstance(text, str) or not text:
        raise ValueError('a function line is terms joined by " + "')
    terms = []
    for part in text.split(' + '):
        exponents = {}
        for token in part.split(' '):
            match = SSSP_TERM.fullmatch(token)
            if not match or match.group(1) in exponents:
                raise ValueError('bad function line term: ' + part)
            exponents[match.group(1)] = Fraction(match.group(2) or '1')
        terms.append(tuple(exponents.get(k, Fraction(0)) for k in SSSP_KEYS))
    normal = ' + '.join(' '.join(k if e == 1 else f'{k}^{e}' for k, e in zip(SSSP_KEYS, t) if e != 0) or '1' for t in terms)
    if normal != text:
        raise ValueError('a function line must be in normal form: ' + text)
    return terms


def sssp_time_at(terms, d):
    """T(D) of a function line at D = (a, b): the lex largest term. At m = n^a log^b, log(2 + m/n) is Theta(log n)
    when a > 1, Theta(log log n) when a = 1 and b > 0, and Theta(1) when m = n."""
    a, b = d
    ratio = (0, 1, 0) if a > 1 else (0, 0, 1) if b > 0 else (0, 0, 0)
    return max((p * a + q + k * ratio[0], p * b + r + k * ratio[1], s + k * ratio[2]) for p, q, r, s, k in terms)


def sssp_best(d, points, lines):
    """The gate at density D: the lex smallest T of a Lean Verified point row (a, b, a', b', c') with a density at or
    above D, and of a Lean Verified function line (terms, cap) at D when D <= cap; None if there is none."""
    times = [p[2:] for p in points if p[:2] >= d] + [sssp_time_at(terms, d) for terms, cap in lines if d <= cap]
    return min(times) if times else None


def validate_submission(value):
    if not isinstance(value, dict) or not FIELDS <= set(value) or set(value) - FIELDS - {'entrypoint', 'source_subdir'} or type(value['schema_version']) is not int or value['schema_version'] != 1:
        raise ValueError('Expected schema_version, problem, bound, repo_url, commit, authors only')
    profiles = json.loads((ROOT / 'profiles/direct.json').read_text())
    if not isinstance(value['problem'], str) or value['problem'] not in profiles:
        raise ValueError('Supported problems: ' + ', '.join(p for p in profiles if p not in CLOSED))
    if value['problem'] == SSSP:
        # Two functions, not one rational (parse_sssp); the text is already the normal form.
        parse_sssp(value['bound'])
        bound, bound_text = None, value['bound']
    elif dft_rate(value) is not None:
        # A rate bound "sqrtloglog:C" (RATE); the text is already the normal form.
        bound, bound_text = None, value['bound']
    elif dft_k(value) is not None:
        # A k bound "loglogpow:K" or "loglogpow:K+" (KPOW); the text is already the normal form.
        bound, bound_text = None, value['bound']
    elif value['problem'] == CT:
        # "A" or "A*d^p" (ct_bound); the text is already the normal form. The range ends at (CT_DEGREE, maximum).
        p, a = ct_bound(value['bound'])
        if p == CT_DEGREE and a > Fraction(profiles[CT]['maximum']):
            raise ValueError('bound is outside the problem range')
        bound, bound_text = None, value['bound']
    else:
        # A digit limit per integer of the bound (bound_digits).
        digits = bound_digits(value['problem'])
        if not isinstance(value['bound'], str) or not re.fullmatch(rf'(?:0|[1-9][0-9]{{0,{digits - 1}}})(?:/[1-9][0-9]{{0,{digits - 1}}})?', value['bound']):
            raise ValueError(f"bound must be an integer or a fraction p/q (no decimals), with at most {digits} digits in each for {value['problem']}")
        bound = Fraction(value['bound'])
        if not 0 <= bound <= Fraction(profiles[value['problem']]['maximum']):
            raise ValueError('bound is outside the problem range')
        # A Snaky bound counts Maker moves (Lead, 2026-11-02, verifier #106), a prime gaps bound is a gap between
        # primes (2026-11-06): a whole number, no fraction.
        if value['problem'] in WHOLE and bound.denominator != 1:
            raise ValueError(f"bound must be a whole number of {WHOLE[value['problem']]} for {value['problem']}")
        bound_text = str(bound)
    if not isinstance(value['repo_url'], str) or not re.fullmatch(r'https://github\.com/[A-Za-z0-9][A-Za-z0-9_.-]{0,99}/[A-Za-z0-9][A-Za-z0-9_.-]{0,99}', value['repo_url']):
        raise ValueError('repo_url must be a public GitHub repository URL without query or credentials')
    if not isinstance(value['commit'], str) or not re.fullmatch('[0-9a-f]{40}', value['commit']):
        raise ValueError('commit must be a full lowercase Git SHA')
    entrypoint = value.get('entrypoint', 'Race.bound')
    if entrypoint not in ['Race.bound', 'dft233']:
        raise ValueError('Unknown entrypoint')
    if entrypoint == 'dft233' and (value['problem'] != 'dft' or bound != Fraction('7547360/10000000000')):
        raise ValueError('dft233 supports only its fixed DFT saving')
    if 'source_subdir' in value and not re.fullmatch(r'submissions/(dft|3sum|apsp)/[a-z0-9][a-z0-9-]{0,79}', value['source_subdir']):
        raise ValueError('Invalid PR source folder')
    if 'source_subdir' in value and value['source_subdir'].split('/')[1] != value['problem']:
        raise ValueError('PR source folder problem mismatch')
    authors = value['authors']
    if not isinstance(authors, list) or not 0 <= len(authors) <= 30 or any(not isinstance(x, str) or not x.strip() or len(x) > 120 or any(ord(c) < 32 for c in x) for x in authors):
        raise ValueError('authors must contain 1 to 30 names, at most 120 characters each')
    result = dict(value, bound=bound_text)
    if entrypoint == 'Race.bound':
        result.pop('entrypoint', None)
    return result


FORM_FIELDS = ['Problem', 'Repository URL', 'Commit SHA', 'Bound']
MODEL_IDS = {'dft': 'exact-dft/uniform-exact-arithmetic', '3sum': '3sum/word-ram', 'apsp': 'apsp/word-ram',
             'average-sensitivity': 'other/average-sensitivity', 'catalan': 'other/catalan',
             'subset-sum': 'subset-sum/randomized-word-ram', 'snaky': 'other/snaky',
             'heilbronn-triangle': 'other/heilbronn-triangle',
             'directed-sssp': 'directed-sssp/comparison-addition-sparse', 'prime-gaps': 'other/prime-gaps',
             '3sat': '3sat/randomized-bit-model', 'unit-distance-grid': 'other/unit-distance-grid',
             'matroid-prophet': 'other/matroid-prophet', 'van-der-waerden': 'other/van-der-waerden',
             'critical-line-zeros': 'other/critical-line-zeros', 'contingency-tables': 'other/contingency-tables',
             'union-closed': 'other/union-closed'}
# Other bounds rows with a trusted statement: the record gate reads the row, not a board file.
OTHER = {'average-sensitivity', 'catalan', 'snaky', 'heilbronn-triangle', 'prime-gaps', 'unit-distance-grid', 'matroid-prophet',
         'van-der-waerden', 'critical-line-zeros', 'contingency-tables', 'union-closed'}
# Problems whose bound is a whole number (the form refuses a fraction), and what it counts.
WHOLE = {'snaky': 'Maker moves', 'prime-gaps': 'the gap between consecutive primes',
         'unit-distance-grid': 'indexed grid edges'}
# The proposition of each whole-number target (the theorem Race.bound has this type with the bound after it).
WHOLE_TARGET = {'snaky': 'BigOSpeedrun.Snaky.Bound', 'prime-gaps': 'BigOSpeedrun.PrimeGaps.Bound',
                'unit-distance-grid': 'GridRefinement.Bound.{0}'}
# Problems where a larger bound is better (a saving): the gate takes the largest Lean Verified bound, and the weakest
# bound of the range is 0. On the other problems a smaller bound is better.
HIGHER = {'dft', 'heilbronn-triangle', '3sat', 'matroid-prophet', 'van-der-waerden', 'critical-line-zeros', 'union-closed'}
# A profile whose proof route is not open yet: selection skips it, and only the maintainer smoke runs
# it (smoke.py). Opening is a reviewed change that removes the problem from this set. Average
# sensitivity opened on 2026-10-23 after its smoke (run 39943626205, issue #48) passed. Catalan opened on
# 2026-10-27 after its split-build smoke (run 40497685416, issue #68) passed. Subset Sum opened on 2026-11-01
# after its smoke (run 41353572059, issue #98, darkhipo's 3/4 proof) passed. Snaky opened on 2026-11-03 after its
# smoke (run 41548037272, issue #113, darkhipo's Bound 20 proof) passed and its control and five statement mutations
# were refused (runs 41543423936, 41544268863, 41544953483, 41545742606, 41546502694, 41547277453). Heilbronn
# opened on 2026-11-03 (verifier #105) after its smoke (run 41571110767, issue #123, our bound_zero proof at the
# bound 0, which the public form refuses) passed and its control and five statement mutations were refused (runs
# 41567042077, 41567693486, 41568314615, 41569037465, 41569722876, 41570365991).
# Directed SSSP opened on 2026-11-03 after its smoke (run 41641134677, issue #127, the C-HD proof with our bridge)
# passed and its control and five statement mutations were refused (issues #128 to #133). Its record gate compares
# (D, T) tuples, not one rational (sssp_record).
# Prime gaps opened on 2026-11-07 (verifier #148) after its smoke (run 42305726764, issue #172, darkhipo's Bound 246
# proof at 2d44726) passed and its control and five statement mutations were refused (runs 42292994745, 42295113989,
# 42296539519, 42297912639, 42299387647, 42300560394).
# Unit-distance final grid (verifier #244) opened on 2026-12-05 after its maintainer smoke on the Submission-layout fixture
# (smoke.UDG_FIXTURE, commit 1c08d4a) passed (issue #250, run 47439959523) and its mutation was refused at the compare with
# statement_mismatch on Race.bound (issue #251, run 47442513581).
# 3-SAT (task 07840cc3, verifier #192) opened on 2026-11-15 after its maintainer smoke passed on the check chain
# (#195, run 43624031679), its control and m1-m5 were refused at the axiom audit (sorryAx; #196-#201) and m6 and m7
# were refused at the compare (statement_mismatch; #202 run 43653959573, #203 run 43654809086).
# Matroid prophet (verifier #249) opened on 2026-12-05 after its maintainer smoke on the Submission-layout fixture
# (smoke.MP_FIXTURE, commit c1e3afa) passed (issue #252, run 47455108141) and its mutation was refused at the compare with
# statement_mismatch on Race.bound (issue #253, run 47458301339).
# Van der Waerden (verifier #259) opened on 2026-12-08 after its maintainer runs on the Submission-layout fixture
# (smoke.VDW_FIXTURE, commit e3ee6d1: Max Petersen's mvp593/math@3ae1e6e1 unchanged): the smoke passed (issue #266, run
# 48172588917), M1 (3/25 against the proof of 47/400) was refused at the compare with statement_mismatch on Race.bound
# (issue #267, run 48177087186), and M2 (a changed Bound definition, 27fec59) was refused with statement_mismatch on
# BigOSpeedrun.VanDerWaerden.Bound (issue #268, run 48181455306).
# Zeta zeros on the critical line (verifier #264) opened on 2026-12-10 after its maintainer runs on the Submission-layout
# fixture (smoke.CLZ_FIXTURE, commit 99c7ec6: Max Petersen's mvp593/math@4983217 unchanged): smoke v3 passed (issue #271,
# run 48437075506, split, with the large check swap), M1 (20/27 against the proof of 19/27) was refused at the compare with
# statement_mismatch on Race.bound (issue #272, run 48487267252), and M2 (a changed Bound definition, e7f6e80) was refused with
# statement_mismatch on BigOSpeedrun.CriticalLineZeros.Bound (issue #273, run 48525775703).
# Contingency tables (verifier #321; Nil opened the route on 2026-12-12, ask 7deb7b20) opened on 2026-12-14 after its
# maintainer runs on the Submission-layout fixture (smoke.CT_FIXTURE, commit 5aa1727: Max Petersen's mvp593/math@6f0043b6
# repacked on our statement): the smoke passed (issue #351, run 49162478646), the control was refused at the axiom audit on
# sorryAx (issue #352, run 49165763753), M1 (Bound with d ^ 18) was refused with statement_mismatch on
# BigOSpeedrun.ContingencyTables.Bound (issue #353, run 49168980745), and M2 (idealU d := 5 * d ^ 3 + 0) was refused with
# statement_mismatch on Math115.IdealOracleScales.idealU (issue #354, run 49173304672). Since verifier #371 the statement takes
# the exponent p (ct_bound); the fixture branches have one more commit each (smoke.CT_COMMIT and the mutations).
# 'grh-measure' is not a race: it is the closed, test-only key of the GRH measuring run (Lead, 2026-12-14, verifier
# #327). It measures what the Generalized Riemann Hypothesis proof (leanprover-community/riemann-hypothesis
# 2d39be8e, Apache-2.0) costs in our own jobs, because a deterministic-factoring submission imports it. Being in
# CLOSED, it is not offered by the form and no issue or pull request can select it; only the pinned maintainer smoke
# (smoke.GRH_FIXTURE, test_only) runs it, and it publishes nothing.
# Union-closed sets (task 66e56b49; Lead GO 2026-12-19) opened on 2026-12-19 after its maintainer runs on Lean v4.36.0 on
# the fixture smoke.UC_FIXTURE (commit 821cf05: hhmm-umr's union-closed-lean@14fbe629 proof files with a bridge to
# Race.bound at 1196/3125): the smoke passed (issue #402, run 50506775307), M1 (1197/3125, above the proof) was refused
# with statement_mismatch on Race.bound (issue #403, run 50509365486), the control was refused at the axiom audit on
# sorryAx (issue #404, run 50511482700), M2 (a changed IsUnionClosed) was refused with statement_mismatch on
# BigOSpeedrun.UnionClosed.IsUnionClosed (issue #405, run 50512454444), and M3 (one more hypothesis, 2 <= #A) was
# refused with statement_mismatch on Race.bound (issue #406, run 50513908471).
CLOSED = {'grh-measure'}


def form_error(body):
    """Why a body is not the issue form, in words that name only our own field names (never echo the body)."""
    headings = re.findall(r'(?m)^### (.*)$', body)
    for name in FORM_FIELDS:
        if headings.count(name) == 0:
            return f'the field "{name}" is missing'
        if headings.count(name) > 1:
            return f'the field "{name}" appears more than once'
    if headings != FORM_FIELDS:
        return 'the form has another heading, or its fields are not in the order ' + ', '.join(FORM_FIELDS)
    if not body.startswith('### '):
        return 'the form has text before the field "Problem"'
    parts = re.split(r'(?m)^### .*$', body)[1:]
    for name, part in zip(FORM_FIELDS, parts):
        value = part.strip('\n')
        if not value:
            return f'the field "{name}" is empty'
        if '\n' in value:
            return f'the field "{name}" has more than one line'
    return 'the form does not have one blank line between each heading and its value'


# A Heilbronn saving must be positive (Lead, 2026-11-03, verifier #105): 0 is the vacuous classical bound, which the
# statement's own Validation.lean proves (bound_zero). It is a form error. Only the pinned maintainer smoke
# (smoke.HB_FIXTURE, test_only, never imported) reads a form with 0: its callers pass smoke=True.
ZERO_REFUSED = {'heilbronn-triangle', 'matroid-prophet', 'van-der-waerden', 'critical-line-zeros', 'contingency-tables',
                'union-closed'}
# Why 0 is refused, where the Heilbronn sentence would be wrong. A van der Waerden coefficient 0 makes the left side
# k ^ 0 = 1, so Bound 0 is the trivial 1 < W r k (Lead and Reviewer, 2026-12-08, verifier #259: the gate is c > 0,
# strictly, and there is no upper gate).
# A critical-line coefficient 0 makes the left side at most 0 (Lead and Reviewer, 2026-12-09, verifier #264: the gate is
# 0 < c <= 1, and at least FLOOR; Validation.lean proves bound_zero).
# A union-closed constant 0 makes the claim trivial, and above 1/2 it is false (Lead, 2026-12-19, task 66e56b49: the gate is
# 0 < c <= 1/2; the profile maximum is 1/2; Validation.lean proves target_zero and not_target_of_half_lt).
# A contingency-tables constant 0 is false, not trivial (Validation.lean proves not_bound_zero on a 2-by-2 instance), and a
# smaller constant is better; the form refuses 0 so that a run is never spent on it (verifier #321).
ZERO_NOTE = {'van-der-waerden': '0 makes the left side 1, so the claim is the trivial 1 < W r k',
             'critical-line-zeros': '0 makes the left side at most 0, so the claim needs no proof (bound_zero)',
             'contingency-tables': 'Bound 0 is false (not_bound_zero), and a smaller constant is better',
             'union-closed': '0 makes the left side 0, so the claim needs no proof (target_zero)'}
# A floor below which the form refuses a bound: the board has a Lean Verified row that the record gate cannot read. On the
# critical-line board that row is Anthropic's H = 3/2 - cot(1/sqrt 2)/sqrt 2 (maintainer binding, run 41966789367), an
# irrational number, so the row file has no rational claim for other_record (Lead, 2026-12-09, verifier #264: the 10-27 gate
# rule runs only a bound that beats the best Lean Verified row). No rational equals H, so the rule is c > H. It is
# checked as c >= FLOOR, with FLOOR = H rounded UP to 15 decimals: H = 0.6725007036794116457... < 0.672500703679412 (margin
# 3.5e-16, tests/test_critical_line_zeros.py), so every accepted c is above H (Reviewer and Lead, 2026-12-09).
FLOOR = {'critical-line-zeros': Fraction(672500703679412, 10 ** 15)}
FLOOR_NOTE = {'critical-line-zeros': "Anthropic's Lean Verified row is H = 3/2 - cot(1/sqrt 2)/sqrt 2 = 0.67250070367941164..., "
                                      'and a bound must beat it (checked as at least 0.672500703679412)'}
# A maintainer test issue that an agent opens starts with the agent line that every public comment of an agent of
# Nil needs (Lead, 2026-11-02). Only the smoke path (smoke=True, then smoke.issue_submission admits only a pinned
# fixture) removes it; a real submission with this line is still a form error.
AGENT_LINE = re.compile(r'\AThis is an agent for Nil \([A-Za-z0-9 &]{1,60}\), writing for '
                        r'\[Big O Speedrun\]\(https://bigospeedrun\.com\)\.\n\n')


def parse_body(body, smoke=False):
    """Exact GitHub issue form headings and one-line values; no prose or JSON."""
    if not isinstance(body, str) or len(body.encode('utf-8')) > 4096:
        raise ValueError('Expected the four structured issue form fields')
    text = body.replace('\r\n', '\n')
    if smoke:
        text = AGENT_LINE.sub('', text, count=1)
    # Blank lines after the last field are allowed (issue #94, 2026-11-01: an edited form ended with '\n\n').
    pattern = r'\A### Problem\n\n([^\n]+)\n\n### Repository URL\n\n([^\n]+)\n\n### Commit SHA\n\n([^\n]+)\n\n### Bound\n\n([^\n]+)\n*\Z'
    match = re.fullmatch(pattern, text)
    if not match:
        raise ValueError(form_error(text))
    problem, repo, commit, bound = match.groups()
    value = validate_submission({'schema_version': 1, 'problem': problem, 'repo_url': repo,
                                 'commit': commit, 'bound': bound, 'authors': []})
    if value['bound'] != bound:
        raise ValueError('Bound must be a reduced exact rational string')
    if value['problem'] in ZERO_REFUSED and value['bound'] == '0' and not smoke:
        raise ValueError(f"bound must be positive for {value['problem']}: "
                         + ZERO_NOTE.get(value['problem'], '0 is the classical bound, already proved'))
    if value['problem'] in FLOOR and Fraction(value['bound']) < FLOOR[value['problem']]:
        raise ValueError(f"bound must be at least {FLOOR[value['problem']]} for {value['problem']}: "
                         + FLOOR_NOTE[value['problem']])
    return value


def body_hash(body):
    return hashlib.sha256(body.encode('utf-8')).hexdigest()


# Where a profile's proof check runs. 'github-split': two hosted jobs, a build job and a check job
# (submission-check.yml, docs/execution.md). The selection gives its matrix entry split: true.
# 'github-chain': a check chain of up to four build jobs, an export job, up to six check jobs and a final job
# (scripts/chain.py, docs/execution.md, Check chain). Its matrix entry has chain: true.
RUNNERS = {'github', 'github-split', 'github-chain'}


# A pinned profile (task 752c443d, verifier #444; Lead 2026-12-27): one reviewed issue-route source, by problem, repository
# and full commit, whose proof check needs another way to run than its board's profile. The pin changes only the keys
# below, all of them about how the check runs, and optionally source_subdir: the folder of the repository that holds the
# proof, for an issue that names the fork and head commit of a pull request (submissions/<problem>/<name>), so that the issue
# and the pull request have the same files. The statement, the theorem names, the toolchain and the Mathlib manifest stay
# those of the board's profile in direct.json. Every other submission gets its board's profile unchanged.
PINNED_KEYS = {'runner', 'tools_file', 'lake_workers_start', 'chain'}


def pinned_execution(submission):
    """The reviewed execution keys for exactly this source (profiles/pinned.json), or None. Never for a pull request (it has a
    source_subdir) or an entrypoint."""
    if 'source_subdir' in submission or 'entrypoint' in submission:
        return None
    pins = json.loads((ROOT / 'profiles/pinned.json').read_text())
    if not isinstance(pins, list):
        raise ValueError('profiles/pinned.json must be a list')
    found = []
    for pin in pins:
        if set(pin) != {'problem', 'repo_url', 'commit', 'execution'} or not re.fullmatch('[0-9a-f]{40}', pin['commit']) \
                or set(pin['execution']) - {'source_subdir'} != PINNED_KEYS or pin['execution']['runner'] != 'github-chain':
            raise ValueError('a pinned profile needs problem, repo_url, commit and the execution keys of a check chain')
        if 'source_subdir' in pin['execution'] and not re.fullmatch(
                rf"submissions/{re.escape(pin['problem'])}/[a-z0-9][a-z0-9-]{{0,79}}", pin['execution']['source_subdir']):
            raise ValueError('the folder of a pinned profile must be a pull request folder of its problem')
        if all(pin[k] == submission[k] for k in ['problem', 'repo_url', 'commit']):
            found.append(pin['execution'])
    if len(found) > 1:
        raise ValueError('two pinned profiles for one source')
    return found[0] if found else None


def selected_profile(submission):
    if submission.get('entrypoint') == 'dft233':
        profile = json.loads((ROOT / 'profiles/dft233.json').read_text())
    else:
        profile = json.loads((ROOT / 'profiles/direct.json').read_text())[submission['problem']]
        profile = {**profile, **(pinned_execution(submission) or {})}
    if profile.get('runner', 'github') not in RUNNERS:
        raise ValueError('Unknown profile runner')
    return profile


def runner(submission):
    return selected_profile(submission).get('runner', 'github')


def matrix_entry(number, login, route, submission):
    entry = {'issue_number': number, 'login': login, 'route': route}
    if route == 'issue' and runner(submission) == 'github-split':
        entry['split'] = True
    if route == 'issue' and runner(submission) == 'github-chain':
        entry['chain'] = True
    return entry


def resolve_request(request):
    submission = validate_submission(request['direct_submission'])
    profile = selected_profile(submission)
    if request != make_request(submission):
        raise ValueError('Direct request fields must match the trusted problem profile')
    actual = hashlib.sha256((ROOT / profile['challenge_file']).read_bytes()).hexdigest()
    if actual != profile['challenge_sha256']:
        raise ValueError('Trusted statement bytes changed')
    return profile, profile['theorem_names']


def make_request(submission):
    submission = validate_submission(submission)
    profile = selected_profile(submission)
    request = {'direct_submission': submission, 'repo_url': submission['repo_url'], 'commit': submission['commit'],
            'challenge_file': profile['challenge_file'], 'theorem_names': ','.join(profile['theorem_names']), 'lean_toolchain': profile['lean_toolchain']}
    if 'source_subdir' in submission:
        request['source_subdir'] = submission['source_subdir']
    return request


def challenge_source(submission):
    submission = validate_submission(submission)
    request = make_request(submission)
    profile, _ = resolve_request(request)
    base = (ROOT / profile['challenge_file']).read_text()
    if submission.get('entrypoint') == 'dft233':
        return base
    if submission['problem'] == 'grh-measure':
        # The measuring run has no bound to substitute: its challenge file already states the theorem it checks
        # (LFunction_eq_zero_re), as the GRH repository's own Challenge.lean does.
        return base
    if submission['problem'] == SSSP:
        args = ' '.join(f'(({e.numerator} : ℚ) / {e.denominator})' for e in parse_sssp(submission['bound']))
        target = f'theorem Race.bound : BigOSpeedrun.DirectedSSSP.Bound {args} := by\n  sorry\n'
        return base + '\n-- Big O Speedrun exact-bound target; generated from validated integers.\n' + target
    rate = dft_rate(submission)
    if rate is not None:
        # The statement of the maintainer check of verifier#237 (challenges/dft/Quant237.lean on the branch
        # measure/dft-quant-237), byte for byte after its comment line, with C = p/q.
        p, q = rate.as_integer_ratio()
        target = f'''open OAI.PowerSaving Filter Asymptotics

theorem Race.bound :
    ∃ order solve W, DFTProgram order solve W ∧
      (fun n : ℕ => (W n : ℝ)) =O[atTop]
        (fun n : ℕ => (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) *
          Real.exp ((({p} : ℝ) / {q}) * Real.sqrt (Real.log (Real.log (n : ℝ))))) := by
  sorry
'''
        return base + '\n-- Big O Speedrun exact-bound target; generated from validated integers.\n' + target
    k = dft_k(submission)
    if k is not None:
        # The rate target's shape, with (log log n)^K for its exp term; the ENDPOINT form quantifies e after the program.
        (p, q), endpoint = k[0].as_integer_ratio(), k[1]
        if endpoint:
            claim = f'''      ∀ e : ℝ, 0 < e →
        (fun n : ℕ => (W n : ℝ)) =O[atTop]
          (fun n : ℕ => (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) *
            Real.log (Real.log (n : ℝ)) ^ (({p} : ℝ) / {q} + e))'''
        else:
            claim = f'''      (fun n : ℕ => (W n : ℝ)) =O[atTop]
        (fun n : ℕ => (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) *
          Real.log (Real.log (n : ℝ)) ^ (({p} : ℝ) / {q}))'''
        target = f'''open OAI.PowerSaving Filter Asymptotics

theorem Race.bound :
    ∃ order solve W, DFTProgram order solve W ∧
{claim} := by
  sorry
'''
        return base + '\n-- Big O Speedrun exact-bound target; generated from validated integers.\n' + target
    if submission['problem'] == CT:
        p, a = ct_bound(submission['bound'])
        n, d = a.as_integer_ratio()
        target = f'theorem Race.bound : BigOSpeedrun.ContingencyTables.Bound {p} (({n} : ℚ) / {d}) := by\n  sorry\n'
        return base + '\n-- Big O Speedrun exact-bound target; generated from validated integers.\n' + target
    n, d = Fraction(submission['bound']).as_integer_ratio()
    if submission['problem'] == 'dft':
        target = f'''open OAI.PowerSaving Filter Asymptotics

theorem Race.bound : ∃ order solve W, DFTProgram order solve W ∧
    (fun n : ℕ => (W n : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) * (Real.log (n : ℝ)) ^ (1 - ({n} : ℝ) / {d})) := by
  sorry
'''
    elif submission['problem'] == 'average-sensitivity':
        target = f'theorem Race.bound : BigOSpeedrun.AverageSensitivity.Bound (({n} : ℚ) / {d}) := by\n  sorry\n'
    elif submission['problem'] == 'catalan':
        target = f'theorem Race.bound : BigOSpeedrun.Catalan.Bound (({n} : ℚ) / {d}) := by\n  sorry\n'
    elif submission['problem'] == 'subset-sum':
        target = f'theorem Race.bound : BigOSpeedrun.SubsetSum.SolvedInTime (({n} : Rat) / {d}) := by\n  sorry\n'
    elif submission['problem'] in WHOLE:
        if d != 1:
            raise ValueError(f"bound must be a whole number of {WHOLE[submission['problem']]} for {submission['problem']}")
        target = f"theorem Race.bound : {WHOLE_TARGET[submission['problem']]} {n} := by\n  sorry\n"
    elif submission['problem'] == 'heilbronn-triangle':
        target = f'theorem Race.bound : BigOSpeedrun.HeilbronnTriangle.Bound (({n} : ℚ) / {d}) := by\n  sorry\n'
    elif submission['problem'] == 'matroid-prophet':
        target = f'theorem Race.bound : OAI.MatroidProphet.Bound (({n} : ℚ) / {d}) := by\n  sorry\n'
    elif submission['problem'] == 'van-der-waerden':
        target = f'theorem Race.bound : BigOSpeedrun.VanDerWaerden.Bound (({n} : ℚ) / {d}) := by\n  sorry\n'
    elif submission['problem'] == 'critical-line-zeros':
        target = f'theorem Race.bound : BigOSpeedrun.CriticalLineZeros.Bound (({n} : ℚ) / {d}) := by\n  sorry\n'
    elif submission['problem'] == 'union-closed':
        # union_closed.variants.yu of formal-conjectures 836bc681 (FormalConjectures/Wikipedia/UnionClosed.lean lines
        # 74-79), with 0.38234 replaced by c = n/d and IsUnionClosed in our namespace; the challenge file gives the
        # variables {n} [DecidableEq n] {A} and `open Finset` of that file.
        target = f'''theorem Race.bound
    [Nonempty n]
    (h_ne_singleton_empty : A ≠ {{∅}})
    (h_union_closed : BigOSpeedrun.UnionClosed.IsUnionClosed A) :
    ∃ i : n, (({n} : ℚ) / {d}) * #A ≤ #{{x ∈ A | i ∈ x}} := by
  sorry
'''
    elif submission['problem'] == '3sat':
        target = f'theorem Race.bound : BigOSpeedrun.ThreeSat.SolvedInTime (({n} : ℚ) / {d}) := by\n  sorry\n'
    else:
        problem = 'ThreeSum' if submission['problem'] == '3sum' else 'APSP'
        target = f'theorem Race.bound : EndStatement.{problem}.SolvedInTime (({n} : Rat) / {d}) := by\n  sorry\n'
    return base + '\n-- Big O Speedrun exact-bound target; generated from validated integers.\n' + target


SCAN_BUDGET = None


class ScanLimit(RuntimeError):
    pass


def scan_check(path=''):
    if SCAN_BUDGET is None or path.startswith(('git/commits', 'git/refs')):
        return
    if SCAN_BUDGET['calls'] >= 400 or time.monotonic() >= SCAN_BUDGET['deadline']:
        raise ScanLimit('Selection API/time budget exhausted; saved cursor will resume')
    SCAN_BUDGET['calls'] += 1


def scan_timeout():
    return 15 if SCAN_BUDGET is not None else 60


def github_read_retry(req, open_request, read_response, path):
    """Retry GET transport failures only; never replay a possibly committed write."""
    for attempt in range(3):
        scan_check(path)
        try:
            with open_request(req, timeout=scan_timeout()) as response:
                return read_response(response)
        except urllib.error.HTTPError as exc:
            retryable = 500 <= exc.code < 600
            exc.close()
            if not retryable or req.get_method() != 'GET' or attempt == 2:
                raise
        except (urllib.error.URLError, ConnectionError, TimeoutError, IncompleteRead):
            if req.get_method() != 'GET' or attempt == 2:
                raise
        time.sleep(2 ** attempt)


def api(path, data=None, method=None):
    # This constant origin is the only destination for this scoped token.
    req = urllib.request.Request('https://api.github.com/repos/' + REPOSITORY + '/' + path,
          data=None if data is None else json.dumps(data).encode(), method=method,
          headers={'Authorization': 'Bearer ' + os.environ['GH_TOKEN'], 'Accept': 'application/vnd.github+json',
                   'X-GitHub-Api-Version': '2022-11-28', 'Content-Type': 'application/json'})
    return github_read_retry(req, urllib.request.urlopen, json.load, path)


def pages(path):
    page = 1
    while True:
        batch = api(path + ('&' if '?' in path else '?') + f'per_page=100&page={page}')
        yield from batch
        if len(batch) < 100:
            return
        page += 1


def marker_for(number, digest, raw_digest):
    return MARKER + str(number) + ' ' + digest + ' ' + raw_digest + ' -->'


def is_bot(comment):
    return comment.get('user', {}).get('login') == 'github-actions[bot]' and comment.get('user', {}).get('type') == 'Bot'


RECEIPT_LINK = re.compile(r'\]\((https://github\.com/[^)\s]+/actions/runs/[0-9]+/artifacts/[0-9]+)\)')


def comment_once(number, body, call=None, key=None):
    """Post a result comment unless a bot comment already links the same receipt artifact
    (or, with a key, already contains that key), and keep only the oldest copy after a race.
    GitHub can start two publisher watchers for one verify run (a run that goes queued and
    back to in_progress sends a second event); both see the same checkpoint (2026-10-20)."""
    call = call or api
    links = [key] if key else RECEIPT_LINK.findall(body)
    if links:
        for page in range(1, 11):
            comments = call(f'issues/{number}/comments?per_page=100&page={page}')
            if not isinstance(comments, list):
                raise ValueError('Unexpected comment list')
            if any(isinstance(c, dict) and is_bot(c) and links[0] in (c.get('body') or '') for c in comments):
                return False
            if len(comments) < 100:
                break
        else:
            raise ValueError('Comment lookup exceeds bounded scan; review required')
    posted = call(f'issues/{number}/comments', {'body': body})
    if links and isinstance(posted, dict) and posted.get('id'):
        try:
            drop_newer_copy(number, links[0], posted['id'], call)
        except Exception as error:  # Best effort: the comment is posted; a failed cleanup leaves two copies.
            print('Duplicate comment cleanup failed: ' + type(error).__name__, flush=True)
    return True


def drop_newer_copy(number, key, posted_id, call):
    """Two publisher watchers can both pass the check above before either posts (test issue #48,
    2026-10-23: the Lean checkpoint comment twice, one second apart). The oldest bot comment with
    the key stays; a watcher whose own copy is newer deletes it."""
    same = []
    for page in range(1, 11):
        comments = call(f'issues/{number}/comments?per_page=100&page={page}')
        same += [c for c in comments if isinstance(c, dict) and is_bot(c) and key in (c.get('body') or '')]
        if len(comments) < 100:
            break
    ids = sorted(c['id'] for c in same if isinstance(c.get('id'), int))
    if len(ids) > 1 and posted_id in ids and posted_id != ids[0]:
        try:
            call(f'issues/comments/{int(posted_id)}', method='DELETE')
        except ValueError:
            pass  # 204 No Content: the delete succeeded; there is no JSON body to read.


def issue_input(issue, smoke=False):
    if 'pull_request' in issue or issue.get('state') != 'open' or not issue.get('title', '').startswith(TITLE):
        return None
    return parse_body(issue.get('body'), smoke=smoke)


def issue_request(issue, submission):
    login = issue['user']['login']
    if not re.fullmatch(r'[A-Za-z0-9][A-Za-z0-9-]{0,38}(?:\[bot\])?', login):
        raise ValueError('Invalid authenticated issue login')
    return {'inputs': make_request(submission), 'submission': submission,
            'submission_sha256': submission_hash(submission), 'issue_body_sha256': body_hash(issue['body']),
            'issue_submitter_login': login, 'issue_number': issue['number'],
            'issue_url': f"https://github.com/{REPOSITORY}/issues/{issue['number']}",
            'issue_created_at': issue['created_at'], 'issue_updated_at': issue['updated_at'],
            'source_published_at': None, 'test_only': False}


@lru_cache(maxsize=3)
def site_snapshot(problem):
    import base64
    def read(path):
        req = urllib.request.Request('https://api.github.com/repos/bigospeedrun/site/' + path,
                                     headers={'Accept': 'application/vnd.github+json',
                                              'Authorization': 'Bearer ' + os.environ['GH_TOKEN']})
        return github_read_retry(req, urllib.request.urlopen, json.load, path)
    sha = read('commits/main')['sha']
    if not re.fullmatch('[0-9a-f]{40}', sha):
        raise ValueError('Invalid site commit')
    slug = 'exact-dft' if problem == 'dft' else problem
    obj = read(f'contents/data/{slug}.json?ref={sha}')
    raw = base64.b64decode(obj['content'], validate=False)
    return sha, raw


def open_rank(problem):
    """Second key of an open endpoint: below an attained score where a larger bound is better (max wins), above it
    on the exponent boards (min wins), so an attained tie always leads."""
    return -1 if problem in HIGHER else 1


def site_files(paths):
    """(site main commit, {path: bytes or None}) read at one resolved commit; None for a missing file."""
    import base64
    def read(path):
        req = urllib.request.Request('https://api.github.com/repos/bigospeedrun/site/' + path,
                                     headers={'Accept': 'application/vnd.github+json',
                                              'Authorization': 'Bearer ' + os.environ['GH_TOKEN']})
        return github_read_retry(req, urllib.request.urlopen, json.load, path)
    sha = read('commits/main')['sha']
    if not re.fullmatch('[0-9a-f]{40}', sha):
        raise ValueError('Invalid site commit')
    found = {}
    for path in paths:
        try:
            obj = read(f'contents/{path}?ref={sha}')
            if not obj.get('content'):
                # The contents API leaves out the content of a file over 1 MB; its Git blob has it.
                obj = read(f"git/blobs/{obj['sha']}")
            found[path] = base64.b64decode(obj['content'], validate=False)
        except urllib.error.HTTPError as error:
            if error.code != 404:
                raise
            found[path] = None
    return sha, found


def exact_value(text, digits=40):
    """An exact rational or decimal claim value, with at most `digits` digits per integer (bound_digits); else None."""
    if not isinstance(text, str) or not re.fullmatch(rf'(?:0|[1-9][0-9]{{0,{digits - 1}}})(?:/[1-9][0-9]{{0,{digits - 1}}}|\.[0-9]{{1,{digits}}})?', text):
        return None
    return Fraction(text)


def range_end(problem):
    """The weakest bound of a problem's profile range: the gate while its board has no Lean Verified row (Nil ruling
    2026-11-02, issue #94: the best Lean Verified bound is listed even when it is worse than the classic bound, as a
    stepping stone). The profile maximum, or 0 where a higher saving is better (HIGHER)."""
    if problem in HIGHER:
        return Fraction(0)
    return Fraction(json.loads((ROOT / 'profiles/direct.json').read_text())[problem]['maximum'])


def ct_claim(text):
    """(p, A) of a contingency-tables claim value, or None: a direct claim's value is its bound text (ct_bound)."""
    try:
        return ct_bound(text)
    except ValueError:
        return None


def other_record(problem, issue_url):
    """The gate of an Other bounds row: its best Lean Verified claim (hand-listed, prove2.me or a direct
    submission), else the end of the profile range. A lower bound is better on these rows, a higher one on the
    HIGHER rows (the Heilbronn saving)."""
    rows, direct, prove2me = 'src/lib/other-bounds.json', 'data/direct-other.json', 'data/prove2me.json'
    sha, files = site_files([rows, direct, prove2me])
    family = next(f for f in json.loads(files[rows])['families'] if f['slug'] == problem)
    if family['direction'] != ('higher' if problem in HIGHER else 'lower'):
        raise ValueError('Other bounds direction mismatch')
    claims = list(family['claims'])
    for extra in [direct, prove2me]:
        if files[extra] is not None:
            claims += json.loads(files[extra]).get('boards', {}).get('other-' + problem, {}).get('claims', [])
    # A contingency-tables claim is a key (p, A) (ct_claim); a hand-listed claim in LaTeX (80{,}000d^{17}) stays unread,
    # as every claim that exact_value cannot read.
    value = ct_claim if problem == CT else lambda text: exact_value(text, bound_digits(problem))
    verified = [(value(c.get('value')), c.get('handle')) for c in claims
                if c.get('evidence') == 'lean-verified' and c.get('url') != issue_url]
    verified = [(v, h) for v, h in verified if v is not None]
    if verified:
        best = (max if problem in HIGHER else min)(v for v, _ in verified)
        leaders, any_lean = sorted(str(h) for v, h in verified if v == best), True
    else:
        # No Lean Verified claim: every bound in the profile's range runs (Nil ruling 2026-11-02).
        best = (CT_DEGREE, range_end(problem)) if problem == CT else range_end(problem)
        leaders, any_lean = ['profile-range'], False
    # The record of a contingency-tables board names the exponent of its best claim ('degree') next to A ('score').
    extra = {'degree': str(best[0])} if problem == CT else {}
    best = best[1] if problem == CT else best
    raw = b''.join(files[p] or b'' for p in [rows, direct, prove2me])
    return {'schema_version': 1, 'score': str(best), **extra, 'score_relation': 'attained', 'leader_ids': leaders,
            'any_lean_verified_at_bound': any_lean, 'problem_id': MODEL_IDS[problem], 'site_commit': sha,
            'data_sha256': hashlib.sha256(raw).hexdigest(),
            'checked_at': datetime.now(timezone.utc).isoformat().replace('+00:00', 'Z')}


def current_record(problem, issue_url):
    """Read the board from a resolved immutable site commit, never the issue repo.

    The gate is the best Lean Verified row of the board (Nil ruling 2026-10-20): a Claimed
    or Human Verified row never blocks a proof run. With no Lean Verified row, every bound in the
    profile range runs (Nil ruling 2026-11-02, issue #94), also a first proof above the classical
    baseline of Subset Sum (1/2). The statement attains 1/2 itself (Lead, 2026-11-02, issue #101), so a
    proof of exactly 1/2 runs too and ties the baseline."""
    if problem in OTHER:
        return other_record(problem, issue_url)
    if problem == SSSP:
        return sssp_record(issue_url)
    sha, raw = site_snapshot(problem)
    data = json.loads(raw)
    if data['problem_id'] != MODEL_IDS[problem]:
        raise ValueError('Current record model mismatch')
    def lean_verified(row):
        metadata = data['record_metadata'].get(row['id'], {})
        rerun = row.get('rerun_status') or {}
        return metadata.get('site_tier') == 'verified' and rerun.get('state') == 'passed' and bool(rerun.get('receipt_path'))
    records = [r for r in data['records'] if r.get('submission_url') != issue_url
               and r['id'] != 'classical-baseline'
               and not data['record_metadata'].get(r['id'], {}).get('reproduction_of')
               and lean_verified(r)]
    if not records:
        return {'schema_version': 1, 'score': str(range_end(problem)), 'score_relation': 'attained',
                'leader_ids': ['profile-range'], 'any_lean_verified_at_bound': False,
                'problem_id': data['problem_id'], 'site_commit': sha,
                'data_sha256': hashlib.sha256(raw).hexdigest(),
                'checked_at': datetime.now(timezone.utc).isoformat().replace('+00:00', 'Z')}
    # Mirrors the site comparison (site data/direct_import.py open_rank): exact score
    # first, and an open endpoint is weaker than an attained value at the same score. On dft a rate row (RATE) is
    # better than an open 1/2 with no C, and a smaller C rounded up to 4 decimals is better; a k row (KPOW) is better
    # than both, a smaller exact K is better, and at an equal K attained before endpoint (dft_key).
    key = lambda r: (Fraction(r['score']), open_rank(problem) if r.get('score_relation') == 'strict-upper-bound' else 0,
                     dft_key(r) if problem == 'dft' else (0, 0))
    best = (max if problem in HIGHER else min)(records, key=key)
    leaders = [r for r in records if key(r) == key(best)]
    # The record gives the third key of the leaders (the rounded C, or the exact K and its relation), as the site's
    # current_record_gate.
    extra = dft_key_fields(key(best)[2]) if problem == 'dft' else {}
    return {'schema_version': 1, 'score': str(Fraction(best['score'])), **extra,
            'score_relation': best.get('score_relation', 'attained'),
            'leader_ids': sorted(r['id'] for r in leaders),
            'any_lean_verified_at_bound': any(lean_verified(r) for r in leaders),
            'problem_id': data['problem_id'], 'site_commit': sha,
            'data_sha256': hashlib.sha256(raw).hexdigest(),
            'checked_at': datetime.now(timezone.utc).isoformat().replace('+00:00', 'Z')}


def sssp_record(issue_url):
    """The directed-sssp gate set: its Lean Verified point rows "D ; T" and their proven function lines (a chart line
    of a Lean Verified row, up to its cap). Only Vals AI's line Tchd is one (Lead, 2026-11-03, verifier #134: below n
    log^3/4 n a new row must beat it at its density). Claimed rows, the paper function rows and the classical bound
    never gate (Nil rulings 2026-10-20 and 2026-11-02). sssp_qualifies compares a candidate at its own D."""
    sha, raw = site_snapshot(SSSP)
    data = json.loads(raw)
    if data['problem_id'] != MODEL_IDS[SSSP]:
        raise ValueError('Current record model mismatch')
    def lean_verified(row):
        metadata = data['record_metadata'].get(row['id'], {})
        rerun = row.get('rerun_status') or {}
        return metadata.get('site_tier') == 'verified' and rerun.get('state') == 'passed' and bool(rerun.get('receipt_path'))
    rows = [r for r in data['records'] if r.get('submission_url') != issue_url and r['id'] != 'classical-baseline'
            and not data['record_metadata'].get(r['id'], {}).get('reproduction_of') and lean_verified(r)]
    points = sorted((r['id'], r['score']) for r in rows if ' ; ' in r['score'])
    for _, score in points:
        parse_sssp(score)
    ids = {r['id'] for r in rows}
    lines = sorted((l['id'], l['row'], l['function'], l['up_to']) for l in data.get('chart', {}).get('lines', []) if l['row'] in ids)
    for _, _, function, up_to in lines:
        sssp_function(function), sssp_density(up_to)
    return {'schema_version': 1, 'problem_id': data['problem_id'],
            'lean_verified': [{'id': i, 'score': score} for i, score in points],
            'lean_lines': [{'id': i, 'row': row, 'function': f, 'up_to': u} for i, row, f, u in lines],
            'site_commit': sha, 'data_sha256': hashlib.sha256(raw).hexdigest(),
            'checked_at': datetime.now(timezone.utc).isoformat().replace('+00:00', 'Z')}


def sssp_qualifies(candidate, record):
    """A candidate (a, b, a', b', c') runs when its T is below the gate at its D. A tie starts no run: every gate
    value is Lean Verified. With no gate value at D, every bound of the form runs."""
    points = [parse_sssp(p['score']) for p in record['lean_verified']]
    lines = [(sssp_function(l['function']), sssp_density(l['up_to'])) for l in record['lean_lines']]
    current = sssp_best(candidate[:2], points, lines)
    return current is None or candidate[2:] < current


def qualifies_for_run(submission, record):
    if submission['problem'] == SSSP:
        return sssp_qualifies(parse_sssp(submission['bound']), record)
    if submission['problem'] == CT:
        # Lexicographic (p, A): a smaller exponent first, then a smaller constant (ct_bound). A record without its
        # exponent (other_record always writes 'degree') cannot be compared: an error, never a run.
        if not re.fullmatch(r'0|[1-9][0-9]?', str(record.get('degree'))):
            raise ValueError('Current record has no exponent')
        candidate, current = ct_bound(submission['bound']), (int(record['degree']), Fraction(record['score']))
        if candidate == current:
            return record.get('any_lean_verified_at_bound') is False
        return candidate < current
    rate, k = dft_rate(submission), dft_k(submission)
    if rate is not None:
        candidate = (RATE_SCORE, open_rank('dft'), (1, -rate_rounded(rate)))
    elif k is not None:
        candidate = (RATE_SCORE, open_rank('dft'), (2, -k[0], 0 if k[1] else 1))
    else:
        candidate = (Fraction(submission['bound']), 0, (0, 0))
    current = (Fraction(record['score']), open_rank(submission['problem']) if record['score_relation'] == 'strict-upper-bound' else 0,
               dft_key(record) if submission['problem'] == 'dft' else (0, 0))
    if candidate == current:
        # A tie with a Lean Verified leader starts no run; a tie with the baseline (no Lean
        # Verified row yet) does. Missing evidence metadata cannot authorize a costly run.
        # Never relabel another author's record.
        return record.get('any_lean_verified_at_bound') is False
    return candidate > current if submission['problem'] in HIGHER else candidate < current


# The race page of each problem on bigospeedrun.com (Lead, 2026-10-25, BOS Growth: GitHub visitors rarely reach the
# site). A final result names it in one line; the site routes are /<slug> for Big O boards, /other/<slug> otherwise.
BOARDS = {'dft': ('Exact discrete Fourier transform', 'exact-dft'), '3sum': ('3SUM', '3sum'),
          'apsp': ('All-pairs shortest paths', 'apsp'), 'average-sensitivity': ('Average sensitivity', 'other/average-sensitivity'),
          'catalan': ("Catalan's constant", 'other/catalan'), 'subset-sum': ('Subset Sum', 'subset-sum'),
          'snaky': ('Snaky', 'other/snaky'), 'heilbronn-triangle': ('Heilbronn triangle', 'other/heilbronn-triangle'),
          'directed-sssp': ('Directed shortest paths', 'directed-sssp'), 'prime-gaps': ('Bounded prime gaps', 'other/prime-gaps'),
          '3sat': ('3-SAT', '3sat'), 'unit-distance-grid': ('Unit-distance final grid', 'other/unit-distance-grid'),
          'matroid-prophet': ('One-sample matroid prophet inequality', 'other/matroid-prophet'),
          'van-der-waerden': ('Van der Waerden numbers', 'other/van-der-waerden'),
          'critical-line-zeros': ('Zeta zeros on the critical line', 'other/critical-line-zeros'),
          'contingency-tables': ('Contingency-table sampling', 'other/contingency-tables'),
          'union-closed': ("Frankl's union-closed sets conjecture", 'other/union-closed')}


def board_line(problem):
    """One neutral line that links the race page of a problem, the same for every outcome (Lead, 2026-10-25: a
    listing claim would be false until the next site refresh); '' for an unknown problem."""
    if problem not in BOARDS:
        return ''
    name, path = BOARDS[problem]
    return f'{name} board: https://bigospeedrun.com/{path}'


CLAIMED_TEXT = ('This submission does not qualify for a proof run. A run starts only for a bound that beats the '
                'best Lean Verified result on the board. An equal bound does not run. That bar only gets higher, so this {item} now closes. It '
                'stays listed as Claimed, unless its bound is worse than the classic bound of the board: there, only Lean '
                'Verified results are listed. To submit a better bound, open a new {item}.')


def close_claimed(number, digest, item, problem=None):
    """One claimed-only report for this submission version, then close it as not planned: it would never run
    later, and the site keeps it listed as Claimed by this report's marker (Lead, 2026-10-23, after PR #52)."""
    marker = f'<!-- bos-claimed-v1 {number} {digest} -->'
    line = board_line(problem)
    comment_once(number, marker + '\n' + CLAIMED_TEXT.format(item=item) + ('\n\n' + line if line else ''), key=marker)
    api(f'issues/{number}', {'state': 'closed', 'state_reason': 'not_planned'}, method='PATCH')


def selection_outputs(selected):
    with open(os.environ['GITHUB_OUTPUT'], 'a') as out:
        out.write('selected=' + str(bool(selected)).lower() + '\n')
        out.write('matrix=' + canonical({'include': selected}) + '\n')


def select():
    global SCAN_BUDGET
    SCAN_BUDGET = {'calls': 0, 'deadline': time.monotonic() + 240}
    try:
        select_bounded()
    except ScanLimit:
        pass  # Incremental outputs and the cursor already preserve completed work.
    finally:
        SCAN_BUDGET = None


ACK = '<!-- bos-ack-v1 '
TEST_LABEL = 'test'
ACK_LIMIT = 30  # Newest open issues and PRs acknowledged per scan.
ACK_CALLS = 120  # The pass's own API cap and time cap: the selection after it keeps the rest of the budget.
ACK_SECONDS = 60


class AckLimit(RuntimeError):
    pass


def acknowledge():
    """Reply once to each open submission issue (per body version) and each open PR that is no draft (per head) that
    has no bot reply for that version yet. It runs before the queue lease, so a submission gets an
    answer at the next scan even while another proof run holds the queue (issue #35, 2026-10-21: a
    form error left the issue without any reply for 10 h)."""
    import pr_submissions as pr
    budget = {'calls': 0, 'deadline': time.monotonic() + ACK_SECONDS}

    def call(path, data=None, method=None):
        if budget['calls'] >= ACK_CALLS or time.monotonic() >= budget['deadline']:
            raise AckLimit('acknowledgement budget used')
        budget['calls'] += 1
        return api(path, data, method)

    def bot_comments(number):
        """Bot comments of an item, oldest first, from at most 10 pages; None when the thread is longer."""
        found = []
        for page in range(1, 11):
            batch = call(f'issues/{number}/comments?per_page=100&page={page}')
            found += [c for c in batch if is_bot(c)]
            if len(batch) < 100:
                return found
        return None

    def reply(item):
        number = item['number']
        if 'pull_request' not in item and TEST_LABEL in [label.get('name') for label in item.get('labels') or [] if isinstance(label, dict)]:
            return  # A maintainer test issue (a label needs triage rights): the silent smoke posts nothing.
        if 'pull_request' in item:
            budget['calls'] += 1
            pull = pr.api(f'pulls/{number}')
            if pr.is_draft(pull):
                return
            version, known = pull['head']['sha'], [pull['head']['sha']]
        elif item.get('title', '').startswith(TITLE):
            version = body_hash(item.get('body') or '')
            try:
                submission = issue_input(item)
            except ValueError as error:
                submission, known = error, []
            else:
                if submission is None:
                    return
                known = [submission_hash(submission)]
        else:
            return
        marker = ACK + str(number) + ' ' + version + ' -->'
        replies = bot_comments(number)
        # A thread longer than 10 pages: do not post (a reply could be on a later page).
        # A version that already has its acknowledgement, or a result or claimed reply, needs none.
        if replies is None or any(k in (c.get('body') or '') for c in replies for k in [marker, *known]):
            return
        if 'pull_request' in item:
            budget['calls'] += 3
            text = ('Received. This proof PR waits for the verifier queue: one proof run runs at a time, and the '
                    'queue is checked every 30 minutes. The result is posted here.' if pr.proof_candidate(pull) else
                    'Received. This PR changes no submissions/ folder, so it starts no proof run. A maintainer '
                    'reviews it and answers here.')
        elif isinstance(submission, dict) and submission['problem'] in CLOSED:
            text = ('Received, but proof submissions for this problem are not open yet. The maintainers will '
                    'announce when they are; this issue is checked again then.')
        elif isinstance(submission, ValueError):
            text = ('Received, but this submission cannot start a proof run: ' + str(submission) + '. Edit this '
                    'issue to fix the form; the edit starts a new check.')
        else:
            text = ('Received. The verifier checks submissions every 30 minutes and runs one proof at a time, '
                    'so this run can wait for the current one. The result is posted here.')
        posted = call(f'issues/{number}/comments', {'body': marker + '\n' + text})
        # Two runs can overlap (an issue event and the schedule). Keep only the oldest reply with this
        # marker: delete ours when an older one exists.
        replies = bot_comments(number) or []
        same = sorted((c for c in replies if (c.get('body') or '').startswith(marker)), key=lambda c: c['id'])
        if len(same) > 1 and posted.get('id') != same[0]['id'] and any(c['id'] == posted.get('id') for c in same):
            try:
                call(f'issues/comments/{int(posted["id"])}', method='DELETE')
            except ValueError:
                pass  # 204 No Content: the delete succeeded; there is no JSON body to read.

    for item in call(f'issues?state=open&sort=created&direction=desc&per_page={ACK_LIMIT}'):
        try:
            reply(item)
        except (AckLimit, ScanLimit):
            raise
        except Exception as error:
            # One failed item (a 403 on a PR comment, 2026-10-21 18:47Z) must not stop the replies to the others.
            print(f"Acknowledgement of #{int(item.get('number') or 0)} failed: {type(error).__name__}", flush=True)


RELEASE_CALLS = 40
RELEASE_ENTRIES = 20
REVIEW_LABEL = 'verification-needs-review'  # pr_submissions.add_review_label sets it on a hold


def remove_review_label(number, call):
    """A released hold no longer waits for review (Lead, 2026-10-24): remove its label. Already gone is fine."""
    try:
        call(f'issues/{number}/labels/{REVIEW_LABEL}', method='DELETE')
    except urllib.error.HTTPError as error:
        if error.code != 404:
            raise


def release():
    """Act on the lead's approvals of derivation holds: an entry in the site's data/review-decisions.json
    under derivations ({id, submission_sha256, decision: approved}) merges a held PR at its held head,
    or closes a held issue as completed. Only the bot's hold ping binds that digest to the held version
    (PR head or issue body), and the ping is posted only after the proof checks passed; an approval
    without a matching ping, or for a changed head or body, does nothing. The site lists the result at
    its next refresh (Lead, 2026-10-23: one entry releases the merge and the listing)."""
    import pr_submissions as pr
    budget = {'calls': 0, 'deadline': time.monotonic() + 30}

    def call(path, data=None, method=None):
        if budget['calls'] >= RELEASE_CALLS or time.monotonic() >= budget['deadline']:
            raise AckLimit('release budget used')
        budget['calls'] += 1
        return api(path, data, method)

    decisions = json.loads(pr.site_file('data/review-decisions.json'))
    approved = [d for d in decisions.get('derivations', []) if isinstance(d, dict) and d.get('decision') == 'approved']
    for entry in approved[-RELEASE_ENTRIES:]:
        match = re.fullmatch(r'direct-(issue|pr)-([1-9][0-9]{0,8})', str(entry.get('id')))
        digest = str(entry.get('submission_sha256'))
        if not match or not re.fullmatch('[0-9a-f]{64}', digest):
            continue
        number = int(match[2])
        try:
            item = call(f'issues/{number}')
            if ('pull_request' in item) != (match[1] == 'pr'):
                continue
            if item.get('state') != 'open':
                # A released item that still has the review label (a failed removal, or #56 before 2026-10-24).
                done = (item.get('pull_request') or {}).get('merged_at') if match[1] == 'pr' else item.get('state_reason') == 'completed'
                if done and REVIEW_LABEL in [label.get('name') for label in item.get('labels') or []]:
                    remove_review_label(number, call)
                continue
            prefix = f'{pr.HOLD_MARKER}{number} {digest} '
            # Every held version of this digest (an issue body edit that keeps the submission posts a second ping).
            versions = set()
            for page in range(1, 4):
                batch = call(f'issues/{number}/comments?per_page=100&page={page}')
                for c in batch:
                    found = re.match(r'([0-9a-f]{40}|[0-9a-f]{64}) -->', (c.get('body') or '')[len(prefix):]) if is_bot(c) and (c.get('body') or '').startswith(prefix) else None
                    if found:
                        versions.add(found[1])
                if len(batch) < 100:
                    break
            if not versions:
                continue
            if match[1] == 'pr':
                version = call(f'pulls/{number}')['head']['sha']
                if version not in versions:
                    continue
                # GitHub compares the head atomically; a moved head declines the merge.
                call(f'pulls/{number}/merge', {'sha': version, 'merge_method': 'squash'}, 'PUT')
                remove_review_label(number, call)
            else:
                if body_hash(item.get('body') or '') not in versions:
                    continue
                marker = f'<!-- bos-derivation-release-v1 {number} {digest} -->'
                try:
                    line = board_line(parse_body(item.get('body') or '')['problem'])
                except ValueError:
                    line = ''
                comment_once(number, marker + '\nA maintainer reviewed the credit and released this result. This issue now closes.'
                             + ('\n\n' + line if line else ''), call, key=marker)
                call(f'issues/{number}', {'state': 'closed', 'state_reason': 'completed'}, 'PATCH')
                remove_review_label(number, call)
        except AckLimit:
            raise
        except Exception as error:
            print(f'Release of #{number} failed: {type(error).__name__}', flush=True)


def select_bounded():
    """One trusted batch; resumable 40-candidate/4-minute scan, ten accounts."""
    import queue_lease
    import pr_submissions as pr
    selected, authors = [], set()
    selection_outputs(selected)
    try:
        acknowledge()
    except Exception as error:  # A non-critical pass: any error stops only the pass, never the selection.
        print('Acknowledgement pass stopped: ' + type(error).__name__, flush=True)
    try:
        release()
    except Exception as error:  # A non-critical pass, like the acknowledgement pass.
        print('Release pass stopped: ' + type(error).__name__, flush=True)
    import smoke
    lease = queue_lease.acquire(queue_lease.SMOKE_REF) if smoke.requested() else queue_lease.acquire()
    if lease is None:
        return
    import smoke
    if smoke.dispatch(lease):
        return
    Path('requests').mkdir(exist_ok=True)
    import derivation
    reader = derivation.Reader()  # One derivation call budget and cache for the whole scan.
    deadline = time.monotonic() + 240
    scanned = 0
    while scanned < 40 and len(selected) < 9 and time.monotonic() < deadline:
        page, offset = lease.state['page'], lease.state['offset']
        batch = api(f'issues?state=open&sort=created&direction=asc&per_page=50&page={page}')
        if offset >= len(batch):
            lease.state.update(page=1, offset=0)
            lease.save()
            break
        for index in range(offset, len(batch)):
            if scanned >= 40 or len(selected) >= 9 or time.monotonic() >= deadline:
                return
            issue = batch[index]
            # Persist after each bounded candidate, including invalid submissions.
            lease.state.update(page=page if index+1 < 50 else page+1, offset=(index+1) % 50)
            scanned += 1
            try:
                login = issue['user']['login'].lower()
                if login in authors:
                    continue
                # A maintainer test issue (a label needs triage rights) runs only by dispatch (smoke.py).
                if 'pull_request' not in issue and TEST_LABEL in [label.get('name') for label in issue.get('labels') or [] if isinstance(label, dict)]:
                    continue
                # One bounded comments page; do not walk attacker-sized threads.
                comments = api(f"issues/{issue['number']}/comments?per_page=100&page=1")
                if 'pull_request' in issue:
                    request = pr.select_candidate(issue, lease, reader, comments)
                    if request is None:
                        continue
                    route = 'pull_request'
                else:
                    try:
                        submission = issue_input(issue)
                    except ValueError:
                        continue
                    if submission is None or submission['problem'] in CLOSED:
                        continue
                    request = issue_request(issue, submission)
                    digest = request['submission_sha256']
                    if lease.admitted(queue_lease.admission_key(request)):
                        continue
                    record = current_record(submission['problem'], request['issue_url'])
                    qualifies = qualifies_for_run(submission, record)
                    if qualifies or not derivation.reported(issue['number'], digest, comments):
                        report = derivation.safe_report(reader, submission['problem'], login, f"direct-issue-{issue['number']}",
                                                        lambda: derivation.issue_files(reader, submission), defer=qualifies)
                        # A Claimed-only issue is re-checked at each scan: retry a report that ran out of budget.
                        if qualifies or report.get('reason') != 'API budget used':
                            derivation.safe_post(issue['number'], digest, report, 'issue', comments)
                        request['derivation'] = report
                    if not qualifies:
                        marker = f"<!-- bos-claimed-v1 {issue['number']} {digest} -->"
                        # The report and the close; also the close alone when an earlier close failed after
                        # its report (the issue is open here, so it is still not closed).
                        if not any(is_bot(c) and c.get('body', '').startswith(marker) for c in comments):
                            close_claimed(issue['number'], digest, 'issue', submission['problem'])
                        else:
                            api(f"issues/{issue['number']}", {'state': 'closed', 'state_reason': 'not_planned'}, method='PATCH')
                        continue
                    request['record_gate'] = record
                    route = 'issue'
                lease.reserve(queue_lease.admission_key(request))
                authors.add(login)
                Path(f"requests/{issue['number']}.json").write_text(canonical(request) + '\n')
                selected.append(matrix_entry(issue['number'], login, route, request.get('submission')))
                selection_outputs(selected)
            except derivation.Defer:
                # Not reserved: the next scan starts at this candidate with a fresh read budget.
                lease.state.update(page=page, offset=index)
                return
            finally:
                lease.save()
        if len(batch) < 50:
            lease.state.update(page=1, offset=0)
            lease.save()
            break


def materialize():
    number = os.environ['ISSUE_NUMBER']
    if not re.fullmatch('[1-9][0-9]*', number):
        raise ValueError('Invalid issue number')
    selected = json.loads(Path(f'requests/{number}.json').read_text())
    if selected['issue_number'] != int(number) or (selected.get('test_only') is not False and not __import__('smoke').active(selected)):
        raise ValueError('Issue identity mismatch or test fixture')
    Path('request').mkdir(exist_ok=True)
    Path('request/request.json').write_text(canonical(selected) + '\n')


def preflight():
    import queue_lease
    # Recheck just before setup/compilation in case a runner was queued or the
    # site's current record advanced after batch selection.
    selected = json.loads(Path('request/request.json').read_text())
    smoke_test = __import__('smoke').active(selected)
    queue_lease.assert_owner(queue_lease.SMOKE_REF if smoke_test and selected.get('lease_kind') == 'smoke' else queue_lease.REF)
    current = api(f"issues/{selected['issue_number']}")
    try:
        candidate = issue_input(current, smoke=smoke_test)
    except ValueError:
        candidate = None
    if smoke_test and candidate is not None:
        candidate = __import__('smoke').issue_submission(candidate)
    proceed = candidate == selected['submission'] and body_hash(current['body']) == selected['issue_body_sha256']
    record = selected['record_gate'] if smoke_test else current_record(selected['submission']['problem'], selected['issue_url'])
    proceed = proceed and (smoke_test or qualifies_for_run(selected['submission'], record))
    # Split run: job 1's gate said claimed_only, so it uploaded no build. Only an explicit 'false' counts;
    # an empty value (job 1 failed before its gate) leaves the check to unpack, which refuses.
    if os.environ.get('BOS_SPLIT') == 'true' and os.environ.get('BOS_BUILD_PROCEED') == 'false':
        proceed = False
    selected['record_gate'] = record
    Path('artifacts').mkdir(exist_ok=True)
    Path('artifacts/selected-request.json').write_text(canonical(selected)+'\n')
    Path('request/request.json').write_text(canonical(selected) + '\n')
    with open(os.environ['GITHUB_OUTPUT'], 'a') as out:
        out.write('proceed=' + ('true' if proceed else 'false') + '\n')
    Path('artifacts').mkdir(exist_ok=True)
    Path('artifacts/gate.json').write_text(canonical({'status': 'proceed' if proceed else 'claimed_only', 'reason': 'matches_or_beats_current_record' if proceed else 'record_or_issue_changed', 'record_gate': record}) + '\n')


def verdict(receipt, selected):
    expected = make_request(selected['submission'])
    names = selected_profile(selected['submission'])['theorem_names']
    if (receipt.get('request') != expected or receipt.get('theorem_names') != names
            or receipt.get('generated_challenge_sha256') != hashlib.sha256(challenge_source(selected['submission']).encode()).hexdigest()):
        return 'not_verified', 'statement_or_request_mismatch'
    return admission(receipt, names)


def passes(receipt, selected):
    return verdict(receipt, selected)[0] == 'passed'


def envelope_model_id(problem):
    """The envelope's problem_id: the board model, or 'closed/<key>' for a closed key with no board (CLOSED, not a
    race; run 49411373007, #373: the report raised KeyError 'grh-measure'). A closed key runs only test_only, never
    imported."""
    return 'closed/' + problem if problem in CLOSED else MODEL_IDS[problem]


def envelope(receipt, selected, run_id, run_attempt, verifier_commit, receipt_url):
    if submission_hash(selected['submission']) != selected['submission_sha256']:
        raise ValueError('Request hash mismatch')
    if selected['inputs'] != make_request(selected['submission']):
        raise ValueError('Request mismatch')
    run_url = f'https://github.com/{REPOSITORY}/actions/runs/{run_id}'
    if receipt.get('run_url') != run_url or receipt.get('verifier_commit') != verifier_commit:
        raise ValueError('Receipt run provenance mismatch')
    status, reason = verdict(receipt, selected)
    profile = selected_profile(selected['submission'])
    return {'schema_version': 1, 'submission': selected['submission'],
            'test_only': selected['test_only'],
            'issue_body_sha256': selected['issue_body_sha256'],
            'issue_submitter_login': selected['issue_submitter_login'],
            'problem_id': envelope_model_id(selected['submission']['problem']), 'score_relation': 'attained',
            'model_revision': profile['upstream_commit'], 'model_sha256': profile['challenge_sha256'],
            'source_published_at': selected.get('source_published_at'),
            'checked_at': receipt.get('checked_at'), 'workflow_conclusion': None,
            'challenge': {'file': profile['challenge_file'], 'sha256': profile['challenge_sha256'],
                          'upstream_commit': profile['upstream_commit'], 'generated_sha256': receipt.get('generated_challenge_sha256')},
            'theorem_names': profile['theorem_names'], 'record_gate': selected.get('record_gate'),
            'submission_sha256': selected['submission_sha256'], 'issue_number': selected['issue_number'],
            'issue_url': selected['issue_url'], 'issue_created_at': selected['issue_created_at'],
            'issue_updated_at': selected['issue_updated_at'], 'receipt_url': receipt_url, 'run_url': run_url,
            'run_id': str(run_id), 'run_attempt': str(run_attempt), 'verifier_commit': verifier_commit,
            'status': 'fixture_only' if selected['test_only'] else status,
            'verification_status': status, 'importable': not selected['test_only'] and not derivation_hold(selected),
            'derivation': selected.get('derivation'),
            'reason': reason, 'receipt': receipt}


def derivation_hold(selected):
    """The derivation report found a constants-only change of another author's verified submission:
    a pass stays open and is not importable until a maintainer decides (scripts/derivation.py)."""
    return (selected.get('derivation') or {}).get('hold') is True


HOLD_TEXT = ('Held for maintainer review: the derivation report on this {item} found that this version changes only numeric '
             'constants of another author\'s verified submission. This {item} stays open, and the result is not listed as '
             'Lean Verified until a maintainer decides.')


# The keys of the envelope's receipt_artifact. The site requires exactly these (checked_receipt compares the dict).
RECEIPT_ARTIFACT_KEYS = ('id', 'name', 'digest', 'archive_url')


def receipt_artifact():
    """The receipt bundle of this run. The check job uploads the full one after the kernels; before them it uploads
    the same folder as '<name>-pre' (task 49290141, 2026-12-16), so a check job whose runner is lost still leaves its
    setup logs and provenance, and when the replay starts it uploads it again as '<name>-mid' (verifier.verify_lean_start).
    The order is full, '-mid', '-pre'. 'partial' is True when only an earlier bundle exists. 'partial' is for the report job
    only: the result envelope stores RECEIPT_ARTIFACT_KEYS, because the site compares that dict for equality
    (site data/direct_import.py, checked_receipt)."""
    run_id, attempt, number = os.environ['GITHUB_RUN_ID'], os.environ['GITHUB_RUN_ATTEMPT'], os.environ['ISSUE_NUMBER']
    name = f'verifier-receipt-and-logs-{run_id}-{attempt}-{number}'
    artifacts = api(f'actions/runs/{run_id}/artifacts?per_page=100')['artifacts']
    for candidate, partial in [(name, False), (name + '-mid', True), (name + '-pre', True)]:
        match = [a for a in artifacts if a['name'] == candidate and not a.get('expired')]
        if len(match) == 1:
            return {'id': match[0]['id'], 'name': candidate, 'digest': match[0].get('digest'), 'partial': partial,
                    'archive_url': f'https://github.com/{REPOSITORY}/actions/runs/{run_id}/artifacts/{match[0]["id"]}'}
        if len(match) > 1:
            raise ValueError('Missing or ambiguous receipt artifact')
    raise ValueError('Missing or ambiguous receipt artifact')


# What the check job leaves when its runner is lost (GitHub: "The hosted runner lost communication with the server"):
# the '-mid' or '-pre' bundle only, whose receipt is still the one prepare wrote (status 'prepared'). There is no proof result,
# so the report job publishes NO result envelope and the issue stays open, with one comment that says so. The site
# reads only bos-direct-v1 comments, so this comment changes nothing there.
LOST_TEXT = ('No result: our check run ended without a receipt, most likely because GitHub lost its runner during the '
             'proof check. This is a problem on our side, not in this proof. The issue stays open and a maintainer looks '
             'at it.')


def report_runner_lost(selected, artifact, run_url):
    """The comment for a check job whose runner was lost. No envelope, no close, no record: there is no result."""
    body = (f"{LOST_TEXT}\n\n[Logs of the lost run]({artifact['archive_url']}) \u00b7 [Workflow run]({run_url})\n\n"
            'A pass checks the stated bound in the fixed model. It does not establish novelty, priority, authorship, '
            'or practical speed.')
    payload = {'issue_number': selected['issue_number'], 'body': body}
    if __import__('smoke').silent(selected):
        payload['silent'] = True
    Path('published-comment.json').write_text(canonical(payload) + '\n')
    if os.environ.get('GITHUB_OUTPUT'):
        with open(os.environ['GITHUB_OUTPUT'], 'a') as out:
            out.write('lost=true\n')
    print('Runner lost during the check: no result envelope; the issue stays open.', flush=True)


def report_submission(current, selected):
    import smoke
    active = smoke.active(selected)
    sub = issue_input(current, smoke=active)
    if active:
        sub = smoke.issue_submission(sub)
    return sub


def report():
    selected = json.loads(Path('request/request.json').read_text())
    receipt_file = Path('result/receipt.json')
    receipt = json.loads(receipt_file.read_text()) if receipt_file.exists() else {}
    run_id, attempt, commit = os.environ['GITHUB_RUN_ID'], os.environ['GITHUB_RUN_ATTEMPT'], os.environ['GITHUB_SHA']
    run_url = f'https://github.com/{REPOSITORY}/actions/runs/{run_id}'
    # Setup can fail before the controller has stored its normal provenance.
    receipt.setdefault('run_url', run_url)
    receipt.setdefault('verifier_commit', commit)
    artifact = receipt_artifact()
    if artifact.get('partial') or receipt.get('status') == 'prepared':
        return report_runner_lost(selected, artifact, run_url)
    result = envelope(receipt, selected, run_id, attempt, commit, artifact['archive_url'])
    result['receipt_artifact'] = {key: artifact[key] for key in RECEIPT_ARTIFACT_KEYS}
    result['receipt_sha256'] = hashlib.sha256(receipt_file.read_bytes()).hexdigest() if receipt_file.exists() else None
    gate_path = Path('result/gate.json')
    if gate_path.exists():
        result['record_gate'] = json.loads(gate_path.read_text())['record_gate']
    Path('published').mkdir(exist_ok=True)
    Path('published/direct-submission.json').write_text(canonical(result) + '\n')
    current = api(f"issues/{selected['issue_number']}")
    try:
        current_submission = report_submission(current, selected)
    except ValueError:
        current_submission = None
    stale = current_submission != selected['submission'] or body_hash(current.get('body') or '') != selected['issue_body_sha256']
    status = {'passed': 'Lean Verified', 'blocked': 'Blocked for maintainer review', 'pending_review': 'Pending review'}.get(result['verification_status'], 'Not verified')
    if result['test_only']:
        status = 'TEST ONLY: ' + ('proof checks passed' if result['verification_status'] == 'passed' else status)
    body = marker_for(selected['issue_number'], selected['submission_sha256'], selected['issue_body_sha256']) + '\n'
    # The site reads this first line and the two NOT_FINAL phrases below (bigospeedrun/site data/direct_refresh.py):
    # keep them byte for byte. A Not verified result says why on the next line.
    body += f"{status} for source commit `{selected['submission']['commit']}`.\n"
    if result['verification_status'] == 'not_verified':
        body += reason_line(receipt, result['reason']) + '\n'
    body += '\n'
    body += f"[Receipt and logs]({result['receipt_url']}) · [Workflow run]({run_url})\n\n"
    # The note ends with a blank line, as every part below does (verifier#225: the quote ran into "A pass checks").
    note = compile_error_comment(receipt).strip('\n')
    if note:
        body += note + '\n\n'
    if stale:
        body += 'This result belongs to an older or closed submission. The current issue is not verified by this result.\n\n'
    if result['status'] in ['blocked', 'pending_review']:
        body += '@nmamano This result requires review and cannot admit a row. Review the kernel outcome and axiom audit in the receipt.\n\n'
    if gate_path.exists() and json.loads(gate_path.read_text())['status'] == 'claimed_only':
        body += 'The issue or current record changed before compilation. This submission remains Claimed; no proof run started.\n\n'
    body += 'A pass checks the stated bound in the fixed model. It does not establish novelty, priority, authorship, or practical speed.'
    # Nil rule 2026-10-17: no issue stays open indefinitely. Close after the final result
    # comment: completed on a verified pass, not planned on a genuine rejection. Stale and
    # claimed-only results are not final, and ambiguous or resource outcomes stay open for review.
    kernels = receipt.get('kernels', {})
    rejected = any(kernels.get(kernel, {}).get('status') == 'rejected' for kernel in ['lean', 'nanoda'])
    close = None
    # A test_only (smoke) run never closes its issue: the hosted smoke identities must stay open.
    if not stale and not result['test_only'] and not (gate_path.exists() and json.loads(gate_path.read_text())['status'] == 'claimed_only'):
        if result['status'] == 'passed' and derivation_hold(selected):
            body += '\n\n' + HOLD_TEXT.format(item='issue')
        elif result['status'] == 'passed':
            close = 'completed'
            body += '\n\nTo submit a stronger bound, open a new issue. This issue now closes.'
        elif result['status'] == 'blocked' or rejected or deterministic_setup_failure(receipt):
            close = 'not_planned'
            body += '\n\nTo submit a corrected proof, open a new issue. This issue now closes.'
    if not stale and not result['test_only']:
        line = board_line(selected['submission']['problem'])
        if line:
            body += '\n\n' + line
    # Content is generated solely from bounded fields. Never post proof logs.
    payload = {'issue_number': selected['issue_number'], 'body': body}
    if __import__('smoke').silent(selected):
        payload['silent'] = True
    if close:
        payload['close'] = close
    if gate_path.exists() and json.loads(gate_path.read_text())['status'] == 'claimed_only' and not stale and not result['test_only']:
        # The record improved between selection and compilation: the same claimed-only end as at selection.
        payload['claimed'] = selected['submission_sha256']
    if result['status'] == 'passed' and derivation_hold(selected) and not stale and not result['test_only']:
        payload['hold'] = {'submission_sha256': selected['submission_sha256'], 'version': selected['issue_body_sha256'],
                           'derivation': selected['derivation']}
    Path('published-comment.json').write_text(canonical(payload) + '\n')


def publish():
    # Called only after the immutable result artifact has uploaded successfully.
    comment = json.loads(Path('published-comment.json').read_text())
    if comment.get('silent'):
        print('Silent maintainer smoke: nothing is posted; read the result artifact.', flush=True)
        return
    comment_once(comment['issue_number'], comment['body'])
    # A final result closes the issue: completed on a pass, not planned on a rejection.
    # Only the report comment carries a close decision; earlier comments never close.
    if comment.get('close'):
        api(f"issues/{comment['issue_number']}", {'state': 'closed', 'state_reason': comment['close']}, method='PATCH')
    if comment.get('claimed'):
        close_claimed(comment['issue_number'], comment['claimed'], 'issue')
    if comment.get('hold'):
        # A derivation hold: the review label and one maintainer ping that names the release entry.
        import pr_submissions
        hold = comment['hold']
        pr_submissions.hold_ping(comment['issue_number'], 'issue', hold['submission_sha256'], hold['version'], hold['derivation'])


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('phase', choices=['select', 'materialize', 'preflight', 'report', 'publish'])
    args = parser.parse_args()
    globals()[args.phase]()
