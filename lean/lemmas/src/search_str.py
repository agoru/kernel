"""Find, for each tie of strings of letters among the kernel's theorems, a chain of rewritings by the six lines and
the square ties at every place of the string (a search on strings, outside Lean; Lean checks each chain where
gen_cor.py writes it). Writes paths.tsv: name, prefix, steps. Usage: search_str.py KDIR > paths.tsv

The ties searched are every kernel theorem whose two sides have letters followed by the same tail of variables (the
words regrouped to combs at the ends; at most 30 letters, past 18 at most 8 steps), and every theorem whose two sides have one variable followed by letters (a
tie behind every word: `flip:t`, read in front of a letter t by the flip), but the twists and the lines themselves
(`twist_*`, `tie_F_*`), which have lemmas of their own. gen_cor.py uses a chain only for a theorem that no other
family of the spine covers.

A string is the letters of a side, read as T F B, followed by its tail words (the variables). A step `M:d:j` is the
tie M (a line `eBTF` ... read as `b a a a ~ a a a c`, or a square tie `tie_SF_a_b`, `a^6 ~ b^6`) applied forward
(d = f) or backward (d = b) at the letter place j. A prefix c (two rows) marks a chain from c.L to c.R, the prefix then
pulled in front twice. The square ties themselves are chains of lines in front of a prefix of two rows; every other
tie is searched with the lines and the square ties. Each search is breadth-first from both ends, the shortest chain
the one it returns, ties broken by the order of the rules: the chain it returns is the first it meets, short but not shown shortest, and the output is
fixed by the input."""
import itertools, os, re, sys
from collections import deque
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from kparse import load, parse_tie
from regroup import leaves, comb

KDIR = sys.argv[1]
th = load(KDIR); th.pop('of', None)
THIRD = {('x', 'y'): 'z', ('y', 'x'): 'z', ('x', 'z'): 'y', ('z', 'x'): 'y', ('y', 'z'): 'x', ('z', 'y'): 'x'}
LET = {'x': 'T', 'y': 'F', 'z': 'B'}
LINES = []
for b, a in [('y', 'x'), ('z', 'x'), ('x', 'y'), ('z', 'y'), ('x', 'z'), ('y', 'z')]:
    c = THIRD[(b, a)]
    LINES.append(('e' + LET[b] + LET[a] + LET[c], b + a + a + a, a + a + a + c))
SQ = [(f'tie_SF_{a}_{b}', a * 6, b * 6) for a, b in itertools.permutations('xyz', 2)]

def moves(s, rules):
    for name, u, v in rules:
        for d, (p, q) in (('f', (u, v)), ('b', (v, u))):
            L = len(p); j = s.find(p)
            while j >= 0:
                yield f'{name}:{d}:{j}', s[:j] + q + s[j + L:]
                j = s.find(p, j + 1)

def bibfs(a, b, rules, maxd):
    if a == b: return []
    fa, fb = {a: None}, {b: None}
    qa, qb = [a], [b]
    for _ in range(maxd):
        # expand the smaller frontier, level by level
        side = 0 if len(qa) <= len(qb) else 1
        q, f, g = (qa, fa, fb) if side == 0 else (qb, fb, fa)
        nq = []
        meet = None
        for s in q:
            for m, t in sorted(moves(s, rules)):
                if t in f: continue
                f[t] = (s, m); nq.append(t)
                if t in g and meet is None: meet = t
        if side == 0: qa = nq
        else: qb = nq
        if meet is not None:
            left, t = [], meet
            while fa[t] is not None:
                s, m = fa[t]; left.append(m); t = s
            left.reverse()
            right, t = [], meet
            while fb[t] is not None:
                s, m = fb[t]
                name, d, j = m.split(':')
                right.append(f'{name}:{"b" if d == "f" else "f"}:{j}'); t = s
            return left + right
        if not nq: return None
    return None

def split(ls):
    i = 0
    while i < len(ls) and ls[i] in 'xyz': i += 1
    return ''.join(ls[:i]), ls[i:]

rows = []
# the square ties: a chain of lines in front of a prefix of two rows
for name, u, v in SQ:
    for c in map(''.join, itertools.product('xyz', repeat=4)):
        p = bibfs(c + u, c + v, LINES, 24)
        if p is not None:
            rows.append((name, c, p)); break
    else:
        print(f'# no chain for {name}', file=sys.stderr)
sq_done = {r[0] for r in rows}
for n in sorted(th):
    if re.match(r'(twist|tie_F)_', n) or n in sq_done or '→' in th[n]['stmt'] or '(h' in th[n]['binders']: continue
    l, r = parse_tie(th[n]['stmt'])
    ll, rl = leaves(l), leaves(r)
    a, ta = split(ll); b, tb = split(rl)
    if a and ta == tb and len(a) == len(b) <= 30 and ta and not any(t in 'xyz' for t in ta):
        p = bibfs(a, b, LINES + SQ, 16 if len(a) <= 18 else 8)
        if p is not None:
            rows.append((n, '-', p)); continue
        for c in map(''.join, itertools.product('xyz', repeat=2)):
            p = bibfs(c + a, c + b, LINES + SQ, 16)
            if p is not None:
                rows.append((n, c, p)); break
        else:
            print(f'# no chain for {n}', file=sys.stderr)
        continue
    # behind: one variable first, then letters; the flip puts a pad t t behind and reads the letters in front of t
    if ll[0] == rl[0] and ll[0] not in 'xyz' and len(ll) == len(rl):
        a, ta = split(ll[1:]); b, tb = split(rl[1:])
        if a and not ta and not tb and len(a) == len(b) <= 18:
            p = bibfs(a, b, LINES + SQ, 16)
            if p is not None: rows.append((n, 'flip:x', p))
            else: print(f'# no chain for {n}', file=sys.stderr)
for n, c, p in rows:
    print(f'{n}\t{c}\t{" ".join(p)}')
