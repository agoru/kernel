"""Theorems as rules: write SpineClo, the corollaries of SpineOrb with each tie of strings proved, where that is
shorter, by a chain whose steps are earlier ties of strings, not only the lines. Usage:
  gen_closure.py KDIR SPINEORB ORB.tsv COR.tsv OUT.lean OUT.tsv [MAXSTEPS]

The tie set is closed under the place (a tie of rows in front of every word holds at every place of a string: the
congruence at an even place, `SpineShift.shiftL` and `SpineSix.shift4`/`shift6` at an odd one), under the chain (the
tie is a congruence), and under the relabelling (SpineOrb). So a kernel tie of strings is a corollary of the ties
before it: a chain whose steps are lines and earlier ties, each at a place. The earlier ties are those of a lower
orbit, the orbits ranked by the length of the string and then by SpineOrb's order, so no tie is read from its own
orbit or a later one. A tie usable as a step is one stated on combs: letters then the tail `W` (a row in front of
every word) or `P W` (a row and the next word). The search is breadth first from both ends, at most MAXSTEPS steps
(default 3), the first chain met kept, and the corollary is the chain only when its proof is shorter than SpineOrb's
(each line at a word from its tie counted as the line's name, corparse.size); the steps are written by the same rule as gen_cor.py: a run that leaves a row alone is carried under it once.

OUT.tsv: name, kind (chain-kept, chain-rules, frame, same), steps (rule:dir:place), the length of the proof in
SpineOrb and here."""
import itertools, os, re, sys
from collections import defaultdict
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import corparse as cp
from corparse import parse, used_c, binder_names
from kparse import load, parse_tie
from regroup import leaves, comb_of

KDIR, ORB, ORBTSV, CORTSV, OUT, TSV = sys.argv[1:7]
MAXSTEPS = int(sys.argv[7]) if len(sys.argv) > 7 else 3
th = load(KDIR); th.pop('of', None)
head, ths = parse(ORB)
by = {t['name']: t for t in ths}
pos = {t['name']: i for i, t in enumerate(ths)}
orbrow = {r.split('\t')[0]: r.rstrip('\n').split('\t') for r in open(ORBTSV, encoding='utf-8').readlines()[1:]}
fam = {r.split('\t')[0]: r.split('\t')[2] for r in open(CORTSV, encoding='utf-8').readlines()[1:]}
rep = {n: orbrow[n][2] for n in by}
LET = {'x': 'T', 'y': 'F', 'z': 'B'}
R6 = '(Base6.refl meet nest pullF)'
L5 = 'carry pullF pullB meet nest'
def trans(a, b):
    if a is None: return b
    if b is None: return a
    return f'(Spine.trans {R6} meet {a} {b})'
def symm(h): return f'(Spine.symm {R6} meet {h})'
def c3(a, b, h): return f'(Base6.c3_of {L5} _ _ {a} {b} {h})'

# the strings of a kernel statement: letters, then the tail; usable only on combs
def strings(n):
    t = th.get(n)
    if t is None or '→' in t['stmt']: return None
    try: l, r = parse_tie(t['stmt'])
    except Exception: return None
    ll, rl = leaves(l), leaves(r)
    i = 0
    while i < len(ll) and ll[i] in 'xyz': i += 1
    j = 0
    while j < len(rl) and rl[j] in 'xyz': j += 1
    a, ta, b, tb = ''.join(ll[:i]), ll[i:], ''.join(rl[:j]), rl[j:]
    if not a or ta != tb or len(a) != len(b) or not ta or any(c in 'xyz' for c in ta): return None
    if l != comb_of(ll) or r != comb_of(rl): return None
    if binder_names(t['binders']) != ta: return None
    return a, b, ta

# the lines, as rules
THIRD = {('x', 'y'): 'z', ('y', 'x'): 'z', ('x', 'z'): 'y', ('z', 'x'): 'y', ('y', 'z'): 'x', ('z', 'y'): 'x'}
RULES = []   # (ref name, u, v, next, rank)
for b_, a_ in [('y', 'x'), ('z', 'x'), ('x', 'y'), ('z', 'y'), ('x', 'z'), ('y', 'z')]:
    c_ = THIRD[(b_, a_)]
    RULES.append(('e' + LET[b_] + LET[a_] + LET[c_], b_ + a_ * 3, a_ * 3 + c_, False, -1))
# the ranks of the orbits: by the length of the string, then SpineOrb's order of their first member
orbit = defaultdict(list)
for n in by: orbit[rep[n]].append(n)
info = {n: strings(n) for n in by}
def olen(r):
    ls = [len(info[m][0]) for m in orbit[r] if info[m]]
    return min(ls) if ls else 10 ** 6
rank = {}
for i, r in enumerate(sorted(orbit, key=lambda r: (olen(r), min(pos[m] for m in orbit[r])))):
    for m in orbit[r]: rank[m] = i
for n in by:
    s = info[n]
    if s is None: continue
    a, b, ta = s
    if len(ta) == 1 and len(a) % 2 == 0: RULES.append((n, a, b, False, rank[n]))
    elif len(ta) == 2 and len(a) % 2 == 1: RULES.append((n, a, b, True, rank[n]))

def moves(s, tail, rules_by_len, maxrank):
    N = len(s) + tail
    for L, rs in rules_by_len.items():
        for j in range(len(s) - L + 1):
            sub = s[j:j + L]
            for (name, u, v, nxt, rk, d) in rs.get(sub, ()):
                if rk >= maxrank: continue
                Lr = L + (1 if nxt else 0)
                rest = N - (j + Lr)
                if j % 2 == 0:
                    if rest < 1 or (nxt and N - (j + L) < 3): continue
                else:
                    if rest < 2: continue
                yield f'{name}:{d}:{j}', s[:j] + v + s[j + L:]

def index(rules):
    by_len = defaultdict(lambda: defaultdict(list))
    for (name, u, v, nxt, rk) in rules:
        by_len[len(u)][u].append((name, u, v, nxt, rk, 'f'))
        by_len[len(v)][v].append((name, v, u, nxt, rk, 'b'))
    return by_len
IDX = index(RULES)

def bibfs(a, b, tail, maxrank, maxd):
    if a == b: return []
    fa, fb = {a: None}, {b: None}
    qa, qb = [a], [b]
    for _ in range(maxd):
        side = 0 if len(qa) <= len(qb) else 1
        q, f, g = (qa, fa, fb) if side == 0 else (qb, fb, fa)
        nq, meet_ = [], None
        for s in q:
            for m, t in sorted(moves(s, tail, IDX, maxrank)):
                if t in f: continue
                f[t] = (s, m); nq.append(t)
                if t in g and meet_ is None: meet_ = t
            if meet_ is not None: break
        if side == 0: qa = nq
        else: qb = nq
        if meet_ is not None:
            left, t = [], meet_
            while fa[t] is not None:
                s, m = fa[t]; left.append(m); t = s
            left.reverse()
            right, t = [], meet_
            while fb[t] is not None:
                s, m = fb[t]; nm, d, j = m.split(':')
                right.append(f'{nm}:{"b" if d == "f" else "f"}:{j}'); t = s
            return left + right
        if not nq: return None
    return None

RULEOF = {r[0]: r for r in RULES}
def render(name, steps, refs):
    """the proof of the tie of strings `name` by the steps; refs maps a theorem to its call"""
    a, b, tail = info[name]
    syms = list(a) + list(tail)
    show = lambda c: LET.get(c, c)
    s = a; states, stl = [], []
    for st in steps:
        m, d, j = st.split(':'); j = int(j)
        _, u, v, nxt, _ = RULEOF[m]
        if d == 'b': u, v = v, u
        assert s[j:j + len(u)] == u, (name, st, s)
        full = list(s) + list(tail)
        h = f'(Base6.exch_of {L5} {m})' if m in cp.LINES else refs(m)   # a line: its closed tie at every word
        if nxt: h = f'({h} {show(full[j + len(u)])})'
        Lr = len(u) + (1 if nxt else 0)
        if j % 2 == 0:
            core = f'({h} _)' if d == 'f' else symm(f'({h} _)')
            low = j
        else:
            n_ = show(full[j + Lr])   # the next word, the word the place lemma reads the tie at
            hn = f'({h} {n_})' if d == 'f' else symm(f'({h} {n_})')
            lem = f'Spine.Six.shift{Lr}' if Lr in (4, 6) else f'Spine.Shift.shift{Lr}'
            core = f'({lem} {L5} {hn} {show(full[j - 1])} {n_} _)'
            low = j - 1
        states.append(list(s) + list(tail)); stl.append((low, core))
        s = s[:j] + v + s[j + len(u):]
    assert s == b, (name, s, b)
    def emit(i0, i1, base):
        pieces, i = [], i0
        while i < i1:
            if stl[i][0] >= base + 2:
                k = i
                while k < i1 and stl[k][0] >= base + 2: k += 1
                row = states[i][base:base + 2]
                pieces.append(c3(show(row[0]), show(row[1]), emit(i, k, base + 2))); i = k
            else:
                pieces.append(stl[i][1]); i += 1
        body = None
        for p_ in reversed(pieces): body = p_ if body is None else trans(p_, body)
        return body
    return emit(0, len(stl), 0)

# pass A: a chain of earlier ties for each tie of strings that is its orbit's representative
targets = sorted([n for n in by if rep[n] == n and info[n] and fam.get(n, '').startswith('str-')],
                 key=lambda n: rank[n])
plan = {}
for n in targets:
    a, b, tail = info[n]
    p = bibfs(a, b, len(tail), rank[n], MAXSTEPS)
    if p is not None and any(st.split(':')[0] not in cp.LINES for st in p):
        plan[n] = p

# pass B: emit in an order where every proof names only earlier theorems, each call with its final arguments
REF = re.compile(r'\(Orb\.(\S+)((?: [A-Za-z]+)+)\)')
args, out, rows = {}, [], []
def refs(m): return f'(Clo.{m} {" ".join(args[m])})'
def orig_body(n): return REF.sub(lambda mm: refs(mm.group(1)), by[n]['body'])
def deps_of(n):
    if n in plan: return {st.split(':')[0] for st in plan[n]} - cp.LINES
    return {mm.group(1) for mm in REF.finditer(by[n]['body'])} | (
        {by[n]['body'].split()[0][5:]} if by[n]['body'].startswith('@Orb.') else set())
state = {}
def visit(n, stack):
    if state.get(n) == 2: return True
    if state.get(n) == 1: return False
    state[n] = 1
    for d in sorted(deps_of(n), key=lambda d: pos[d]):
        if not visit(d, stack + [n]):
            if n in plan:           # a cycle through the original proofs: keep this one's own proof
                del plan[n]; state[n] = 0; return visit(n, stack)
            return False
    state[n] = 2; order.append(n); return True
order = []
for t in ths: assert visit(t['name'], [])
TB = re.compile(r'^@Orb\.(\S+) Word (.*)$')
for n in order:
    t = by[n]; kind = 'chain-kept'
    if n in plan:
        new = render(n, plan[n], refs)
        old = orig_body(n)
        if cp.size(new) < cp.size(old): body, kind = new, 'chain-rules'
        else: body = old; del plan[n]
    elif t['body'].startswith('@Orb.'):
        mm = TB.match(t['body']); r = mm.group(1)
        # the transport: the representative's arguments, relabelled, as SpineOrb wrote them for SpineOrb's list
        old_args = [w for w in used_c(by[r]['body'] + ' ' + by[r]['binders'] + ' ' + by[r]['stmt']) ]
        rest = mm.group(2).split()
        nb = len(binder_names(t['binders']))
        s_args = rest[:len(rest) - nb] if nb else rest
        perm = {}
        for v, w in zip(old_args, s_args):
            if v in 'FBT': perm[v] = w
        if len(perm) < 3:
            for v in 'FBT': perm.setdefault(v, v)
        a_ = []
        for v in args[r]:
            if v in 'FBT': a_.append(perm[v])
            elif v in cp.LINES: a_.append(v[0] + ''.join(perm[c] for c in v[1:]))
            else: a_.append(v)
        body = f'@Clo.{r} Word {" ".join(a_)} {" ".join(binder_names(t["binders"]))}'.rstrip()
        kind = orbrow[n][1]
    else:
        body = orig_body(n)
    a_n = used_c(body + ' ' + t['binders'] + ' ' + t['stmt'])
    sv = set(used_c(t['binders'] + ' ' + t['stmt']))
    inc = [v for v in a_n if v not in sv]
    args[n] = a_n
    doc = t['doc']
    if kind == 'chain-rules':
        doc = f'`{n}`: a chain of earlier ties, ' + ', '.join(plan[n])
    out.append((f'include {" ".join(inc)} in\n' if inc else '') +
               f'/-- {doc} -/\ntheorem {n} {t["binders"]} :\n    {t["stmt"]} :=\n  {body}\n')
    rows.append((n, kind, ' '.join(plan.get(n, [])) or '-', len(t['body']), len(body)))
hdr = head.replace('namespace Orb', 'namespace Clo').replace('public import SpinePow', 'public import SpinePow\npublic import SpineShift')
hdr = re.sub(r'/-!.*?-/', '/-! The corollaries of the spine with the relabellings read as frames and the ties of '
             'strings closed under the place and the chain (generated by `lemmas/src/gen_closure.py` from SpineOrb): a '
             'tie of strings is, where that is shorter, a chain whose steps are lines and earlier ties, each at a place '
             'of the string, an earlier tie being one of a lower orbit (ranked by length). Each statement is '
             'SpineCor\'s. No kernel proof is read; no axiom. -/', hdr, count=1, flags=re.S)
open(OUT, 'w', encoding='utf-8').write(hdr + '\n'.join(out) + '\nend TriStar\n\nend Clo\nend Spine\nend Tristar3\n')
with open(TSV, 'w', encoding='utf-8') as f:
    f.write('name\tkind\tsteps\torb_chars\tclo_chars\n')
    for r in rows: f.write('\t'.join(map(str, r)) + '\n')
k = defaultdict(int)
for r in rows: k[r[1]] += 1
print(f'CLOSURE:{len(rows)}:{k["chain-rules"]}:{sum(r[3] for r in rows)}:{sum(r[4] for r in rows)}')
