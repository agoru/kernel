"""The clauses of the act, compared on terms (python3 -I laws.py). Exact, standard library.

Terms: the ground terms of one ternary act [u m w] over the letters x, y, z, of n leaves (n odd). The duality D:
x <-> z, y kept, D[u m w] = [Dw Dm Du]. A clause is a family of instances, every variable ranging over every term; a
tie is the relation generated from the instances of its clauses and of their D-images by the congruence and the
Euclidean rule (s ~ a and s ~ c give a ~ c), so it is closed under D, and it keeps the number of leaves. Its classes
at n leaves are computed two ways:
  (A) explicitly: union-find over the terms of n leaves, an instance of a clause applied at every place of every term;
  (B) by levels: at n leaves the terms [u m w] are read through the classes of u, m, w at fewer leaves (the
      congruence), and union-find ties the instances, read so, at n leaves.
The clauses:
  C      the centre, front: [y x w] ~ [x z w] ~ [z y w] (its D-image the back: [w z y] ~ [w x z] ~ [w y x]);
  lift   [[a b c] d e] ~ [a b [c d e]];
  N      the nesting: [[a b c] d e] ~ [a [b c d] e]; and N_s, for each order s of the middle triad (b c d):
         [[a b c] d e] ~ [a s(b c d) e], the reversal (d c b) being the heap law;
  N'     N at the instances whose middle triad's own middle c is a letter.
Claims, at 1, 3, 5, 7 leaves:
  L0 (A) and (B) give one partition, for every row below;
  L1 the classes: no clause 3, 27, 729, 26244; C alone 3, 15, 345, 9960; C + lift 3, 15, 198, 3387; C + N 3, 15, 63,
     255; C + the heap law (d c b) 3, 15, 15, 15; C + N_s for the four other orders: (b d c) 3, 15, 25, 25, (c b d)
     3, 15, 13, 13, (c d b) 3, 15, 16, 13, (d b c) 3, 15, 28, 13; N alone and the heap law alone 3, 27, 243, 2187;
     C + N' 3, 15, 63, 255;
  L2 N alone ties exactly the terms with one string of leaves; the heap law alone ties exactly the terms with one
     string read with every middle place reversed (r[u m w] = r(u) rev(r(m)) r(w)): both 3^n classes, two partitions;
  L3 C + N and C + N' are the partition of M: two terms are tied exactly when their strings are one class of
     M = <x, y, z | yx = xz = zy> (union-find over the strings);
  L4 among the six orders s of the middle triad, C + N_s has 2^(n+1) - 1 classes at 7 leaves for the identity alone;
     for the five others it has at most 28 at 5 and 7 leaves.
Marks: [exact] to 7 leaves. That two terms are not tied is a separation in the term model, never a step of the
kernel: every class count (that no other terms are tied), the two partitions of L2, the identity's 255 classes in L4,
and the two sides of N at five x's in two classes under C and under C + lift. That the five other orders stay bounded
beyond 7 leaves is not computed here."""
import sys
from itertools import permutations

RESULTS = []


def check(name, ok, info=''):
    RESULTS.append(bool(ok))
    print('%s %s%s' % ('PASS' if ok else 'FAIL', name, (': ' + info) if info else ''))


LET = 'xyz'
SW = {'x': 'z', 'y': 'y', 'z': 'x'}
SIZES = (1, 3, 5, 7)


# ---- patterns: a letter, a variable (a name of more than one character, or a to e and w), or a triple
def is_var(p):
    return isinstance(p, str) and p not in LET


def dual(p):
    if isinstance(p, tuple):
        return (dual(p[2]), dual(p[1]), dual(p[0]))
    return p if is_var(p) else SW[p]


def with_dual(clause):
    """the clause (a chain of patterns tied together) and its D-image"""
    return [clause, [dual(p) for p in clause]]


def pvars(p):
    if isinstance(p, tuple):
        return [v for q in p for v in pvars(q)]
    return [p] if is_var(p) else []


def pletters(p):
    if isinstance(p, tuple):
        return sum(pletters(q) for q in p)
    return 0 if is_var(p) else 1


def reorder(s, triple):
    return tuple(triple[i] for i in s)


C = [('y', 'x', 'w'), ('x', 'z', 'w'), ('z', 'y', 'w')]
LIFT = [(('a', 'b', 'c'), 'd', 'e'), ('a', 'b', ('c', 'd', 'e'))]


def N_s(s):
    return [(('a', 'b', 'c'), 'd', 'e'), ('a', reorder(s, ('b', 'c', 'd')), 'e')]


ORDERS = list(permutations(range(3)))           # (0, 1, 2) the identity, (2, 1, 0) the reversal
NAME = {s: ''.join('bcd'[i] for i in s) for s in ORDERS}
N, HEAP = N_s((0, 1, 2)), N_s((2, 1, 0))
NPRIME = [[(('a', 'b', l), 'd', 'e'), ('a', ('b', l, 'd'), 'e')] for l in LET]   # c a letter


def laws(*clauses):
    out = []
    for cl in clauses:
        out += with_dual(cl)
    return out


def laws_np(*clauses):
    out = []
    for cl in clauses:
        out += with_dual(cl)
    for cl in NPRIME:
        out += with_dual(cl)
    return out


# ---- (A) explicit terms
def terms(n):
    if n == 1:
        return list(LET)
    out = []
    for i in range(1, n - 1, 2):
        for j in range(1, n - i, 2):
            k = n - i - j
            for u in TERMS[i]:
                for m in TERMS[j]:
                    for w in TERMS[k]:
                        out.append((u, m, w))
    return out


TERMS = {}
for n in SIZES:
    TERMS[n] = terms(n)


def match(p, t, b):
    if isinstance(p, tuple):
        if not isinstance(t, tuple):
            return False
        return all(match(q, s, b) for q, s in zip(p, t))
    if is_var(p):
        if p in b:
            return b[p] == t
        b[p] = t
        return True
    return p == t


def subst(p, b):
    if isinstance(p, tuple):
        return tuple(subst(q, b) for q in p)
    return b[p] if is_var(p) else p


def rewrites(t, rules):
    """every term reached from t by one instance of a rule at one place"""
    for chain in rules:
        for i, p in enumerate(chain):
            b = {}
            if match(p, t, b):
                for j, q in enumerate(chain):
                    if j != i:
                        yield subst(q, b)
    if isinstance(t, tuple):
        for pos in range(3):
            for s in rewrites(t[pos], rules):
                yield t[:pos] + (s,) + t[pos + 1:]


def find(par, i):
    while par[i] != i:
        par[i] = par[par[i]]
        i = par[i]
    return i


def explicit(n, rules):
    idx = {t: i for i, t in enumerate(TERMS[n])}
    par = list(range(len(idx)))
    for t, i in idx.items():
        for s in rewrites(t, rules):
            a, b = find(par, i), find(par, idx[s])
            if a != b:
                par[a] = b
    return [find(par, i) for i in range(len(idx))]


# ---- (B) by levels: classes at fewer leaves, instances read through them
def levels(rules, top):
    cls = {}                                  # size -> {node: class}, a node being a letter or (cu, cm, cw)
    for n in SIZES:
        if n > top:
            break
        if n == 1:
            nodes = list(LET)
        else:
            nodes = []
            for i in range(1, n - 1, 2):
                for j in range(1, n - i, 2):
                    k = n - i - j
                    for cu in set(cls[i].values()):
                        for cm in set(cls[j].values()):
                            for cw in set(cls[k].values()):
                                nodes.append((cu, cm, cw))
        idx = {v: q for q, v in enumerate(nodes)}
        par = list(range(len(nodes)))

        def ev(p, b, size):
            """the node of the pattern p under b at the size being built, or its class below"""
            if isinstance(p, tuple):
                key = tuple(ev(q, b, None) for q in p)
                tot = sum(c[0] for c in key)
                if tot == n:
                    return ('top', idx[key])
                return cls[tot][key]
            if is_var(p):
                return b[p]
            return cls[1][p] if n > 1 else ('top', idx[p])

        for chain in rules:
            vs = sorted(set(pvars(chain[0])))
            free = n - pletters(chain[0])
            if free < len(vs) or (free - len(vs)) % 2:
                continue
            for sz in compositions(free, len(vs)):
                pools = [sorted(set(cls[s].values())) for s in sz]
                for choice in product(pools):
                    b = dict(zip(vs, choice))
                    tops = [ev(p, b, n) for p in chain]
                    r0 = find(par, tops[0][1])
                    for t in tops[1:]:
                        r = find(par, t[1])
                        if r != r0:
                            par[r] = r0
        roots = [find(par, q) for q in range(len(nodes))]
        cls[n] = {v: (n, roots[q]) for v, q in zip(nodes, range(len(nodes)))}
    return cls


def compositions(total, parts):
    """the ways of writing total as an ordered sum of parts odd sizes"""
    if parts == 0:
        if total == 0:
            yield ()
        return
    for s in range(1, total - (parts - 1) + 1, 2):
        for rest in compositions(total - s, parts - 1):
            yield (s,) + rest


def product(pools):
    if not pools:
        yield ()
        return
    for x in pools[0]:
        for rest in product(pools[1:]):
            yield (x,) + rest


def node_of(t, cls):
    if isinstance(t, tuple):
        key = tuple(node_of(s, cls) for s in t)
        return cls[sum(c[0] for c in key)][key]
    return cls[1][t]


def ncls(roots):
    return len(set(roots))


def same(a, b):
    return len(set(zip(a, b))) == len(set(a)) == len(set(b))


def string(t):
    return ''.join(string(s) for s in t) if isinstance(t, tuple) else t


def rstring(t):
    if isinstance(t, tuple):
        return rstring(t[0]) + rstring(t[1])[::-1] + rstring(t[2])
    return t


def m_classes(n):
    """union-find over the strings of count n under yx ~ xz ~ zy"""
    from itertools import product as iprod
    words = [''.join(p) for p in iprod(LET, repeat=n)]
    idx = {w: i for i, w in enumerate(words)}
    par = list(range(len(words)))
    for w, i in idx.items():
        for p in range(n - 1):
            if w[p:p + 2] in ('xz', 'zy'):
                a, b = find(par, i), find(par, idx[w[:p] + 'yx' + w[p + 2:]])
                if a != b:
                    par[a] = b
    return {w: find(par, i) for w, i in idx.items()}


ROWS = [
    ('no clause', laws(), {1: 3, 3: 27, 5: 729, 7: 26244}),
    ('C alone', laws(C), {1: 3, 3: 15, 5: 345, 7: 9960}),
    ('C + lift', laws(C, LIFT), {1: 3, 3: 15, 5: 198, 7: 3387}),
] + [('C + N_%s%s' % (NAME[s], {(0, 1, 2): ' (N)', (2, 1, 0): ' (the heap law)'}.get(s, '')), laws(C, N_s(s)),
      {(0, 1, 2): {1: 3, 3: 15, 5: 63, 7: 255}, (2, 1, 0): {1: 3, 3: 15, 5: 15, 7: 15},
       (0, 2, 1): {1: 3, 3: 15, 5: 25, 7: 25}, (1, 0, 2): {1: 3, 3: 15, 5: 13, 7: 13},
       (1, 2, 0): {1: 3, 3: 15, 5: 16, 7: 13}, (2, 0, 1): {1: 3, 3: 15, 5: 28, 7: 13}}[s]) for s in ORDERS] + [
    ('N alone', laws(N), {1: 3, 3: 27, 5: 243, 7: 2187}),
    ('the heap law alone', laws(HEAP), {1: 3, 3: 27, 5: 243, 7: 2187}),
    ("C + N'", laws_np(C), {1: 3, 3: 15, 5: 63, 7: 255}),
]

ok0 = ok1 = True
PART = {}
for name, rules, want in ROWS:
    cls = levels(rules, 7)
    got = {}
    agree = True
    for n in SIZES:
        ex = explicit(n, rules)
        lv = [node_of(t, cls) for t in TERMS[n]]
        agree &= same(ex, lv)
        got[n] = ncls(lv)
        PART[(name, n)] = lv
    ok0 &= agree
    ok1 &= got == want
    print('    %-28s %s%s' % (name, [got[n] for n in SIZES],
                               '' if got == want else '   (stated %s)' % [want[n] for n in SIZES]))

check('L0 the explicit terms and the reading by levels give one partition, every row, 1 to 7 leaves', ok0)
check('L1 the classes of every row as stated, 1 to 7 leaves', ok1)

ok2 = True
for n in SIZES:
    ok2 &= same(PART[('N alone', n)], [string(t) for t in TERMS[n]])
    ok2 &= same(PART[('the heap law alone', n)], [rstring(t) for t in TERMS[n]])
    ok2 &= not same(PART[('N alone', n)], PART[('the heap law alone', n)]) if n >= 5 else True
check('L2 N alone: the fibres of the string; the heap law alone: the fibres of the string with every middle place '
      'reversed; two partitions from 5 leaves, 1 to 7 leaves', ok2)

ok3 = True
for n in SIZES:
    mc = m_classes(n)
    mp = [mc[string(t)] for t in TERMS[n]]
    ok3 &= same(PART[('C + N_bcd (N)', n)], mp) and same(PART[("C + N'", n)], mp)
check('L3 C + N and C + N\' tie two terms exactly when their strings are one class of M, 1 to 7 leaves', ok3)

grow = [name for name, _, _ in ROWS if name.startswith('C + N_') and len(set(PART[(name, 7)])) == 255]
small = all(len(set(PART[(name, n)])) <= 28 for name, _, _ in ROWS
            if name.startswith('C + N_') and name != 'C + N_bcd (N)' for n in (5, 7))
check('L4 among the six orders of the middle triad, 2^(n+1) - 1 classes at 7 leaves for the identity alone; at most 28 '
      'at 5 and 7 leaves for the five others', grow == ['C + N_bcd (N)'] and small)

i5 = {t: q for q, t in enumerate(TERMS[5])}
l5, r5 = (('x', 'x', 'x'), 'x', 'x'), ('x', ('x', 'x', 'x'), 'x')
sep = [PART[(row, 5)][i5[l5]] != PART[(row, 5)][i5[r5]] for row in ('C alone', 'C + lift')]
print('NOTE (separation, in the term model) the two sides of N at five x\'s are two classes under C alone, under '
      'C + lift:', sep)

ok = all(RESULTS)
print('ALL', ok)
sys.exit(0 if ok else 1)
