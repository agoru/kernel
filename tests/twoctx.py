"""A congruence of two contexts added to the cube law or to the twin's (python3 -I twoctx.py; standard library only).

The words are the strings of odd length over x, y, z. A law is closed on the words of 1, 3, ..., 9 letters: its
relations as substitutions at every place (in front of every word: some letter after; behind every word: some letter
before), the congruence (a relation u ~ v gives a u b ~ a v b, a b u ~ a b v and u a b ~ v a b), the cancellation of a
doubled letter at either end (c c u ~ c c v gives u ~ v, and u c c ~ v c c), and the six relabellings of the letters.
A tie found is a chain of these steps. For each law alone the closure is exact at the counts it reaches (T3); with a
congruence added, a tie not found within 9 letters is not refuted. The cube law has the relations b aaa = aaa tau_a(b),
and the twin (Definition B.3 of the article) a bbb = ccc a with c = tau_a(b), at every two letters a, b.

The loads X, Y, Z are read as words in four ways: the letters (x, y, z), the merge (xxz, yyx, zzy), the mirror merge
(xxy, zzx, yyz) and the cubes (xxx, yyy, zzz). The nine pairs of loads fall into three classes: the squares XX, YY, ZZ,
called the hub here; YX, XZ, ZY; and their mirror images XY, YZ, ZX. A congruence of two
contexts ties two pairs, P W ~ Q W in front of every word W or W P ~ W Q behind: 36 at each reading and side, so 432 at
the letters, the merge and the mirror merge, in front and behind, for the two laws. It is a fold congruence when P and Q
are of one class, a cross congruence when they are of two.
 T1 The 432: the law holds it (12, all of the cube law at the two merges); added to the law it ties two of its loads or
    two letters (258); or neither within 9 letters, an open congruence (162): the cube law's 42 fold and 12
    cross congruences, the twin's 54 and 54.
 T2 With each of the twin's 54 open cross congruences the twin's closure ties xxx ~ yyy, so with the rule
    xxx ~ yyy => x ~ y two letters are tied.
 T3 The group models read each law exactly: the cube law in (Z3 * Z3 * Z3) x| S3 beside the length, a letter a sent to
    (g_a, tau_a), the twin in (Z3 * Z3 * Z3) x S3 beside the length; each parts the words exactly as the closure does
    (1 to 9 letters). In them each law holds, with no premise, the image under the cube map a -> aaa of each of the
    fold congruences at the letters, the merge and the mirror merge, in front and behind (P W ~ Q W read as the values
    of P and Q, which a group cancels).
 T4 The hub xx W ~ yy W ~ zz W in front of every word (xx W ~ yy W with its relabellings, which every closure here
    contains): the twin with the hub holds each of its 54 open fold congruences, and has three classes at each count;
    the reading by the length and the colour a_1 - a_2 + a_3 - ... modulo 3 holds each law's relations, the hub and
    every fold congruence, and has three classes at each count, where each law has 3, 27, 207, 1551, 11583.
 T5 The cube law's 12 open cross congruences (XX ~ YZ, YY ~ ZX, ZZ ~ XY at the merge and the mirror merge, in front and
    behind), read at the frame of the cubes, tie two letters with the cube law. At the two merges a model in S7
    holds them with the letters apart and the three loads of each merge apart: x = (2 3 4 5 6 7),
    y = (1 2 3 7 5 6), z = (1 5 6 4 2 3) (permutations of seven points acting on the right), which generates S7, holds
    the cube relations, and holds none of them at the cubes."""
import itertools
import sys

LET = 'xyz'
N = 9
LENS = list(range(1, N + 1, 2))
WORDS = {n: [''.join(p) for p in itertools.product(LET, repeat=n)] for n in LENS}
INDEX = {w: i for n in LENS for i, w in enumerate(WORDS[n])}
PERMS = [dict(zip(LET, p)) for p in itertools.permutations(LET)]


def third(a, b):
    return next(c for c in LET if c not in (a, b))


CUBE = [(b + a * 3, a * 3 + third(a, b), 'any') for a in LET for b in LET if a != b]
TWIN = [(a + b * 3, third(a, b) * 3 + a, 'any') for a in LET for b in LET if a != b]
FRAMES = {'letters': ('x', 'y', 'z'), 'merge': ('xxz', 'yyx', 'zzy'), 'mirror': ('xxy', 'zzx', 'yyz'),
          'cubes': ('xxx', 'yyy', 'zzz')}
CLASSES = [['XX', 'YY', 'ZZ'], ['YX', 'XZ', 'ZY'], ['XY', 'YZ', 'ZX']]
PAIRS = [p for c in CLASSES for p in c]


def kind(p, q):
    return 'fold' if any(p in c and q in c for c in CLASSES) else 'cross'


def spell(frame, pair):
    loads = dict(zip('XYZ', FRAMES[frame]))
    return ''.join(loads[c] for c in pair)


def ties():
    return [(p, q, kind(p, q)) for p, q in itertools.combinations(PAIRS, 2)]


RELABEL = {n: [[INDEX[''.join(s[c] for c in w)] for w in WORDS[n]] for s in PERMS] for n in LENS}


class Law:
    """the closure of a law on the words of odd length up to N; a word of n letters is its index in WORDS[n], the
    letters x, y, z its digits 0, 1, 2 in base three, the first letter the highest"""

    def __init__(self, rules):
        self.parent = {n: list(range(3 ** n)) for n in LENS}
        self.changed = False
        for n in LENS:
            for w in WORDS[n]:
                for P, Q, mode in rules:
                    k = len(P)
                    for A, B in ((P, Q), (Q, P)):
                        i = w.find(A)
                        while i >= 0:
                            if not (mode == 'front' and i + k >= n) and not (mode == 'behind' and i == 0):
                                self.union(w, w[:i] + B + w[i + k:])
                            i = w.find(A, i + 1)
        while True:
            self.changed = False
            self.sweep()
            if not self.changed:
                break

    def find(self, n, i):
        p = self.parent[n]
        r = i
        while p[r] != r:
            r = p[r]
        while p[i] != r:
            p[i], i = r, p[i]
        return r

    def join(self, n, i, j):
        ra, rb = self.find(n, i), self.find(n, j)
        if ra != rb:
            self.parent[n][max(ra, rb)] = min(ra, rb)
            self.changed = True

    def union(self, a, b):
        n = len(a)
        if n != len(b) or n not in self.parent:
            return
        self.join(n, INDEX[a], INDEX[b])

    def same(self, a, b):
        return len(a) == len(b) and self.find(len(a), INDEX[a]) == self.find(len(b), INDEX[b])

    def count(self, n):
        return len({self.find(n, i) for i in range(3 ** n)})

    def sweep(self):
        for n in LENS[:-1]:
            m, p = n + 2, 3 ** n
            for i in range(p):
                r = self.find(n, i)
                if r != i:
                    for a in range(3):
                        for b in range(3):
                            self.join(m, (a * p + i) * 3 + b, (a * p + r) * 3 + b)   # a w b ~ a r b
                            self.join(m, (a * 3 + b) * p + i, (a * 3 + b) * p + r)   # a b w ~ a b r
                            self.join(m, i * 9 + a * 3 + b, r * 9 + a * 3 + b)       # w a b ~ r a b
        for n in LENS[1:]:
            groups = {}
            for i in range(3 ** n):
                groups.setdefault(self.find(n, i), []).append(i)
            p = 3 ** (n - 2)
            for members in groups.values():
                if len(members) > 1:
                    for c in range(3):
                        front = [i % p for i in members if i // p == 4 * c]     # c c u: u
                        behind = [i // 9 for i in members if i % 9 == 4 * c]   # u c c: u
                        for side in (front, behind):
                            for u in side[1:]:
                                self.join(n - 2, side[0], u)
        for n in LENS:
            for i in range(3 ** n):
                r = self.find(n, i)
                if r != i:
                    for s in RELABEL[n]:
                        self.join(n, s[i], s[r])


def tie_rule(frame, side, p, q):
    return spell(frame, p), spell(frame, q), 'front' if side == 'F' else 'behind'


def holds(law, frame, side, p, q):
    P, Q = spell(frame, p), spell(frame, q)
    ws = [w for k in (1, 3) if len(P) + k <= N for w in WORDS[k]]
    return all(law.same(P + w, Q + w) if side == 'F' else law.same(w + P, w + Q) for w in ws)


def canonical(rule):
    """the rule up to the relabellings, which every closure here contains"""
    P, Q, mode = rule
    return mode, min(tuple(sorted((''.join(s[c] for c in P), ''.join(s[c] for c in Q)))) for s in PERMS)


def report(name, ok):
    print('%s %s' % ('PASS' if ok else 'FAIL', name))
    return ok


LAWS = {'the cube law': CUBE, 'the twin': TWIN}
BASE = {name: Law(rules) for name, rules in LAWS.items()}
CACHE = {}


def added(name, rule):
    key = (name, canonical(rule))
    if key not in CACHE:
        CACHE[key] = Law(LAWS[name] + [rule])
    return CACHE[key]


ROWS = []
for name in LAWS:
    for frame in ('letters', 'merge', 'mirror'):
        for side in ('F', 'B'):
            for p, q, k in ties():
                if holds(BASE[name], frame, side, p, q):
                    status = 'held'
                else:
                    law = added(name, tie_rule(frame, side, p, q))
                    loads = FRAMES[frame]
                    collapse = law.same('x', 'y') or any(law.same(loads[i], loads[j])
                                                         for i in range(3) for j in range(i + 1, 3))
                    status = 'collapse' if collapse else 'open'
                ROWS.append((name, frame, side, p, q, k, status))


def t1():
    def n(**kw):
        return sum(1 for r in ROWS if all(r[{'law': 0, 'kind': 5, 'status': 6}[f]] == v for f, v in kw.items()))
    counts = {(law, k): n(law=law, kind=k, status='open') for law in LAWS for k in ('fold', 'cross')}
    held = n(status='held')
    held_where = {(r[0], r[1]) for r in ROWS if r[6] == 'held'}
    ok = (len(ROWS) == 432 and held == 12 and held_where == {('the cube law', 'merge'), ('the cube law', 'mirror')}
          and n(status='collapse') == 258 and n(status='open') == 162
          and counts == {('the cube law', 'fold'): 42, ('the cube law', 'cross'): 12,
                         ('the twin', 'fold'): 54, ('the twin', 'cross'): 54})
    return report('T1 of the %d congruences of two contexts, %d held, %d tie two loads or two letters, %d open: the cube '
                  "law's %d fold and %d cross, the twin's %d and %d (closures to 9 letters)"
                  % (len(ROWS), held, n(status='collapse'), n(status='open'), counts[('the cube law', 'fold')],
                     counts[('the cube law', 'cross')], counts[('the twin', 'fold')], counts[('the twin', 'cross')]),
                  ok)


def t2():
    rows = [r for r in ROWS if r[0] == 'the twin' and r[5] == 'cross' and r[6] == 'open']
    ok = len(rows) == 54 and all(added('the twin', tie_rule(r[1], r[2], r[3], r[4])).same('xxx', 'yyy') for r in rows)
    return report("T2 with each of the twin's %d open cross congruences the twin ties xxx ~ yyy" % len(rows), ok)


# ---- the group models
def comp(f, g):
    return tuple(f[i] for i in g)


TAU = {'x': (0, 2, 1), 'y': (2, 1, 0), 'z': (1, 0, 2)}


def fmul(u, v):
    u = list(u)
    for g, e in v:
        if u and u[-1][0] == g:
            e2 = (u[-1][1] + e) % 3
            u.pop()
            if e2:
                u.append((g, e2))
        else:
            u.append((g, e))
    return tuple(u)


def cube_value(w):
    f, s = (), (0, 1, 2)
    for a in w:
        f = fmul(f, ((s[LET.index(a)], 1),))
        s = comp(s, TAU[a])
    return len(w), f, s


def twin_value(w):
    f, s = (), (0, 1, 2)
    for a in w:
        f = fmul(f, ((LET.index(a), 1),))
        s = comp(s, TAU[a])
    return len(w), f, s


VALUE = {'the cube law': cube_value, 'the twin': twin_value}


def cubed(w):
    return ''.join(a * 3 for a in w)


def t3():
    exact = all(len({VALUE[name](w) for w in WORDS[n]}) == BASE[name].count(n)
                == len({(VALUE[name](w), BASE[name].find(n, INDEX[w])) for w in WORDS[n]})
                for name in LAWS for n in LENS)
    ok = report('T3 the two group models part the words exactly as the closures do, 1 to 9 letters', exact)
    folds = [(f, p, q) for f in ('letters', 'merge', 'mirror') for p, q, k in ties() if k == 'fold']
    image = all(VALUE[name](cubed(spell(f, p))) == VALUE[name](cubed(spell(f, q))) for name in LAWS for f, p, q in folds)
    return ok & report('T3 each law holds the cube image of each of the %d fold congruences (front and behind) with no '
                       'premise' % len(folds), image)


def colour(w):
    return len(w), sum((-1) ** i * LET.index(a) for i, a in enumerate(w)) % 3


def t4():
    hub = Law(TWIN + [('xx', 'yy', 'front')])
    rows = [r for r in ROWS if r[0] == 'the twin' and r[5] == 'fold' and r[6] == 'open']
    held = all(holds(hub, r[1], r[2], r[3], r[4]) for r in rows)
    three = [hub.count(n) for n in LENS] == [3] * len(LENS)
    ok = report("T4 the twin with the hub holds each of its %d open fold congruences, with 3 classes at 1 to 9 letters"
                % len(rows), len(rows) == 54 and held and three)
    rules = all(colour(P + 'x') == colour(Q + 'x') for P, Q, _ in CUBE + TWIN + [('xx', 'yy', '')])
    folds = all(colour(spell(f, p) + w) == colour(spell(f, q) + w) and colour(w + spell(f, p)) == colour(w + spell(f, q))
                for f in ('letters', 'merge', 'mirror') for p, q, k in ties() if k == 'fold' for w in LET)
    counts = [len({colour(w) for w in WORDS[n]}) for n in LENS]
    laws = [[BASE[name].count(n) for n in LENS] for name in LAWS]
    return ok & report('T4 the length and the colour hold both laws, the hub and every fold congruence, with %s classes '
                       'where each law has %s' % (counts, laws[0]),
                       rules and folds and counts == [3] * 5 and laws == [[3, 27, 207, 1551, 11583]] * 2)


S7 = {'x': (0, 2, 3, 4, 5, 6, 1), 'y': (1, 2, 6, 3, 5, 0, 4), 'z': (4, 2, 0, 1, 5, 3, 6)}


def s7(w):
    r = tuple(range(7))
    for a in w:
        r = comp(r, S7[a])
    return r


def t5():
    twelve = [r for r in ROWS if r[0] == 'the cube law' and r[5] == 'cross' and r[6] == 'open']
    named = sorted({(r[3], r[4]) for r in twelve}) == [('XX', 'YZ'), ('YY', 'ZX'), ('ZZ', 'XY')]
    cubes = all(added('the cube law', tie_rule('cubes', r[2], r[3], r[4])).same('x', 'y') for r in twelve)
    ok = report("T5 the cube law's %d open cross congruences, XX ~ YZ, YY ~ ZX, ZZ ~ XY at the two merges, read "
                'at the frame of the cubes tie two letters' % len(twelve), len(twelve) == 12 and named and cubes)
    group, frontier = {s7('')}, [s7('')]
    while frontier:
        frontier = [g for g in {comp(h, S7[a]) for h in frontier for a in LET} if g not in group]
        group.update(frontier)
    clauses = all(s7(P) == s7(Q) for P, Q, _ in CUBE)
    apart = len({s7(a) for a in LET}) == 3 and all(len({s7(spell(f, g)) for g in 'XYZ'}) == 3
                                                   for f in ('merge', 'mirror'))
    held = all(s7(spell(f, p)) == s7(spell(f, q)) for f in ('merge', 'mirror') for p, q in
               [('XX', 'YZ'), ('YY', 'ZX'), ('ZZ', 'XY')])
    not_cubes = all(s7(spell('cubes', p)) != s7(spell('cubes', q)) for p, q in [('XX', 'YZ'), ('YY', 'ZX'), ('ZZ', 'XY')])
    return ok & report('T5 the model in S7: order %d, the cube relations %s, the letters and the loads of the merge '
                       'merges apart %s, the twelve held at '
                       'the two merges %s and none at the cubes %s' % (len(group), clauses, apart, held, not_cubes),
                       len(group) == 5040 and clauses and apart and held and not_cubes)


if __name__ == '__main__':
    results = [t1(), t2(), t3(), t4(), t5()]
    print('ALL', all(results))
    sys.exit(0 if all(results) else 1)
