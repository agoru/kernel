"""Reflections, bonds and layouts, read in the group of Q6 and in permutation models (python3 -I reflections.py;
standard library only).

A reflection is a word whose square is a power of L; the bond of two reflections is the order of their product
modulo L, 0 when it is infinite: no finite bond. A finite order modulo L divides 18 (g^6 lies in W, and an element of
finite order of the free product W lies in a conjugate of a factor, of order 3), so no power up to the 18th a power of
L makes the order infinite. The group of Q6 is the model of the library `cosets.py`;
modulo L it is G0 = W x| S3, W = Z3 * Z3 * Z3. A coset g S3 is named by the free-product part of g, and an element
(w, s) sends the coset of v to that of w s(v); the TriStars of a reflection are the cosets it fixes, three of them.
 R1 Each cube q^3 has six neighbours of bond 3, q^j p^3 q^-j (p another letter, j = 0, 1, 2), two at each of its
    three TriStars; the two at one TriStar have bond 3, the others no finite bond.
 R2 The reflections of odd count up to 9 are 159 elements modulo L, each with three TriStars; two of them have bond 3
    exactly when they share a TriStar and no finite bond otherwise: 189 pairs of bond 3. The bond-3 graph has no
    induced cycle of 4, 5 or 6 reflections.
 R3 Every tree of the list below is laid out, one reflection per node, built load by load from x^3, each node's
    neighbours at its unused TriStars: bond 3 on every edge and no finite bond off the edges (the trees with at most
    three neighbours at a node: A1..A8, D4..D8, E6, E7, E8, the affine E6, E7, E8, D5..D8, T(2,3,7), T(3,3,4),
    T(2,4,5)). A neighbour's cube is the first letter of y, z, x other than its node's: one layout, a witness.
 R4 The layout of D4 at two letters: centre x^3, loads y^3, x^2 y^3 x^4, x^4 y^3 x^2; bond 3 at the three edges and no
    finite bond between loads; conjugation by x^2 keeps the centre and turns the loads, modulo L.
 R5 A model of the eleven rules in S7: x = (1 3 6 7 4 5), y = (2 4 5 7 3 6), z = (1 4 5 2 3 6) hold the six cube
    clauses and generate S7; the words of each odd count from 13 on are the 2520 odd permutations. r1 = (1 2),
    r2 = (2 3), r3 = (1 2)(3 4)(6 7) are three such words with the relations of the Coxeter group B3 (squares 1, bonds
    3, 4, 2) and generate a group of order 48, the order of B3 (coset enumeration of its presentation): the model
    holds type B3.
 R6 The simplex gluing on n = 4, 5, 6 indices: its loads (the transpositions of S_n) read as (g_l^-1, l, 1) in
    (Z3^{*N} x| S_n) x Z, N = n(n-1)/2, hold the cube clause m l^3 = l^3 (l m l) at every ordered pair and l^6 = m^6.
    The cubes generate, modulo L, a group of order n!; the bond of two cubes is 3 at loads sharing an index and 2 at a
    far pair. Inside the gluing on each four indices, that of a tetrahedral assembly, k^3 m l^3 ~ k^3 l^3 m at each
    far pair (l, m) and each load k crossing both, by the clauses of the TriStars alone in nine steps and no fewer.
    Tying the cubes of one far pair ties the normal closure of l m in S_n: the loads fall into 3 classes of 2 (one
    TriStar) at n = 4 and into one class at n = 5, 6.
 R7 Two quotient graphs of the tree, read on the cosets in G0 of a normal subgroup of G0+ = <t> * <c>, t = x^3 y^3 and
    c = x^2. In PSL(2,7) on seven points, with t c of order 4 and t^-1 c of order 7, the letters generate 56448
    permutations of 14 points, and three conjugates of x^3 written there have the relations of B3 and generate 48. In
    A5, with t c of order 5, they generate 120 permutations of 10 points; the cosets of <t> and of <c> are named by
    the cosets of <t>, so the quotient graph is the double of a graph on 20 vertices, connected, of degree three, whose
    12 pentagons have two at each edge: the dodecahedron. Of the pairs of elements of S5, 120 are the images of x and
    y under a map of G0 onto S5, and they are one class under conjugation; the group on 10 points is this S5, since the
    two beside each other generate 120 permutations.
Exit 1 on a FAIL; the last line is ALL True or ALL False."""
import itertools
import os
import sys
from collections import deque

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cosets import (ev, mul, frame, frame_order, wmul, wact, enumerate_cosets, certify, word,   # noqa: E402
                    LETTERS as LET)

RESULTS = []


def check(name, ok, detail=''):
    RESULTS.append(bool(ok))
    print('%s %s%s' % ('PASS' if ok else 'FAIL', name, (': ' + detail) if detail else ''))


def coword(g):
    """g g* is a power of L: each letter of g to the fifth, in reverse order"""
    return ''.join(c * 5 for c in reversed(g))


def refl(g, q):
    return g + q * 3 + coword(g)


def bond(a, b):
    return frame_order(mul(a, b))


def frames(r):
    """the cosets of S3 that r fixes, named by their free-product part: candidates are the prefixes of r's
    free-product part, each followed by any one syllable"""
    w, s = r[0], r[1]
    cands = set()
    for k in range(len(w) + 1):
        pre = w[:k]
        cands.add(pre)
        if k < len(w) and w[k][1] == 2:
            cands.add(pre + ((w[k][0], 1),))
        for i in range(3):
            for e in (1, 2):
                cands.add(wmul(pre, ((i, e),)))
    return frozenset(v for v in cands if wmul(w, wact(s, v)) == v)


# R1 ---------------------------------------------------------------------------------------------------------------
r1 = True
for q in LET:
    c = ev(q * 3)
    nb = [(j, ev(refl(q * j, p))) for j in range(3) for p in LET if p != q]
    r1 &= all(frame_order(x) == 2 and bond(c, x) == 3 for _, x in nb)
    r1 &= len({frame(x) for _, x in nb}) == 6
    r1 &= all(bond(x, y) == (3 if j1 == j2 else 0) for (j1, x), (j2, y) in itertools.combinations(nb, 2))
check('R1 each cube has six bond-3 neighbours, two at each TriStar, bonded at one TriStar and unbonded across', r1)

# R2 ---------------------------------------------------------------------------------------------------------------
lev = {1: {ev(q): q for q in LET}}
for n in range(2, 10):
    lev[n] = {}
    for x, w in lev[n - 1].items():
        for q in LET:
            lev[n].setdefault(mul(x, ev(q)), w + q)
R = {}
for n in lev:
    if n % 2:
        for x in lev[n]:
            if frame_order(x) == 2:
                R.setdefault(frame(x), x)
R = list(R.values())
FR = [frames(x) for x in R]
adj = {i: set() for i in range(len(R))}
rule = all(len(f) == 3 for f in FR)
for i, j in itertools.combinations(range(len(R)), 2):
    b = bond(R[i], R[j])
    rule &= b == (3 if FR[i] & FR[j] else 0)
    if b == 3:
        adj[i].add(j)
        adj[j].add(i)


def induced_cycles(k):
    count = 0

    def ext(path):
        nonlocal count
        m = len(path)
        if m == k:
            count += 1
            return
        for j in adj[path[-1]]:
            if j <= path[0] or j in path or any(j in adj[p] for p in path[1:-1]):
                continue
            if (j in adj[path[0]]) != (m == k - 1):
                continue
            ext(path + [j])
    for i in range(len(R)):
        ext([i])
    return count // 2


npairs = sum(len(a) for a in adj.values()) // 2
cyc = [induced_cycles(k) for k in (4, 5, 6)]
check('R2 %d reflections to count 9, three TriStars each; bond 3 exactly at a shared TriStar, else none; %d bond-3 pairs; '
      'induced cycles of 4, 5, 6: %s' % (len(R), npairs, cyc), len(R) == 159 and rule and npairs == 189
      and cyc == [0, 0, 0])


# R3 ---------------------------------------------------------------------------------------------------------------
def chain(n):
    return {i: [j for j in (i - 1, i + 1) if 0 <= j < n] for i in range(n)}


def star(p, q, r):
    a, nid = {0: []}, 1
    for load in (p, q, r):
        prev = 0
        for _ in range(load - 1):
            a[nid] = [prev]
            a[prev].append(nid)
            prev = nid
            nid += 1
    return a


def dtilde(n):
    a = chain(n - 3)
    for end in (0, n - 4):
        for _ in range(2):
            k = len(a)
            a[k] = [end]
            a[end] = a[end] + [k]
    return a


TREES = [('A%d' % n, chain(n)) for n in range(1, 9)] + [('D%d' % n, star(2, 2, n - 2)) for n in range(4, 9)]
TREES += [('E6', star(2, 3, 3)), ('E7', star(2, 3, 4)), ('E8', star(2, 3, 5))]
TREES += [('affine E6', star(3, 3, 3)), ('affine E7', star(2, 4, 4)), ('affine E8', star(2, 3, 6))]
TREES += [('affine D%d' % n, dtilde(n)) for n in range(5, 9)]
TREES += [('T(2,3,7)', star(2, 3, 7)), ('T(3,3,4)', star(3, 3, 4)), ('T(2,4,5)', star(2, 4, 5))]
ORDER = 'yzx'


def layout(a):
    pos = {0: ('', 'x', None)}
    todo, seen = deque([0]), {0}
    while todo:
        v = todo.popleft()
        g, q, used = pos[v]
        free = [j for j in range(3) if j != used]
        kids = [u for u in a[v] if u not in seen]
        if len(kids) > len(free):
            return None
        for u, j in zip(kids, free):
            p = [c for c in ORDER if c != q][0]
            pos[u] = (g + q * j, p, 0)
            seen.add(u)
            todo.append(u)
    return {v: refl(g, q) for v, (g, q, _) in pos.items()}


bad = []
for name, a in TREES:
    words = layout(a)
    X = {v: ev(w) for v, w in words.items()}
    edges = {(min(u, v), max(u, v)) for u in a for v in a[u]}
    ok = all(frame_order(x) == 2 for x in X.values()) and len({frame(x) for x in X.values()}) == len(X)
    ok &= all(bond(X[u], X[v]) == (3 if (u, v) in edges else 0) for u, v in itertools.combinations(sorted(X), 2))
    if not ok:
        bad.append(name)
check('R3 the %d trees laid out with bond 3 on the edges and no finite bond off them' % len(TREES), not bad,
      'failed: %s' % bad if bad else '')

# R4 ---------------------------------------------------------------------------------------------------------------
b, a0, a2, a4 = ev('xxx'), ev('yyy'), ev('xx' + 'yyy' + 'xxxx'), ev('xxxx' + 'yyy' + 'xx')
turn = lambda g: mul(ev('xx'), g, ev('xxxx'))
check('R4 the D4 layout: bonds 3 to the centre, none between loads; x^2 keeps the centre and turns the loads',
      [bond(b, v) for v in (a0, a2, a4)] == [3, 3, 3] and [bond(u, v) for u, v in ((a0, a2), (a0, a4), (a2, a4))]
      == [0, 0, 0] and frame(turn(b)) == frame(b) and frame(turn(a0)) == frame(a2) and frame(turn(a2)) == frame(a4)
      and frame(turn(a4)) == frame(a0))


# R5 ---------------------------------------------------------------------------------------------------------------
def perm(cycles, n=7):
    p = list(range(n))
    for c in cycles:
        for i, a in enumerate(c):
            p[a - 1] = c[(i + 1) % len(c)] - 1
    return tuple(p)


def pm(a, b):
    """a then b"""
    return tuple(b[a[i]] for i in range(len(a)))


def sign(p):
    s, seen = 1, set()
    for i in range(len(p)):
        if i in seen:
            continue
        j, k = i, 0
        while j not in seen:
            seen.add(j)
            j = p[j]
            k += 1
        s *= (-1) ** (k - 1)
    return s


def generated(gens):
    e = tuple(range(len(gens[0])))
    seen, todo = {e}, [e]
    while todo:
        g = todo.pop()
        for s in gens:
            h = pm(g, s)
            if h not in seen:
                seen.add(h)
                todo.append(h)
    return seen


def order7(p):
    e, k, h = tuple(range(7)), 1, p
    while h != e:
        h, k = pm(h, p), k + 1
    return k


L7 = {'x': perm([(1, 3, 6, 7, 4, 5)]), 'y': perm([(2, 4, 5, 7, 3, 6)]), 'z': perm([(1, 4, 5, 2, 3, 6)])}
cub = lambda a: pm(pm(L7[a], L7[a]), L7[a])
tauv = lambda a, b: [c for c in LET if c not in (a, b)][0]
clauses7 = all(pm(L7[b_], cub(a)) == pm(cub(a), L7[tauv(a, b_)]) for a in LET for b_ in LET if a != b_)
S7 = generated(list(L7.values()))
two = {pm(L7[a], L7[c]) for a in LET for c in LET}
levels, cur, n = {}, set(L7.values()), 1
while n < 17:
    levels[n] = cur
    cur = {pm(g, t) for g in cur for t in two}
    n += 2
oddp = {p for p in S7 if sign(p) == -1}
first = min(k for k in levels if levels[k] == oddp)
r1, r2, r3 = perm([(1, 2)]), perm([(2, 3)]), perm([(1, 2), (3, 4), (6, 7)])
e7 = tuple(range(7))
B3 = generated([r1, r2, r3])
rel_ok = all(pm(r, r) == e7 for r in (r1, r2, r3)) and [order7(pm(r1, r2)), order7(pm(r2, r3)), order7(pm(r1, r3))] \
    == [3, 4, 2]
pres = [word(t, 'abc') for t in ('aa', 'bb', 'cc', 'ababab', 'bcbcbcbc', 'acac')]
tabB3 = enumerate_cosets(3, pres)
check('R5 the S7 model: the clauses hold, the letters generate S7, the odd count %d on reaches the 2520 odd '
      'permutations; r1, r2, r3 there with the relations of B3, generating %d elements; B3 has order %d'
      % (first, len(B3), len(tabB3)), clauses7 and len(S7) == 5040 and len(oddp) == 2520 and first == 13
      and all(r in levels[13] for r in (r1, r2, r3)) and rel_ok and len(B3) == 48 and certify(tabB3, pres)
      and len(tabB3) == 48 and all(levels[k] == oddp for k in levels if k >= 13))


# R6 ---------------------------------------------------------------------------------------------------------------
class Simplex:
    """(Z3^{*N} x| S_n) x Z, the load l read as ((l, 2), t_l, 1)"""

    def __init__(self, n):
        self.n = n
        self.loads = [(i, j) for i in range(n) for j in range(i + 1, n)]
        self.e = tuple(range(n))

    def tr(self, load):
        p = list(range(self.n))
        p[load[0]], p[load[1]] = load[1], load[0]
        return tuple(p)

    def act(self, p, load):
        i, j = p[load[0]], p[load[1]]
        return (i, j) if i < j else (j, i)

    def mul(self, a, b):
        (x, p, k), (y, q, m) = a, b
        out = list(x)
        for load, e in ((self.act(p, l), e) for l, e in y):
            if out and out[-1][0] == load:
                f = (out[-1][1] + e) % 3
                out.pop()
                if f:
                    out.append((load, f))
            else:
                out.append((load, e))
        return (tuple(out), tuple(p[q[i]] for i in range(self.n)), k + m)

    def word(self, ls):
        g = ((), self.e, 0)
        for l in ls:
            g = self.mul(g, (((l, 2),), self.tr(l), 1))
        return g


def tau_load(sh, l, m):
    return sh.act(sh.tr(l), m)


def far(l, m):
    return not set(l) & set(m)


def string_steps(sh):
    loads = sh.loads
    rules = {}
    for l, m in itertools.permutations(loads, 2):
        if not far(l, m):
            a, b = (m, l, l, l), (l, l, l, tau_load(sh, l, m))
            rules[a], rules[b] = b, a

    def moves(s):
        for i in range(len(s) - 3):
            r = rules.get(s[i:i + 4])
            if r:
                yield s[:i] + r + s[i + 4:]

    def dist(a, b, cap=12):
        fa, fb, qa, qb = {a: 0}, {b: 0}, deque([a]), deque([b])
        while qa and qb:
            for qu, f, g in ((qa, fa, fb), (qb, fb, fa)):
                for _ in range(len(qu)):
                    s = qu.popleft()
                    for t in moves(s):
                        if t in g:
                            return f[s] + 1 + g[t]
                        if t not in f:
                            f[t] = f[s] + 1
                            if f[t] <= cap // 2:
                                qu.append(t)
        return None
    found = set()
    for l, m in itertools.permutations(loads, 2):
        if far(l, m):
            for k in loads:
                if set(k) & set(l) and set(k) & set(m):
                    found.add(dist((k, k, k, m, l, l, l), (k, k, k, l, l, l, m)))
    return found


def fold_classes(n):
    sh = Simplex(n)
    gens = [sh.tr(l) for l in sh.loads]
    G = generated(gens)
    seed = pm(sh.tr((0, 1)), sh.tr((2, 3)))
    inv = {g: next(h for h in G if pm(g, h) == sh.e) for g in G}
    normal, todo = {sh.e, seed}, [seed]
    while todo:
        x = todo.pop()
        for g in gens:
            for y in [pm(pm(inv[g], x), g)] + [pm(x, z) for z in list(normal)]:
                if y not in normal:
                    normal.add(y)
                    todo.append(y)
    classes = []
    for l in sh.loads:
        for c in classes:
            if pm(sh.tr(l), inv[sh.tr(c[0])]) in normal:
                c.append(l)
                break
        else:
            classes.append([l])
    return sorted(len(c) for c in classes)


expect_fold = {4: [2, 2, 2], 5: [10], 6: [15]}
fact = {4: 24, 5: 120, 6: 720}
for n in (4, 5, 6):
    sh = Simplex(n)
    loads = sh.loads
    ok = all(sh.word([m, l, l, l]) == sh.word([l, l, l, tau_load(sh, l, m)]) for l, m in itertools.permutations(loads, 2))
    ok &= all(sh.word([l] * 6) == sh.word([m] * 6) for l, m in itertools.combinations(loads, 2))
    cube = {l: sh.word([l, l, l]) for l in loads}

    def order_mod_lap(g):
        h, k = g, 1
        while not (h[0] == () and h[1] == sh.e and h[2] % 6 == 0):
            h, k = sh.mul(h, g), k + 1
        return k
    bonds_ok = all(order_mod_lap(sh.mul(cube[l], cube[m])) == (2 if far(l, m) else 3)
                   for l, m in itertools.combinations(loads, 2))
    start = ((), sh.e, 0)
    seen, fr = {start}, [start]
    while fr:
        nxt = []
        for g in fr:
            for l in loads:
                h = sh.mul(g, cube[l])
                h = (h[0], h[1], h[2] % 6)
                if h[0] == () and h not in seen:
                    seen.add(h)
                    nxt.append(h)
        fr = nxt
    steps = string_steps(sh)
    folds = fold_classes(n)
    check('R6 n = %d: clauses and l^6 = m^6 hold; the cubes modulo L a group of order %d; bonds 3 and 2; the far bond '
          'in %s steps; loads after the fold %s' % (n, len(seen), sorted(steps), folds),
          ok and bonds_ok and len(seen) == fact[n] and steps == {9} and folds == expect_fold[n])


# R7 ---------------------------------------------------------------------------------------------------------------
def inv(p):
    q = [0] * len(p)
    for i, j in enumerate(p):
        q[j] = i
    return tuple(q)


def porder(p):
    k, h = 1, p
    while h != tuple(range(len(p))):
        h, k = pm(h, p), k + 1
    return k


def conj(g, p):
    return pm(pm(g, p), inv(g))


def cube_of(p):
    return pm(pm(p, p), p)


def letters_of(t, c):
    """x, y, z on two copies of the points, from t = x^3 y^3 and c = x^2 on one: x^3 exchanges the copies, keeps c and
    inverts t"""
    n = len(t)
    two = lambda p, q: tuple(p) + tuple(n + i for i in q)
    turn, step, flip = two(t, inv(t)), two(c, c), tuple(range(n, 2 * n)) + tuple(range(n))
    x = pm(flip, inv(step))
    return {'x': x, 'y': conj(turn, x), 'z': conj(inv(turn), x)}, turn, step


def holds_g0(m):
    """the six clauses and x^6 = 1 at three permutations"""
    e = tuple(range(len(m['x'])))
    return all(pm(cube_of(p), cube_of(p)) == e for p in m.values()) and all(
        pm(m[b_], cube_of(m[a])) == pm(cube_of(m[a]), m[tauv(a, b_)]) for a in LET for b_ in LET if a != b_)


def coxeter(rs, bonds):
    e = tuple(range(len(rs[0])))
    return all(pm(r, r) == e for r in rs) and [porder(pm(a, b)) for a, b in itertools.combinations(rs, 2)] == bonds


def value(m, w):
    g = tuple(range(len(m['x'])))
    for q in w:
        g = pm(g, m[q])
    return g


t4, c4 = perm([(1, 5, 4), (3, 7, 6)]), perm([(1, 7, 3), (2, 6, 4)])
m4, turn4, step4 = letters_of(t4, c4)
mirrors4 = [conj(value(m4, g), cube_of(m4['x'])) for g in ('', 'yy', 'yzxy')]
size4 = len(generated(list(m4.values())))
check('R7 PSL(2,7): t c and t^-1 c of orders %d and %d; %d permutations of 14 points; three reflections with the '
      'relations of B3 generating %d' % (porder(pm(t4, c4)), porder(pm(inv(t4), c4)), size4, len(generated(mirrors4))),
      holds_g0(m4) and len(generated([t4, c4])) == 168 and size4 == 56448
      and [porder(pm(t4, c4)), porder(pm(inv(t4), c4))] == [4, 7]
      and turn4 == pm(cube_of(m4['x']), cube_of(m4['y'])) and step4 == pm(m4['x'], m4['x'])
      and coxeter(mirrors4, [3, 2, 4]) and len(generated(mirrors4)) == 48)

t5, c5, u5 = perm([(1, 2, 3)], 5), perm([(3, 4, 5)], 5), perm([(1, 4), (2, 5)], 5)
m5, turn5, step5 = letters_of(t5, c5)
A5 = generated([t5, c5])


def vertex(g):
    """the coset <t>g; the coset <c>g is named by <t>ug, since u<t>u^-1 = <c>"""
    return frozenset((g, pm(t5, g), pm(pm(t5, t5), g)))


edges = {frozenset((vertex(g), vertex(pm(u5, g)))) for g in A5}
near = {v: {w for e in edges if v in e for w in e if w != v} for v in map(vertex, A5)}
reached, todo = {vertex(t5)}, [vertex(t5)]
while todo:
    for w in near[todo.pop()] - reached:
        reached.add(w)
        todo.append(w)
pentagons = {frozenset(map(frozenset, ((a, b), (b, c), (c, d), (d, e), (e, a))))
             for a in near for b in near[a] for c in near[b] - {a} for d in near[c] - {a, b}
             for e in (near[d] & near[a]) - {b, c}}
S5 = list(itertools.permutations(range(5)))
six = [p for p in S5 if porder(p) in (1, 2, 3, 6)]
maps = {(p, q) for p in six for q in six
        for m in [{'x': p, 'y': q, 'z': pm(pm(cube_of(p), q), cube_of(p))}]
        if holds_g0(m) and len(generated(list(m.values()))) == 120}
p5, q5 = sorted(maps)[0]
check('R7 A5: t c of order %d; %d permutations of 10 points; the quotient graph the double of a graph of %d vertices, %d '
      'edges and %d pentagons; %d maps of G0 onto S5, one class'
      % (porder(pm(t5, c5)), len(generated(list(m5.values()))), len(near), len(edges), len(pentagons), len(maps)),
      holds_g0(m5) and len(A5) == 60 and porder(pm(t5, c5)) == 5 and len(generated(list(m5.values()))) == 120
      and turn5 == pm(cube_of(m5['x']), cube_of(m5['y'])) and step5 == pm(m5['x'], m5['x'])
      and conj(u5, t5) == c5 and pm(u5, u5) == tuple(range(5))
      and len(near) == 20 and all(len(w) == 3 for w in near.values()) and len(edges) == 30 and len(reached) == 20
      and len(pentagons) == 12 and all(sum(e in f for f in pentagons) == 2 for e in edges)
      and len(maps) == 120 and {(conj(g, p5), conj(g, q5)) for g in S5} == maps
      and len(generated([a + tuple(10 + i for i in b_) for a, b_ in ((m5['x'], p5), (m5['y'], q5))])) == 120)

ok = all(RESULTS)
print('ALL', ok)
sys.exit(0 if ok else 1)
