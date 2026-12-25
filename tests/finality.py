"""The eleven rules and the join at a premise of length five, in the model H (python3 -I finality.py; standard library only, with
collapse.py and cosets.py beside it).

G0 = W x| S3 is the group of Q6 modulo L, W = Z3 * Z3 * Z3 with generators a, b, c (cosets.py: the letter x is
(a, s_x), y is (b, s_y), z is (c, s_z)). K = < a, b, c | a^3, b^3, c^3, (ab)^3, (bc)^3, (ca)^3 > and H = K x| S3.
 N1 (xyz)^2 is (ac)^3 L in the group of Q6, and S3 carries (ac)^3 to conjugates of (ab)^3, (bc)^3, (ca)^3 and their
    inverses, so G0 modulo the normal closure of (xyz)^2 is H.
 N2 The vertex group <x, y | x^3, y^3, (xy)^3> of K's triangle of groups, read as the affine maps z -> w z and
    z -> w z + 1 - w over the Eisenstein integers (w a cube root of 1). Its relations hold there, so a word that is 1
    in the group is 1 there; the two constant words, (yx)^3 and (y^2 x^2)^3, are 1 in the group. So the 6-cycles of
    the link, y^f1 x^e1 y^f2 x^e2 y^f3 x^e3 = 1 with exponents 1 or 2, are the two constant ones; the pairs of exponents
    across the two edges at a flat vertex are (1, 2) and (2, 1); and no choice of the three neighbours of a triangle
    makes its three vertices flat. So the development of the triangle of groups holds no flat disk of radius two.
 N3 At length five, 696 pairs of distinct elements of Q6 are identified by lengths and vectors (G0 with X X = 1 at the
    27 words of three letters); each difference u^-1 v lies in W.
 N4 H identifies nine of them, the pairs within {zzzzz, yxzyx, xyzxy} and its two relabellings: at the six pairs with
    a fifth power u^-1 v is, in W, a conjugate of a relator of K (or of its inverse), and its images under S3 reach the
    three relators, so G0 modulo u^-1 v is H; at the three others u^-1 v is a relator of K times such a conjugate, so
    G0 modulo u^-1 v maps onto H.
 N5 The other 687 differences act nontrivially on the eight points of the projective line over F7 under some map of K
    into PSL(2, 7) (a, b, c sent to elements of order three with ab, bc, ca of order three; one image of a in each
    conjugacy class, 166 maps, a number the same at every image of a in its class), so H keeps those pairs apart: each
    acts nontrivially on the cosets of a subgroup of K of index at most eight."""
import itertools
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from collapse import BASE, W, tr   # noqa: E402
from cosets import enumerate_cosets, ev, mul, inv, strings, wact, winv, wmul   # noqa: E402

LET = 'xyz'


def report(name, ok):
    print('%s %s' % ('PASS' if ok else 'FAIL', name))
    return ok


def wpow(w, k):
    r = ()
    for _ in range(k):
        r = wmul(r, w)
    return r


AB, BC, CA = (wpow(((0, 1), (1, 1)), 3), wpow(((1, 1), (2, 1)), 3), wpow(((2, 1), (0, 1)), 3))
RELATORS = [AB, BC, CA]


def cyclic(w):
    """the cyclically reduced form of a reduced word of W"""
    w = list(w)
    while len(w) >= 2 and w[0][0] == w[-1][0]:
        e = (w[0][1] + w[-1][1]) % 3
        g = w[0][0]
        w = w[1:-1]
        if e:
            w = [(g, e)] + w
    return tuple(w)


def rotations(w):
    return {w[i:] + w[:i] for i in range(len(w))} if w else {()}


RELATOR_OF = {}
for i, r in enumerate(RELATORS):
    for rr in (r, winv(r)):
        for c in rotations(cyclic(rr)):
            RELATOR_OF[c] = i
RELATOR_CLASSES = set(RELATOR_OF)
S3 = [(0, 1, 2), (0, 2, 1), (2, 1, 0), (1, 0, 2), (1, 2, 0), (2, 0, 1)]


def conjugate_of_relator(d):
    """d is conjugate in W to a relator of K or its inverse (cyclic forms equal up to rotation)"""
    return cyclic(d) in RELATOR_CLASSES


def product_of_two(d):
    """d is a relator of K or its inverse times a conjugate of one"""
    return any(conjugate_of_relator(wmul(winv(rr), d)) for r in RELATORS for rr in (r, winv(r)))


def n1():
    g = ev('xyzxyz')
    w = g[0]
    images = all(conjugate_of_relator(wact(s, w)) for s in S3)
    return report('N1 (xyz)^2 = (ac)^3 L, and its images under S3 are conjugates of the relators of K',
                  w == wpow(((0, 1), (2, 1)), 3) and g[1] == (0, 1, 2) and g[2] == 6 and images)


def n2():
    def emul(p, q):
        return (p[0] * q[0] - p[1] * q[1], p[0] * q[1] + p[1] * q[0] - p[1] * q[1])

    def rot(k):
        r = (1, 0)
        for _ in range(k % 3):
            r = emul(r, (0, 1))
        return r

    def comp(f, g):
        return ((f[0] + g[0]) % 3, tuple(x + y for x, y in zip(emul(rot(f[0]), g[1]), f[1])))
    one = (0, (0, 0))
    X, Y = (1, (0, 0)), (1, (1, -1))

    def pw(m, e):
        r = one
        for _ in range(e):
            r = comp(r, m)
        return r
    relations = pw(comp(X, Y), 3) == one and pw(X, 3) == one and pw(Y, 3) == one
    faces = []
    for ex in itertools.product([1, 2], repeat=6):
        m = one
        for i, e in enumerate(ex):
            m = comp(m, pw(Y if i % 2 == 0 else X, e))
        if m == one:
            faces.append(ex)
    pairs = sorted({(ex[0], (3 - ex[5]) % 3) for ex in faces})
    flat = [(al, be, ga) for al, be, ga in itertools.product([1, 2], repeat=3)
            if (be, al) in pairs and (ga, be) in pairs and (al, ga) in pairs]
    return report('N2 the link 6-cycles %s, the pairs at a flat vertex %s, the choices making a triangle flat %s: no '
                  'flat disk of radius two' % (faces, pairs, flat),
                  relations and faces == [(1,) * 6, (2,) * 6] and pairs == [(1, 2), (2, 1)] and not flat)


F7 = enumerate_cosets(3, BASE + [W(X + X) for X in map(''.join, itertools.product(LET, repeat=3))])
REPS = {}
for s in strings(5):
    REPS.setdefault(ev(s), s)
PAIRS = [(u, v) for u, v in itertools.combinations(sorted(REPS.values()), 2) if tr(F7, u) == tr(F7, v)]
DIFF = {(u, v): mul(inv(ev(u)), ev(v)) for u, v in PAIRS}


def n3():
    return report('N3 %d pairs of distinct elements of Q6 of length five identified by lengths and vectors, each '
                  'difference in W' % len(PAIRS),
                  len(PAIRS) == 696 and all(d[1] == (0, 1, 2) and d[2] == 0 for d in DIFF.values()))


def relabel(w, p):
    return w.translate(str.maketrans(LET, p))


def n4():
    nine = []
    for p in ('xyz', 'yzx', 'zxy'):
        trio = [ev(relabel(w, p)) for w in ('zzzzz', 'yxzyx', 'xyzxy')]
        nine += [frozenset((REPS[a], REPS[b])) for a, b in itertools.combinations(trio, 2)]
    one = [k for k, d in DIFF.items() if conjugate_of_relator(d[0])]
    two = [k for k, d in DIFF.items() if k not in one and product_of_two(d[0])]
    fifth = [k for k in one if any(a * 5 in k[0] + ' ' + k[1] for a in LET)]
    reach = all({RELATOR_OF[cyclic(wact(s, DIFF[k][0]))] for s in S3} == {0, 1, 2} for k in one)
    ok = (len(one) == 6 and len(two) == 3 and len(fifth) == 6 and reach
          and {frozenset(k) for k in one + two} == set(nine) and len(set(nine)) == 9)
    return report('N4 in W, %d differences are conjugates of a relator of K (the pairs with a fifth power), whose images '
                  'under S3 reach the three relators, and %d a relator times such a conjugate: the pairs within {zzzzz, '
                  'yxzyx, xyzxy} and its relabellings' % (len(one), len(two)), ok), set(nine)


def n5(nine):
    def pmul(p, q):          # p then q
        return tuple(q[p[i]] for i in range(len(p)))
    e = tuple(range(8))

    def pinv(p):
        return tuple(sorted(range(8), key=lambda i: p[i]))

    def ppow(p, k):
        r = e
        for _ in range(k):
            r = pmul(r, p)
        return r

    def mobius(a, b, c, d):
        def f(z):
            if z == 7:
                return 7 if c == 0 else a * pow(c, -1, 7) % 7
            den = (c * z + d) % 7
            return 7 if den == 0 else (a * z + b) * pow(den, -1, 7) % 7
        return tuple(f(z) for z in range(8))
    gens = [mobius(1, 1, 0, 1), mobius(0, 6, 1, 0)]
    group, frontier = {e}, [e]
    while frontier:
        frontier = [x for x in {pmul(a, g) for a in frontier for g in gens} if x not in group]
        group.update(frontier)
    order3 = [g for g in group if g != e and ppow(g, 3) == e]
    classes, seen = [], set()
    for g in order3:
        if g not in seen:
            classes.append(g)
            for h in group:
                seen.add(pmul(pmul(pinv(h), g), h))
    maps = [(A, B, C) for A in classes for B in order3 if ppow(pmul(A, B), 3) == e
            for C in order3 if ppow(pmul(B, C), 3) == e and ppow(pmul(C, A), 3) == e]

    def image(w, m):
        r = e
        for g, k in w:
            r = pmul(r, ppow(m[g], k))
        return r
    rest = [k for k in PAIRS if frozenset(k) not in nine]
    apart = all(any(image(DIFF[k][0], m) != e for m in maps) for k in rest)
    trivial = all(image(DIFF[k][0], m) == e for k in PAIRS if frozenset(k) in nine for m in maps)
    return report('N5 the other %d differences act nontrivially on the projective line over F7 under one of %d maps of '
                  'K into PSL(2, 7) (a group of order %d)' % (len(rest), len(maps), len(group)),
                  len(group) == 168 and len(maps) == 166 and len(rest) == 687 and apart and trivial)


if __name__ == '__main__':
    results = [n1(), n2(), n3()]
    ok4, NINE = n4()
    results += [ok4, n5(NINE)]
    print('ALL', all(results))
    sys.exit(0 if all(results) else 1)
