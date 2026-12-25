"""Finite models of the eleven rules, read against the join, the power maps and reading
backwards (python3 -I joinmodels.py; standard library only).

A group model: the letters x, y, z are three elements of a finite group holding the six cube clauses
b aaa = aaa tau_a(b); a word is read as the product of its letters beside its length, and two words are congruent
when they have one length and one value. A group holds compatibility, the Euclidean rule, associativity and the two
cancellations, so a group model holds the eleven rules. Permutations act on the right here: the
value of a word is the composite of its letters' permutations, the first letter first. The fibre of a length n is the
set of values of the words of n letters.
 J1 The permutation models of nine, 24 and seven points (groups of orders 162, 1008, 5040) hold the clauses, keep the
    letters apart, and fail the join at lengths of at most nine: [u a u] = [v b v] and [a a a] = [b b b] with u, v
    of one fibre apart.
 J2 PSL(2,p), p = 11, 13, 23, 37, 47: the first model in the order of the elements (a letter of order 6, and the
    two others found from it) holds the clauses with the letters apart, and the cube map is not one to one on one
    of the fibres of odd length at most nine (so the join fails there). The first model is a witness; the fibre
    sizes checked are facts of it.
 J3 SL(2,11): a model with letters of order 12, the first in the same order, a witness, holds the clauses, the letters
    apart, and the join fails on a fibre of length at most nine.
 J4 PGammaL(2,8) on the nine points of the projective line over F8: the models with the first letter running over
    one element of each conjugacy class; twelve of them generate the group (order 1512). In each, reading backwards
    does not reflect congruences (two words apart whose reversals are congruent, at length five), the cancellation
    at s_k (s_k(u) ~ s_k(v) gives u ~ v at one length) fails at every k = 3, 5 modulo 6 up to 23 and holds at
    k = 1 modulo 6 up to 19 (lengths 1, 3, 5), and the join fails.
 J5 In the group of Q6 the cancellation at s_k holds at k = 1, 5 modulo 6 and fails at k = 3 modulo 6 (k = 1 to 23,
    lengths 1, 3, 5); s_3(xxz) = s_3(xyx) there, and xxz, xyx are apart in the model of 162 elements (lengths and
    vectors).
 J6 The models of 18, 54 and 162 elements (the heap, the quotient of order 54, lengths and vectors) hold the join on
    the fibres of odd length up to nine, and keep their congruences read backwards: at each length up to 7, two words
    are congruent exactly when their reversals are.
 J7 The heap beside the length modulo 5 (the product of the letters' transpositions and the length modulo 5) holds
    the eleven rules and the join with the letters apart, and s_5(x) and s_5(xxx) are congruent there while x and xxx are apart.
Exit 1 on a FAIL; the last line is ALL True or ALL False."""
import itertools
import sys

RESULTS = []
LET = 'xyz'


def check(name, ok, detail=''):
    RESULTS.append(bool(ok))
    print('%s %s%s' % ('PASS' if ok else 'FAIL', name, (': ' + detail) if detail else ''))


def strings(n):
    return (''.join(t) for t in itertools.product(LET, repeat=n))


def other(a, b):
    return [c for c in LET if c not in (a, b)][0]


class Model:
    """a group model by its multiplication and the values of the three letters"""

    def __init__(self, mul, one, letters):
        self.mul, self.one, self.L = mul, one, letters

    def val(self, w):
        g = self.one
        for c in w:
            g = self.mul(g, self.L[c])
        return g

    def power(self, g, k):
        r = self.one
        for _ in range(k):
            r = self.mul(r, g)
        return r

    def clauses(self):
        cube = {a: self.power(self.L[a], 3) for a in LET}
        return all(self.mul(self.L[b], cube[a]) == self.mul(cube[a], self.L[other(a, b)])
                   for a in LET for b in LET if a != b)

    def apart(self):
        return len(set(self.L.values())) == 3

    def fibres(self, nmax):
        F = {1: set(self.L.values())}
        two = {self.mul(self.L[a], self.L[b]) for a in LET for b in LET}
        for n in range(3, nmax + 1, 2):
            F[n] = {self.mul(g, t) for g in F[n - 2] for t in two}
        return F

    def join_fails(self, nmax=9):
        """the first (|u|, |a|) with [u a u] = [v b v], [a a a] = [b b b], u != v in one fibre"""
        F = self.fibres(nmax)
        for nu in range(1, nmax + 1, 2):
            for na in range(1, nmax + 1, 2):
                seen = {}
                for u in F[nu]:
                    for a in F[na]:
                        k = (self.mul(self.mul(u, a), u), self.power(a, 3))
                        if k in seen and seen[k] != u:
                            return (nu, na)
                        seen.setdefault(k, u)
        return None

    def cube_fails(self, nmax=9):
        F = self.fibres(nmax)
        for n in range(1, nmax + 1, 2):
            if len({self.power(g, 3) for g in F[n]}) < len(F[n]):
                return n
        return None

    def val_sigma(self, w, k):
        """the value of s_k(w), each letter to its k-th power"""
        pw = {c: self.power(self.L[c], k) for c in LET}
        g = self.one
        for c in w:
            g = self.mul(g, pw[c])
        return g

    def pull_fails(self, f, lengths=(1, 3, 5)):
        """two words of one length apart whose images under f (a word to a value) are congruent"""
        for n in lengths:
            img = {}
            for w in strings(n):
                k = f(w)
                if k in img and self.val(img[k]) != self.val(w):
                    return (img[k], w)
                img.setdefault(k, w)
        return None


def pmul(p, q):
    """p, then q"""
    return tuple(q[i] for i in p)


def perm_model(perms):
    n = len(next(iter(perms.values())))
    return Model(pmul, tuple(range(n)), perms)


def gap_perms(lists, names='yzx'):
    """images 1-based, in the order of the names"""
    return {c: tuple(i - 1 for i in img) for c, img in zip(names, lists)}


F7 = gap_perms([[2, 6, 1, 11, 4, 16, 20, 18, 3, 22, 23, 24, 19, 5, 26, 9, 14, 8, 7, 10, 15, 13, 17, 25, 21, 12, 27],
                [4, 7, 2, 12, 1, 17, 21, 22, 18, 3, 25, 27, 26, 19, 5, 16, 20, 6, 8, 23, 24, 11, 9, 10, 14, 13, 15],
                [1, 8, 4, 13, 2, 9, 14, 3, 22, 18, 10, 15, 5, 26, 19, 17, 21, 7, 6, 25, 27, 12, 16, 23, 20, 11, 24]])
BR = gap_perms([[2, 6, 1, 4, 5, 9, 7, 3, 8], [4, 2, 3, 6, 1, 7, 8, 5, 9], [1, 5, 7, 3, 9, 6, 2, 8, 4]])
BOT = gap_perms([[2, 6, 1, 5, 4, 9, 7, 3, 8], [4, 3, 2, 8, 1, 5, 6, 7, 9], [1, 7, 4, 9, 2, 8, 3, 6, 5]])
SQ = gap_perms([[2, 5, 1, 6, 4, 3], [3, 6, 5, 1, 2, 4], [4, 1, 6, 5, 3, 2]])
MID = gap_perms([[2, 6, 1, 15, 19, 18, 17, 5, 23, 10, 3, 12, 4, 22, 13, 21, 14, 11, 24, 20, 7, 16, 8, 9],
                 [4, 7, 12, 16, 1, 21, 8, 2, 20, 11, 5, 24, 3, 14, 9, 10, 23, 18, 19, 22, 15, 6, 13, 17],
                 [1, 9, 14, 17, 20, 12, 3, 16, 18, 2, 22, 8, 6, 15, 5, 19, 10, 4, 13, 7, 21, 24, 23, 11]])
E7 = gap_perms([[1, 5, 6, 3, 7, 2, 4], [2, 5, 1, 3, 6, 4, 7], [4, 5, 7, 3, 1, 6, 2]])


def group_order(m):
    seen, todo = {m.one}, [m.one]
    while todo:
        g = todo.pop()
        for h in m.L.values():
            k = m.mul(g, h)
            if k not in seen:
                seen.add(k)
                todo.append(k)
    return len(seen)


# J1 ---------------------------------------------------------------------------------------------------------------
for name, P, pts, order in (('nine points', BR, 9, 162), ('24 points', MID, 24, 1008), ('seven points', E7, 7, 5040)):
    m = perm_model(P)
    jf = m.join_fails()
    check('J1 %s, order %d: clauses, letters apart, the join fails at (|u|, |a|) = %s' % (name, order, jf),
          m.clauses() and m.apart() and group_order(m) == order and len(P['x']) == pts and jf is not None)


# J2 ---------------------------------------------------------------------------------------------------------------
def psl(p):
    def norm(m):
        a, b, c, d = (v % p for v in m)
        return min((a, b, c, d), tuple((-v) % p for v in (a, b, c, d)))

    def mul(m, n):
        a, b, c, d = m
        e, f, g, h = n
        return norm((a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h))
    G = set()
    for a in range(p):
        for b in range(p):
            for c in range(p):
                if a:
                    G.add(norm((a, b, c, (1 + b * c) * pow(a, -1, p))))
                elif (-b * c) % p == 1:
                    for d in range(p):
                        G.add(norm((a, b, c, d)))
    return sorted(G), mul, norm((1, 0, 0, 1))


def first_model(G, mul, one, letter_order):
    def pw(g, k):
        r = one
        for _ in range(k):
            r = mul(r, g)
        return r

    def order(g):
        k, r = 1, g
        while r != one:
            r, k = mul(r, g), k + 1
        return k
    for t in G:
        if order(t) != letter_order:
            continue
        t3, t3i = pw(t, 3), pw(t, letter_order - 3)
        for f in G:
            b = mul(mul(t3i, f), t3)
            m = Model(mul, one, {'x': t, 'y': f, 'z': b})
            if m.apart() and m.clauses():
                return m
    return None


EXPECT_PSL = {11: 3, 13: 5, 23: 7, 37: 7, 47: 5}
for p in (11, 13, 23, 37, 47):
    G, mul, one = psl(p)
    m = first_model(G, mul, one, 6)
    n = m.cube_fails() if m else None
    check('J2 PSL(2,%d), order %d: clauses, letters apart, the cube map not one to one on the fibre of length %s'
          % (p, len(G), n), m is not None and n == EXPECT_PSL[p])


# J3 ---------------------------------------------------------------------------------------------------------------
def sl2(p):
    def mul(a, b):
        return ((a[0] * b[0] + a[1] * b[2]) % p, (a[0] * b[1] + a[1] * b[3]) % p,
                (a[2] * b[0] + a[3] * b[2]) % p, (a[2] * b[1] + a[3] * b[3]) % p)
    G = [g for g in itertools.product(range(p), repeat=4) if (g[0] * g[3] - g[1] * g[2]) % p == 1]
    return G, mul, (1, 0, 0, 1)


G, mul, one = sl2(11)
m = first_model(G, mul, one, 12)
jf = m.join_fails() if m else None
check('J3 SL(2,11), letters of order 12: clauses, letters apart, the join fails at (|u|, |a|) = %s' % (jf,),
      m is not None and jf is not None and max(jf) <= 9)


# J4 ---------------------------------------------------------------------------------------------------------------
def f8mul(a, b):
    r = 0
    for i in range(3):
        if b >> i & 1:
            r ^= a << i
    for i in (4, 3):
        if r >> i & 1:
            r ^= 0b1011 << (i - 3)
    return r


F8INV = {a: next(b for b in range(1, 8) if f8mul(a, b) == 1) for a in range(1, 8)}
INF = 8


def mob(a, b, c, d):
    img = []
    for z in range(9):
        num, den = (a, c) if z == INF else (f8mul(a, z) ^ b, f8mul(c, z) ^ d)
        img.append(INF if den == 0 else f8mul(num, F8INV[den]))
    return tuple(img)


def compose(p, q):
    """p after q"""
    return tuple(p[q[i]] for i in range(len(q)))


def pinv(p):
    r = [0] * len(p)
    for i, x in enumerate(p):
        r[x] = i
    return tuple(r)


def closure(gens):
    e = tuple(range(len(gens[0])))
    S, todo = {e}, [e]
    while todo:
        g = todo.pop()
        for h in gens:
            k = compose(g, h)
            if k not in S:
                S.add(k)
                todo.append(k)
    return S


FROB = tuple([f8mul(z, z) for z in range(8)] + [INF])
PGAML = closure([mob(1, 1, 0, 1), mob(2, 0, 0, 1), mob(0, 1, 1, 0), FROB])
Gl = sorted(PGAML)
reps, seen = [], set()
for g in Gl:
    if g not in seen:
        reps.append(g)
        for h in Gl:
            seen.add(compose(compose(h, g), pinv(h)))
pgl_models = []
for t in reps:
    t3 = compose(t, compose(t, t))
    for f in Gl:
        b = compose(compose(pinv(t3), f), t3)
        m = Model(lambda p, q: compose(p, q), tuple(range(9)), {'x': t, 'y': f, 'z': b})
        if m.apart() and m.clauses():
            if len(closure([t, f, b])) == 1512:
                pgl_models.append(m)
sig = lambda k: (lambda w: ''.join(c * k for c in w))
rev_fails = all(m.pull_fails(lambda w, m=m: m.val(w[::-1])) is not None for m in pgl_models)
bad_k = []
for k in range(1, 24, 2):
    fails = [m.pull_fails(lambda w, m=m: m.val_sigma(w, k)) is not None for m in pgl_models]
    if (k % 6 in (3, 5)) != all(fails) or (k % 6 == 1 and any(fails)):
        bad_k.append(k)
joins = all(m.join_fails() is not None for m in pgl_models)
check('J4 PGammaL(2,8), order %d: %d models generate it; reading backwards fails to reflect in each; the cancellation '
      'at s_k fails exactly at k = 3, 5 modulo 6 (k <= 23); the join fails in each' % (len(PGAML), len(pgl_models)),
      len(PGAML) == 1512 and len(pgl_models) == 12 and rev_fails and not bad_k and joins,
      'k off the rule: %s' % bad_k if bad_k else '')

# J5 ---------------------------------------------------------------------------------------------------------------
import os  # noqa: E402
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cosets import mul as qmul, ONE as QONE, LET as QLET   # noqa: E402

Q6 = Model(qmul, QONE, dict(zip(LET, QLET)))
pattern = all((Q6.pull_fails(lambda w: Q6.val_sigma(w, k)) is None) == (k % 6 != 3) for k in range(1, 24, 2))
mF7 = perm_model(F7)
check('J5 in the group of Q6 the cancellation at s_k fails exactly at k = 3 modulo 6 (k <= 23); s_3(xxz) = s_3(xyx), '
      'and xxz, xyx apart in the model of 162 elements', pattern and Q6.val(sig(3)('xxz')) == Q6.val(sig(3)('xyx'))
      and mF7.val('xxz') != mF7.val('xyx') and group_order(mF7) == 162)

# J6 ---------------------------------------------------------------------------------------------------------------
ok6 = True
for name, P, order in (('18', SQ, 18), ('54', BOT, 54), ('162', F7, 162)):
    m = perm_model(P)
    ok6 &= m.clauses() and m.apart() and group_order(m) == order and m.join_fails() is None
    for n in range(1, 8):
        pairs = {}
        for w in strings(n):
            pairs.setdefault(m.val(w), set()).add(m.val(w[::-1]))
        ok6 &= all(len(s) == 1 for s in pairs.values()) and len(pairs) == len({v for s in pairs.values() for v in s})
check('J6 the models of 18, 54, 162 elements: clauses, the join on the fibres to nine, congruences read backwards '
      'kept and reflected to length 7', ok6)


# J7 ---------------------------------------------------------------------------------------------------------------
def tr(a):
    s = [0, 1, 2]
    b, c = [i for i in range(3) if i != a]
    s[b], s[c] = c, b
    return tuple(s)


H5 = Model(lambda g, h: (tuple(h[0][i] for i in g[0]), (g[1] + h[1]) % 5), ((0, 1, 2), 0),
           {c: (tr(i), 1) for i, c in enumerate(LET)})
vals = {H5.val(w) for n in (1, 3, 5, 7, 9) for w in strings(n)}
act = lambda u, c, w: H5.mul(H5.mul(u, c), w)
join5 = all(not (act(u, a, u) == act(v, b, v) and act(a, a, a) == act(b, b, b) and u != v)
            for u in vals for v in vals for a in vals for b in vals)
check('J7 the heap beside the length modulo 5: clauses, letters apart, the join on its %d values; s_5(x) = s_5(xxx), '
      'x and xxx apart' % len(vals), H5.clauses() and H5.apart() and join5 and len(vals) == 15
      and H5.val(sig(5)('x')) == H5.val(sig(5)('xxx')) and H5.val('x') != H5.val('xxx'))

ok = all(RESULTS)
print('ALL', ok)
sys.exit(0 if ok else 1)
