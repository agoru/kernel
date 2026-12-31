"""The mirror and the collapse at a premise, read on a layer, on one trace and on maps to finite groups (python3 -I mirrors.py;
standard library only, with premises.py and maps.txt beside it).

The setting is that of premises.py: G0+ = <t> * <c>, tau inverts t and keeps c, and a premise u ~ v of two words of one length is
r = u v^-1, a word in t, T, c, C. The rules derive p ~ q from u ~ v exactly when p q^-1 is in the normal closure of r in G0, and
the mirror of the premise exactly when phi(r) is, phi: c -> c^-1, t -> t.
 The first layer. The heap holds the premise exactly when r is in F4 = [G0+, G0+]. The walk of r from the host of e passes the leg
 over t^i c^j e, out from a TriStar less in to one, w(i, j) times: a syllable of t goes in along the leg it stands on and out
 along the next. In Z[w], w^2 + w + 1 = 0, let a = sum w(i, j) w^(i + j) and b = sum w(i, j) w^(i - j), and g a greatest common
 divisor of a and the conjugate of b.
 M1 Five letters: the lattice that r spans in F4/[F4, F4] = Z^4 under G0, written out as an integer matrix, is kept by phi exactly
    when g is a unit times its conjugate, at every class of a pair that the heap holds. It is not at 102 pairs in 8 classes.
 M2 At each of those, at every prime p = q q' that has q and q' to different powers in g, one of them does not divide g: the
    vectors with a and the conjugate of b divisible by the other are the kernel of a map onto a layer of p^2 elements that kills
    r and tau(r) and not both of phi(r) and tau phi(r).
 M3 Seven letters: 400,158 pairs that the heap holds. The mirror fails on the first layer at 12,474 in 363 classes; each of the 371
    classes of M1 and M3 has one prime of M2, 7 at 320 of them, 13 at 48 and 19 at 3. And, where g = 0, so that r is in [F4, F4], it fails on
    the second layer [F4, F4]/[F4, [F4, F4]] = Z^6 at 246 more in 14 classes.
 M4 Five letters, the maps of maps.txt marked `mirror`: at five more classes, 54 pairs, matrices t and c over a finite field with
    r = tau(r) = 1 modulo scalars and phi(r) not. So the mirror fails at 156 pairs. Beside them stand 12 pairs in two of the
    three classes of OPEN; at the other 21,153 of the 21,321 pairs it is derived: at 21,135 by `closure.c mirror` within
    eleven letters, and at the 18 of the classes of xyxxy ~ yxyyx and xyxzy ~ yzyxz, which collapse.
 M5 Seven letters, the maps marked `model`: 38 classes, 810 pairs, that the heap separates. The matrices of t and c, taken beside
    those of the same words after tau, give a group in which the six clauses, the laps and the premise hold and x, y, z are
    apart.
 M6 Two by two matrices, over every field at once: at the three classes of OPEN no irreducible map of <t> * <c> to PSL(2, K) kills
    r and tau(r), whatever the field K. Such a map lifts to S, C of trace -1, and u = tr(SC) fixes it up to conjugation; tau
    turns u into 1 - u. Over Z[u] the matrices 1, S, C, SC span a ring, S^2 = -S - 1, C^2 = -C - 1, CS = u - 1 - S - C - SC, so r is
    scalar exactly when three polynomials vanish at u, and tau(r) when they do at 1 - u; the map is reducible at u = 2 and -1.
    Two combinations of the six polynomials have a resultant that is not 0, so a common root lives over one of its primes, and
    the greatest common divisor there has no root but 2 and -1. A reducible map has a solvable image, where the premise
    collapses. The pair xyx ~ zyz has its root at p = 7 alone. At the 33 classes of M5 with matrices of degree three there is
    no such map either, so its absence is no sign of a collapse.
Exit 1 on a FAIL; the last line is ALL True or ALL False."""
import os
import sys
from collections import Counter, defaultdict
from itertools import combinations, product
from math import gcd

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import premises as P    # noqa: E402

FAILED = []


def say(text, good):
    print('PASS' if good else 'FAIL', text, flush=True)
    if not good:
        FAILED.append(text)


def ratio(u, v):
    return P.mul(P.value(u), P.inverse(P.value(v)))[1]


def pairs(n):
    """r -> the number of pairs of n letters with it, one word for each element"""
    els = sorted({P.value(s) for s in product('xyz', repeat=n)})
    invs = [P.inverse(g) for g in els]
    out = Counter()
    for i, g in enumerate(els):
        for h in invs[:i]:
            out[P.mul(g, h)[1]] += 1
    return out


# ---------------------------------------------------------------- the first layer: Z[w] as pairs (a, b), a + b w

def legs(r):
    w, i, j = Counter(), 0, 0
    for a in r:
        if a in 'tT':
            w[i, j] -= 1
            i = (i + (1 if a == 't' else 2)) % 3
            w[i, j] += 1
        else:
            j = (j + (1 if a == 'c' else 2)) % 3
    if (i, j) != (0, 0):
        raise ValueError(r)
    return w


def conj(a):
    return a[0] - a[1], -a[1]


def norm(a):
    return a[0] * a[0] - a[0] * a[1] + a[1] * a[1]


def times(a, b):
    return a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0] - a[1] * b[1]


def rest(a, b):
    """a less the multiple of b nearest to a / b"""
    n, (p, q) = norm(b), times(a, conj(b))
    m = times(((2 * p + n) // (2 * n), (2 * q + n) // (2 * n)), b)
    return a[0] - m[0], a[1] - m[1]


def common(a, b):
    while b != (0, 0):
        a, b = b, rest(a, b)
    return a


POWER = ((1, 0), (0, 1), (-1, -1))


def two(r):
    """a and the conjugate of b"""
    w = legs(r)
    return tuple(tuple(sum(n * POWER[(e * i + j) % 3][k] for (i, j), n in w.items()) for k in (0, 1)) for e in (1, -1))


def moved(g):
    return g != (0, 0) and rest(g, conj(g)) != (0, 0)


def power(g, q):
    k = 0
    while rest(g, q) == (0, 0):
        k, (a, b) = k + 1, times(g, conj(q))
        g = a // norm(q), b // norm(q)
    return k


def uneven(g):
    """every prime p = q q' with q and q' to different powers in g, as (p, q the higher, the lower power)"""
    out, n, p = [], norm(g), 1
    while n > 1:
        p += 1
        if n % p:
            continue
        while n % p == 0:
            n //= p
        if p % 3 == 1:
            q = next((a, b) for a in range(p) for b in range(p) if norm((a, b)) == p)
            k, m = power(g, q), power(g, conj(q))
            if k != m:
                out.append((p, q if k > m else conj(q), min(k, m)))
    return out


# ---------------------------------------------------------------- the two layers as lattices

def steps(r):
    """the walk of r on K33: the legs off a spanning tree that it passes, each with its sign"""
    out, i, j = [], 0, 0
    for a in r:
        c = a in 'cC'
        if i and j:
            out.append(((i - 1) * 2 + j - 1, 1 if c else -1))
        if c:
            j = (j + (1 if a == 'c' else 2)) % 3
        else:
            i = (i + (1 if a == 't' else 2)) % 3
    return out


def first(r):
    v = [0] * 4
    for g, e in steps(r):
        v[g] += e
    return v


INDEX = {k: n for n, k in enumerate(combinations(range(4), 2))}


def second(r):
    v = [0] * 6
    for (a, e), (b, f) in combinations(steps(r), 2):
        if a != b:
            v[INDEX[min(a, b), max(a, b)]] += e * f if a < b else -e * f
    return v


def normal(vs):
    """the Hermite normal form of the lattice that the vectors span"""
    vs, out = [list(v) for v in vs if any(v)], []
    for k in range(len(vs[0]) if vs else 0):
        piv, vs = [v for v in vs if v[k]], [v for v in vs if not v[k]]
        while len(piv) > 1:
            piv.sort(key=lambda v: abs(v[k]))
            p, new = piv[0], [piv[0]]
            for v in piv[1:]:
                q = v[k] // p[k]
                v = [a - q * b for a, b in zip(v, p)]
                (new if v[k] else vs).append(v)
            piv = new
        if piv:
            p = piv[0] if piv[0][k] > 0 else [-a for a in piv[0]]
            out = [[a - (o[k] // p[k]) * b for a, b in zip(o, p)] for o in out] + [p]
        vs = [v for v in vs if any(v)]
    return out


def kept(r, layer):
    """is the lattice of r under G0, in this layer, kept by phi?"""
    lat = normal([layer(P.red(g + s + P.inv(g))) for g in map(''.join, product(('', 't', 'T'), ('', 'c', 'C')))
                  for s in (r, r.translate(P.SWAP))])
    return normal(lat + [layer(r.translate(P.FLIP))]) == lat


# ---------------------------------------------------------------- matrices over F_p[X]/(f), an element an integer in base p

class Field:
    def __init__(self, p, f):
        self.p, self.f, self.n, self.q = p, f, len(f) - 1, p ** (len(f) - 1)
        self.dig = [tuple(a // p ** i % p for i in range(self.n)) for a in range(self.q)]
        self.memo = {}
        self.ok = all(self.mul(a, self.inverse(a)) == 1 for a in range(1, self.q))

    def enc(self, d):
        return sum(c % self.p * self.p ** i for i, c in enumerate(d))

    def add(self, a, b):
        return self.enc(x + y for x, y in zip(self.dig[a], self.dig[b]))

    def mul(self, a, b):
        if (a, b) not in self.memo:
            c = [0] * (2 * self.n - 1)
            for i, x in enumerate(self.dig[a]):
                for j, y in enumerate(self.dig[b]):
                    c[i + j] += x * y
            for i in range(len(c) - 1, self.n - 1, -1):
                for j in range(self.n):
                    c[i - self.n + j] -= c[i] * self.f[j]
            self.memo[a, b] = self.enc(c[:self.n])
        return self.memo[a, b]

    def inverse(self, a):
        e, r = self.q - 2, 1
        while e:
            r, a, e = self.mul(r, a) if e & 1 else r, self.mul(a, a), e >> 1
        return r

    def dot(self, a, b):
        s = 0
        for x, y in zip(a, b):
            if x and y:
                s = self.add(s, self.mul(x, y))
        return s

    def times(self, a, b):
        """the product of two matrices up to a scalar, the first entry that is not zero made one"""
        cols = list(zip(*b))
        m = [[self.dot(row, col) for col in cols] for row in a]
        r = self.inverse(next(x for row in m for x in row if x))
        return tuple(tuple(self.mul(r, x) for x in row) for row in m)


class Map:
    def __init__(self, k, t, c):
        self.k, n = k, len(t)
        self.one = tuple(tuple(int(i == j) for j in range(n)) for i in range(n))
        t, c = k.times(t, self.one), k.times(c, self.one)
        self.m = {'t': t, 'c': c, 'T': k.times(t, t), 'C': k.times(c, c)}
        self.ok = k.ok and k.times(t, self.m['T']) == k.times(c, self.m['C']) == self.one

    def of(self, w):
        r = self.one
        for a in w:
            r = self.k.times(r, self.m[a])
        return r

    def word(self, s):
        """tau^e times (the image, the image after tau), for a string of letters"""
        e, a, b = 0, self.one, self.one
        for f, w in (P.LETTER[l] for l in s):
            a, b = (b, a) if f else (a, b)
            e, a, b = e ^ f, self.k.times(a, self.of(w)), self.k.times(b, self.of(w.translate(P.SWAP)))
        return e, a, b


def model(f, u, v):
    """the clauses, the laps, the premise u ~ v and the letters apart"""
    return (f.ok and all(f.word(b + a * 3) == f.word(a * 3 + d) for a, b, d in map(''.join, product('xyz', repeat=3)) if len({a, b, d}) == 3)
            and all(f.word(a * 6) == f.word('') for a in 'xyz') and f.word(u) == f.word(v) and len({f.word(a) for a in 'xyz'}) == 3)


def maps(kind):
    fields = {}
    with open(os.path.join(HERE, 'maps.txt'), encoding='utf-8') as f:
        for ln in f:
            a = ln.split()
            if a and a[0] == kind:
                _, w, u, v, n, p, mod, t, c = a
                if (p, mod) not in fields:
                    fields[p, mod] = Field(int(p), tuple(map(int, mod.split(','))))
                yield w, u, v, int(n), Map(fields[p, mod], *([list(map(int, r.split(','))) for r in s.split(';')] for s in (t, c)))


# ---------------------------------------------------------------- polynomials in u, lists of coefficients from the constant one

def trim(a, p=0):
    a = [x % p for x in a] if p else list(a)
    while a and not a[-1]:
        a.pop()
    return a


def padd(a, b, k=1):
    n = max(len(a), len(b))
    return trim([(a[i] if i < len(a) else 0) + k * (b[i] if i < len(b) else 0) for i in range(n)])


def pmul(a, b):
    out = [0] * (len(a) + len(b))
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return trim(out)


def mirror(a):
    """a(1 - u)"""
    out = []
    for x in reversed(a):
        out = padd(pmul(out, [1, -1]), [x])
    return out


def pgcd(a, b, p):
    """over F_p, monic"""
    a, b = trim(a, p), trim(b, p)
    while b:
        i = pow(b[-1], -1, p)
        b = [x * i % p for x in b]
        while len(a) >= len(b):
            k = a[-1]
            a = trim([x - k * (b[i - len(a) + len(b)] if i >= len(a) - len(b) else 0) for i, x in enumerate(a)], p)
        a, b = b, a
    return a


def strip(g, p):
    """g without its roots 2 and -1"""
    for r in (2, -1):
        while len(g) > 1 and sum(x * r ** i for i, x in enumerate(g)) % p == 0:
            out, k = [], 0
            for x in reversed(g):
                k = (k * r + x) % p
                out.append(k)
            g = trim(out[-2::-1], p)
    return g


def resultant(a, b):
    """the determinant of the Sylvester matrix, with no fraction (Bareiss)"""
    n, m = len(a) - 1, len(b) - 1
    s = [[0] * i + a[::-1] + [0] * (m - 1 - i) for i in range(m)] + [[0] * i + b[::-1] + [0] * (n - 1 - i) for i in range(n)]
    sign, last = 1, 1
    for k in range(len(s) - 1):
        if not s[k][k]:
            i = next((i for i in range(k + 1, len(s)) if s[i][k]), None)
            if i is None:
                return 0
            s[k], s[i], sign = s[i], s[k], -sign
        for i in range(k + 1, len(s)):
            for j in range(k + 1, len(s)):
                s[i][j] = (s[i][j] * s[k][k] - s[i][k] * s[k][j]) // last
        last = s[k][k]
    return sign * s[-1][-1]


def scalars(r):
    """the six polynomials: the coefficients of r at S, C and SC, and the same at 1 - u"""
    one, s, c, d = [1], [], [], []
    for a in r:
        for _ in range(1 if a.islower() else 2):
            if a in 'tT':
                one, s, c, d = (padd(padd(pmul([-1, 1], c), d), s, -1), padd(padd(padd(one, s, -1), c, -1), pmul([0, 1], d)),
                                padd(d, c, -1), padd([], c, -1))
            else:
                one, s, c, d = padd([], c, -1), padd([], d, -1), padd(one, c, -1), padd(s, d, -1)
    return [f for f in (s, c, d) + tuple(map(mirror, (s, c, d))) if f]


def primes(n):
    n, out, d = abs(n), [], 2
    while n > 1 and d * d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0:
                n //= d
        d += 1
    return out + [n] * (n > 1)


def roots(r):
    """the primes over which r and tau(r) are scalar at one irreducible map; None if the resultants are all 0"""
    fs, n = scalars(r), 0
    for k in range(1, 40):
        a, b = [], []
        for i, f in enumerate(fs):
            a, b = padd(a, f, k ** i % 97), padd(b, f, (k + 1) ** (2 * i + 1) % 89)
        n = gcd(n, resultant(a, b)) if len(a) > 1 and len(b) > 1 else n
    if not n:
        return None
    out = []
    for p in primes(n):
        g = []
        for f in fs:
            g = pgcd(f, g, p)
        if len(strip(g, p)) > 1:
            out.append(p)
    return out


def main():
    five, size, tied = pairs(5), Counter(), Counter()
    for r, n in five.items():
        size[P.both(r)] += n
        if (r.count('t') - r.count('T')) % 3 == 0:
            tied[P.both(r)] += n
    g5 = {w: common(*two(w)) for w in tied}
    one = {w: n for w, n in tied.items() if moved(g5[w])}
    say('M1 five letters: at the %d classes that the heap holds, the lattice is kept by phi exactly when g is a unit times its '
        'conjugate; it is not at %d pairs in %d classes' % (len(tied), sum(one.values()), len(one)),
        sum(tied.values()) == 7038 and all(kept(w, first) != (w in one) for w in tied) and (sum(one.values()), len(one)) == (102, 8))

    seven, at = Counter(), defaultdict(Counter)
    for r, n in pairs(7).items():
        if (r.count('t') - r.count('T')) % 3 == 0:
            seven[P.both(r)] += n
    g7 = {w: common(*two(w)) for w in seven}
    big = {w: n for w, n in seven.items() if moved(g7[w])}
    deep = {w: n for w, n in seven.items() if g7[w] == (0, 0) and not kept(w, second)}
    ok = True
    for name, gs, where in (('five', g5, one), ('seven', g7, big)):
        for w in where:
            here, there = two(w), two(w.translate(P.FLIP))
            for p, q, k in uneven(gs[w]):
                ok &= k == 0 and all(rest(a, q) == (0, 0) for a in here) and any(rest(a, q) != (0, 0) for a in there)
                at[name][p] += 1
    say('M2 at each of these and of those of M3 a layer of p^2 elements holds the premise and not its mirror', ok)
    prime = at['five'] + at['seven']
    say('M3 seven letters, %d pairs that the heap holds: not kept in the first layer at %d in %d classes, the primes %s; in the second '
        'at %d in %d' % (sum(seven.values()), sum(big.values()), len(big), dict(sorted(prime.items())), sum(deep.values()), len(deep)),
        (sum(seven.values()), sum(big.values()), len(big), sum(deep.values()), len(deep)) == (400158, 12474, 363, 246, 14)
        and prime == {7: 320, 13: 48, 19: 3} and not any(any(first(w)) for w in deep))

    more = list(maps('mirror'))
    ok = all(f.ok and P.both(ratio(u, v)) == w and size[w] == n and f.of(w) == f.of(w.translate(P.SWAP)) == f.one != f.of(w.translate(P.FLIP))
             for w, u, v, n, f in more) and not {w for w, *_ in more} & set(one)
    late = {P.both(ratio(*p)) for p in (('xyxxy', 'yxyyx'), ('xyxzy', 'yzyxz'))}
    wait = {w for w in (P.both(ratio(*p.split())) for p in P.OPEN) if P.cls(w) != P.cls(w.translate(P.FLIP))}
    fails, stand = sum(one.values()) + sum(n for _, _, _, n, _ in more), sum(size[w] for w in wait)
    say('M4 %d classes more, by maps: the mirror fails at %d pairs in %d classes; %d stand in %d classes; %d are left, %d of them in the two '
        'classes named' % (len(more), fails, len(one) + len(more), stand, len(wait), sum(size.values()) - fails - stand, sum(size[w] for w in late)),
        ok and (fails, len(one) + len(more), stand, len(wait), sum(size.values()) - fails - stand, sum(size[w] for w in late))
        == (156, 13, 12, 2, 21153, 18))

    rows = list(maps('model'))
    say('M5 %d classes of seven letters, %d pairs, each with a model that holds the premise and keeps the letters apart'
        % (len(rows), sum(r[3] for r in rows)), len({r[0] for r in rows}) == len(rows) == 38 and sum(r[3] for r in rows) == 810
        and all((w.count('t') - w.count('T')) % 3 and P.both(ratio(u, v)) == w and model(f, u, v) for w, u, v, _, f in rows))

    found = [roots(P.both(ratio(*p.split()))) for p in P.OPEN]
    three = [roots(w) for w, _, _, _, f in rows if len(f.one) == 3]
    say('M6 no field has a map to PSL(2, K) at %s, nor at %d classes of M5; at xyx ~ zyz the primes are %s'
        % (', '.join(P.OPEN), three.count([]), roots(ratio('xyx', 'zyz'))),
        found == [[], [], []] and three == [[]] * 33 and roots(ratio('xyx', 'zyz')) == [7])
    print('ALL', not FAILED)
    return bool(FAILED)


if __name__ == '__main__':
    sys.exit(main())
