"""The quotients whose layer commutes, read as pairs of ideals (python3 -I commuting.py; standard library only).

G0^+ = <t> * <c>, t and c of order three, F4 is the kernel of its map onto Z3 x Z3, free of rank four, and
M = F4/[F4, F4]. tau = x^3 inverts t and fixes c, and phi fixes t and inverts c. An element of M is read as a cycle of
K_{3,3}, the 3 x 3 integer matrix w with every row and every column of sum zero, w[i][j] the count of the leg over
t^i c^j e: conjugation by t adds one to i, by c one to j, tau turns i into -i and phi turns j into -j. In a word, a
syllable of t goes in along the leg it stands on and out along the next. A number a + b w of Z[w], w^2 + w + 1 = 0, is
the pair (a, b), and an ideal is one generator, the same for each of its six associates. The element (p + q t) h of M,
h = [c, t] and w acting as c, is the vector (p, q) of four integers; a subgroup of finite index is a matrix in Hermite
form, whose diagonal has the index as its product.
 C1 t, c, tau and phi act on the vectors (p, q) by the formulas (-q, p - q), (w p, w q), (p, p - q) and
    (-w^-1 p', -w^-1 q'), a prime for the conjugate: each agrees with its action on the legs at a basis of M.
 C2 The subgroups of M of index 1 to 64 and 81 kept by t, c and tau, listed from the Hermite forms with no other input,
    are the N(A, B) = {(p, q) : p in A, p + q in B}, one for each pair of ideals 3A <= B <= A: eleven in all.
 C3 At 4,000 sets of one to three elements of M from a fixed seed, the span under t, c and tau is N(A, B), A the ideal
    of all the p and q, B that of all the p + q and 3A, and its index is the norm of A times the norm of B.
 C4 At the same sets the span of the images under phi is N(A', B'), and it is the same exactly when A = A'.
 C5 [t, c], (t c)^3, [t, c t c^-1] and [c, t c t^-1] have the classes -h, (w^2 - w t) h, -(1 - t) h and (1 - w) h. Their
    pairs are 1, 1; 1, 1 - w; 1, 3; and 1 - w, 1 - w, and the quotients of G0 have 18, 54, 162 and 162 elements.
 C6 The classes (1 - w) h, (1 - t) h give the pair 1, 1 - w; (1 - w)^2 h, (1 - w)(1 - t) h, (1 - t)^2 h the pair
    1 - w, 3, with 486 elements; and 2 h the pair 2, 2, with 288.
Exit 1 on a FAIL; the last line is ALL True or ALL False."""
import itertools
import math
import random
import sys

OK = True


def check(name, ok):
    global OK
    OK &= bool(ok)
    print('%s %s' % ('PASS' if ok else 'FAIL', name))


# --- Z[w]
UNITS = [(1, 0), (0, 1), (-1, -1), (-1, 0), (0, -1), (1, 1)]
ONE, TWO, THREE, ROOT = (1, 0), (2, 0), (3, 0), (1, -1)    # ROOT = 1 - w, whose square is 3 times a unit


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def neg(a):
    return -a[0], -a[1]


def mul(a, b):
    return a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0] - a[1] * b[1]


def conj(a):
    return a[0] - a[1], -a[1]


def norm(a):
    return a[0] * a[0] - a[0] * a[1] + a[1] * a[1]


def ideal(*xs):
    """the generator of the ideal of the xs"""
    g = (0, 0)
    for x in xs:
        while x != (0, 0):
            n, (a, b) = norm(x), mul(g, conj(x))
            g, x = x, add(g, neg(mul(((2 * a + n) // (2 * n), (2 * b + n) // (2 * n)), x)))
    return max(mul(u, g) for u in UNITS)


# --- M, as vectors and as cycles
def by_t(v):
    return neg(v[2:]) + add(v[:2], neg(v[2:]))


def by_c(v):
    return mul((0, 1), v[:2]) + mul((0, 1), v[2:])


def by_tau(v):
    return v[:2] + add(v[:2], neg(v[2:]))


def by_phi(v):
    return mul((1, 1), conj(v[:2])) + mul((1, 1), conj(v[2:]))


def cycle(v):
    """the matrix of the vector v; h goes round the legs e, t e, c e and t c e"""
    w = [[0] * 3 for _ in range(3)]
    for k, n in enumerate(v):
        i, j = divmod(k, 2)
        for a, b, sign in ((0, 0, 1), (1, 0, -1), (0, 1, -1), (1, 1, 1)):
            w[(i + a) % 3][(j + b) % 3] += sign * n
    return w


def vector(w):
    """the vector of the matrix w, from the corner of its four entries with i and j in 1, 2"""
    q1 = w[2][2]
    q0, p1 = w[2][1] + q1, w[1][2] + q1
    v = w[1][1] + p1 + q0 - q1, p1, q0, q1
    if cycle(v) != w:
        raise ValueError(w)
    return v


def moved(w, f):
    r = [[0] * 3 for _ in range(3)]
    for i, j in itertools.product(range(3), repeat=2):
        a, b = f(i, j)
        r[a % 3][b % 3] += w[i][j]
    return r


def walk(word):
    """the class in M of a word in t, c and their inverses T, C"""
    w, i, j = [[0] * 3 for _ in range(3)], 0, 0
    for a in word:
        if a in 'tT':
            w[i][j] -= 1
            i = (i + (1 if a == 't' else 2)) % 3
            w[i][j] += 1
        else:
            j = (j + (1 if a == 'c' else 2)) % 3
    if (i, j) != (0, 0):
        raise ValueError(word)
    return vector(w)


# --- subgroups of Z^4
def hermite(rows):
    rows, out = [list(r) for r in rows], []
    for k in range(4):
        while sum(1 for r in rows if r[k]) > 1:
            p = min((r for r in rows if r[k]), key=lambda r: abs(r[k]))
            for r in rows:
                if r is not p:
                    n = r[k] // p[k]
                    for i in range(4):
                        r[i] -= n * p[i]
        for p in [r for r in rows if r[k]]:
            rows = [r for r in rows if r is not p]
            p = p if p[k] > 0 else [-x for x in p]
            for r in out:
                n = r[k] // p[k]
                for i in range(4):
                    r[i] -= n * p[i]
            out.append(p)
    return tuple(map(tuple, out))


def index(h):
    return math.prod(h[k][k] for k in range(4)) if len(h) == 4 else 0


def span(vs, kept=(by_t, by_c, by_tau)):
    h = hermite(vs)
    while True:
        g = hermite([*h, *(f(v) for f in kept for v in h)])
        if g == h:
            return h
        h = g


def pair(a, b):
    """N(A, B), from the elements (p, -p) with p in A and (0, q) with q in B"""
    rows = []
    for u in ((1, 0), (0, 1)):
        rows += [mul(u, a) + neg(mul(u, a)), (0, 0) + mul(u, b)]
    return hermite(rows)


def holds(h, v):
    v = list(v)
    for k in range(4):
        if v[k] % h[k][k]:
            return False
        n = v[k] // h[k][k]
        for i in range(4):
            v[i] -= n * h[k][i]
    return True


def every(n):
    """every subgroup of index n of Z^4 kept by t, c and tau; the two rows below are kept by c among themselves"""
    out, parts = set(), [d for d in range(1, n + 1) if n % d == 0]
    for d2, d3 in itertools.product(parts, repeat=2):
        if n % (d2 * d3):
            continue
        for x in range(d3):
            low = (0, 0, d2, x), (0, 0, 0, d3)
            if any(r[2] % d2 or (r[3] - r[2] // d2 * x) % d3 for r in map(by_c, low)):
                continue
            for d0 in parts:
                if n % (d0 * d2 * d3):
                    continue
                d1 = n // (d0 * d2 * d3)
                for a, b, c, d, e in itertools.product(range(d1), range(d2), range(d3), range(d2), range(d3)):
                    h = (d0, a, b, c), (0, d1, d, e), *low
                    if all(holds(h, f(r)) for f in (by_c, by_t, by_tau) for r in h):
                        out.add(h)
    return out


def listed(n):
    """the N(A, B) of index n"""
    size = math.isqrt(n)
    gens = {ideal(a) for a in itertools.product(range(-2 * size - 2, 2 * size + 3), repeat=2) if 0 < norm(a) <= size}
    return {pair(a, ideal(mul(a, f))) for a in gens for f in (ONE, ROOT, THREE) if norm(a) ** 2 * norm(f) == n}


def ideals(vs):
    """the pair A, B of a set of elements"""
    a = ideal(*(x for v in vs for x in (v[:2], v[2:])))
    return a, ideal(mul(THREE, a), *(add(v[:2], v[2:]) for v in vs))


def main():
    basis = [tuple(int(i == k) for i in range(4)) for k in range(4)]
    legs = ((by_t, lambda i, j: (i + 1, j)), (by_c, lambda i, j: (i, j + 1)), (by_tau, lambda i, j: (-i, j)),
            (by_phi, lambda i, j: (i, -j)))
    check('C1 t, c, tau and phi on the vectors (p, q) are those on the legs',
          all(cycle(f(v)) == moved(cycle(v), g) for f, g in legs for v in basis))

    sizes = [*range(1, 65), 81]
    found = {n: every(n) for n in sizes}
    check('C2 the subgroups of index 1 to 64 and 81 kept by t, c and tau are the N(A, B); their number at each index: %s'
          % {n: len(s) for n, s in found.items() if s},
          all(found[n] == listed(n) for n in sizes) and sum(map(len, found.values())) == 11)

    rnd, same, mirror, kept = random.Random(1), True, True, 0
    for _ in range(4000):
        m, vs = rnd.choice((3, 9, 40)), []
        while not any(map(any, vs)):
            vs = [tuple(rnd.randint(-m, m) for _ in range(4)) for _ in range(rnd.randint(1, 3))]
        a, b = ideals(vs)
        h, g = span(vs), span([by_phi(v) for v in vs])
        same &= h == pair(a, b) and index(h) == norm(a) * norm(b)
        mirror &= g == pair(ideal(conj(a)), ideal(conj(b))) and (g == h) == (ideal(conj(a)) == a)
        kept += g == h
    check('C3 the span of a set of elements is N(A, B), of index the norm of A times that of B, at 4,000 sets', same)
    check('C4 the span of the images under phi is N(A\', B\'), the same exactly when A = A\' (%d of the sets)' % kept,
          mirror and 0 < kept < 4000)

    w, w2 = (0, 1), (-1, -1)
    words = {'[t, c]': ('tcTC', neg(ONE) + (0, 0), (ONE, ONE), 18), '(t c)^3': ('tctctc', w2 + neg(w), (ONE, ROOT), 54),
             '[t, c t c^-1]': ('tctCTcTC', neg(ONE) + ONE, (ONE, THREE), 162),
             '[c, t c t^-1]': ('ctcTCtCT', ROOT + (0, 0), (ROOT, ROOT), 162)}
    for name, (word, v, (a, b), order) in words.items():
        check('C5 %s: its class, its pair and the quotient of %d elements' % (name, order),
              walk(word) == v and ideals([v]) == (ideal(a), ideal(b)) and 18 * index(span([v])) == order)

    def less(v, f):
        return add(v[:2], neg(f(v)[:2])) + add(v[2:], neg(f(v)[2:]))

    h = ONE + (0, 0)
    c1, t1 = less(h, by_c), less(h, by_t)
    sets = {'(1 - w) h, (1 - t) h': ([c1, t1], (ONE, ROOT), 54),
            '(1 - w)^2 h, (1 - w)(1 - t) h, (1 - t)^2 h': ([less(c1, by_c), less(t1, by_c), less(t1, by_t)], (ROOT, THREE), 486),
            '2 h': ([TWO + (0, 0)], (TWO, TWO), 288)}
    for name, (vs, (a, b), order) in sets.items():
        check('C6 %s: the pair and the quotient of %d elements' % (name, order),
              ideals(vs) == (ideal(a), ideal(b)) and 18 * index(span(vs)) == order)


main()
print('ALL', OK)
sys.exit(0 if OK else 1)
