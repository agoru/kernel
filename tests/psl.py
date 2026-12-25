"""The quotients G0^+/N_m: PSL(2, 7), the infinite one at 5, PSL(2, 13), and matrices in the
characteristics of the primitive divisors of the Lehmer numbers up to 113 (python3 -I psl.py; standard library only).

t = xxxyyy is the turn and c = xx the host step, G0^+ = <t> * <c>, and N_m is the normal closure in G0 of (tc)^m. The
odd element g_x^3 inverts t and fixes c, so N_m holds (t^-1 c)^m and G0^+/N_m = <t, c | t^3, c^3, (tc)^m, (t^-1 c)^m>. A
pair of matrices A, B of SL(2, F_q) with trace -1 has A^3 = B^3 = 1; a matrix of SL(2) with trace s has projective
order m when U_{m-1}(s) = 0 (U the Chebyshev polynomials, U_n = s U_{n-1} - U_{n-2}), and tr(A^-1 B) = 1 - tr(AB) here.
A pair with traces -1, -1, a (of AB) is written A = [[0, 1], [-1, -1]], B = [[p, k], [r, -1 - p]] with r = (p (-1 - p)
- 1)/k, where p solves a quadratic whose discriminant -3 (k^2 + 1) (at a = 1/2) is a square for some k = 1, 2, ...;
every relation is then checked on the matrices themselves. The Lehmer numbers of the pair (sqrt 5 +- sqrt -3)/2, whose
product is 2 and whose sum is sqrt 5, are u_n = (l^n - m^n)/(l - m) at odd n and (l^n - m^n)/(l^2 - m^2) at even n,
computed in Q(sqrt 5, sqrt -3); a primitive divisor of u_n is a prime dividing u_n and none of -15, u_1, ..., u_{n-1}
(Bilu, Hanrot and Voutier, https://doi.org/10.1515/crll.2001.080). At such a q, l/m is a root of unity of order p and
l/m + m/l = 1/2, so tr(AB) = tr(A^-1 B) = 1/2 is the trace of an element of projective order p.
 Q1 In G0, g_x^3 t g_x^-3 = t^-1 and g_x^3 c g_x^-3 = c.
 Q2 4 | m: matrices over F_7 with traces -1, -1, 4, 4 hold t^3, c^3, (tc)^4, (t^-1 c)^4 and generate PSL(2, 7), of order
    168. For 3 not dividing m and 4 | m, N_m lies in N_4, so G0^+/N_m maps onto PSL(2, 7).
 Q3 m = 5 is infinite: matrices over F_5 with traces -1, -1, 3, 3 hold the four relators, and on the six points of the
    projective line over F_5 they act transitively; by Reidemeister-Schreier the stabilizer of a point (index six) has
    7 Schreier generators and 24 relators whose exponent matrix has rank 6, so its abelianization has a free part of
    rank 1 and the group is infinite. (u_5 = -1 has no primitive divisor.)
 Q4 m = 7: u_7 = -13, and matrices over F_13 with traces -1, -1, 1/2, 1/2 hold the four relators and generate
    PSL(2, 13), of order 1092.
 Q5 For every prime p with 11 <= p <= 113, u_p is factored (trial division, Pollard's rho and the Miller-Rabin test at
    the first twelve primes, which is exact below 3.3 * 10^24), it has a primitive divisor (42 over the 26 primes),
    every primitive divisor q is 1 or -1 modulo p, and at each q matrices over F_q with traces -1, -1, 1/2, 1/2 hold
    t^3, c^3, (tc)^p, (t^-1 c)^p and do not commute modulo +-1: G0^+/N_p maps onto a non-abelian group of matrices in
    characteristic q.
Exit 1 on a FAIL; the last line is ALL True or ALL False."""
import os
import sys
from fractions import Fraction
from math import gcd

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cosets import ev, mul, inv, frame   # noqa: E402

RESULTS = []


def check(name, ok, detail=''):
    RESULTS.append(bool(ok))
    print('%s %s%s' % ('PASS' if ok else 'FAIL', name, (': ' + detail) if detail else ''))


# ---------------------------------------------------------------- Q1: the presentation
TAU, TURN, STEP = ev('xxx'), ev('xxxyyy'), ev('xx')
check('Q1 in G0, g_x^3 inverts t and fixes c',
      frame(mul(TAU, TURN, inv(TAU))) == frame(inv(TURN)) and frame(mul(TAU, STEP, inv(TAU))) == frame(STEP))


# ---------------------------------------------------------------- matrices over F_q
def mmul(a, b, q):
    return ((a[0][0] * b[0][0] + a[0][1] * b[1][0]) % q, (a[0][0] * b[0][1] + a[0][1] * b[1][1]) % q), \
           ((a[1][0] * b[0][0] + a[1][1] * b[1][0]) % q, (a[1][0] * b[0][1] + a[1][1] * b[1][1]) % q)


def mpow(a, n, q):
    r = ((1, 0), (0, 1))
    while n:
        if n & 1:
            r = mmul(r, a, q)
        a = mmul(a, a, q)
        n >>= 1
    return r


def minv(a, q):
    return ((a[1][1] % q, -a[0][1] % q), (-a[1][0] % q, a[0][0] % q))   # determinant 1


def scalar(a, q):
    return a[0][1] % q == 0 and a[1][0] % q == 0 and a[0][0] % q == a[1][1] % q and a[0][0] % q in (1, q - 1)


def sqrt_mod(n, q):
    """a square root of n modulo the odd prime q, or None (Tonelli-Shanks)"""
    n %= q
    if n == 0:
        return 0
    if pow(n, (q - 1) // 2, q) != 1:
        return None
    s, d = 0, q - 1
    while d % 2 == 0:
        d //= 2
        s += 1
    z = next(z for z in range(2, q) if pow(z, (q - 1) // 2, q) == q - 1)
    m, c, t, r = s, pow(z, d, q), pow(n, d, q), pow(n, (d + 1) // 2, q)
    while t != 1:
        i, t2 = 0, t
        while t2 != 1:
            t2 = t2 * t2 % q
            i += 1
        b = pow(c, 1 << (m - i - 1), q)
        m, c, t, r = i, b * b % q, t * b * b % q, r * b % q
    return r


def pair(a, q):
    """A, B in SL(2, F_q) with traces -1, -1 and tr(AB) = a, or None"""
    A = ((0, 1), (q - 1, q - 1))
    for k in range(1, 200):
        if k % q == 0:
            continue
        # -p^2 + p (y - k x) + (k x y - 1 - k^2) - k a = 0 with x = y = -1
        bq, cq = (-1 + k) % q, (k - 1 - k * k - k * a) % q
        root = sqrt_mod(bq * bq + 4 * cq, q)
        if root is None:
            continue
        p = (bq + root) * pow(2, -1, q) % q
        r = (p * (-1 - p) - 1) * pow(k, -1, q) % q
        B = ((p, k % q), (r, (-1 - p) % q))
        assert (B[0][0] * B[1][1] - B[0][1] * B[1][0]) % q == 1
        return A, B
    return None


def relations(A, B, m, q):
    """t^3, c^3, (tc)^m, (t^-1 c)^m hold projectively, and tc, t^-1 c are not scalar"""
    AB, AiB = mmul(A, B, q), mmul(minv(A, q), B, q)
    return (scalar(mpow(A, 3, q), q) and scalar(mpow(B, 3, q), q) and scalar(mpow(AB, m, q), q)
            and scalar(mpow(AiB, m, q), q) and not scalar(AB, q) and not scalar(AiB, q))


def projective_order(A, B, q):
    """the order of the group A and B generate in PSL(2, F_q)"""
    def norm(x):
        return x if (x[0][0], x[0][1]) > ((-x[0][0]) % q, (-x[0][1]) % q) else \
            tuple(tuple((-v) % q for v in row) for row in x)
    start = norm(((1, 0), (0, 1)))
    seen, front = {start}, [start]
    while front:
        nxt = []
        for x in front:
            for g in (A, B):
                y = norm(mmul(x, g, q))
                if y not in seen:
                    seen.add(y)
                    nxt.append(y)
        front = nxt
    return len(seen)


def find_trace(m, q):
    """the traces a in F_q with U_{m-1}(a) = U_{m-1}(1 - a) = 0, by trying every a (small q only)"""
    def u(s):
        u0, u1 = 0, 1
        for _ in range(m - 1):
            u0, u1 = u1, (s * u1 - u0) % q
        return u1
    return [a for a in range(q) if u(a) == 0 and u((1 - a) % q) == 0]


# ---------------------------------------------------------------- Q2: PSL(2, 7) at 4 | m
tr7 = find_trace(4, 7)
A7, B7 = pair(4, 7)
check('Q2 traces of order 4 with a + b = 1 over F_7: %s; the pair holds the relators at m = 4 and generates PSL(2, 7)'
      % tr7, tr7 == [4] and relations(A7, B7, 4, 7) and projective_order(A7, B7, 7) == 168)

# ---------------------------------------------------------------- Q3: m = 5 is infinite
tr5 = find_trace(5, 5)
A5, B5 = pair(3, 5)
POINTS = [(1, 0)] + [(a, 1) for a in range(5)]


def act(M, pt):
    """the right action pt -> pt M on the projective line over F_5, as a point of POINTS"""
    x, y = (pt[0] * M[0][0] + pt[1] * M[1][0]) % 5, (pt[0] * M[0][1] + pt[1] * M[1][1]) % 5
    return (1, 0) if y == 0 else (x * pow(y, -1, 5) % 5, 1)


PERM = {'t': [POINTS.index(act(A5, pt)) for pt in POINTS], 'c': [POINTS.index(act(B5, pt)) for pt in POINTS]}
PERM['T'] = [PERM['t'].index(i) for i in range(6)]
PERM['C'] = [PERM['c'].index(i) for i in range(6)]
RELS5 = ['ttt', 'ccc', 'tc' * 5, 'Tc' * 5]


def walk(start, w):
    for ch in w:
        start = PERM[ch][start]
    return start


acts = all(walk(i, r) == i for r in RELS5 for i in range(6))
# Schreier transversal by breadth first search from the point 0, and the Schreier generators off the tree
tree, order = {0: ''}, [0]
for i in order:
    for g in 'tcTC':
        j = PERM[g][i]
        if j not in tree:
            tree[j] = tree[i] + g
            order.append(j)
TREE_EDGES = set()
for j, w in tree.items():
    if w:
        i, g = walk(0, w[:-1]), w[-1]
        TREE_EDGES.add((i, g) if g in 'tc' else (PERM[g][i], g.lower()))
SGENS = [(i, g) for i in range(6) for g in 'tc' if (i, g) not in TREE_EDGES]


def rs_row(i, w):
    """the exponent vector of the rewritten relator w read from the coset i"""
    v = [0] * len(SGENS)
    for ch in w:
        if ch in 'tc':
            e = (i, ch)
            j = PERM[ch][i]
            if e in SGENS:
                v[SGENS.index(e)] += 1
        else:
            j = PERM[ch][i]
            e = (j, ch.lower())
            if e in SGENS:
                v[SGENS.index(e)] -= 1
        i = j
    return v


def qrank(rows):
    rows = [[Fraction(x) for x in r] for r in rows]
    rk, ncol = 0, len(rows[0])
    for col in range(ncol):
        piv = next((r for r in range(rk, len(rows)) if rows[r][col]), None)
        if piv is None:
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        for r in range(len(rows)):
            if r != rk and rows[r][col]:
                f = rows[r][col] / rows[rk][col]
                rows[r] = [x - f * y for x, y in zip(rows[r], rows[rk])]
        rk += 1
    return rk


ROWS = [rs_row(i, r) for i in range(6) for r in RELS5]
rk5 = qrank(ROWS)
check('Q3 m = 5: traces over F_5 %s; the pair holds the relators, acts transitively on 6 points, the stabilizer has '
      '%d Schreier generators, %d relators of rank %d, so a free abelian quotient of rank %d'
      % (tr5, len(SGENS), len(ROWS), rk5, len(SGENS) - rk5),
      3 in tr5 and relations(A5, B5, 5, 5) and acts and len(tree) == 6 and len(SGENS) == 7 and len(ROWS) == 24
      and rk5 == 6)


# ---------------------------------------------------------------- the Lehmer numbers
def emul(x, y):
    """the product in Q(sqrt 5, sqrt -3), on the basis 1, sqrt 5, sqrt -3, sqrt -15"""
    a, b, c, d = x
    e, f, g, h = y
    return (a * e + 5 * b * f - 3 * c * g - 15 * d * h, a * f + b * e - 3 * c * h - 3 * d * g,
            a * g + c * e + 5 * b * h + 5 * d * f, a * h + d * e + b * g + c * f)


def lehmer(top):
    lam, x, out = (0, Fraction(1, 2), Fraction(1, 2), 0), (1, 0, 0, 0), [0]
    for n in range(1, top + 1):
        x = emul(x, lam)
        # l^n - m^n = 2 (c sqrt -3 + d sqrt -15); divided by l - m = sqrt -3, or by l^2 - m^2 = sqrt -15
        v = 2 * x[2] if n % 2 else 2 * x[3]
        assert (x[3] if n % 2 else x[2]) == 0 and v.denominator == 1
        out.append(int(v))
    return out


SMALL = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]


def is_prime(n):
    if n < 2:
        return False
    for p in SMALL:
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in SMALL:
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def rho(n):
    for c in range(1, 200):
        x = y = 2
        d = 1
        while d == 1:
            x = (x * x + c) % n
            y = (y * y + c) % n
            y = (y * y + c) % n
            d = gcd(abs(x - y), n)
        if d != n:
            return d
    raise RuntimeError('no factor of %d' % n)


def factor(n):
    out = []
    for p in range(2, 10 ** 4):
        while n % p == 0:
            out.append(p)
            n //= p
    stack = [n] if n > 1 else []
    while stack:
        k = stack.pop()
        if is_prime(k):
            out.append(k)
        else:
            d = rho(k)
            stack += [d, k // d]
    return sorted(out)


U = lehmer(113)

# ---------------------------------------------------------------- Q4: PSL(2, 13) at 7
half13 = pow(2, -1, 13)
A13, B13 = pair(half13, 13)
check('Q4 u_7 = %d; over F_13 the pair with traces -1, -1, 1/2 holds the relators at 7 and generates PSL(2, 13)' % U[7],
      U[7] == -13 and relations(A13, B13, 7, 13) and projective_order(A13, B13, 13) == 1092)

# ---------------------------------------------------------------- Q5: the primes from 11 to 113
PRIMES = [p for p in range(11, 114) if is_prime(p)]
ok5, record, ndiv = True, [], 0
for p in PRIMES:
    qs = sorted(set(factor(abs(U[p]))))
    prim = [q for q in qs if q not in (3, 5) and all(U[k] % q for k in range(1, p))]
    ok5 = ok5 and bool(prim) and all(q % p in (1, p - 1) for q in prim)
    ndiv += len(prim)
    for q in prim:
        A, B = pair(pow(2, -1, q), q)
        ok5 = ok5 and relations(A, B, p, q) and not scalar(mmul(mmul(A, B, q), minv(mmul(B, A, q), q), q), q)
    record.append('%d:%s' % (p, ','.join(map(str, prim))))
check('Q5 for the %d primes 11..113 the Lehmer number has primitive divisors (%d in all), each +-1 modulo p, and at '
      'each a non-commuting pair of matrices holds the relators' % (len(PRIMES), ndiv),
      ok5 and len(PRIMES) == 26 and ndiv == 42, ' '.join(record))

print('ALL', all(RESULTS))
sys.exit(0 if all(RESULTS) else 1)
