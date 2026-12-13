"""The trefoil with its boundary: the monodromy, the Alexander polynomial, the abelian invariants of the closings and
the longitude (python3 -I trefoil.py; standard library only). M = <x, y, z | yx ~ xz ~ zy>, lap = (yx)^3; its group
of fractions is B3, the trefoil's group [classical].
  T1  [model, exact] The flat screw model: Z[w], w a sixth root of unity, a + b w written (a, b), w w = w - 1; a word
      acts on Z[w] x Z, a letter s a sixth turn about a point P_s followed by one step up, the word pq read p(q(.)).
      The centre tie holds when P_y = P_x + Q and P_z = P_x + (1 - w) Q, and, with P_x = 0 and P_y, P_z != 0 of
      coordinates in -3..3, only then; every Q != 0 with coordinates in -3..3 is checked (the family whole, no
      member picked). For each: the elements of count 0 are translations,
      their lattice L is spanned by the translations of X^j (Y X^-1) X^-j and X^j (Z X^-1) X^-j, j = 0..5; one leg,
      x, y or z, conjugates every translation of L to its sixth turn, w L = L, the turn is the identity on L at six
      legs (at no fewer: arithmetic on w, a NOTE), and its matrix on a basis of L has characteristic polynomial
      t^2 - t + 1.
  T2  [exact] Fox calculus on <x, y | xyx = yxy>: the Alexander polynomial is t^2 - t + 1 (each of the two 1 x 1
      minors, up to a unit +-t^k); the same from the three 2 x 2 minors of <x, y, z | yx = xz, xz = zy>.
      [arithmetic, NOTEs] Delta(1) = 1, Delta is symmetric, divides t^6 - 1 and no t^k - 1 with k < 6.
  T3  [exact] The abelian invariant of the closing x^a ~ lap^b (x counts 1, the lap 6) is Z/|a - 6b| (Z where
      a = 6b), by the Smith form of the exponent sums, in both presentations, a = 1..12, b = 0..3; the image of x
      generates it, so it is the count read modulo |a - 6b| [arithmetic, a NOTE]; b = 0 is a shadow.
  T4  [exact in M; model] lambda = lap x^-6 has count 0 [arithmetic, a NOTE]. The lap commutes with each leg in M
      (lap s ~ s lap at count 7, every word of count 7, union-find), so lambda x = x lambda in the group of fractions
      [argument]. In the model x = T = (1,1;0,1), y = (1,0;-1,1), z = x^-1 y x, the lap is -I and lambda is
      -T^-6 = (-1,6;0,-1) (not -T^6), it commutes with x.
  T5  [arithmetic; classical] The geometry of each closing: over the base (2, 3, a), chi = (6 - a)/(6a)
      and |e| = |a - 6b|/(6a); the meet at n <= 5 (S3), x^6 ~ lap (E3), x^6 = 1 (Nil; a shadow), x^(6m) ~ lap^m
      for m >= 2 (H2 x R), the meet at n >= 7 (SL2~), each row's members checked for the signs, the geometry read off
      them by Scott's table [classical: https://doi.org/10.1112/blms/15.5.401]; the count survives whole exactly
      where e = 0, which is where the abelian invariant Z/|a - 6b| (the Smith form of T3) is Z, a = 1..24, b = 0..4;
      at the meet |e| = |chi|, b = 1, n = 2..12 [arithmetic, a NOTE].
Exit 1 on a FAIL; the last line is ALL True or ALL False."""
import sys
from fractions import Fraction
from itertools import product

RESULTS = []


def check(name, ok, info=''):
    RESULTS.append(bool(ok))
    print(('PASS ' if ok else 'FAIL ') + name + ((': ' + str(info)) if info != '' else ''))


def note(name, value):
    """arithmetic that cannot fail, printed and kept out of ALL"""
    print('NOTE [arithmetic] ' + name + ': ' + str(value))


# ================= T1: the flat screw model
def add(p, q): return (p[0] + q[0], p[1] + q[1])
def sub(p, q): return (p[0] - q[0], p[1] - q[1])
def mulw(p): return (-p[1], p[0] + p[1])          # w (a + b w) = a w + b (w - 1)


def rotk(k, p):
    for _ in range(k % 6):
        p = mulw(p)
    return p


def comp(f, g):
    """f after g; a screw (k, v, h) is p -> w^k p + v, height + h"""
    k, v, h = f
    l, u, e = g
    return ((k + l) % 6, add(rotk(k, u), v), h + e)


def sinv(f):
    k, v, h = f
    return ((-k) % 6, rotk(-k, (-v[0], -v[1])), -h)


def turn_about(P):
    return (1, sub(P, mulw(P)), 1)


def screw(word, L):
    """the screw of a word, composed from its first letter's"""
    f = L[word[0]]
    for c in word[1:]:
        f = comp(f, L[c])
    return f


def hnf(vectors):
    """the Hermite normal form basis (rows) of the integer span of 2-vectors"""
    rows = [list(v) for v in vectors if v != (0, 0)]
    basis = []
    for col in (0, 1):
        piv = [r for r in rows if r[col] != 0]
        rest = [r for r in rows if r[col] == 0]
        while len(piv) > 1:
            piv.sort(key=lambda r: abs(r[col]))
            a = piv[0]
            new = [a]
            for r in piv[1:]:
                q = r[col] // a[col]
                r2 = [r[i] - q * a[i] for i in range(2)]
                (new if r2[col] != 0 else rest).append(r2)
            piv = new
        if piv:
            a = piv[0]
            if a[col] < 0:
                a = [-a[0], -a[1]]
            basis.append(a)
        rows = [r for r in rest if any(r)]
    # reduce the first row's second entry modulo the second pivot
    if len(basis) == 2 and basis[1][1] != 0:
        q = basis[0][1] // basis[1][1]
        basis[0] = [basis[0][0] - q * basis[1][0], basis[0][1] - q * basis[1][1]]
    return [tuple(b) for b in basis]


def in_span(v, basis):
    """v in the span of an HNF basis of rank 2 (upper triangular: (a, b), (0, c))"""
    (a, b), (_, c) = basis
    if v[0] % a:
        return False
    r = v[1] - (v[0] // a) * b
    return r % c == 0


def coords(v, basis):
    (a, b), (_, c) = basis
    m = v[0] // a
    n = (v[1] - m * b) // c
    return m, n


box = [q for q in product(range(-3, 4), repeat=2) if q != (0, 0)]
t1 = {'tie': True, 'turn': True, 'invariant': True, 'six': True, 'charpoly': True, 'rank': True}
indices = set()
for Q in box:
    L = {'x': turn_about((0, 0)), 'y': turn_about(Q), 'z': turn_about(sub(Q, mulw(Q)))}   # P_z = (1 - w) Q
    if not (screw('yx', L) == screw('xz', L) == screw('zy', L)):
        t1['tie'] = False
        continue
    X, Y, Z = L['x'], L['y'], L['z']
    gens = []
    for g in (comp(Y, sinv(X)), comp(Z, sinv(X))):
        h = g
        for j in range(6):
            assert h[0] == 0 and h[2] == 0, 'count 0 is a translation'
            gens.append(h[1])
            h = comp(comp(X, h), sinv(X))
    B = hnf(gens)
    if len(B) != 2:
        t1['rank'] = False
        continue
    indices.add(abs(B[0][0] * B[1][1]))
    for s in (X, Y, Z):
        for v in B:
            c = comp(comp(s, (0, v, 0)), sinv(s))
            if c != (0, mulw(v), 0):
                t1['turn'] = False
    if not all(in_span(mulw(v), B) for v in B) or not all(in_span(rotk(5, v), B) for v in B):
        t1['invariant'] = False
    six = comp(comp(screw('x' * 6, L), (0, B[0], 0)), sinv(screw('x' * 6, L)))
    if six != (0, B[0], 0) or screw('x' * 6, L) != (0, (0, 0), 6):
        t1['six'] = False
    # the matrix of the turn on the basis B: rows are the coordinates of w b_i
    m = [coords(mulw(v), B) for v in B]
    tr, det = m[0][0] + m[1][1], m[0][0] * m[1][1] - m[0][1] * m[1][0]
    if (tr, det) != (1, 1):
        t1['charpoly'] = False
check('T1 the centre tie holds as one screw for every Q in the box (%d models)' % len(box), t1['tie'])
check('T1 the translations of count 0 span a lattice L of rank 2', t1['rank'], 'indices in Z[w]: %s' % sorted(indices))
check('T1 one leg (x, y or z) conjugates each translation of L to its sixth turn', t1['turn'])
check('T1 w L = L', t1['invariant'])
check('T1 six legs give L back (x^6 the vertical translation by 6)', t1['six'])
note('T1 no fewer turns give a nonzero lattice vector back: w^k v != v for k = 1..5',
     all(rotk(k, (1, 0)) != (1, 0) and rotk(k, (0, 1)) != (0, 1) for k in range(1, 6)))
conv = all((screw('yx', Lc) == screw('xz', Lc) == screw('zy', Lc)) == (Pz == sub(Py, mulw(Py)))
           for Py in box for Pz in box
           for Lc in [{'x': turn_about((0, 0)), 'y': turn_about(Py), 'z': turn_about(Pz)}])
check('T1 the converse: with P_x = 0 and P_y, P_z != 0 of coordinates in -3..3, the tie holds only at P_z = (1 - w) P_y',
      conv)
check('T1 the turn on L has trace 1 and determinant 1: characteristic polynomial t^2 - t + 1', t1['charpoly'])


# ================= T2: Fox calculus
def padd(p, q, s=1):
    r = dict(p)
    for e, c in q.items():
        r[e] = r.get(e, 0) + s * c
    return {e: c for e, c in r.items() if c}


def pmul(p, q):
    r = {}
    for e, c in p.items():
        for f, d in q.items():
            r[e + f] = r.get(e + f, 0) + c * d
    return {e: c for e, c in r.items() if c}


def normal(p):
    """the associate with lowest exponent 0 and a positive leading coefficient"""
    lo, hi = min(p), max(p)
    q = {e - lo: c for e, c in p.items()}
    if q[hi - lo] < 0:
        q = {e: -c for e, c in q.items()}
    return q


def fox(rel, g):
    """d rel / d g, every generator sent to t; rel a list of (generator, +-1)"""
    out, e = {}, 0
    for h, s in rel:
        if h == g:
            out = padd(out, {e: 1} if s == 1 else {e - 1: -1})
        e += s
    return out


def parse(text):
    return [(c.lower(), 1 if c.islower() else -1) for c in text]


DELTA = {0: 1, 1: -1, 2: 1}
r1 = parse('xyxYXY')
minors1 = [normal(fox(r1, g)) for g in 'xy']
fund = padd(pmul(fox(r1, 'x'), {1: 1, 0: -1}), pmul(fox(r1, 'y'), {1: 1, 0: -1}))
check('T2 <x,y | xyx = yxy>: both 1 x 1 minors are t^2 - t + 1 up to a unit', all(m == DELTA for m in minors1),
      minors1)
check('T2 the fundamental formula: sum of d r / d g (t - 1) = 0 after abelianizing', fund == {})
r2 = [parse('yxZX'), parse('xzYZ')]
A = [[fox(r, g) for g in 'xyz'] for r in r2]
minors2 = []
for drop in range(3):
    cols = [c for c in range(3) if c != drop]
    d = padd(pmul(A[0][cols[0]], A[1][cols[1]]), pmul(A[0][cols[1]], A[1][cols[0]]), -1)
    minors2.append(normal(d))
check('T2 <x,y,z | yx = xz, xz = zy>: the three 2 x 2 minors are t^2 - t + 1 up to a unit',
      all(m == DELTA for m in minors2), minors2)


def pdivmod(num, den):
    """division of polynomials with integer coefficients by a monic den (exponents >= 0)"""
    num = dict(num)
    dd = max(den)
    assert den[dd] == 1
    q = {}
    while num and max(num) >= dd:
        e = max(num)
        c = num[e]
        q[e - dd] = c
        num = padd(num, {f + e - dd: c * g for f, g in den.items()}, -1)
    return q, num


note('T2 Delta(1) = 1 and Delta is symmetric', sum(DELTA.values()) == 1 and
      all(DELTA[e] == DELTA[2 - e] for e in DELTA))
divides = [k for k in range(1, 7) if pdivmod({k: 1, 0: -1}, DELTA)[1] == {}]
note('T2 Delta divides t^6 - 1 and no t^k - 1 with k < 6 (the monodromy has order six)', divides)


# ================= T3: abelian invariants by the Smith form
def smith(rows, ncols):
    """the invariant factors of the cokernel Z^ncols / rowspace(rows): a list of ncols nonnegative integers"""
    A = [list(r) for r in rows]
    m, n = len(A), ncols
    diag = []
    r0 = 0
    for c0 in range(min(m, n)):
        # find a nonzero entry in the remaining block
        piv = None
        for i in range(r0, m):
            for j in range(c0, n):
                if A[i][j]:
                    if piv is None or abs(A[i][j]) < abs(A[piv[0]][piv[1]]):
                        piv = (i, j)
        if piv is None:
            break
        while True:
            i, j = piv
            A[r0], A[i] = A[i], A[r0]
            for row in A:
                row[c0], row[j] = row[j], row[c0]
            p = A[r0][c0]
            done = True
            for i in range(r0 + 1, m):
                q = A[i][c0] // p
                for j in range(c0, n):
                    A[i][j] -= q * A[r0][j]
                if A[i][c0]:
                    done = False
            for j in range(c0 + 1, n):
                q = A[r0][j] // p
                for i in range(r0, m):
                    A[i][j] -= q * A[i][c0]
                if A[r0][j]:
                    done = False
            if done:
                bad = [(i, j) for i in range(r0 + 1, m) for j in range(c0 + 1, n) if A[i][j] % p]
                if not bad:
                    break
                i, j = bad[0]
                for jj in range(c0, n):
                    A[r0][jj] += A[i][jj]
                done = False
            cand = [(i, c0) for i in range(r0, m) if A[i][c0]] + [(r0, j) for j in range(c0, n) if A[r0][j]]
            piv = min(cand, key=lambda ij: abs(A[ij[0]][ij[1]]))
        diag.append(abs(A[r0][c0]))
        r0 += 1
    return diag + [0] * (n - len(diag))


def invariant(diag):
    """the group as a sorted list of cyclic orders, 0 for Z, units dropped"""
    return sorted(d for d in diag if d != 1)


def expsum(word, gens):
    return [sum(s for h, s in parse(word) if h == g) for g in gens]


t3 = True
bad = []
for a in range(1, 13):
    for b in range(0, 4):
        want = invariant([abs(a - 6 * b)])           # Z/1 is the trivial group, Z/0 is Z
        closing3 = 'x' * a + 'XY' * (3 * b)          # x^a (yx)^-3b
        rows3 = [expsum('yxZX', 'xyz'), expsum('xzYZ', 'xyz'), expsum(closing3, 'xyz')]
        closing2 = 's' * a + 'TS' * (3 * b)          # s^a (st)^-3b
        rows2 = [expsum('stsTST', 'st'), expsum(closing2, 'st')]
        g3, g2 = invariant(smith(rows3, 3)), invariant(smith(rows2, 2))
        if g3 != want or g2 != want:
            t3 = False
            bad.append(((a, b), g3, g2))
check('T3 the abelian invariant of x^a ~ lap^b is Z/|a - 6b| in both presentations, a = 1..12, b = 0..3', t3,
      bad[:4] if bad else 'Z at (6,1), (12,2); trivial at (5,1), (7,1); Z/6 at (12,1)')
check('T3 ... and Z exactly at a = 6b', all((invariant(smith([expsum('stsTST', 'st'),
                                                                     expsum('s' * a + 'TS' * (3 * b), 'st')], 2))
                                              == [0]) == (a == 6 * b) for a in range(1, 13) for b in range(0, 4)))


# ================= T4: the longitude
def classes_same(k, u, v):
    """u and v tied in M at count k: union-find over all words of count k"""
    words = [''.join(t) for t in product('xyz', repeat=k)]
    idx = {s: i for i, s in enumerate(words)}
    par = list(range(len(words)))

    def f(i):
        while par[i] != i:
            par[i] = par[par[i]]
            i = par[i]
        return i
    for s in words:
        for i in range(k - 1):
            if s[i:i + 2] in ('yx', 'xz', 'zy'):
                for t in ('yx', 'xz', 'zy'):
                    a, b = f(idx[s]), f(idx[s[:i] + t + s[i + 2:]])
                    if a != b:
                        par[a] = b
    return f(idx[u]) == f(idx[v])


LAPW = 'yx' * 3
note('T4 lambda = lap x^-6 has count 0', len(LAPW) - 6 == 0)
note('T3 the closing x^a lap^-b has count a - 6b, and x - y, y - z are relations, so the invariant is cyclic on x',
     all(sum(expsum('x' * a + 'XY' * (3 * b), 'xyz')) == a - 6 * b for a in range(1, 13) for b in range(0, 4)))
check('T4 the lap commutes with each leg in M: lap s ~ s lap (count 7, exact)',
      all(classes_same(7, LAPW + s, s + LAPW) for s in 'xyz'))


def mm(A, B):
    return (A[0] * B[0] + A[1] * B[2], A[0] * B[1] + A[1] * B[3], A[2] * B[0] + A[3] * B[2],
            A[2] * B[1] + A[3] * B[3])


def minv(A):
    a, b, c, d = A
    assert a * d - b * c == 1
    return (d, -b, -c, a)


TM = (1, 1, 0, 1)
YM = (1, 0, -1, 1)
ZM = mm(mm(minv(TM), YM), TM)
MX = {'x': TM, 'y': YM, 'z': ZM}


def mat(word):
    """the matrix of a word, from its first letter's"""
    A = MX[word[0]]
    for c in word[1:]:
        A = mm(A, MX[c])
    return A


def mpow(A, n):
    """A n times, n != 0, from A (or from its inverse)"""
    B = A if n > 0 else minv(A)
    R = B
    for _ in range(abs(n) - 1):
        R = mm(R, B)
    return R


lapm = mat(LAPW)
lam = mm(lapm, mpow(TM, -6))
check('T4 the model: the centre tie holds and the lap is -I', mat('yx') == mat('xz') == mat('zy') and
      lapm == (-1, 0, 0, -1), ZM)
check('T4 lambda = -T^-6 = (-1,6;0,-1), not -T^6', lam == (-1, 6, 0, -1) and lam != tuple(-e for e in mpow(TM, 6)),
      lam)
check('T4 lambda commutes with x', mm(lam, TM) == mm(TM, lam))


# ================= T5: the geometry of each closing
def chi_e(a, b):
    """chi of the base (2, 3, a) and |e|, the count defect over 6a"""
    return Fraction(6 - a, 6 * a), Fraction(abs(a - 6 * b), 6 * a)


def geometry(chi, e):
    """the Seifert geometries by the sign of chi and whether e vanishes [classical: Scott, The geometries of
    3-manifolds, Bull. London Math. Soc. 15 (1983) 401-487, https://doi.org/10.1112/blms/15.5.401]"""
    sign = (chi > 0) - (chi < 0)
    return {(1, True): 'S3', (1, False): 'S2xR', (0, True): 'Nil', (0, False): 'E3',
            (-1, True): 'SL2~', (-1, False): 'H2xR'}[(sign, e != 0)]


TABLE = [('the meet, n <= 5', [(n, 1) for n in range(2, 6)], 1, True, 'S3'),
         ('x^6 ~ lap (the 0-filling)', [(6, 1)], 0, False, 'E3'),
         ('x^6 = 1 (a shadow)', [(6, 0)], 0, True, 'Nil'),
         ('x^(6m) ~ lap^m, m = 2..6', [(6 * m, m) for m in range(2, 7)], -1, False, 'H2xR'),
         ('the meet, n = 7..12', [(n, 1) for n in range(7, 13)], -1, True, 'SL2~')]
for name, members, sign, e_nonzero, geo in TABLE:
    vals = [chi_e(a, b) for a, b in members]
    check('T5 %s: chi %s, e %s, geometry %s' % (name, {1: '> 0', 0: '= 0', -1: '< 0'}[sign],
                                                 '!= 0' if e_nonzero else '= 0', geo),
          all(((c > 0) - (c < 0)) == sign and (e != 0) == e_nonzero and geometry(c, e) == geo for c, e in vals),
          ['(%s, %s)' % (c, e) for c, e in vals])
note('T5 at the meet (b = 1) |e| = |chi| = |kappa|/(6n), kappa = 6 - n, n = 2..12: one kappa reads both there',
     all(chi_e(n, 1)[1] == abs(chi_e(n, 1)[0]) == Fraction(abs(6 - n), 6 * n) for n in range(2, 13)))
survive = all(((invariant(smith([expsum('stsTST', 'st'), expsum('s' * a + 'TS' * (3 * b), 'st')], 2)) == [0])
               == (chi_e(a, b)[1] == 0) == (a == 6 * b)) for a in range(1, 25) for b in range(0, 5))
check('T5 the count survives whole (the abelian invariant is Z) iff e = 0 iff a = 6b, a = 1..24, b = 0..4', survive)

ok = all(RESULTS)
print('ALL', ok)
sys.exit(0 if ok else 1)
