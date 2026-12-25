"""The closings, the group of the closings, and the quotients of G0 by layers (python3 -I layers.py; standard library
only).

G0 = (Z3 * Z3 * Z3) x| S3 is the group of Q6 modulo L, the letter a read as (a_a, s_a) (a_a the generator of the
a-th factor, s_a the transposition of the two other letters; the library `cosets.py`). P = G0/F4 = Z3 x S3, with
F4 = ker((w, s) -> (eps(w), s)), eps the exponent sum modulo 3: free of rank 4, with the basis u1 = a_y a_x^2,
u2 = a_x a_y a_x, u3 = a_z a_x^2, u4 = a_x a_z a_x (as words of the letters, yyyy xx, xxxx yyyy xxxx, zzzz xx,
xxxx zzzz xxxx). A layer is F4/N with N <= F4 normal in G0; it is abelian when [F4, F4] <= N, and then it is a
finite quotient of A = F4/[F4, F4] = Z^4 by a lattice stable under the action of P by conjugation. Its quotient G0/N,
read beside the length (a word read as its value and its length), holds the eleven rules (a
group with the clauses), and the join is checked on the values: the cube half ([u u u] = [v v v] gives u = v) and the
cancellation of palindromes ([u a u] = [v a v] gives u = v).
 C1 The closing at k at a word X of three letters is X^(2k) w ~ L^k w. In the group of Q6 (with the count) it holds
    at k = 1, 2, 3 at the three words aaa, and at no k = 1, 2, 3 at the other 24.
 C2 The group of the closings, G0 with the closings at k = 1 at the 27 words (X X = 1 modulo L), has order 162 (coset
    enumeration and certificate); its derived subgroup is abelian, so it is a quotient of G0/G0''. G0 with the
    commutators of the conjugates [c_i, g c_j g^-1] added (c_1, c_2, c_3 the commutators of the letters, g a word of
    at most two letters), all in G0'', has order 162 too, so |G0/G0''| <= 162: the group of the closings is G0/G0''.
 L1 The 18 matrices of P on A form a homomorphism into GL(4, Z) and are distinct; each letter acts with characteristic
    polynomial t^4 + t^2 + 1.
 L2 Every P-stable lattice containing qA, q = 2, 3, 4, 5, 7, 8, 9, 11, 13, with the two halves of the join read by
    their operators (1 + c + c^2 one to one at the conjugation c by each element of odd length, 1 + c at even length):
    the join holds exactly at the layers of order 1, 3 and 9; the cube half fails wherever the palindrome half fails;
    the palindrome half holds on every layer of odd order, so on every layer of exponent 3, 5, 7, 9, 11, 13.
 L3 On every layer with |G0/N| <= 1500 the two halves read on the elements agree with the operators (the palindrome
    half at one element of each conjugacy class: the conjugation carries it to the others), and the words of one
    length reach every element of their length modulo 6 from some length on.
 L4 The three quotients that hold the join have orders 18, 54, 162; at 54 and 162 the letters generate, with the
    letters of the affine group of F3[t]/(t+1)^j (j = 2, 3; x = (t, 0), y = (t, t^2), z = (t, -t^2)), a subgroup that
    projects one to one onto both; at 162 the part of length 0 modulo 6 is abelian of order 27.
 M1 The kernel M of G0 onto each of the three, M = F4 (rank 4), N54 (rank 10), G0'' (rank 28), is free; on
    H1(M, Q) = M^ab (x) Q, with G0 acting by conjugation, the kernel of 1 + c + c^2 at the letter x spans, under the
    three letters, the whole module: 4 of 4, 10 of 10, 28 of 28.
 H1 The quotients G0/N with F4/N abelian of exponent 2 and 5 (N the normal closure of the commutators of u1..u4 and
    their squares, or fifth powers) have orders 288 and 11250. Beside the length they hold every congruence of Q6 (a
    quotient of its group). On the cosets of the layer, the cube map fails to be one to one on 6 of the 9 cosets of
    odd length in both, the square map on 5 of the 9 of even length at exponent 2 and on none at exponent 5: each
    fails a half of the join, and every element is the value of words of every length of its class modulo 6 from
    some length on.
Exit 1 on a FAIL; the last line is ALL True or ALL False."""
import itertools
import os
import sys
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cosets import (enumerate_cosets, certify, word, inverse, RegularGroup, trace, ID, transposition, pmul,   # noqa: E402
                    wmul, wact, winv, pinv, mul, ev, gpow, LAP, strings, inv as ginv)

RESULTS = []
NAMES = 'xyz'


def check(name, ok, detail=''):
    RESULTS.append(bool(ok))
    print('%s %s%s' % ('PASS' if ok else 'FAIL', name, (': ' + detail) if detail else ''))


# ---------------------------------------------------------------- C1: the closings in the group of Q6
theorem, false = [], []
for X in strings(3):
    g = ev(X)
    holds = [gpow(g, 2 * k) == gpow(LAP, k) for k in (1, 2, 3)]
    (theorem if all(holds) else false if not any(holds) else []).append(X)
check('C1 the closings at k = 1, 2, 3 hold at xxx, yyy, zzz and at none of the other 24 words',
      sorted(theorem) == ['xxx', 'yyy', 'zzz'] and len(false) == 24)

# ---------------------------------------------------------------- C2: the group of the closings
CLAUSES = [word(NAMES[p] + NAMES[q] * 3 + NAMES[r].upper() + NAMES[q].upper() * 3, NAMES)
           for p, q, r in itertools.permutations(range(3))]
G0REL = CLAUSES + [word('xxxxxx', NAMES)]
closings = [word(X + X, NAMES) for X in strings(3)]
rels = G0REL + closings
tab = enumerate_cosets(3, rels)
G = RegularGroup(tab)
els = range(G.n)
ginvs = {a: next(b for b in els if G.mul(a, b) == 0) for a in els}
comm = lambda a, b: G.mul(G.mul(ginvs[a], ginvs[b]), G.mul(a, b))
commset = {comm(a, b) for a in els for b in els}
derived, frontier = {0}, [0]
while frontier:
    nxt = []
    for c in frontier:
        for d in commset:
            e = G.mul(c, d)
            if e not in derived:
                derived.add(e)
                nxt.append(e)
    frontier = nxt
abelian = all(G.mul(a, b) == G.mul(b, a) for a in derived for b in derived)
cw = [word('XYxy', NAMES), word('XZxz', NAMES), word('YZyz', NAMES)]
conj_words = [''] + [a for a in NAMES] + [a + b for a in NAMES for b in NAMES]
second = []
for ci in cw:
    for cj in cw:
        for g in conj_words:
            gw = word(g, NAMES)
            cjg = gw + cj + inverse(gw)
            second.append(inverse(ci) + inverse(cjg) + ci + cjg)
tab2 = enumerate_cosets(3, G0REL + second)
check('C2 the group of the closings has order 162, its derived subgroup abelian of order %d; G0 modulo the second '
      'commutators listed has order 162' % len(derived),
      certify(tab, rels) and len(tab) == 162 and abelian and certify(tab2, G0REL + second) and len(tab2) == 162,
      'orders %d and %d' % (len(tab), len(tab2)))

# ---------------------------------------------------------------- G0 and F4
E0 = ((), ID)


def g0mul(*gs):
    w, s = gs[0]
    for (w2, s2) in gs[1:]:
        w, s = wmul(w, wact(s, w2)), pmul(s, s2)
    return (w, s)


def g0inv(g):
    w, s = g
    si = pinv(s)
    return (wact(si, winv(w)), si)


LETG = [(((a, 1),), transposition(a)) for a in range(3)]


def g0ev(text):
    g = E0
    for ch in text:
        g = g0mul(g, LETG[NAMES.index(ch)])
    return g


def xw(i, e=1):
    return (((i, e % 3),), ID) if e % 3 else E0


def eps(w):
    return sum(e for (_, e) in w) % 3


def parity(s):
    return 0 if s in [(0, 1, 2), (1, 2, 0), (2, 0, 1)] else 1


def q(g):
    return (eps(g[0]), g[1])


def qmul(a, b):
    return ((a[0] + b[0]) % 3, pmul(a[1], b[1]))


def in_F4(g):
    return g[1] == ID and eps(g[0]) == 0


A1, A2 = xw(0), xw(0, 2)
BASIS = [g0mul(xw(1), A2), g0mul(A1, xw(1), A1), g0mul(xw(2), A2), g0mul(A1, xw(2), A1)]
UWORDS = ['yyyyxx', 'xxxxyyyyxxxx', 'zzzzxx', 'xxxxzzzzxxxx']
assert all(g0ev(w) == b for w, b in zip(UWORDS, BASIS))


def fred(w):
    out = []
    for c in w:
        if out and out[-1] == -c:
            out.pop()
        else:
            out.append(c)
    return out


def fev(fw):
    g = E0
    for c in fw:
        b = BASIS[abs(c) - 1]
        g = g0mul(g, b if c > 0 else g0inv(b))
    return g


def rs_rewrite(w):
    """Reidemeister-Schreier: an element of F4 (a reduced word of the free product with exponent sum 0) in u1..u4,
    for the transversal 1, a_x, a_x^2: the Schreier generator of a_y at the coset a_x^c is u1, u2, (u1 u2)^-1 for
    c = 0, 1, 2 (of a_z: u3, u4, (u3 u4)^-1), and that of a_x is trivial"""
    out, c = [], 0
    for (i, e) in w:
        for _ in range(e):
            if i:
                k = 1 if i == 1 else 3
                out += [k] if c == 0 else [k + 1] if c == 1 else [-(k + 1), -k]
            c = (c + 1) % 3
    assert c == 0
    return fred(out)


assert all(fev(rs_rewrite(b[0])) == b for b in BASIS)


def conj(c, g):
    return g0mul(c, g, g0inv(c))


def transversal():
    return [g0mul(xw(0, i), ((), s)) for i in range(3) for s in itertools.permutations(range(3))]


# ---------------------------------------------------------------- integer linear algebra on Z^4
I4 = tuple(tuple(int(i == j) for j in range(4)) for i in range(4))


def mm(a, b):
    return tuple(tuple(sum(a[i][k] * b[k][j] for k in range(4)) for j in range(4)) for i in range(4))


def madd(*ms):
    return tuple(tuple(sum(m[i][j] for m in ms) for j in range(4)) for i in range(4))


def app(m, v):
    a, b, c, d = v
    return tuple(0 + r[0] * a + r[1] * b + r[2] * c + r[3] * d for r in m)


def cols(m):
    return [tuple(m[i][j] for i in range(4)) for j in range(4)]


def phi2(m):
    return madd(I4, m)


def phi3(m):
    return madd(I4, m, mm(m, m))


def charpoly(m):
    """Faddeev-LeVerrier: [1, c1, c2, c3, c4]"""
    coeffs, Mk, c = [1], I4, Fraction(1)
    for k in range(1, 5):
        if k > 1:
            Mk = madd(mm(m, Mk), tuple(tuple(c * x for x in r) for r in I4))
        AM = mm(m, Mk)
        c = Fraction(-sum(AM[i][i] for i in range(4)), k)
        coeffs.append(c)
    return [int(x) for x in coeffs]


def hnf(vectors):
    """the row Hermite normal form of a full-rank lattice of Z^4"""
    rows = [list(v) for v in vectors if any(v)]
    H = []
    for col in range(4):
        piv, rest = None, []
        for r in rows:
            if r[col] == 0:
                rest.append(r)
                continue
            if piv is None:
                piv = r
                continue
            a, b = piv, r
            while b[col] != 0:
                k = a[col] // b[col]
                a = [x - k * y for x, y in zip(a, b)]
                a, b = b, a
            piv = a
            if any(b):
                rest.append(b)
        assert piv is not None
        if piv[col] < 0:
            piv = [-x for x in piv]
        H.append(piv)
        rows = rest
    for i in range(4):
        for j in range(i):
            k = H[j][i] // H[i][i]
            H[j] = [x - k * y for x, y in zip(H[j], H[i])]
    return tuple(tuple(r) for r in H)


def index(H):
    r = 1
    for i in range(4):
        r *= H[i][i]
    return r


def lreduce(v, H):
    v = list(v)
    for i in range(4):
        k = v[i] // H[i][i]
        if k:
            v = [x - k * y for x, y in zip(v, H[i])]
    return tuple(v)


def reps(H):
    return list(itertools.product(*[range(H[i][i]) for i in range(4)]))


# ---------------------------------------------------------------- L1: the module A with the action of P
TRP = {q(c): c for c in transversal()}
PL = sorted(TRP)


def ab(fw):
    v = [0, 0, 0, 0]
    for c in fw:
        v[abs(c) - 1] += 1 if c > 0 else -1
    return tuple(v)


def matrix(c):
    cs = [ab(rs_rewrite(conj(c, u)[0])) for u in BASIS]
    return tuple(tuple(cs[j][i] for j in range(4)) for i in range(4))


M = {p: matrix(TRP[p]) for p in PL}
LETP = [q(x) for x in LETG]
odd = lambda p: parity(p[1]) == 1
check('L1 the 18 matrices form a homomorphism of P into GL(4, Z), distinct; each letter t^4 + t^2 + 1',
      all(M[qmul(a, b)] == mm(M[a], M[b]) for a in PL for b in PL) and len(set(M.values())) == 18
      and all(charpoly(M[p]) == [1, 0, 1, 0, 1] for p in LETP))

# ---------------------------------------------------------------- L2: every layer of exponent dividing q
CUBE_OPS = [(p, phi3(M[p])) for p in PL if odd(p)]
PAL_OPS = [(p, phi2(M[p])) for p in PL if not odd(p)]


def injective(op, L):
    return index(hnf(cols(op) + list(L))) == 1


def verdict(L):
    return all(injective(o, L) for _, o in CUBE_OPS), all(injective(o, L) for _, o in PAL_OPS)


def submodules(qq, prime):
    base = [tuple(qq * int(i == j) for j in range(4)) for i in range(4)]
    vecs = itertools.product(range(qq), repeat=4)
    if prime:
        vecs = (v for v in vecs if any(v) and v[next(i for i in range(4) if v[i])] == 1)
    cyc = {hnf(base)}
    for v in vecs:
        cyc.add(hnf([app(m, v) for m in M.values()] + base))
    mods, fr = set(cyc), list(cyc)
    while fr:
        new = []
        for a in fr:
            for b in cyc:
                s = hnf(list(a) + list(b))
                if s not in mods:
                    mods.add(s)
                    new.append(s)
        fr = new
    return mods


QS = [(2, True), (3, True), (4, False), (5, True), (7, True), (8, False), (9, False), (11, True), (13, True)]
LAYERS = []
for qq, prime in QS:
    for L in submodules(qq, prime):
        c, p = verdict(L)
        LAYERS.append((qq, L, index(L), c, p))
good = {(qq, n) for qq, L, n, c, p in LAYERS if c and p}
check('L2 the join holds exactly on the layers of order 1, 3, 9 (of %d layers at q = 2 to 13)' % len(LAYERS),
      {n for _, n in good} == {1, 3, 9} and all(n in (1, 3, 9) for _, _, n, c, p in LAYERS if c and p))
check('L2 the cube half fails wherever the palindrome half fails', all(p or not c for _, _, _, c, p in LAYERS))
check('L2 the palindrome half holds exactly on the layers of odd order',
      all(p == (n % 2 == 1) for _, _, n, _, p in LAYERS)
      and all(p for qq, _, _, _, p in LAYERS if qq in (3, 5, 7, 9, 11, 13)))

# ---------------------------------------------------------------- L3: the quotients as groups
FC = {}
for p1 in PL:
    for p2 in PL:
        f = g0mul(g0inv(TRP[qmul(p1, p2)]), g0mul(TRP[p1], TRP[p2]))
        FC[(p1, p2)] = ab(rs_rewrite(f[0]))
LETA = [(q(x), ab(rs_rewrite(g0mul(g0inv(TRP[q(x)]), x)[0]))) for x in LETG]
PINV = {p: next(r for r in PL if qmul(p, r) == (0, ID)) for p in PL}
grP = lambda p: (4 * p[0] + 3 * parity(p[1])) % 6


class Quotient:
    """G0/N for a P-stable lattice L of A: (p, a) read as s(p) a"""

    def __init__(self, L):
        self.L = L

    def mul(self, g, h):
        (p1, a1), (p2, a2) = g, h
        v = app(M[PINV[p2]], a1)
        f = FC[(p1, p2)]
        return (qmul(p1, p2), lreduce(tuple(f[i] + v[i] + a2[i] for i in range(4)), self.L))

    def letters(self):
        return [(p, lreduce(a, self.L)) for p, a in LETA]

    def elements(self):
        return [(p, a) for p in PL for a in reps(self.L)]


def conjugacy_reps(S, xs):
    """one element of each class of xs (a union of conjugacy classes of G0/N) under conjugation, by the letters, which
    generate G0/N"""
    els = S.elements()
    one = next(g for g in els if S.mul(g, g) == g)
    lets = S.letters()
    pairs = [(a, next(e for e in els if S.mul(a, e) == one)) for a in lets]
    left, reps = set(xs), []
    for x in xs:
        if x in left:
            reps.append(x)
            left.discard(x)
            todo = [x]
            while todo:
                y = todo.pop()
                for a, ai in pairs:
                    z = S.mul(S.mul(a, y), ai)
                    if z in left:
                        left.discard(z)
                        todo.append(z)
    return reps


def halves_on_elements(S):
    els = S.elements()
    oddels = [g for g in els if odd(g[0])]
    cube = len({(grP(g[0]), S.mul(S.mul(g, g), g)) for g in oddels}) == len(oddels)
    # the palindrome half at x' = h x h^-1 is the one at x carried by the conjugation by h: u x' u = h (v x v) h^-1 at
    # u = h v h^-1, and the conjugation is a bijection of the odd elements keeping grP (both read on the image in P,
    # through the homomorphisms to S3 and to Z3 x Z2). So one x of each conjugacy class decides it
    pal = all(len({(grP(u[0]), S.mul(S.mul(u, x), u)) for u in oddels}) == len(oddels)
              for x in conjugacy_reps(S, oddels))
    return cube, pal


def covered(S, nmax=60):
    allc = {}
    for g in S.elements():
        allc.setdefault(grP(g[0]), set()).add(g)
    lets = S.letters()
    cur, full = set(lets), []
    for n in range(1, nmax + 1):
        full.append(cur == allc[n % 6])
        cur = {S.mul(g, l) for g in cur for l in lets}
    return any(all(full[n - 1] for n in range(n0, nmax + 1)) for n0 in range(1, nmax - 11))


agree, cover_ok, nsmall = True, True, 0
for qq, L, n, c, p in LAYERS:
    if 18 * n <= 1500:
        S = Quotient(L)
        agree &= halves_on_elements(S) == (c, p)
        cover_ok &= covered(S)
        nsmall += 1
check('L3 on the %d layers with |G0/N| <= 1500 the halves on the elements agree with the operators; the words of one '
      'length reach their class modulo 6' % nsmall, agree and cover_ok)

# ---------------------------------------------------------------- L4: the three quotients
def pmod(poly, j):
    m = [1]
    for _ in range(j):
        m = [((m[i - 1] if i > 0 else 0) + (m[i] if i < len(m) else 0)) % 3 for i in range(len(m) + 1)]
    poly = [x % 3 for x in poly]
    while len(poly) >= len(m):
        lead = poly[-1]
        if lead:
            off = len(poly) - len(m)
            for i in range(len(m)):
                poly[off + i] = (poly[off + i] - lead * m[i]) % 3
        poly.pop()
    return tuple(poly + [0] * (j - len(poly)))


def affine(j):
    def ptm(a, b):
        r = [0] * (len(a) + len(b))
        for i, x in enumerate(a):
            for k, y in enumerate(b):
                r[i + k] += x * y
        return pmod(r, j)
    t, one, zero = pmod([0, 1], j), pmod([1], j), pmod([0], j)
    gens = [(t, zero), (t, pmod([0, 0, 1], j)), (t, pmod([0, 0, 2], j))]

    def amul(g, h):
        return (ptm(g[0], h[0]), tuple((x + y) % 3 for x, y in zip(ptm(g[0], h[1]), g[1])))
    return amul, gens, (one, zero)


good_layers = sorted((n, L) for qq, L, n, c, p in LAYERS if c and p and qq == 3)
orders = [18 * n for n, _ in good_layers]
iso = True
for n, L in good_layers:
    if n == 1:
        continue
    S = Quotient(L)
    amul, agens, aone = affine({3: 2, 9: 3}[n])
    gens = list(zip(S.letters(), agens))
    start = ((0, ID), (0, 0, 0, 0)), aone
    seen, fr = {start}, [start]
    while fr:
        nx = []
        for g, h in fr:
            for x, y in gens:
                k = (S.mul(g, x), amul(h, y))
                if k not in seen:
                    seen.add(k)
                    nx.append(k)
        fr = nx
    iso &= len(seen) == len({g for g, _ in seen}) == len({h for _, h in seen}) == 18 * n
S162 = Quotient(good_layers[-1][1])
zero = [g for g in S162.elements() if grP(g[0]) == 0]
check('L4 the three quotients: orders %s; at 54 and 162 the affine models; at 162 the length-0 part abelian of '
      'order 27' % orders, orders == [18, 54, 162] and iso and len(zero) == 27
      and all(S162.mul(g, h) == S162.mul(h, g) for g in zero for h in zero))

# ---------------------------------------------------------------- M1: the modules
def layer_values(j):
    if j == 1:
        return [(0,)] * 4
    amul, agens, aone = affine(j)
    vals = []
    for w in UWORDS:
        g = aone
        for ch in w:
            g = amul(g, agens[NAMES.index(ch)])
        assert g[0] == aone[0]
        vals.append(g[1])
    return vals


def vadd(a, b):
    return tuple((x + y) % 3 for x, y in zip(a, b))


def module_test(j):
    vals = layer_values(j)
    zero = tuple(0 for _ in vals[0])
    reps_, order = {zero: []}, [zero]
    i = 0
    while i < len(order):
        v = order[i]
        i += 1
        for k in range(4):
            for s in (1, -1):
                w = vadd(v, vals[k] if s > 0 else tuple((-x) % 3 for x in vals[k]))
                if w not in reps_:
                    reps_[w] = reps_[v] + [s * (k + 1)]
                    order.append(w)
    gens, gindex = [], {}
    for v in order:
        for k in range(4):
            w = vadd(v, vals[k])
            fw = fred(reps_[v] + [k + 1] + [-c for c in reversed(reps_[w])])
            if fw:
                gindex[(v, k)] = len(gens)
                gens.append(fw)
    n = len(gens)

    def rewrite_ab(fw):
        vec, v = [0] * n, zero
        for c in fw:
            k = abs(c) - 1
            if c > 0:
                if (v, k) in gindex:
                    vec[gindex[(v, k)]] += 1
                v = vadd(v, vals[k])
            else:
                v = vadd(v, tuple((-x) % 3 for x in vals[k]))
                if (v, k) in gindex:
                    vec[gindex[(v, k)]] -= 1
        assert v == zero
        return vec

    def action(x):
        cs = []
        for fw in gens:
            g = conj(x, fev(fw))
            assert in_F4(g)
            cs.append(rewrite_ab(rs_rewrite(g[0])))
        return [[Fraction(cs[c][r]) for c in range(n)] for r in range(n)]

    rho = [action(x) for x in LETG]
    ident = [[Fraction(int(i == k)) for k in range(n)] for i in range(n)]
    mmul = lambda a, b: [[sum(a[i][k] * b[k][jj] for k in range(n)) for jj in range(n)] for i in range(n)]
    t2 = mmul(rho[0], rho[0])
    phi = [[ident[i][k] + rho[0][i][k] + t2[i][k] for k in range(n)] for i in range(n)]

    def kernel(a):
        m = [row[:] for row in a]
        piv, r = [], 0
        for c in range(n):
            pr = next((i for i in range(r, n) if m[i][c]), None)
            if pr is None:
                continue
            m[r], m[pr] = m[pr], m[r]
            f = m[r][c]
            m[r] = [x / f for x in m[r]]
            for i in range(n):
                if i != r and m[i][c]:
                    g = m[i][c]
                    m[i] = [x - g * y for x, y in zip(m[i], m[r])]
            piv.append(c)
            r += 1
        out = []
        for fc in [c for c in range(n) if c not in piv]:
            v = [Fraction(0)] * n
            v[fc] = Fraction(1)
            for i, pc in enumerate(piv):
                v[pc] = -m[i][fc]
            out.append(v)
        return out

    def basis(vectors):
        bas, pv = [], []
        for v in vectors:
            v = v[:]
            for p_, b in zip(pv, bas):
                if v[p_]:
                    f = v[p_] / b[p_]
                    v = [x - f * y for x, y in zip(v, b)]
            nz = [i for i in range(n) if v[i]]
            if nz:
                pv.append(nz[0])
                bas.append(v)
        return bas

    span = basis(kernel(phi))
    changed = True
    while changed:
        changed = False
        for r in rho:
            for v in list(span):
                w = [sum(r[i][k] * v[k] for k in range(n)) for i in range(n)]
                nb = basis(span + [w])
                if len(nb) > len(span):
                    span, changed = nb, True
    t3 = mmul(t2, rho[0])
    return n, len(span), mmul(t3, t3) == ident


mods = [module_test(j) for j in (1, 2, 3)]
check('M1 the kernel of 1 + c + c^2 at x spans the module: %s' % ', '.join('%d of %d' % (s, n) for n, s, _ in mods),
      [(n, s) for n, s, _ in mods] == [(4, 4), (10, 10), (28, 28)] and all(t6 for _, _, t6 in mods))

# ---------------------------------------------------------------- H1: the halves at exponent 2 and 5
uw = [word(w, NAMES) for w in UWORDS]
commutators = [inverse(uw[i]) + inverse(uw[j]) + uw[i] + uw[j] for i in range(4) for j in range(i + 1, 4)]
tab18 = enumerate_cosets(3, G0REL + [word('xxxxYYYY', NAMES)])
G18 = RegularGroup(tab18)
expect = {2: (288, 6, 5), 5: (11250, 6, 0)}
for e in (2, 5):
    rels = G0REL + commutators + [u * e for u in uw]
    tabq = enumerate_cosets(3, rels)
    H = RegularGroup(tabq)
    image = [trace(tab18, 0, H.words[g]) for g in range(H.n)]
    expsum = [sum(1 if c % 2 == 0 else -1 for c in H.words[g]) for g in range(H.n)]
    length = [x % 2 for x in expsum]
    cosets = {}
    for g in range(H.n):
        cosets.setdefault(image[g], []).append(g)
    cube_bad = sq_bad = 0
    for c, members in cosets.items():
        par = length[members[0]]
        k = 3 if par else 2
        if len({H.power(g, k) for g in members}) < len(members):
            if par:
                cube_bad += 1
            else:
                sq_bad += 1
    lets = [H.gen(i) for i in range(3)]
    gr = {}
    for g in range(H.n):
        gr.setdefault(expsum[g] % 6, set()).add(g)
    cur, full = set(lets), []
    for n in range(1, 61):
        full.append(cur == gr[n % 6])
        cur = {H.mul(g, l) for g in cur for l in lets}
    reach = any(all(full[n - 1:]) for n in range(1, 49))
    got = (H.n, cube_bad, sq_bad)
    check('H1 exponent %d: order %d; the cube map fails on %d of 9 odd cosets, the square map on %d of 9 even cosets'
          % ((e,) + expect[e]), certify(tabq, rels) and got == expect[e] and len(cosets) == 18 and reach,
          'got %s' % (got,))

ok = all(RESULTS)
print('ALL', ok)
sys.exit(0 if ok else 1)
