"""The cover E: the twelve cubes, the congruence of five letters, and the cube congruence along the host step
(python3 -I twelvecubes.py; standard library only).

G0 = (Z3 * Z3 * Z3) x| S3 is the group of Q6 modulo L, the letter a read as (a_a, s_a) (the library `cosets.py`).
F4 = ker((w, s) -> (eps(w), s)), eps the exponent sum modulo 3, is free with the basis u1 = a_y a_x^2,
u2 = a_x a_y a_x, u3 = a_z a_x^2, u4 = a_x a_z a_x (written a, b, c, d below, capitals for the inverses), and an
element (v, id) of F4 is written in this basis by Reidemeister-Schreier for the transversal 1, a_x, a_x^2 of F4 in
Z3 * Z3 * Z3 (the Schreier generator of a_y at a_x^k is u1, u2, (u1 u2)^-1 for k = 0, 1, 2, of a_z likewise with u3,
u4, that of a_x trivial). Each rewriting is checked by evaluating the word back. The 18 elements (a_x^k, s) are a
transversal of F4 in G0, so the normal closure in G0 of a set of elements of F4 is the normal closure in F4 of their
18 conjugates each. t = xxxyyy = (1, (x y z)) is the turn and c = xx = (a_x^2, 1) the host step, G0^+ = <t> * <c>, and
G0^+/F4 = Z3^2 (the cycle of s and eps), with the diagonals <tc> and <t^-1 c>. M = F4/[F4, F4] = Z^4 (the exponent
sums), and Lambda^2 M = [F4, F4]/gamma_3(F4) = Z^6, an element of [F4, F4] sent there by its Magnus coefficients
a_ij (i < j): the sum, over the pairs of positions p < q holding u_i^e and u_j^f, of e f.

The commutation closure. Let P be a set of pairs of basis letters whose commutators are known to lie in a normal
subgroup K of G0 inside F4. A relator of K, cyclically permuted (a conjugation) and with a letter cancelled against its
inverse whenever every letter between them commutes with it by P (an equality modulo the commutators of P), that ends
as a commutator of two basis letters adds that pair to P, with the 18 conjugates of its commutator as new relators. Once
P holds the six pairs, K contains the commutators of a free basis, hence [F4, F4].
 T1 The twelve classes: the cyclically reduced words of at most six syllables in t and c whose image
    in G0^+/F4 lies in <t> or in <c>, up to cyclic permutation, are 22; leaving out the four of one syllable (whose
    cubes are 1) and the six of image 0 (on both diagonals) leaves 12, four of four syllables and eight of six.
 T2 Each of the twelve cubes, and each of its 18 conjugates, lies in [F4, F4]: in F4 with exponent sums 0 in the basis.
 T3 The normal closure in G0 of the twelve cubes is [F4, F4]: the commutation closure of their conjugates reaches the
    six pairs. So these twelve cubes give [F4, F4].
 T4 The congruence z xxx z ~ y z x z y of five letters: (zxxxz)^-1 yzxzy lies in [F4, F4] and its normal closure is
    [F4, F4] (the commutation closure of its conjugates reaches the six pairs).
 T5 Modulo gamma_3: the conjugates of the twelve cubes span Lambda^2 M = Z^6 (determinant 1), and the six commutators of
    the basis map to its basis, so [F4, F4] maps onto Lambda^2 M, of rank six.
 T6 The cube congruence along the host step, (c v)^3 ~ c^3 at v in the layer F4. For every
    reduced word v of length at most two in the basis, (c v)^3 lies in [F4, F4], so the rule holds on every G0/N with
    [F4, F4] <= N <= F4. It fails in Q6: at v = u1 = yyyyxx, (xx yyyyxx)^3 and x^24 differ in G0 and agree modulo
    [F4, F4]. The pair (xxyy)^3 x, x^13 of the proof also differs in G0 and agrees modulo [F4, F4], as the cube of xxyy,
    whose image in G0^+/F4 is a non-zero element of <c>; but yy is not in F4 (its exponent sum is 2).
 T7 Modulo gamma_3, the normal closure of the instances is the part of Lambda^2 M fixed by c, of rank four. The images
    of the instances at the v of T6 and of their conjugates are each fixed by Lambda^2 of the matrix of c (as (c v)^3
    commutes with c v, which acts on Lambda^2 M as c does, and the fixed part is kept by G0, c being central modulo F4,
    so the closure lies in it), they span a lattice of rank four, which is that of the fixed part, and the lattice is
    saturated (its 4 x 4 minors have gcd 1), so it is the fixed part. So the rule alone does not give E.
 T8 The cubes of all of G0^+ give N54: G0 with the relator (tc)^3 has order 54 (coset enumeration and certificate),
    and there every element of G0^+ has cube 1. So the normal closure of the cubes of G0^+ lies in N_3 = <<(tc)^3>> and
    contains it.
Exit 1 on a FAIL; the last line is ALL True or ALL False."""
import itertools
import os
import sys
from fractions import Fraction
from math import gcd

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cosets import (enumerate_cosets, certify, word, RegularGroup, ID, transposition, pmul, wmul, wact,   # noqa: E402
                    winv, pinv)

RESULTS = []
NAMES = 'xyz'


def check(name, ok, detail=''):
    RESULTS.append(bool(ok))
    print('%s %s%s' % ('PASS' if ok else 'FAIL', name, (': ' + detail) if detail else ''))


# ---------------------------------------------------------------- G0, F4 and the rewriting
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


def g0pow(g, k):
    r = E0
    for _ in range(k):
        r = g0mul(r, g)
    return r


TRANS = [((((0, k),) if k else ()), tuple(s)) for k in range(3) for s in itertools.permutations(range(3))]
BASIS = {'a': g0ev('yyyyxx'), 'b': g0ev('xxxxyyyyxxxx'), 'c': g0ev('zzzzxx'), 'd': g0ev('xxxxzzzzxxxx')}
assert BASIS == {'a': (((1, 1), (0, 2)), ID), 'b': (((0, 1), (1, 1), (0, 1)), ID),
                 'c': (((2, 1), (0, 2)), ID), 'd': (((0, 1), (2, 1), (0, 1)), ID)}
SCHREIER = {1: ['a', 'b', 'BA'], 2: ['c', 'd', 'DC']}


def freered(w):
    out = []
    for ch in w:
        if out and out[-1] == ch.swapcase():
            out.pop()
        else:
            out.append(ch)
    return ''.join(out)


def uword_elt(w):
    g = E0
    for ch in w:
        u = BASIS[ch.lower()]
        g = g0mul(g, u if ch.islower() else g0inv(u))
    return g


def in_f4(g):
    return g[1] == ID and sum(e for (_, e) in g[0]) % 3 == 0


def rewrite(g):
    """an element of F4 in the basis, by Reidemeister-Schreier, checked by evaluating it back"""
    assert in_f4(g)
    out, k = [], 0
    for (f, e) in g[0]:
        for _ in range(e):
            if f:
                out.append(SCHREIER[f][k])
            k = (k + 1) % 3
    w = freered(''.join(out))
    assert uword_elt(w) == g
    return w


def expsums(w):
    return tuple(w.count(ch) - w.count(ch.upper()) for ch in 'abcd')


def cycred(w):
    w = freered(w)
    while len(w) >= 2 and w[0] == w[-1].swapcase():
        w = w[1:-1]
    return w


def conjugates(g):
    """the rewritten 18 conjugates of an element of F4 by the transversal"""
    return [cycred(rewrite(g0mul(h, g, g0inv(h)))) for h in TRANS]


# ---------------------------------------------------------------- the commutation closure
def cancel_once(w, P):
    for i in range(len(w)):
        for j in range(i + 1, len(w)):
            if w[j] == w[i].swapcase() and all(frozenset((w[i].lower(), w[k].lower())) in P for k in range(i + 1, j)):
                return w[:i] + w[i + 1:j] + w[j + 1:]
    return None


def reduce_mod(w, P):
    """cancel along commuting letters, cyclically, until nothing cancels"""
    while True:
        for r in range(max(1, len(w))):
            v = cancel_once(w[r:] + w[:r], P)
            if v is not None:
                w = v
                break
        else:
            return w


def as_commutator(w):
    if len(w) == 4:
        for r in range(4):
            v = w[r:] + w[:r]
            if v[0].lower() != v[1].lower() and v[2] == v[0].swapcase() and v[3] == v[1].swapcase():
                return frozenset((v[0].lower(), v[1].lower()))
    return None


def closure(relators):
    P, rels, seen, steps = set(), list(relators), set(relators), []
    grew = True
    while grew and len(P) < 6:
        grew = False
        for r in list(rels):
            pair = as_commutator(reduce_mod(r, P))
            if pair and pair not in P:
                P.add(pair)
                steps.append(r)
                grew = True
                x, y = sorted(pair)
                for n in conjugates(uword_elt(x + y + x.upper() + y.upper())):
                    if n not in seen:
                        seen.add(n)
                        rels.append(n)
    return P, steps


ALL_PAIRS = {frozenset(p) for p in itertools.combinations('abcd', 2)}

# ---------------------------------------------------------------- T1: the twelve classes
T = ((), pmul(transposition(0), transposition(1)))
CC = (((0, 2),), ID)
assert T == g0ev('xxxyyy') and CC == g0ev('xx')


def syllable_words(most):
    for n in range(1, most + 1):
        for first in 'tc':
            other = 'c' if first == 't' else 't'
            syms = [first if i % 2 == 0 else other for i in range(n)]
            for es in itertools.product((1, 2), repeat=n):
                if n == 1 or syms[0] != syms[-1]:
                    yield tuple(zip(syms, es))


def image(w):
    return (sum(e for s, e in w if s == 't') % 3, sum(e for s, e in w if s == 'c') % 3)


def plus_image(g):
    """the image in G0^+/F4 = Z3^2 of an element of even length: the power of the cycle of t in s, and eps"""
    return ([ID, T[1], pmul(T[1], T[1])].index(g[1]), sum(e for (_, e) in g[0]) % 3)


def tc_elt(w):
    g = E0
    for s, e in w:
        g = g0mul(g, g0pow(T if s == 't' else CC, e))
    return g


CLASSES = {}
for w in syllable_words(6):
    if 0 in image(w):
        CLASSES.setdefault(min(w[i:] + w[:i] for i in range(len(w))), w)
TWELVE = sorted(k for k in CLASSES if len(k) > 1 and image(k) != (0, 0))
check('T1 the cyclic words of at most six syllables with image in <t> or <c> are 22; without one syllable or image 0 '
      'they are 12, four of four syllables and eight of six',
      len(CLASSES) == 22 and len(TWELVE) == 12 and sorted(len(k) for k in TWELVE) == [4] * 4 + [6] * 8,
      '%d classes, %d kept' % (len(CLASSES), len(TWELVE)))

# ---------------------------------------------------------------- T2, T3: the cubes and their normal closure
CUBES = [g0pow(tc_elt(k), 3) for k in TWELVE]
CUBE_RELS = sorted({r for g in CUBES for r in conjugates(g)}, key=lambda r: (len(r), r))
check('T2 the twelve cubes and their 18 conjugates each lie in [F4, F4] (exponent sums 0 in the basis)',
      all(in_f4(g) for g in CUBES) and all(expsums(r) == (0, 0, 0, 0) for r in CUBE_RELS),
      '%d distinct cyclic relators' % len(CUBE_RELS))
P12, steps12 = closure(CUBE_RELS)
check('T3 the normal closure of the twelve cubes is [F4, F4]: the commutation closure reaches the six pairs',
      P12 == ALL_PAIRS, 'pairs %s from %s' % (sorted(''.join(sorted(p)) for p in P12), steps12))

# ---------------------------------------------------------------- T4: the congruence of five letters
RHO = g0mul(g0inv(g0ev('zxxxz')), g0ev('yzxzy'))
RHO_RELS = sorted(set(conjugates(RHO)), key=lambda r: (len(r), r))
PR, stepsr = closure(RHO_RELS)
check('T4 (zxxxz)^-1 yzxzy lies in [F4, F4] and its normal closure is [F4, F4]',
      in_f4(RHO) and all(expsums(r) == (0, 0, 0, 0) for r in RHO_RELS) and PR == ALL_PAIRS,
      'pairs from %s' % stepsr)


# ---------------------------------------------------------------- Lambda^2 M and lattices
PAIRS6 = list(itertools.combinations(range(4), 2))


def magnus2(w):
    """the image in Lambda^2 M of a word of [F4, F4]: the coefficients a_ij, i < j"""
    out = []
    for i, j in PAIRS6:
        s, run = 0, 0
        for ch in w:
            k, e = 'abcd'.index(ch.lower()), (1 if ch.islower() else -1)
            if k == j:
                s += run * e
            if k == i:
                run += e
        out.append(s)
    return tuple(out)


def echelon(rows):
    """an echelon basis of the lattice the integer rows span (row operations over Z)"""
    rows = [list(r) for r in rows if any(r)]
    basis = []
    for col in range(len(rows[0]) if rows else 0):
        while True:
            nz = sorted((r for r in rows if r[col]), key=lambda r: abs(r[col]))
            if len(nz) <= 1:
                break
            p = nz[0]
            for r in nz[1:]:
                q = r[col] // p[col]
                for k in range(len(r)):
                    r[k] -= q * p[k]
            rows = [r for r in rows if any(r)]
        nz = [r for r in rows if r[col]]
        if nz:
            basis.append(nz[0])
            rows = [r for r in rows if r is not nz[0]]
    return basis


def det(m):
    m = [[Fraction(x) for x in r] for r in m]
    n, d = len(m), Fraction(1)
    for i in range(n):
        p = next((r for r in range(i, n) if m[r][i]), None)
        if p is None:
            return 0
        if p != i:
            m[i], m[p] = m[p], m[i]
            d = -d
        d *= m[i][i]
        for r in range(i + 1, n):
            f = m[r][i] / m[i][i]
            for k in range(i, n):
                m[r][k] -= f * m[i][k]
    return int(d)


def minors_gcd(basis):
    k, g = len(basis), 0
    for cols in itertools.combinations(range(len(basis[0])), k):
        g = gcd(g, det([[r[c] for c in cols] for r in basis]))
    return g


def rank(rows):
    return len(echelon(rows))


# ---------------------------------------------------------------- T5: modulo gamma_3
B12 = echelon([magnus2(r) for r in CUBE_RELS])
UNIT = [magnus2(x + y + x.upper() + y.upper()) for x, y in itertools.combinations('abcd', 2)]
check('T5 modulo gamma_3 the conjugates of the twelve cubes span Lambda^2 M = Z^6, and the six commutators of the '
      'basis map to its basis',
      len(B12) == 6 and abs(det(B12)) == 1 and UNIT == [tuple(int(i == j) for j in range(6)) for i in range(6)],
      'rank %d, determinant %d' % (len(B12), det(B12) if len(B12) == 6 else 0))

# ---------------------------------------------------------------- T6: the cube congruence along the host step
LETTERS = 'abcdABCD'
VS = [w for n in (1, 2) for w in map(''.join, itertools.product(LETTERS, repeat=n)) if freered(w) == w]
INST = [g0pow(g0mul(CC, uword_elt(v)), 3) for v in VS]
inst_ok = all(in_f4(g) and expsums(rewrite(g)) == (0, 0, 0, 0) for g in INST)
U1 = g0ev('xxyyyyxx')
fails = (g0pow(U1, 3) != g0ev('x' * 24)
         and expsums(rewrite(g0mul(g0pow(U1, 3), g0inv(g0ev('x' * 24))))) == (0, 0, 0, 0))
XXYY = g0mul(g0pow(g0ev('xxyy'), 3), g0ev('x'))
proof_pair = (XXYY != g0ev('x' * 13) and expsums(rewrite(g0mul(XXYY, g0inv(g0ev('x' * 13))))) == (0, 0, 0, 0)
              and plus_image(g0ev('xxyy')) == (0, 1) and not in_f4(g0ev('yy')))
check('T6 (c v)^3 lies in [F4, F4] for the %d reduced words v of length 1 and 2; at v = u1, (xxyyyyxx)^3 and x^24 '
      'differ in G0 and agree modulo [F4, F4]; (xxyy)^3 x and x^13 too, with yy outside F4' % len(VS),
      inst_ok and fails and proof_pair)

# ---------------------------------------------------------------- T7: the c-fixed part of Lambda^2 M
MC = [expsums(rewrite(g0mul(CC, BASIS[ch], g0inv(CC)))) for ch in 'abcd']   # MC[j] = image of u_j


def wedge(m):
    """Lambda^2 of the 4 x 4 matrix with columns m[j]: the image of e_i ^ e_j, i < j, in the basis e_k ^ e_l, k < l"""
    return [tuple(m[i][k] * m[j][l] - m[j][k] * m[i][l] for k, l in PAIRS6) for i, j in PAIRS6]


W2 = wedge(MC)                                       # W2[col] = image of the col-th basis vector


def apply2(v):
    return tuple(sum(v[c] * W2[c][r] for c in range(6)) for r in range(6))


INST_RELS = sorted({r for g in INST for r in conjugates(g)}, key=lambda r: (len(r), r))
IMG = [magnus2(r) for r in INST_RELS]
BF = echelon(IMG)
fixed_rank = 6 - rank([tuple(W2[c][r] - (r == c) for c in range(6)) for r in range(6)])
check('T7 modulo gamma_3 the instances and their conjugates span the part of Lambda^2 M fixed by c, of rank four: each '
      'image fixed, rank 4 = rank of the fixed part, the lattice saturated',
      all(apply2(v) == v for v in IMG) and len(BF) == 4 and fixed_rank == 4 and minors_gcd(BF) == 1,
      'rank %d, fixed part of rank %d, gcd of the minors %d' % (len(BF), fixed_rank, minors_gcd(BF) if BF else 0))

# ---------------------------------------------------------------- T8: the cubes of all of G0^+ give N54
CLAUSES = [word(NAMES[p] + NAMES[q] * 3 + NAMES[r].upper() + NAMES[q].upper() * 3, NAMES)
           for p, q, r in itertools.permutations(range(3))]
G0REL = CLAUSES + [word('xxxxxx', NAMES)]
TC3 = word('xxxyyyxx' * 3, NAMES)
TAB = enumerate_cosets(3, G0REL + [TC3])
GRP = RegularGroup(TAB)
plus = [g for g in range(GRP.n) if len(GRP.words[g]) % 2 == 0]
cubes_one = all(GRP.mul(GRP.mul(g, g), g) == 0 for g in plus)
check('T8 G0 with the relator (tc)^3 has order 54, and there every element of G0^+ has cube 1',
      certify(TAB, G0REL + [TC3]) and GRP.n == 54 and len(plus) == 27 and cubes_one,
      'order %d, %d of even length' % (GRP.n, len(plus)))

print('ALL', all(RESULTS))
sys.exit(0 if all(RESULTS) else 1)
