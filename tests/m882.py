"""The models of 882 elements, and mirror cancellation at length five (python3 -I m882.py; standard library only).

G0 = (Z3 * Z3 * Z3) x| S3 is the group of Q6 modulo L, the letter a read as (a_a, s_a) (a_a the generator of the
a-th factor, s_a the transposition of the two other letters; the library `cosets.py`). F4 = ker((w, s) -> (eps(w), s)),
eps the exponent sum modulo 3, is free of rank 4 with the basis u1 = a_y a_x^2, u2 = a_x a_y a_x, u3 = a_z a_x^2,
u4 = a_x a_z a_x, as words of the letters yyyy xx, xxxx yyyy xxxx, zzzz xx, xxxx zzzz xxxx (as in `layers.py`), and
M = F4/[F4, F4] = Z^4 in this basis, an element of F4 sent to M by Reidemeister-Schreier for the transversal 1, a_x,
a_x^2. G0 acts on M by conjugation, and E(7) = G0/[F4, F4]F4^7 has the layer M/7M = F7^4. phi is the automorphism
a -> a^-1 of the letters, which inverts each a_a and keeps each s_a. c = x^2 is the host step.
 N1 On M, 1 + c + c^2 = 0 (the conjugation by c), and over F7 the eigenspaces of c for 2 and 4 have 49 elements each.
 N2 Of the 2850 subgroups of order 49 of M/7M (its planes), exactly two are kept by the conjugations by x, y and z,
    that is, are normal in E(7): the two eigenspaces of N1. phi exchanges them.
 N3 For each of the two, G0 with the relators of the preimage N (the six commutators of u1..u4, their seventh powers
    and two words for a basis of the eigenspace) has order 882 (coset enumeration and certificate), which is
    18 * 49, so the relators give the whole preimage; the layer F4/N is abelian of order 49 and exponent 7. The three
    letters have three values, so beside the length they are apart. G0/N is a quotient of the group of Q6, so beside the
    length it holds the eleven rules (`layers.py`); the six cube clauses are among its relators.
 N4 Mirror cancellation at length five: in the model of the eigenspace for 2, xxxxy and yzxxz are apart and their
    mirrors yxxxx and zxxzy are equal; in the model of the eigenspace for 4 the reverse. The level s_5 (each letter to
    its fifth power) reads one model in the other, since a^5 = a^-1 modulo L and phi exchanges the two: in the model of
    2, s_5(xxxxy) and s_5(yzxxz) are equal while xxxxy and yzxxz are apart, and s_5(yxxxx), s_5(zxxzy) are apart; in
    the model of 4 the reverse.
 N5 For every string r of length 2 and 4, in each model, r u and r v are equal where u and v are, and the mirrors
    rev(u) rev(r) and rev(v) rev(r) are apart where rev(u) and rev(v) are, at the pair of N4: the pair carries to every
    odd length from five on by compatibility and cancellation, as the article argues.
Exit 1 on a FAIL; the last line is ALL True or ALL False."""
import itertools
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cosets import (enumerate_cosets, certify, word, inverse, RegularGroup, trace, ID, transposition, pmul,   # noqa: E402
                    wmul, wact, winv, pinv, strings)

RESULTS = []
NAMES = 'xyz'
P = 7


def check(name, ok, detail=''):
    RESULTS.append(bool(ok))
    print('%s %s%s' % ('PASS' if ok else 'FAIL', name, (': ' + detail) if detail else ''))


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


def phi(g):
    """the automorphism a -> a^-1 of the letters: each a_a inverted, each s_a kept"""
    w, s = g
    return (tuple((a, (3 - e) % 3) for (a, e) in w), s)


assert all(phi(LETG[a]) == g0inv(LETG[a]) for a in range(3))

UWORDS = ['yyyyxx', 'xxxxyyyyxxxx', 'zzzzxx', 'xxxxzzzzxxxx']
BASIS = [g0ev(w) for w in UWORDS]
assert BASIS == [g0mul(((((1, 1),), ID)), (((0, 2),), ID)), (((0, 1), (1, 1), (0, 1)), ID),
                 g0mul(((((2, 1),), ID)), (((0, 2),), ID)), (((0, 1), (2, 1), (0, 1)), ID)]


def vec(w):
    """Reidemeister-Schreier on M: the Schreier generator of a_y at the coset a_x^c is u1, u2, (u1 u2)^-1 for
    c = 0, 1, 2 (of a_z: u3, u4, (u3 u4)^-1), that of a_x trivial; an element of F4 goes to the sum"""
    v, c = [0, 0, 0, 0], 0
    for (i, e) in w:
        for _ in range(e):
            if i:
                k = 0 if i == 1 else 2
                if c == 0:
                    v[k] += 1
                elif c == 1:
                    v[k + 1] += 1
                else:
                    v[k] -= 1
                    v[k + 1] -= 1
            c = (c + 1) % 3
    assert c == 0
    return tuple(v)


assert [vec(b[0]) for b in BASIS] == [tuple(int(i == j) for j in range(4)) for i in range(4)]


def matrix(f):
    """the matrix on M of a map f of F4 into F4, its columns the images of u1..u4"""
    cs = [vec(f(u)[0]) for u in BASIS]
    return tuple(tuple(cs[j][i] for j in range(4)) for i in range(4))


def conj_by(g):
    return lambda u: g0mul(g, u, g0inv(g))


def mm(a, b):
    return tuple(tuple(sum(a[i][k] * b[k][j] for k in range(4)) for j in range(4)) for i in range(4))


def app(m, v, p=None):
    out = tuple(sum(m[i][j] * v[j] for j in range(4)) for i in range(4))
    return tuple(x % p for x in out) if p else out


I4 = tuple(tuple(int(i == j) for j in range(4)) for i in range(4))
MX = [matrix(conj_by(g)) for g in LETG]
C = matrix(conj_by(g0ev('xx')))
PHI = matrix(phi)
assert all(phi(u)[1] == ID and sum(e for (_, e) in phi(u)[0]) % 3 == 0 for u in BASIS)


# ---------------------------------------------------------------- N1: 1 + c + c^2, the eigenspaces over F7
def span(vectors, p=P):
    """the subspace of F_p^4 spanned by the vectors, as a frozenset"""
    out = {(0, 0, 0, 0)}
    for v in vectors:
        out = {tuple((a + k * b) % p for a, b in zip(x, v)) for x in out for k in range(p)}
    return frozenset(out)


def eigenspace(m, lam, p=P):
    return frozenset(v for v in itertools.product(range(p), repeat=4)
                     if app(m, v, p) == tuple((lam * x) % p for x in v))


one_c_c2 = tuple(tuple(I4[i][j] + C[i][j] + mm(C, C)[i][j] for j in range(4)) for i in range(4))
V = {lam: eigenspace(C, lam) for lam in (2, 4)}
check('N1 1 + c + c^2 = 0 on M; the eigenspaces of c over F7 for 2 and 4 have 49 elements each',
      all(x == 0 for r in one_c_c2 for x in r) and len(V[2]) == 49 and len(V[4]) == 49 and len(V[2] & V[4]) == 1,
      'sizes %d, %d' % (len(V[2]), len(V[4])))


# ---------------------------------------------------------------- N2: the planes kept by the letters
def planes(p=P):
    """every subspace of dimension 2 of F_p^4, once each: the row space of each 2 x 4 matrix in reduced echelon form
    (pivots in the columns i < j, zero above and beside the pivots, the other entries free)"""
    out = set()
    for i, j in itertools.combinations(range(4), 2):
        free1 = [k for k in range(i + 1, 4) if k != j]
        free2 = [k for k in range(j + 1, 4)]
        for e1 in itertools.product(range(p), repeat=len(free1)):
            for e2 in itertools.product(range(p), repeat=len(free2)):
                r1, r2 = [0] * 4, [0] * 4
                r1[i], r2[j] = 1, 1
                for k, x in zip(free1, e1):
                    r1[k] = x
                for k, x in zip(free2, e2):
                    r2[k] = x
                out.add(span([tuple(r1), tuple(r2)], p))
    return out


PLANES = planes()
kept = [s for s in PLANES if all(app(m, v, P) in s for m in MX for v in s)]
check('N2 of the %d planes of M/7M exactly two are kept by the conjugations by x, y and z, the two eigenspaces; '
      'phi exchanges them' % len(PLANES),
      len(PLANES) == 2850 and sorted(kept, key=sorted) == sorted([V[2], V[4]], key=sorted)
      and frozenset(app(PHI, v, P) for v in V[2]) == V[4] and frozenset(app(PHI, v, P) for v in V[4]) == V[2],
      '%d kept' % len(kept))

# ---------------------------------------------------------------- N3: the two models of 882 elements
CLAUSES = [word(NAMES[p] + NAMES[q] * 3 + NAMES[r].upper() + NAMES[q].upper() * 3, NAMES)
           for p, q, r in itertools.permutations(range(3))]
G0REL = CLAUSES + [word('xxxxxx', NAMES)]
U = [word(w, NAMES) for w in UWORDS]
COMMS = [inverse(U[i]) + inverse(U[j]) + U[i] + U[j] for i, j in itertools.combinations(range(4), 2)]
SEVENTHS = [U[i] * P for i in range(4)]


def vword(v):
    return [c for i in range(4) for c in U[i] * v[i]]


def basis_of(space):
    """two vectors spanning the plane: the first nonzero one, and the first outside its line"""
    vs = sorted(v for v in space if any(v))
    a = vs[0]
    b = next(v for v in vs if v not in span([a]))
    assert span([a, b]) == space
    return [a, b]


MODEL = {}
n3 = True
details = []
for lam in (2, 4):
    rels = G0REL + COMMS + SEVENTHS + [vword(v) for v in basis_of(V[lam])]
    tab = enumerate_cosets(3, rels)
    G = RegularGroup(tab)
    lay = {0}
    frontier = [0]
    gens = [trace(tab, 0, u) for u in U]
    while frontier:
        nxt = []
        for a in frontier:
            for g in gens:
                b = G.mul(a, g)
                if b not in lay:
                    lay.add(b)
                    nxt.append(b)
        frontier = nxt
    abelian = all(G.mul(a, b) == G.mul(b, a) for a in gens for b in gens)
    exp7 = all(G.power(g, P) == 0 for g in gens)
    letters = [G.gen(i) for i in range(3)]
    ok = (certify(tab, rels) and len(tab) == 882 and len(lay) == 49 and abelian and exp7
          and len(set(letters)) == 3 and all(trace(tab, k, r) == k for r in CLAUSES for k in range(len(tab))))
    n3 &= ok
    details.append('%d: order %d, layer %d' % (lam, len(tab), len(lay)))
    MODEL[lam] = tab
check('N3 for each eigenspace, G0 modulo its preimage has order 882 = 18 * 49 (certified), the layer abelian of order '
      '49 and exponent 7, the three letters apart', n3, '; '.join(details))


# ---------------------------------------------------------------- N4: mirror cancellation at length five
def value(lam, s):
    return trace(MODEL[lam], 0, word(s, NAMES))


def tied(lam, s, t):
    return len(s) == len(t) and value(lam, s) == value(lam, t)


def s5(s):
    return ''.join(ch * 5 for ch in s)


u, v = 'xxxxy', 'yzxxz'
ru, rv = u[::-1], v[::-1]
assert (ru, rv) == ('yxxxx', 'zxxzy')
check('N4 in the model of 2, xxxxy and yzxxz apart, yxxxx and zxxzy equal; in the model of 4 the reverse',
      not tied(2, u, v) and tied(2, ru, rv) and tied(4, u, v) and not tied(4, ru, rv),
      'model 2: %s, %s; model 4: %s, %s' % (tied(2, u, v), tied(2, ru, rv), tied(4, u, v), tied(4, ru, rv)))
check('N4 the level s_5 reads one model in the other: in each model s_5 ties the apart pair and separates the equal one',
      not tied(2, s5(ru), s5(rv)) and tied(2, s5(u), s5(v)) and not tied(4, s5(u), s5(v)) and tied(4, s5(ru), s5(rv)))

# ---------------------------------------------------------------- N5: the pair carried to longer lengths
n5 = True
count = 0
for lam, (a, b) in ((2, (ru, rv)), (4, (u, v))):
    # in the model lam, a ~ b holds and rev(a) ~ rev(b) does not
    for k in (2, 4):
        for r in strings(k):
            count += 1
            n5 &= tied(lam, r + a, r + b) and not tied(lam, b[::-1] + r[::-1], a[::-1] + r[::-1])
check('N5 for the %d strings r of length 2 and 4, in each model, r u ~ r v holds and the mirrors are apart' % (count // 2),
      n5 and count == 2 * (9 + 81))

print('ALL', all(RESULTS))
sys.exit(0 if all(RESULTS) else 1)
