"""A congruence that changes the length by two, h^10 w ~ L^8 w with h = xxyyz (python3 -I lengthtwo.py; standard library
only): the finite facts of the model G / << h^10 L^-8 >> of the question of the two splits, item (2).

G0 = H x| S3, H = Z3 * Z3 * Z3 on s_x, s_y, s_z (s_a = a^2), the letter a sent to (s_a^-1, tau_a); R = h^10 in G0.
 T1 h^10 has length 50 and lies in H (trivial image in S3); L^8 has length 48, so the relator has length two.
 T2 In the part of even length P = H x| A3 = <s> * <t> (s = s_x, t a three-cycle), V = h^2 = s t s t s2 t2 s t2 s t2 s2 t,
    cyclically reduced of 12 syllables and no proper power, and R = V^5.
 T3 The relative presentation < Z3 * Z3 ; V^5 > (the part of even length modulo L, h commuting with R): V^5 is no
    cyclic permutation of its inverse (Bogley-Pride (3.7)); a piece has at most 4 of the 60 syllables, so a product of
    pieces equal to a cyclic permutation of V^5 or its inverse has at least 15 factors (C(6)); with a syllable split
    between the two ends a piece has at most 5 < 60/6 syllables (C'(1/6)).
 T4 The subgroup of index 3 over <x^3>, B = H x| <tau_x> = <x> * <g> = Z6 * Z3 (g = s_y), modulo the conjugates of R by
    the powers of the three-cycle xy: two relators up to cyclic permutation and inversion, (x5 g x3 g2 x3 g x5 g2)^5 and
    (x4 g x3 g)^10, 40 syllables each; (3.7) holds; a piece has at most 4 syllables (at least 10 factors).
A piece is a common head of two distinct members of the symmetrized set, its last syllable only in the same factor.
The argument that the group holds the eleven rules with the letters apart and L of infinite order is the article's (small
cancellation over
a free product, as at the congruence of 30 and 36 letters); this check gives its finite facts."""
import sys
from collections import defaultdict

IDX = {'x': 0, 'y': 1, 'z': 2}
NAMES = 'xyz'
TAU = {'x': (0, 2, 1), 'y': (2, 1, 0), 'z': (1, 0, 2)}


def red(lst, mod):
    out = []
    for g, e in lst:
        e %= mod[g]
        if not e:
            continue
        if out and out[-1][0] == g:
            ne = (out[-1][1] + e) % mod[g]
            out.pop()
            if ne:
                out.append((g, ne))
        else:
            out.append((g, e))
    return tuple(out)


M3 = {'x': 3, 'y': 3, 'z': 3}


def act(p, w):
    return tuple((NAMES[p[IDX[g]]], e) for g, e in w)


def mul(A, B):
    (w1, p1, n1), (w2, p2, n2) = A, B
    return (red(list(w1) + list(act(p1, w2)), M3), tuple(p1[p2[i]] for i in range(3)), n1 + n2)


def inv(A):
    w, p, n = A
    pinv = [0, 0, 0]
    for i in range(3):
        pinv[p[i]] = i
    pinv = tuple(pinv)
    return (act(pinv, tuple((g, -e % 3) for g, e in reversed(w))), pinv, -n)


ONE = ((), (0, 1, 2), 0)
LET = {a: (((a, 2),), TAU[a], 1) for a in 'xyz'}


def ev(word):
    g = ONE
    for c in word:
        g = mul(g, LET[c])
    return g


def pw(A, k):
    g = ONE
    for _ in range(k):
        g = mul(g, A)
    return g


def cyc(w, mod):
    w = list(w)
    while len(w) >= 2 and w[0][0] == w[-1][0]:
        g, e = w[0][0], (w[0][1] + w[-1][1]) % mod[w[0][0]]
        w = w[1:-1]
        if e:
            w = [(g, e)] + w
    return tuple(w)


def winv(w, mod):
    return tuple((g, -e % mod[g]) for g, e in reversed(w))


def turns(w):
    return {w[i:] + w[:i] for i in range(len(w))}


def root(w):
    n = len(w)
    d = min(d for d in range(1, n + 1) if n % d == 0 and w == w[:d] * (n // d))
    return d, n // d


def symmetrized(ws, mod, split):
    out = set()
    for w in ws:
        for rot in turns(w):
            out.add(rot)
            if split:
                g, e = rot[0]
                for e1 in range(1, mod[g]):
                    e2 = (e - e1) % mod[g]
                    if e2:
                        out.add(((g, e2),) + rot[1:] + ((g, e1),))
    return out


def max_piece(members):
    best = 0
    for k in range(0, max(len(r) for r in members) + 1):
        groups = defaultdict(list)
        for r in members:
            if len(r) > k:
                groups[r[:k]].append(r)
        found = False
        for lst in groups.values():
            if len(lst) < 2:
                continue
            found = True
            fac = defaultdict(int)
            for r in lst:
                fac[r[k][0]] += 1
            best = max(best, k + (1 if max(fac.values()) >= 2 else 0))
        if not found:
            break
    return best


def turn_of_inverse(ws, mod):
    return any(winv(a, mod) in turns(b) for a in ws for b in ws)


ok = True


def check(name, c):
    global ok
    ok = ok and c
    print('%s %s' % ('PASS' if c else 'FAIL', name))


SWAP = {'x': {'y': 'z', 'z': 'y'}, 'y': {'x': 'z', 'z': 'x'}, 'z': {'x': 'y', 'y': 'x'}}
check('T0 the model holds the six cube clauses',
      all(ev(b + a * 3) == ev(a * 3 + SWAP[a][b]) for a in 'xyz' for b in 'xyz' if a != b))
h = ev('xxyyz')
R = pw(h, 10)
L = ev('x' * 6)
check('T1 h^10 has length 50 and lies in H; L^8 has length 48', R[2] == 50 and R[1] == (0, 1, 2) and
      pw(L, 8)[2] == 48 and pw(L, 8)[:2] == ((), (0, 1, 2)))
# the part of even length as <s> * <t>
PT = (1, 2, 0)
POW = [(0, 1, 2), PT, tuple(PT[PT[i]] for i in range(3))]
JOF = {NAMES[POW[j][0]]: j for j in range(3)}
MST = {'s': 3, 't': 3}


def to_st(A):
    w, p, _ = A
    k = POW.index(p)
    lst = []
    for g, e in w:
        j = JOF[g]
        lst += [('t', j), ('s', e), ('t', -j)]
    return red(lst + [('t', k)], MST)


V = cyc(to_st(pw(h, 2)), MST)
RS = cyc(to_st(R), MST)
check('T2 V = h^2 in <s> * <t>: 12 syllables, no proper power', len(V) == 12 and root(V) == (12, 1))
VEXP = tuple(zip('stststststst', (1, 1, 1, 1, 2, 2, 1, 2, 1, 2, 2, 1)))
check('T2 V is s t s t s2 t2 s t2 s t2 s2 t up to cyclic permutation', VEXP in turns(V))
check('T2 R = V^5 (60 syllables)', RS in turns(V * 5) and len(RS) == 60)
rel = [RS, winv(RS, MST)]
check('T3 (3.7): V^5 is no cyclic permutation of its inverse', not turn_of_inverse([RS], MST))
check('T3 a piece has at most 4 of 60 syllables (C(6))', max_piece(symmetrized(rel, MST, False)) == 4)
check('T3 with split syllables at most 5 < 10 (C\'(1/6))', max_piece(symmetrized(rel, MST, True)) == 5)
# the subgroup over <x^3>
MXG = {'X': 6, 'g': 3}


def to_xg(w):
    lst = []
    for g, e in w:
        if g == 'x':
            lst.append(('X', 2 * e))
        elif g == 'y':
            lst.append(('g', e))
        else:
            lst += [('X', 3), ('g', e), ('X', 3)]
    return red(lst, MXG)


c = ev('xy')
conj = [mul(mul(pw(c, j), R), inv(pw(c, j))) for j in range(3)]
kept = []
for A in conj:
    w = cyc(to_xg(A[0]), MXG)
    if not any(w in turns(k) or w in turns(winv(k, MXG)) for k in kept):
        kept.append(w)
check('T4 the conjugates lie in H', all(A[1] == (0, 1, 2) for A in conj))
QI = [tuple(zip('XgXgXgXg', (5, 1, 3, 2, 3, 1, 5, 2))) * 5, tuple(zip('XgXg', (4, 1, 3, 1))) * 10]
check('T4 the relators are (x5 g x3 g2 x3 g x5 g2)^5 and (x4 g x3 g)^10 up to cyclic permutation and inversion',
      all(any(q in turns(k) or q in turns(winv(k, MXG)) for k in kept) for q in QI))
check('T4 two relators of 40 syllables, roots of 8 and 4 syllables with exponents 5 and 10',
      sorted(len(k) for k in kept) == [40, 40] and sorted(root(k) for k in kept) == [(4, 10), (8, 5)])
allr = kept + [winv(k, MXG) for k in kept]
check('T4 (3.7) and a piece at most 4 of 40 syllables (C(6))',
      not turn_of_inverse(kept, MXG) and max_piece(symmetrized(allr, MXG, False)) == 4)
print('ALL %s' % ok)
sys.exit(0 if ok else 1)
