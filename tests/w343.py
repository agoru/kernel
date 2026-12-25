"""The Coxeter diagram at a leg, its closings, and W[3,4,3] (python3 -I w343.py; standard library only).

G0 is the group of Q6 modulo L (the library `cosets.py`), presented by the six cube clauses and x^6. At the host of x
let b = x^3, the arms a_j = x^(2j) y^3 x^(-2j) (j = 0, 1, 2; as words yyy, xx yyy xxxx, xxxx yyy xx) and the step
c = x^2. phi is the automorphism a -> a^-1 of the letters; G0 x| <phi> is presented by the relators of G0, f^2 and
(f a)^2 for each letter a, f standing for phi. r1 = x^3, r2 = y^3, r3 = x^4 f, r4 = f are the generators of the
Coxeter diagram at a leg, r1 -3- r2 -inf- r3 -3- r4. G0[m] is G0 modulo the normal closure of (a0 a1)^m. W[3,m,3] is
the Coxeter group r1 -3- r2 -m- r3 -3- r4 (r1 r3, r1 r4, r2 r4 of order 2). Every order of a group below is computed by
coset enumeration and certified (`cosets.py`).
 W1 In G0, b has bond 3 with each arm, two arms have no finite bond (the order of a0 a1 modulo L is infinite: no power
    up to the 18th is 1, `reflections.py`), conjugation by c fixes b and turns the arms a0 -> a1 -> a2 -> a0, and
    (r2 r3)^2 = z^-2 x^2.
 W2 The closings of the bond inf: G0 x| <phi> modulo (r2 r3)^m has order 36, 120, 1152 at m = 2, 3, 4, the orders of
    W[3,m,3] (A2 x A2, A4 = S5, [3,4,3]), whose presentations give the same orders; the image of G0 has order 18, 120
    and 576. At m = 2 the congruence xx w ~ zz w, and at m = 4 the congruence xx zzzz xx w ~ zz xxxxxx w, gives the
    image of G0: the closing read in G0, (r2 r3)^m = (z^-2 x^2)^(m/2), the congruence, and the two together give groups
    of one order, so the two normal closures in G0 are one. At
    m = 3 the kernel of G0 onto S5 has elements of length 2 modulo 6 (the image of G0 in S5 x Z6, each word read with
    its length modulo 6, has 360 elements, three times 120), so no congruence of words of one length gives S5.
 W3 G0[2] has order 576, and its three letters have three values, so beside the length they are apart. b and the three
    arms generate a subgroup of order 192 with the relations of the Coxeter group D4, b the centre node (squares 1,
    (b a_j)^3 = 1 and (a_i a_j)^2 = 1, each product of the exact order), and the presentation of W(D4) has order 192, so
    they generate W(D4). c normalizes it, lies outside it and has order 3, so G0[2] = W(D4) x| Z3; no element of W(D4)
    acts on b and the arms as c does, so c acts as an outer automorphism, the triality. The centre of G0[2] has order 2.
 W4 In G0[2] x| <phi>, of order 1152, b, a0, c phi and phi satisfy the relations of the Coxeter group [3,4,3] (squares
    1; b a0, a0 c phi, c phi phi of orders 3, 4, 3; b c phi, b phi, a0 phi of order 2), and generate the whole group; the
    presentation of W[3,4,3] has order 1152, so G0[2] x| <phi> = W[3,4,3]. Among the relations, (a0 c phi)^4 = 1 is
    (a0 a1)^2 = 1, since (a0 c phi)^2 = a0 c a0 c^-1 = a0 a1.
Exit 1 on a FAIL; the last line is ALL True or ALL False."""
import itertools
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cosets import (enumerate_cosets, certify, word, RegularGroup, trace, ev, mul, inv, frame,  # noqa: E402
                    frame_order)

RESULTS = []
NAMES = 'xyz'
NAMESF = 'xyzf'


def check(name, ok, detail=''):
    RESULTS.append(bool(ok))
    print('%s %s%s' % ('PASS' if ok else 'FAIL', name, (': ' + detail) if detail else ''))


CLAUSES = [NAMES[p] + NAMES[q] * 3 + NAMES[r].upper() + NAMES[q].upper() * 3
           for p, q, r in itertools.permutations(range(3))]
G0TEXT = CLAUSES + ['xxxxxx']
G0REL = [word(t, NAMES) for t in G0TEXT]
PHIREL = [word(t, NAMESF) for t in G0TEXT + ['ff', 'fxfx', 'fyfy', 'fzfz']]
B, A0, A1, A2, C = 'xxx', 'yyy', 'xx' + 'yyy' + 'xxxx', 'xxxx' + 'yyy' + 'xx', 'xx'
ARMS = [A0, A1, A2]


def order_of(G, g):
    k, h = 1, g
    while h != 0:
        h = G.mul(h, g)
        k += 1
    return k


def closure(G, gens):
    seen, frontier = {0}, [0]
    while frontier:
        nxt = []
        for a in frontier:
            for g in gens:
                b = G.mul(a, g)
                if b not in seen:
                    seen.add(b)
                    nxt.append(b)
        frontier = nxt
    return seen


def enumerated(ngens, rels):
    tab = enumerate_cosets(ngens, rels)
    return tab, certify(tab, rels)


def coxeter_rels(m):
    """the relators of the Coxeter group with the matrix m, on generators 0..n-1"""
    n = len(m)
    out = [[2 * i, 2 * i] for i in range(n)]
    for i, j in itertools.combinations(range(n), 2):
        out.append([2 * i, 2 * j] * m[i][j])
    return out


# ---------------------------------------------------------------- W1: the bonds in G0
fb, fa, fc = ev(B), [ev(a) for a in ARMS], ev(C)
conj = lambda g, h: frame(mul(g, h, inv(g)))
w1 = (all(frame_order(mul(fb, a)) == 3 for a in fa)
      and all(frame_order(mul(fa[i], fa[j])) == 0 for i, j in itertools.combinations(range(3), 2))
      and conj(fc, fb) == frame(fb) and all(conj(fc, fa[j]) == frame(fa[(j + 1) % 3]) for j in range(3)))
# (r2 r3)^2 = y^3 x^4 phi y^3 x^4 phi = y^3 x^4 y^-3 x^-4, read with y^-3 = y^3 and x^-4 = x^2 modulo L
w1 &= frame(ev('yyyxxxx' + 'yyy' + 'xx')) == frame(ev('zzzz' + 'xx'))
check('W1 b has bond 3 with each arm, the arms no finite bond; c fixes b and turns the arms; (r2 r3)^2 = z^-2 x^2', w1)

# ---------------------------------------------------------------- W2: the closings of the bond inf
R2R3 = 'yyy' + 'xxxx' + 'f'
EXPECT = {2: (36, 18), 3: (120, 120), 4: (1152, 576)}
w2, det = True, []
IMAGE = {}
for m in (2, 3, 4):
    rels = PHIREL + [word(R2R3 * m, NAMESF)]
    tab, ok = enumerated(4, rels)
    G = RegularGroup(tab)
    img = closure(G, [G.gen(i) for i in range(3)])
    cm = [[1, 3, 2, 2], [3, 1, m, 2], [2, m, 1, 3], [2, 2, 3, 1]]
    ctab, cok = enumerated(4, coxeter_rels(cm))
    w2 &= ok and cok and (len(tab), len(img)) == EXPECT[m] and len(ctab) == EXPECT[m][0]
    det.append('m = %d: %d, image %d, W[3,%d,3] %d' % (m, len(tab), len(img), m, len(ctab)))
    IMAGE[m] = (tab, G)
# the congruences of the table: the closing read in G0, (r2 r3)^m = (z^-2 x^2)^(m/2) at even m (z^-2 = z^4 modulo L),
# the congruence, and the two together give groups of one order, so the two normal closures are one
for m, cong in ((2, 'xx' + 'ZZ'), (4, 'xxzzzzxx' + 'XXXXXX' + 'ZZ')):
    close = word(('zzzz' + 'xx') * (m // 2), NAMES)
    orders = []
    for rels in ([close], [word(cong, NAMES)], [close, word(cong, NAMES)]):
        tab, ok = enumerated(3, G0REL + rels)
        w2 &= ok
        orders.append(len(tab))
    w2 &= orders == [EXPECT[m][1]] * 3
    det.append('%s: %s' % (cong, orders))
# at m = 3: the image of G0 in S5 x Z6
tab3, G3 = IMAGE[3]
seen, frontier = {(0, 0)}, [(0, 0)]
gens = [(G3.gen(i), 1) for i in range(3)]
while frontier:
    nxt = []
    for (a, k) in frontier:
        for (g, d) in gens:
            e = (G3.mul(a, g), (k + d) % 6)
            if e not in seen:
                seen.add(e)
                nxt.append(e)
    frontier = nxt
w2 &= len(seen) == 360
det.append('S5 x Z6: %d' % len(seen))
check('W2 the closings of the bond inf at m = 2, 3, 4 have the orders of W[3,m,3], images of G0 of orders 18, 120, '
      '576; the congruences of the table give them; at m = 3 no congruence of one length', w2, '; '.join(det))

# ---------------------------------------------------------------- W3: G0[2], W(D4) and the triality
REL2 = G0REL + [word((A0 + A1) * 2, NAMES)]
tab, ok = enumerated(3, REL2)
G = RegularGroup(tab)
val = lambda s: trace(tab, 0, word(s, NAMES))
vb, va, vc = val(B), [val(a) for a in ARMS], val(C)
letters = [G.gen(i) for i in range(3)]
d4 = closure(G, [vb] + va)
cox = (all(order_of(G, g) == 2 for g in [vb] + va)
       and all(order_of(G, G.mul(vb, a)) == 3 for a in va)
       and all(order_of(G, G.mul(va[i], va[j])) == 2 for i, j in itertools.combinations(range(3), 2)))
d4tab, d4ok = enumerated(4, coxeter_rels([[1, 3, 3, 3], [3, 1, 2, 2], [3, 2, 1, 2], [3, 2, 2, 1]]))
ginv = {a: next(b for b in range(G.n) if G.mul(a, b) == 0) for a in range(G.n)}
cj = lambda g, h: G.mul(G.mul(g, h), ginv[g])
normal = cj(vc, vb) == vb and [cj(vc, a) for a in va] == [va[1], va[2], va[0]]
outer = not any(cj(w, vb) == vb and [cj(w, a) for a in va] == [va[1], va[2], va[0]] for w in d4)
centre = [g for g in range(G.n) if all(G.mul(g, h) == G.mul(h, g) for h in letters)]
check('W3 G0[2] has order 576 with the letters apart; b and the arms generate W(D4), of order 192, b the centre node; '
      'G0[2] = W(D4) x| <c>, c outer (the triality); the centre has order 2',
      ok and len(tab) == 576 and len(set(letters)) == 3 and len(d4) == 192 and cox and d4ok and len(d4tab) == 192
      and normal and vc not in d4 and order_of(G, vc) == 3 and outer and len(centre) == 2,
      'orders %d, %d, %d; centre %d' % (len(tab), len(d4), len(d4tab), len(centre)))

# ---------------------------------------------------------------- W4: G0[2] x| <phi> = W[3,4,3]
RELF = PHIREL + [word((A0 + A1) * 2, NAMESF)]
tabf, okf = enumerated(4, RELF)
GF = RegularGroup(tabf)
vf = lambda s: trace(tabf, 0, word(s, NAMESF))
S = [vf(B), vf(A0), vf(C + 'f'), vf('f')]
M343 = [[1, 3, 2, 2], [3, 1, 4, 2], [2, 4, 1, 3], [2, 2, 3, 1]]
rel_ok = all(order_of(GF, GF.mul(S[i], S[j])) == M343[i][j] for i in range(4) for j in range(4) if i != j)
rel_ok &= all(order_of(GF, s) == 2 for s in S)
whole = closure(GF, S)
sub = closure(GF, [GF.gen(i) for i in range(3)])
wtab, wok = enumerated(4, coxeter_rels(M343))
square = GF.mul(GF.mul(S[1], S[2]), GF.mul(S[1], S[2])) == vf(A0 + A1)
check('W4 G0[2] x| <phi> has order 1152, G0[2] inside it of order 576; b, a0, c phi, phi hold the relations of [3,4,3], '
      '(a0 c phi)^4 = 1 among them, and generate it; W[3,4,3] has order 1152',
      okf and len(tabf) == 1152 and len(sub) == 576 and rel_ok and len(whole) == 1152 and wok and len(wtab) == 1152
      and square, 'orders %d, %d, %d, %d' % (len(tabf), len(sub), len(whole), len(wtab)))

print('ALL', all(RESULTS))
sys.exit(0 if all(RESULTS) else 1)
