"""Finite models that hold a premise over the eleven rules and keep a conclusion apart (python3 -I separations.py;
standard library only, with cosets.py beside it).

A model is three letters x, y, z, each a permutation of n points with a count at each point (the count 0 where none is
written); a word is read by applying its letters, the first first, adding the counts met along the way, and a model
holds u ~ v when u and v give the same permutation and the same count at every point. Reading is a map of monoids into
a group, so every model holds the carrier, the two pulls, the meet and the nesting; it holds the eleven rules exactly
when it holds the six exchanges p q^4 ~ q^3 r q at the six orderings (p, q, r) of the letters, and then it is a model
of the group G of the clauses. A premise s ~ t holds before every word when s and t give one element, and a congruence
that a model refutes, with the eleven rules and the premise holding there, is derived from them by no rule. G0, the
group of Q6 modulo L (L = x^6), is presented by the six clauses and x^6; a quotient of G0 written as G0 / N is
computed by coset enumeration on its elements and certified (cosets.py), and its letters are read at the identity. The
length modulo six and the colour (the letter a to the transposition of the two others) are maps of G0, onto Z6 and S3,
with kernels G0' and H. Every claim at two or three letters is checked at every ordering of distinct letters.
 S1 Theta_5 and Theta_7 (G0 modulo (xyz)^10, (xyz)^14) map onto the models on 75 and 21 points: the eleven rules hold,
    the letters are apart, x^6, y^6 and z^6 are 1, (xyz)^(2p) is 1 and (xyz)^2 is not; p is prime, so (xyz)^2 has
    order p there, hence in Theta_p.
 S2 The bonds, at s = 3, 4, 5, 7. In the model bo<s> the eleven rules hold and the letters are apart; L fixes every
    point with the count 6; bondS = y^3 x^2 y^3 x^4 and bondC = y^3 x^2 z^3 x^4, two reflections of one colour and of
    two colours at hosts at distance four, have (bondS)^s ~ L^(2s) and (bondC)^3 ~ L^6, and neither bond is less
    ((bondS)^(s/p) is apart from L^(2s/p) at each prime p dividing s, bondC from L^2); and (xyz)^2 fixes a point with
    a count c below six. So (xyz)^(2k) has the count kc < 6k there, that of L^k, and (xyz)^(2k) is apart from L^k at
    every k >= 1; a bond s j at one colour (and 3 at two) holds there at every j, and its relators keep the length,
    so (xyz)^2 has infinite order modulo L in G0[s j].
 S3 The bond 2 at distance six. far6 = x^4 y^3 x^2 . y^3 x^2 y^3 x^4 y^3 is the product of the two ends of a layout
    of A4. In the model s5c (Z3 x S5 on 3 + 5 points) and in G0[2] (G0 modulo (bondS)^2, order 576) the eleven rules
    hold, the letters are apart and (far6)^2 ~ L^8 while far6 is apart from L^4; in s5c (bondC)^2 ~ L^4 and (bondS)^2
    is apart from L^4, in G0[2] the reverse. So the bond 2 at far6 gives neither bond 2 at distance four.
 S4 (tc)^m and (P162), t = x^3 y^3, c = x^2. For (m, q) = (4, 7), (5, 5), (6, 11), (7, 13), (9, 19), the model eu<m>
    on the q + 1 points of the projective line over F_q, x the map u -> (3u - 3)/u, y the map of the matrix written
    in EU, z = x^3 y x^3: the eleven rules hold, the letters are apart, x^6, y^6, z^6 are 1, (tc)^m is 1, and the two
    sides R x^2 R x^4 and x^2 R x^4 R of (P162), R = t, are apart.
 S5 The pairings. Of the 15 pairings of the six exchanges, the twelve maps (the six relabellings, each with or without
    reading backwards, (p, q, r) -> (r, q, p)) keep exactly one, the pairing by the pivot q; and the only map of the
    exchanges to themselves with no fixed point that commutes with the twelve is reading backwards.
 S6 The roles. a^3 b a^3 ~ a^6 c holds in G0 at three distinct letters; in G0 / N54 (N54 the normal closure of
    x^2 y^2 z^2 and its relabellings, order 54) a b a^5 and a^5 b a are apart from a^6 c.
 S7 The Gray graph and its dual. G0 / <<P162>> (R x^2 R x^4 ~ x^2 R x^4 R) and G0 / <<G*>> (x^2 y^2 ~ y^2 x^2) have
    order 162; in the first the elements of length 0 modulo six commute, in the second those of colour 1, so the
    normal closures contain G0'' and H', of index 162 (the table of subgroups), and are those. The sides of (G*) are
    apart in G0 / G0'', those of (P162) in G0 / H'. In G0 / G0'', tc has order nine.
 S8 G0 / F4, F4 = H n G0'. G0 modulo xx ~ zz has order 18; x^2 z^-2 has the length 0 and the colour 1, and the
    length modulo six with the colour separates the 18 elements, so the normal closure of x^2 z^-2 is F4; the letters
    are apart. With w -> w' the substitution of each
    letter by its cube, (c)' is 1 and (t)', (tc)', (t^2 c)' are not; with each letter replaced by one letter a,
    the images of t are 1 and those of c, tc, t^2 c are not; with each letter replaced by its fifth power, t goes to t,
    c to c^2, tc to (t^2 c)^2 and t^2 c to (tc)^2.
 S9 The layouts. In the table of G0 / N the TriStars are the orbits of x^3 and y^3, the hosts those of x and the legs
    those of x^3, all acting on the right. The layout of N54 is the Pappus graph and those of G0'' and of H' are the
    Gray graph (LCF [5, 7, -7, 7, -7, -5]^3 and [-25, 7, -7, 13, -13, 25]^9): an isomorphism is found place by place
    and checked at every leg. None carries the TriStars of G0'' to those of H', so these two are dual. One does so from
    the layout of N54 to itself with the TriStars and the hosts exchanged. The group G0 / gamma_4, of order 486, has
    ten normal subgroups, of index 1, 2, 3, 6, 6, 18, 54, 162, 162, 486, each a product of closures of one element.
Exit 1 on a FAIL; the last line is ALL True or ALL False."""
import itertools
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cosets import (enumerate_cosets, certify, word, words_of, trace, ev, frame, transposition, pmul, ID)   # noqa: E402

RESULTS = []
LETTERS = 'xyz'
PAIRS = list(itertools.permutations(LETTERS, 2))
TRIPLES = list(itertools.permutations(LETTERS, 3))


def check(name, ok, detail=''):
    RESULTS.append(bool(ok))
    print('%s %s%s' % ('PASS' if ok else 'FAIL', name, (': ' + detail) if detail else ''))


# the letters x, y, z of each model, by their cycles on the points 0, ..., n - 1
CYCLES = {
    't5': (75, [
        [[0, 25], [1, 49, 5, 26, 24, 30], [2, 43, 10, 27, 18, 35], [3, 37, 15, 28, 12, 40], [4, 31, 20, 29, 6, 45],
        [7, 44, 9, 32, 19, 34], [8, 38, 14, 33, 13, 39], [11, 46, 23, 36, 21, 48], [16, 47, 17, 41, 22, 42], [50,
        55, 54], [51, 60, 73], [52, 65, 67], [53, 70, 61], [56, 59, 74], [57, 64, 68], [58, 69, 62], [66, 72, 71]],
        [[0, 50], [1, 74, 5, 51, 24, 55], [2, 68, 10, 52, 18, 60], [3, 62, 15, 53, 12, 65], [4, 56, 20, 54, 6, 70],
        [7, 69, 9, 57, 19, 59], [8, 63, 14, 58, 13, 64], [11, 71, 23, 61, 21, 73], [16, 72, 17, 66, 22, 67], [25,
        30, 29], [26, 35, 48], [27, 40, 42], [28, 45, 36], [31, 34, 49], [32, 39, 43], [33, 44, 37], [41, 47, 46]],
        [[0, 5, 4], [1, 10, 23], [2, 15, 17], [3, 20, 11], [6, 9, 24], [7, 14, 18], [8, 19, 12], [16, 22, 21], [25,
        50], [26, 74, 30, 51, 49, 55], [27, 68, 35, 52, 43, 60], [28, 62, 40, 53, 37, 65], [29, 56, 45, 54, 31, 70],
        [32, 69, 34, 57, 44, 59], [33, 63, 39, 58, 38, 64], [36, 71, 48, 61, 46, 73], [41, 72, 42, 66, 47, 67]],
    ]),
    't7': (21, [
        [[0, 7], [1, 9, 4, 8, 2, 11], [3, 13, 5, 10, 6, 12], [14, 15, 19], [17, 20, 18]],
        [[0, 14], [1, 16, 4, 15, 2, 18], [3, 20, 5, 17, 6, 19], [7, 8, 12], [10, 13, 11]],
        [[0, 1, 5], [3, 6, 4], [7, 14], [8, 16, 11, 15, 9, 18], [10, 20, 12, 17, 13, 19]],
    ]),
    's5c': (8, [[[0, 1], [2, 3, 4], [5, 6, 7]], [[0, 2], [1, 3, 4], [5, 6, 7]], [[0, 3, 4], [1, 2], [5, 6, 7]]]),
}
# the letters x, y, z of each model with a count: the image of each point, and the count at each point
COUNTED = {
    'bo3': (9, [
        [1, 2, 0, 6, 8, 4, 7, 5, 3],
        [1, 1, 1, 1, 1, 1, 1, 1, 1],
        [3, 7, 4, 1, 0, 8, 5, 2, 6],
        [1, 1, 0, 1, 1, 2, 0, 2, 1],
        [5, 8, 6, 7, 3, 1, 0, 4, 2],
        [1, 1, 0, 2, 0, 1, 1, 1, 2],
    ]),
    'bo4': (36, [
        [1, 7, 0, 9, 12, 15, 18, 21, 25, 27, 24, 2, 32, 28, 3, 20, 19, 4, 22, 29, 5, 11, 6, 17, 33, 26, 8, 34, 10,
        16, 14, 13, 35, 31, 30, 23],
        [1, 1, 1, 0, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 0, 0, 1, 1, 1, 2, 1, 1, 2, 1, 1, 2, 1, 1, 0, 0, 1],
        [3, 6, 8, 4, 0, 2, 21, 23, 1, 16, 22, 30, 19, 29, 25, 14, 34, 26, 17, 35, 13, 5, 33, 24, 7, 9, 12, 32, 27,
        10, 31, 11, 28, 20, 15, 18],
        [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 0, 1, 2, 1, 1, 0, 1, 2, 1, 1, 1, 1, 0, 1, 1, 1],
        [5, 9, 12, 15, 18, 7, 0, 8, 11, 10, 1, 6, 13, 2, 17, 27, 3, 33, 32, 4, 24, 34, 28, 19, 29, 30, 23, 25, 20,
        31, 16, 22, 26, 14, 35, 21],
        [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 2, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 2, 2, 1, 1, 1, 1, 1, 1, 1],
    ]),
    'bo5': (45, [
        [1, 7, 0, 14, 18, 21, 24, 23, 27, 25, 31, 2, 29, 4, 38, 3, 19, 30, 26, 33, 6, 22, 5, 11, 20, 41, 44, 28, 8,
        9, 34, 42, 10, 16, 17, 12, 39, 13, 43, 32, 15, 35, 36, 40, 37],
        [1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 0, 1, 1, 1, 1, 1, 1, 2, 0, 2, 1, 1, 0, 2, 1, 1, 1,
        1, 2, 1, 0, 1, 1, 2, 1, 0],
        [3, 6, 8, 4, 0, 2, 23, 25, 1, 24, 33, 35, 30, 28, 17, 27, 15, 43, 20, 13, 44, 12, 39, 5, 41, 26, 7, 14, 18,
        32, 9, 40, 38, 42, 10, 36, 11, 31, 29, 34, 37, 21, 22, 16, 19],
        [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 2, 1,
        1, 1, 1, 0, 1, 1, 2, 1, 1],
        [5, 9, 12, 16, 19, 7, 0, 8, 11, 10, 1, 6, 13, 2, 18, 41, 38, 3, 39, 26, 4, 25, 31, 43, 29, 30, 28, 40, 37,
        21, 35, 34, 22, 32, 36, 24, 33, 20, 27, 14, 17, 42, 15, 44, 23],
        [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 0, 1, 1, 1, 1, 1, 0, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 2, 0, 2, 1,
        1, 1, 1, 1, 1, 1, 1, 1, 1],
    ]),
    'bo7': (63, [
        [1, 7, 0, 14, 17, 8, 21, 16, 27, 26, 28, 2, 34, 29, 15, 3, 11, 18, 4, 5, 24, 45, 6, 49, 44, 41, 39, 38, 31,
        9, 53, 10, 19, 13, 42, 12, 30, 56, 32, 33, 48, 35, 25, 54, 20, 40, 51, 52, 22, 50, 23, 59, 60, 36, 46, 47,
        57, 37, 55, 61, 62, 43, 58],
        [1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 2, 0, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1,
        1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 2, 2, 1, 1, 1, 1],
        [3, 8, 12, 7, 0, 14, 23, 10, 9, 1, 11, 4, 13, 2, 27, 26, 38, 34, 29, 22, 5, 46, 43, 45, 6, 36, 30, 28, 32,
        15, 33, 48, 20, 18, 37, 17, 35, 25, 40, 58, 16, 39, 59, 19, 54, 31, 47, 21, 24, 51, 52, 56, 57, 55, 49, 50,
        61, 62, 41, 60, 42, 44, 53],
        [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1,
        1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 0, 1, 1, 1, 0, 2, 1, 1],
        [5, 4, 10, 2, 16, 6, 0, 25, 20, 18, 1, 32, 36, 30, 19, 13, 3, 41, 39, 28, 38, 24, 31, 22, 40, 26, 7, 45, 8,
        52, 9, 21, 33, 11, 29, 54, 42, 12, 14, 15, 23, 37, 17, 56, 59, 51, 44, 53, 61, 43, 58, 27, 34, 60, 55, 35,
        46, 47, 57, 49, 50, 62, 48],
        [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
        1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    ]),
}


# ---------------------------------------------------------------- the models and the words
class Model:
    """three letters, each an image and a count at each point"""

    def __init__(self, n, letters):
        self.n = n
        self.letters = dict(zip(LETTERS, letters))

    def read(self, w):
        pos, cnt = list(range(self.n)), [0] * self.n
        for a in w:
            img, c = self.letters[a]
            for i in range(self.n):
                cnt[i] += c[pos[i]]
                pos[i] = img[pos[i]]
        return tuple(pos), tuple(cnt)

    def tie(self, u, v):
        return self.read(u) == self.read(v)

    def one(self, w):
        return self.read(w) == self.read('')

    def lines(self):
        return all(self.tie(p + q * 4, q * 3 + r + q) for p, q, r in TRIPLES)

    def apart(self):
        return len({self.read(a) for a in LETTERS}) == 3


def from_cycles(n, cycles):
    img = list(range(n))
    for cyc in cycles:
        for i, a in enumerate(cyc):
            img[a] = cyc[(i + 1) % len(cyc)]
    return img, [0] * n


def cycled(name):
    n, cycles = CYCLES[name]
    return Model(n, [from_cycles(n, c) for c in cycles])


def counted(name):
    n, rows = COUNTED[name]
    return Model(n, [(rows[2 * i], rows[2 * i + 1]) for i in range(3)])


def group_model(extra):
    """G0 modulo the extra relators, on its elements (the regular action), certified"""
    rels = [word(t, LETTERS) for t in CLAUSES + ['xxxxxx'] + extra]
    tab = enumerate_cosets(3, rels)
    ok = certify(tab, rels)
    n = len(tab)
    return Model(n, [([tab[k][2 * i] for k in range(n)], [0] * n) for i in range(3)]), ok, tab


def inverse(t):
    return ''.join(a.swapcase() for a in reversed(t))


CLAUSES = [p + q * 3 + r.upper() + q.upper() * 3 for p, q, r in TRIPLES]
L = lambda k: 'x' * (6 * k)                                       # noqa: E731
bondS = lambda a, b: b * 3 + a * 2 + b * 3 + a * 4                # noqa: E731
bondC = lambda a, b, c: b * 3 + a * 2 + c * 3 + a * 4             # noqa: E731
far6 = lambda a, b: a * 4 + b * 3 + a * 2 + b * 3 + a * 2 + b * 3 + a * 4 + b * 3   # noqa: E731
t_ = lambda a, b: a * 3 + b * 3                                   # noqa: E731
p162 = lambda a, b: (t_(a, b) + a * 2 + t_(a, b) + a * 4, a * 2 + t_(a, b) + a * 4 + t_(a, b))   # noqa: E731
gstar = lambda a, b: (a * 2 + b * 2, b * 2 + a * 2)               # noqa: E731
T, C = 'xxxyyy', 'xx'


def lam_colour(tab):
    """the length modulo six and the colour of each element, read on a shortest word"""
    out = {}
    for k, w in words_of(tab).items():
        lam, col = 0, ID
        for g in w:
            lam += -1 if g % 2 else 1
            col = pmul(col, transposition(g // 2))
        out[k] = (lam % 6, col)
    return out


def commute(M, elems):
    return all(M.tie(u + v, v + u) for u, v in itertools.combinations(elems, 2))


# ---------------------------------------------------------------- S1: Theta_5 and Theta_7
s1, d1 = True, []
for name, p in (('t5', 5), ('t7', 7)):
    M = cycled(name)
    ok = (M.lines() and M.apart() and all(M.one(a * 6) for a in LETTERS) and M.one('xyz' * (2 * p))
          and not M.one('xyz' * 2))
    s1 &= ok
    d1.append('%d points %s' % (M.n, ok))
check('S1 Theta_5 and Theta_7 map onto models on 75 and 21 points where (xyz)^2 has order 5 and 7', s1, ', '.join(d1))

# ---------------------------------------------------------------- S2: the bonds
PRIMES = {3: [3], 4: [2], 5: [5], 7: [7]}
s2, d2 = True, []
for s in (3, 4, 5, 7):
    M = counted('bo%d' % s)
    six = M.read(L(1)) == (tuple(range(M.n)), (6,) * M.n)
    same = all(M.tie(bondS(a, b) * s, L(2 * s)) for a, b in PAIRS)
    cross = all(M.tie(bondC(a, b, c) * 3, L(6)) for a, b, c in TRIPLES)
    exact = (all(not M.tie(bondS(a, b) * (s // p), L(2 * s // p)) for a, b in PAIRS for p in PRIMES[s])
             and all(not M.tie(bondC(a, b, c), L(2)) for a, b, c in TRIPLES))
    pos, cnt = M.read('xyz' * 2)
    fixed = [cnt[i] for i in range(M.n) if pos[i] == i and cnt[i] < 6]
    ok = M.lines() and M.apart() and six and same and cross and exact and bool(fixed)
    s2 &= ok
    d2.append('bo%d: %d points, a count %s' % (s, M.n, fixed[0] if fixed else None))
check('S2 at s = 3, 4, 5, 7 a model of the bonds s and 3, none less, where L has the count 6 at every point and '
      '(xyz)^2 fixes a point with a count below six', s2, '; '.join(d2))

# ---------------------------------------------------------------- S3: the bond 2 at distance six
S5C = cycled('s5c')
G02, ok02, _ = group_model([bondS('x', 'y') * 2])


def far_model(M):
    return (M.lines() and M.apart() and all(M.tie(far6(a, b) * 2, L(8)) and not M.tie(far6(a, b), L(4))
                                            for a, b in PAIRS))


def near(M, f):
    """whether the bond 2 at distance four holds at every ordering of the letters (True), at none (False), or mixed"""
    held = {M.tie(f(*abc) * 2, L(4)) for abc in TRIPLES}
    return held.pop() if len(held) == 1 else None


one_colour = lambda a, b, c: bondS(a, b)          # noqa: E731
s3 = (ok02 and G02.n == 576 and far_model(S5C) and far_model(G02)
      and near(S5C, bondC) is True and near(S5C, one_colour) is False
      and near(G02, bondC) is False and near(G02, one_colour) is True)
check('S3 the bond 2 at far6 holds in Z3 x S5 (with the bond 2 at two colours, not at one) and in G0[2] of order 576 '
      '(at one colour, not at two)', s3, 'G0[2] has order %d' % G02.n)

# ---------------------------------------------------------------- S4: (tc)^m against (P162)
EU = {4: (7, ((1, 1), (6, 2))), 5: (5, ((0, 2), (1, 3))), 6: (11, ((2, 4), (8, 1))), 7: (13, ((2, 10), (9, 1))),
      9: (19, ((0, 1), (16, 3)))}


def mobius(q, m):
    """u -> (a u + b) / (c u + d) on 0, ..., q - 1 and the point at infinity, q"""
    (a, b), (c, d) = m
    img = []
    for u in range(q + 1):
        num, den = (a, c) if u == q else ((a * u + b) % q, (c * u + d) % q)
        img.append(q if den == 0 else num * pow(den, -1, q) % q)
    return img


s4, d4 = True, []
for m, (q, ymat) in EU.items():
    xy = [(mobius(q, ((3, q - 3), (1, 0))), [0] * (q + 1)), (mobius(q, ymat), [0] * (q + 1))]
    half = Model(q + 1, xy + [xy[0]])
    zimg = half.read('xxx' + 'y' + 'xxx')[0]
    M = Model(q + 1, xy + [(list(zimg), [0] * (q + 1))])
    ok = (M.lines() and M.apart() and all(M.one(a * 6) for a in LETTERS)
          and all(M.one((t_(a, b) + a * 2) * m) for a, b in PAIRS) and all(not M.tie(*p162(a, b)) for a, b in PAIRS))
    s4 &= ok
    d4.append('m = %d: %s' % (m, ok))
check('S4 at m = 4, 5, 6, 7, 9 a model in PGL(2, q) closes (tc)^m and keeps the sides of (P162) apart', s4,
      ', '.join(d4))

# ---------------------------------------------------------------- S5: the pairings
EXCH = TRIPLES
TWELVE = [(dict(zip(LETTERS, sg)), back) for sg in TRIPLES for back in (False, True)]


def act(g, e):
    sg, back = g
    f = tuple(sg[a] for a in e)
    return f[::-1] if back else f


def pairings(items):
    if not items:
        yield []
        return
    a = items[0]
    for i in range(1, len(items)):
        for rest in pairings(items[1:i] + items[i + 1:]):
            yield [frozenset((a, items[i]))] + rest


ALL = [frozenset(p) for p in pairings(EXCH)]
kept = [p for p in ALL if all(frozenset(frozenset(act(g, e) for e in pr) for pr in p) == p for g in TWELVE)]
pivot = frozenset(frozenset((e, e[::-1])) for e in EXCH)
maps = []
for images in itertools.product(EXCH, repeat=6):
    P = dict(zip(EXCH, images))
    if all(P[e] != e for e in EXCH) and all(P[act(g, e)] == act(g, P[e]) for g in TWELVE for e in EXCH):
        maps.append(P)
s5 = len(ALL) == 15 and kept == [pivot] and len(maps) == 1 and all(maps[0][e] == e[::-1] for e in EXCH)
check('S5 the twelve maps keep exactly one of the 15 pairings, the pivot pairing, and reading backwards is the one map '
      'with no fixed point that commutes with them', s5, '%d pairings, %d kept, %d maps' % (len(ALL), len(kept),
                                                                                           len(maps)))

# ---------------------------------------------------------------- S6: the roles
M54, ok54, tab54 = group_model([a * 2 + b * 2 + c * 2 for a, b, c in TRIPLES])
s6 = (all(frame(ev(a * 3 + b + a * 3)) == frame(ev(a * 6 + c)) for a, b, c in TRIPLES)
      and ok54 and M54.n == 54
      and all(not M54.tie(a * k + b + a * (6 - k), a * 6 + c) for a, b, c in TRIPLES for k in (1, 5)))
check('S6 a^3 b a^3 ~ a^6 c holds in G0, and in G0 / N54, of order 54, a b a^5 and a^5 b a are apart from a^6 c', s6,
      'order %d' % M54.n)

# ---------------------------------------------------------------- S7: the Gray graph and its dual
G162, okA, tabA = group_model([u + inverse(v) for u, v in (p162(a, b) for a, b in PAIRS)])
GST, okB, tabB = group_model([u + inverse(v) for u, v in (gstar(a, b) for a, b in PAIRS)])
lcA, lcB = lam_colour(tabA), lam_colour(tabB)
wA, wB = words_of(tabA), words_of(tabB)
textA = [''.join('xyzXYZ'[g // 2 + 3 * (g % 2)] for g in wA[k]) for k in range(G162.n) if lcA[k][0] == 0]
textB = [''.join('xyzXYZ'[g // 2 + 3 * (g % 2)] for g in wB[k]) for k in range(GST.n) if lcB[k][1] == ID]


def readable(M, texts):
    """a word with inverse letters read in a model where x^6 = 1: X is x^5"""
    return [''.join(a.lower() * 5 if a.isupper() else a for a in t) for t in texts]


tc = 'xxxyyyxx'
s7 = (okA and okB and G162.n == 162 and GST.n == 162
      and commute(G162, readable(G162, textA)) and commute(GST, readable(GST, textB))
      and all(not G162.tie(*gstar(a, b)) for a, b in PAIRS) and all(not GST.tie(*p162(a, b)) for a, b in PAIRS)
      and G162.one(tc * 9) and not G162.one(tc * 3))
check('S7 G0 / G0\'\' and G0 / H\' have order 162, the sides of (G*) are apart in the first and those of (P162) in the '
      'second, and tc has order nine in the first', s7, 'orders %d, %d; %d and %d elements commute'
      % (G162.n, GST.n, len(textA), len(textB)))

# ---------------------------------------------------------------- S8: G0 / F4
F4M, ok4, tab4 = group_model(['xxZZ'])
lc4 = lam_colour(tab4)
cube = lambda w: ''.join(a * 3 for a in w)                        # noqa: E731
const = lambda w, a: a * len(w)                                    # noqa: E731
fifth = lambda w: ''.join(a * 5 for a in w)                        # noqa: E731
s8 = (ok4 and F4M.n == 18 and len(set(lc4.values())) == 18 and F4M.apart()
      and F4M.one(cube(C)) and not any(F4M.one(cube(w)) for w in (T, T + C, T + T + C))
      and all(F4M.one(const(T, a)) and not any(F4M.one(const(w, a)) for w in (C, T + C, T + T + C))
              for a in LETTERS)
      and F4M.tie(fifth(T), T) and F4M.tie(fifth(C), C * 2) and F4M.tie(fifth(T + C), (T + T + C) * 2)
      and F4M.tie(fifth(T + T + C), (T + C) * 2))
check('S8 G0 modulo xx ~ zz is G0 / F4, of order 18, with the letters apart; the cube level kills c alone, a constant '
      'level t alone, and the fifth powers fix t, square c and exchange tc and t^2 c up to squares', s8,
      'order %d, %d values of the length and the colour' % (F4M.n, len(set(lc4.values()))))

# ---------------------------------------------------------------- S9: the layouts, and the group of order 486
def orbits(tab, words):
    """the orbit of each row under some words acting on the right, as a number"""
    seen, k = {}, 0
    for r in range(len(tab)):
        if r not in seen:
            seen[r], todo = k, [r]
            for v in todo:
                for w in words:
                    u = trace(tab, v, word(w, 'xyz'))
                    if u not in seen:
                        seen[u] = k
                        todo.append(u)
            k += 1
    return seen


def layout(tab):
    """the graph of the TriStars (0, i) and the hosts (1, j), one edge for each leg"""
    star, host, leg = orbits(tab, ('xxx', 'yyy')), orbits(tab, ('x',)), orbits(tab, ('xxx',))
    edges = {leg[r]: ((0, star[r]), (1, host[r])) for r in range(len(tab))}
    adj = {}
    for u, v in edges.values():
        adj.setdefault(u, []).append(v)
        adj.setdefault(v, []).append(u)
    return adj


def lcf(n, jumps):
    adj = {v: {(v + 1) % n, (v - 1) % n} for v in range(n)}
    for v in range(n):
        adj[v].add((v + jumps[v % len(jumps)]) % n)
    return {v: sorted(a) for v, a in adj.items()}


def isomorphism(A, B, starts):
    """an isomorphism of two connected cubic graphs that carries the start of A into starts, or None"""
    first = next(iter(A))
    order, parent = [first], {first: None}
    for v in order:
        for u in A[v]:
            if u not in parent:
                parent[u] = v
                order.append(u)
    f, used = {}, set()

    def place(i):
        if i == len(order):
            return True
        v = order[i]
        for w in (B[f[parent[v]]] if i else starts):
            if w not in used and all(f[u] in B[w] for u in A[v] if u in f):
                f[v] = w
                used.add(w)
                if place(i + 1):
                    return True
                del f[v]
                used.discard(w)
        return False

    good = (len(A) == len(B) and all(len(set(a)) == 3 for g in (A, B) for a in g.values()) and place(0)
            and len(order) == len(A) and all(f[u] in B[f[v]] for v in A for u in A[v]))
    return dict(f) if good else None


def normal_subgroups(tab):
    """every normal subgroup of the group of a table, as a set of rows"""
    n, ws = len(tab), words_of(tab)
    M = [[trace(tab, i, ws[j]) for j in range(n)] for i in range(n)]
    back = [row.index(0) for row in M]
    gens = [tab[0][2 * i] for i in range(3)]

    def closure(rows):
        conj, todo = set(rows), list(rows)
        for s in todo:
            for g in gens:
                t = M[M[g][s]][back[g]]
                if t not in conj:
                    conj.add(t)
                    todo.append(t)
        group, todo = {0}, [0]
        for h in todo:
            for s in conj:
                if M[h][s] not in group:
                    group.add(M[h][s])
                    todo.append(M[h][s])
        return frozenset(group)

    one = {closure([r]) for r in range(n)}
    every, todo = set(one), list(one)
    for a in todo:
        for b in one:
            c = closure(a | b)
            if c not in every:
                every.add(c)
                todo.append(c)
    return every


_, okn, tabn = group_model(['xyxxy' + inverse('yxxyx')])
ten = normal_subgroups(tabn)
L54, LA, LB = layout(tab54), layout(tabA), layout(tabB)
PAPPUS, GRAY = lcf(18, [5, 7, -7, 7, -7, -5]), lcf(54, [-25, 7, -7, 13, -13, 25])
side = lambda g, k: [v for v in g if v[0] == k]                    # noqa: E731
index10 = sorted(486 // len(s) for s in ten)
s9 = (okn and len(tabn) == 486
      and isomorphism(L54, PAPPUS, list(PAPPUS)) is not None
      and all(isomorphism(g, GRAY, list(GRAY)) is not None for g in (LA, LB))
      and next(iter(LA))[0] == 0 and isomorphism(LA, LB, side(LB, 0)) is None
      and isomorphism(LA, LB, side(LB, 1)) is not None
      and isomorphism(L54, L54, side(L54, 1 - next(iter(L54))[0])) is not None
      and index10 == [1, 2, 3, 6, 6, 18, 54, 162, 162, 486])
check('S9 the layouts of N54, G0\'\' and H\' are the Pappus graph and the Gray graph twice, dual to each other, and '
      'G0 / gamma_4 has ten normal subgroups', s9, 'indices %s' % index10)

print('ALL', all(RESULTS))
sys.exit(0 if all(RESULTS) else 1)
