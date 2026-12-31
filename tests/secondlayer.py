"""The pairs of five letters that Theta identifies, read in the second layer of F4 (python3 -I secondlayer.py; standard
library only).

F4 is the kernel of the map of G0 onto Z3 x S3 (the length modulo three and the colour, the letter a to the
transposition of the two others), free of rank four. It is the group of the loops of K3,3, whose nodes are the three
phases (the length modulo three) and the three colours. A letter q read after a prefix w goes from the phase n of w to
the colour w(q) and on to the phase n + 1: along the edge (n, w(q)), then back along the edge (n + 1, w(q)). For a
loop of homology zero, the sum of e_i ^ e_j over its steps i before j, in the second exterior power of Z^9 (one basis
vector for each edge), is twice its class in the second layer [F4, F4] / [F4, [F4, F4]], which is the second exterior
power of H1(K3,3), free of rank six (a loop a b a^-1 b^-1 gives 2 a ^ b). G0 acts on the layer through Z3 x S3, by
the eighteen moves of the phases and the colours, and F4 acts trivially; so the image in the layer of the normal
closure in G0 of an element of [F4, F4] is spanned by the eighteen images of its class. Ranks are taken over Q and
modulo 2, 3, 5, 7 and 11.
 L1 Thirteen loops, the commutator of the turn xxxyyy and xx behind each word of at most two letters, span the
    homology of K3,3, of rank four.
 L2 Their commutators span the layer, of rank six.
 L3 (xyz)^2 lies in [F4, F4], and the image of its normal closure has rank three.
 L4 At the six pairs u ~ v with a fifth power, u v^-1 lies in [F4, F4] and the image of its normal closure spans the
    same space as that of (xyz)^2.
 L5 At the three others, yxzyx ~ xyzxy and its two relabellings, u v^-1 lies in [F4, F4] and the image of its normal
    closure has rank two, inside that of (xyz)^2. The normal closure of u v^-1 lies in that of (xyz)^2 (finality.py,
    N4); so it is a proper subgroup of it, the quotient of the second by the first maps onto a group of rank one and
    is infinite, and G0 modulo u v^-1 maps onto Theta and is not Theta.
"""
import sys
from fractions import Fraction
from itertools import combinations, permutations


S = {'x': (0, 2, 1), 'y': (2, 1, 0), 'z': (1, 0, 2)}
NAME = 'xyz'


def steps(word, n=0, g=(0, 1, 2)):
    """the signed edges of the path of a word of letters (capital = inverse), from phase n and colouring g"""
    out = []
    for a in word:
        q = NAME.index(a.lower()); k = g[q]
        t = S[a.lower()]; g = tuple(g[t[i]] for i in range(3))
        m = (n + 1) % 3 if a.islower() else (n - 1) % 3
        out += [((n, k), 1), ((m, k), -1)]; n = m
    return out, n, g


EDGES = [(i, j) for i in range(3) for j in range(3)]
PAIRS = list(combinations(range(9), 2))


def area(word):
    st, n, g = steps(word)
    v = [0] * 9
    A = dict.fromkeys(PAIRS, 0)
    for e, s in st:
        j = EDGES.index(e)
        for i in range(9):
            if i < j: A[i, j] += s * v[i]
            elif i > j: A[j, i] -= s * v[i]
        v[j] += s
    return v, n, g, A


def move(A, r, p):
    B = dict.fromkeys(PAIRS, 0)
    for (i, j), c in A.items():
        a, b = [EDGES.index(((EDGES[k][0] + r) % 3, p[EDGES[k][1]])) for k in (i, j)]
        if a < b: B[a, b] += c
        else: B[b, a] -= c
    return B


def rank(rows, p=0):
    rows = [[Fraction(c) if not p else c % p for c in r] for r in rows]
    rk = 0
    for col in range(len(rows[0])):
        piv = next((i for i in range(rk, len(rows)) if rows[i][col]), None)
        if piv is None: continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        inv = 1 / rows[rk][col] if not p else pow(rows[rk][col], -1, p)
        for i in range(rk + 1, len(rows)):
            f = rows[i][col] * inv
            if f: rows[i] = [(x - f * y) if not p else (x - f * y) % p for x, y in zip(rows[i], rows[rk])]
        rk += 1
    return rk


def inv(word):
    return word[::-1].swapcase()


def span(*words):
    out = []
    for w in words:
        v, n, g, A = area(w)
        assert not any(v) and n == 0 and g == (0, 1, 2), (w, v, n, g)
        assert all(c % 2 == 0 for c in A.values()), w
        A = {q: c // 2 for q, c in A.items()}
        out += [[move(A, r, p)[q] for q in PAIRS] for r in range(3) for p in permutations(range(3))]
    return out


# the four-cycles of K_{3,3}: the commutator of the turn xxxyyy and xx, behind the words of at most two letters
LOOPS = [m + 'xxxyyyxxYYYXXXXX' + inv(m) for m in ['', *'xyz', *(a + b for a in 'xyz' for b in 'xyz')]]
PRIMES = (2, 3, 5, 7, 11)


def ranks(R):
    return [rank(R)] + [rank(R, p) for p in PRIMES]


bad = 0


def check(what, got):
    global bad
    bad += not got
    print(f'{what}: {bool(got)}')


check('L1 the loops span the homology of K3,3, of rank 4', rank([area(w)[0] for w in LOOPS]) == 4)
WHOLE = span(*(a + b + inv(a) + inv(b) for a, b in combinations(LOOPS, 2)))
check('L2 their commutators span the second layer, of rank 6', ranks(WHOLE) == [6] * 6)
T = span('xyzxyz')
check('L3 (xyz)^2 spans rank 3 of it, over Q and at 2, 3, 5, 7, 11', ranks(T) == [3] * 6)
BASE = ('zzzzz', 'yxzyx', 'xyzxy')
for p in ('xyz', 'yzx', 'zxy'):
    five, u, v = (''.join(dict(zip('xyz', p))[c] for c in w) for w in BASE)
    A, B, C = span(five + inv(u)), span(five + inv(v)), span(u + inv(v))
    check(f'L4 {five} ~ {u} and {five} ~ {v} span the same space as (xyz)^2, of rank 3',
          ranks(A) == ranks(B) == [3] * 6 == ranks(A + T) == ranks(B + T))
    check(f'L5 {u} ~ {v} spans rank 2 inside it', ranks(C) == [2] * 6 and ranks(C + T) == [3] * 6)
print('ALL', not bad)
sys.exit(1 if bad else 0)
