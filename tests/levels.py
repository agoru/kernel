"""The levels at the load lengths 1 to 9, the endomorphisms modulo L, and the merge (python3 -I levels.py; standard
library only).

G is the group of Q6 and G0 = G/<L> (the library `cosets.py`: an element (w, s, n), its image (w, s) in
G0 = (Z3 * Z3 * Z3) x| S3 and its count n). g_a is the image of the letter a in G0, phi the automorphism g_a -> g_a^-1
of G0 and s3 the endomorphism g_a -> g_a^3. A level is a substitution (X, Y, Z) of strings at which the six cube clauses
hold, here read in G: B A^3 = A^3 tau_a(B) for the images A, B of two letters a != b, with tau_a the exchange of the
two letters other than a, and X^6 = Y^6 = Z^6. A level is counted as a map, its loads read as elements of G (two
strings of one value give one level), and it is constant when its three loads are equal. inn_h is the conjugation
by h, and s_m the scale map a -> a^m.
 L1 At the load lengths 1, 3, 5, 7, 9 there are 6, 6, 6, 42, 186 non-constant levels, and at 2, 4, 6, 8
    none. The constant ones are the values of the strings of the length, one each (3, 27, 207, 1551, 11583 at the odd
    lengths). Every pair (X, Y) of values with X^6 = Y^6 is tried, Z = X^-3 Y X^3 forced by the clause at the pivot
    x, and the triple is kept when Z is the value of a string and all the clauses hold.
 L2 Each non-constant level of L1 is inn_h s_m at its load length m: an element h of G0 is read off the images of the
    three cubes (each the conjugate h s_a h^-1 of the transposition s_a, so s gives the letters' images and the longest
    of the three half-words gives the free part of h), and then X, Y, Z are h x^m h^-1, h y^m h^-1, h z^m h^-1 in G.
    By the residue of m modulo 6 the reduction is inn_h, inn_h phi or inn_h s3.
 L3 Modulo L every endomorphism of G0 is the reduction of a level of odd load length, except the constants at a w with
    lambda(w) even, which are the reductions of constant levels of even load length alone. For h in the ball of radius
    three of G0 and r = 1, 3, 5: with p and q the strings that spell h and h^-1 (each inverse letter written as its
    fifth power), a -> p a^r q is a level, of odd load length r + |p| + |q|, whose reduction is inn_h, inn_h s3,
    inn_h phi. For each w with w^6 = 1 in that ball, the constant level at a string of image w has load length
    lambda(w) modulo 6 and reduces to the constant g -> w^lambda(g); at w = g_x^2 and w = 1 the strings xx and xxxxxx. A
    non-constant level reduces to a non-constant map, so a constant at w with lambda(w) even is the reduction of no
    level of odd load length.
 L4 The merge mu = (xxz, yyx, zzy) is not an endomorphism, even modulo L: in G0 every one of the six clauses fails at
    it, and the image of xxz has infinite order, so even g_x^6 = 1 is not kept.
 L5 The proof of the article for the count of L1. An element (w, s) of G0 is read off a string of length n with n = l(w) + 3 rho at
    the least: l counts the letters of w, one for a letter and two for its inverse, and rho = 0, 1 or 2 as s and the
    permutation of the string so spelt differ by 1, by a transposition or by a 3-cycle. This is compared with every string of at
    most eight letters. With h = (u, sigma), u of k syllables, the three loads h a^m h^-1 are strings exactly from the m of the
    article's table on: compared at every u of at most six syllables. So the numbers of non-constant levels are
    6 (16^j + (-8)^j - 1) at m = 6j + 1 and 6 (2 16^j - 1) at 6j + 3 and 6j + 5: compared to m = 19.
Exit 1 on a FAIL; the last line is ALL True or ALL False."""
import os
import sys
from collections import defaultdict

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cosets import ONE, LET, ID, mul, inv, gpow, ev, frame, frame_order, classes, tau   # noqa: E402

RESULTS = []


def check(name, ok, detail=''):
    RESULTS.append(bool(ok))
    print('%s %s%s' % ('PASS' if ok else 'FAIL', name, (': ' + detail) if detail else ''))


def clauses_hold(img):
    for a in range(3):
        c3 = gpow(img[a], 3)
        for b in range(3):
            if a != b and mul(img[b], c3) != mul(c3, img[tau(a, b)]):
                return False
    return gpow(img[0], 6) == gpow(img[1], 6) == gpow(img[2], 6)


def levels(m):
    """the levels of load length m whose loads are values of strings: the constant ones and the others"""
    vals = set(classes(m))
    by6 = defaultdict(list)
    for g in vals:
        by6[gpow(g, 6)].append(g)
    const, other = [], []
    for group in by6.values():
        for X in group:
            X3 = gpow(X, 3)
            X3i = inv(X3)
            for Y in group:
                Z = mul(X3i, Y, X3)
                if Z in vals and clauses_hold((X, Y, Z)):
                    (const if X == Y == Z else other).append((X, Y, Z))
    return vals, const, other


# ---------------------------------------------------------------- L1: the counts
EXPECT = {1: 6, 2: 0, 3: 6, 4: 0, 5: 6, 6: 0, 7: 42, 8: 0, 9: 186}
FOUND = {m: levels(m) for m in EXPECT}
check('L1 non-constant levels at load lengths 1..9: %s' % [len(FOUND[m][2]) for m in EXPECT],
      all(len(FOUND[m][2]) == EXPECT[m] for m in EXPECT)
      and all(len(FOUND[m][1]) == len(FOUND[m][0]) for m in EXPECT)
      and [len(FOUND[m][0]) for m in (1, 3, 5, 7, 9)] == [3, 27, 207, 1551, 11583],
      'constant %s' % [len(FOUND[m][1]) for m in EXPECT])


# ---------------------------------------------------------------- L2: each is inn_h s_m
def g0(g):
    return (g[0], g[1], 0)


def read_h(img):
    """h with h s_a h^-1 the image of each cube: s from the fixed letters, the free part from the half-words"""
    cubes = [frame(gpow(g, 3)) for g in img]
    fixed = []
    for w, s in cubes:
        f = [i for i in range(3) if s[i] == i]
        if s == ID or len(f) != 1:
            return None
        fixed.append(f[0])
    if sorted(fixed) != [0, 1, 2]:
        return None
    sigma = tuple(fixed)                                   # sigma(a) = the letter fixed by the image of s_a
    halves = [w[:len(w) // 2] for w, _ in cubes]
    u = max(halves, key=len)
    return (u, sigma, 0)


def is_scaled(img, m):
    h = read_h(img)
    if h is None:
        return None
    hi = inv(h)
    if all(mul(h, gpow(LET[a], m), hi) == img[a] for a in range(3)):
        return h
    return None


ok2, kinds = True, {}
for m in (1, 3, 5, 7, 9):
    hs = [is_scaled(img, m) for img in FOUND[m][2]]
    ok2 = ok2 and all(h is not None for h in hs) and len(set(hs)) == len(hs)
    kinds[m] = {1: 'inn_h', 5: 'inn_h phi', 3: 'inn_h s3'}[m % 6]
check('L2 every non-constant level is inn_h s_m at its load length, h read off its cubes, a different h for each',
      ok2, ', '.join('%d: %s' % (m, kinds[m]) for m in kinds))


# ---------------------------------------------------------------- L3: modulo L
GENS0 = [(g0(LET[a]), 'xyz'[a]) for a in range(3)] + [(g0(inv(LET[a])), 'xyz'[a] * 5) for a in range(3)]


def ball0(r):
    """the elements of G0 of length at most r in the g_a and their inverses, each with a spelling string"""
    seen = {g0(ONE): ''}
    front = [g0(ONE)]
    for _ in range(r):
        nxt = []
        for g in front:
            for s, text in GENS0:
                h = g0(mul(g, s))
                if h not in seen:
                    seen[h] = seen[g] + text
                    nxt.append(h)
        front = nxt
    return seen


B3 = ball0(3)


def spell_inverse(text):
    """a string of image h^-1: the letters reversed, each written as its fifth power"""
    return ''.join(ch * 5 for ch in reversed(text))


def reduction(img):
    return tuple(frame(g) for g in img)


def target(h, r):
    """the images of inn_h psi_r at the letters, psi_1 = 1, psi_3 = s3, psi_5 = phi"""
    return tuple(frame(mul(h, gpow(g0(LET[a]), r), inv(h))) for a in range(3))


ok3 = True
for h, p in B3.items():
    q = spell_inverse(p)
    assert frame(ev(p)) == frame(h) and frame(ev(q)) == frame(inv(h))
    for r in (1, 3, 5):
        img = tuple(ev(p + 'xyz'[a] * r + q) for a in range(3))
        n = r + len(p) + len(q)
        ok3 = (ok3 and n % 2 == 1 and all(g[2] == n for g in img) and clauses_hold(img)
               and reduction(img) == target(h, r))
tors = [h for h in B3 if frame_order(h) and 6 % frame_order(h) == 0]
okc = True
for w in tors:
    u = ev(B3[w])
    okc = okc and frame(u) == frame(w) and frame(gpow(u, 6)) == frame(ONE) and clauses_hold((u, u, u))
evens = [w for w in tors if len(B3[w]) % 2 == 0]
xx, x6 = ev('xx'), ev('xxxxxx')
okc = okc and clauses_hold((xx, xx, xx)) and frame(gpow(xx, 6)) == frame(ONE) and frame(x6) == frame(ONE)
check('L3 modulo L, for the %d h of the ball of radius 3 and r = 1, 3, 5, a -> p a^r q is a level of odd load length '
      'reducing to inn_h psi_r; the %d constants w (w^6 = 1) there come from constant levels of load length '
      'lambda(w), %d of them even (xx, xxxxxx among them)' % (len(B3), len(tors), len(evens)),
      ok3 and okc and len(evens) > 0)

# ---------------------------------------------------------------- L4: the merge
MU = [g0(ev(t)) for t in ('xxz', 'yyx', 'zzy')]
fail_all = all(mul(MU[b], gpow(MU[a], 3)) != mul(gpow(MU[a], 3), MU[tau(a, b)]) for a in range(3) for b in range(3)
               if a != b)
check('L4 at the merge all six clauses fail modulo L, and xxz has infinite order modulo L',
      fail_all and frame_order(ev('xxz')) == 0)

# ---------------------------------------------------------------- L5: the count, read off the least length of a string
def least_length(w, s):
    """l(w) + 3 rho"""
    n, p = 0, ID
    for a, e in w:
        for _ in range(e):
            n, p = n + 1, tuple(LET[a][1][p[i]] for i in range(3))
    q = tuple(s[p.index(i)] for i in range(3))
    return n + 3 * {3: 0, 1: 1, 0: 2}[sum(q[i] == i for i in range(3))]


first = {}
for n in range(1, 9):
    for g in classes(n):
        first.setdefault((g[0], g[1]), n)
ok5 = all(least_length(w, s) == n for (w, s), n in first.items() if w or s != ID)


def reduced(k):
    """the reduced words of k syllables in the three groups of order three"""
    if not k:
        yield ()
        return
    for u in reduced(k - 1):
        for a in range(3):
            if not u or u[-1][0] != a:
                yield u + ((a, 1),)
                yield u + ((a, 2),)


def permutation(u):
    p = ID
    for a, e in u:
        for _ in range(e):
            p = tuple(LET[a][1][p[i]] for i in range(3))
    return p


def from_on(u, r):
    """the table: the least m = r modulo six from which the three loads of inn_h s_m are strings"""
    k, a, b = len(u), permutation(u), permutation(inv((u, ID, 0))[0])
    if k % 2:
        return 3 * k + {1: 4, 3: 6, 5: 8}[r]
    if r == 1:
        return 3 * k + (1 if tuple(b[a[i]] for i in range(3)) == ID else 7)
    return 3 * k + r


found = {1: [], 3: [], 5: []}
for k in range(7):
    for u in reduced(k):
        for r in found:
            m = max(least_length(*mul((u, ID, 0), gpow(LET[a], r), inv((u, ID, 0)))[:2]) for a in range(3))
            ok5 = ok5 and m == from_on(u, r)
            found[r].append(m)
counts = {m: 6 * sum(q <= m for q in found[m % 6]) for m in range(1, 20, 2)}
ok5 = ok5 and all(counts[m] == 6 * (16 ** (m // 6) + (-8) ** (m // 6) - 1 if m % 6 == 1 else 2 * 16 ** (m // 6) - 1) for m in counts)
check('L5 the least length of a string, the table of the article, and the counts of the levels to load length 19', ok5
      and all(counts[m] == EXPECT[m] for m in (1, 3, 5, 7, 9)), '%d elements, %s' % (len(first), list(counts.values())))

print('ALL', all(RESULTS))
sys.exit(0 if all(RESULTS) else 1)
