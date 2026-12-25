"""The cube law read on strings, at the frame of the letters (python3 -I cube.py
[--full]; standard library only).

Strings over the letters x, y, z; tau_a keeps a and exchanges the two others, and c = tau_a(b). The relations are
generated on the strings of one count by their clauses, applied at every place:
  P1   the cube clauses       b aaa = aaa c;
  SQ   the square             xxxxxx = yyyyyy = zzzzzz;
  T1   the twin clauses       a bbb = ccc a;
  E    the cube with the cube aaa bbb = ccc aaa;
  FAM  the twelve ties        bb A b A = A cc A c and A b A bb = c A cc A, A = aaa.
Q6 is P1 with SQ, Tw is T1 with SQ, and X their meet (equal in both). The model of Q6 is (Z3*Z3*Z3) x| S3 with the
count, a -> (s_a^-1, tau_a); a separation read in it is a separation in Q6, since it holds every relation of Q6.
Checks, exact to the counts named:
 L1 Q6 has 3, 9, 27, 75, 207, 567, 1551, 4239, 11583 classes at counts 1 to 9; the model holds P1 and SQ and takes
    one value on each class and different values on different classes; the fold fails at the letters: b a and
    a tau_a(b) are apart at each a, b, and the twin's a b and tau_a(b) a are apart in Tw;
 L2 P1 alone: x^6, y^6, z^6 are three classes, each central at count 7;
 L3 on the strings of odd count, with the act's congruence (two letters at a time, at either end or one at each), P1
    applied in front of a word only (a letter at least behind it, as the law states the clause) with the read-back of
    a doubled letter behind (D') alone, or in front and behind (D and D'), has the partition of Q6 at every odd count
    to 9, closed in a window of 11; with (D) alone it keeps the last letter, and has 3, 27, 225, 1701, 12717 classes,
    each inside a class of Q6 (xyxxx and xxxxz apart, tied in Q6), and ties xyxxx xx and xxxxz xx, so (D') does not
    hold in it;
 L4 the merge x -> xxz, y -> yyx, z -> zzy carries each move of the dual braid monoid to three cube-clause steps, and
    to no fewer;
 L5 the merge read in the model: its images (s_x s_z^-1, tau_z), (s_y s_x^-1, tau_x), (s_z s_y^-1, tau_y), the three
    sides of the moves with one image; the classes of the dual braid monoid at counts 1 to 8, 2^(n+1) - 1 of them, go
    to distinct values; U = (Delta delta)^2 and U^-1 V, V = (Delta delta^-1)^2, go to W1, W2, and the
    reduced words of 0 to 6 letters in W1, W2 and their inverses are distinct elements; at each chain c of 1 to 8
    letters (no factor a rho(a), rho the cycle x -> z -> y -> x), mu(c) has no run of three and its letters at the
    places 1, 4, 7, ... are c; and the
    classes of Q6 at counts 1 to 9 are f(n) + 3 (f(n-3) + ...) and ((1+r3)^(n+1) + (1-r3)^(n+1))/2 - 1;
 S1 the scale maps s_m (a -> a^m): at m = 5, 7, 11, 13 distinct classes of count 1 to 7 have distinct images in the
    model; at m = 3 the 9 classes of count 2 and the 27 of count 3 each go to 3 classes of Q6, and at m = 9 to 3 values
    of the model; at m = 2 a tie of count 4 has images apart in the model;
 S2 the frames of three words of count 5 at which P1 and SQ hold, read in the model: 213, of which 207 constant and
    the six a -> pi(a)^5; with --full, at count 7: 1593, of which 1551 constant, six a -> pi(a) P, and 36 others,
    each a -> pi(a) P conjugated by a power of a letter, (x^7, x^5yx, x^5zx) among them;
 S3 the family Q_2k (a^k b = c a^k, a^2k shared) at k = 3, 5, 7: the model (Z_k*Z_k*Z_k) x| S3 holds it and separates
    its classes to count 7; it cancels at both ends to count 7; an even m < 4k not divisible by 2k breaks a clause in the
    model; every odd m < 2k prime to 2k is one to one on the classes of count 1 to 4 in the model; at an odd m with
    d = gcd(m, k) > 1 the two classes x^(k/d) y and z x^(k/d) are apart and their images are tied;
 M1 chi (each letter read through the turn of the letters before it) is an involution on the strings of each count to
    9 and carries the partition of Q6 onto that of Tw; xxxy = zxxx in Q6 and not in Tw;
 M2 X has 3, 9, 27, 81, 243, 723, 2151, 6399, 18999 classes at counts 1 to 9; E, SQ and FAM hold in Q6 and in Tw; E,
    SQ and FAM generate 19035 classes at count 9, each inside a class of X; each tie of FAM is three P1 steps and six T1
    steps, and none fewer; E is three P1 steps and three T1 steps;
 M3 in K x| S3, K the free product of nine groups of order three on t_ij with S3 moving the rows, a -> (t_aa^-1, tau_a)
    holds E, SQ and P = 1; the twelve ties are the relators t_bb t_cb^-1 t_cc t_bc^-1 and t_cb^-1 t_ab t_ac^-1 t_cc,
    and moved over the rows they are exactly (F1) and (F2), 18 relators up to rotation and inversion;
 M4 (--full) over the gluing G = P1 meet T1, the square without cancellation: G with SQ has 496779 classes at count
    12, X has 496755;
 M5 G with the read-back of a doubled letter at either end (no square, no cancellation of a single letter), closed
    under the congruence in a window of 11, has the partition of X at counts 1 to 9 and ties the square.
The shell of four, its six loads a = 12, b = 23, c = 34, d = 14, e = 13, f = 24 (the transpositions of
S4 on four points), its TriStars abe, afd, ecd, bcf and its far pairs ac, bd, ef: the gluing of the tetrahedral
layout, its clauses tie premises, unlike the layout of the article, which is incidence data. GLUED: the cube clauses of each
TriStar at its own loads, m lll = lll n (l a load, m another of its TriStar, n the third); S4: the cube clause at all 30
ordered pairs of loads, m lll = lll l(m)l, the six far clauses m lll = lll m among them; with the square at the six loads.
 H1 in GLUED, with no square and no read-back, k^3 m l^3 = k^3 l^3 m for each far pair in either order and each of the
    four loads k that cross it, at (a, c, b) by nine clause steps and no fewer, and m l^3 g and l^3 m g apart at a
    seventh letter g that no clause names;
 H2 S4 with the square has 6, 36, 216, 1266, 7416, 43422 classes at counts 1 to 6, GLUED with the square 6, 36, 216,
    1272, 7488, 44067; S4 with the square cancels at both ends to count 6, and the model (Z3 * ... * Z3) x| S4 (six
    factors permuted by their labels) with the count holds it and parts its classes to count 6;
 H3 on the tuples of k transpositions of S4, k = 2, 3, 4, the moves (t, s) -> (tst, t) at two neighbours (three clause
    steps on cubes) and (t, t) -> (r, r) (the square) leave one orbit for each product.
 H4 in the model of H2, the join on the words of three loads: at the four TriStars the loads read as the letters of Q6
    (the same partition at lengths 1, 3, 5, 7), so their words hold the join; at each of the 16 other triples it fails
    on their words, at the 12 with a far pair (l, m) by [m^3 l m^3] = [l^3 l l^3] and at the 4 loads of one host at
    length 7 (fffaaab, aaabbbb, aaa, aaa at the loads a, b, f of the host 2, carried to the others).
Exit 1 on a FAIL; the last line is ALL True or ALL False."""
import itertools
import sys
from collections import deque
from math import gcd

FULL = '--full' in sys.argv[1:]
L = 'xyz'


def tau(a, b):
    return b if a == b else ({'x', 'y', 'z'} - {a, b}).pop()


def strings(n):
    return [''.join(t) for t in itertools.product(L, repeat=n)]


class UF:
    def __init__(self, items):
        self.ix = {s: i for i, s in enumerate(items)}
        self.items = items
        self.p = list(range(len(items)))

    def find(self, i):
        p = self.p
        while p[i] != i:
            p[i] = p[p[i]]
            i = p[i]
        return i

    def union(self, a, b):
        ra, rb = self.find(self.ix[a]), self.find(self.ix[b])
        if ra == rb:
            return False
        self.p[max(ra, rb)] = min(ra, rb)
        return True

    def root(self, s):
        return self.find(self.ix[s])

    def classes(self):
        return len({self.find(i) for i in range(len(self.items))})


def rules(*sets):
    out = {}
    for rs in sets:
        for lhs, rhs in rs:
            out.setdefault(lhs, []).append(rhs)
    return out


def closure(n, rel, behind=0):
    """the relation generated at count n by the substitutions of rel at every place with at least `behind` letters
    after it (behind=1: a clause stated in front of a word, so with a word behind it)"""
    items = strings(n)
    uf = UF(items)
    lens = sorted({len(k) for k in rel})
    for s in items:
        for ln in lens:
            for i in range(n - ln + 1 - behind):
                for r in rel.get(s[i:i + ln], ()):
                    uf.union(s, s[:i] + r + s[i + ln:])
    return uf


P1 = [(b + a * 3, a * 3 + tau(a, b)) for a in L for b in L if b != a]
SQ = [('x' * 6, 'y' * 6), ('y' * 6, 'z' * 6)]
T1 = [(a + b * 3, tau(a, b) * 3 + a) for a in L for b in L if b != a]
E = [(a * 3 + b * 3, tau(a, b) * 3 + a * 3) for a in L for b in L if b != a]
FAM = []
for a in L:
    A = a * 3
    for b in L:
        if b != a:
            c = tau(a, b)
            FAM.append((b + b + A + b + A, A + c + c + A + c))
            FAM.append((A + b + A + b + b, c + A + c + c + A))

ok = True


def check(name, cond, info=''):
    global ok
    ok &= bool(cond)
    print('%s %s%s' % ('PASS' if cond else 'FAIL', name, (': ' + str(info)) if info else ''))


# ---- the model (Z_k * Z_k * Z_k) x| S3: (reduced word of (letter, exponent), permutation as a tuple)
IDX = {a: i for i, a in enumerate(L)}
TAU = {a: tuple(IDX[tau(a, b)] for b in L) for a in L}
ID3 = (0, 1, 2)


def fmul(u, v, k):
    u = list(u)
    v = list(v)
    while u and v and u[-1][0] == v[0][0]:
        e = (u[-1][1] + v[0][1]) % k
        g = u[-1][0]
        u.pop()
        v.pop(0)
        if e:
            u.append((g, e))
            break
    return tuple(u + v)


def act(p, h):
    return tuple((p[g], e) for g, e in h)


def gmul(x, y, k):
    return (fmul(x[0], act(x[1], y[0]), k), tuple(x[1][i] for i in y[1]))


def ginv(x, k):
    pinv = tuple(sorted(range(3), key=lambda i: x[1][i]))
    h = tuple((g, (-e) % k) for g, e in reversed(x[0]))
    return (act(pinv, h), pinv)


def gen(a, k):
    return (((IDX[a], k - 1),), TAU[a])


def ev(s, k=3, letters=None):
    x = ((), ID3)
    for a in s:
        x = gmul(x, letters[a] if letters else gen(a, k), k)
    return x


def gpow(x, m, k):
    r = ((), ID3)
    for _ in range(m):
        r = gmul(r, x, k)
    return r


def partition_by(uf):
    return {s: uf.root(s) for s in uf.items}


# ---- L1: Q6 and its model
Q6REL = rules(P1, SQ)
Q6 = {n: closure(n, Q6REL) for n in range(1, 10)}
counts = [Q6[n].classes() for n in range(1, 10)]
check('L1 the classes of Q6 at counts 1 to 9', counts == [3, 9, 27, 75, 207, 567, 1551, 4239, 11583], counts)
holds = all(ev(lhs) == ev(rhs) for lhs, rhs in P1 + SQ)
sep = True
for n in range(1, 10):
    val = {}
    for s in Q6[n].items:
        val.setdefault(Q6[n].root(s), set()).add(ev(s))
    vals = [next(iter(v)) for v in val.values()]
    sep &= all(len(v) == 1 for v in val.values()) and len(set(vals)) == len(vals)
check('L1 the model holds P1 and SQ, one value on each class of Q6, different values on different classes',
      holds and sep)

# ---- L2: P1 alone
P1REL = rules(P1)
p6, p7 = closure(6, P1REL), closure(7, P1REL)
three = len({p6.root(a * 6) for a in L}) == 3
central = all(p7.root(a * 6 + b) == p7.root(b + a * 6) for a in L for b in L)
check('L2 P1 alone: x^6, y^6, z^6 three classes, each central at count 7', three and central, p6.classes())

# ---- L3: odd strings, P1 with the read-back of a doubled letter, in a window
W = 11
ODD = list(range(1, W + 1, 2))


def readback(front, back):
    ufs = {n: closure(n, P1REL, behind=1) for n in ODD}

    def rep(n, s):
        uf = ufs[n]
        return uf.items[uf.root(s)]
    changed = True
    while changed:
        changed = False
        for n in ODD[:-1]:
            up = ufs[n + 2]
            for s in up.items:
                for t in (s[:2] + rep(n, s[2:]), s[0] + rep(n, s[1:-1]) + s[-1], rep(n, s[:-2]) + s[-2:]):
                    changed |= up.union(s, t)
        for m in ODD[1:]:
            uf = ufs[m]
            seen = {}
            for s in uf.items:
                r = uf.root(s)
                if front and s[0] == s[1]:
                    key = ('f', s[0], r)
                    if key in seen:
                        changed |= ufs[m - 2].union(seen[key], s[2:])
                    else:
                        seen[key] = s[2:]
                if back and s[-1] == s[-2]:
                    key = ('b', s[-1], r)
                    if key in seen:
                        changed |= ufs[m - 2].union(seen[key], s[:-2])
                    else:
                        seen[key] = s[:-2]
    return ufs


def same_partition(a, b, items):
    pairs = {(a.root(s), b.root(s)) for s in items}
    return len(pairs) == a.classes() == b.classes()


def inside(a, b, items):
    """every class of a lies inside a class of b"""
    return len({(a.root(s), b.root(s)) for s in items}) == a.classes()


for name, f, b in (("D' alone", False, True), ('D and D\'', True, True)):
    ufs = readback(f, b)
    eq = all(same_partition(ufs[n], Q6[n], Q6[n].items) for n in ODD if n <= 9)
    check('L3 P1 in front of a word with %s has the partition of Q6 at odd counts to 9 (window %d)' % (name, W), eq,
          [ufs[n].classes() for n in ODD if n <= 9])
ufs = readback(True, False)
dc = [ufs[n].classes() for n in ODD if n <= 9]
keeps = all(ufs[n].root(s) != ufs[n].root(t) or s[-1] == t[-1]
            for n in ODD if n <= 9 for s in ufs[n].items for t in (ufs[n].items[ufs[n].root(s)],))
fin = all(inside(ufs[n], Q6[n], Q6[n].items) for n in ODD if n <= 9)
wit = ufs[5].root('xyxxx') != ufs[5].root('xxxxz') and Q6[5].root('xyxxx') == Q6[5].root('xxxxz') and \
    ufs[7].root('xyxxxxx') == ufs[7].root('xxxxzxx')
check('L3 P1 in front of a word with D alone keeps the last letter: 3, 27, 225, 1701, 12717 classes at odd counts '
      'to 9, each inside a class of Q6; xyxxx and xxxxz apart, tied in Q6; xyxxx xx and xxxxz xx tied, so D\' fails',
      dc == [3, 27, 225, 1701, 12717] and keeps and fin and wit, dc)


# ---- L4: the merge
def steps(src, dst, rel, limit=12):
    """the least number of substitution steps of rel from src to dst (breadth first, one count)"""
    lens = sorted({len(k) for k in rel})
    seen = {src: 0}
    q = deque([src])
    while q:
        s = q.popleft()
        if s == dst:
            return seen[s]
        if seen[s] >= limit:
            continue
        for ln in lens:
            for i in range(len(s) - ln + 1):
                for r in rel.get(s[i:i + ln], ()):
                    t = s[:i] + r + s[i + ln:]
                    if t not in seen:
                        seen[t] = seen[s] + 1
                        q.append(t)
    return None


PHI = {'x': 'xxz', 'y': 'yyx', 'z': 'zzy'}
phi = lambda s: ''.join(PHI[a] for a in s)   # noqa: E731
P1SYM = rules(P1, [(r, lhs) for lhs, r in P1])
moves = [('yx', 'xz'), ('xz', 'zy'), ('zy', 'yx')]
check('L4 each move of the dual braid monoid, carried by the merge, is three cube-clause steps',
      all(steps(phi(u), phi(v), P1SYM) == 3 for u, v in moves) and phi('yx') == 'yyxxxz')

# ---- L5: the merge is one to one; the classes of Q6 in closed form
theta = lambda s: ev(phi(s))   # noqa: E731
SX, SY, SZ = (0, 1), (1, 1), (2, 1)
INV = lambda g: (g[0], 3 - g[1])   # noqa: E731
want = {'x': ((SX, INV(SZ)), TAU['z']), 'y': ((SY, INV(SX)), TAU['x']), 'z': ((SZ, INV(SY)), TAU['y'])}
r = theta('yx')[1]
rel_m = (theta('yx') == theta('xz') == theta('zy') and theta('yx')[0] == () and r != ID3
         and tuple(r[r[r[i]]] for i in range(3)) == ID3)
check('L5 the images of the merge in the model are s_a s_b^-1 with a twist, and the three sides of the moves of the '
      'dual braid monoid have one image, (1, r) with r of order three',
      all(theta(a) == want[a] for a in L) and rel_m)
MREL = rules(moves)
inj, mcounts = True, []
for n in range(1, 9):
    uf = closure(n, MREL)
    mcounts.append(uf.classes())
    val = {}
    for s in uf.items:
        val.setdefault(uf.root(s), set()).add(theta(s))
    vals = [next(iter(v)) for v in val.values()]
    inj &= all(len(v) == 1 for v in val.values()) and len(set(vals)) == len(vals)
check('L5 the classes of the dual braid monoid at counts 1 to 8 go to distinct values of the model (the merge is one '
      'to one there)', inj and mcounts == [2 ** (n + 1) - 1 for n in range(1, 9)], mcounts)
W1 = ((SX, INV(SZ), SX, INV(SY)), ID3)
W2 = ((SY, INV(SX), SY, INV(SZ)), ID3)
dl = theta('yx')                                   # delta = YX, Delta = X delta, in B3 = <Delta, delta | Delta^2 = delta^3>
DL = gmul(theta('x'), dl, 3)
dli = ginv(dl, 3)
U = gpow(gmul(DL, dl, 3), 2, 3)
V = gpow(gmul(DL, dli, 3), 2, 3)
check('L5 Delta^2 and delta^3 go to 1 in the model, and U = (Delta delta)^2, U^-1 V, V = (Delta delta^-1)^2, go to W1, '
      'W2', gpow(DL, 2, 3) == gpow(dl, 3, 3) == ((), ID3) and U == W1 and gmul(ginv(U, 3), V, 3) == W2)
gens = [W1, ginv(W1, 3), W2, ginv(W2, 3)]
level = [((i,), gens[i]) for i in range(4)]
seen = {((), ID3)}
nwords = 0
for ln in range(1, 7):
    seen |= {g for w, g in level}
    nwords += len(level)
    level = [(w + (j,), gmul(g, gens[j], 3)) for w, g in level for j in range(4) if j != (w[-1] ^ 1)]
check('L5 the reduced words of 0 to 6 letters in W1 = s_x s_z^-1 s_x s_y^-1, W2 = s_y s_x^-1 s_y s_z^-1 and their '
      'inverses are distinct elements of Z3*Z3*Z3, so no relation of 12 letters or fewer holds between W1 and W2',
      len(seen) == nwords + 1 == 1457, len(seen))
chains = [c for n in range(1, 9) for c in strings(n) if not any(a + PHI[a][2] in c for a in L)]
check('L5 the 765 chains c of 1 to 8 letters (no factor a rho(a)): mu(c) has no run of three (its letters at the '
      'places 1, 4, 7, ... are c, by the form of mu)',
      len(chains) == 765 and all(not any(a * 3 in phi(c) for a in L) for c in chains), len(chains))
f = [sum(1 for s in strings(n) if not any(a * 3 in s for a in L)) for n in range(10)]
nf = [f[n] + 3 * sum(f[n - 3 * k] for k in range(1, n // 3 + 1)) for n in range(1, 10)]
b = [1, 1]
for m in range(2, 11):
    b.append(2 * b[-1] + 2 * b[-2])
check('L5 the classes of Q6 at counts 1 to 9 are f(n) + 3 (f(n-3) + f(n-6) + ...), f the strings with no run of '
      'three, and ((1+r3)^(n+1) + (1-r3)^(n+1))/2 - 1', nf == counts and [b[n + 1] - 1 for n in range(1, 10)] == counts,
      f[:5])

# ---- S1: the scale maps
units = True
for m in (5, 7, 11, 13):
    LM = {a: gpow(gen(a, 3), m, 3) for a in L}
    for n in range(1, 8):
        reps = {Q6[n].root(s): s for s in Q6[n].items}
        imgs = {ev(s, 3, LM) for s in reps.values()}
        units &= len(imgs) == len(reps)
check('S1 s_m at m = 5, 7, 11, 13: distinct classes of count 1 to 7 have distinct images in the model', units)
fold = []
for n in (2, 3):
    reps = {Q6[n].root(s): s for s in Q6[n].items}
    fold.append((len(reps), len({Q6[3 * n].root(''.join(a * 3 for a in s)) for s in reps.values()})))
check('S1 s_3 folds: the 9 classes of count 2 and the 27 of count 3 each go to 3 classes', fold == [(9, 3), (27, 3)],
      fold)
L9 = {a: gpow(gen(a, 3), 9, 3) for a in L}
fold9 = [len({ev(s, 3, L9) for s in {Q6[n].root(s): s for s in Q6[n].items}.values()}) for n in (2, 3)]
check('S1 s_9 folds too: the 9 classes of count 2 and the 27 of count 3 each go to 3 values in the model',
      fold9 == [3, 3], fold9)
u, v = 'yxxx', 'xxxz'
d2 = lambda s: ''.join(a * 2 for a in s)   # noqa: E731
check('S1 s_2 parts the tie yxxx = xxxz: its images are apart in the model',
      Q6[4].root(u) == Q6[4].root(v) and ev(d2(u)) != ev(d2(v)))


# ---- S2: the level frames
def census(n):
    val = {}
    for s in Q6[n].items:
        val.setdefault(ev(s), s)
    vals = list(val)
    vset = set(vals)
    frames = []
    for vx in vals:
        cx = gpow(vx, 3, 3)
        cxi = ginv(cx, 3)
        for vy in vals:
            vz = gmul(gmul(cxi, vy, 3), cx, 3)
            if vz not in vset:
                continue
            u = {'x': vx, 'y': vy, 'z': vz}
            cube = {a: gpow(u[a], 3, 3) for a in L}
            good = all(gmul(u[b], cube[a], 3) == gmul(cube[a], u[tau(a, b)], 3) for a in L for b in L if b != a)
            six = {gmul(cube[a], cube[a], 3) for a in L}
            if good and len(six) == 1:
                frames.append((vx, vy, vz))
    return frames, len(vals)


def perms():
    for p in itertools.permutations(L):
        yield dict(zip(L, p))


f5, n5 = census(5)
const5 = sum(1 for a, b, c in f5 if a == b == c)
pow5 = {tuple(ev(pi[a] * 5) for a in L) for pi in perms()}
check('S2 the frames of count 5: 213, 207 constant and the six a -> pi(a)^5',
      len(f5) == 213 and const5 == 207 == n5 and pow5 <= set(f5) and len(pow5) == 6, (len(f5), const5))
if FULL:
    f7, n7 = census(7)
    const7 = sum(1 for a, b, c in f7 if a == b == c)
    powp = {tuple(ev(pi[a] + 'x' * 6) for a in L) for pi in perms()}
    others = set(f7) - powp - {f for f in f7 if f[0] == f[1] == f[2]}
    conj = set()
    for c in L:
        for j in range(1, 6):
            g = ev(c * j)
            gi = ginv(g, 3)
            for f in powp:
                conj.add(tuple(gmul(gmul(gi, v, 3), g, 3) for v in f))
    example = (ev('x' * 7), ev('xxxxxyx'), ev('xxxxxzx')) in others
    check('S2 (--full) the frames of count 7: 1593, 1551 constant, the six a -> pi(a) P, and 36 others, each a -> pi(a) P '
          'conjugated by a power of a letter, (x^7, x^5yx, x^5zx) among them',
          len(f7) == 1593 and const7 == 1551 == n7 and powp <= set(f7) and len(powp) == 6 and len(others) == 36 and
          others <= conj and example, (len(f7), const7, len(others)))

# ---- S3: the family Q_2k
for k in (3, 5, 7):
    rel = rules([(b + a * k, a * k + tau(a, b)) for a in L for b in L if b != a],
                [('x' * 2 * k, 'y' * 2 * k), ('y' * 2 * k, 'z' * 2 * k)])
    Qk = {n: closure(n, rel) for n in range(1, 8)}
    holds = all(ev(lhs, k) == ev(r, k) for lhs, rs in rel.items() for r in rs)
    sep = True
    for n in range(1, 8):
        val = {}
        for s in Qk[n].items:
            val.setdefault(Qk[n].root(s), set()).add(ev(s, k))
        vals = [next(iter(v)) for v in val.values()]
        sep &= all(len(v) == 1 for v in val.values()) and len(set(vals)) == len(vals)
    canc = True
    for n in range(1, 7):
        for a in L:
            for side in (0, 1):
                img = {}
                for s in Qk[n].items:
                    t = a + s if side == 0 else s + a
                    img.setdefault(Qk[n + 1].root(t), set()).add(Qk[n].root(s))
                canc &= all(len(v) == 1 for v in img.values())
    breaks = True
    for m in range(2, 4 * k, 2):
        if m % (2 * k):
            LM = {a: gpow(gen(a, k), m, k) for a in L}
            img = lambda w: ev(w, k, LM)   # noqa: E731
            breaks &= any(img(b + a * k) != img(a * k + tau(a, b)) for a in L for b in L if b != a)
    copies = True
    folds = True
    for m in range(1, 2 * k, 2):
        LM = {a: gpow(gen(a, k), m, k) for a in L}
        if gcd(m, 2 * k) == 1:
            for n in range(1, 5):
                reps = {Qk[n].root(s): s for s in Qk[n].items}
                copies &= len({ev(s, k, LM) for s in reps.values()}) == len(reps)
        else:
            d = gcd(m, k)
            src1, src2 = 'x' * (k // d) + 'y', 'z' + 'x' * (k // d)
            n = k // d + 1
            apart = Qk[n].root(src1) != Qk[n].root(src2) if n <= 7 else ev(src1, k) != ev(src2, k)
            i1 = ''.join(a * m for a in src1)
            i2 = ''.join(a * m for a in src2)
            folds &= apart and steps(i1, i2, rules(*[[(lhs, r) for lhs, rs in rel.items() for r in rs]],
                                                     [(r, lhs) for lhs, rs in rel.items() for r in rs]),
                                     limit=m) is not None
    check('S3 Q_%d: the model holds it and separates its classes to count 7; it cancels at both ends to count 7'
          % (2 * k), holds and sep and canc, [Qk[n].classes() for n in range(1, 8)])
    check('S3 Q_%d: even m < %d not divisible by %d break a clause; the odd units are one to one at counts 1 to 4;'
          ' the odd non-units tie x^(k/d) y and z x^(k/d), which are apart' % (2 * k, 4 * k, 2 * k),
          breaks and copies and folds)


# ---- M1: the exchange chi
def phi_perm(s):
    p = ID3
    for a in s:
        p = tuple(p[i] for i in TAU[a])
    return p


def chi(s):
    out = []
    p = ID3
    for a in s:
        out.append(L[p[IDX[a]]])
        p = tuple(p[i] for i in TAU[a])
    return ''.join(out)


TWREL = rules(T1, SQ)
TW = {n: closure(n, TWREL) for n in range(1, 10)}
check('L1 the fold fails at the letters: b a and a tau_a(b) are apart in Q6 at each a, b, and the twin\'s a b and '
      'tau_a(b) a apart in Tw', all(Q6[2].root(b + a) != Q6[2].root(a + tau(a, b))
                                                    and TW[2].root(a + b) != TW[2].root(tau(a, b) + a)
                                                    for a in L for b in L if a != b))
inv = all(chi(chi(s)) == s for n in range(1, 10) for s in TW[n].items)
carry = True
for n in range(1, 10):
    q, t = Q6[n], TW[n]
    pairs = {(q.root(s), t.root(chi(s))) for s in q.items}
    carry &= len(pairs) == q.classes() == t.classes()
check('M1 chi is an involution and carries the partition of Q6 onto that of Tw, counts 1 to 9',
      inv and carry and chi('xy') == 'xz')
check('M1 xxxy = zxxx in Q6 and not in Tw', Q6[4].root('xxxy') == Q6[4].root('zxxx') and
      TW[4].root('xxxy') != TW[4].root('zxxx'))

# ---- M2: the meet X
xc = [len({(Q6[n].root(s), TW[n].root(s)) for s in Q6[n].items}) for n in range(1, 10)]
check('M2 the classes of X at counts 1 to 9', xc == [3, 9, 27, 81, 243, 723, 2151, 6399, 18999], xc)
inboth = all(Q6[len(lhs)].root(lhs) == Q6[len(lhs)].root(r) and TW[len(lhs)].root(lhs) == TW[len(lhs)].root(r)
             for lhs, r in E + SQ + FAM)
check('M2 E, SQ and FAM hold in Q6 and in Tw', inboth)
efam = closure(9, rules(E, SQ, FAM))
inside = len({(efam.root(s), Q6[9].root(s), TW[9].root(s)) for s in efam.items}) == efam.classes()
check('M2 E, SQ and FAM without cancellation: 19035 classes at count 9, each inside a class of X',
      efam.classes() == 19035 and inside, efam.classes())
T1SYM = rules(T1, [(r, lhs) for lhs, r in T1])
famsteps = {(steps(lhs, r, P1SYM), steps(lhs, r, T1SYM)) for lhs, r in FAM}
esteps = {(steps(lhs, r, P1SYM), steps(lhs, r, T1SYM)) for lhs, r in E}
check('M2 each tie of FAM is three P1 steps and six T1 steps; E is three of each', famsteps == {(3, 6)} and
      esteps == {(3, 3)}, (famsteps, esteps))

# ---- M3: the twelve ties in K x| S3
K9 = [(i, j) for i in range(3) for j in range(3)]
KG = {ij: n for n, ij in enumerate(K9)}


def kmul(u, v):
    return fmul(u, v, 3)


def kact(p, h):
    return tuple((KG[(p[K9[g][0]], K9[g][1])], e) for g, e in h)


def kgmul(x, y):
    return (kmul(x[0], kact(x[1], y[0])), tuple(x[1][i] for i in y[1]))


def kev(s):
    x = ((), ID3)
    for a in s:
        i = IDX[a]
        x = kgmul(x, (((KG[(i, i)], 2),), TAU[a]))
    return x


def kinv(h):
    return tuple((g, (-e) % 3) for g, e in reversed(h))


def t(i, j, e=1):
    return ((KG[(i, j)], e % 3),)


def word(*parts):
    r = ()
    for p in parts:
        r = kmul(r, p)
    return r


def norm(h):
    """a relator up to rotation and inversion: the least of its cyclic words and of its inverse's"""
    forms = []
    for w in (h, kinv(h)):
        for i in range(len(w)):
            forms.append(w[i:] + w[:i])
    return min(forms)


m3 = all(kev(lhs) == kev(r) for lhs, r in E + SQ) and kev('x' * 6) == ((), ID3)
formula = True
rels = set()
for a in L:
    for b in L:
        if b == a:
            continue
        c = tau(a, b)
        ia, ib, ic = IDX[a], IDX[b], IDX[c]
        for lhs, r, f in ((b + b + a * 3 + b + a * 3, a * 3 + c + c + a * 3 + c,
                           word(t(ib, ib), t(ic, ib, -1), t(ic, ic), t(ib, ic, -1))),
                          (a * 3 + b + a * 3 + b + b, c + a * 3 + c + c + a * 3,
                           word(t(ic, ib, -1), t(ia, ib), t(ia, ic, -1), t(ic, ic)))):
            x, y = kev(lhs), kev(r)
            rel = kmul(x[0], kinv(y[0]))
            formula &= x[1] == y[1] and norm(rel) == norm(f)
            for p in itertools.permutations(range(3)):
                rels.add(norm(kact(p, rel)))
F12 = set()
for i, k2 in itertools.permutations(range(3), 2):
    for b, c in itertools.permutations(range(3), 2):
        F12.add(norm(word(t(i, b), t(k2, b, -1), t(k2, c), t(i, c, -1))))
        F12.add(norm(word(t(k2, b, -1), t(i, b), t(i, c, -1), t(k2, c))))
check('M3 the model of E, SQ and P = 1; the twelve ties as relators; moved over the rows, exactly (F1) and (F2)',
      m3 and formula and rels == F12 and len(F12) == 18, len(rels))

# ---- M4 (--full): the gluing with the square, at count 12
if FULL:
    n = 12
    g1, g2 = closure(n, P1REL), closure(n, rules(T1))
    q6, tw = closure(n, Q6REL), closure(n, TWREL)
    glue = UF(g1.items)
    rep = {}
    for s in g1.items:
        key = (g1.root(s), g2.root(s))
        if key in rep:
            glue.union(rep[key], s)
        else:
            rep[key] = s
    for s in g1.items:
        for i in range(n - 5):
            for r in Q6REL.get(s[i:i + 6], ()):
                if len(r) == 6 and r == r[0] * 6:
                    glue.union(s, s[:i] + r + s[i + 6:])
    xn = len({(q6.root(s), tw.root(s)) for s in q6.items})
    check('M4 (--full) the gluing with the square: 496779 classes at count 12 against 496755 of X',
          glue.classes() == 496779 and xn == 496755, (glue.classes(), xn))

# ---- M5: the gluing with the read-back of a doubled letter, in a window
GW = 11
GT1 = rules(T1)
gl = {}
for n in range(1, GW + 1):
    g1, g2 = closure(n, P1REL), closure(n, GT1)
    uf = UF(g1.items)
    rep = {}
    for s in g1.items:
        key = (g1.root(s), g2.root(s))
        if key in rep:
            uf.union(rep[key], s)
        else:
            rep[key] = s
    gl[n] = uf
changed = True
while changed:
    changed = False
    for n in range(1, GW):
        lo, up = gl[n], gl[n + 1]
        for s in up.items:
            for t in (s[0] + lo.items[lo.root(s[1:])], lo.items[lo.root(s[:-1])] + s[-1]):
                changed |= up.union(s, t)
    for m in range(3, GW + 1):
        uf, seen = gl[m], {}
        for s in uf.items:
            r = uf.root(s)
            for key, rest in ((('f', s[0], r), s[2:]) if s[0] == s[1] else (None, None),
                              (('b', s[-1], r), s[:-2]) if s[-1] == s[-2] else (None, None)):
                if key is None:
                    continue
                if key in seen:
                    changed |= gl[m - 2].union(seen[key], rest)
                else:
                    seen[key] = rest
xeq = True
for n in range(1, 10):
    pairs = {(gl[n].root(s), Q6[n].root(s), TW[n].root(s)) for s in gl[n].items}
    xeq &= len(pairs) == gl[n].classes() == len({(Q6[n].root(s), TW[n].root(s)) for s in gl[n].items})
sq = gl[6].root('xxxxxx') == gl[6].root('yyyyyy') == gl[6].root('zzzzzz')
check('M5 the gluing G (P1 meet T1, no square) with the read-back of a doubled letter in front and behind has the '
      'partition of X at counts 1 to 9 (window %d), and ties the square' % GW, xeq and sq,
      [gl[n].classes() for n in range(1, 10)])

# ---- H1, H2: the shell of four
LOADS = {'a': (0, 1), 'b': (1, 2), 'c': (2, 3), 'd': (0, 3), 'e': (0, 2), 'f': (1, 3)}
NAME = {v: k for k, v in LOADS.items()}
SL = 'abcdef'


def conj(l, m):
    """l m l in S4, read on the pairs: the transposition l carries the pair m"""
    t = dict(zip(LOADS[l], reversed(LOADS[l])))
    return NAME[tuple(sorted(t.get(i, i) for i in LOADS[m]))]


FAR = [(l, m) for l in SL for m in SL if l != m and not set(LOADS[l]) & set(LOADS[m])]
GLUED = [(m + l * 3, l * 3 + conj(l, m)) for l in SL for m in SL if m != l and (l, m) not in FAR]
S4 = [(m + l * 3, l * 3 + conj(l, m)) for l in SL for m in SL if m != l]
SQ4 = [(l * 6, 'a' * 6) for l in SL if l != 'a']
GSYM = rules(GLUED, [(r, q) for q, r in GLUED])
far_ok = len(FAR) == 6 and all(conj(l, m) == m for l, m in FAR) and len(GLUED) == 24 and len(S4) == 30
bonds = True
for l, m in FAR:
    for k in SL:
        if k in (l, m):
            continue
        n = steps(k * 3 + m + l * 3, k * 3 + l * 3 + m, GSYM, limit=9)
        bonds &= n is not None and (n == 9 or (l, m, k) != ('a', 'c', 'b'))
nine = steps('bbb' + 'c' + 'aaa', 'bbb' + 'aaa' + 'c', GSYM, limit=9)
alone = steps('c' + 'aaa' + 'g', 'aaa' + 'c' + 'g', GSYM, limit=40) is None
check('H1 the bonds at the cube with no read-back, at every far pair, order and crossing load; nine steps at (a, c, b);'
      ' none at a seventh letter', far_ok and bonds and nine == 9 and alone, nine)


def closure_on(n, rel, letters):
    items = [''.join(t) for t in itertools.product(letters, repeat=n)]
    uf = UF(items)
    lens = sorted({len(q) for q in rel})
    for w in items:
        for ln in lens:
            for i in range(n - ln + 1):
                for r in rel.get(w[i:i + ln], ()):
                    uf.union(w, w[:i] + r + w[i + ln:])
    return uf


S4REL, GREL = rules(S4, SQ4), rules(GLUED, SQ4)
S4C = {n: closure_on(n, S4REL, SL) for n in range(1, 7)}
GC = [closure_on(n, GREL, SL).classes() for n in range(1, 7)]
sc = [S4C[n].classes() for n in range(1, 7)]
canc = True
for n in range(1, 6):
    for q in SL:
        for side in (0, 1):
            img = {}
            for w in S4C[n].items:
                t2 = q + w if side == 0 else w + q
                img.setdefault(S4C[n + 1].root(t2), set()).add(S4C[n].root(w))
            canc &= all(len(v) == 1 for v in img.values())
PERM = {l: tuple(LOADS[l][1] if i == LOADS[l][0] else LOADS[l][0] if i == LOADS[l][1] else i for i in range(4)) for l in SL}
LIDX = {l: i for i, l in enumerate(SL)}


def s4act(p, h):
    return tuple((LIDX[NAME[tuple(sorted(p[i] for i in LOADS[SL[g]]))]], e) for g, e in h)


def s4mul(x, y):
    return (fmul(x[0], s4act(x[1], y[0]), 3), tuple(x[1][i] for i in y[1]))


def s4ev(w):
    x = ((), (0, 1, 2, 3))
    for l in w:
        x = s4mul(x, (((LIDX[l], 2),), PERM[l]))
    return x


holds4 = all(s4ev(q) == s4ev(r) for q, r in S4 + SQ4)
sep4 = True
for n in range(1, 7):
    val = {}
    for w in S4C[n].items:
        val.setdefault(S4C[n].root(w), set()).add(s4ev(w))
    vals = [next(iter(v)) for v in val.values()]
    sep4 &= all(len(v) == 1 for v in val.values()) and len(set(vals)) == len(vals)
check('H2 the shell law at all 30 pairs with the square: its classes, the glued law\'s, its cancellation, its model',
      sc == [6, 36, 216, 1266, 7416, 43422] and GC == [6, 36, 216, 1272, 7488, 44067] and canc and holds4 and sep4,
      (sc, GC))

TR = list(SL)
orbit_ok = True
for k in (2, 3, 4):
    tuples = list(itertools.product(TR, repeat=k))
    uf = UF(tuples)
    for tp in tuples:
        for i in range(k - 1):
            t1, s1 = tp[i], tp[i + 1]
            uf.union(tp, tp[:i] + (conj(t1, s1), t1) + tp[i + 2:])
            if t1 == s1:
                for r in TR:
                    uf.union(tp, tp[:i] + (r, r) + tp[i + 2:])

    def prod(tp):
        p = (0, 1, 2, 3)
        for l in tp:
            p = tuple(p[i] for i in PERM[l])
        return p
    by = {}
    for tp in tuples:
        by.setdefault(prod(tp), set()).add(uf.root(tp))
    orbit_ok &= all(len(v) == 1 for v in by.values())
check('H3 the moves of Hurwitz and the square leave one orbit of k transpositions for each product, k = 2, 3, 4',
      orbit_ok)

# ---- H4: the join on the words of three loads, in the model of H2
TRISTARS = ['abe', 'adf', 'cde', 'bcf']


def s4word(w):
    return (len(w), s4ev(w))


def joinfails(u, v, x, y):
    """u, v, x, y words of odd length with [u x u] = [v y v] and [x x x] = [y y y] in the model and u, v apart"""
    odd = all(len(t) % 2 == 1 for t in (u, v, x, y))
    return (odd and s4word(u + x + u) == s4word(v + y + v) and s4word(x * 3) == s4word(y * 3)
            and s4word(u) != s4word(v))


def relabel(p, w):
    """the word w with each load carried by the permutation p of the four hosts"""
    return ''.join(NAME[tuple(sorted(p[i] for i in LOADS[l]))] for l in w)


q6part = {n: {} for n in (1, 3, 5, 7)}
for n in q6part:
    for t in itertools.product(L, repeat=n):
        q6part[n].setdefault(ev(t), set()).add(''.join(t))
tri_ok = True
for T in TRISTARS:
    m = dict(zip(L, T))
    tri_ok &= all(conj(m[a], m[b]) == m[tau(a, b)] for a in L for b in L if a != b)
    for n, cls in q6part.items():
        img = [{s4word(''.join(m[c] for c in w)) for w in ws} for ws in cls.values()]
        tri_ok &= all(len(i) == 1 for i in img) and len({next(iter(i)) for i in img}) == len(img)
STAR = ('fffaaab', 'aaabbbb', 'aaa', 'aaa')
others = [''.join(t) for t in itertools.combinations(SL, 3) if ''.join(t) not in TRISTARS]
fail_ok = len(others) == 16
nfar = nstar = 0
for T in others:
    far = [(l, m) for l, m in FAR if l in T and m in T]
    if far:
        l, mm = far[0]
        nfar += 1
        fail_ok &= joinfails(mm * 3, l * 3, l, l)
    else:
        hits = [p for p in itertools.permutations(range(4)) if set(relabel(p, 'abf')) == set(T)]
        nstar += 1
        fail_ok &= bool(hits) and joinfails(*(relabel(hits[0], t) for t in STAR))
check('H4 in the model of H2 the words of the loads of each TriStar read as the letters of Q6 (lengths 1, 3, 5, 7), so '
      'hold the join; at each of the 16 other triples of loads the join fails on its words: at the 12 with a far pair '
      '(l, m) by [m^3 l m^3] = [l^3 l l^3], at the 4 loads of a host at length 7',
      tri_ok and fail_ok and nfar == 12 and nstar == 4, (nfar, nstar))

print('ALL', ok)
sys.exit(0 if ok else 1)
