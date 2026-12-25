"""The apartness of lean/results/Apart.lean read in the group of Q6, and a model where a word passing x is no power of x
(python3 -I apart.py [--full]; standard library only).

The lines of Apart.lean: the seed x # y (Lean's T, F) and its duals of the pulls in front and behind, of the carry and
of the meet: u # v gives [a b u] # [a b v] and [u a b] # [v a b]; [a u c] # [a v c] gives u # v; a # b and a ~ c give
b # c. A pair is two classes of Q6 of one length. G is the group of Q6, (H x| S3) x Z with H = Z3 * Z3 * Z3 and the
letter a read as (s_a^-1, tau_a, 1), as in the article; G0 = G/<L> is the amalgam S3 *_Z2 Z6, where conjugacy is decided
on cyclically reduced forms (Magnus, Karrass and Solitar, Thm 4.6).

 A1 G: the cube clauses b a^3 = a^3 tau_a(b) and L = a^6 shared and central; 3, 27, 207, 1551 classes of Q6 at the
    lengths 1, 3, 5, 7. G0 as the amalgam: two words of one length have one value in G exactly when they have one image
    in the amalgam, at every length to 5.
 A2 The closure of the lines from x # y, every pair on the way of at most 9 letters: it reaches 3, 81, 1,092 and
    11,808 pairs at the lengths 1, 3, 5, 7. A lower bound for what the lines derive.
 A3 Every line sends the class of u v^-1 in G0 to a conjugate or its inverse, and the six ratios a b^-1 are
    conjugate to x y^-1, so the lines derive u # v only where u v^-1 is conjugate to x y^-1 (the metatheorem; checked
    here at every pair of at most 7 letters reached in A2). The pairs of one length with u v^-1 conjugate to x y^-1 in
    G0 are 3, 81 and 1,092 at the lengths 1, 3, 5, and with --full (run by hand) 11,808 at 7: the reach of A2, so A2 is
    exact there.
 A4 The pairs of the six closed theorems of Apart.lean (the five other ordered pairs of letters, and x z^4 # z^3 x z)
    are in the class; (xxx, yyy), which has a collapse form over the eleven rules (collapse.py C1, C2: of the 243
    pairs of three letters the heap separates, 240 collapse over them, the three others the relabellings of
    xyx ~ zyz), is not: x^3 y^-3 is elliptic, of order three in G0.
 A5 The model P = G *_<x> (<x> x <s>), s of length 0, its words the elements of odd length with the product of three:
    A = x s has length 1 and A x = x A, while y A^3 and A^3 z are apart; in G the positive words to 9 letters that
    commute with x are odd powers of x, where y A^3 ~ A^3 z holds. The join in P, read as two
    cancellations: the cube map is one to one on the values of odd length, the square map on those of even length,
    of the positive words over x, y, z, A to 7 and 6 letters. (That it holds at every length is a metatheorem, by the
    tree of the amalgam; not computed.)
 A6 The 24 words of three letters other than a cube, in the amalgam G0: their normal forms have 4 to 7 syllables, and
    each is conjugate to a cyclically reduced one of 4 or 6 syllables (12 of them as written), so each acts on the tree
    of the amalgam as a translation and has infinite order (Serre, Trees, I.6.4).
"""
import itertools
import sys

OK = True
FULL = '--full' in sys.argv[1:]


def report(name, ok):
    global OK
    OK = OK and bool(ok)
    print('%s %s' % (name, bool(ok)), flush=True)


# ---------------- S3, H = Z3*Z3*Z3, G = (H x| S3) x Z ----------------
ID3 = (0, 1, 2)


def pc(p, q):  # first q, then p
    return (p[q[0]], p[q[1]], p[q[2]])


def pinv(p):
    r = [0, 0, 0]
    for i, j in enumerate(p):
        r[j] = i
    return tuple(r)


def tau(a):  # the exchange of the two letters other than a
    o = [b for b in range(3) if b != a]
    r = list(ID3)
    r[o[0]], r[o[1]] = o[1], o[0]
    return tuple(r)


def hmul(a, b):
    a = list(a)
    i = 0
    while a and i < len(b) and a[-1][0] == b[i][0]:
        g, e = a.pop()
        e = (e + b[i][1]) % 3
        i += 1
        if e:
            a.append((g, e))
            break
    return tuple(a) + tuple(b[i:])


def hinv(a):
    return tuple((g, 3 - e) for g, e in reversed(a))


def hact(s, h):
    return tuple((s[g], e) for g, e in h)


GID = ((), ID3, 0)


def gmul(a, b):
    return (hmul(a[0], hact(a[1], b[0])), pc(a[1], b[1]), a[2] + b[2])


def ginv(a):
    si = pinv(a[1])
    return (hact(si, hinv(a[0])), si, -a[2])


LET = [(((a, 2),), tau(a), 1) for a in range(3)]   # x, y, z
LETI = [ginv(g) for g in LET]
LG = ((), ID3, 6)


def gword(w):
    r = GID
    for c in w:
        r = gmul(r, LET[c])
    return r


def gpow(g, k):
    r = GID
    for _ in range(k):
        r = gmul(r, g)
    return r


# ---------------- G0 as the amalgam S3 *_C Z6, C = <tau_x> = <t^3> ----------------
TX = tau(0)
REPS_A = (ID3, tau(1), tau(2))   # coset representatives of C in S3


def _decA(g):
    if g in REPS_A:
        return 0, g
    r = pc(TX, g)
    return 1, r


def a_lmul(kind, f, nf):   # a factor of S3 ('A') or of Z6 ('B') times a normal form (c, syllables)
    c, syl = nf
    if kind == 'A':
        g = pc(f, TX) if c else f
        if syl and syl[0][0] == 'A':
            g = pc(g, syl[0][1])
            syl = syl[1:]
        c2, r = _decA(g)
        if r != ID3:
            syl = (('A', r),) + syl
        return (c2, syl)
    g = (f + 3 * c) % 6
    if syl and syl[0][0] == 'B':
        g = (g + syl[0][1]) % 6
        syl = syl[1:]
    c2, j = divmod(g, 3)
    if j:
        syl = (('B', j),) + syl
    return (c2, syl)


A_ID = (0, ())


def a_factors(nf):
    c, syl = nf
    return [('B', 3 * c)] + list(syl)


def a_mul(n1, n2):
    r = n2
    for k, f in reversed(a_factors(n1)):
        r = a_lmul(k, f, r)
    return r


def a_inv(nf):
    r = A_ID
    for k, f in a_factors(nf):
        r = a_lmul(k, pinv(f) if k == 'A' else (-f) % 6, r)
    return r


def a_from(factors):
    r = A_ID
    for k, f in reversed(factors):
        r = a_lmul(k, f, r)
    return r


# x = t, y = tau_z t tau_z, z = tau_y t tau_y (the article, at k = 3)
A_LET = [a_from([('B', 1)]), a_from([('A', tau(2)), ('B', 1), ('A', tau(2))]),
         a_from([('A', tau(1)), ('B', 1), ('A', tau(1))])]


def aword(w):
    r = A_ID
    for c in reversed(w):
        r = a_mul(A_LET[c], r)
    return r


def a_cyc(nf):
    """Cyclically reduced by conjugation: (form, number of syllables); at most one syllable is elliptic."""
    while True:
        c, syl = nf
        k = len(syl)
        if k <= 1:
            return nf, k
        if syl[-1][0] != syl[0][0]:
            return nf, k
        last = a_from([syl[-1]])
        nf = a_mul(a_mul(last, nf), a_inv(last))


ELLIPTIC = 'elliptic'   # the key of every elliptic element, never a hyperbolic key


def a_key(nf):
    """A key of the conjugacy class of a hyperbolic element: the least of its cyclic permutations, each conjugated by
    the two elements of C (Thm 4.6: two cyclically reduced elements of length >= 2 are conjugate exactly when one is
    a cyclic permutation of the other conjugated by an element of C); the tag ELLIPTIC for an elliptic element."""
    cur, k = a_cyc(nf)
    if k < 2:
        return ELLIPTIC
    cands = []
    for _ in range(k):
        for cc in (A_ID, a_from([('B', 3)])):
            cands.append(a_mul(a_mul(cc, cur), a_inv(cc)))
        first = a_from([('B', 3 * cur[0]), cur[1][0]])
        cur = a_mul(a_mul(a_inv(first), cur), first)
    return min(cands, key=repr)


def ratio(u, v):
    return a_mul(aword(u), a_inv(aword(v)))


X, Y, Z = 0, 1, 2
TARGET = a_key(ratio((X,), (Y,)))


def classes(n):
    reps = {}
    for t in itertools.product(range(3), repeat=n):
        reps.setdefault(gword(t), t)
    return reps


# ---------------- A1 ----------------
def a1():
    rel = all(gmul(LET[b], gpow(LET[a], 3)) == gmul(gpow(LET[a], 3), LET[tau(a)[b]]) for a in range(3) for b in range(3))
    lap = all(gpow(LET[a], 6) == LG for a in range(3)) and all(gmul(LG, g) == gmul(g, LG) for g in LET)
    counts = {n: len(classes(n)) for n in (1, 3, 5, 7)}
    same = True
    for n in (1, 3, 5):
        for s, t in itertools.combinations(list(itertools.product(range(3), repeat=n)), 2):
            if (gword(s) == gword(t)) != (aword(s) == aword(t)):
                same = False
    report('A1 the clauses and L in G: %s; classes %s; G against the amalgam to length 5: %s'
           % (rel and lap, counts, same), rel and lap and counts == {1: 3, 3: 27, 5: 207, 7: 1551} and same)
    return counts


# ---------------- A2 ----------------
def closure(N):
    cls = {}
    for n in range(1, N + 1, 2):
        for t in itertools.product(range(3), repeat=n):
            cls.setdefault(gword(t), t)
    key = lambda u, v: (u, v) if repr(u) <= repr(v) else (v, u)
    start = key(LET[X], LET[Y])
    seen = {start}
    todo = [start]
    while todo:
        u, v = todo.pop()
        n = u[2]
        out = []
        if n + 2 <= N:
            for a in range(3):
                for b in range(3):
                    p = gmul(LET[a], LET[b])
                    out.append((gmul(p, u), gmul(p, v)))   # the dual of the pull in front
                    out.append((gmul(u, p), gmul(v, p)))   # the dual of the pull behind
        if n >= 3:
            for a in range(3):
                for c in range(3):
                    u2 = gmul(gmul(LETI[a], u), LETI[c])
                    v2 = gmul(gmul(LETI[a], v), LETI[c])
                    if u2 in cls and v2 in cls:
                        out.append((u2, v2))          # the dual of the carry
        for p in out:
            k = key(*p)
            if k not in seen:
                seen.add(k)
                todo.append(k)
    return seen, cls


def a2():
    seen, cls = closure(9)
    cnt = {}
    for u, v in seen:
        cnt[u[2]] = cnt.get(u[2], 0) + 1
    report('A2 the closure from x # y within 9 letters reaches %s pairs by length' % dict(sorted(cnt.items())),
           {n: cnt.get(n) for n in (1, 3, 5, 7)} == {1: 3, 3: 81, 5: 1092, 7: 11808})
    return seen, cls, cnt


# ---------------- A3 ----------------
def a3(seen, cls, cnt):
    ratios = all(a_key(ratio((a,), (b,))) == TARGET for a in range(3) for b in range(3) if a != b)
    word = {g: t for g, t in cls.items()}
    inv = all(a_key(ratio(word[u], word[v])) == TARGET for u, v in seen if u[2] <= 7)
    conj = {}
    lengths = (1, 3, 5, 7) if FULL else (1, 3, 5)
    for n in lengths:
        reps = list(classes(n).values())
        imgs = [aword(t) for t in reps]
        invs = [a_inv(a) for a in imgs]
        k = 0
        for i in range(len(reps)):
            for j in range(i + 1, len(reps)):
                if a_key(a_mul(imgs[i], invs[j])) == TARGET:
                    k += 1
        conj[n] = k
    report('A3 the six letter ratios conjugate to x y^-1: %s; every pair reached in that class: %s; pairs in the '
           'class by length %s, the reach of A2: %s' % (ratios, inv, conj, all(conj[n] == cnt.get(n) for n in conj)),
           ratios and inv and conj == {n: {1: 3, 3: 81, 5: 1092, 7: 11808}[n] for n in lengths}
           and all(conj[n] == cnt.get(n) for n in conj))


# ---------------- A4 ----------------
def a4(cnt):
    w = lambda s: tuple({'x': X, 'y': Y, 'z': Z}[c] for c in s)
    # Lean's T, F, B are x, y, z: apBF z # y, apTB x # z, apFT y # x, apFB y # z, apBT z # x, sample5 x z^4 # z^3 x z
    closed = [('z', 'y'), ('x', 'z'), ('y', 'x'), ('y', 'z'), ('z', 'x'), ('xzzzz', 'zzzxz')]
    inside = all(a_key(ratio(w(u), w(v))) == TARGET for u, v in closed)
    cube = a_cyc(ratio(w('xxx'), w('yyy')))[1] <= 1 and a_key(ratio(w('xxx'), w('yyy'))) == ELLIPTIC
    q = gmul(gpow(LET[X], 3), ginv(gpow(LET[Y], 3)))
    order3 = q != GID and gpow(q, 3) == GID
    report('A4 the six closed theorems in the class: %s; (xxx, yyy) elliptic, of order three, out of it: %s'
           % (inside, cube and order3), inside and cube and order3)


# ---------------- A5: P = G *_<x> (<x> x <s>) ----------------
def xpow(k):
    q, r = divmod(k, 6)
    g = ((), ID3, 6 * q)
    for _ in range(r):
        g = gmul(g, LET[X])
    return g


P_ID = (0, ())


def p_lmulG(f, nf):
    m, tail = nf
    g = gmul(f, xpow(m))
    if tail and tail[0][0] == 'G':
        g = gmul(g, tail[0][1])
        tail = tail[1:]
    m2 = g[2]
    r = gmul(xpow(-m2), g)   # a coset representative of <x> of length 0
    if r != GID:
        tail = (('G', r),) + tail
    return (m2, tail)


def p_lmulS(k, nf):
    m, tail = nf
    if tail and tail[0][0] == 'S':
        k += tail[0][1]
        tail = tail[1:]
    if k:
        tail = (('S', k),) + tail
    return (m, tail)


def p_mul(n1, n2):
    r = n2
    m, tail = n1
    for kind, f in reversed(tail):
        r = p_lmulG(f, r) if kind == 'G' else p_lmulS(f, r)
    return p_lmulG(xpow(m), r)


P_LET = [p_lmulG(LET[a], P_ID) for a in range(3)]
P_S = p_lmulS(1, P_ID)
P_A = p_mul(P_LET[X], P_S)


def a5():
    pw = lambda g, k: P_ID if k == 0 else p_mul(g, pw(g, k - 1))
    A3 = pw(P_A, 3)
    passes = p_mul(P_A, P_LET[X]) == p_mul(P_LET[X], P_A)
    apart = p_mul(P_LET[Y], A3) != p_mul(A3, P_LET[Z])
    # in G: positive words to 9 letters that commute with x are odd powers of x
    comm, powers = 0, True
    for n in range(1, 10, 2):
        for g, t in classes(n).items():
            if gmul(g, LET[X]) == gmul(LET[X], g):
                comm += 1
                powers = powers and g == xpow(n)
    holds = all(gmul(LET[Y], gpow(xpow(n), 3)) == gmul(gpow(xpow(n), 3), LET[Z]) for n in (1, 3, 5, 7, 9))
    gens = P_LET + [P_A]
    level = set(gens)
    vals = {1: level}
    for n in range(2, 8):
        level = {p_mul(v, g) for v in level for g in gens}
        vals[n] = level
    cubes = {}
    one = True
    for n in (1, 3, 5, 7):
        for v in vals[n]:
            c = p_mul(v, p_mul(v, v))
            if cubes.setdefault(c, v) != v:
                one = False
    squares = {}
    for n in (2, 4, 6):
        for v in vals[n]:
            s = p_mul(v, v)
            if squares.setdefault(s, v) != v:
                one = False
    report('A5 in P: A x = x A %s, y A^3 apart from A^3 z %s; in G %d classes to 9 letters commute with x, each a power '
           'of x %s, y X^3 ~ X^3 z there %s; cube and square maps one to one on %d and %d values: %s'
           % (passes, apart, comm, powers, holds, len(cubes), len(squares), one),
           passes and apart and comm == 5 and powers and holds and one)


# ---------------- A6 ----------------
def a6():
    forms = {}
    for t in itertools.product(range(3), repeat=3):
        if len(set(t)) > 1:
            nf = aword(t)
            forms[t] = (len(nf[1]), a_cyc(nf)[1])
    written = sorted({a for a, _ in forms.values()})
    reduced = sorted({b for _, b in forms.values()})
    same = sum(1 for a, b in forms.values() if a == b)
    report('A6 the %d words of three letters other than a cube in G0: normal forms of %s syllables, each conjugate to a '
           'cyclically reduced one of %s syllables, %d as written' % (len(forms), written, reduced, same),
           len(forms) == 24 and written == [4, 5, 6, 7] and reduced == [4, 6] and same == 12)


def main():
    a1()
    seen, cls, cnt = a2()
    a3(seen, cls, cnt)
    a4(cnt)
    a5()
    a6()
    print('ALL', OK)
    return 0 if OK else 1


if __name__ == '__main__':
    raise SystemExit(main())
