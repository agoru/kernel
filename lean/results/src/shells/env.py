#!/usr/bin/env python3
"""The environment's group, modulo the lap, read on the least model's image H.
H = (Z3 * Z3 * Z3) x| S3 x Z, the letter q sent to (a_q, s_q, 1): a_q the generator of the q-th
free factor, s_q the transposition fixing q, the last entry the count. A group holds carry, the pulls, meet and nest;
the six exchanges p q^3 = q^3 r are checked below, so H is a model of the eleven lines.

Usage: python3 -I env.py [N]     (N: the largest count enumerated, default 9)
Every line printed is an exact check in H, with its bound."""
import itertools, sys

LET = 'FBT'
def sw(q):
    o = [c for c in LET if c != q]
    return {q: q, o[0]: o[1], o[1]: o[0]}
S = {q: tuple(sw(q)[c] for c in LET) for q in LET}
ID = tuple(LET)
def pc(s, c): return s[LET.index(c)]
def pcomp(s, t): return tuple(pc(s, pc(t, c)) for c in LET)
def pinv(s): return tuple(LET[s.index(c)] for c in LET)
def nmul(n1, n2):
    n = list(n1)
    for (g, e) in n2:
        if n and n[-1][0] == g:
            e2 = (n[-1][1] + e) % 3; n.pop()
            if e2: n.append((g, e2))
        else: n.append((g, e))
    return tuple(n)
def ninv(n): return tuple((g, (-e) % 3) for g, e in reversed(n))
def act(s, n): return tuple((pc(s, g), e) for g, e in n)
def mul(*xs):
    r = xs[0]
    for y in xs[1:]:
        n1, s1, c1 = r; n2, s2, c2 = y
        r = (nmul(n1, act(s1, n2)), pcomp(s1, s2), c1 + c2)
    return r
ONE = ((), ID, 0)
def inv(x):
    n, s, c = x; si = pinv(s)
    return (act(si, ninv(n)), si, -c)
def pw(x, k):
    if k < 0: return pw(inv(x), -k)
    r = ONE
    for _ in range(k): r = mul(r, x)
    return r
L = {q: (((q, 1),), S[q], 1) for q in LET}
def W(s):
    """the element of a string over F, B, T"""
    r = ONE
    for c in s: r = mul(r, L[c])
    return r
LAP = W('F' * 6)
def frame(x): return (x[0], x[1])
def modlap_eq(x, y): return frame(x) == frame(y)
def frame_order(x, bound=12):
    f = (x[0], x[1], 0); y = f
    for m in range(1, bound + 1):
        if y[0] == () and y[1] == ID: return m
        y = mul(y, f)
    return 0
def cyc_reduce(n):
    """cyclic reduction of an element of Z3 * Z3 * Z3 (a tuple of syllables)"""
    n = list(n)
    while len(n) >= 2 and n[0][0] == n[-1][0]:
        g = n[0][0]; e = (n[0][1] + n[-1][1]) % 3
        n = n[1:-1]
        if e:
            # the merged syllable stays at one end; it may merge again only if the word has one syllable left
            if n and n[0][0] == g:  # cannot happen in a reduced word, kept for safety
                raise AssertionError
            n = [(g, e)] + n
            break
    return tuple(n)

if __name__ == '__main__':
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 9
    for p, q, r in itertools.permutations(LET):
        assert mul(L[p], pw(L[q], 3)) == mul(pw(L[q], 3), L[r]), (p, q, r)
    print('E0 the six exchanges p q^3 = q^3 r hold in H')
    # E1 the lap: shared, central, of infinite order (count 6)
    assert all(W(q * 6) == LAP for q in LET) and LAP == ((), ID, 6)
    assert all(mul(LAP, L[q]) == mul(L[q], LAP) for q in LET)
    print('E1 the lap F^6 = B^6 = T^6 is one element, central, with trivial frame and count 6')
    # E2 the two closed pieces: a letter's cycle (order 6 modulo the lap) and the three cubes (S3 modulo the lap)
    for q in LET:
        assert frame_order(L[q]) == 6 and W(q * 3) == ((), S[q], 3)
    cubes = {q: W(q * 3) for q in LET}
    for p, q in itertools.permutations(LET, 2):
        assert mul(cubes[p], cubes[q], cubes[p]) == mul(cubes[q], cubes[p], cubes[q])
        r = [c for c in LET if c not in (p, q)][0]
        assert mul(cubes[p], cubes[q], cubes[p]) == W(r * 9)
    print('E2 each letter has order 6 modulo the lap; each cube q^3 is the pure transposition fixing q, its square the '
          'lap; the cubes braid, c_p c_q c_p = c_q c_p c_q = r^9: Coxeter A2 = S3 modulo the lap, with no closing')
    # E3 generation: a_q and s_q are in the image modulo the lap, so the image is all of (Z3*Z3*Z3) x| S3
    for q in LET:
        assert frame(W(q * 4)) == (((q, 1),), ID) and frame(W(q * 3)) == ((), S[q])
    print('E3 q^4 has frame a_q and q^3 has frame s_q: modulo the lap the letters generate all of (Z3*Z3*Z3) x| S3')
    # E4 finite order modulo the lap: enumerate classes per count, list the frame orders and check each finite one is
    # conjugate into S3 (frame n trivial after conjugation) or into a letter's cycle
    lev = {1: {L[q]: q for q in LET}}
    for n in range(2, N + 1):
        lev[n] = {}
        for x, w in lev[n - 1].items():
            for q in LET:
                lev[n].setdefault(mul(x, L[q]), w + q)
    print('E4 classes per count:', {n: len(lev[n]) for n in lev})
    orders = {}
    def elliptic_kind(x):
        n, s = frame(x)
        # conjugate by prefixes of n until cyclically reduced in the semidirect product: brute force over short conjugators
        for g in conj:
            y = mul(inv(g), (n, s, 0), g)
            if y[0] == (): return 'S3'
            if len(y[0]) == 1 and (y[1] == ID or y[1] == S[y[0][0][0]]): return 'letter'
        return None
    conj = [ONE]
    seen = {frame(ONE)}
    fr = [ONE]
    for _ in range(4):
        new = []
        for g in fr:
            for q in LET:
                for e in (2, 3, 4):
                    h = mul(g, (W(q * e)[0], W(q * e)[1], 0))
                    if frame(h) not in seen: seen.add(frame(h)); new.append(h); conj.append(h)
        fr = new
    bad = 0
    for n in lev:
        for x in lev[n]:
            o = frame_order(x)
            orders.setdefault(n, {}).setdefault(o, 0); orders[n][o] += 1
            if o and o > 1:
                k = elliptic_kind(x)
                if k is None: bad += 1
    print('   frame orders per count (0 = infinite within 12):', orders)
    print('   finite frame orders occurring:', sorted({o for n in orders for o in orders[n] if o}),
          '; finite-order classes not conjugate into S3 or a letter cycle (conjugators to depth 4):', bad)
    # no two distinct involutions modulo the lap commute; no element of order 4, 5 (to count N)
    invs = [x for n in lev for x in lev[n] if frame_order(x) == 2]
    com = sum(1 for x in invs for y in invs if frame(x) != frame(y) and modlap_eq(mul(x, y), mul(y, x)))
    print(f'   involutions modulo the lap to count {N}: {len({frame(x) for x in invs})} frames; commuting pairs of distinct ones: {com}')
    # E5 the join on the odd counts: [x x x] = [y y y] gives x = y (x, y then have one count), and then
    # [u x u] = [v x v] gives u = v (u, v then have one count); so the words of H are a model of the eleven lines and the join
    NJ = min(N, 7)
    oddc = [n for n in lev if n % 2 == 1 and n <= NJ]
    cube_inj = all(len({pw(x, 3) for x in lev[n]}) == len(lev[n]) for n in oddc)
    uxu_inj = True
    for n in oddc:
        U = list(lev[n])
        for m in [k for k in oddc if k <= 5]:
            for x in lev[m]:
                if len({mul(u, x, u) for u in U}) != len(U): uxu_inj = False
    print(f'E5 the join in H: the cube is one-to-one on each odd count to {NJ}: {cube_inj}; u -> [u x u] is one-to-one '
          f'for u of each odd count to {NJ} and x of each odd count to 5: {uxu_inj}')
