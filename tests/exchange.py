"""The exchange chi on strings over a quandle, and the classes on both sides of it (python3 -I exchange.py; standard
library only).

For letters Q with turns a -> tau_a (permutations of Q), phi(a_1 ... a_n) = tau_{a_1} ... tau_{a_n} and
chi(a_1 ... a_n) = b_1 ... b_n with b_i = phi(a_1 ... a_{i-1})(a_i). For k >= 1, at every letter a and every other
letter b:

  M_k(Q)  = < Q | b a^k = a^k tau_a(b),         a^{2k} = b^{2k} >+
  Tw_k(Q) = < Q | a b^k = tau_a^{-1}(b)^k a,    a^{2k} = b^{2k} >+

The classes of each at a length n are computed exactly, by union-find over every relation at every place of the
strings of n letters (the strings no relation touches are classes of one string).
 X1 The quandles: the three letters x, y, z with tau_x exchanging y and z (the letters), the transpositions of S4 and
    of S5 acting by conjugation, and the dihedral quandle of order five (tau_a(b) = 2a - b). Each is a quandle, each
    tau_a has order two, and chi sends the relations of M_k(Q) onto those of Tw_k(Q).
 X2 At k = 3 and k = 5, on each of these quandles, at every length to a bound: chi is a bijection of the strings of n
    letters (checked on all strings to 100,000 of them), phi is constant on each relation, and chi carries the
    partition of M_k(Q) onto that of Tw_k(Q): every relation step of M_k(Q) is sent into one class of Tw_k(Q), and
    every step of Tw_k(Q) is sent back by the inverse of chi into one class of M_k(Q).
 X3 At k = 2 and k = 4, on the letters, there is no exchange: the two monoids have different numbers of classes at a
    length (k = 2 at length 4: 45 and 46; k = 4 at length 8: 5913 and 5914), so no bijection of the strings carries
    one partition onto the other.
 X4 The map Psi of M_k(X) into (H x| Pi) x Z, H the free product of cyclic groups of order k at the letters, each
    letter a read as (s_a^-1, t_a, 1): on the letters at k = 3, 5, 7 to length 8, on S4 and on the dihedral quandle of
    order five at k = 3 to length 6, it holds the relations and is one to one on the classes, and on the letters the
    classes number the strings with no run of k times the products of blocks. The monoid B(X) of the blocks
    (c_b c_a = c_a c_tau_a(b), c_a^2 = c_b^2): at the letters and at the transpositions of S4, S5, S6, products of j blocks
    with one product in Pi are equal, j to 6, 6, 5, 4.
 X5 Where that fails: at the four reflections of type B2 the turns of t and sts agree, so the inner automorphisms send
    t^3 and (sts)^3, apart, to one image; with Pi = W(B2) Psi is one to one to length 5 and sends s^3 (tst)^3 and
    t^3 (sts)^3, apart, to one image, and the two are equal after s^3 on either side. At the dihedral quandle of order
    nine (k = 3) 000666 and 111777 are apart with one image, and B(R9) has 13 classes of two blocks over 9 products.
 X6 The scale maps at the letters: at odd m, s_m(u) and s_m(v) are equal in Q_2k exactly when u and v are equal in
    Q_2k/d, d = gcd(m, k), the letters kept; at (k, m) = (3, 3), (3, 5), (5, 3), (5, 5), (7, 3), (9, 3), to lengths
    4, 2, 3, 2, 3, 4 (Q_2, the heap, at d = k).
Pass --full to run X2 to longer strings."""
import itertools
import math
import sys

FULL = '--full' in sys.argv


def comp(f, g):
    """f after g"""
    return tuple(map(f.__getitem__, g))


def inverse(f):
    r = [0] * len(f)
    for i, x in enumerate(f):
        r[x] = i
    return tuple(r)


def power(f, m):
    r = tuple(range(len(f)))
    for _ in range(m):
        r = comp(r, f)
    return r


def frame():
    return ['x', 'y', 'z'], [(0, 2, 1), (2, 1, 0), (1, 0, 2)]


def transpositions(n):
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]

    def conj(s, t):
        p = list(range(n))
        p[s[0]], p[s[1]] = s[1], s[0]
        return tuple(sorted((p[t[0]], p[t[1]])))
    tau = [tuple(pairs.index(conj(s, t)) for t in pairs) for s in pairs]
    return ['(%d%d)' % (i + 1, j + 1) for i, j in pairs], tau


def dihedral(p):
    return [str(i) for i in range(p)], [tuple((2 * a - b) % p for b in range(p)) for a in range(p)]


def is_quandle(tau):
    n = len(tau)
    return (all(tau[a][a] == a for a in range(n))
            and all(tau[tau[a][b]] == comp(comp(tau[a], tau[b]), inverse(tau[a])) for a in range(n) for b in range(n)))


def relations(tau, k):
    """the relations of M_k and of Tw_k, as pairs of tuples, the shared power written as a chain of letters"""
    n = len(tau)
    M, T = [], []
    for a in range(n):
        for b in range(n):
            if a != b:
                M.append(((b,) + (a,) * k, (a,) * k + (tau[a][b],)))
                T.append(((a,) + (b,) * k, (inverse(tau[a])[b],) * k + (a,)))
    laps = [((a,) * (2 * k), (a + 1,) * (2 * k)) for a in range(n - 1)]
    return M + laps, T + laps


def chi(w, tau):
    out, g = [], tuple(range(len(tau)))
    for a in w:
        out.append(g[a])
        g = comp(g, tau[a])
    return tuple(out)


def chi_inverse(w, tau):
    out, g = [], tuple(range(len(tau)))
    for b in w:
        a = g.index(b)                                   # inverse(g)[b]
        out.append(a)
        g = comp(g, tau[a])
    return tuple(out)


def phi(w, tau):
    g = tuple(range(len(tau)))
    for a in w:
        g = comp(g, tau[a])
    return g


def steps(rels, n, q):
    """every relation at every place of a string of n letters"""
    for s, t in rels:
        m = len(s)
        for i in range(n - m + 1):
            for pre in itertools.product(range(q), repeat=i):
                for suf in itertools.product(range(q), repeat=n - i - m):
                    yield pre + s + suf, pre + t + suf


class Classes:
    """union-find over the strings that some relation step touches"""

    def __init__(self, rels, n, q):
        self.parent = {}
        self.unions = 0
        for u, v in steps(rels, n, q):
            ru, rv = self.find(u), self.find(v)
            if ru != rv:
                self.parent[ru] = rv
                self.unions += 1
        self.count = q ** n - self.unions

    def find(self, x):
        p = self.parent
        r = x
        while p.get(r, r) != r:
            r = p[r]
        while p.get(x, x) != r:
            p[x], x = r, p[x]
        return r

    def same(self, u, v):
        return self.find(u) == self.find(v)


def report(name, ok):
    print('%s %s' % ('PASS' if ok else 'FAIL', name))
    return ok


QUANDLES = {'the letters': frame(), 'S4': transpositions(4), 'S5': transpositions(5), 'R5': dihedral(5)}
# the largest length of X2 at each quandle and k (default, --full)
BOUNDS = {('the letters', 3): (9, 11), ('the letters', 5): (12, 13), ('S4', 3): (7, 8), ('S4', 5): (10, 10),
          ('S5', 3): (6, 7), ('S5', 5): (9, 10), ('R5', 3): (7, 8), ('R5', 5): (10, 11)}


def x1():
    ok = True
    for name, (_, tau) in QUANDLES.items():
        e = tuple(range(len(tau)))
        quandle = is_quandle(tau)
        involutory = all(power(t, 2) == e for t in tau)
        sent = all({frozenset((chi(s, tau), chi(t, tau))) for s, t in relations(tau, k)[0]}
                   == {frozenset(p) for p in relations(tau, k)[1]} for k in (3, 5))
        ok &= report('X1 %s: a quandle %s, every turn of order two %s, chi sends the relations of M onto those of Tw '
                     'at k = 3, 5 %s' % (name, quandle, involutory, sent), quandle and involutory and sent)
    return ok


def x2():
    ok = True
    for (name, k), bound in BOUNDS.items():
        tau = QUANDLES[name][1]
        q = len(tau)
        top = bound[1] if FULL else bound[0]
        RM, RT = relations(tau, k)
        constant = all(phi(s, tau) == phi(t, tau) for s, t in RM + RT)
        good, counts = constant, []
        for n in range(1, top + 1):
            M, T = Classes(RM, n, q), Classes(RT, n, q)
            if q ** n <= 100_000:
                images = {chi(w, tau) for w in itertools.product(range(q), repeat=n)}
                good &= len(images) == q ** n and all(chi_inverse(chi(w, tau), tau) == w
                                                     for w in itertools.product(range(q), repeat=n))
            good &= all(T.same(chi(u, tau), chi(v, tau)) for u, v in steps(RM, n, q))
            good &= all(M.same(chi_inverse(u, tau), chi_inverse(v, tau)) for u, v in steps(RT, n, q))
            good &= M.count == T.count
            counts.append(M.count)
        ok &= report('X2 %s, k = %d: phi constant on each relation, chi carries the classes of M onto those of Tw at '
                     'the lengths 1 to %d (classes %s)' % (name, k, top, ', '.join(map(str, counts))), good)
    return ok


def x3():
    tau = frame()[1]
    ok = True
    for k, n, want in ((2, 4, (45, 46)), (4, 8, (5913, 5914))):
        RM, RT = relations(tau, k)
        got = (Classes(RM, n, 3).count, Classes(RT, n, 3).count)
        below = all(Classes(RM, m, 3).count == Classes(RT, m, 3).count for m in range(1, n))
        ok &= report('X3 the letters, k = %d: the classes of M and Tw agree below length %d and differ there, %d and '
                     '%d' % (k, n, got[0], got[1]), got == want and below)
    return ok


def psi(w, gens, act, k):
    """Psi(w) in (Z_k * ... * Z_k  x|  Pi) x Z: each letter a read as (s_a^-1, t_a, 1); the free product element as a
    reduced list of (generator, exponent mod k), Pi as permutations, gens[a] = t_a and act(g, a) = the letter g . a"""
    h, g = [], tuple(range(len(gens[0])))
    for a in w:
        b = act(g, a)
        if h and h[-1][0] == b:
            e = (h[-1][1] - 1) % k
            h.pop()
            if e:
                h.append((b, e))
        else:
            h.append((b, k - 1))
        g = comp(g, gens[a])
    return tuple(h), g, len(w)


def faithful(tau):
    """Pi = the permutations of the letters generated by the turns, acting on them"""
    return tau, lambda g, a: g[a]


def one_to_one(rels, n, q, gens, act, k):
    """Psi constant on each relation step at length n and one to one on the classes there"""
    C = Classes(rels, n, q)
    constant = all(psi(s, gens, act, k) == psi(t, gens, act, k) for s, t in rels)
    images = {psi(w, gens, act, k) for w in itertools.product(range(q), repeat=n)}
    return constant and len(images) == C.count, C.count


def blocks(tau, j):
    """the monoid B(X) of the blocks: classes of the j-tuples under (a, b) -> (tau_a(b), a) and (a, a) -> (b, b)"""
    q = len(tau)
    parent = {}

    def find(x):
        r = x
        while parent.get(r, r) != r:
            r = parent[r]
        while parent.get(x, x) != r:
            parent[x], x = r, parent[x]
        return r

    def union(u, v):
        ru, rv = find(u), find(v)
        if ru != rv:
            parent[ru] = rv
    for w in itertools.product(range(q), repeat=j):
        for i in range(j - 1):
            a, b = w[i], w[i + 1]
            union(w, w[:i] + (tau[a][b], a) + w[i + 2:])
            if a == b and a + 1 < q:
                union(w, w[:i] + (a + 1, a + 1) + w[i + 2:])
    return {find(w) for w in itertools.product(range(q), repeat=j)}


def x4():
    """the representation Psi of M_k(X): one to one on the classes, and B(X) one to one into Pi x Z"""
    ok = True
    for name, k, top in (('the letters', 3, 8), ('the letters', 5, 8), ('the letters', 7, 8), ('S4', 3, 6), ('R5', 3, 6)):
        tau = QUANDLES[name][1]
        gens, act = faithful(tau)
        rels = relations(tau, k)[0]
        good, counts = True, []
        for n in range(1, top + 1):
            g, c = one_to_one(rels, n, len(tau), gens, act, k)
            good &= g
            counts.append(c)
        if name == 'the letters':
            def runfree(m):
                return sum(1 for w in itertools.product(range(3), repeat=m)
                           if not any(len(set(w[i:i + k])) == 1 for i in range(m - k + 1)))
            good &= counts == [runfree(n) + 3 * sum(runfree(n - i * k) for i in range(1, n // k + 1))
                               for n in range(1, top + 1)]
        ok &= report('X4 %s, k = %d: Psi holds the relations and is one to one on the classes at the lengths 1 to %d '
                     '(classes %s)%s' % (name, k, top, ', '.join(map(str, counts)),
                                         ', the count of the normal forms' if name == 'the letters' else ''), good)
    for name, tau, top in (('the letters', frame()[1], 6), ('S4', transpositions(4)[1], 6),
                           ('S5', transpositions(5)[1], 5), ('S6', transpositions(6)[1], 4)):
        good = True
        for j in range(1, top + 1):
            images = {phi(w, tau) for w in itertools.product(range(len(tau)), repeat=j)}
            good &= len(blocks(tau, j)) == len(images)
        ok &= report('X4 B(X) at %s: products of j blocks with one product in Pi are equal, j = 1 to %d' % (name, top),
                     good)
    return ok


def x5():
    """where the tail condition fails: the reflections of B2, the dihedral quandle of order nine"""
    sq = {'s': (1, 0, 3, 2), 't': (0, 3, 2, 1)}            # W(B2) on the four corners of a square
    sq['sts'] = comp(sq['s'], comp(sq['t'], sq['s']))
    sq['tst'] = comp(sq['t'], comp(sq['s'], sq['t']))
    names = ['s', 't', 'sts', 'tst']
    R = [sq[x] for x in names]
    conj = lambda g, a: R.index(comp(g, comp(R[a], inverse(g))))
    tau = [tuple(conj(R[a], b) for b in range(4)) for a in range(4)]
    s, t, sts, tst = range(4)
    rels = relations(tau, 3)[0]
    M3, M6 = Classes(rels, 3, 4), Classes(rels, 6, 4)
    inn, actI = faithful(tau)
    inn_fails = (tau[t] == tau[sts] and not M3.same((t,) * 3, (sts,) * 3)
                 and psi((t,) * 3, inn, actI, 3) == psi((sts,) * 3, inn, actI, 3))
    u, v = (s,) * 3 + (tst,) * 3, (t,) * 3 + (sts,) * 3
    pi_fails = is_quandle(tau) and not M6.same(u, v) and psi(u, R, conj, 3) == psi(v, R, conj, 3)
    pi_holds = all(one_to_one(rels, n, 4, R, conj, 3)[0] for n in range(1, 6))
    M9, c = Classes(rels, 9, 4), (s,) * 3
    uncancel = M9.same(u + c, v + c) and M9.same(c + u, c + v)
    ok = report('X5 B2: tau_t = tau_sts, so the inner automorphisms send t^3 and (sts)^3, apart, to one image %s; with Pi '
                '= W(B2) Psi is one to one to length 5 %s and sends s^3 (tst)^3 and t^3 (sts)^3, apart, to one image %s, '
                'and the two are equal after s^3 on either side %s'
                % (inn_fails, pi_holds, pi_fails, uncancel), inn_fails and pi_holds and pi_fails and uncancel)
    tau9 = dihedral(9)[1]
    g9, a9 = faithful(tau9)
    C6 = Classes(relations(tau9, 3)[0], 6, 9)
    u, v = (0,) * 3 + (6,) * 3, (1,) * 3 + (7,) * 3
    r9 = not C6.same(u, v) and psi(u, g9, a9, 3) == psi(v, g9, a9, 3)
    b9 = len(blocks(tau9, 2)) == 13 and len({phi(w, tau9) for w in itertools.product(range(9), repeat=2)}) == 9
    ok &= report('X5 R9, k = 3: 000666 and 111777 are apart with one image %s; B(R9) has 13 classes of two blocks over 9 '
                 'products %s' % (r9, b9), r9 and b9)
    return ok


def x6():
    """the scale maps at the letters: s_m ties exactly the pairs equal in Q_2k/d, d = gcd(m, k)"""
    tau = frame()[1]
    ok = True
    for k, m, top in ((3, 3, 4), (3, 5, 2), (5, 3, 3), (5, 5, 2), (7, 3, 3), (9, 3, 4)):
        d = math.gcd(m, k)
        good, counts = True, []
        for n in range(1, top + 1):
            big = Classes(relations(tau, k)[0], m * n, 3)
            small = Classes(relations(tau, k // d)[0], n, 3)
            there, back = {}, {}
            for u in itertools.product(range(3), repeat=n):
                a, b = small.find(u), big.find(tuple(c for c in u for _ in range(m)))
                good &= there.setdefault(a, b) == b and back.setdefault(b, a) == a
            counts.append(len(there))
        ok &= report('X6 k = %d, m = %d, d = %d: s_m ties exactly the pairs equal in Q_%d, lengths 1 to %d (classes %s)'
                     % (k, m, d, 2 * k // d, top, ', '.join(map(str, counts))), good)
    return ok


if __name__ == '__main__':
    results = [x1(), x2(), x3(), x4(), x5(), x6()]
    print('ALL', all(results))
    sys.exit(0 if all(results) else 1)
