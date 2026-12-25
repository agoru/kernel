"""Chains over the eleven lines from certificates: the translation of a derivation in the group, step by step.

A certificate of a tie u ~ v (two written words of one length) from premises P_i ~ Q_i is a list of conjugates
c_j = g_j (P_i Q_i^-1)^(+-1) g_j^-1 with u = c_1 ... c_m v in the group of Q6. The chain (the group reading of a
premise, read at one certificate, with no search):

  u L^K ~ A_1 s_1 B_1 L^k1      two strings that are one element of the group: Q6's normal form (`native.py`)
        ~ A_1 t_1 B_1 L^k1      the premise s_1 ~ t_1 placed at its odd place (carry, or the outer carries)
        ~ A_2 s_2 B_2 L^k2      the normal form again, and so on
        ...
        ~ v L^K                 and the K laps behind are taken off by the pull behind, three times each.

A_j is a positive string for the conjugator, B_j one for t_j^-1 g_j^-1 V_j (V_j = c_(j+1) ... c_m v), each written
from its image in G0 by `grp.pos` (no search), and the laps L = T^6 behind make the lengths one. The terms are written
in `prelude` mode over the eleven lines; Lean checks each.
"""
import os
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'common'))
import native as N  # noqa: E402
from native import Pf, refl, symm, trans, chain, carry, c3, pullB, tri, comb, t, flat  # noqa: E402
import q6grp as grp  # noqa: E402

LN = N.LN
L6 = ['T'] * 6


class Gen(N.Gen):
    def __init__(self, ns):
        super().__init__()
        self.ns = ns
        self.k = 0

    def fresh(self, base):
        self.k += 1
        return '%s_%d' % (base, self.k)

    def rebr(self, u, v):
        assert flat(u) == flat(v), (t(u), t(v))
        return trans(self.flatpf(u), symm(self.flatpf(v)))

    def q6(self, X, Y):
        """`<X> ~ <Y>`, two strings with one normal form, as a theorem of its own"""
        if X == Y:
            return refl(comb(X))
        name = self.fresh('nf')
        p = self.tie(name, comb(X), comb(Y), ())
        assert p is not None, ('not one element of Q6', X, Y)
        return Pf(comb(X), comb(Y), '(%s %s)' % (name, LN))

    def at_odd(self, X, i, n, p):
        """`<X> ~ <X'>`, the n letters of X from i (n odd) replaced through `p` (a tie of combs); the two sides of the
        place have one parity: both odd, the line carry; both even, the carries at the outer places"""
        X = list(X)
        H = X[i:i + n]
        assert n % 2 == 1 and p.lhs == comb(H), (t(p.lhs), H)
        H2 = flat(p.rhs)
        assert p.rhs == comb(H2)
        c, d = X[:i], X[i + n:]
        assert len(c) % 2 == len(d) % 2
        def shape(h):
            if len(c) % 2 == 1:
                return tri(comb(c), h, comb(d))
            inner = h if not d else tri(h, comb(d[:-1]), d[-1])
            return inner if not c else tri(c[0], comb(c[1:]), inner)
        if len(c) % 2 == 1:
            q = carry(comb(c), comb(d), p)
        else:
            q = p if not d else Pf(tri(p.lhs, comb(d[:-1]), d[-1]), tri(p.rhs, comb(d[:-1]), d[-1]),
                                   '(c1 %s %s %s %s)' % (LN, t(comb(d[:-1])), t(d[-1]), p.s))
            if c:
                q = c3(c[0], comb(c[1:]), q)
        S, S2 = shape(comb(H)), shape(comb(H2))
        assert q.lhs == S and q.rhs == S2
        return trans(symm(self.flatpf(S)), trans(q, self.flatpf(S2))), c + H2 + d

    def theorem(self, name, hyps, p):
        hs = ''.join(' (%s : K %s %s)' % (h, t(a), t(b)) for h, a, b in hyps)
        self.out.append('theorem %s%s :\n    K %s %s :=\n  %s\n' % (name, hs, t(p.lhs), t(p.rhs), p.s))
        self.names.append(name)


def leftpad(u, n):
    for _ in range(n):
        u = tri(u, 'T', 'T')
    return u


def cert_chain(g, u, v, prems, cert):
    """the tie `<u> ~ <v>` from the premises (Pf ties of combs of letters) and the certificate (G0 conjugator, premise,
    sign); returns the Pf and the number of laps K"""
    u, v = list(u), list(v)
    assert len(u) == len(v) and len(u) % 2 == 1
    P = [(flat(p.lhs), flat(p.rhs)) for p in prems]
    # the certificate, checked in G0: u v^-1 = prod c_j
    acc = grp.ID
    for gj, i, s in cert:
        r = grp.mul(grp.ev(P[i][0]), grp.inv(grp.ev(P[i][1])))
        if s == -1: r = grp.inv(r)
        acc = grp.mul(acc, grp.mul(gj, grp.mul(r, grp.inv(gj))))
    assert grp.mul(acc, grp.ev(v)) == grp.ev(u), 'the certificate is wrong'
    # the strings
    steps = []
    V = grp.ev(v)
    for gj, i, s in reversed(cert):
        sx, tx = P[i] if s == 1 else P[i][::-1]
        A = grp.pos(gj)
        Belt = grp.mul(grp.inv(grp.ev(tx)), grp.mul(grp.inv(gj), V))
        B = grp.pos(Belt)
        steps.append((A, sx, tx, B, i, s))
        r = grp.mul(grp.ev(sx), grp.inv(grp.ev(tx)))
        V = grp.mul(gj, grp.mul(r, grp.mul(grp.inv(gj), V)))
    steps.reverse()
    assert V == grp.ev(u)
    n0 = len(u)
    tot = max([len(A) + len(sx) + len(B) for A, sx, tx, B, i, s in steps] + [n0])
    K = 0
    while n0 + 6 * K < tot: K += 1
    N_ = n0 + 6 * K
    ps = []
    cur = u + L6 * K
    for A, sx, tx, B, i, s in steps:
        rest = N_ - len(A) - len(sx) - len(B)
        assert rest >= 0 and rest % 6 == 0, (rest, len(A), len(sx), len(B))
        X = A + sx + B + ['T'] * rest
        ps.append(g.q6(cur, X))
        hp = prems[i] if s == 1 else symm(prems[i])
        pk, cur = g.at_odd(X, len(A), len(sx), hp)
        ps.append(pk)
    ps.append(g.q6(cur, v + L6 * K))
    whole = chain(ps)
    assert whole.lhs == comb(u + L6 * K) and whole.rhs == comb(v + L6 * K)
    lu = trans(g.rebr(leftpad(comb(u), 3 * K), comb(u + L6 * K)),
               trans(whole, g.rebr(comb(v + L6 * K), leftpad(comb(v), 3 * K))))
    for _ in range(3 * K):
        lu = pullB(lu)
    assert lu.lhs == comb(u) and lu.rhs == comb(v)
    return lu, K
