#!/usr/bin/env python3
"""The group H = (Z3 * Z3 * Z3) x| S3 x Z, written from the prelude's eleven lines alone.

A letter q is (a_q, s_q, 1): a_q the generator of the q-th factor of the free product, s_q the transposition of the
two other letters, 1 the count. The act is the product of its three words; the tie is equality. A group holds
carry, pullF, pullB, meet and nest; the six exchanges p q^3 = q^3 r are checked below. The words (odd counts) are
the levels built from the letters.
"""
import itertools

LET = 'FBT'
ID = ('F', 'B', 'T')


def swap(q):
    o = [c for c in LET if c != q]
    return tuple({q: q, o[0]: o[1], o[1]: o[0]}[c] for c in LET)


S = {q: swap(q) for q in LET}


def pc(s, c):
    return s[LET.index(c)]


def pcomp(s, t):
    """(s after t): c -> s(t(c))"""
    return tuple(pc(s, pc(t, c)) for c in LET)


def pinv(s):
    r = [None] * 3
    for i, c in enumerate(LET):
        r[LET.index(s[i])] = c
    return tuple(r)


def nmul(n1, n2):
    n = list(n1)
    for (g, e) in n2:
        if n and n[-1][0] == g:
            e2 = (n[-1][1] + e) % 3
            n.pop()
            if e2:
                n.append((g, e2))
        else:
            n.append((g, e))
    return tuple(n)


def nact(s, n):
    return tuple((pc(s, g), e) for g, e in n)


def ninv(n):
    return tuple((g, (-e) % 3) for g, e in reversed(n))


def mul(*xs):
    r = xs[0]
    for y in xs[1:]:
        n1, s1, c1 = r
        n2, s2, c2 = y
        r = (nmul(n1, nact(s1, n2)), pcomp(s1, s2), c1 + c2)
    return r


def inv(x):
    n, s, c = x
    si = pinv(s)
    return (nact(si, ninv(n)), si, -c)


def pw(x, k):
    return mul(*([x] * k))


L = {q: (((q, 1),), S[q], 1) for q in LET}
ONE = ((), ID, 0)
LAP = pw(L['F'], 6)


def word(w):
    """a string over FBT read as a product"""
    return mul(*[L[c] for c in w])


def levels(N):
    """lev[n]: the elements that are products of n letters, each with one word that writes it"""
    lev = {1: {L[q]: q for q in LET}}
    for n in range(2, N + 1):
        lev[n] = {}
        for x, w in lev[n - 1].items():
            for q in LET:
                lev[n].setdefault(mul(x, L[q]), w + q)
    return lev


def s3xz(x):
    """the image in S3 x Z: the permutation and the count"""
    return (x[1], x[2])


if __name__ == '__main__':
    for p, q, r in itertools.permutations(LET):
        assert mul(L[p], pw(L[q], 3)) == mul(pw(L[q], 3), L[r]), (p, q, r)
    assert all(pw(L[q], 6) == LAP for q in LET) and LAP == ((), ID, 6)
    for q in LET:
        assert mul(inv(L[q]), L[q]) == ONE
    lev = levels(9)
    print('six exchanges hold in H; the lap', LAP, 'shared by the three letters')
    print('classes per count', {n: len(lev[n]) for n in lev})
