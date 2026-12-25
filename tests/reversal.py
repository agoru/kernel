"""The reversal of a premise carried by a written context: at which pairs of one length it exists
(python3 -I reversal.py; standard library only).

A context at a pair u, v of one length is a written context [a . b] and a written word c with [a u b] ~ rev(u) c and
[a v b] ~ rev(v) c, or the same with rev(u) and rev(v) exchanged. In the group G0 of Q6 modulo L it exists exactly when
rev(u) rev(v)^-1 is conjugate to u v^-1 or to its inverse. G0 is read here as the amalgam A *_C B, A = <x> of order six,
B = S3 the group of the cubes (x^3, y^3, z^3 the three transpositions), C = <x^3>; the letter x is the generator of A,
y = s_z x s_z and z = s_y x s_y, s_a the transposition that keeps a. An element is a reduced sequence of factors, with
a normal form by the right cosets of C. Two cyclically reduced elements of length at least two are conjugate exactly
when one is a cyclic permutation of the other followed by a conjugation by C (Magnus, Karrass and Solitar,
Combinatorial group theory, Theorem 4.6); the elements of length at most one are conjugated inside a factor
and through C. Every conjugator the test returns is checked on the elements. A pair is decided at the least pair of its
class under the relabellings, reading backwards and the exchange of the two words, each of which keeps the heap and the
condition, and counted with its class (at length three also at every pair, R3). The identity of G0 is the empty
sequence ().
 R1 The model: the six cube clauses and x^6 = 1 hold, and the words of 1 to 7 letters take 3, 9, 27, 75, 207, 567,
    1551 values, the classes of Q6 at those lengths.
 R2 The test finds a conjugator wherever one of the ball of radius four (the products of at most four letters and
    inverse letters) conjugates u v^-1 to rev(u) rev(v)^-1, at 103 pairs of length five: the 207 classes in the order
    of their least words, taken two by two.
 R3 Length three: of the 351 pairs apart in Q6, the heap (the product of the letters' transpositions, beside the
    length) identifies 108 and separates 243; a context exists at 96 of the 108 and 189 of the 243, counted one class
    of pairs at a time and again at every pair.
 R4 Length five: of the 21,321 pairs, the heap identifies 7,038 and separates 14,283; a context exists at 3,294 of the
    7,038 and 4,719 of the 14,283, and at none of the six pairs of xyxyz ~ zyzyx (its three relabellings and their
    reverses).
 R5 Length seven: of the 400,158 pairs the heap identifies, a context exists at 64,704."""
import itertools
import sys

ID = (0, 1, 2)
NAME = 'xyz'


def swap(i, j):
    s = [0, 1, 2]
    s[i], s[j] = s[j], s[i]
    return tuple(s)


SX = [swap(1, 2), swap(0, 2), swap(0, 1)]           # the transposition keeping x, y, z
S_X = SX[0]


def pmul(s, t):
    return tuple(s[t[i]] for i in range(3))


def pinv(s):
    r = [0, 0, 0]
    for i in range(3):
        r[s[i]] = i
    return tuple(r)


def in_C(f):
    return (f[0] == 'A' and f[1] % 3 == 0) or (f[0] == 'B' and f[1] in (ID, S_X))


def is_one(f):
    return (f[0] == 'A' and f[1] % 6 == 0) or (f[0] == 'B' and f[1] == ID)


def to_type(f, ty):
    """a factor of C read in the factor `ty`"""
    if f[0] == ty: return f
    if ty == 'A': return ('A', 0 if f[1] == ID else 3)
    return ('B', ID if f[1] % 6 == 0 else S_X)


def fmul(f, g):
    assert f[0] == g[0]
    if f[0] == 'A': return ('A', (f[1] + g[1]) % 6)
    return ('B', pmul(f[1], g[1]))


def finv(f):
    if f[0] == 'A': return ('A', (-f[1]) % 6)
    return ('B', pinv(f[1]))


def reduce(seq):
    """the reduced alternating form: no identity factor, no two neighbours of one factor, and no factor of C beside
    another factor"""
    out = []
    for f in seq:
        if is_one(f): continue
        out.append(f)
        while True:
            changed = False
            if len(out) >= 2 and out[-1][0] == out[-2][0]:
                g = fmul(out[-2], out[-1]); out[-2:] = [] if is_one(g) else [g]; changed = True
            elif len(out) >= 2 and in_C(out[-1]):
                g = fmul(out[-2], to_type(out[-1], out[-2][0])); out[-2:] = [] if is_one(g) else [g]; changed = True
            elif len(out) >= 2 and in_C(out[-2]):
                c = out[-2]; g = fmul(to_type(c, out[-1][0]), out[-1])
                out[-2:] = [] if is_one(g) else [g]; changed = True
            if not changed: break
    return tuple(out)


def inv(seq):
    return tuple(finv(f) for f in reversed(seq))


def mul(*seqs):
    return reduce(tuple(f for s in seqs for f in s))


LETTER = {'x': (('A', 1),), 'y': (('B', SX[2]), ('A', 1), ('B', SX[2])), 'z': (('B', SX[1]), ('A', 1), ('B', SX[1]))}


def ev(word):
    return reduce(tuple(f for c in word for f in LETTER[c]))


def rep(f):
    """the representative of the right coset C f, and the c of C with f = c rep"""
    if f[0] == 'A':
        k = f[1] % 6
        r = ('A', k % 3)
        return ('A', (k - k % 3) % 6), r
    p = f[1]
    q = pmul(S_X, p)
    r = ('B', min(p, q))
    c = ('B', ID if r[1] == p else S_X)
    return c, r


def nf(seq):
    """the normal form (c0, r1, ..., rn): c0 in C (read in A), each ri a coset representative"""
    seq = reduce(seq)
    carry = ('A', 0)
    reps = []
    for f in reversed(seq):
        g = fmul(f, to_type(carry, f[0]))
        c, r = rep(g)
        if r[0] == 'A' and r[1] == 0 or r[0] == 'B' and r[1] == ID:
            carry = to_type(c, 'A')
            continue
        reps.append(r)
        carry = to_type(c, 'A')
    return (carry[1] % 6,) + tuple(reversed(reps))


def cyc(seq):
    """a cyclically reduced conjugate t seq t^-1 and the conjugator t"""
    seq = reduce(seq)
    t = ()
    while len(seq) >= 2 and seq[0][0] == seq[-1][0]:
        last = (seq[-1],)
        seq = mul(last, seq, inv(last))
        t = mul(last, t)
    return seq, t


C_ELEMS = [(), (('A', 3),)]


def shape(seq):
    """the factor at each place, and at a place of A the power modulo three: a conjugation by C and the normal form keep
    it, for a reduced sequence of length at least two"""
    return tuple(f[1] % 3 if f[0] == 'A' else 'B' for f in seq)


def conj(x, y):
    """a g with g y g^-1 = x, or None (MKS Theorem 4.6: two cyclically reduced conjugates of length at least two differ
    by a cyclic permutation and a conjugation by C)"""
    xc, tx = cyc(x)
    yc, ty = cyc(y)
    if len(xc) != len(yc): return None
    nx = nf(xc)
    if len(yc) <= 1:
        cands = [(yc, ())]
        if len(yc) == 1 and yc[0][0] == 'B':           # inside S3: every conjugate by S3
            cands = [(mul((('B', p),), yc, (('B', pinv(p)),)), (('B', p),)) for p in itertools.permutations(range(3))]
        if len(yc) == 1 and in_C(yc[0]):                 # the class of x^3 meets both factors
            cands += [(mul((('B', p),), (to_type(yc[0], 'B'),), (('B', pinv(p)),)), (('B', p),))
                      for p in itertools.permutations(range(3))]
        for z, g in cands:
            for cand in (z,):
                if len(xc) <= 1 and (nf(cand) == nx or (len(cand) == 1 and len(xc) == 1 and in_C(cand[0]) and
                                                         in_C(xc[0]) and nf(cand) == nf(xc))):
                    g_all = mul(inv(tx), g, ty)
                    if nf(mul(g_all, y, inv(g_all))) == nf(x): return g_all
        # elliptic elements of different factors: through C
        if len(xc) == 1 and len(yc) == 1 and xc[0][0] != yc[0][0]:
            for p in itertools.permutations(range(3)):
                for g in [(('B', p),), (('B', p), ('A', 1)), (('A', 1), ('B', p))]:
                    g_all = mul(inv(tx), g, ty)
                    if nf(mul(g_all, y, inv(g_all))) == nf(x): return g_all
        return None
    n = len(yc)
    pat = shape(nx[1:])
    for k in range(n):
        P = yc[:k]
        rot = yc[k:] + P                                 # P^-1 yc P, reduced since yc is cyclically reduced
        if shape(rot) != pat:                            # kept by the conjugation by C and by the normal form
            continue
        for c in C_ELEMS:
            z = mul(c, rot, inv(c))
            if nf(z) == nx:
                g = mul(inv(tx), c, inv(P), ty)
                assert nf(mul(g, y, inv(g))) == nf(x)
                return g
    return None

# ------------------------------------------------------------------------------------------- the checks

def report(name, ok):
    print('%s %s' % ('PASS' if ok else 'FAIL', name))
    return ok


def heap(word):
    p = ID
    for c in word:
        p = pmul(p, SX[NAME.index(c)])
    return p


def classes(n):
    out = {}
    for w in itertools.product(NAME, repeat=n):
        w = ''.join(w)
        out.setdefault(nf(ev(w)), w)
    return list(out.values())


def context(u, v):
    h = mul(ev(u), inv(ev(v)))
    m = mul(ev(u[::-1]), inv(ev(v[::-1])))
    return conj(m, h) is not None or conj(m, inv(h)) is not None


def ball(r):
    out = {nf(()): ()}
    frontier = [()]
    for _ in range(r):
        nxt = []
        for g in frontier:
            for c in NAME:
                for e in (ev(c), inv(ev(c))):
                    k = mul(g, e)
                    if nf(k) not in out:
                        out[nf(k)] = k
                        nxt.append(k)
        frontier = nxt
    return list(out.values())


def r1():
    ok = all(nf(ev(p + q * 3)) == nf(ev(q * 3 + r)) for p, q, r in itertools.permutations(NAME))
    ok = ok and nf(ev('x' * 6)) == nf(())
    counts = [len(classes(n)) for n in range(1, 8)]
    return report('R1 the six cube clauses and x^6 = 1 hold; the words of 1 to 7 letters take %s values' % counts,
                  ok and counts == [3, 9, 27, 75, 207, 567, 1551])


def r2():
    b = ball(4)
    w5 = sorted(classes(5))
    missed = 0
    for i in range(0, len(w5) - 1, 2):
        u, v = w5[i], w5[i + 1]
        h, m = mul(ev(u), inv(ev(v))), mul(ev(u[::-1]), inv(ev(v[::-1])))
        if any(nf(mul(g, h, inv(g))) == nf(m) for g in b) and conj(m, h) is None:
            missed += 1
    return report('R2 the test finds a conjugator wherever one of the ball of radius four (%d elements) conjugates, '
                  'at %d pairs of length five' % (len(b), len(range(0, len(w5) - 1, 2))), missed == 0)


def tally(n, separated=True):
    """(pairs, pairs with a context) among the pairs the heap identifies (True) and separates (False); the context is
    decided once per class of pairs under the relabellings, reading backwards and the exchange of the two words, each of
    which keeps the heap and the condition"""
    cl = classes(n)
    index = {nf(ev(w)): i for i, w in enumerate(cl)}
    maps = [[index[nf(ev(''.join(p[NAME.index(c)] for c in (w[::-1] if back else w))))] for w in cl]
            for p in itertools.permutations(NAME) for back in (False, True)]
    hp = [heap(w) for w in cl]
    weight = {}
    for i, j in itertools.combinations(range(len(cl)), 2):
        tied = hp[i] == hp[j]
        if not separated and not tied:
            continue
        key = min((m[i], m[j]) if m[i] < m[j] else (m[j], m[i]) for m in maps)
        weight[key] = weight.get(key, 0) + 1
    out = {True: [0, 0], False: [0, 0]}
    for (i, j), k in weight.items():
        tied = hp[i] == hp[j]
        out[tied][0] += k
        out[tied][1] += k * context(cl[i], cl[j])
    return out


def r3():
    t = tally(3)
    every = {True: [0, 0], False: [0, 0]}
    for u, v in itertools.combinations(classes(3), 2):
        tied = heap(u) == heap(v)
        every[tied][0] += 1
        every[tied][1] += context(u, v)
    return report('R3 length three: the heap identifies %d pairs, a context at %d; it separates %d, a context at %d; '
                  'the same at every pair' % (t[True][0], t[True][1], t[False][0], t[False][1]),
                  t == every == {True: [108, 96], False: [243, 189]})


def r4():
    t = tally(5)
    six = [('xyxyz', 'zyzyx'), ('yzyzx', 'xzxzy'), ('zxzxy', 'yxyxz')]
    six += [(u[::-1], v[::-1]) for u, v in six]
    none = not any(context(u, v) for u, v in six) and all(heap(u) != heap(v) for u, v in six)
    return report('R4 length five: the heap identifies %d pairs, a context at %d; it separates %d, a context at %d; '
                  'at the six pairs of xyxyz ~ zyzyx none' % (t[True][0], t[True][1], t[False][0], t[False][1]),
                  t == {True: [7038, 3294], False: [14283, 4719]} and none)


def r5():
    t = tally(7, separated=False)
    return report('R5 length seven: the heap identifies %d pairs, a context at %d' % (t[True][0], t[True][1]),
                  t[True] == [400158, 64704])


if __name__ == '__main__':
    results = [r1(), r2(), r3(), r4(), r5()]
    print('ALL', all(results))
    sys.exit(0 if all(results) else 1)
