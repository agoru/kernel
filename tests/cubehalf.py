"""The cube cancellation does not give the palindrome cancellation at equal length (python3 -I cubehalf.py; standard
library only): the finite facts of a model X' that parts the two halves of the join at equal length (the join as in
README.md).

G is the group of Q6, read faithfully as G0 beside the length, G0 = (Z3 * Z3 * Z3) x| S3 with s_a = a^2 and the letter
a sent to (s_a^-1, tau_a). r0 = (xyz)^2 x^-6, N its normal closure, N' the normal closure of r0^2 and of the
commutators of r0 with x^2, y^2, z^2, and X' = G / N'.
 P1 In G: z^-5 yxzyx = x^2 r0 x^-2 and z^-5 xyzxy = z r0 z^-1, and r0 has length 0 and trivial image in S3.
 P2 The three permutations x, y, z of sixteen points below hold the six cube clauses and x^6 = y^6 = z^6 = 1: a map of
    G onto a group of order 1152.
 P3 There r = (xyz)^2 is an involution, r != 1, commuting with x^2, y^2, z^2: the map kills N' and not r0, so r0 is
    not in N'.
 P4 There zzzzz differs from yxzyx and from xyzxy: those words are apart in X'.
The argument that X' holds the eleven rules and the cube cancellation and identifies [u z u] with [v z v] is by
hand; this check gives its finite facts."""
import sys

IDX = {'x': 0, 'y': 1, 'z': 2}
NAMES = 'xyz'
TAU = {'x': (0, 2, 1), 'y': (2, 1, 0), 'z': (1, 0, 2)}


def red(lst):
    out = []
    for g, e in lst:
        e %= 3
        if not e:
            continue
        if out and out[-1][0] == g:
            ne = (out[-1][1] + e) % 3
            out.pop()
            if ne:
                out.append((g, ne))
        else:
            out.append((g, e))
    return tuple(out)


def act(p, w):
    return tuple((NAMES[p[IDX[g]]], e) for g, e in w)


def mul(A, B):
    (w1, p1, n1), (w2, p2, n2) = A, B
    return (red(list(w1) + list(act(p1, w2))), tuple(p1[p2[i]] for i in range(3)), n1 + n2)


def inv(A):
    w, p, n = A
    pinv = [0, 0, 0]
    for i in range(3):
        pinv[p[i]] = i
    pinv = tuple(pinv)
    return (act(pinv, tuple((g, -e % 3) for g, e in reversed(w))), pinv, -n)


ONE = ((), (0, 1, 2), 0)
LET = {a: (((a, 2),), TAU[a], 1) for a in 'xyz'}


def ev(word):
    g = ONE
    for c in word:
        g = mul(g, LET[c])
    return g


def prod(*xs):
    g = ONE
    for x in xs:
        g = mul(g, x)
    return g


ok = True


def check(name, c):
    global ok
    ok = ok and c
    print('%s %s' % ('PASS' if c else 'FAIL', name))


SWAP = {'x': {'y': 'z', 'z': 'y'}, 'y': {'x': 'z', 'z': 'x'}, 'z': {'x': 'y', 'y': 'x'}}
check('P0 the model holds the six cube clauses',
      all(ev(b + a * 3) == ev(a * 3 + SWAP[a][b]) for a in 'xyz' for b in 'xyz' if a != b))
L = ev('x' * 6)
check('P0 L = x^6 = y^6 = z^6 is central', ev('y' * 6) == L == ev('z' * 6) and
      all(mul(L, LET[a]) == mul(LET[a], L) for a in 'xyz'))
r0 = mul(ev('xyzxyz'), inv(L))
x2 = ev('xx')
z = LET['z']
check('P1 z^-5 yxzyx = x^2 r0 x^-2', mul(inv(ev('zzzzz')), ev('yxzyx')) == prod(x2, r0, inv(x2)))
check('P1 z^-5 xyzxy = z r0 z^-1', mul(inv(ev('zzzzz')), ev('xyzxy')) == prod(z, r0, inv(z)))
check('P1 r0 has length 0 and trivial image in S3', r0[2] == 0 and r0[1] == (0, 1, 2))
check('P1 z zzzzz = L', ev('z' * 6) == L)


def perm(cycles, n=16):
    p = list(range(n))
    for c in cycles:
        for i, a in enumerate(c):
            p[a] = c[(i + 1) % len(c)]
    return tuple(p)


def sh(cs):
    return [tuple(a - 9 for a in c) for c in cs]


PX = perm(sh([(9, 17), (10, 18), (11, 19, 12, 20, 13, 21), (14, 22, 16, 24, 15, 23)]))
PY = perm(sh([(9, 18, 16, 19, 11, 23), (10, 17, 12, 22, 14, 21), (13, 24), (15, 20)]))
PZ = perm(sh([(9, 21, 15, 24, 12, 18), (10, 23, 13, 20, 16, 17), (11, 22), (14, 19)]))
PID = tuple(range(16))
PL = {'x': PX, 'y': PY, 'z': PZ}


def pmul(p, q):
    return tuple(q[p[i]] for i in range(16))


def pev(w):
    g = PID
    for c in w:
        g = pmul(g, PL[c])
    return g


def pinv(p):
    r = [0] * 16
    for i, a in enumerate(p):
        r[a] = i
    return tuple(r)


check('P2 the six cube clauses on sixteen points',
      all(pev(b + a * 3) == pev(a * 3 + SWAP[a][b]) for a in 'xyz' for b in 'xyz' if a != b))
check('P2 x^6 = y^6 = z^6 = 1', all(pev(a * 6) == PID for a in 'xyz'))
seen, frontier = {PID}, [PID]
while frontier:
    nxt = []
    for g in frontier:
        for s in (PX, PY, PZ):
            h = pmul(g, s)
            if h not in seen:
                seen.add(h)
                nxt.append(h)
    frontier = nxt
check('P2 the image has 1152 elements', len(seen) == 1152)
r = pev('xyzxyz')
check('P3 r = (xyz)^2 is an involution, r != 1', r != PID and pmul(r, r) == PID)
check('P3 r commutes with x^2, y^2, z^2', all(pmul(r, pev(a * 2)) == pmul(pev(a * 2), r) for a in 'xyz'))
check('P4 zzzzz differs from yxzyx and from xyzxy there',
      pev('zzzzz') != pev('yxzyx') and pev('zzzzz') != pev('xyzxy'))
print('ALL %s' % ok)
sys.exit(0 if ok else 1)
