"""The join in groups of permutations (python3 -I join.py [--full]; standard
library only).

A model here is a triple of permutations read as the three letters, a word read as the product of its letters, the
act [u c w] as the product u c w, and the tie as equality of products. Carry, meet, nest and the two pulls hold in
every group. The join, [u a u] ~ [v b v] and [a a a] ~ [b b b] give u ~ v, is read on the products of words, the
odd products of the letters, which the act keeps; it holds there exactly when the cube map and, at each a, the map
u -> u a u are one to one, which is what is tested.

Checks, exact in each model:
 J1  S3 at its three transpositions: the six cube clauses hold, the products of words are the three transpositions,
     and the join holds there; so S3 holds the eleven lines and the join;
 J2  S5 at x = (1 2 3)(4 5), y = (1 2 4)(3 5), z = (1 2 5)(3 4): the six clauses hold, and the join fails twice:
     xyy and xzz are apart with [xyy x xyy] = [xzz x xzz], and x and xxx are apart with equal cubes;
 J3  Z/2 with the act the sum and the three letters one element: the six clauses hold (each side has four letters
     and the word), and the join fails at u = 0, v = 1, a = b = the letter;
 J4  the cyclic triple: in every group of permutations of 4 and 5 points (6 with --full) whose letters hold the three
     clauses of one rotation orbit, z x^3 = x^3 y, x y^3 = y^3 z, y z^3 = z^3 x, and fail another clause, the join
     fails; the number of such triples is 24 at 4 points and 240 at 5 (2880 at 6).
Exit 1 on a FAIL; the last line is ALL True or ALL False."""
import itertools
import sys

RESULTS = []


def check(name, ok, detail=''):
    RESULTS.append(bool(ok))
    print('%s %s %s' % ('ok  ' if ok else 'FAIL', name, detail))


def perm(n, *cycles):
    p = list(range(n))
    for c in cycles:
        for i in range(len(c)):
            p[c[i] - 1] = c[(i + 1) % len(c)] - 1
    return tuple(p)


def mul(p, q):
    """the product p q: q first, then p"""
    return tuple(p[i] for i in q)


def inv(p):
    r = [0] * len(p)
    for i, v in enumerate(p):
        r[v] = i
    return tuple(r)


def prod(*ps):
    r = tuple(range(len(ps[0])))
    for p in ps:
        r = mul(r, p)
    return r


TAU = {'x': {'y': 'z', 'z': 'y'}, 'y': {'x': 'z', 'z': 'x'}, 'z': {'x': 'y', 'y': 'x'}}


def clauses(L):
    """the six clauses b a^3 = a^3 tau_a(b), by (a, b)"""
    return {(a, b): prod(L[b], L[a], L[a], L[a]) == prod(L[a], L[a], L[a], L[TAU[a][b]])
            for a in 'xyz' for b in TAU[a]}


def word(L, s):
    return prod(*[L[c] for c in s])


def values(L, bound=2000):
    """the products of words: the letters closed under the act, None past the bound. They are the products of an odd
    number of letters: the act of three such products is one, and a product of 2k + 1 letters is the act of the first
    2k - 1, the next letter and the last. So the letters are closed under the products by two letters on the right"""
    pairs = [prod(a, b) for a in L.values() for b in L.values()]
    V = set(L.values())
    todo = list(V)
    while todo:
        v = todo.pop()
        for p in pairs:
            w = mul(v, p)
            if w not in V:
                V.add(w)
                todo.append(w)
                if len(V) > bound:
                    return None
    return V


def join_holds(V):
    cubes = {}
    for u in V:
        c = prod(u, u, u)
        if cubes.setdefault(c, u) != u:
            return False
    for a in V:
        seen = {}
        for u in V:
            if seen.setdefault(prod(u, a, u), u) != u:
                return False
    return True


# J1
S3 = {'x': perm(3, (2, 3)), 'y': perm(3, (1, 3)), 'z': perm(3, (1, 2))}
V3 = values(S3)
check('J1', all(clauses(S3).values()) and len(V3) == 3 and join_holds(V3),
      'clauses hold, %d products of words, join holds' % len(V3))

# J2
S5 = {'x': perm(5, (1, 2, 3), (4, 5)), 'y': perm(5, (1, 2, 4), (3, 5)), 'z': perm(5, (1, 2, 5), (3, 4))}
xyy, xzz, x, xxx = (word(S5, s) for s in ('xyy', 'xzz', 'x', 'xxx'))
check('J2', all(clauses(S5).values()) and xyy != xzz and prod(xyy, x, xyy) == prod(xzz, x, xzz)
      and x != xxx and prod(x, x, x) == prod(xxx, xxx, xxx),
      'clauses hold; [xyy x xyy] = [xzz x xzz], xyy != xzz; x^3 = (xxx)^3, x != xxx')

# J3
check('J3', all((l + 3 * l + w) % 2 == (3 * l + l + w) % 2 for l in (0, 1) for w in (0, 1))
      and (0 + 1 + 0) % 2 == (1 + 1 + 1) % 2 and 0 != 1,
      'Z/2: clauses hold, [0 l 0] = [1 l 1] at l = 1, 0 != 1')

# J4
ORBIT = [('x', 'z'), ('y', 'x'), ('z', 'y')]
EXPECTED = {4: 24, 5: 240, 6: 2880}
for n in ([4, 5, 6] if '--full' in sys.argv else [4, 5]):
    count, held = 0, 0
    for px in itertools.permutations(range(n)):
        c3 = prod(px, px, px)
        for py in itertools.permutations(range(n)):
            pz = prod(c3, py, inv(c3))
            L = {'x': px, 'y': py, 'z': pz}
            if len({px, py, pz}) < 3:
                continue
            c = clauses(L)
            if not all(c[k] for k in ORBIT) or all(c.values()):
                continue
            V = values(L)
            if V is None:
                continue
            count += 1
            held += join_holds(V)
    check('J4 n=%d' % n, count == EXPECTED[n] and held == 0, '%d triples, the join holds in %d' % (count, held))

print('ALL %s' % all(RESULTS))
sys.exit(0 if all(RESULTS) else 1)
