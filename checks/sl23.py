# The group of prop:unitclosing (4) at n = 3, checked against the quotient of the braid group of three strands by
# the cubes of its generators: G = < a, b | a b a = b a b, a^3 = 1 >.
#   (1) G has 24 elements: coset enumeration (Todd-Coxeter) on the trivial subgroup, run to its end.
#   (2) In SL2(F3), the 24 matrices of determinant one over the residues of 3, every pair (A, B) of matrices with
#       A B A = B A B and A^3 = 1, A != B, generates all 24; there are such pairs. So G maps onto SL2(F3), and the
#       two have 24 elements: G is SL2(F3).
#   (3) The same for the 24 unit quaternions of Hurwitz, the binary tetrahedral group 2T: G is 2T.
#   (4) Controls: with a^4 = 1 or a^5 = 1 in place of a^3 = 1 the enumeration gives 96 and 600, so it is not fixed
#       at 24.
# a^3 = 1 (and a^4, a^5 = 1) ties a row to nothing: these groups are shadows, read here only as models.
# Every statement is over all the pairs; no pair is picked. Exit 1 on a failure.
# Run: python3 -I checks/sl23.py
from fractions import Fraction
from itertools import product
import sys

FAIL = []


def ok(cond, msg):
    print(('PASS ' if cond else 'FAIL ') + msg)
    if not cond:
        FAIL.append(msg)


def todd_coxeter(gens, rels):
    """the number of cosets of the trivial subgroup; gens are letters, their inverses the upper-case letters"""
    inv = {g: g.upper() for g in gens}
    inv.update({g.upper(): g for g in gens})
    letters = list(inv)
    table = [dict()]
    parent = [0]

    def find(c):
        while parent[c] != c:
            parent[c] = parent[parent[c]]
            c = parent[c]
        return c

    def define(c, g):
        n = len(table)
        table.append(dict())
        parent.append(n)
        table[c][g] = n
        table[n][inv[g]] = c
        return n

    def coincide(c, d):
        queue = [(c, d)]
        while queue:
            c, d = queue.pop()
            c, d = find(c), find(d)
            if c == d:
                continue
            if c > d:
                c, d = d, c
            parent[d] = c
            for g, e in list(table[d].items()):
                e = find(e)
                del table[d][g]
                if table[e].get(inv[g]) == d:
                    del table[e][inv[g]]
                f = table[c].get(g)
                if f is None:
                    table[c][g] = e
                    table[e][inv[g]] = c
                else:
                    queue.append((f, e))

    def scan_and_fill(c, rel):
        while True:
            if find(c) != c:
                return
            f, i = c, 0
            b, j = c, len(rel) - 1
            while i <= j and rel[i] in table[f]:
                f = find(table[f][rel[i]]); i += 1
            if i > j:
                if f != c:
                    coincide(f, c)
                return
            while j >= i and inv[rel[j]] in table[b]:
                b = find(table[b][inv[rel[j]]]); j -= 1
            if j < i:
                coincide(f, b)
                return
            if i == j:
                table[f][rel[i]] = b
                table[b][inv[rel[i]]] = f
                return
            define(f, rel[i])

    c = 0
    while c < len(table):
        if find(c) == c:
            for rel in rels:
                scan_and_fill(c, rel)
                if find(c) != c:
                    break
            if find(c) == c:
                for g in letters:
                    if g not in table[c]:
                        define(c, g)
        c += 1
    live = [c for c in range(len(table)) if find(c) == c]
    for c in live:
        assert all(g in table[c] for g in letters), 'incomplete table'
    return len(live)


BRAID = 'abaBAB'
ok(todd_coxeter('ab', [BRAID, 'aaa']) == 24, '(1) <a, b | aba = bab, a^3> has 24 elements')
ok(todd_coxeter('ab', [BRAID, 'aaaa']) == 96, '(4) control: <a, b | aba = bab, a^4> has 96 elements')
ok(todd_coxeter('ab', [BRAID, 'aaaaa']) == 600, '(4) control: <a, b | aba = bab, a^5> has 600 elements')


def closure(gs, mul, one):
    seen = {one}
    frontier = [one]
    while frontier:
        new = []
        for g in frontier:
            for s in gs:
                h = mul(g, s)
                if h not in seen:
                    seen.add(h)
                    new.append(h)
        frontier = new
    return seen


def pairs_check(name, elems, mul, one):
    good, total = 0, 0
    for A, B in product(elems, repeat=2):
        if A == B or mul(mul(A, A), A) != one:
            continue
        if mul(mul(A, B), A) != mul(mul(B, A), B):
            continue
        total += 1
        if len(closure([A, B], mul, one)) == 24:
            good += 1
    ok(total > 0 and good == total, f'{name}: {total} pairs with ABA = BAB, A^3 = 1, A != B; each generates all 24')


# SL2(F3)
def mmul(P, Q):
    (a, b), (c, d) = P
    (e, f), (g, h) = Q
    return ((a * e + b * g) % 3, (a * f + b * h) % 3), ((c * e + d * g) % 3, (c * f + d * h) % 3)


SL = [((a, b), (c, d)) for a, b, c, d in product(range(3), repeat=4) if (a * d - b * c) % 3 == 1]
ok(len(SL) == 24, 'SL2(F3) has 24 matrices')
I2 = ((1, 0), (0, 1))
pairs_check('(2) SL2(F3)', SL, mmul, I2)


# the Hurwitz units: (+-1, 0, 0, 0) and its places, and (+-1/2, +-1/2, +-1/2, +-1/2)
def qmul(p, q):
    a1, b1, c1, d1 = p
    a2, b2, c2, d2 = q
    return (a1 * a2 - b1 * b2 - c1 * c2 - d1 * d2, a1 * b2 + b1 * a2 + c1 * d2 - d1 * c2,
            a1 * c2 - b1 * d2 + c1 * a2 + d1 * b2, a1 * d2 + b1 * c2 - c1 * b2 + d1 * a2)


h = Fraction(1, 2)
UNITS = [tuple(s if k == i else 0 for k in range(4)) for i in range(4) for s in (1, -1)]
UNITS += [tuple(s) for s in product((h, -h), repeat=4)]
UNITS = [tuple(Fraction(x) for x in u) for u in UNITS]
ONE = (Fraction(1), Fraction(0), Fraction(0), Fraction(0))
ok(len(set(UNITS)) == 24 and all(qmul(p, q) in set(UNITS) for p in UNITS for q in UNITS),
   'the 24 Hurwitz units are closed under products')
pairs_check('(3) 2T', UNITS, qmul, ONE)

print(f'{len(FAIL)} FAILED' if FAIL else 'no FAIL')
print('ALL', not FAIL)
sys.exit(1 if FAIL else 0)
