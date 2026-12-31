"""Small models of the eleven rules, read beside the length or with the letters tied (python3 -I lengths.py; standard
library only).

A model here is a set of values with a ternary operation [u c w] and the three letters as constants; a word takes the
value of its letters. In a group, [u c w] = u c w; there compatibility, the Euclidean rule, associativity and the two
cancellations hold, and the six cube clauses b aaa = aaa tau_a(b) are checked. A rule on all values holds on the values
of the closed words, which are among them.
 P1 In Z11 x| Z5 ((a, b)(c, d) = (a + 3^b c, b + d), 3 of order 5 modulo 11) with the three letters all (0, 1), the
    eleven rules hold at every value, and the cube map is one to one; L = x^6 commutes with each letter and not with
    the value (1, 0), and the centre is trivial.
 P2 The group of the six cube clauses with x = y^3 added has order 2, and with x = y^5 order 4 (coset enumeration
    with its certificate); in each the three letters are one element. The certificate refuses the table of order 4
    for the relators of x = y^3.
 P3 The heap beside the length modulo m: a word read as the product of the transpositions of its letters (the
    transposition of the two other letters at each letter) and its length modulo m, the letters apart. For m = 1 to 24,
    cube roots are unique ([u u u] = [v v v] gives u = v) exactly when 3 does not divide m; at one length (u and v of
    one length modulo m) they are unique at every m.
 P4 At m = 4 the heap fails the rule of one square under a common tail, [a b [a b w]] = [c d [c d w]] gives
    [a b w] = [c d w], with the clauses held and the letters apart.
Exit 1 on a FAIL; the last line is ALL True or ALL False."""
import itertools
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cosets import enumerate_cosets, certify, word, trace   # noqa: E402

RESULTS = []


def check(name, ok, detail=''):
    RESULTS.append(bool(ok))
    print('%s %s%s' % ('PASS' if ok else 'FAIL', name, (': ' + detail) if detail else ''))


def closure(letters, act):
    vals = set(letters)
    while True:
        new = {act(a, b, c) for a in vals for b in vals for c in vals} - vals
        if not new:
            return vals
        vals |= new


# P1 ---------------------------------------------------------------------------------------------------------------
def m55(g, h):
    return ((g[0] + pow(3, g[1], 11) * h[0]) % 11, (g[1] + h[1]) % 5)


E55 = [(a, b) for a in range(11) for b in range(5)]
ONE55 = (0, 0)
S = (0, 1)


def p55(g, k):
    r = ONE55
    for _ in range(k):
        r = m55(r, g)
    return r


group = (all(m55(m55(a, b), c) == m55(a, m55(b, c)) for a in E55 for b in E55 for c in E55)
         and all(len({m55(g, h) for h in E55}) == 55 for g in E55))   # the clauses: S S^3 = S^3 S, the letters one
cube_one = len({p55(g, 3) for g in E55}) == 55
lap = p55(S, 6)
centre = [g for g in E55 if all(m55(g, h) == m55(h, g) for h in E55)]
check('P1 Z11 x| Z5, letters (0, 1): a group (so the clauses, the letters being one), the cube map one to one',
      group and cube_one)
check('P1 L commutes with the letter (0, 1) and not with (1, 0); the centre is trivial',
      m55(lap, S) == m55(S, lap) and m55(lap, (1, 0)) != m55((1, 0), lap) and centre == [ONE55],
      'L = %s' % (lap,))

# P2 ---------------------------------------------------------------------------------------------------------------
N = 'xyz'
CLAUSES = [word(N[p] + N[q] * 3 + N[r].upper() + N[q].upper() * 3, N) for p, q, r in itertools.permutations(range(3))]
TABLES = {}
for extra, expect in (('xYYY', 2), ('xYYYYY', 4)):
    rels = CLAUSES + [word(extra, N)]
    tab = TABLES[extra] = enumerate_cosets(3, rels)
    ok = certify(tab, rels) and len(tab) == expect
    letters = {trace(tab, 0, word(a, N)) for a in N}
    check('P2 the clauses with %s = 1: order %d, the letters one element' % (extra, expect),
          ok and len(letters) == 1, 'order %d' % len(tab))
check('P2 the certificate refuses the table of order 4 for x = y^3 (there x Y^3 does not return)',
      not certify(TABLES['xYYYYY'], CLAUSES + [word('xYYY', N)]))

# P3, P4 -----------------------------------------------------------------------------------------------------------
def tr(a):
    s = [0, 1, 2]
    b, c = [i for i in range(3) if i != a]
    s[b], s[c] = c, b
    return tuple(s)


def pm(s, t):
    return (s[t[0]], s[t[1]], s[t[2]])


def heap_model(m):
    act = lambda a, b, c: (pm(pm(a[0], b[0]), c[0]), (a[1] + b[1] + c[1]) % m)
    letters = [(tr(a), 1 % m) for a in range(3)]
    return closure(letters, act), act, letters


cube_at, one_len = [], True
for m in range(1, 25):
    vals, act, letters = heap_model(m)
    V = sorted(vals)
    cube = all(not (act(u, u, u) == act(v, v, v) and u != v) for u in V for v in V)
    cube1 = all(not (act(u, u, u) == act(v, v, v) and u != v) for u in V for v in V if u[1] == v[1])
    one_len &= cube1
    if cube:
        cube_at.append(m)
check('P3 the heap beside the length modulo m: cube roots are unique exactly where 3 does not divide m',
      cube_at == [m for m in range(1, 25) if m % 3])
check('P3 at one length they are unique at every m = 1 to 24', one_len)

vals, act, letters = heap_model(4)
V = sorted(vals)
clause_ok = all(act(letters[p], letters[q], act(letters[q], letters[q], letters[q])) ==
                act(letters[q], letters[q], act(letters[q], letters[r], letters[q]))
                for p, q, r in itertools.permutations(range(3)))
mul2 = lambda a, b: (pm(a[0], b[0]), (a[1] + b[1]) % 4)
pairs = {}
for a in V:
    for b in V:
        pairs.setdefault(mul2(a, b), (a, b))
square_rule = all(not (mul2(mul2(p, p), w) == mul2(mul2(q, q), w) and mul2(p, w) != mul2(q, w))
                  for p in pairs for q in pairs for w in V)
check('P4 at m = 4: the clauses hold, the letters are apart, and the rule of one square under a common tail fails',
      clause_ok and len(set(letters)) == 3 and not square_rule)

ok = all(RESULTS)
print('ALL', ok)
sys.exit(0 if ok else 1)
