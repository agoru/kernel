"""Small models of the eleven rules and the join, read beside the length or with the letters tied (python3 -I lengths.py;
standard library only).

A model here is a set of values with a ternary operation [u c w] and the three letters as constants; a word takes the
value of its letters. In a group, [u c w] = u c w; there compatibility, the Euclidean rule, associativity and the two
cancellations hold, and the six cube clauses b aaa = aaa tau_a(b) are checked. The join is checked on the values as
the rule states it: [u a u] = [v b v] and [a a a] = [b b b] give u = v. A rule on all values holds on the values of
the closed words, which are among them.
 P1 In Z11 x| Z5 ((a, b)(c, d) = (a + 3^b c, b + d), 3 of order 5 modulo 11) with the three letters all (0, 1), the
    eleven rules and the join hold at every value: the clauses, and the join (the cube map and each map u -> u a u one to one);
    L = x^6 commutes with each letter and not with the value (1, 0), and the centre is trivial.
 P2 The group of the six cube clauses with x = y^3 added has order 2, and with x = y^5 order 4 (coset enumeration
    with its certificate); in each the three letters are one element. The certificate refuses the table of order 4
    for the relators of x = y^3.
 P3 The words read as their length modulo M, the letters one value (the sum of the places): the eleven rules
    hold for every M by arithmetic (a sum is associative, and a translation modulo M is one to one), and
    the join holds exactly when neither 3 nor 4 divides M, for M = 1 to 36.
 P4 The heap beside the length modulo m: a word read as the product of the transpositions of its letters (the
    transposition of the two other letters at each letter) and its length modulo m, the letters apart. For m = 1 to
    24: the cube cancellation ([u u u] = [v v v] gives u = v) holds exactly when 3 does not divide m, the
    cancellation of palindromes ([u a u] = [v a v] gives u = v) exactly when 4 does not divide m; at one length
    (u and v of one length modulo m) both hold at every m.
 P5 At m = 4 the heap holds the cube cancellation and fails the cancellation of palindromes and the rule of one square
    under a common tail, [a b [a b w]] = [c d [c d w]] gives [a b w] = [c d w].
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


def note(name, value):
    """arithmetic that cannot fail, printed and kept out of ALL"""
    print('NOTE [arithmetic] ' + name + ': ' + str(value))


def closure(letters, act):
    vals = set(letters)
    while True:
        new = {act(a, b, c) for a in vals for b in vals for c in vals} - vals
        if not new:
            return vals
        vals |= new


def join_holds(vals, act):
    cubes = {}
    for a in vals:
        cubes.setdefault(act(a, a, a), []).append(a)
    for group in cubes.values():
        for a in group:
            for b in group:
                seen = {}
                for u in vals:
                    seen[act(u, a, u)] = u
                for v in vals:
                    k = act(v, b, v)
                    if k in seen and seen[k] != v:
                        return False
    return True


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


act55 = lambda u, c, w: m55(m55(u, c), w)
group = (all(m55(m55(a, b), c) == m55(a, m55(b, c)) for a in E55 for b in E55 for c in E55)
         and all(len({m55(g, h) for h in E55}) == 55 for g in E55))   # the clauses: S S^3 = S^3 S, the letters one
cube_one = len({p55(g, 3) for g in E55}) == 55
pal_one = all(len({act55(u, a, u) for u in E55}) == 55 for a in E55)
lap = p55(S, 6)
centre = [g for g in E55 if all(m55(g, h) == m55(h, g) for h in E55)]
check('P1 Z11 x| Z5, letters (0, 1): a group (so the clauses, the letters being one), cube map and u -> u a u '
      'one to one, the join on all 55 values', group and cube_one and pal_one and join_holds(E55, act55))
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

# P3 ---------------------------------------------------------------------------------------------------------------
def cancels(vals, M):
    act = lambda a, b, c: (a + b + c) % M
    return all(len({act(a, b, u) for u in vals}) == len(vals) and len({act(u, a, b) for u in vals}) == len(vals)
               for a in vals for b in vals)


join_at, eleven = [], True
for M in range(1, 37):
    vals = closure([1 % M], lambda a, b, c: (a + b + c) % M)
    eleven &= cancels(vals, M)
    if join_holds(vals, lambda a, b, c: (a + b + c) % M):
        join_at.append(M)
note('P3 lengths modulo M (a sum, so associative, the clauses trivial; a translation modulo M one to one, so the two '
     'cancellations), M = 1 to 36', eleven)
check('P3 the join holds exactly where neither 3 nor 4 divides M, M = 1 to 36',
      join_at == [M for M in range(1, 37) if M % 3 and M % 4], 'holds at %s' % join_at)

# P4, P5 -----------------------------------------------------------------------------------------------------------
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


cube_at, pal_at, one_len = [], [], True
for m in range(1, 25):
    vals, act, letters = heap_model(m)
    V = sorted(vals)
    cube = all(not (act(u, u, u) == act(v, v, v) and u != v) for u in V for v in V)
    pal = all(not (act(u, a, u) == act(v, a, v) and u != v) for u in V for v in V for a in V)
    cube1 = all(not (act(u, u, u) == act(v, v, v) and u != v) for u in V for v in V if u[1] == v[1])
    pal1 = all(not (act(u, a, u) == act(v, a, v) and u != v) for u in V for v in V for a in V if u[1] == v[1])
    one_len &= cube1 and pal1
    if cube:
        cube_at.append(m)
    if pal:
        pal_at.append(m)
check('P4 the heap beside the length modulo m: the cube cancellation holds exactly where 3 does not divide m',
      cube_at == [m for m in range(1, 25) if m % 3])
check('P4 the cancellation of palindromes holds exactly where 4 does not divide m',
      pal_at == [m for m in range(1, 25) if m % 4])
check('P4 at one length both hold at every m = 1 to 24', one_len)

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
check('P5 at m = 4: the clauses hold, the letters are apart, the cube cancellation holds, the cancellation of '
      'palindromes and the rule of one square under a common tail fail',
      clause_ok and len(set(letters)) == 3 and 4 in cube_at and 4 not in pal_at and not square_rule)

ok = all(RESULTS)
print('ALL', ok)
sys.exit(0 if ok else 1)
