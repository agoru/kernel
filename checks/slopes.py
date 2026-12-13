"""Every closing x^a ~ lap^b as the filling of one slope of the trefoil's boundary, an orbifold filling where the
slope is not primitive (python3 -I slopes.py; standard library only, with toddcoxeter.py beside it).

B3 = <s, t | sts = tst> is the group of fractions of M (x = s, y = t, z = s^-1 t s, d = yx = ts, lap = d^3 =
(st)^3, central). The closing x^a ~ lap^b, read in the group, is the quotient G(a, b) = B3 / <<s^a lap^-b>>.
Checks, exact, by coset enumeration on the trivial subgroup (toddcoxeter.py), for a = 2..5 and b = 0..3:
  S1  the group order |G(a, b)| = 24 a |a - 6b| / (6 - a)^2;
  S2  the order of the lap in G(a, b) = 2 |a - 6b| / (6 - a), read off the lap's permutation of the elements;
  S3  the base, B3 / <<s^a, lap>>, enumerated on its own, of order 12 a / (6 - a) (the triangle group (2, 3, a)
      [classical]), and |G(a, b)| = base x order of the lap (the lap's cyclic group is the kernel onto the base);
  S4  one filling: with the meridian mu = s and the longitude lambda = lap s^-6, the relator mu^(a-6b) lambda^-b,
      written as its own word, gives the same order, and each of the two relators holds at every element of the
      other's group, so the two normal closures are one: the closing depends on (a - 6b, -b) alone, a slope when
      gcd(a, b) = 1 and an orbifold filling of the primitive slope when gcd(a, b) > 1;
  S5  [arithmetic: S1 to S3 written as formulas] the three values in the Seifert invariants: with the base's
      chi = (6 - a) / (6a) and |e| = |a - 6b| / (6a), |G| = 4|e| / chi^2, the lap's order 2|e| / chi, the base
      2 / chi.
Each order is the enumeration's upper bound (toddcoxeter.enumerate_cosets) met by the certificate's lower bound
(toddcoxeter.certify: the table complete, each entry's inverse the entry back, every relator returning at every
element, the action regular). b = 0 is the closing by a neutral, a shadow (README, Conventions), read here only as a
model. Exit 1 on a FAIL; the last line is ALL True or ALL False."""
import os
import sys
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from toddcoxeter import w, inv, power, reduce, enumerate_cosets, certify, perm, order   # noqa: E402

RESULTS = []


def check(name, ok, info=''):
    RESULTS.append(bool(ok))
    print(('PASS ' if ok else 'FAIL ') + name + ((': ' + str(info)) if info != '' else ''))


BRAID = w('sts') + inv(w('tst'))
LAP = w('st') * 3
MU = w('s')
LAMBDA = LAP + power(MU, -6)


def closing(a, b):
    return power(MU, a) + (power(LAP, -b) if b else [])


def slope(a, b):
    return power(MU, a - 6 * b) + (power(LAMBDA, -b) if b else [])


base = {}
for a in range(2, 6):
    tab, rels = enumerate_cosets([BRAID, power(MU, a), LAP])
    base[a] = len(tab[0])
    check('S3 the base B3/<<s^%d, lap>> has 12a/(6-a) = %d elements' % (a, 12 * a // (6 - a)),
          certify(tab, rels) and base[a] * (6 - a) == 12 * a, base[a])
print('    %-6s %-8s %-10s %-10s %-10s %-12s' % ('(a,b)', 'order', 'predicted', 'lap order', 'predicted',
                                                 'slope order'))
for a in range(2, 6):
    for b in range(0, 4):
        tab, rels = enumerate_cosets([BRAID, closing(a, b)])
        n = len(tab[0])
        cert = certify(tab, rels)
        lap = order(perm(tab, LAP))
        tab2, rels2 = enumerate_cosets([BRAID, slope(a, b)])
        n2 = len(tab2[0])
        cert2 = certify(tab2, rels2)
        cross = certify(tab, rels + [reduce(slope(a, b))]) and certify(tab2, rels2 + [reduce(closing(a, b))])
        d = abs(a - 6 * b)
        po, pl = Fraction(24 * a * d, (6 - a) ** 2), Fraction(2 * d, 6 - a)
        print('    %-6s %-8d %-10s %-10d %-10s %-12d' % ((a, b), n, po, lap, pl, n2))
        check('S1 |G(%d,%d)| = 24a|a-6b|/(6-a)^2' % (a, b), cert and n == po, n)
        check('S2 the lap in G(%d,%d) has order 2|a-6b|/(6-a)' % (a, b), lap == pl, lap)
        check('S3 |G(%d,%d)| = base x order of the lap' % (a, b), n == base[a] * lap)
        lhs = ('x^%d = 1 (a shadow)' % a) if b == 0 else ('x^%d ~ lap^%d' % (a, b))
        check('S4 %s and mu^%d lambda^%d: one order, one normal closure' % (lhs, a - 6 * b, -b),
              cert2 and n2 == n and cross)
        chi, e = Fraction(6 - a, 6 * a), Fraction(d, 6 * a)
        check('S5 [arithmetic] G(%d,%d): |G| = 4|e|/chi^2, lap order 2|e|/chi, base 2/chi (chi = %s, |e| = %s)' % (a, b, chi, e),
              n == 4 * e / chi ** 2 and lap == 2 * e / chi and base[a] == 2 / chi)

ok = all(RESULTS)
print('ALL', ok)
sys.exit(0 if ok else 1)
