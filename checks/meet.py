"""The spherical shells closed two ways (sec:shells; python3 -I meet.py; standard library only, with
toddcoxeter.py beside it, which enumerates the cosets). B3 = <a, b | aba = bab>, a the leg x, lap = (ab)^3.
Checks, exact (the whole group, n = 2..5; each order is the enumeration's upper bound with the certificate's lower
bound, toddcoxeter.py):
 (1) closed positively, the leg n times tied to the lap (a^n = (ab)^3, Milnor's Gamma(2,3,n)): orders 12, 24, 48, 120,
     each with one involution, the lap; the order and one involution do not name the group (a cyclic group of even
     order has one involution too): the profiles of (1') do, up to the classical identification;
 (2) closed by a neutral (a^n = 1, a shadow): orders 6, 24, 96, 600, the lap of order 1, 2, 4, 10 (Coxeter 1959);
     modulo the square of the lap, 6, 24, 48, 120, with 3, 1, 7, 1 involutions, and at n = 3, 5 the profiles of the
     binary tetrahedral and icosahedral groups: binary only at n = 3, 5;
 (3) modulo the lap both give the rotation groups, of orders 6, 12, 24, 60. The closings to the neutral, x^n = 1
     and the lap or its square tied to 1, are shadows: models in which a row is tied to nothing.
The orders of the elements are read off their permutations of the elements (all cycles of one length), and each group
is checked for its profile, the number of elements of each order:
 (1') the lap has order 2 in the meet groups, and is their one involution; the profiles are those of the binary
     dihedral, tetrahedral, octahedral and icosahedral groups (the identification beyond the counts is classical);
 (2') closed by a neutral: 3, 1, 7, 1 involutions; at n = 3 the profile of the binary tetrahedral group; at n = 5 no
     element of order above 30, so the group of order 600 with one involution is no finite subgroup of SU(2) (such a
     group is cyclic, binary dihedral or binary polyhedral, and one of order 600 has an element of order 300 at
     least: classical, not checked here); so "binary only at n = 3" rests on these counts, not on the order;
 (3') modulo the lap the two closings give one profile, that of D3, A4, S4, A5 (classical beyond the counts).
Sources: Milnor, On the 3-dimensional Brieskorn manifolds M(p,q,r), Ann. of Math. Studies 84 (1975) 175-225, in the
volume https://doi.org/10.1515/9781400881512; Coxeter, Factor groups of the braid group, Proc. Fourth Canadian Math.
Congress (1959) 95-122 (no DOI)."""
import os
import sys
from collections import Counter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from toddcoxeter import w, inv, power, enumerate_cosets, certify, closure, perm, order   # noqa: E402

BRAID = w('sts') + inv(w('tst'))
LAP = w('st') * 3
A = w('s')


def group(rels):
    tab, rels = enumerate_cosets([BRAID] + rels)
    assert certify(tab, rels), 'a table that fails the certificate'
    return tab, len(tab[0]), Counter(order(q) for q in closure(tab))


BINARY = {2: {1: 1, 2: 1, 3: 2, 4: 6, 6: 2},
          3: {1: 1, 2: 1, 3: 8, 4: 6, 6: 8},
          4: {1: 1, 2: 1, 3: 8, 4: 18, 6: 8, 8: 12},
          5: {1: 1, 2: 1, 3: 20, 4: 30, 5: 24, 6: 20, 10: 24}}
ROTATION = {2: {1: 1, 2: 3, 3: 2}, 3: {1: 1, 2: 3, 3: 8}, 4: {1: 1, 2: 9, 3: 8, 4: 6}, 5: {1: 1, 2: 15, 3: 20, 5: 24}}
ok = True
for n, want_meet, want_unit, want_lap, want_sq, want_inv_sq in ((2, 12, 6, 1, 6, 3), (3, 24, 24, 2, 24, 1),
                                                                 (4, 48, 96, 4, 48, 7), (5, 120, 600, 10, 120, 1)):
    tm, om, em = group([power(A, n) + power(LAP, -1)])
    tu, ou, eu = group([power(A, n)])
    _, o2, e2 = group([power(A, n), power(LAP, 2)])
    ok &= n not in (3, 5) or dict(e2) == BINARY[n]
    _, rm, erm = group([power(A, n) + power(LAP, -1), LAP])
    _, ru, eru = group([power(A, n), LAP])
    lap_order = order(perm(tu, LAP))
    meet_lap = order(perm(tm, LAP))
    line = (n, ('meet', om, 'lap order', meet_lap, 'involutions', em[2]), ('unit', ou, 'lap order', lap_order),
            ('unit mod lap^2', o2, 'involutions', e2[2]), ('mod lap', rm, ru))
    print(line)
    print('   element orders: meet', dict(sorted(em.items())), '; mod lap', dict(sorted(erm.items())))
    print('   unit: involutions', eu[2], '; largest order of an element', max(eu))
    ok &= (om == want_meet and em[2] == 1 and ou == want_unit and lap_order == want_lap == ou // ru
           and o2 == want_sq and e2[2] == want_inv_sq and rm == ru == want_meet // 2)
    ok &= meet_lap == 2 == om // rm and dict(em) == BINARY[n]
    ok &= eu[2] == want_inv_sq and (n != 3 or dict(eu) == BINARY[3]) and (n != 5 or max(eu) == 30)
    ok &= dict(erm) == dict(eru) == ROTATION[n]
print('ALL', ok)
sys.exit(0 if ok else 1)
