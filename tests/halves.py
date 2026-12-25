"""The two halves of the join at their small instances, over the eleven rules (python3 -I halves.py; standard library
only, with collapse.py and cosets.py beside it).

The palindrome cancellation, [u a u] ~ [v a v] gives u ~ v, at two different letters u, v and a a letter or a word of
three letters: 90 instances. The cube cancellation, [u u u] ~ [v v v] gives u ~ v, at two different letters or two
different words of three letters: 354 instances. Each instance is decided by a derivation or by a model, or by
neither here.

A derivation: the words reading of collapse.py, the eleven rules on the words of odd length to eleven letters with the
hypothesis added, ties u and v; every tie it finds is a derivation over the eleven rules.

A model: three permutations x, y, z holding the six cube clauses, with the letters apart. A group holds the eleven
rules (a word read as its value beside its length), so where the hypothesis holds and u, v are apart the instance has
no derivation. Six models, each tried at the six relabellings of its letters; a permutation is given by the images
of the points 0, 1, 2, ..., and a word's value applies its first letter first:
  M8   x = (4,3,2,7,6,5,1,0), y = (0,5,4,3,7,6,2,1), z = (5,1,3,6,4,7,0,2)
  M14  x = (8,2,13,12,6,3,9,7,11,0,10,4,1,5), y = (1,13,7,4,12,8,6,10,11,9,5,2,0,3), z = (13,6,0,7,5,12,9,10,8,3,1,11,2,4)
  M7   x = (4,3,2,6,5,1,0), y = (0,4,3,6,5,2,1), z = (3,1,4,6,5,0,2)
  M9a  x = (1,0,5,4,3,8,7,6,2), y = (3,2,1,6,5,4,0,8,7), z = (2,4,0,5,7,3,8,1,6)
  M9b  x = (3,7,4,6,2,1,5,0,8), y = (3,5,8,0,2,7,6,4,1), z = (6,5,4,0,8,1,2,7,3)
  M11  x = (1,0,8,6,7,2,10,9,5,3,4), y = (6,2,1,0,7,8,3,10,9,4,5), z = (2,7,0,6,1,8,9,4,10,5,3)
 H1 Each model holds the six cube clauses and x^6 = y^6 = z^6, with the letters apart.
 H2 The palindrome cancellation: a derivation at 81 of the 90 instances, a model at the other 9 (M8 at 3, M14 at 6).
 H3 The cube cancellation: a derivation at 78 of the 354 instances, a model at 192 (M11 at 120, M7 at 33, M9a at 18,
    M9b at 15, M8 at 6), and 84 decided neither way here.
Every instance is counted. The derivation is computed once per class under the relabellings, reading backwards and the
exchange of the two sides, each of which carries the eleven rules. An instance refuted is credited to the first model
in the order of the list above that refutes it: the number refuted does not depend on that order, the tally of each
model does."""
import itertools
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from collapse import Closure   # noqa: E402

LET = 'xyz'
MODELS = {
    'M8': ((4, 3, 2, 7, 6, 5, 1, 0), (0, 5, 4, 3, 7, 6, 2, 1), (5, 1, 3, 6, 4, 7, 0, 2)),
    'M14': ((8, 2, 13, 12, 6, 3, 9, 7, 11, 0, 10, 4, 1, 5), (1, 13, 7, 4, 12, 8, 6, 10, 11, 9, 5, 2, 0, 3),
            (13, 6, 0, 7, 5, 12, 9, 10, 8, 3, 1, 11, 2, 4)),
    'M7': ((4, 3, 2, 6, 5, 1, 0), (0, 4, 3, 6, 5, 2, 1), (3, 1, 4, 6, 5, 0, 2)),
    'M9a': ((1, 0, 5, 4, 3, 8, 7, 6, 2), (3, 2, 1, 6, 5, 4, 0, 8, 7), (2, 4, 0, 5, 7, 3, 8, 1, 6)),
    'M9b': ((3, 7, 4, 6, 2, 1, 5, 0, 8), (3, 5, 8, 0, 2, 7, 6, 4, 1), (6, 5, 4, 0, 8, 1, 2, 7, 3)),
    'M11': ((1, 0, 8, 6, 7, 2, 10, 9, 5, 3, 4), (6, 2, 1, 0, 7, 8, 3, 10, 9, 4, 5), (2, 7, 0, 6, 1, 8, 9, 4, 10, 5, 3)),
}


def report(name, ok):
    print('%s %s' % ('PASS' if ok else 'FAIL', name))
    return ok


def value(model, w):
    n = len(model[0])
    r = tuple(range(n))
    for ch in w:
        p = model[LET.index(ch)]
        r = tuple(p[r[i]] for i in range(n))
    return r


def relabellings(model):
    return [tuple(model[s[i]] for i in range(3)) for s in itertools.permutations(range(3))]


def refuting(hyp, u, v):
    """the name of a model where the hypothesis holds and u, v are apart, or None"""
    for name, model in MODELS.items():
        for m in relabellings(model):
            if value(m, hyp[0]) == value(m, hyp[1]) and value(m, u) != value(m, v):
                return name
    return None


def canon(hyp, u, v):
    best = None
    for p in itertools.permutations(LET):
        t = str.maketrans(LET, ''.join(p))
        for f in (lambda w: w, lambda w: w[::-1]):
            a = (f(hyp[0].translate(t)), f(hyp[1].translate(t)), f(u.translate(t)), f(v.translate(t)))
            for c in (a, (a[1], a[0], a[3], a[2])):
                if best is None or c < best:
                    best = c
    return best


CACHE = {}


def derived(hyp, u, v):
    k = canon(hyp, u, v)
    if k not in CACHE:
        CACHE[k] = any(Closure(lmax, (k[0], k[1]), False, (k[2], k[3])).tied(k[2], k[3])
                       for lmax in (7, 9, 11) if lmax >= len(hyp[0]) + 2)
    return CACHE[k]


def decide(items):
    der, mod, both, tally = 0, 0, 0, {}
    for hyp, u, v in items:
        r = refuting(hyp, u, v)
        if r:
            mod += 1
            tally[r] = tally.get(r, 0) + 1
            both += derived(hyp, u, v) and len(hyp[0]) <= 5
        elif derived(hyp, u, v):
            der += 1
    return der, mod, both, tally


def h1():
    ok = True
    for name, model in MODELS.items():
        clauses = all(value(model, p + q * 3) == value(model, q * 3 + r) for p, q, r in itertools.permutations(LET))
        six = len({value(model, a * 6) for a in LET}) == 1
        apart = len({value(model, a) for a in LET}) == 3
        ok &= clauses and six and apart
    return report('H1 the %d models hold the six cube clauses and the sixth-power relation, with the letters apart'
                  % len(MODELS), ok)


W3 = [''.join(p) for p in itertools.product(LET, repeat=3)]


def h2():
    items = [((u + a + u, v + a + v), u, v) for u, v in itertools.combinations(LET, 2) for a in list(LET) + W3]
    der, mod, both, tally = decide(items)
    return report('H2 the palindrome cancellation: a derivation at %d of the %d instances, a model at %d %s'
                  % (der, len(items), mod, dict(sorted(tally.items()))),
                  len(items) == 90 and der == 81 and mod == 9 and both == 0
                  and tally == {'M8': 3, 'M14': 6})


def h3():
    items = [((u * 3, v * 3), u, v) for u, v in list(itertools.combinations(LET, 2)) + list(itertools.combinations(W3, 2))]
    der, mod, both, tally = decide(items)
    return report('H3 the cube cancellation: a derivation at %d of the %d instances, a model at %d %s, %d decided '
                  'neither way' % (der, len(items), mod, dict(sorted(tally.items())), len(items) - der - mod),
                  len(items) == 354 and der == 78 and mod == 192 and both == 0
                  and tally == {'M11': 120, 'M7': 33, 'M9a': 18, 'M9b': 15, 'M8': 6})


if __name__ == '__main__':
    results = [h1(), h2(), h3()]
    print('ALL', all(results))
    sys.exit(0 if all(results) else 1)
