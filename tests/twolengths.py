"""Added congruences between words of two lengths, one, three or five letters each (python3 -I twolengths.py; standard
library, with cosets.py beside it).

S3 is read with each letter as a transposition. Of the congruences u ~ v of two words of two of the lengths 1, 3, 5, it
keeps 4,914 apart and holds 2,457. The rules with u ~ v as a premise derive the equalities of the group of Q6 modulo
u v^-1 (the group reading), with no relation on L = x^6 added, since u ~ v need not keep the length. So a derivation of
x ~ y and x ~ z is read on the coset table of the trivial subgroup, which is certified. One pair is read for each orbit
under the six relabellings and reading both words backwards.
 T1 Of the 4,914, 4,824 make the three letters congruent. At 84 the group is finite with the letters apart, of order 240
    at 48, 672 at 6 and 1344 at 30. At the six of the orbit of xxx ~ yzyzy the enumeration is not complete at 60,000
    rows, and three permutations of five points hold the six cube clauses and the congruence, all different.
 T2 At all 7,371 the congruence read backwards is derived: on the table, or, at the six, because both words are
    palindromes.
Exit 1 on a FAIL; the last line is ALL True or ALL False."""
import os
import sys
from collections import Counter
from itertools import combinations, permutations, product

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cosets import certify, enumerate_cosets, inverse, word  # noqa: E402

RELABEL = [str.maketrans('xyz', ''.join(p)) for p in permutations('xyz')]
CLAUSES = [(b + a * 3, a * 3 + c) for a, b, c in permutations('xyz')]
S3 = {'x': (0, 2, 1), 'y': (2, 1, 0), 'z': (1, 0, 2)}


def value(act, w):
    """the product of the permutations of the letters of w"""
    r = tuple(range(len(act['x'])))
    for a in w:
        r = tuple(r[i] for i in act[a])
    return r


def relator(u, v):
    return word(u, 'xyz') + inverse(word(v, 'xyz'))


def table(u, v, limit=60000):
    """the group of Q6 modulo u ~ v on itself, certified; None when the enumeration does not end within the limit"""
    rels = [relator(*c) for c in CLAUSES + [('xxxxxx', 'yyyyyy'), ('yyyyyy', 'zzzzzz'), (u, v)]]
    try:
        tab = enumerate_cosets(3, rels, (), limit)
    except RuntimeError:
        return None
    if not certify(tab, rels, []):
        raise ValueError((u, v))
    return tab


def equal(tab, u, v):
    c = 0
    for a in relator(u, v):
        c = tab[c][a]
    return c == 0


def main():
    ok = True

    def say(text, good):
        nonlocal ok
        ok &= bool(good)
        print('PASS' if good else 'FAIL', text)

    words = [''.join(p) for n in (1, 3, 5) for p in product('xyz', repeat=n)]
    seen, tied, held, mirror, finite, left = set(), 0, 0, 0, Counter(), []
    for u, v in combinations(words, 2):
        if len(u) == len(v) or (u, v) in seen:
            continue
        orbit = {(s, t) for m in RELABEL for s, t in [(u.translate(m), v.translate(m))]}
        orbit |= {(s[::-1], t[::-1]) for s, t in orbit}
        seen |= orbit
        n, apart = len(orbit), value(S3, u) != value(S3, v)
        held += n * (not apart)
        tab = table(u, v)
        if tab is None:
            left.append((u, v, n, apart))
            mirror += n * (u == u[::-1] and v == v[::-1])
            continue
        mirror += n * equal(tab, u[::-1], v[::-1])
        if equal(tab, 'x', 'y') and equal(tab, 'x', 'z'):
            tied += n * apart
        elif apart:
            finite[len(tab)] += n
    points = [p for p in permutations(range(5))
              if [value({'x': p}, 'x' * k) == tuple(range(5)) for k in (2, 3, 6)] == [False, False, True]]
    model = next((d for t in permutations(points, 3) for d in [dict(zip('xyz', t))]
                  if all(value(d, p) == value(d, q) for p, q in CLAUSES + [('xxx', 'yzyzy')])), None)
    say('T1 of %d congruences across two lengths that S3 keeps apart, %d tie the letters, %s have a finite group by order, '
        'and at %s three permutations of five points hold it: %s' % (
            len(seen) - held, tied, dict(sorted(finite.items())), left, model),
        (len(seen), held, tied) == (7371, 2457, 4824) and finite == {240: 48, 672: 6, 1344: 30}
        and left == [('xxx', 'yzyzy', 6, True)] and model)
    say('T2 the congruence read backwards is derived at %d of %d' % (mirror, len(seen)), mirror == len(seen))
    print('ALL', ok)
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
