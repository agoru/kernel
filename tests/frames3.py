"""Substitutions of three words of three letters: when the six clauses at one force it to collapse, to one word, or
to the cubes (python3 -I frames3.py; standard library only, with collapse.py and cosets.py beside it).

A substitution puts three words u_x, u_y, u_z of one length in the places of the letters; its six clauses are
u_p u_q^3 = u_q^3 u_r for every ordering (p, q, r) of the letters. One is taken in each orbit of the relabellings of the
letters inside the words and the permutations of the three places: 619 at length three (each written by the first triple
of its orbit, the words in the order x < y < z). Its six clauses hold in G0 (the group of Q6 modulo L, cosets.py) exactly
at the solutions.

The group reading: Q_u = H / << the six clauses at u >>, H the group of Q6 with L tied to 1, is the largest group model
of the eleven rules with these clauses. It is enumerated over the cosets of <x>, which has order six there since
every relator keeps the length modulo 6, up to 67,000 cosets; a closed table is certified, and Q_u is then read off it
whole (an element is its coset of <x> and its length modulo 6), certified, and read as a regular group. Each closed
substitution is put in the first of: the letters tied (a collapse, Q_u of order 6); one word (u_x = u_y = u_z in Q_u);
conjugate to the cubes (an element g with g u_a = a^3 g at each letter a); or neither, where Q_u refutes that
three words at which the six clauses hold are one word or conjugate to the cubes: a finite model of the eleven rules
with the six clauses, the letters apart, the three words not one word and not conjugate to the cubes.
 F1 619 substitutions: 6 are solutions (the 5 of the form (u, u, u) at words u of one orbit and the cubes), none of
    which closes; 122 have two equal words, the five (u, u, u) among them.
 F2 Of the 496 others, three different words and no solution: 271 collapse, 19 are one word, 83 are conjugate
    to the cubes, 33 are neither (Q_u of orders 54, 162, 2016, 4374), and 90 do not close below the limit.
 F3 At 12 of these 90 another finite model with the six clauses gives neither: at 8 one of two groups, at a
    relabelling of the substitution, that of order 162 in which the square of each word of three letters is 1 and that
    of order 54 in which yxy = zzz; at 4 the group that three permutations generate. So 45 of the 496 are refuted. Of the 78 left,
    closure.c frames derives 59 within 15 letters and closure.c wider 11 more within 17 or 19; the last 8, KEPT below,
    are decided by no program here."""
import itertools
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from collapse import BASE, W, tr   # noqa: E402
from cosets import enumerate_cosets, certify, RegularGroup, ev   # noqa: E402

LET = 'xyz'
ORDERINGS = list(itertools.permutations(LET))
PERMS = [dict(zip(LET, q)) for q in itertools.permutations(LET)]
WORDS = [''.join(p) for p in itertools.product(LET, repeat=3)]
# F3: the images of 0, ..., n - 1 under x, y, z; a word is the composite of its letters, the first applied first
NINE = ((1, 2, 3, 4, 5, 0, 7, 8, 6), (2, 7, 4, 8, 0, 6, 1, 3, 5), (8, 3, 6, 5, 7, 1, 4, 0, 2))
MAPS = {
    ('xyx', 'yzy', 'zxz'): ((1, 2, 3, 4, 5, 0, 6), (1, 5, 2, 4, 6, 3, 0), (1, 6, 0, 4, 2, 5, 3)),
    ('xxy', 'yyz', 'zzx'): NINE,
    ('xyy', 'yzz', 'zxx'): NINE,
    ('xyz', 'yzx', 'zxy'): ((1, 2, 3, 4, 5, 0, 7, 6, 9, 8, 11, 10), (4, 6, 9, 11, 0, 10, 8, 3, 7, 2, 5, 1),
                            (10, 3, 11, 1, 7, 8, 0, 9, 5, 6, 4, 2))}
# the substitutions of closure.c wider, and the 8 that neither it nor a model here decides
WIDER = [tuple(s.split(',')) for s in 'xxy,xyz,yzz xxy,xyz,zyy xxy,xzy,zxz xxy,xzz,yxz xxy,yxz,yzy xxy,yzx,zyz '
         'xyx,xzz,yzx xyx,yzz,zxy xyx,zxy,zyy xxy,yzx,zxz xyx,yxz,zyy'.split()]
KEPT = [tuple(s.split(',')) for s in 'xxy,xyx,yxz xxy,xyz,yzy xxy,xzy,zyz xxy,yxz,zyz xyx,xzy,yzz xyx,xzz,yxz '
        'xyx,yxx,zxy xyx,yxz,yzz'.split()]


def report(name, ok):
    print('%s %s' % ('PASS' if ok else 'FAIL', name))
    return ok


def frames():
    seen, out = set(), []
    for t in itertools.product(WORDS, repeat=3):
        if t in seen:
            continue
        for pi in PERMS:
            r = tuple(''.join(pi[c] for c in u) for u in t)
            for s in itertools.permutations(range(3)):
                seen.add(tuple(r[s[i]] for i in range(3)))
        out.append(t)
    return out


def clauses(u):
    d = dict(zip(LET, u))
    return [(d[p] + d[q] * 3, d[q] * 3 + d[r]) for p, q, r in ORDERINGS]


def solution(u):
    return all(ev(a)[:2] == ev(b)[:2] for a, b in clauses(u))


def reading(tab, u):
    """collapse, one word, cubes or neither, in a complete table of the trivial subgroup"""
    G = RegularGroup(tab)
    el = lambda w: tr(tab, w)   # noqa: E731
    if el('x') == el('y'):
        return 'collapse'
    v = [el(w) for w in u]
    if v[0] == v[1] == v[2]:
        return 'one word'
    cubes = [el(a * 3) for a in LET]
    if any(all(G.mul(g, v[i]) == G.mul(cubes[i], g) for i in range(3)) for g in range(G.n)):
        return 'cubes'
    return 'neither'


def regular(tab):
    """the table of the trivial subgroup read off a complete table of <x>: the row 6 c + n is the element of the coset c
    of <x> and of length n modulo 6, and the column of a or a^-1 sends it to the coset tab[c][a] and the length n + 1
    or n - 1. Every relator keeps the length modulo 6 and x^6 is one, so x has order 6 and an element is its coset and
    its length: at most 6 |cosets| elements, and certify gives at least as many"""
    return [[6 * tab[c][g] + (n + 1 - 2 * (g % 2)) % 6 for g in range(len(tab[c]))] for c in range(len(tab))
            for n in range(6)]


def classify(u):
    rels = BASE + [W(b, a) for a, b in clauses(u)]
    tab, done = enumerate_cosets(3, rels, subgens=[W('x')], limit=67000, partial=True)
    if not done:
        return 'open', None
    assert certify(tab, rels, [W('x')])
    if len(tab) == 1:
        return 'collapse', 6
    full = regular(tab)
    assert certify(full, rels) and len(full) == 6 * len(tab)
    return reading(full, u), len(full)


FRAMES = frames()
RESULT = {u: classify(u) for u in FRAMES}


def f1():
    sols = [u for u in FRAMES if solution(u)]
    equal = [u for u in FRAMES if len(set(u)) < 3]
    ok = (len(FRAMES) == 619 and len(sols) == 6 and all(RESULT[u][0] == 'open' for u in sols)
          and sorted(u for u in sols if len(set(u)) == 3) == [('xxx', 'yyy', 'zzz')] and len(equal) == 122)
    return report('F1 %d substitutions: %d solutions, none closing; %d with two equal words' % (len(FRAMES), len(sols),
                                                                                     len(equal)), ok)


def f2():
    rest = [u for u in FRAMES if len(set(u)) == 3 and not solution(u)]
    tally = {}
    for u in rest:
        tally[RESULT[u][0]] = tally.get(RESULT[u][0], 0) + 1
    orders = sorted({RESULT[u][1] for u in rest if RESULT[u][0] == 'neither'})
    return report('F2 of the %d substitutions with three different words and no solution: %s; neither at the orders %s'
                  % (len(rest), dict(sorted(tally.items())), orders),
                  len(rest) == 496 and tally == {'collapse': 271, 'one word': 19, 'cubes': 83, 'neither': 33,
                                                 'open': 90} and orders == [54, 162, 2016, 4374])


def generated(gens):
    """the group that the permutations generate, as the values of the words: every element of a finite group is one"""
    one = tuple(range(len(gens[0])))
    seen, front = {one}, [one]
    while front:
        front = list({tuple(g[i] for i in h) for h in front for g in gens} - seen)
        seen.update(front)
    return seen


def by_maps(u, gens):
    """do the permutations hold the rules and the clauses at u, the letters apart, and give neither?"""
    one = tuple(range(len(gens[0])))

    def then(p, q):
        return tuple(q[i] for i in p)

    def val(w):
        r = one
        for a in w:
            r = then(r, gens[LET.index(a)])
        return r
    holds = all(val(a) == val(b) for a, b in clauses(LET) + clauses(u)) and all(val(a * 6) == one for a in LET)
    v, cubes = [val(w) for w in u], [val(a * 3) for a in LET]
    conjugate = any(all(then(g, v[i]) == then(cubes[i], g) for i in range(3)) for g in generated(gens))
    return holds and val('x') != val('y') and len(set(v)) > 1 and not conjugate


def f3():
    two = [BASE + [W(w + w) for w in WORDS], BASE + [W('yxy', 'zzz')]]
    tabs = [enumerate_cosets(3, rels) for rels in two]
    ok = all(certify(t, rels) for t, rels in zip(tabs, two)) and [len(t) for t in tabs] == [162, 54]

    def in_two(u):
        for pi in PERMS:
            w = tuple(''.join(pi[c] for c in x) for x in u)
            for t in tabs:
                if all(tr(t, a) == tr(t, b) for a, b in clauses(w)) and reading(t, w) == 'neither':
                    return True
        return False
    left = [u for u in FRAMES if len(set(u)) == 3 and not solution(u) and RESULT[u][0] == 'open']
    first = [u for u in left if in_two(u)]
    second = [u for u in left if u in MAPS and u not in first and by_maps(u, MAPS[u])]
    rest = [u for u in left if u not in first + second]
    return report('F3 of the %d that do not close, a model of order 162 or 54 gives neither at %d and permutations at '
                  '%d; %d are left, closure.c wider at %d of them and none here at %d'
                  % (len(left), len(first), len(second), len(rest), len(set(WIDER) & set(rest)),
                     len(set(KEPT) & set(rest))),
                  ok and (len(left), len(first), len(second), len(rest)) == (90, 8, 4, 78) and len(set(WIDER)) == 11
                  and len(set(KEPT)) == 8 and set(WIDER + KEPT) <= set(rest) and not set(WIDER) & set(KEPT))


if __name__ == '__main__':
    results = [f1(), f2(), f3()]
    print('ALL', all(results))
    sys.exit(0 if all(results) else 1)
