"""Frames of three words of three letters: when the six clauses at a frame force it to collapse, to one word, or to the
cubes (python3 -I frames3.py; standard library only, with collapse.py and cosets.py beside it).

A frame is three words u_x, u_y, u_z of one length; its six clauses are u_p u_q^3 = u_q^3 u_r for every ordering
(p, q, r) of the letters. One frame is taken in each orbit of the relabellings of the letters inside the words and the
permutations of the three places: 619 at length three (each written by the first triple of its orbit, the words in the
order x < y < z). The frame's six clauses hold in G0 (the group of Q6 modulo L, cosets.py) exactly at the solutions.

The group reading: Q_u = H / << the six clauses at u >>, H the group of Q6 with L tied to 1, is the largest group model
of the eleven rules with the frame's clauses. It is enumerated over the cosets of <x>, which has order six there since
every relator keeps the length modulo 6, up to 67,000 cosets; a closed table is certified, and Q_u is then read off it
whole (an element is its coset of <x> and its length modulo 6), certified, and read as a regular group. Each closed
frame is put in the first of: the letters tied (a collapse, Q_u of order 6); one word (u_x = u_y = u_z in Q_u);
conjugate to the cubes (an element g with g u_a = a^3 g at each letter a); or neither, where Q_u refutes that
three words at which the six clauses hold are one word or conjugate to the cubes: a finite model of the eleven rules
with the frame's clauses, the letters apart, the frame not one word and not conjugate to the cubes.
 F1 619 frames: 6 are solutions (the 5 frames (u, u, u) at words u of one orbit and the cubes), none of which closes;
    122 have two equal words, the five (u, u, u) among them.
 F2 Of the 496 other frames, three different words and no solution: 271 collapse, 19 are one word, 83 are conjugate
    to the cubes, 33 are neither (Q_u of orders 54, 162, 2016, 4374), and 90 do not close below the limit.
 F3 At 21 of the 33 a model of the eleven rules and the join refutes the "only if" too: G0 with X X = 1 at the 27 words of three
    letters (162 elements) or H / << yxy = zzz >> (54 elements), at some relabelling of the frame. Both hold the join:
    two elements of one length modulo 6 with one cube (odd lengths) or one square (even lengths) are equal there."""
import itertools
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from collapse import BASE, W, tr, elements, root_relators   # noqa: E402
from cosets import enumerate_cosets, certify, RegularGroup, ev   # noqa: E402

LET = 'xyz'
ORDERINGS = list(itertools.permutations(LET))
PERMS = [dict(zip(LET, q)) for q in itertools.permutations(LET)]
WORDS = [''.join(p) for p in itertools.product(LET, repeat=3)]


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


def refutes(tab, u):
    """a relabelling of the frame whose clauses hold in the model and where the model refutes the only if"""
    for pi in PERMS:
        w = tuple(''.join(pi[c] for c in x) for x in u)
        if all(tr(tab, a) == tr(tab, b) for a, b in clauses(w)) and reading(tab, w) == 'neither':
            return True
    return False


FRAMES = frames()
RESULT = {u: classify(u) for u in FRAMES}


def f1():
    sols = [u for u in FRAMES if solution(u)]
    equal = [u for u in FRAMES if len(set(u)) < 3]
    ok = (len(FRAMES) == 619 and len(sols) == 6 and all(RESULT[u][0] == 'open' for u in sols)
          and sorted(u for u in sols if len(set(u)) == 3) == [('xxx', 'yyy', 'zzz')] and len(equal) == 122)
    return report('F1 %d frames: %d solutions, none closing; %d with two equal words' % (len(FRAMES), len(sols),
                                                                                     len(equal)), ok)


def f2():
    rest = [u for u in FRAMES if len(set(u)) == 3 and not solution(u)]
    tally = {}
    for u in rest:
        tally[RESULT[u][0]] = tally.get(RESULT[u][0], 0) + 1
    orders = sorted({RESULT[u][1] for u in rest if RESULT[u][0] == 'neither'})
    return report('F2 of the %d frames with three different words and no solution: %s; neither at the orders %s'
                  % (len(rest), dict(sorted(tally.items())), orders),
                  len(rest) == 496 and tally == {'collapse': 271, 'one word': 19, 'cubes': 83, 'neither': 33,
                                                 'open': 90} and orders == [54, 162, 2016, 4374])


def f3():
    f7 = enumerate_cosets(3, BASE + [W(X + X) for X in WORDS])
    b54 = enumerate_cosets(3, BASE + [W('yxy', 'zzz')])
    roots = all(not root_relators(t, elements(t)) for t in
                (enumerate_cosets(3, BASE + [W(X + X) for X in WORDS], subgens=[W('x')]),
                 enumerate_cosets(3, BASE + [W('yxy', 'zzz')], subgens=[W('x')])))
    neither = [u for u in FRAMES if RESULT[u][0] == 'neither' and not solution(u)]
    twelve = [u for u in neither if refutes(f7, u) or refutes(b54, u)]
    return report('F3 at %d of the %d a model of the eleven rules and the join (orders %d and %d) refutes the only if too'
                  % (len(twelve), len(neither), len(f7), len(b54)),
                  len(f7) == 162 and len(b54) == 54 and roots and len(neither) == 33 and len(twelve) == 21)


if __name__ == '__main__':
    results = [f1(), f2(), f3()]
    print('ALL', all(results))
    sys.exit(0 if all(results) else 1)
