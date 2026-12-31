"""The closings of the layouts of small trees, and the bond 2 in G0[2] at distance six (python3 -I bondtwo.py;
standard library only).

G0 is the group of Q6 modulo L (the library `cosets.py`), presented by the six cube clauses and x^6. A reflection is
written g q^3 g*, g a string, q a letter, g* the letters of g to the fifth power in reverse order (so g g* is a power
of L); its neighbours of bond 3 are the six g q^j p^3 (q^j)* g*, p another letter, j = 0, 1, 2 (`reflections.py` R1).
Its colour is its image in S3, a transposition. A layout of a tree D puts a reflection at each node, bond 3 on the edges
and no finite bond off them. Up to G0 the first node is x^3 and its first neighbour y^3 (G0 is transitive on the
reflections, and the stabilizer <x> of x^3 on its six neighbours), and the two together are fixed by no element of G0
but 1 (they generate the S3 of a TriStar, which has no centre and fixes only that TriStar); so the layouts up to G0 are
the layouts with these two nodes, each once. The closing of a layout is G0 modulo (r s)^2 at every two nodes r, s that
are not joined in D. G0[2] is G0 modulo (a0 a1)^2, a0 = y^3, a1 = x^2 y^3 x^4 (`w343.py`). Every order of a group below
is computed by coset enumeration and certified (`cosets.py`).
 B1 A3, A4, D4, A5, D5 have 4, 16, 8, 64, 32 layouts.
 B2 A3: the closing has order 576 at the 2 layouts whose ends have one colour, and it is G0[2] (with (a0 a1)^2 added,
    the order stays 576); it has order 360 at the 2 whose ends have two colours, and it is Z3 x S5 (centre of order 3,
    the quotient by it with no centre, the derived subgroup perfect of order 60), and the one congruence
    (yyy xx zzz xxxx)^2 w ~ L^4 w gives the same group. In G0[2] the ends of a layout of two colours have bond exactly
    3, and in Z3 x S5 the ends of a layout of one colour do.
 B3 A4: the closing is Z3 x S5, of order 360, at exactly 2 of the 16 layouts, which are one layout read in its two
    directions (reversed and brought back to x^3, y^3 by conjugation, the one is the other), and phi exchanges them
    too; its two ends have one colour. At the other 14 the closing is Z6, of order 6, the letters identified. In G0[2] the two ends of each of the 2 have bond exactly 2:
    one bond 2 at two hosts at distance six does not fix the group.
 B4 D4: the closing is G0[2] (order 576, and with (a0 a1)^2 added) at the layouts whose three outer nodes have one
    colour, and Z6 at the others. A5 and D5: every closing is Z6, the letters identified.
Exit 1 on a FAIL; the last line is ALL True or ALL False."""
import itertools
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cosets import (enumerate_cosets, certify, word, RegularGroup, trace, ev, mul, inv, frame,  # noqa: E402
                    frame_order)

RESULTS = []
NAMES = 'xyz'


def check(name, ok, detail=''):
    RESULTS.append(bool(ok))
    print('%s %s%s' % ('PASS' if ok else 'FAIL', name, (': ' + detail) if detail else ''))


CLAUSES = [NAMES[p] + NAMES[q] * 3 + NAMES[r].upper() + NAMES[q].upper() * 3
           for p, q, r in itertools.permutations(range(3))]
G0REL = [word(t, NAMES) for t in CLAUSES + ['xxxxxx']]
A01 = 'yyy' + 'xx' + 'yyy' + 'xxxx'


def coword(g):
    return ''.join(ch * 5 for ch in reversed(g))


def text(r):
    g, q = r
    return g + q * 3 + coword(g)


def neighbours(r):
    g, q = r
    return [(g + q * j, p) for j in range(3) for p in NAMES if p != q]


def colour(r):
    return ev(text(r))[1]


def bond(r, s):
    return frame_order(mul(ev(text(r)), ev(text(s))))


TREES = {
    'A3': [(0, 1), (1, 2)],
    'A4': [(0, 1), (1, 2), (2, 3)],
    'D4': [(0, 1), (0, 2), (0, 3)],
    'A5': [(0, 1), (1, 2), (2, 3), (3, 4)],
    'D5': [(0, 1), (0, 2), (0, 3), (3, 4)],
}


def layouts(edges):
    """every layout with x^3 at node 0 and y^3 at node 1 (the edges listed so that each node after 1 is joined to an
    earlier one by its first edge)"""
    n = 1 + max(max(e) for e in edges)
    parent = {}
    for a, b in edges:
        parent.setdefault(b, a)
    joined = {frozenset(e) for e in edges}
    out = []

    def grow(nodes):
        k = len(nodes)
        if k == n:
            out.append(list(nodes))
            return
        frames = [frame(ev(text(r))) for r in nodes]
        for cand in neighbours(nodes[parent[k]]):
            if frame(ev(text(cand))) in frames:
                continue
            if all(bond(nodes[i], cand) == (3 if frozenset((i, k)) in joined else 0) for i in range(k)):
                grow(nodes + [cand])
    grow([('', 'x'), ('', 'y')])
    return out


def closing_rels(lay, edges):
    joined = {frozenset(e) for e in edges}
    return [word((text(lay[i]) + text(lay[j])) * 2, NAMES)
            for i, j in itertools.combinations(range(len(lay)), 2) if frozenset((i, j)) not in joined]


def group(rels):
    tab = enumerate_cosets(3, G0REL + rels)
    return tab, certify(tab, G0REL + rels)


def order_of(G, g):
    k, h = 1, g
    while h != 0:
        h = G.mul(h, g)
        k += 1
    return k


def z3s5(tab):
    """order 360, centre of order 3, the quotient by the centre with no centre, the derived subgroup perfect of
    order 60: then the derived subgroup is A5, the quotient by the centre is S5 (an S5 or A5 x Z2, and the latter has a
    centre), and the central extension splits (the multiplier of S5 has order 2), so the group is Z3 x S5"""
    G = RegularGroup(tab)
    if G.n != 360:
        return False
    gens = [G.gen(i) for i in range(3)]
    ginv = {a: next(b for b in range(G.n) if G.mul(a, b) == 0) for a in range(G.n)}
    comm = lambda a, b: G.mul(G.mul(ginv[a], ginv[b]), G.mul(a, b))
    centre = {g for g in range(G.n) if all(G.mul(g, h) == G.mul(h, g) for h in gens)}
    upper = {g for g in range(G.n) if all(comm(g, h) in centre for h in gens)}

    def gen_by(elts):
        seen, frontier = {0}, [0]
        while frontier:
            nxt = []
            for a in frontier:
                for g in elts:
                    b = G.mul(a, g)
                    if b not in seen:
                        seen.add(b)
                        nxt.append(b)
            frontier = nxt
        return seen
    der = gen_by({comm(a, b) for a in range(G.n) for b in range(G.n)})
    der2 = gen_by({comm(a, b) for a in der for b in der})
    return len(centre) == 3 and upper == centre and len(der) == 60 and der2 == der


T2, ok2 = group([word(A01 * 2, NAMES)])
G2 = RegularGroup(T2)


def in_g02(r):
    return trace(T2, 0, word(text(r), NAMES))


# ---------------------------------------------------------------- B1: the numbers of layouts
LAY = {name: layouts(edges) for name, edges in TREES.items()}
counts = {name: len(v) for name, v in LAY.items()}
check('B1 the layouts up to G0: A3, A4, D4, A5, D5 have 4, 16, 8, 64, 32',
      counts == {'A3': 4, 'A4': 16, 'D4': 8, 'A5': 64, 'D5': 32}, str(counts))

# ---------------------------------------------------------------- B2: A3
b2, det = ok2 and len(T2) == 576, []
one, two = [], []
for lay in LAY['A3']:
    rels = closing_rels(lay, TREES['A3'])
    tab, ok = group(rels)
    same = colour(lay[0]) == colour(lay[2])
    b2 &= ok
    if same:
        tabb, okb = group(rels + [word(A01 * 2, NAMES)])
        b2 &= len(tab) == 576 and okb and len(tabb) == 576
        one.append(lay)
    else:
        tabc, okc = group(rels + [word('yyyxxzzzxxxx' * 2, NAMES)])
        b2 &= len(tab) == 360 and z3s5(tab) and okc and len(tabc) == 360
        two.append((lay, tab))
    det.append('%s colour: %d' % ('one' if same else 'two', len(tab)))
cong, okc = group([word('yyyxxzzzxxxx' * 2, NAMES)])
b2 &= okc and len(cong) == 360 and z3s5(cong)
b2 &= len(one) == 2 and len(two) == 2
# in G0[2] the ends of a layout of two colours have bond 3; in Z3 x S5 those of a layout of one colour do
b2 &= all(order_of(G2, G2.mul(in_g02(lay[0]), in_g02(lay[2]))) == 3 for lay, _ in two)
tab360 = two[0][1]
G360 = RegularGroup(tab360)
b2 &= all(order_of(G360, G360.mul(trace(tab360, 0, word(text(lay[0]), NAMES)),
                                  trace(tab360, 0, word(text(lay[2]), NAMES)))) == 3 for lay in one)
check('B2 A3: the closing is G0[2] (576) at the 2 layouts with ends of one colour and Z3 x S5 (360) at the 2 of two '
      'colours, which one congruence of equal length gives; bond 3 at the ends of the other kind in each',
      b2, '; '.join(det))

# ---------------------------------------------------------------- B3: A4 and the bond 2 at distance six
b3 = True
to360 = []
for lay in LAY['A4']:
    tab, ok = group(closing_rels(lay, TREES['A4']))
    b3 &= ok
    if len(tab) == 360:
        b3 &= z3s5(tab)
        to360.append(lay)
    else:
        G = RegularGroup(tab)
        b3 &= len(tab) == 6 and len({G.gen(i) for i in range(3)}) == 1


S3WORDS = ['', 'xxx', 'yyy', 'xxxyyy', 'yyyxxx', 'xxxyyyxxx']


def phi_frame(f):
    """phi, a -> a^-1 on the letters, on an image modulo L: each generator of the free product inverted, the permutation kept"""
    w, s = f
    return (tuple((q, (3 - e) % 3) for (q, e) in w), s)


def normalized(lay):
    """the images modulo L of the layout conjugated so that its first two nodes are x^3 and y^3: g = k s h^-1, h the string of
    the first node, s in the S3 of the letters, k a power of x; the stabilizer of the two is 1, so g is unique"""
    h, q = lay[0]
    target = [frame(ev('xxx')), frame(ev('yyy'))]
    found = []
    for sw in S3WORDS:
        for k in range(6):
            g = mul(ev('x' * k), ev(sw), inv(ev(h)))
            if [frame(mul(g, ev(text(r)), inv(g))) for r in lay[:2]] == target:
                found.append([frame(mul(g, ev(text(r)), inv(g))) for r in lay])
    assert len({tuple(f) for f in found}) == 1
    return found[0]


def frames(lay):
    return [frame(ev(text(r))) for r in lay]


# the reversal of the one, brought back to x^3, y^3, is the other; phi (which keeps x^3 and y^3) carries the one to
# the other too
rev = normalized(list(reversed(to360[0]))) if len(to360) == 2 else []
by_rev = len(to360) == 2 and rev == frames(to360[1])
by_phi = len(to360) == 2 and [phi_frame(f) for f in frames(to360[0])] == frames(to360[1])
pair_ok = by_rev and by_phi
ends_one = all(colour(lay[0]) == colour(lay[3]) for lay in to360)
bond2 = [order_of(G2, G2.mul(in_g02(lay[0]), in_g02(lay[3]))) for lay in to360]
b3 &= pair_ok and ends_one and bond2 == [2, 2]
check('B3 A4: the closing is Z3 x S5 at exactly 2 of the 16 layouts, one layout in its two directions, exchanged by '
      'reversal and by phi, ends of one colour, and Z6 at the other 14; in G0[2] the ends of each have bond 2', b3,
      '%d to 360; exchanged by reversal %s, by phi %s; bonds in G0[2] %s' % (len(to360), by_rev, by_phi, bond2))

# ---------------------------------------------------------------- B4: D4, A5, D5
b4 = True
d4one = 0
for lay in LAY['D4']:
    rels = closing_rels(lay, TREES['D4'])
    tab, ok = group(rels)
    same = len({colour(r) for r in lay[1:]}) == 1
    b4 &= ok
    if same:
        d4one += 1
        tabb, okb = group(rels + [word(A01 * 2, NAMES)])
        b4 &= len(tab) == 576 and okb and len(tabb) == 576
    else:
        G = RegularGroup(tab)
        b4 &= len(tab) == 6 and len({G.gen(i) for i in range(3)}) == 1
for name in ('A5', 'D5'):
    for lay in LAY[name]:
        tab, ok = group(closing_rels(lay, TREES[name]))
        G = RegularGroup(tab)
        b4 &= ok and len(tab) == 6 and len({G.gen(i) for i in range(3)}) == 1
check('B4 D4: G0[2] at the %d layouts with outer nodes of one colour, Z6 at the others; A5 and D5: Z6 at every layout'
      % d4one, b4 and d4one > 0)

print('ALL', all(RESULTS))
sys.exit(0 if all(RESULTS) else 1)
