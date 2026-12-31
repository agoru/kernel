"""The mirror at a premise of seven letters, on the deeper layers of F4, and the shift beside its two nearest copies
(python3 -I deeper.py; standard library, with cosets.py, premises.py, mirrors.py and deeper.txt beside it).

The setting is that of premises.py and mirrors.py: a premise u ~ v of two words of one length that the heap holds is
r = u v^-1 in F4 = [G0+, G0+], free of rank four, and the rules derive its mirror exactly when phi(r) lies in the normal
closure of r in G0. mirrors.py reads this on the first layer, F4 modulo [F4, F4]. Here it is read modulo the (k + 1)st
term of the lower central series of F4, k = 2, 3, 4.

An element of F4 modulo that term is a power series in four variables that do not commute, cut after the degree k
(Magnus). At an element of the jth term, the series less 1 begins in degree j, and its coefficients at the Lyndon words
of length j are the exponents of the element there. A subgroup is a table: for each Lyndon word at which one of its
elements has a leading exponent, one element with a leading exponent that divides the others. The table is a normal
subgroup of G0 when the conjugates of its elements by t, c, tau and their commutators all reduce to 1 by it. Such a table
that reduces r and not phi(r) shows that the mirror is not derived, whatever way it was found.
 D1 The 157 premises of deeper.txt lie in 157 classes, none a conjugate of its mirror. At each, on the layer beside it, a
    table is a normal subgroup, holds r and does not hold phi(r); and on the layer before it the normal closure of r
    holds phi(r).
 D2 With their numbers of pairs: 119 classes and 2,982 pairs on the second layer, 35 and 534 on the third, 3 and 36 on the
    fourth. With the 363 classes and 12,474 pairs of the first layer, which this check counts again, the mirror fails at
    16,026 pairs in 520 classes.
 D3 The shift h = c t c^-1 t^-1 commuting with both t h t^-1 and c h c^-1. The conjugations on which the proof of the
    text rests hold in G0+. On the second layer the closure of the two relators has index two in that of
    e = [h, tc h (tc)^-1], which spans the layer.
 D4 The D4 row, of order 576, holds both relators. With e = 1 added its order is 288, so e is not 1 in it.
Exit 1 on a FAIL; the last line is ALL True or ALL False."""
import heapq
import itertools
import os
import sys
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import mirrors as M  # noqa: E402
import premises as P  # noqa: E402
from cosets import certify, enumerate_cosets, inverse, word  # noqa: E402

LEGS = [(1, 1), (1, 2), (2, 1), (2, 2)]


def path(w):
    """w in F4 as a word in the four legs of K_3,3 off the star of the leg (0, 0): t moves the first place, c the second"""
    i = j = 0
    out = []

    def step(e):
        if i and j:
            k = LEGS.index((i, j))
            if out and out[-1] == (k, -e):
                out.pop()
            else:
                out.append((k, e))
    for a in w:
        if a in 'tT':
            step(1)
            i = (i + (1 if a == 't' else 2)) % 3
            step(-1)
        else:
            j = (j + (1 if a == 'c' else 2)) % 3
    if i or j:
        raise ValueError(w)
    return out


class Layers:
    """F4 modulo the term k + 1 of its lower central series, with the actions of t, c, tau and phi"""

    def __init__(self, k):
        self.k = k
        mon = [m for d in range(k + 1) for m in itertools.product(range(4), repeat=d)]
        ix = {m: i for i, m in enumerate(mon)}
        self.n = len(mon)
        self.right = [[(ix[p], ix[m + p]) for p in mon if len(p) <= k - len(m)] for m in mon]
        lyndon = [m for m in mon if m and all(m < m[i:] + m[:i] for i in range(1, len(m)))]
        self.pos, self.deg = [ix[m] for m in lyndon], [len(m) for m in lyndon]
        self.one = (1,) + (0,) * (self.n - 1)
        self.gen = []
        for v in range(4):
            a = [0] * self.n
            a[0] = a[ix[(v,)]] = 1
            self.gen.append((tuple(a), self.inv(tuple(a))))
        base = [P.inv('c' * j + 't' * i + 'C' * j + 'T' * i) for i, j in LEGS]
        if any(path(w) != [(n, 1)] for n, w in enumerate(base)):
            raise ValueError(base)

        def action(f):
            im = [(0,) + self.of(f(w))[1:] for w in base]
            rows = [self.one]
            for m in mon[1:]:
                rows.append(self.mul(rows[ix[m[:-1]]], im[m[-1]]))
            return [[(j, x) for j, x in enumerate(r) if x] for r in rows]
        self.moves = [action(lambda w: 't' + w + 'T'), action(lambda w: 'c' + w + 'C'), action(lambda w: w.translate(P.SWAP))]
        self.phi = action(lambda w: w.translate(P.FLIP))

    def mul(self, a, b):
        o = [0] * self.n
        for i, x in enumerate(a):
            if x:
                for p, q in self.right[i]:
                    if b[p]:
                        o[q] += x * b[p]
        return tuple(o)

    def inv(self, a):
        n = (0,) + tuple(-x for x in a[1:])
        r = p = self.one
        for _ in range(self.k):
            p = self.mul(p, n)
            r = tuple(x + y for x, y in zip(r, p))
        return r

    def power(self, a, e):
        if e < 0:
            a, e = self.inv(a), -e
        r = self.one
        while e:
            if e & 1:
                r = self.mul(r, a)
            a, e = self.mul(a, a), e >> 1
        return r

    def comm(self, a, b):
        return self.mul(self.mul(self.inv(a), self.inv(b)), self.mul(a, b))

    def act(self, m, a):
        o = [0] * self.n
        for i, x in enumerate(a):
            if x:
                for j, y in m[i]:
                    o[j] += x * y
        return tuple(o)

    def of(self, w):
        r = self.one
        for k, e in path(w):
            r = self.mul(r, self.gen[k][e < 0])
        return r

    def lead(self, a):
        return next(((n, a[p]) for n, p in enumerate(self.pos) if a[p]), None)

    def reduce(self, tab, g, start=0):
        """g times elements of the table, each exponent from the place `start` on made small where the table leads"""
        for n in range(start, len(self.pos)):
            if n in tab and g[self.pos[n]]:
                y = tab[n][self.pos[n]]
                q = (2 * g[self.pos[n]] + y) // (2 * y)
                if q:
                    g = self.mul(g, self.power(tab[n], -q))
        return g

    def closure(self, rs):
        """the normal closure in G0, as a table: the place of a leading exponent -> an element of it"""
        tab, heap, count = {}, [], itertools.count()

        def push(g):
            g = self.reduce(tab, g)
            a = self.lead(g)
            if a:
                heapq.heappush(heap, (-a[0], max(map(abs, g)), next(count), g))
        gens = [g for g, _ in self.gen]
        layer = list(rs)
        for _ in range(self.k):
            for g in layer:
                push(g)
            layer = [self.comm(g, x) for g in layer for x in gens]
        while heap:
            g = self.reduce(tab, heapq.heappop(heap)[3])
            a = self.lead(g)
            if not a:
                continue
            n, x = a
            if x < 0:
                g = self.inv(g)
            g, old = self.reduce(tab, g, n + 1), tab.get(n)
            tab[n] = g
            if old:                 # the exponent of g is less than that of the old one: go on with the old one
                push(old)
            for m in self.moves:
                push(self.act(m, g))
            for h in list(tab.values()) + gens:
                if h is not g:
                    push(self.comm(g, h))
        return tab

    def closed(self, tab):
        """is the table a normal subgroup: every conjugate and commutator of its elements reduces to 1"""
        els = list(tab.values())
        return all(self.inside(tab, self.act(m, g)) for g in els for m in self.moves) and \
            all(self.inside(tab, self.comm(g, h)) for g in els for h in els)

    def inside(self, tab, g):
        while True:
            a = self.lead(g)
            if not a:
                return True
            n, x = a
            if n not in tab or x % tab[n][self.pos[n]]:
                return False
            g = self.mul(self.power(tab[n], -(x // tab[n][self.pos[n]])), g)


def classes(n):
    """the classes of premises of n letters that the heap holds and whose mirror is no conjugate of them, with their pairs"""
    out = Counter()
    for r, m in M.pairs(n).items():
        if (r.count('t') - r.count('T')) % 3 == (r.count('c') - r.count('C')) % 3 == 0:
            a, b = P.cls(r), P.cls(r.translate(P.FLIP))
            if a != b:
                out[min(a, b)] += m
    return out


def ratio(u, v):
    return P.mul(P.value(u), P.inverse(P.value(v)))[1]


def conj(g, w):
    return P.red(g + w + P.inv(g))


def comm(a, b):
    return P.red(a + b + P.inv(a) + P.inv(b))


def order(rels):
    """the order of G0 modulo relators in t and c"""
    names = {'t': 'xxxyyy', 'c': 'xx', 'T': 'YYYXXX', 'C': 'XX'}
    clauses = [word(b + a * 3, 'xyz') + inverse(word(a * 3 + c, 'xyz')) for a, b, c in itertools.permutations('xyz')]
    rels = clauses + [word(a * 6, 'xyz') for a in 'xyz'] + [word(''.join(names[a] for a in r), 'xyz') for r in rels]
    tab = enumerate_cosets(3, rels, (), 60000)
    if not certify(tab, rels, []):
        raise ValueError(rels)
    return len(tab)


def main():
    ok = True

    def say(text, good):
        nonlocal ok
        ok &= bool(good)
        print('PASS' if good else 'FAIL', text)

    with open(os.path.join(HERE, 'deeper.txt'), encoding='utf-8') as f:
        rows = [(int(k), ratio(u, v)) for k, u, v in (ln.split() for ln in f if ln.strip() and ln[0] != '#')]
    lay = {k: Layers(k) for k in (1, 2, 3, 4)}
    count, bad, tally = classes(7), [], Counter()
    for k, r in rows:
        a, b = lay[k - 1].of(r), lay[k].of(r)
        before, tab = lay[k - 1].closure([a]), lay[k].closure([b])
        if not (lay[k - 1].inside(before, lay[k - 1].act(lay[k - 1].phi, a)) and lay[k].closed(tab)
                and lay[k].inside(tab, b) and not lay[k].inside(tab, lay[k].act(lay[k].phi, b))):
            bad.append(r)
        name = min(P.cls(r), P.cls(r.translate(P.FLIP)))
        tally[k, 'classes'] += 1
        tally[k, 'pairs'] += count[name]
    names = {min(P.cls(r), P.cls(r.translate(P.FLIP))) for _, r in rows}
    say('D1 %d premises in %d classes: the mirror fails first on the layer named' % (len(rows), len(names)),
        not bad and len(rows) == len(names) == 157 and names <= set(count))
    first = Counter()
    for r, m in count.items():
        a = lay[1].of(r)
        if not lay[1].inside(lay[1].closure([a]), lay[1].act(lay[1].phi, a)):
            first['classes'] += 1
            first['pairs'] += m
    got = [(tally[k, 'classes'], tally[k, 'pairs']) for k in (2, 3, 4)]
    total = (first['classes'] + sum(c for c, _ in got), first['pairs'] + sum(p for _, p in got))
    say('D2 classes and pairs: the first layer %s, the next three %s, together %s' % (tuple(first.values()), got, total),
        (first['classes'], first['pairs']) == (363, 12474) and got == [(119, 2982), (35, 534), (3, 36)] and total == (520, 16026))

    h = P.red('ctCT')
    a, b, a1 = h, conj('c', h), conj('t', h)
    b1, red, inv = conj('t', b), P.red, P.inv
    same = [red('ct') == red(a + 'tc'), conj('ct', h) == conj(a, b1), red('cct') == red(b + a + 'tcc'),
            red('ttc') == red(inv(red(a + a1)) + 'ctt'), conj('cc', h) == inv(red(b + a)), conj('tt', h) == inv(red(a + a1)),
            b1 == conj('tc', h)]
    turn, step, e = comm(h, a1), comm(h, b), comm(h, b1)
    both, crystal = lay[2].closure([lay[2].of(turn), lay[2].of(step)]), lay[2].closure([lay[2].of(e)])

    def leading(tab):
        return [tab[n][lay[2].pos[n]] if n in tab else 0 for n in range(len(lay[2].pos))]
    say('D3 the conjugations, and the leading exponents on the second layer: %s for the two relators, %s for e' % (
        leading(both), leading(crystal)),
        all(same) and lay[2].closed(both) and lay[2].closed(crystal) and leading(crystal) == [0] * 4 + [1] * 6
        and sorted(leading(both)) == [0] * 4 + [1] * 5 + [2]
        and all(lay[2].inside(crystal, g) for g in both.values()) and not lay[2].inside(both, lay[2].of(e)))
    orders = [order([h + h]), order([h + h, turn, step]), order([h + h, e])]
    say('D4 the D4 row, with the two relators, with e: %s' % orders, orders == [576, 576, 288])
    print('ALL', ok)
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
