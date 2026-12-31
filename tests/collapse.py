"""The eleven rules at a premise: separations in collapse form, the model a premise forces, and mirror cancellation, at
the pairs of three and five letters (python3 -I collapse.py; standard library only, with cosets.py beside it).

A pair is two words u, v of one length apart in Q6. Two readings decide what the rules give from u ~ v.

The group reading. H is the group of Q6 with L tied to 1: generators x, y, z, the cube clauses and a^6 = 1. For u, v of
one length, H / <<u^-1 v>> beside the length modulo 6 is the largest group model of the eleven rules in which u ~ v. The
cosets of <x> are enumerated (an element is a coset of <x> and a length modulo 6, x having order 6). The order of the
model names it: 6 the length alone (the letters tied: the pair has a collapse form), 18 the heap of the three reflections
beside the length, 54 the group of order 54, 162 with X X = 1 at the 27 words of three letters the model of lengths and
vectors.

The words reading. The words of odd length to a bound, closed under the cube clauses at their shortest instances
(b aaa c ~ aaa tau_a(b) c and c b aaa ~ c aaa tau_a(b)), the premise, the contexts (a letter on each side, or two on
one side) and the cancellations of the same contexts. Every tie it finds is a derivation; a tie not found is not
refuted.
 C1 Three letters: 351 pairs apart in Q6; the heap separates 243 and identifies 108, and the 108 are exactly the
    pairs whose images at the frame of the cubes (each letter a read as aaa) are equal in Q6.
 C2 Three letters, the group reading: 240 of the 243 collapse, and xyx ~ zyz and its two relabellings force a group of
    order 2016 with the letters apart. Of the 108, the model forced is the heap at 78, the group of order 54 at 18, a
    group of order 162 at 9, and at 3 the enumeration does not close.
 C3 Three letters, the words to seven letters: the 240 collapse; and the step rev(u) ~ rev(v) => u ~ v at each of the
    351 pairs.
 C4 Five letters, the group reading: 21,321 pairs apart in Q6; the heap separates 14,283 and identifies 7,038. Within
    60,000 cosets of <x>, 13,812 of the 14,283 close on order 6, the letters tied (each derived by the words reading
    within 11 letters: closure.c sweep); of the other 471, 351 force a finite group, of order 360 to 41,040, so with
    the letters apart (tied letters leave x alone, of order 6), and at 120 the enumeration does not close. Of the
    7,038, within 400,000 cosets, the model forced is the heap at 4,143, the group of order 54 at 948, a group of order
    162 at 966 (lengths and vectors at 456 of them), another finite group at 702, and at 279 it does not close.
 C5 Seven letters: 1,551 elements of Q6, 1,202,025 pairs apart, of which the heap separates 801,867.
 C6 Five letters, the 120 left at 60,000 cosets: at 75 the group of Q6 modulo the pair acts on the cosets of a subgroup
    (9 to 15,000 points) with the letters apart, a permutation model of the eleven rules, certified; at 12 more, the
    classes of xxyxz ~ zyxyy and xyzxy ~ yzxyz, one model in A7 on seven points holds (x = (0 1)(2 3 6)(4 5),
    y = (0 2)(1 3 5)(4 6), z = (0 3 4)(1 2)(5 6)); each model is checked at every pair of its class through the
    relabellings and inversion. At 12, the class of xyxzy ~ yzyxz, the enumeration closes on order 6 within 2,000,000
    cosets of <x>; 21 in four classes are left. So a model keeps the letters apart at 438 of the 14,283 pairs.
    closure.c (./closure eleven) derives the collapse at the 12 within 13 letters and at the 6 of xyxxy ~ yxyyx within
    17, 13,830 with the 13,812, and not at the other 15 within 17 letters.
 C7 The six pairs of xyxyz ~ zyzyx, open in C6: with U ~ W beside the premise, U and W the two words of premises.py P5,
    the enumeration closes on order 6 within 60,000 cosets, the letters tied; the premise alone does not close there.
    premises.py P5 derives [U y U] ~ [W y W] from the premise, so a model of the premise with the letters apart holds
    that congruence and keeps U and W apart.
Pairs are taken one per class under the relabellings of the letters, the exchange of the two words and reading
backwards (each of which carries the rules, H and the heap to themselves) and counted with their classes."""
import itertools
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cosets import enumerate_cosets, certify, classes, ev, heap, RegularGroup   # noqa: E402
from premises import U as P5U, W as P5W   # noqa: E402

LET = 'xyz'
GEN = {c: i for i, c in enumerate(LET)}


def report(name, ok):
    print('%s %s' % ('PASS' if ok else 'FAIL', name))
    return ok


# ------------------------------------------------------------------------------------------- the group reading

def W(pos, neg=''):
    """the group word neg^-1 pos"""
    return [2 * GEN[c] + 1 for c in reversed(neg)] + [2 * GEN[c] for c in pos]


BASE = [W(p + q * 3, q * 3 + r) for p, q, r in itertools.permutations(LET)] + [W(a * 6) for a in LET]


def tr(tab, w, c=0):
    for ch in w:
        c = tab[c][2 * GEN[ch]]
        if c == -1:
            return -1
    return c


def forced(u, v, limit=60000):
    """the order, modulo L, of the largest group model of the eleven rules with u ~ v; None if the enumeration does not
    close within the limit"""
    tab, done = enumerate_cosets(3, BASE + [W(v, u)], subgens=[W('x')], limit=limit, partial=True)
    return 6 * len(tab) if done else None


def canon(u, v):
    best = None
    for p in itertools.permutations(LET):
        t = str.maketrans(LET, ''.join(p))
        a, b = u.translate(t), v.translate(t)
        for pair in ((a, b), (b, a), (a[::-1], b[::-1]), (b[::-1], a[::-1])):
            if best is None or pair < best:
                best = pair
    return best


def tally(n):
    """every pair of n letters apart in Q6: (tied in the heap, the order of the model forced)"""
    reps = sorted(classes(n).values())
    keys = {}
    for u, v in itertools.combinations(reps, 2):
        keys.setdefault(canon(u, v), []).append((u, v))
    out = {}
    for k, members in keys.items():
        order = forced(*k)
        for u, v in members:
            out[(u, v)] = (heap(u) == heap(v), order)
    return out


CLOSINGS = [W(X + X) for X in map(''.join, itertools.product(LET, repeat=3))]
F7 = RegularGroup(enumerate_cosets(3, BASE + CLOSINGS))


def f7_tied(u, v):
    t = F7.table
    a = b = 0
    for ch in u:
        a = t[a][2 * GEN[ch]]
    for ch in v:
        b = t[b][2 * GEN[ch]]
    return a == b


# ------------------------------------------------------------------------------------------- the words reading

def enc(w):
    r = 0
    for c in w:
        r = r * 3 + GEN[c]
    return r


class Closure:
    def __init__(self, lmax, premise=None, stop=None):
        self.lmax, self.stop = lmax, stop
        self.uf = {n: list(range(3 ** n)) for n in range(1, lmax + 1, 2)}
        self.members = {n: {} for n in self.uf}          # the words of each class of two or more, by its root
        self.changed = {n: set() for n in self.uf}        # the roots of the classes merged since the last cancellation
        self.up, self.merges = [], 0
        for p, q, r in itertools.permutations(LET):
            for z in LET:
                self.union(5, enc(p + q * 3 + z), enc(q * 3 + r + z))
                self.union(5, enc(z + p + q * 3), enc(z + q * 3 + r))
        if premise:
            self.union(len(premise[0]), enc(premise[0]), enc(premise[1]))
        self.run()

    def find(self, n, x):
        u = self.uf[n]
        while u[x] != x:
            u[x] = u[u[x]]
            x = u[x]
        return x

    def union(self, n, a, b):
        ra, rb = self.find(n, a), self.find(n, b)
        if ra != rb:
            k, l = min(ra, rb), max(ra, rb)
            self.uf[n][l] = k
            m = self.members[n]
            mk, ml = m.pop(k, None) or [k], m.pop(l, None) or [l]
            if len(mk) < len(ml):
                mk, ml = ml, mk
            mk.extend(ml)
            m[k] = mk
            self.changed[n].add(k)
            self.merges += 1
            self.up.append((n, a, b))

    def flush(self):
        while self.up:
            n, a, b = self.up.pop()
            if n + 2 > self.lmax:
                continue
            p = 3 ** n
            for x in range(3):
                for y in range(3):
                    self.union(n + 2, x * 3 * p + a * 3 + y, x * 3 * p + b * 3 + y)
                    self.union(n + 2, (x * 3 + y) * p + a, (x * 3 + y) * p + b)
                    self.union(n + 2, a * 9 + x * 3 + y, b * 9 + x * 3 + y)

    def down(self):
        # the cancellations: in a class, two words with one context (a . b, a b . or . a b) tie what the context leaves.
        # A class not merged since the last pass gave its ties then, and the classes only grow, so the classes merged
        # since are read alone; the keys are the class with the context's letters
        for n in range(3, self.lmax + 1, 2):
            p1, p2 = 3 ** (n - 1), 3 ** (n - 2)
            roots = sorted({self.find(n, k) for k in self.changed[n]})
            self.changed[n] = set()
            seen0, seen1, seen2 = {}, {}, {}
            for root in roots:
                r = root * 9
                for w in sorted(self.members[n][root]):
                    u = (w // 3) % p2
                    f = seen0.setdefault(r + w // p1 * 3 + w % 3, u)
                    if f != u:
                        self.union(n - 2, f, u)
                    u = w % p2
                    f = seen1.setdefault(r + w // p2, u)
                    if f != u:
                        self.union(n - 2, f, u)
                    u = w // 9
                    f = seen2.setdefault(r + w % 9, u)
                    if f != u:
                        self.union(n - 2, f, u)

    def run(self):
        self.flush()
        while True:
            before = self.merges
            self.down()
            self.flush()
            if self.merges == before or (self.stop and self.tied(*self.stop)):
                break

    def tied(self, a, b):
        return len(a) == len(b) and self.find(len(a), enc(a)) == self.find(len(a), enc(b))


# ------------------------------------------------------------------------------------------- the checks

def c1():
    reps = sorted(classes(3).values())
    pairs = list(itertools.combinations(reps, 2))
    tied = [(u, v) for u, v in pairs if heap(u) == heap(v)]
    cube = lambda w: ''.join(a * 3 for a in w)
    images = [(u, v) for u, v in pairs if ev(cube(u)) == ev(cube(v))]
    return report('C1 three letters: %d pairs apart in Q6, the heap separates %d and identifies %d, which are the %d '
                  'pairs with equal images at the frame of the cubes' % (len(pairs), len(pairs) - len(tied), len(tied),
                                                                        len(images)),
                  len(pairs) == 351 and len(tied) == 108 and set(images) == set(tied))


def summary(t):
    """the pairs the heap separates, those it identifies, and the number of the first that collapse"""
    apart = [k for k, (h, _) in t.items() if not h]
    tied = [k for k, (h, _) in t.items() if h]
    return apart, tied, sum(1 for k in apart if t[k][1] == 6)


def orders(t, pairs, retry=None):
    """the order of the model forced at each pair (None: not closed); with retry, a pair not closed is enumerated again
    within that many cosets of <x>"""
    out, again = {}, {}
    for k in pairs:
        n = t[k][1]
        if n is None and retry:
            c = canon(*k)
            if c not in again:
                again[c] = forced(*c, limit=retry)
            n = again[c]
        out[k] = n
    return out


def count(values):
    out = {}
    for n in values:
        out[n] = out.get(n, 0) + 1
    return {k: out[k] for k in sorted(out, key=str)}


def c2(t3):
    apart, tied, collapse = summary(t3)
    rest = sorted(k for k in apart if t3[k][1] != 6)
    model = count(orders(t3, tied, retry=180000).values())
    ok = (collapse == 240 and model == {18: 78, 54: 18, 162: 9, None: 3} and all(t3[k][1] == 2016 for k in rest)
          and {canon(*k) for k in rest} == {canon('xyx', 'zyz')})
    return report('C2 three letters, the group reading: %d of %d collapse, the other %d (xyx ~ zyz and its '
                  'relabellings) of order %s; of the %d, the model forced %s (None not closed)'
                  % (collapse, len(apart), len(rest), sorted({t3[k][1] for k in rest}), len(tied), model), ok)


def c3(t3):
    """each statement decided at the least pair of each class (canon): the relabellings, reading backwards and the
    exchange of the two words carry the rules of the words reading, so they carry its closure; a collapse is read as all
    three letters tied, which every relabelling keeps, and rev(u) ~ rev(v) => u ~ v at a pair is carried by each of them
    to the same statement at its image"""
    pairs = [k for k, (h, n) in t3.items() if not h and n == 6]

    def letters(k):
        c = Closure(7, k)
        return c.tied('x', 'y') and c.tied('y', 'z')
    a = all(letters(k) for k in sorted({canon(*k) for k in pairs}))
    mirror = all(Closure(7, (u[::-1], v[::-1]), (u, v)).tied(u, v) for u, v in sorted({canon(*k) for k in t3}))
    return report('C3 three letters, the words to seven letters: the %d collapse %s; rev(u) ~ rev(v) gives u ~ v at '
                  'each of the %d pairs %s' % (len(pairs), a, len(t3), mirror), a and mirror)


def c4(t5):
    apart, tied, collapse = summary(t5)
    rest = count(t5[k][1] for k in apart if t5[k][1] != 6)
    kinds = []
    for k, n in orders(t5, tied, retry=400000).items():
        if n == 162:
            n = '162 lengths and vectors' if f7_tied(*k) else '162 other'
        elif n not in (18, 54, None):
            n = 'other finite'
        kinds.append(n)
    model = count(kinds)
    ok = (len(t5) == 21321 and len(apart) == 14283 and len(tied) == 7038 and collapse == 13812
          and rest == {360: 156, 720: 18, 1008: 12, 2016: 141, 13104: 12, 29376: 6, 41040: 6, None: 120}
          and model == {18: 4143, 54: 948, '162 lengths and vectors': 456, '162 other': 510, 'other finite': 702,
                        None: 279})
    return report('C4 five letters, the group reading: %d pairs, the heap separates %d and identifies %d; %d close on '
                  'order 6 within 60,000 cosets (the others: %s, None not closed); of the %d, the model forced within '
                  '400,000 cosets %s' % (len(t5), len(apart), len(tied), collapse, rest, len(tied), model), ok)


# the classes of pairs of five letters whose enumeration does not close within 60,000 cosets of <x>, by
# their least pair: the subgroup on whose cosets the group of Q6 modulo the pair acts as a permutation model with the
# letters apart (a capital is an inverse letter)
ACTIONS = {('xxyxx', 'yyxyy'): ['x', 'yZ'], ('xxyyx', 'yxzxz'): ['x', 'Yz'], ('xxyyz', 'xzyyx'): ['x', 'yZ'],
           ('xxyzx', 'yzxxy'): ['x', 'yxZ'], ('xxyzy', 'yxyzz'): ['x', 'yZ'], ('xxyzz', 'yyzxx'): ['x', 'yZ'],
           ('xyxxz', 'xzxxy'): ['x', 'yZ'], ('xyxyx', 'yxyxy'): ['x', 'yZ'], ('xyxzx', 'yzyxy'): ['x'],
           ('xyxzy', 'yxyzx'): ['x', 'yyz'], ('xyzyx', 'zyxyz'): ['x', 'yxY']}
# a model in A7 on the points 0 to 6, each letter the image of 0, 1, ..., 6: x = (0 1)(2 3 6)(4 5),
# y = (0 2)(1 3 5)(4 6), z = (0 3 4)(1 2)(5 6), at the two classes it holds
A7 = {'x': (1, 0, 3, 6, 5, 4, 2), 'y': (2, 3, 0, 5, 6, 1, 4), 'z': (3, 2, 1, 4, 0, 6, 5)}
GIVEN = {('xxyxz', 'zyxyy'): A7, ('xyzxy', 'yzxyz'): A7}
ORDER6 = ('xyxzy', 'yzyxz')
UNDECIDED = {('xyxxy', 'yxyyx'), ('xyxyz', 'zyzyx'), ('xyxzx', 'yxyzy'), ('xyzyx', 'yxzxy')}


def gword(s):
    return [2 * GEN[c.lower()] + (1 if c.isupper() else 0) for c in s]


def value(m, w):
    """the permutation of a word, its first letter first"""
    p = list(range(len(m['x'])))
    for c in w:
        q = m[c]
        p = [q[i] for i in p]
    return tuple(p)


def action_models(k, sub):
    """the permutation model on the cosets of the subgroup, certified, and its images (images()); None if not"""
    rels = BASE + [W(k[1], k[0])]
    gens = [gword(s) for s in sub]
    tab, done = enumerate_cosets(3, rels, subgens=gens, limit=2_000_000, partial=True)
    if not done or not certify(tab, rels, gens):
        return None
    return images({c: tuple(row[2 * GEN[c]] for row in tab) for c in LET})


def images(base):
    """a permutation model and its images under the relabellings and inversion, each checked to hold the six cube
    clauses and the sixth powers with the letters apart; None if one does not"""
    n = len(base['x'])
    one = tuple(range(n))
    models = []
    for p in itertools.permutations(LET):
        for back in (False, True):
            m = {c: base[p[GEN[c]]] for c in LET}
            if back:
                m = {c: tuple(sorted(range(n), key=lambda i: q[i])) for c, q in m.items()}
            if not (all(value(m, a + b * 3) == value(m, b * 3 + c) for a, b, c in itertools.permutations(LET))
                    and all(value(m, a * 6) == one for a in LET) and len({m[c] for c in LET}) == 3):
                return None
            models.append(m)
    return models


def c6(t5):
    undecided = {}
    for k, (h, e) in t5.items():
        if not h and e is None:
            undecided.setdefault(canon(*k), []).append(k)
    modelled, sizes = 0, []
    found = [(key, action_models(key, sub)) for key, sub in ACTIONS.items()]
    found += [(key, images(m)) for key, m in GIVEN.items()]
    for key, models in found:
        members = undecided.get(key, [])
        if models and members and all(any(value(m, u) == value(m, v) for m in models) for u, v in members):
            modelled += len(members)
            sizes.append(len(models[0]['x']))
    tab, done = enumerate_cosets(3, BASE + [W(ORDER6[1], ORDER6[0])], subgens=[W('x')], limit=2_000_000, partial=True)
    six = len(undecided.get(ORDER6, [])) if done and len(tab) == 1 else 0
    rest = set(undecided) - set(ACTIONS) - set(GIVEN) - {ORDER6}
    left = sum(len(undecided[k]) for k in rest)
    ok = (sum(len(m) for m in undecided.values()) == 120 and len(undecided) == 18 and modelled == 87
          and len(sizes) == len(found) and six == 12 and rest == UNDECIDED and left == 21)
    return report('C6 the 120 left at 60,000 cosets: %d hold in a permutation model with the letters apart (%d to %d '
                  'points), %d (xyxzy ~ yzyxz) close on order 6 within 2,000,000 cosets of <x>, %d in %d classes are '
                  'left; with C4, a model at %d pairs' % (modelled, min(sizes), max(sizes), six, left, len(rest),
                                                          351 + modelled), ok)


def c5():
    reps = sorted(classes(7).values())
    sizes = {}
    for u in reps:
        sizes[heap(u)] = sizes.get(heap(u), 0) + 1
    pairs = len(reps) * (len(reps) - 1) // 2
    separated = pairs - sum(k * (k - 1) // 2 for k in sizes.values())
    return report('C5 seven letters: %d elements of Q6, %d pairs apart, the heap separates %d'
                  % (len(reps), pairs, separated), len(reps) == 1551 and pairs == 1202025 and separated == 801867)


def c7():
    alone, both = ([W('zyzyx', 'xyxyz')] + more for more in ([], [W(P5U, P5W)]))
    orders = []
    for rels in (alone, both):
        tab, done = enumerate_cosets(3, BASE + rels, subgens=[W('x')], limit=60000, partial=True)
        orders.append(6 * len(tab) if done and certify(tab, BASE + rels, [W('x')]) else None)
    return report('C7 zyzyx ~ xyxyz: the enumeration closes %s from the premise alone, on order %s with U ~ W'
                  % ('nowhere' if orders[0] is None else 'on order %d' % orders[0], orders[1]), orders == [None, 6])


if __name__ == '__main__':
    T3 = tally(3)
    T5 = tally(5)
    results = [c1(), c2(T3), c3(T3), c4(T5), c5(), c6(T5), c7()]
    print('ALL', all(results))
    sys.exit(0 if all(results) else 1)
