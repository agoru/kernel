"""The eleven rules, and the join added to them, at a premise: separations in collapse form, the model a premise forces, and mirror cancellation, at
the pairs of three and five letters (python3 -I collapse.py; standard library only, with cosets.py beside it).

A pair is two words u, v of one length apart in Q6. Two readings decide what the rules give from u ~ v.

The group reading. H is the group of Q6 with L tied to 1: generators x, y, z, the cube clauses and a^6 = 1. For u, v of
one length, H / <<u^-1 v>> beside the length modulo 6 is the largest group model of the eleven rules
in which u ~ v; closing it under the join gives the largest such model of the eleven rules and the join. Closing under the join: two
elements of one length modulo 6 with one cube (odd lengths) or one square (even lengths) are tied, and two written words
u, w of one length with [u a u] ~ [w a w] at a letter a; each step adds a relator that the join gives, and the cosets of
<x> are enumerated again (an element is a coset of <x> and a length modulo 6, x having order 6). A table that does not
close below the limit is read through its defined entries, which are equalities all the same. The order of the end
model names it: 6 the length alone (the letters tied: the pair has a collapse form), 18 the heap of the three
reflections beside the length, 54 the group of order 54, 162 lengths and vectors (G0 with X X = 1 at the 27 words of
three letters).

The words reading. The words of odd length to a bound, closed under the cube clauses at their shortest instances
(b aaa c ~ aaa tau_a(b) c and c b aaa ~ c aaa tau_a(b)), the premise, the contexts (a letter on each side, or two on
one side), the cancellations of the same contexts, and with the join, [u x u] ~ [v y v] and [x x x] ~ [y y y] giving
u ~ v (at x = y where [x x x] is past the bound). Every tie it finds is a derivation; a tie not found is not refuted.
 C1 Three letters: 351 pairs apart in Q6; the heap separates 243 and identifies 108, and the 108 are exactly the
    pairs whose images at the frame of the cubes (each letter a read as aaa) are equal in Q6.
 C2 Three letters, the group reading: over the eleven rules 240 of the 243 collapse, and xyx ~ zyz and its two
    relabellings force a group of order 2016 with the letters apart; with the join all 243 collapse. Of the 108, the
    model forced is the heap at 81 and the group of order 54 at 27.
 C3 Three letters, the words to seven letters: the 240 collapse over the eleven rules, the 3 with the join; and the
    step rev(u) ~ rev(v) => u ~ v over the eleven rules at each of the 351 pairs.
 C4 Five letters, the group reading: 21,321 pairs apart in Q6; the heap separates 14,283 and identifies 7,038. Over
    the eleven rules, within 60,000 cosets of <x>, 13,812 of the 14,283 close on order 6, the letters tied (each
    derived by the words reading within 11 letters: closure.c sweep); of the other 471, 351 force a finite group, of
    order 360 to 41,040, so with the letters apart (tied letters leave x alone, of order 6), and at 120 the
    enumeration does not close within 60,000 cosets of <x>. With the join all 14,283 collapse. Of the 7,038, the model forced is the heap at
    4,761, the group of order 54 at 1,581, lengths and vectors at 687, and at 9 the closing does not end within 12
    rounds, each enumeration stopped at 60,000, then 180,000, cosets of <x> (each of the 9 tied in lengths and
    vectors).
 C5 Seven letters: 1,551 elements of Q6, 1,202,025 pairs apart, of which the heap separates 801,867.
 C6 Five letters, the 120 the group reading leaves at 60,000 cosets: at 75 the group of Q6 modulo the pair acts on
    the cosets of a subgroup (9 to 15,000 points) with the letters apart, a permutation model of the eleven rules,
    certified; at 12 more, the classes of xxyxz ~ zyxyy and xyzxy ~ yzxyz, one model in A7 on seven points holds
    (x = (0 1)(2 3 6)(4 5), y = (0 2)(1 3 5)(4 6), z = (0 3 4)(1 2)(5 6)); each model is checked at every pair of its
    class through the relabellings and inversion. At 12, the class of xyxzy ~ yzyxz, the enumeration closes on order 6
    within 2,000,000 cosets of <x>; 21 in four classes are left. So a model keeps the letters apart at 438 of the
    14,283 pairs over the eleven rules. closure.c (./closure eleven) derives the collapse over the eleven rules at the
    12 within 13 letters and at the 6 of xyxxy ~ yxyyx within 17, 13,830 with the 13,812, and not at the other 15
    within 17 letters.
Pairs are taken one per class under the relabellings of the letters, the exchange of the two words and reading
backwards (each of which carries the rules, H and the heap to themselves) and counted with their classes."""
import itertools
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cosets import enumerate_cosets, certify, classes, ev, heap, RegularGroup   # noqa: E402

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
ODD = [''.join(w) for n in (1, 3, 5) for w in itertools.product(LET, repeat=n)]


def tr(tab, w, c=0):
    for ch in w:
        c = tab[c][2 * GEN[ch]]
        if c == -1:
            return -1
    return c


def join_relators(tab, cap=40):
    """from a partial table: written words of one length with equal cubes, or equal [u a u] at one letter a"""
    out, seen = [], {}
    for w in ODD:
        c, k = tr(tab, w), tr(tab, w * 3)
        if k == -1:
            continue
        key = ('cube', len(w), k)
        if key in seen and (c == -1 or tr(tab, seen[key]) != c):
            out.append((seen[key], w))
        seen.setdefault(key, w)
    for a in LET:
        for w in ODD:
            if len(w) > 3:
                continue
            c, k = tr(tab, w), tr(tab, w + a + w)
            if k == -1:
                continue
            key = ('pal', a, len(w), k)
            if key in seen and (c == -1 or tr(tab, seen[key]) != c):
                out.append((seen[key], w))
            seen.setdefault(key, w)
    return out[:cap]


def walk(tab, states=None):
    """the elements reached from the identity through defined entries, (coset of <x>, length modulo 6), each with a
    word reaching it, in the order of a search by length: level by level, a new level begun while fewer than states
    elements are found. Yielded as found, so that a reader may stop early"""
    word, frontier = {(0, 0): ''}, [(0, 0)]
    yield (0, 0), ''
    while frontier and (states is None or len(word) < states):
        nxt = []
        for c, n in frontier:
            for ch in LET:
                e = tab[c][2 * GEN[ch]]
                if e == -1:
                    continue
                d = (e, (n + 1) % 6)
                if d not in word:
                    w = word[d] = word[(c, n)] + ch
                    nxt.append(d)
                    yield d, w
        frontier = nxt


def elements(tab, states=None):
    """the elements reached from the identity through defined entries: (coset of <x>, length modulo 6) by a word"""
    return dict(walk(tab, states))


def root_relators(tab, word, cap=40):
    """two elements of one length modulo 6 with one cube (odd) or one square (even), the elements read in the order of
    word (a dict, or the pairs of walk, read only to the cap-th relator)"""
    out, seen = [], {}
    for (c, n), w in (word.items() if isinstance(word, dict) else word):
        k = tr(tab, w * 2 if n % 2 else w, c)          # from w itself: its cube or its square
        if k == -1:
            continue
        key = (n, k)
        if key in seen:
            out.append((seen[key], w))
        else:
            seen[key] = w
        if len(out) >= cap:
            break
    return out


def least(u, v, limit=60000, rounds=12):
    """the order of the largest group model of the eleven rules and the join with u ~ v (None if the closing does not end within the rounds), and
    the order under the eleven rules (None if that table does not close)"""
    rels = BASE + [W(v, u)]
    eleven = None
    for step in range(rounds):
        for lim in (limit, 3 * limit):
            tab, done = enumerate_cosets(3, rels, subgens=[W('x')], limit=lim, partial=True)
            if done:
                new = root_relators(tab, walk(tab))
            else:
                new = join_relators(tab) or root_relators(tab, walk(tab, states=600000))
            if done or new:
                break
        if step == 0:
            eleven = 6 * len(tab) if done else None
        if not new:
            return (6 * len(tab) if done else None), eleven
        rels += [W(b, a) for a, b in new]
    return None, eleven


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
    """every pair of n letters apart in Q6: (heap tied, order under the eleven rules, order with the join added)"""
    reps = sorted(classes(n).values())
    keys = {}
    for u, v in itertools.combinations(reps, 2):
        keys.setdefault(canon(u, v), []).append((u, v))
    out = {}
    for k, members in keys.items():
        twelve, eleven = least(*k)
        for u, v in members:
            out[(u, v)] = (heap(u) == heap(v), eleven, twelve)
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
    def __init__(self, lmax, premise=None, join=False, stop=None):
        self.lmax, self.join, self.stop = lmax, join, stop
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

    def joins(self):
        for m in range(1, self.lmax + 1, 2):
            for k in range(1, self.lmax - 2 * m + 1, 2):
                pm, pk = 3 ** m, 3 ** k
                n = 2 * m + k
                seen = {}
                for x in range(pk):
                    xk = ('c', self.find(3 * k, (x * pk + x) * pk + x)) if 3 * k <= self.lmax else ('x', x)
                    for u in range(pm):
                        key = (self.find(n, (u * pk + x) * pm + u), xk)
                        f = seen.setdefault(key, u)
                        if f != u:
                            self.union(m, f, u)

    def run(self):
        self.flush()
        while True:
            before = self.merges
            self.down()
            self.flush()
            if self.join:
                self.joins()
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
    apart = [k for k, (h, _, _) in t.items() if not h]
    tied = [k for k, (h, _, _) in t.items() if h]
    eleven = sum(1 for k in apart if t[k][1] == 6)
    twelve = sum(1 for k in apart if t[k][2] == 6)
    forced = {}
    for k in tied:
        forced[t[k][2]] = forced.get(t[k][2], 0) + 1
    return apart, tied, eleven, twelve, forced


def forced_eleven(t, tied, retry=None):
    """the order modulo L of the model the eleven rules force at each pair the heap identifies (None: not closed);
    with retry, a pair not closed within least's limits is enumerated again within that many cosets of <x>"""
    out, again = {}, {}
    for k in tied:
        n = t[k][1]
        if n is None and retry:
            c = canon(*k)
            if c not in again:
                tab, done = enumerate_cosets(3, BASE + [W(c[1], c[0])], subgens=[W('x')], limit=retry, partial=True)
                again[c] = 6 * len(tab) if done else None
            n = again[c]
        out[k] = n
    return out


def c2(t3):
    apart, tied, eleven, twelve, forced = summary(t3)
    not11 = sorted(k for k in apart if t3[k][1] != 6)
    named = sorted(canon(*k) for k in not11)
    f11 = {}
    for n in forced_eleven(t3, tied).values():
        f11[n] = f11.get(n, 0) + 1
    ok = (eleven == 240 and twelve == 243 and forced == {18: 81, 54: 27}
          and f11 == {18: 78, 54: 18, 162: 9, None: 3}
          and all(t3[k][1] == 2016 for k in not11) and set(named) == {canon('xyx', 'zyz')})
    return report('C2 three letters, the group reading: %d of %d collapse over the eleven rules, the other %d (xyx ~ '
                  'zyz and its relabellings) of order %s; %d with the join; of the %d, forced over the eleven rules %s '
                  '(None not closed), with the join %s'
                  % (eleven, len(apart), len(not11), sorted({t3[k][1] for k in not11}), twelve, len(tied),
                     {k: f11[k] for k in sorted(f11, key=str)}, forced), ok)


def c3(t3):
    """each statement decided at the least pair of each class (canon): the relabellings, reading backwards and the
    exchange of the two words carry the rules of the words reading, so they carry its closure; a collapse is read as all
    three letters tied, which every relabelling keeps, and rev(u) ~ rev(v) => u ~ v at a pair is carried by each of them
    to the same statement at its image"""
    apart = [k for k, (h, _, _) in t3.items() if not h]
    eleven = [k for k in apart if t3[k][1] == 6]
    rest = [k for k in apart if t3[k][1] != 6]

    def letters(k, join):
        c = Closure(7, k, join)
        return c.tied('x', 'y') and c.tied('y', 'z')
    a = all(letters(k, False) for k in sorted({canon(*k) for k in eleven}))
    b = all(letters(k, True) for k in sorted({canon(*k) for k in rest}))
    mirror = all(Closure(7, (u[::-1], v[::-1]), False, (u, v)).tied(u, v) for u, v in sorted({canon(*k) for k in t3}))
    return report('C3 three letters, the words to seven letters: the %d collapse over the eleven rules %s, the %d with '
                  'the join %s; rev(u) ~ rev(v) gives u ~ v over the eleven rules at each of the %d pairs %s'
                  % (len(eleven), a, len(rest), b, len(t3), mirror), a and b and mirror)


def c4(t5):
    apart, tied, eleven, twelve, forced = summary(t5)
    open_ = [k for k in tied if t5[k][2] is None]
    rest = {}
    for k in apart:
        if t5[k][1] != 6:
            rest[t5[k][1]] = rest.get(t5[k][1], 0) + 1
    f11 = forced_eleven(t5, tied, retry=400000)
    agg = {}
    for k, n in f11.items():
        key = n if n in (18, 54, None) else ('162 lengths and vectors' if f7_tied(*k) else '162 other')
        if n not in (18, 54, 162, None):
            key = 'other finite'
        agg[key] = agg.get(key, 0) + 1
    ok = (len(t5) == 21321 and len(apart) == 14283 and len(tied) == 7038 and eleven == 13812 and twelve == 14283
          and rest == {360: 156, 720: 18, 1008: 12, 2016: 141, 13104: 12, 29376: 6, 41040: 6, None: 120}
          and forced == {18: 4761, 54: 1581, 162: 687, None: 9} and all(f7_tied(*k) for k in open_)
          and agg == {18: 4143, 54: 948, '162 lengths and vectors': 456, '162 other': 510, 'other finite': 702,
                      None: 279})
    return report('C4 five letters, the group reading: %d pairs, the heap separates %d and identifies %d; %d close on '
                  'order 6 over the eleven rules within 60,000 cosets (the others: %s, None not closed), %d with the '
                  'join; of the %d, forced over the eleven rules (within 400,000 cosets) %s, with the join %s, the '
                  '%d with no end tied in lengths and vectors'
                  % (len(t5), len(apart), len(tied), eleven, {k: rest[k] for k in sorted(rest, key=str)}, twelve,
                     len(tied), {k: agg[k] for k in sorted(agg, key=str)},
                     {k: forced[k] for k in sorted(forced, key=str)}, len(open_)), ok)


# the classes of pairs of five letters whose eleven-rule enumeration does not close within 60,000 cosets of <x>, by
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
    for k, (h, e, _) in t5.items():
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


if __name__ == '__main__':
    T3 = tally(3)
    T5 = tally(5)
    results = [c1(), c2(T3), c3(T3), c4(T5), c5(), c6(T5)]
    print('ALL', all(results))
    sys.exit(0 if all(results) else 1)
