"""The models of the eleven rules in PGL(2, p) at the pairs of seven letters (python3 -I pgl.py; standard library only,
with cosets.py and premises.py beside it).

A model here is a triple x, y, z of PGL(2, p), the invertible 2 x 2 matrices over F_p modulo the scalars, the tie read
as equality. The carrier, the two pulls, the meet and the nesting hold in every group; the six exchanges hold exactly
when q^-3 p q^3 = r at each of the six orderings (p, q, r) of the letters, the clauses; and L = x^6 is read as 1. A pair
u ~ v of words that such a model holds with the letters apart is a pair at which the eleven rules do not derive x ~ y:
the model is finite and L is 1 there. A pair is two words of one length apart in Q6 that the heap separates, and pairs
are taken in classes under the relabellings of the letters, the exchange of the two words and reading backwards. In a
group the clause at (p, q, r), inverted, is the clause at (r, q, p), so (x^-1, y^-1, z^-1) is a model with each word
read backwards; a relabelling of a model is a model.
 G1 For each prime p with 5 <= p < 200, put x0 = [[0, -3], [1, 3]], of order 6 (its trace squared over its determinant
    is 3), and C its centralizer, the classes of a + b x0, of order p - 1 or p + 1. The elements y of order 6, written
    with trace 1 and determinant 1/3, number |PGL(2, p)| / |C|, so they are the conjugates of x0. With z = x0^3 y x0^3,
    exactly |C| of them satisfy y^3 x0 y^3 = z with the letters apart, each holds the six clauses and
    x^6 = y^6 = z^6 = 1, and C permutes them in one orbit. So the triples with the clauses, L = 1, the letters apart
    and x of order 6 are one orbit under conjugation: the model at p is unique up to conjugacy, its relabellings and
    its inverse are conjugates of it, and the pairs it holds are closed under the relabellings, the exchange and
    reading backwards.
 G2 At p = 2, 3, 5 and 7, every pair x, y of PGL(2, p), with z = x^-3 y x^3 (the clause y x^3 = x^3 z), the five
    other clauses, L = 1 and the letters apart: x has order 6 at |PGL(2, p)| triples (at p = 5 and 7: the orbit of G1)
    and order 2 at |PGL(2, p)|, none of order 6 at p = 2 and 3; where x has order 2, (x y)^3 = 1, and no such model
    holds a pair of seven letters. In any group, x^3 = 1 would give y = z, and x^6 = 1, so x has order 2 or 6; at
    order 6 its trace squared over its determinant is 3 (the ratio of its eigenvalues a primitive sixth root of unity),
    and at order 2 the letters, conjugate, are involutions with z = x y x = y x y, so (x y)^3 = 1 and x, y, z are the
    three involutions of a group of order 6, the heap read modulo the length. So G1 gives every model with L = 1 and
    the letters apart that can hold a pair.
 G3 Seven letters: 801,867 pairs in 67,237 classes. The models of G1 hold 23,295 pairs in 2,086 classes, at 24 primes
    from 5 to 139 and at no other prime below 200, with the number of classes at each prime given below; at each
    prime every pair of a class it holds is held.
 G4 The one-parameter family x = B C^-1, y = T x T^-1, z = T y T^-1, with C = [[a, q], [r, 1 - a]],
    a (1 - a) - q r = 1, r = q + 1/2 - a, T = [[0, -1], [1, 1]] and B = 2 C - 1: at every prime 5 <= p < 200 each
    member holds the six clauses with the letters apart, L = 1 and x of order 6, so it is the model of G1 up to
    conjugacy; at p = 5 and (a, q, r) = (0, 1, 4) it holds xyxyxyz ~ xzyxyxy, which the heap separates.
 G5 Five letters: the 15 pairs of the classes of xyxyz ~ zyzyx, xyxzx ~ yxyzy and xyzyx ~ yxzxy (6 + 6 + 3) hold in
    none of the models of G1; the models hold 420 of the 14,283 pairs, in 49 classes, at p = 5 to 19.
 G6 Seven letters by the classes of premises.py, those of u v^-1 in G0, on which alone the collapse at u ~ v depends:
    the 801,867 pairs are in 18,125 classes. The models of G1 hold a pair of 634 of these classes, and the 23,295 pairs
    are all the pairs of these 634.
Exit 1 on a FAIL; the last line is ALL True or ALL False."""
import itertools
import os
import sys
from collections import Counter, defaultdict

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cosets import classes, ev, heap   # noqa: E402
import premises   # noqa: E402

RESULTS = []
LET = 'xyz'
ONE = (1, 0, 0, 1)
PRIMES = [p for p in range(2, 200) if all(p % d for d in range(2, int(p ** 0.5) + 1))]
# the number of classes of seven letters each prime's model holds
HELD7 = {5: 1126, 7: 605, 11: 123, 13: 85, 17: 54, 19: 39, 23: 10, 29: 12, 31: 10, 37: 6, 41: 6, 43: 5, 47: 4,
         53: 2, 59: 1, 61: 1, 67: 3, 71: 3, 73: 2, 79: 2, 89: 1, 109: 1, 127: 1, 139: 1}
OPEN5 = ['xyxyz zyzyx', 'xyxzx yxyzy', 'xyzyx yxzxy']


def check(name, ok, detail=''):
    RESULTS.append(bool(ok))
    print('%s %s%s' % ('PASS' if ok else 'FAIL', name, (': ' + detail) if detail else ''))


# ---------------------------------------------------------------- PGL(2, p): (a, b, c, d), its first nonzero entry 1
def norm(m, p):
    for e in m:
        if e % p:
            i = pow(e, -1, p)
            return tuple(v * i % p for v in m)
    raise ValueError('the zero matrix')


def mul(m, n, p):
    a, b, c, d = m
    e, f, g, h = n
    return norm(((a * e + b * g) % p, (a * f + b * h) % p, (c * e + d * g) % p, (c * f + d * h) % p), p)


def inv(m, p):
    a, b, c, d = m
    return norm((d, -b % p, -c % p, a), p)


def mpow(m, k, p):
    r = ONE
    for _ in range(k):
        r = mul(r, m, p)
    return r


def det(m, p):
    return (m[0] * m[3] - m[1] * m[2]) % p


def order(m, p):
    return next(k for k in range(1, 7) if mpow(m, k, p) == ONE) if mpow(m, 6, p) == ONE else None


def clauses(model, p):
    """the six clauses q^-3 p q^3 = r, and L = 1"""
    g = dict(zip(LET, model))
    for a, q, b in itertools.permutations(LET):
        q3 = mpow(g[q], 3, p)
        if mul(g[a], q3, p) != mul(q3, g[b], p):
            return False
    return all(mpow(g[a], 6, p) == ONE for a in LET)


def apart(model):
    x, y, z = model
    return x != y and y != z and x != z


def elements(p):
    return sorted({norm(m, p) for m in itertools.product(range(p), repeat=4) if det(m, p)})


# ---------------------------------------------------------------- the pairs, in classes as in collapse.py's tally
SYMS = [(str.maketrans(LET, ''.join(s)), r) for s in itertools.permutations(LET) for r in (False, True)]


def setup(n):
    first = classes(n)
    rep = {}
    for w in (''.join(t) for t in itertools.product(LET, repeat=n)):
        rep[w] = first[ev(w)]
    return rep, sorted(set(rep.values()))


def key(u, v, rep):
    """the class of the pair: the least pair of representatives over the relabellings, reversal and exchange"""
    best = None
    for t, r in SYMS:
        a, b = u.translate(t), v.translate(t)
        if r:
            a, b = a[::-1], b[::-1]
        a, b = rep[a], rep[b]
        k = (a, b) if a < b else (b, a)
        if best is None or k < best:
            best = k
    return best


def values(model, p, n):
    """the value of every word of n letters, by its prefixes"""
    g = dict(zip(LET, model))
    val, level = {'': ONE}, ['']
    for _ in range(n):
        nxt = []
        for w in level:
            for ch in LET:
                val[w + ch] = mul(val[w], g[ch], p)
                nxt.append(w + ch)
        level = nxt
    return val


HEAP = {}


def held(model, p, rep, reps):
    """the pairs of representatives the model holds that the heap separates"""
    val = values(model, p, len(reps[0]))
    groups = defaultdict(lambda: defaultdict(list))
    for u in reps:
        if u not in HEAP:
            HEAP[u] = heap(u)
        groups[val[u]][HEAP[u]].append(u)
    out = []
    for g in groups.values():
        for h1, h2 in itertools.combinations(sorted(g), 2):
            out += [(u, v) if u < v else (v, u) for u in g[h1] for v in g[h2]]
    return out


# ---------------------------------------------------------------- G1: the model at each prime
def model_at(p):
    """the solutions y (with z) at x0, the centralizer of x0, the number of elements of order 6"""
    third = pow(3, -1, p)
    x0 = norm((0, -3 % p, 1, 3), p)
    X = mpow(x0, 3, p)
    n6, sols = 0, []
    for a in range(p):
        for b in range(p):
            rhs = (a * (1 - a) - third) % p
            for c in ([rhs * pow(b, -1, p) % p] if b else (range(p) if rhs == 0 else [])):
                y = norm((a, b, c, (1 - a) % p), p)
                n6 += 1
                z = mul(mul(X, y, p), X, p)
                Y = mpow(y, 3, p)
                if mul(mul(Y, x0, p), Y, p) == z and apart((x0, y, z)):
                    sols.append((x0, y, z))
    cent = sorted({norm(((1 + b * x0[0]) % p, b * x0[1] % p, b * x0[2] % p, (1 + b * x0[3]) % p), p)
                   for b in range(p) if det(((1 + b * x0[0]) % p, b * x0[1] % p, b * x0[2] % p,
                                             (1 + b * x0[3]) % p), p)} | {x0})
    return x0, sols, cent, n6


MODELS = {}
g1 = []
for p in PRIMES:
    if p < 5:
        continue
    x0, sols, cent, n6 = model_at(p)
    ok = order(x0, p) == 6 and all(mul(g, x0, p) == mul(x0, g, p) for g in cent)
    ok = ok and len(cent) == (p - 1 if p % 6 == 1 else p + 1) and n6 * len(cent) == p * (p * p - 1)
    ok = ok and len(sols) == len(cent) and all(clauses(m, p) and apart(m) for m in sols)
    first = sols[0]
    orbit = {(x0, mul(mul(g, first[1], p), inv(g, p), p), mul(mul(g, first[2], p), inv(g, p), p)) for g in cent}
    ok = ok and orbit == set(sols)
    g1.append(ok)
    MODELS[p] = first
check('G1 at each prime 5 <= p < 200 the triples at x0 are |C| = p -+ 1, one orbit of C, the six clauses, L = 1, '
      'the letters apart; the elements of order 6 are |PGL(2, p)| / |C|', all(g1) and len(g1) == 44,
      '%d primes' % len(g1))

# ---------------------------------------------------------------- G2: every triple at small primes
REP7, REPS7 = setup(7)
g2, detail = True, []
for p in (2, 3, 5, 7):
    els = elements(p)
    by_order, small = Counter(), []
    for x in els:
        X = mpow(x, 3, p)
        Xi = inv(X, p)
        for y in els:
            z = mul(mul(Xi, y, p), X, p)
            m = (x, y, z)
            if apart(m) and clauses(m, p):
                by_order[order(x, p)] += 1
                if order(x, p) == 2:
                    small.append(m)
    n = len(els)
    want = {2: n, 6: n} if p >= 5 else {2: n}
    s3 = all(mpow(mul(x, y, p), 3, p) == ONE and mpow(y, 2, p) == ONE and mpow(z, 2, p) == ONE for x, y, z in small)
    none = all(not held(m, p, REP7, REPS7) for m in small)
    g2 = g2 and dict(by_order) == want and n == p * (p * p - 1) and s3 and none
    detail.append('p=%d: %s' % (p, dict(sorted(by_order.items()))))
check('G2 at p = 2, 3, 5, 7 every model with L = 1 and the letters apart has x of order 6 (|PGL| triples, p >= 5) '
      'or of order 2 ((xy)^3 = 1, no pair of seven letters held)', g2, '; '.join(detail))

# ---------------------------------------------------------------- G3: seven letters
SIZE7 = Counter(key(u, v, REP7) for u, v in itertools.combinations(REPS7, 2) if heap(u) != heap(v))
ALL7, BYP, closed = set(), {}, True
for p, m in MODELS.items():
    pairs = held(m, p, REP7, REPS7)
    keys = Counter(key(u, v, REP7) for u, v in pairs)
    closed = closed and all(keys[k] == SIZE7[k] for k in keys)
    if keys:
        BYP[p] = len(keys)
    ALL7 |= set(keys)
check('G3 seven letters: 801,867 pairs in 67,237 classes; the models hold 2,086 classes, 23,295 pairs, at 24 primes '
      'from 5 to 139, every pair of each class',
      len(SIZE7) == 67237 and sum(SIZE7.values()) == 801867 and len(ALL7) == 2086
      and sum(SIZE7[k] for k in ALL7) == 23295 and BYP == HELD7 and closed,
      '%d classes, %d pairs, primes %s' % (len(ALL7), sum(SIZE7[k] for k in ALL7), sorted(BYP)))

# ---------------------------------------------------------------- G4: the one-parameter family
g4, members = True, 0
for p in MODELS:
    half = pow(2, -1, p)
    T = norm((0, p - 1, 1, 1), p)
    Ti = inv(T, p)
    for a in range(p):
        for q in range(p):
            r = (q + half - a) % p
            if (a * (1 - a) - q * r) % p != 1:
                continue
            C = norm((a, q, r, (1 - a) % p), p)
            B = norm(((2 * a - 1) % p, 2 * q % p, 2 * r % p, (1 - 2 * a) % p), p)
            x = mul(B, inv(C, p), p)
            y = mul(mul(T, x, p), Ti, p)
            z = mul(mul(T, y, p), Ti, p)
            members += 1
            g4 = g4 and clauses((x, y, z), p) and apart((x, y, z)) and order(x, p) == 6
p, (a, q, r) = 5, (0, 1, 4)
T = norm((0, 4, 1, 1), p)
x = mul(norm((4, 2, 3, 1), p), inv(norm((a, q, r, 1), p), p), p)
y = mul(mul(T, x, p), inv(T, p), p)
z = mul(mul(T, y, p), inv(T, p), p)
V7 = values((x, y, z), p, 7)
g4 = g4 and clauses((x, y, z), p) and apart((x, y, z)) and V7['xyxyxyz'] == V7['xzyxyxy']
g4 = g4 and heap('xyxyxyz') != heap('xzyxyxy') and ev('xyxyxyz') != ev('xzyxyxy')
check('G4 every member of the family is a model with x of order 6; at p = 5, (0, 1, 4), xyxyxyz ~ xzyxyxy, which '
      'the heap separates', g4, '%d members' % members)

# ---------------------------------------------------------------- G5: five letters
REP5, REPS5 = setup(5)
SIZE5 = Counter(key(u, v, REP5) for u, v in itertools.combinations(REPS5, 2) if heap(u) != heap(v))
OPENK = {key(*s.split(), REP5) for s in OPEN5}
OPENP = [(u, v) for u, v in itertools.combinations(REPS5, 2) if heap(u) != heap(v) and key(u, v, REP5) in OPENK]
ALL5, P5, hit = set(), set(), 0
for p, m in MODELS.items():
    val = values(m, p, 5)
    hit += sum(val[u] == val[v] for u, v in OPENP)
    keys = {key(u, v, REP5) for u, v in held(m, p, REP5, REPS5)}
    ALL5 |= keys
    if keys:
        P5.add(p)
check('G5 five letters: the 15 open pairs hold in no model; the models hold 420 of the 14,283 pairs, in 49 classes, '
      'at p = 5 to 19', sum(SIZE5.values()) == 14283 and len(OPENP) == 15 and hit == 0 and len(ALL5) == 49
      and sum(SIZE5[k] for k in ALL5) == 420 and P5 == {5, 7, 11, 13, 17, 19},
      '%d open pairs, %d classes held' % (len(OPENP), len(ALL5)))

# ---------------------------------------------------------------- G6: seven letters, by the classes of premises.py
VALUE = {u: premises.value(u) for u in REPS7}
INVERSE = {u: premises.inverse(g) for u, g in VALUE.items()}
CLASS7 = {k: premises.both(premises.mul(VALUE[k[0]], INVERSE[k[1]])[1]) for k in SIZE7}
PAIRS7 = Counter()
for k, n in SIZE7.items():
    PAIRS7[CLASS7[k]] += n
HELD = {CLASS7[k] for k in ALL7}
check('G6 seven letters: the 801,867 pairs are in 18,125 classes of premises.py; the models hold 634 of them, 23,295 '
      'pairs, every pair of each', len(PAIRS7) == 18125 and sum(PAIRS7.values()) == 801867 and len(HELD) == 634
      and sum(PAIRS7[c] for c in HELD) == 23295 and {k for k in SIZE7 if CLASS7[k] in HELD} == ALL7,
      '%d classes, %d held, %d pairs' % (len(PAIRS7), len(HELD), sum(PAIRS7[c] for c in HELD)))

print('ALL', all(RESULTS))
sys.exit(0 if all(RESULTS) else 1)
