"""The flat shell, n = 6, in two models (thm:flat; python3 -I flat.py). Exact integer arithmetic.
The plane's triangular lattice is Z[w], w a sixth root of unity, a + b w written (a, b), w w = w - 1.
(A) The screw model, which keeps the count: a word acts on Z[w] x Z, each letter a sixth turn of the lattice about a
    point of its own followed by one step up, the points stated (x about (0,0), y about (-2,0), z about (-2,2)), and
    a word's screw is composed from its first letter's. Checks: (1) the centre tie yx ~ xz ~ zy holds as one screw;
    (2) the lap (the centre three times) and the sixth power of each letter are one vertical translation by six;
    (3) the images of the words of each count (the full shell read from the 1, the centre, which a word of count 2
    writes: a cone, count = height), counts 1 to 11, with the closed forms 3m(m+1)+1 at count 2m, 3m^2 at count
    2m-1; and the integer matrices of the words (the SL(2,Z) model, a model: distinct matrices bound the classes of M
    from below, and the exact counts of M are in classes.py and hyper.py), 2^(n+1)-1 of them.
(B) The model with a neutral (a shadow): G_6 = <a, b | aa = bbb, (b^-1 a)^6> in the Heisenberg group over Z[w]
    extended by the sixth turns, the vertical coordinate in units of sqrt(3)/4. Checks: (4) the relations hold and
    the lap aa is a nonzero central vertical translation, so of infinite order: the fibre stays open.
(C) The closing tie, positive and keeping the count: (5) the monoid M with the three ties s s s ~ b s a (xxx ~ zxy,
    yyy ~ xyz, zzz ~ yzx: a leg three times against the leg with the two others round it) has, at every count 1 to 11,
    exactly as many classes as the screw model has images, and the screw model holds those ties, so the two agree
    to count 11; M with the sixth powers tied to the lap alone does not (124 classes at count 6, against 37)."""
import itertools
import sys

# ---- the lattice Z[w]
def add(p, q): return (p[0] + q[0], p[1] + q[1])
def neg(p): return (-p[0], -p[1])
def rot(k, p):
    for _ in range(k % 6):
        p = (-p[1], p[0] + p[1])
    return p
def det(p, q): return p[0] * q[1] - p[1] * q[0]   # Im(conj(p) q) = (sqrt 3 / 2) det(p, q); rot preserves det

# ---- (A) screws: (k, v, h) is p -> w^k p + v, height + h
def comp(f, g):   # f after g
    k, v, h = f; l, u, e = g
    return ((k + l) % 6, add(rot(k, u), v), h + e)
def turn_about(P):   # p -> w (p - P) + P, one step up
    return (1, add(P, neg(rot(1, P))), 1)
def word_map(w, L):   # the screw of a word, from its first letter's
    f = L[w[0]]
    for a in w[1:]:
        f = comp(f, L[a])
    return f

# the three centres, stated: x about (0,0), y about (-2,0), z about (-2,2) = (1 - w)(-2,0)
Py, Pz = (-2, 0), (-2, 2)
L = {'x': turn_about((0, 0)), 'y': turn_about(Py), 'z': turn_about(Pz)}
d = word_map('yx', L)
tie = word_map('yx', L) == word_map('xz', L) == word_map('zy', L)
print('(1) the centre tie holds as one screw:', tie, '; x about (0,0), y about', Py, ', z about', Pz, '; the centre', d)
lap = comp(d, comp(d, d))
six = {a: word_map(a * 6, L) for a in 'xyz'}
sixes = lap == (0, (0, 0), 6) and all(six[a] == lap for a in 'xyz')
print('(2) the lap', lap, '; x^6, y^6, z^6', [six[a] for a in 'xyz'], '; one vertical translation:', sixes)

# M read in SL(2,Z) with the count: x = (1,1;0,1), y = (1,0;-1,1), z = (2,1;-1,0)
MX = {'x': (1, 1, 0, 1), 'y': (1, 0, -1, 1), 'z': (2, 1, -1, 0)}
def mm(A, B):
    a, b, c, e = A; p, q, r, s = B
    return (a * p + b * r, a * q + b * s, c * p + e * r, c * q + e * s)
layerM, layerS = {MX[a] for a in 'xyz'}, {L[a] for a in 'xyz'}   # count 1: the images of the letters
rows = []
for n in range(1, 12):
    if n > 1:
        layerM = {mm(A, MX[a]) for A in layerM for a in 'xyz'}
        layerS = {comp(f, L[a]) for f in layerS for a in 'xyz'}
    m = n // 2 if n % 2 == 0 else (n + 1) // 2
    form = 3 * m * (m + 1) + 1 if n % 2 == 0 else 3 * m * m
    rows.append((n, len(layerM), len(layerS), form, len(layerS) == form))
print('(3) count, classes of M, screw images, closed form, agree:')
for r in rows:
    print('   ', r)
mcount = all(r[1] == 2 ** (r[0] + 1) - 1 for r in rows)
print('    all agree:', all(r[4] for r in rows), '; M classes are 2^(n+1)-1:', mcount)
words3 = [''.join(t) for t in itertools.product('xyz', repeat=3)]
pairs = [(u, v) for u, v in itertools.combinations(words3, 2)
         if word_map(u, L) == word_map(v, L) and mm(mm(MX[u[0]], MX[u[1]]), MX[u[2]]) != mm(mm(MX[v[0]], MX[v[1]]), MX[v[2]])]
print('    pairs of count 3 one screw but two classes of M:', pairs)

# ---- (B) Heisenberg over Z[w], extended by the sixth turns: (p, t, k)(q, s, l) = (p + w^k q, t + s + det(p, w^k q), k + l)
def hm(A, B):
    p, t, k = A; q, s, l = B
    q2 = rot(k, q)
    return (add(p, q2), t + s + det(p, q2), (k + l) % 6)
def hp(A, n):   # A n times, n >= 1, from A
    R = A
    for _ in range(n - 1):
        R = hm(R, A)
    return R
ONE = ((0, 0), 0, 0)
x1, x2, x3 = ((1, 0), 1, 3), ((1, 0), -1, 2), ((0, 0), 0, 1)
c = hp(x1, 2)
def hinv(A):
    p, t, k = A
    q = neg(rot(-k, p))
    B = (q, 0, (-k) % 6)
    return (q, -hm(A, B)[1], (-k) % 6)
a, b = x1, hinv(x2)
checks = {
    'x1 x2 x3 = 1': hm(hm(x1, x2), x3) == ONE,
    'x3^6 = 1': hp(x3, 6) == ONE,
    'aa = bbb': hp(a, 2) == hp(b, 3),
    '(b^-1 a)^6 = 1': hp(hm(hinv(b), a), 6) == ONE,
    'the lap aa central': all(hm(c, g) == hm(g, c) for g in (x1, x2, x3)),
    'the lap a vertical translation, nonzero': c[0] == (0, 0) and c[2] == 0 and c[1] != 0,
    'lap^k vertical k times the lap, k = 1..12': all(hp(c, k) == ((0, 0), k * c[1], 0) for k in range(1, 13)),
}
print('(4) the lap', c, '(vertical in units of sqrt(3)/4):', checks)

# ---- (C) classes of a monoid of ties by union-find over all words of count k (ties keep the count)
def classes(k, rules):
    words = [''.join(t) for t in itertools.product('xyz', repeat=k)]
    idx = {w: i for i, w in enumerate(words)}
    par = list(range(len(words)))
    def f(i):
        while par[i] != i:
            par[i] = par[par[i]]
            i = par[i]
        return i
    for w in words:
        for l, r in rules:
            for u, v in ((l, r), (r, l)):
                i = w.find(u)
                while i >= 0:
                    x, y = f(idx[w]), f(idx[w[:i] + v + w[i + len(u):]])
                    if x != y:
                        par[x] = y
                    i = w.find(u, i + 1)
    return len({f(i) for i in range(len(words))})
TIE = [('yx', 'xz'), ('xz', 'zy')]
CLOSE = [('xxx', 'zxy'), ('yyy', 'xyz'), ('zzz', 'yzx')]
holds = all(word_map(u, L) == word_map(v, L) for u, v in TIE + CLOSE)
agree = [(r[0], classes(r[0], TIE + CLOSE), r[2]) for r in rows if r[0] <= 11]
six = classes(6, TIE + [('xxxxxx', 'yxyxyx'), ('yyyyyy', 'yxyxyx'), ('zzzzzz', 'yxyxyx')])
print('(5) the screw model holds the ties and the closing ties:', holds, '; (count, monoid classes, screw images):', agree,
      '; agree:', all(a == b for _, a, b in agree), '; the sixth powers tied to the lap alone, classes at count 6:', six)
ok = (tie and sixes and mcount and all(checks.values()) and all(r[4] for r in rows) and holds
      and all(a == b for _, a, b in agree) and len(agree) == 11 and six == 124)
print('ALL', ok)
sys.exit(0 if ok else 1)
