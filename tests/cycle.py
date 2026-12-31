"""The cycle, the residues, the rotation, the half twists, the shadows and the rotation systems of a layout (python3 -I
cycle.py; standard library only).

The group G of Q6 is read in (H x| S3) x Z, H = Z3 * Z3 * Z3, the letter a read as (s_a^-1, tau_a, 1), as in apart.py;
G embeds there, and two words are equal in Q6 exactly when they have one value. The heap reads a word as its length
and the product of the tau_a in S3. s_m is the substitution a -> a^m; r is the rotation
x -> y -> z -> x, realized by the turn x^3 z^3 (and by x^3 y^3 in the other sense).

 Y1 The rotation: b x^3 z^3 = x^3 z^3 r(b) at each letter b, (x^3 z^3)^3 = x^18 = L^3, and x^3 z^3 is no power of L:
    conjugation by x^3 z^3 is r, of order three, and three turns are the conjugation by the central L^3.
 Y2 The views: s_5 is one to one, s_3 ties exactly the pairs the heap identifies, and the rotation keeps both views
    and that of Q6, at every pair of words of one length to 5 letters.
 Y3 The full cycle: s_(m+6)(w) = s_m(w) L^|w| at m = 1, 3, 5 and every word to 4 letters.
 Y4 The shadows, pairs of classes of Q6 tied by s_3 and apart: 108 at the length 3 and 7,038 at the length 5; among
    them (xx, yy) (by the length 2 of their own), the six quandle relations (b a, a tau_a(b)) and the braid relation
    (xyx, yxy).
 Y5 The half twists, R = x^3 y^3, R' = x^3 z^3: (a^3 L^j)^2 = L^(2j+1) and
    (R L^j)^3 = (R' L^j)^3 = L^(3j+3) at j = 0 to 4; at n = 1, 3, 5, 7, a^(9n) = a^3 L^((3n-1)/2) and
    s_n(R) = R L^(n-1); d = x^3 y^3 x^3 = z^9; R a^9 = r(a)^9 R at each letter; R x^3 = z^9, R y^3 = x^9,
    R z^3 = y^9, so x^9, y^9, z^9, R and L give the cubes.
 Y6 The screw: every power of a letter maps into {1, tau_a} in S3, and R and R' to
    3-cycles, so no conjugate of an element of a host's stabilizer turns a TriStar's legs; no power (x R)^k,
    k = 1 to 36, is a power of L.
 Y7 The rotation systems of the 4096 tetrahedral layouts of layout.py T1: at every host the cyclic
    order of its slots read along x is one; 128 of the actions have Gamma in G0+ (a 2-colouring of the points that
    every generator reverses), and there the order of the legs read along X Y at the points of one colour is one at
    each TriStar, the reverse at the other colour. The two maps of each are Petrie duals of genera {0, 1} 2 times,
    {1, 1} 6, {1, 2} 40 and {2, 2} 80, and the 128 pairs are the 256 rotation systems of the cube graph, each once.
 Y8 The genera over all rotation systems: 0 to 2 at the cube graph (2, 54, 200), 0 to 3 at the
    hexagonal prism (2, 110, 1328, 2656), 1 to 4 at the Heawood graph (16, 1008, 10880, 4480), 1 to 5 at the Pappus
    graph (4, 360, 25380, 171888, 64512); the Gray graph (LCF [-25, 7, -7, 13, -13, 25]^9) is cubic, bipartite, of 54
    vertices and girth 8, with a rotation system of one face, genus 14; the graphs of the tetrahedron and of the
    dodecahedron are not bipartite.
"""
import itertools
import os
import sys

OK = True


def check(name, cond):
    global OK
    print(name, bool(cond))
    OK = OK and bool(cond)


ID = (0, 1, 2)
LET = 'xyz'
R = {'x': 'y', 'y': 'z', 'z': 'x'}


def tau(a):
    b, c = [i for i in range(3) if i != a]
    p = [0, 1, 2]
    p[b], p[c] = c, b
    return tuple(p)


def pmul(p, q):
    return tuple(p[q[i]] for i in range(3))


def hmul(h1, h2):
    h = list(h1)
    for f, e in h2:
        if h and h[-1][0] == f:
            e2 = (h[-1][1] + e) % 3
            h.pop()
            if e2:
                h.append((f, e2))
        else:
            h.append((f, e))
    return tuple(h)


def mul(g1, g2):
    (h1, p1, n1), (h2, p2, n2) = g1, g2
    return (hmul(h1, tuple((p1[f], e) for f, e in h2)), pmul(p1, p2), n1 + n2)


GEN = {LET[a]: (((a, 2),), tau(a), 1) for a in range(3)}
ONE = ((), ID, 0)


def val(w):
    g = ONE
    for ch in w:
        g = mul(g, GEN[ch])
    return g


def heap(w):
    v = val(w)
    return (v[1], v[2])


def s(m, w):
    return ''.join(ch * m for ch in w)


def rot(w):
    return ''.join(R[ch] for ch in w)


def words(n):
    return [''.join(p) for p in itertools.product(LET, repeat=n)]


# Y1
t = 'xxxzzz'
check('Y1 b x^3z^3 = x^3z^3 r(b) at each letter', all(val(b + t) == val(t + R[b]) for b in LET))
check('Y1 (x^3z^3)^3 = x^18', val(t * 3) == val('x' * 18))
check('Y1 x^3z^3 is no power of L', all(val(t) != val('x' * (6 * k)) for k in range(4)))

# Y2
y2 = True
for n in range(1, 6):
    ws = words(n)
    for u, v in itertools.combinations(ws, 2):
        q = val(u) == val(v)
        h = heap(u) == heap(v)
        y2 &= (q == (val(s(5, u)) == val(s(5, v))))
        y2 &= (h == (val(s(3, u)) == val(s(3, v))))
        y2 &= (q == (val(rot(u)) == val(rot(v))))
        y2 &= (h == (heap(rot(u)) == heap(rot(v))))
check('Y2 s_5 one to one, s_3 ties exactly the heap pairs, the rotation keeps the views, lengths to 5', y2)

# Y3
check('Y3 s_(m+6)(w) = s_m(w) L^|w|, m = 1, 3, 5, words to 4 letters',
      all(val(s(m + 6, w)) == val(s(m, w) + 'x' * (6 * len(w))) for m in (1, 3, 5) for k in range(1, 5)
          for w in words(k)))


# Y4
def shadows(n):
    classes = {}
    for w in words(n):
        classes.setdefault(val(w), w)
    reps = list(classes.values())
    return sum(1 for u, v in itertools.combinations(reps, 2) if val(s(3, u)) == val(s(3, v))), len(reps)


c3, k3 = shadows(3)
c5, k5 = shadows(5)
print('classes', k3, k5, 'shadows', c3, c5)
check('Y4 108 shadows at the length 3 and 7,038 at 5', (k3, k5, c3, c5) == (27, 207, 108, 7038))
ex = [('xx', 'yy'), ('xyx', 'yxy')] + [(b + a, a + LET[tau(LET.index(a))[LET.index(b)]]) for a in LET for b in LET
                                       if b != a]
check('Y4 (xx, yy), the six quandle relations and (xyx, yxy) are shadows',
      len(ex) == 8 and all(val(u) != val(v) and val(s(3, u)) == val(s(3, v)) for u, v in ex))


# Y5
L6 = 'x' * 6
Rw, Rpw = 'xxxyyy', 'xxxzzz'


def Lp(k):
    return L6 * k


y5 = all(val((a * 3 + Lp(j)) * 2) == val(Lp(2 * j + 1)) for a in LET for j in range(5))
y5 &= all(val((T + Lp(j)) * 3) == val(Lp(3 * j + 3)) for T in (Rw, Rpw) for j in range(5))
check('Y5 (a^3 L^j)^2 = L^(2j+1), (R L^j)^3 = (R\' L^j)^3 = L^(3j+3), j = 0 to 4', y5)
check('Y5 a^(9n) = a^3 L^((3n-1)/2), s_n(R) = R L^(n-1), s_n(R\') = R\' L^(n-1), n = 1, 3, 5, 7',
      all(val(a * (9 * n)) == val(a * 3 + Lp((3 * n - 1) // 2)) for a in LET for n in (1, 3, 5, 7))
      and all(val(s(n, T)) == val(T + Lp(n - 1)) for T in (Rw, Rpw) for n in (1, 3, 5, 7)))
check('Y5 d = x^3 y^3 x^3 = z^9, R a^9 = r(a)^9 R, R x^3 = z^9, R y^3 = x^9, R z^3 = y^9',
      val('xxxyyyxxx') == val('z' * 9) and all(val(Rw + a * 9) == val(R[a] * 9 + Rw) for a in LET)
      and val(Rw + 'xxx') == val('z' * 9) and val(Rw + 'yyy') == val('x' * 9) and val(Rw + 'zzz') == val('y' * 9))

# Y6
def porder(p):
    k, q = 1, p
    while q != ID:
        q, k = pmul(q, p), k + 1
    return k


check('Y6 every power of a letter maps to 1 or tau_a in S3; R and R\' map to 3-cycles',
      all(val(LET[a] * m)[1] in (ID, tau(a)) for a in range(3) for m in range(12))
      and porder(val(Rw)[1]) == 3 and porder(val(Rpw)[1]) == 3)
check('Y6 no power (x R)^k, k = 1 to 36, is a power of L',
      all(not (val(('x' + Rw) * k)[0] == () and val(('x' + Rw) * k)[1] == ID) for k in range(1, 37)))

# Y7
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import layout as LY   # noqa: E402


def compose(p, q):
    return [p[q[i]] for i in range(len(q))]


def cyc3(t):
    i = t.index(min(t))
    return tuple(t[i:] + t[:i])


def two_colouring(gens, n):
    col, todo = {0: 0}, [0]
    while todo:
        p = todo.pop()
        for g in gens:
            q = g[p]
            if q not in col:
                col[q] = 1 - col[p]
                todo.append(q)
            elif col[q] != 1 - col[p]:
                return None
    return col


def map_genus(V, E, darts_next, other_end):
    """Faces of a map given at each vertex by the next spoke after a spoke, other_end(v, e) the vertex across e."""
    seen, F = set(), 0
    for d in darts_next:
        if d in seen:
            continue
        F += 1
        while d not in seen:
            seen.add(d)
            v, e = d
            w = other_end(v, e)
            d = (w, darts_next[(w, e)])
    return (2 - (V - E + F)) // 2


SPOKE = {}
for (t, h), e in LY.EDGE_AT.items():
    for p in e:
        SPOKE[p] = (t, h)
X, Y = LY.PX, LY.PY
U = compose(X, Y)
U2 = compose(U, U)
consistent, odd, census, systems = True, 0, {}, set()
for hands in itertools.product((0, 1), repeat=4):
    for ch in itertools.product(itertools.product((0, 1), repeat=2), repeat=4):
        x = LY.build_x(hands, ch)
        x2 = compose(x, x)
        sigma = {}
        for h, P in enumerate(LY.orbits([x], 24)):
            o = {cyc3([SPOKE[p][0], SPOKE[x[p]][0], SPOKE[x2[p]][0]]) for p in P}
            hs = {SPOKE[p][1] for p in P}
            consistent &= len(o) == 1 and len(hs) == 1
            sigma[hs.pop()] = o.pop()
        col = two_colouring([x, X, Y], 24)
        if col is None:
            odd += 1
            continue
        rho = {}
        for O in LY.orbits([X, Y], 24):
            o0 = {cyc3([SPOKE[p][1], SPOKE[U[p]][1], SPOKE[U2[p]][1]]) for p in O if col[p] == 0}
            o1 = {cyc3([SPOKE[p][1], SPOKE[U[p]][1], SPOKE[U2[p]][1]]) for p in O if col[p] == 1}
            ts = {SPOKE[p][0] for p in O}
            consistent &= len(o0) == 1 and len(o1) == 1 and len(ts) == 1
            a = o0.pop()
            consistent &= o1.pop() == cyc3([a[0], a[2], a[1]])
            rho[ts.pop()] = a
        gen = []
        for sgn in (1, -1):
            nxt = {}
            for h, o in sigma.items():
                for k in range(3):
                    nxt[(('h', h), o[k])] = o[(k + 1) % 3]
            for t, o in rho.items():
                oo = o if sgn > 0 else (o[0], o[2], o[1])
                for k in range(3):
                    nxt[(('t', t), oo[k])] = oo[(k + 1) % 3]
            # a dart (v, e): at a host h, e names the TriStar t across; at a TriStar t, e names the host h across
            dn = {}
            for (v, e), f in nxt.items():
                key = (v, (e, v[1]) if v[0] == 'h' else (v[1], e))
                dn[key] = (f, v[1]) if v[0] == 'h' else (v[1], f)
            gen.append(map_genus(8, 12, dn, lambda v, e: ('t', e[0]) if v[0] == 'h' else ('h', e[1])))
            systems.add((tuple(sorted(sigma.items())), tuple(sorted(rho.items())) if sgn > 0 else
                         tuple(sorted((t, cyc3([o[0], o[2], o[1]])) for t, o in rho.items()))))
        key = tuple(sorted(gen))
        census[key] = census.get(key, 0) + 1
print('Y7 even', 4096 - odd, 'census', sorted(census.items()), 'rotation systems', len(systems))
check('Y7 the host orders are one at each host; 128 actions with Gamma in G0+, the TriStar orders one per colour',
      consistent and odd == 3968)
check('Y7 Petrie pairs {0,1} 2, {1,1} 6, {1,2} 40, {2,2} 80, covering the 256 rotation systems once',
      census == {(0, 1): 2, (1, 1): 6, (1, 2): 40, (2, 2): 80} and len(systems) == 256)


# Y8
def graph(edges):
    adj = {}
    for a, b in edges:
        adj.setdefault(a, []).append(b)
        adj.setdefault(b, []).append(a)
    for v in adj:
        adj[v].sort()
    return adj


def _bip(adj):
    col, todo = {}, []
    for s0 in adj:
        if s0 in col:
            continue
        col[s0] = 0
        todo.append(s0)
        while todo:
            v = todo.pop()
            for u in adj[v]:
                if u not in col:
                    col[u] = 1 - col[v]
                    todo.append(u)
                elif col[u] == col[v]:
                    return False
    return True


def genus(adj, rot):
    seen, F = set(), 0
    for v in adj:
        for u in adj[v]:
            if (v, u) in seen:
                continue
            F += 1
            d = (v, u)
            while d not in seen:
                seen.add(d)
                a, b = d
                nb = adj[b]
                d = (b, nb[(nb.index(a) + rot[b]) % 3])
    V, E = len(adj), sum(len(n) for n in adj.values()) // 2
    return (2 - (V - E + F)) // 2


def distribution(adj):
    dist = {}
    vs = list(adj)
    for bits in itertools.product((1, -1), repeat=len(vs)):
        g = genus(adj, dict(zip(vs, bits)))
        dist[g] = dist.get(g, 0) + 1
    return tuple(dist.get(g, 0) for g in range(min(dist), max(dist) + 1)), min(dist)


def lcf(n, jumps):
    return graph([(i, (i + 1) % n) for i in range(n)]
                 + [(i, (i + jumps[i % len(jumps)]) % n) for i in range(n) if i < (i + jumps[i % len(jumps)]) % n])


CUBE = graph([(a, a ^ (1 << i)) for a in range(8) for i in range(3) if a < a ^ (1 << i)])
PRISM = graph([(i, (i + 1) % 6) for i in range(6)] + [(6 + i, 6 + (i + 1) % 6) for i in range(6)]
              + [(i, 6 + i) for i in range(6)])
HEAWOOD = lcf(14, [5, -5])
PAPPUS = lcf(18, [5, 7, -7, 7, -7, -5])
GRAY = lcf(54, [-25, 7, -7, 13, -13, 25])
K4 = graph([(a, b) for a in range(4) for b in range(a + 1, 4)])
DODECA = graph([(i, (i + 1) % 10) for i in range(10)] + [(10 + i, 10 + (i + 2) % 10) for i in range(10)]
               + [(i, 10 + i) for i in range(10)])
want = [(CUBE, ((2, 54, 200), 0)), (PRISM, ((2, 110, 1328, 2656), 0)), (HEAWOOD, ((16, 1008, 10880, 4480), 1)),
        (PAPPUS, ((4, 360, 25380, 171888, 64512), 1))]
check('Y8 the genus distributions of the cube graph, the hexagonal prism, the Heawood and the Pappus graphs',
      all(all(len(n) == 3 for n in G.values()) and _bip(G) and distribution(G) == d for G, d in want))


def girth(adj):
    best = None
    for s0 in adj:
        dist, par, todo = {s0: 0}, {s0: None}, [s0]
        for v in todo:
            for u in adj[v]:
                if u not in dist:
                    dist[u], par[u] = dist[v] + 1, v
                    todo.append(u)
                elif par[v] != u:
                    c = dist[u] + dist[v] + 1
                    best = c if best is None else min(best, c)
    return best


CERT = '---+++--++-------+-+++++-+-+--+++-+++-+--+-++++++-+--+'
check('Y8 the Gray graph: cubic, bipartite, 54 vertices, girth 8, a rotation system of one face, genus 14',
      len(GRAY) == 54 and all(len(n) == 3 for n in GRAY.values()) and _bip(GRAY) and girth(GRAY) == 8
      and genus(GRAY, {v: (1 if CERT[v] == '+' else -1) for v in range(54)}) == 14)
check('Y8 the graphs of the tetrahedron and of the dodecahedron are cubic and not bipartite',
      all(all(len(n) == 3 for n in G.values()) and not _bip(G) for G in (K4, DODECA)))

print('ALL', OK)
sys.exit(0 if OK else 1)
