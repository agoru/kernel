"""The tetrahedral assembly as a layout of the tree of the amalgam (python3 -I layout.py; standard library only).

G0 = S3 *_{Z2} Z6, the group of Q6 modulo L, with S3 = <X, Y> acting on three points and Z6 = <x>,
x^3 = X. Its tree T has the cosets of S3 (the TriStars) and of <x> (the hosts) as vertices and the cosets of <X> as
edges: a TriStar stands on three hosts and three TriStars meet at each host. A subgroup Gamma acting freely on T with
a finite quotient is the stabilizer of a point of the G0-set G0/Gamma, on which S3 and <x> act freely; its TriStars,
hosts and edges are the orbits of S3, <x> and <X>. Gamma is normal exactly when the permutation group of G0/Gamma is
regular (transitive, and the stabilizer of one point trivial).

 T1 The layout of the tetrahedral assembly: four TriStars, four hosts, TriStar t on the three hosts other than t (any two TriStars
    share two hosts). Up to isomorphism, every such G0-set has the 24 points (t, s), s in S3, with S3 acting on the
    left; right multiplication inside one TriStar is an automorphism and permutes its three edges as S3, so TriStar
    t's k-th edge may be taken to its k-th host. Then x is fixed by a cyclic order of the three edges at each host
    and, at the second and third edge of that order, the point that x reaches (x^3 = X fixes the rest): 2 * 4 choices
    per host, 4096 in all. Each is checked to be a free action with this incidence; all are transitive, none is
    regular. So no subgroup of G0 acting freely on T with this quotient is normal (the tetrahedral assembly of the article).
 T2 The same test on a regular action: the regular action of S3 x Z3 on itself, x read as (X, 1), passes it
    (three TriStars, three hosts, each TriStar on each host).
 T3 The words [a b e], [a d f], [c d e], [c b f], read with the order of the places as the cyclic order of the loads
    at each centre and each load as an edge joining the two centres it is written at (a line of the first drawing of
    the tetrahedral assembly in the article, no leg), form a rotation system whose faces (Heffter, Edmonds) are four,
    each bounded by three such edges: Euler characteristic 2, a sphere, and the loads around the faces are those of the
    pairs on the hosts 1 to 4 of that drawing, {a, d, e}, {a, b, f}, {b, c, e}, {c, d, f} (a = a21, b = a32, c = a43,
    d = a41, e = a31, f = a42).
 T4 The other orientation: the listing (a, b, e), (a, f, d), (e, c, d), (b, c, f), read the same way, has two
    faces, of 4 and 8 darts: a torus. Of the 16 ways to reverse some of its four words, exactly 2 give the sphere.
 T5 The layout written as ties. Read the letters on the 24 points (x as built, y = Z x Z, z = Y x Y, Z the third
    transposition; the six clauses and x^6 = 1 are checked there). A tie u ~ v writes u v^-1, of even length
    (the group reading of the article), so ties can write the elements of even length of Gamma, the stabilizer of
    the point 0 and of the length mod 2 (Schreier generators, as words in x, y, z, a^-1 written a^5). With them as
    relators beside those of G0, the coset enumeration of cosets.py gives a group of order 2 with x, y, z equal, at
    all 4096: the letters are tied modulo L. With the elements of length 0 mod 6 alone, order 6 with the letters equal
    at 4088 and order 18 with the letters apart at 8."""
import os
import sys
from itertools import permutations, product

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cosets import enumerate_cosets, certify, word   # noqa: E402

S3 = list(permutations(range(3)))


def mul(a, b):   # a after b
    return tuple(a[b[i]] for i in range(3))


X = (1, 0, 2)
Y = (0, 2, 1)


def compose(p, q):   # p after q
    return [p[q[i]] for i in range(len(q))]


def inverse(p):
    r = [0] * len(p)
    for i, j in enumerate(p):
        r[j] = i
    return r


def report(name, ok):
    print('%s %s' % ('PASS' if ok else 'FAIL', name))
    return ok


def orbits(gens, n):
    seen, out = set(), []
    for p in range(n):
        if p in seen:
            continue
        orb, todo = {p}, [p]
        while todo:
            q = todo.pop()
            for g in gens:
                if g[q] not in orb:
                    orb.add(g[q])
                    todo.append(g[q])
        seen |= orb
        out.append(frozenset(orb))
    return out


def regular(gens, n):
    """None if not transitive; else whether every Schreier generator of the stabilizer of 0 is the identity."""
    word = {0: list(range(n))}
    queue = [0]
    while queue:
        p = queue.pop()
        for g in gens:
            q = g[p]
            if q not in word:
                word[q] = compose(g, word[p])
                queue.append(q)
    if len(word) < n:
        return None
    ident = list(range(n))
    return all(compose(inverse(word[g[p]]), compose(g, word[p])) == ident for p in range(n) for g in gens)


def free_with_incidence(x, gx, gy, n, incidence):
    """x of order 6 with x^3 = X, S3 and <x> free, and the quotient incidence as given (TriStar -> set of hosts)."""
    if compose(x, compose(x, x)) != gx:
        return False
    x2 = compose(x, x)
    if any(x[p] == p or x2[p] == p for p in range(n)):
        return False
    stars = orbits([gx, gy], n)
    hosts = orbits([x], n)
    edges = orbits([gx], n)
    if any(len(o) != 6 for o in stars + hosts) or any(len(e) != 2 for e in edges):
        return False
    star_of = {p: i for i, o in enumerate(stars) for p in o}
    host_of = {p: i for i, o in enumerate(hosts) for p in o}
    inc = {}
    for e in edges:
        p = min(e)
        inc.setdefault(star_of[p], []).append(host_of[p])
    if any(len(set(v)) != 3 for v in inc.values()):
        return False
    got = sorted(sorted(map(frozenset, inc.values()), key=sorted))
    return incidence(len(stars), len(hosts), got)


# T1
PTS = [(t, s) for t in range(4) for s in S3]
IDX = {p: i for i, p in enumerate(PTS)}
PX = [IDX[(t, mul(X, s))] for (t, s) in PTS]
PY = [IDX[(t, mul(Y, s))] for (t, s) in PTS]
EDGES = {}
for t in range(4):
    seen = []
    for s in S3:
        e = sorted({IDX[(t, s)], IDX[(t, mul(X, s))]})
        if e not in seen:
            seen.append(e)
    EDGES[t] = seen
HOSTS = {h: [t for t in range(4) if t != h] for h in range(4)}
EDGE_AT = {(t, h): EDGES[t][[g for g in range(4) if g != t].index(h)] for t in range(4) for h in range(4) if h != t}


def build_x(hands, choices):
    x = [None] * 24
    for h in range(4):
        cyc = HOSTS[h] if hands[h] == 0 else HOSTS[h][::-1]
        es = [EDGE_AT[(t, h)] for t in cyc]
        p0, p1, p2 = es[0][0], es[1][choices[h][0]], es[2][choices[h][1]]
        seq = [p0, p1, p2, PX[p0], PX[p1], PX[p2]]
        for k in range(6):
            x[seq[k]] = seq[(k + 1) % 6]
    return x


def tet_incidence(ns, nh, got):
    # four TriStars on four hosts, each TriStar missing a different host, so any two share two hosts
    return ns == 4 and nh == 4 and len(got) == 4 and len({frozenset(range(4)) - g for g in got}) == 4 \
        and all(len(a & b) == 2 for a in got for b in got if a != b)


def t1():
    total = valid = transitive = reg = 0
    for hands in product((0, 1), repeat=4):
        for ch in product(product((0, 1), repeat=2), repeat=4):
            x = build_x(hands, ch)
            total += 1
            if not free_with_incidence(x, PX, PY, 24, tet_incidence):
                continue
            valid += 1
            r = regular([x, PX, PY], 24)
            if r is not None:
                transitive += 1
                reg += bool(r)
    ok = total == valid == transitive == 4096 and reg == 0
    return report('T1 the tetrahedral layout: %d actions, %d free with the incidence, %d transitive, %d regular'
                  % (total, valid, transitive, reg), ok)


# T2
def t2():
    K = [(s, c) for s in S3 for c in range(3)]
    kidx = {k: i for i, k in enumerate(K)}

    def kperm(g):
        return [kidx[(mul(g[0], s), (g[1] + c) % 3)] for (s, c) in K]
    kx, kX, kY = kperm((X, 1)), kperm((X, 0)), kperm((Y, 0))

    def k33(ns, nh, got):
        return ns == 3 and nh == 3 and all(g == frozenset(range(3)) for g in got)
    ok = free_with_incidence(kx, kX, kY, 18, k33) and regular([kx, kX, kY], 18) is True
    return report('T2 control: S3 x Z3 on itself, three TriStars on three hosts, regular', ok)


# T3, T4
def faces(words):
    places = {}
    for t, w in enumerate(words):
        for i, load in enumerate(w):
            places.setdefault(load, []).append((t, i))
    assert all(len(v) == 2 for v in places.values())
    theta = {d: e for a, b in places.values() for d, e in ((a, b), (b, a))}
    rho = {(t, i): (t, (i + 1) % 3) for t in range(len(words)) for i in range(3)}
    left, out = set(rho), []
    while left:
        d = min(left)
        orbit = []
        while d in left:
            left.discard(d)
            orbit.append(d)
            d = rho[theta[d]]
        out.append(orbit)
    return out


def euler(words):
    return len(words) - 3 * len(words) // 2 + len(faces(words))


def loads(words, face):
    return frozenset(words[t][i] for t, i in face)


VERTICES = {frozenset('ade'), frozenset('abf'), frozenset('bce'), frozenset('cdf')}


def t3():
    tet = [('a', 'b', 'e'), ('a', 'd', 'f'), ('c', 'd', 'e'), ('c', 'b', 'f')]
    fs = faces(tet)
    ok = euler(tet) == 2 and sorted(len(f) for f in fs) == [3, 3, 3, 3] and {loads(tet, f) for f in fs} == VERTICES
    return report('T3 [a b e], [a d f], [c d e], [c b f]: Euler characteristic %d, faces of %s darts, the hosts of '
                  'the drawing %s' % (euler(tet), sorted(len(f) for f in fs), {loads(tet, f) for f in fs} == VERTICES), ok)


def t4():
    listing = [('a', 'b', 'e'), ('a', 'f', 'd'), ('e', 'c', 'd'), ('b', 'c', 'f')]
    sizes = sorted(len(f) for f in faces(listing))
    spheres = 0
    for flips in product((0, 1), repeat=4):
        ws = [w[::-1] if f else w for w, f in zip(listing, flips)]
        if euler(ws) == 2:
            spheres += 1
    ok = euler(listing) == 0 and sizes == [4, 8] and spheres == 2
    return report('T4 control: the listing (a, b, e), (a, f, d), (e, c, d), (b, c, f) as words: Euler characteristic %d, '
                  'faces of %s darts; %d of 16 reversals give the sphere' % (euler(listing), sizes, spheres), ok)


# T5
PZ = [IDX[(t, mul((2, 1, 0), s))] for (t, s) in PTS]
TAU = {'x': {'y': 'z', 'z': 'y'}, 'y': {'x': 'z', 'z': 'x'}, 'z': {'x': 'y', 'y': 'x'}}
RELS = [word(a * 6, 'xyz') for a in 'xyz']
RELS += [word(b + a * 3 + TAU[a][b].upper() + a.upper() * 3, 'xyz') for a in 'xyz' for b in 'xyz' if a != b]


def letters(x):
    return {'x': x, 'y': compose(PZ, compose(x, PZ)), 'z': compose(PY, compose(x, PY))}


def act(perms, w):
    p = list(range(24))
    for a in w:
        p = compose(p, perms[a])
    return p


def image(perms, w, i):
    """act(perms, w)[i], the image of the one point i, read from the last letter of w to the first"""
    for a in reversed(w):
        i = perms[a][i]
    return i


def even_words(perms, m):
    """Schreier generators of the stabilizer of (0, 0) in the points times the length mod m, as words"""
    rep, queue = {(0, 0): ''}, [(0, 0)]
    while queue:
        pt = queue.pop(0)
        for a in 'xyz':
            q = (perms[a][pt[0]], (pt[1] + 1) % m)
            if q not in rep:
                rep[q] = a + rep[pt]
                queue.append(q)
    return [''.join(c * 5 for c in reversed(rep[(perms[a][pt[0]], (pt[1] + 1) % m)])) + a + u
            for pt, u in rep.items() for a in 'xyz']


def canonical(perms, n=24):
    """the class of the G0-set up to isomorphism: the least relabelling, over every base point, of x, y, z by the order
    in which a search from the base point first reaches each point (the action is transitive, so this is a complete
    invariant of the isomorphism class)"""
    best = None
    for b in range(n):
        lab, order = {b: 0}, [b]
        for p in order:
            for a in 'xyz':
                q = perms[a][p]
                if q not in lab:
                    lab[q] = len(order)
                    order.append(q)
        if len(order) != n:
            return None
        form = tuple(tuple(lab[perms[a][p]] for p in order) for a in 'xyz')
        if best is None or form < best:
            best = form
    return best


def t5():
    """the quotient depends on the G0-set up to isomorphism alone: an isomorphism maps the stabilizer of a point to the
    stabilizer of its image, a conjugate of it, the length mod m is kept by conjugation (every relator of G0 keeps it),
    and a subgroup and its conjugates have one normal closure. So one enumeration per class, counted with its size."""
    tally = {}
    clauses = True
    classes = {}
    for hands in product((0, 1), repeat=4):
        for ch in product(product((0, 1), repeat=2), repeat=4):
            perms = letters(build_x(hands, ch))
            clauses &= all(act(perms, b + a * 3) == act(perms, a * 3 + TAU[a][b]) for a in 'xyz' for b in 'xyz'
                           if a != b) and all(act(perms, a * 6) == list(range(24)) for a in 'xyz')
            c = canonical(perms)
            clauses &= c is not None
            classes.setdefault(c, [perms, 0])[1] += 1
    for perms, size in classes.values():
        for m in (2, 6):
            gens = even_words(perms, m)
            clauses &= all(image(perms, g, 0) == 0 and len(g) % m == 0 for g in gens)
            rels = RELS + [word(g, 'xyz') for g in gens]
            table = enumerate_cosets(3, rels)
            clauses &= certify(table, rels)
            key = (m, len(table), all(r[0] == r[2] == r[4] for r in table))
            tally[key] = tally.get(key, 0) + size
    ok = clauses and tally == {(2, 2, True): 4096, (6, 6, True): 4088, (6, 18, False): 8}
    return report('T5 the layout as ties: (length mod m, order modulo L, letters equal) -> structures: %s'
                  ' (%d classes up to isomorphism)' % (sorted(tally.items()), len(classes)), ok)

if __name__ == '__main__':
    results = [t1(), t2(), t3(), t4(), t5()]
    print('ALL', all(results))
    sys.exit(0 if all(results) else 1)
