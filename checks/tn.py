"""The ties T_n inside a shell: what reading back adds, and that finitely many ties of rows give all of it
(python3 -I tn.py; standard library only, with toddcoxeter.py beside it).

The shell at n, kept form (the count kept): M = <x, y, z | yx ~ xz ~ zy> with the leg closed, x^n ~ y^n ~ z^n. Every
tie keeps the count, so its classes at count k are the components of the one-step substitutions among the 3^k rows of
k legs: a union-find over all of them, exact. The unit form, the model of the shell with reading back, is a shadow
(x^n tied to nothing), read here only as a model: a row is read
as (its element of G_n = B3 / <<x^n>>, its count), x = s, y = t, z = s^-1 t s, G_n enumerated by toddcoxeter.py
(orders 6, 24, 96, 600), the element read as the image of one point under the regular action. [argument] This model
is the kept form's group with the count: there x^n = y^n is central, and B3 / <<x^n central>> embeds in G_n x Z.

T_n is built count by count, and nothing is picked: at count k the classes of the kept form, with the groups of T_n
found at lower counts, are compared with the unit form's; every class of the unit form that holds two or more of
them is one group of T_n at count k (all its rows tied). The claim is where the groups fall, how many, and that none
is needed beyond them to the bound.
  N1  [exact] The kept form refines the unit form at every count (its ties hold in the model).
  N2  [exact] With the count kept, a closed leg alone does not give cancellation: at n = 3 the kept form has 13, 22,
      34, 50 classes at counts 3 to 6 against 8 in the unit form; at n = 2, 5 classes of two legs against 3. The lap
      passes in front and is not read back: lap xy ~ lap zx at n = 2, lap xxy ~ lap zxx and lap xyz ~ lap yzx ~ lap zxy
      at n = 3, while xy, zx and xxy, zxx and xyz, yzx, zxy stay apart. By rows alone lap ~ x^6 at n = 2 and
      lap lap ~ x^12 at n = 3.
  N3  [exact] The groups of T_n: n = 2, one at 2 legs (the mirror tie xy ~ yz ~ zx); n = 3, four at 3 legs
      (xxy ~ zxx; xyy ~ yyz; yzz ~ zzx; xyz ~ yzx ~ zxy); n = 4, seven at 4 legs and three at 5; n = 5, ten at 5, six
      at 6, six at 7 and three at 9. None below n legs, and no other group to the bound.
  N4  [exact] After T_n the kept form agrees with the unit form at every count to the bound: 9 legs at n = 2, 3;
      8 at n = 4; 10 at n = 5. At a count with no group this is the content: the ties at lower counts, substituted
      in place, already give every tie of the unit form there; recomputed with T_n whole, count by count.
  N5  [exact] Two members. T1, the turn read back: x^(n-1) y ~ z x^(n-1), y^(n-1) z ~ x y^(n-1), z^(n-1) x ~ y z^(n-1);
      T2, the three rows of n legs xyz.., yzx.., zxy.. tied. Both hold in the unit form and not in the kept form,
      n = 2..5. At n = 2 T1 is the mirror tie and all of T; at n = 3 T1 and T2 together are all of T, neither alone;
      at n = 4, 5 they are not all of T.
Bounds: the counts named; every row of each count. Exit 1 on a FAIL; the last line is ALL True or ALL False."""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from toddcoxeter import w, inv, power, enumerate_cosets, certify   # noqa: E402

RESULTS = []


def check(name, ok, info=''):
    RESULTS.append(bool(ok))
    print(('PASS ' if ok else 'FAIL ') + name + ((': ' + str(info)) if info != '' else ''))


LET = 'xyz'
DIG = {c: i for i, c in enumerate(LET)}


def code(word):
    n = 0
    for c in word:
        n = 3 * n + DIG[c]
    return n


def word(n, k):
    s = []
    for _ in range(k):
        n, r = divmod(n, 3)
        s.append(LET[r])
    return ''.join(reversed(s))


# ---- the unit form: G_n by coset enumeration, a row read as the image of one point
def unit_images(n, K):
    tab, rels = enumerate_cosets([w('sts') + inv(w('tst')), power(w('s'), n)])
    assert certify(tab, rels)
    X, Y = tab[0], tab[2]
    Z = [tab[0][tab[2][tab[1][c]]] for c in range(len(X))]          # z = s^-1 t s, acting on the right
    act = [X, Y, Z]
    imgs = {1: [act[d][0] for d in range(3)]}
    for k in range(2, K + 1):
        prev = imgs[k - 1]
        imgs[k] = [act[d][prev[c]] for c in range(3 ** (k - 1)) for d in range(3)]
    return len(X), imgs


# ---- the kept form: union-find over the rows of count k, ties given as block maps of each length
def components(k, blockmaps):
    """blockmaps: {length L: dict block code -> class code} (blocks of one class are tied). Returns the root array."""
    N = 3 ** k
    par = list(range(N))

    def find(i):
        r = i
        while par[r] != r:
            r = par[r]
        while par[i] != r:
            par[i], i = r, par[i]
        return r
    for L, cmap in blockmaps.items():
        if L > k:
            continue
        mod = 3 ** L
        pows = [3 ** (k - L - i) for i in range(k - L + 1)]
        for v in range(N):
            for p in pows:
                blk = (v // p) % mod
                c = cmap.get(blk)
                if c is not None and c != blk:
                    a, b = find(v), find(v + (c - blk) * p)
                    if a != b:
                        par[a] = b
    return [find(i) for i in range(N)]


def tie_map(groups_of_rows):
    """block map of one length from groups of rows of that length (every row of a group tied to the others; groups
    that share a row are one)"""
    par = {}

    def find(c):
        while par.setdefault(c, c) != c:
            c = par[c]
        return c
    for g in groups_of_rows:
        codes = [code(r) for r in g]
        for c in codes[1:]:
            a, b = find(codes[0]), find(c)
            if a != b:
                par[a] = b
    return {c: find(c) for c in list(par)}


def base_maps(n, extra=()):
    """M's tie and the closed leg, plus extra ties (pairs or groups of rows), as block maps by length"""
    groups = [['yx', 'xz', 'zy'], ['x' * n, 'y' * n, 'z' * n]] + [list(g) for g in extra]
    by_len = {}
    for g in groups:
        by_len.setdefault(len(g[0]), []).append(g)
    return {L: tie_map(gs) for L, gs in by_len.items()}


def nclasses(roots):
    return len(set(roots))


def refines(roots, img):
    """each class of the kept form lies in one class of the unit form"""
    seen = {}
    for i, r in enumerate(roots):
        if seen.setdefault(r, img[i]) != img[i]:
            return False
    return True


def build_T(n, K, imgs, start_maps):
    """T_n count by count: returns ({k: number of groups}, maps with T_n, {k: (kept-alone classes, with T, unit)})"""
    maps = {L: dict(m) for L, m in start_maps.items()}
    groups_at, table, refine_ok = {}, {}, True
    for k in range(1, K + 1):
        roots = components(k, maps)
        img = imgs[k]
        refine_ok &= refines(roots, img)
        unit_classes = {}
        for i, r in enumerate(roots):
            unit_classes.setdefault(img[i], set()).add(r)
        split = [cl for cl in unit_classes.values() if len(cl) > 1]
        if split:
            groups_at[k] = len(split)
            # tie the rows of each unit class of count k: a block map of length k (the code first met in a class
            # stands for it; any member would give the same ties)
            cmap = {}
            rep = {}
            for i in range(3 ** k):
                rep.setdefault(img[i], i)
                cmap[i] = rep[img[i]]
            maps[k] = cmap
        table[k] = (nclasses(roots), len(unit_classes))
    return groups_at, maps, table, refine_ok


BOUND = {2: 9, 3: 9, 4: 8, 5: 10}
WANT_GROUPS = {2: {2: 1}, 3: {3: 4}, 4: {4: 7, 5: 3}, 5: {5: 10, 6: 6, 7: 6, 9: 3}}
LAP = 'yx' * 3

for n in range(2, 6):
    K = BOUND[n]
    order_g, imgs = unit_images(n, K)
    kept = base_maps(n)
    # N1, N2: the kept form alone
    alone = {}
    refine_alone = True
    for k in range(1, K + 1):
        roots = components(k, kept)
        refine_alone &= refines(roots, imgs[k])
        alone[k] = (nclasses(roots), len(set(imgs[k])))
    check('N1 n = %d: the kept form refines the unit form (|G_n| = %d), counts 1..%d' % (n, order_g, K), refine_alone)
    print('    n = %d, count: (kept form alone, unit form) %s' % (n, alone))
    if n == 3:
        check('N2 n = 3: the kept form alone has 13, 22, 34, 50 classes at counts 3..6, the unit form 8',
              [alone[k] for k in range(3, 7)] == [(13, 8), (22, 8), (34, 8), (50, 8)])
    if n == 2:
        check('N2 n = 2: 5 classes of two legs against 3', alone[2] == (5, 3))
    # N3, N4: T_n
    groups_at, maps, table, refine_ok = build_T(n, K, imgs, kept)
    check('N3 n = %d: the groups of T_n by count %s' % (n, WANT_GROUPS[n]), groups_at == WANT_GROUPS[n] and
          all(k >= n for k in groups_at), groups_at)
    quiet = all(a == b for k, (a, b) in table.items() if k not in groups_at)
    again = all(nclasses(components(k, maps)) == len(set(imgs[k])) and refines(components(k, maps), imgs[k])
                for k in range(1, K + 1))
    check('N4 n = %d: at every other count to %d legs the ties below already give the unit form, and with T_n whole '
          'the two forms agree at every count' % (n, K), refine_ok and quiet and again)
    # N5: T1 and T2
    T1 = [('x' * (n - 1) + 'y', 'z' + 'x' * (n - 1)), ('y' * (n - 1) + 'z', 'x' + 'y' * (n - 1)),
          ('z' * (n - 1) + 'x', 'y' + 'z' * (n - 1))]
    cyc = ('xyz' * n)[:n]
    T2 = [(cyc, ('yzx' * n)[:n]), (cyc, ('zxy' * n)[:n])]
    rn = components(n, kept)
    inP = all(imgs[n][code(u)] == imgs[n][code(v)] for u, v in T1 + T2)
    notkept = all(rn[code(u)] != rn[code(v)] for u, v in T1) and all(rn[code(u)] != rn[code(v)] for u, v in T2)
    check('N5 n = %d: T1 and T2 hold in the unit form and not in the kept form' % n, inP and notkept, [T1, T2])

    def agrees(extra):
        m = base_maps(n, extra)
        return all(nclasses(components(k, m)) == len(set(imgs[k])) for k in range(1, K + 1))
    if n == 2:
        check('N5 n = 2: T1 is the mirror tie xy ~ yz ~ zx and is all of T (to %d legs)' % K,
              {frozenset(p) for p in T1} == {frozenset(('xy', 'zx')), frozenset(('yz', 'xy')), frozenset(('zx', 'yz'))}
              and agrees(T1))
    elif n == 3:
        check('N5 n = 3: T1 and T2 together are all of T (to %d legs), neither alone' % K,
              agrees(T1 + T2) and not agrees(T1) and not agrees(T2))
    else:
        check('N5 n = %d: T1 and T2 are ties of T, not all of it (to %d legs)' % (n, K), not agrees(T1 + T2))


# ---- N2: the lap passes in front and is not read back; the lap against the closed leg
def kept_same(n, k, u, v):
    roots = components(k, base_maps(n))
    return roots[code(u)] == roots[code(v)]


r2 = components(8, base_maps(2))
r2b = components(2, base_maps(2))
check('N2 n = 2: lap xy ~ lap zx, and xy, zx apart (kept form)',
      r2[code(LAP + 'xy')] == r2[code(LAP + 'zx')] and r2b[code('xy')] != r2b[code('zx')])
r3 = components(9, base_maps(3))
r3b = components(3, base_maps(3))
check('N2 n = 3: lap xxy ~ lap zxx and lap xyz ~ lap yzx ~ lap zxy; the rows without the lap apart (kept form)',
      r3[code(LAP + 'xxy')] == r3[code(LAP + 'zxx')]
      and r3[code(LAP + 'xyz')] == r3[code(LAP + 'yzx')] == r3[code(LAP + 'zxy')]
      and r3b[code('xxy')] != r3b[code('zxx')] and len({r3b[code(u)] for u in ('xyz', 'yzx', 'zxy')}) == 3)
check('N2 by rows alone: lap ~ x^6 at n = 2, lap lap ~ x^12 at n = 3',
      kept_same(2, 6, LAP, 'x' * 6) and kept_same(3, 12, LAP * 2, 'x' * 12))

ok = all(RESULTS)
print('ALL', ok)
sys.exit(0 if ok else 1)
