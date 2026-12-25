#!/usr/bin/env python3
"""Two cancellations over the eleven lines, one written instance at a time.

The two cancellations, at the place sets {1,3} and {1,2,3} of the act:

  the palindrome cancellation   (h : K [u x u] [v x v]) : K u v   at the letters u, v, the fill x a letter or a word of
                                                                  three letters (90 instances)
  the cube cancellation         (h : K [u u u] [v v v]) : K u v   at the letters and at the words of three letters
                                                                  (354 instances)

Neither is a theorem over the eleven lines at every word: what the lines give is one written instance at a time. This
file writes those instances as Lean terms, each over the eleven lines (the section variables of
`prelude/Prelude.lean`, word for word), with no `Init`, no inductive type, no recursor and no
axiom.

An instance's derivation is found by search and written to the pin (`places.pin`, one row per instance, in the order
of `instances()`). A row `C` holds a path: the hypothesis rewritten in a sequence of contexts, the two sides of the
conclusion padded in front or behind by an even number of copies of one letter (pulled off at the end). A row `M`
holds a finite model of the eleven lines in which the hypothesis holds and the conclusion fails: three permutations
F, B, T with the six exchanges `p q^3 = q^3 r`, the letters pairwise different and F^6 the identity, the act the
product, the tie equality (a group holds carry, the pulls, meet and nest). Such a model shows that the instance has
no derivation; it is a finite check, not a theorem. A row `O` is open: neither was found within the bounds.

The search: the classes of the strings of one count under the reading (the normal form of `../common/native.py`) are
joined wherever the hypothesis rewrites a factor, and the two sides of the conclusion are looked for in one class.
The pin is `search PIN` (strings of at most 10 letters beyond the hypothesis; every model on at most 12 points)
followed by `deepen PIN 12` (the open rows again at 12 letters, one instance of each orbit of the letter
permutations and the reversal, its path carried to the rest of the orbit) and `bigger PIN 16 4` (the same instances
against the models on 13 to 16 points, by backtracking, four seconds for each S3-set, so a search that may stop
short).

The writing (mode `write`) reads the pin, rewrites every path step by step (each step's two words are checked to have
one reading, each hypothesis step to rewrite the hypothesis' own words), checks every model, writes the Lean and
prints the table of the instances. Lean then checks each term alone: no term depends on the search, on the reading
or on a model.

  python3 -I gen_places.py search PIN [JOBS]     find the paths and the models (slow), write PIN
  python3 -I gen_places.py deepen PIN N [JOBS]   search the open rows of PIN again inside strings of N more letters
  python3 -I gen_places.py bigger PIN N SECONDS [JOBS]   search the open rows of PIN for a model on 13 to N points
  python3 -I gen_places.py write PIN OUTDIR      write the modules Places1 ... into OUTDIR, print the table
  python3 -I gen_places.py check OUTDIR PRELUDE  after Lean: the form of the files, the lines, the binders, the axioms
"""
import itertools
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'common'))
from native import (E, LET, LN, Gen, Pf, act, carry, chain, comb, flat, mulT, pullB, pullF, symm, t, trans,  # noqa: E402
                    tri)
from closed import close_exchanges  # noqa: E402
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..'))   # relabel.py, for the generators of lean/
from relabel import relabel, priors_of, EARLIER  # noqa: E402

FREE = 10                     # the search rewrites inside strings of at most FREE letters beyond the hypothesis
PAIRS = (('F', 'T'), ('F', 'B'), ('B', 'T'))
EX = (('B', 'T', 'F'), ('F', 'T', 'B'), ('T', 'F', 'B'), ('B', 'F', 'T'), ('T', 'B', 'F'), ('F', 'B', 'T'))
W3 = [''.join(p) for p in itertools.product('FBT', repeat=3)]


# ---- the reading, one letter at a time (the state of native.state)
def step(st, q):
    w, sg, j = st
    a = act(sg, q)
    if len(w) >= 2 and w[0] == a and w[1] == a:
        return (w[2:], mulT(a, sg), j + 1)
    return ((a,) + w, sg, j)


def read(st, s):
    for q in s:
        st = step(st, q)
    return st


START = ((), E, 0)
def state(s): return read(START, s)


_REPS = {0: {START: ''}}
def reps(n):
    """one string for each class of the strings of n letters"""
    if n not in _REPS:
        cur = {}
        for st, s in reps(n - 1).items():
            for q in LET:
                st2 = step(st, q)
                if st2 not in cur:
                    cur[st2] = s + q
        _REPS[n] = cur
    return _REPS[n]


# ---- written words
def word(s):
    """a string of odd length as a written word: a letter, or the right comb of its letters"""
    return comb(list(s))


def wname(s): return s


def instances():
    """the instances, in order: (family, name, hypothesis (U, V) or None, conclusion (P, Q)), words as trees"""
    out = []
    # the place set {1,3}: [u x u] ~ [v x v] gives u ~ v, at the letters u, v; the fill a letter or three letters
    for u, v in PAIRS:
        for x in list('FBT') + W3:
            out.append(('p13', 'p13_%s%s_%s' % (u, v, x), (tri(u, word(x), u), tri(v, word(x), v)), (u, v)))
    # the place set {1,2,3}: [u u u] ~ [v v v] gives u ~ v, at the letters and at the words of three letters
    for u, v in PAIRS:
        out.append(('p123', 'p123_%s_%s' % (u, v), (tri(u, u, u), tri(v, v, v)), (u, v)))
    for u, v in itertools.combinations(W3, 2):
        a, b = word(u), word(v)
        out.append(('p123', 'p123_%s_%s' % (u, v), (tri(a, a, a), tri(b, b, b)), (a, b)))
    return out


def fs(u): return ''.join(flat(u))


# ---- the search, which writes the pin
class UF:
    def __init__(self): self.p = {}

    def find(self, x):
        p = self.p; r = x
        while p.get(r, r) != r: r = p[r]
        while p.get(x, x) != r: p[x], x = r, p[x]
        return r

    def union(self, a, b):
        a, b = self.find(a), self.find(b)
        if a != b: self.p[a] = b


def edges(u, v, m):
    """every rewriting of the factor u to v in a string of m letters, by classes: (class, class, front, back)"""
    l = len(u)
    for i in range(0, m - l + 1):
        for sx, x in reps(i).items():
            su, sv = read(sx, u), read(sx, v)
            for y in reps(m - l - i).values():
                yield read(su, y), read(sv, y), x, y


PADS = [(side, l) for side in 'fb' for l in 'TFB']


def padded(side, l, j, p):
    """the string of the conclusion's word p padded by 2j letters l, in front or behind"""
    return l * (2 * j) + p if side == 'f' else p + l * (2 * j)


def find_path(u, v, p, q):
    """the least pad (2j letters, in front or behind, one letter repeated) and a path of rewritings from the padded
    p to the padded q, or None (strings of at most len(u) + FREE letters)"""
    for j in range(0, (len(u) + FREE - len(p)) // 2 + 1):
        m = len(p) + 2 * j
        if m < len(u): continue
        uf = UF()
        for s1, s2, _, _ in edges(u, v, m): uf.union(s1, s2)
        hit = next(((sd, l) for sd, l in PADS
                    if uf.find(state(padded(sd, l, j, p))) == uf.find(state(padded(sd, l, j, q)))), None)
        if hit is None: continue
        a, b = state(padded(hit[0], hit[1], j, p)), state(padded(hit[0], hit[1], j, q))
        adj = {}
        for s1, s2, x, y in edges(u, v, m):
            adj.setdefault(s1, []).append((s2, x, y, 1))
            adj.setdefault(s2, []).append((s1, x, y, 0))
        prev = {a: None}; fr = [a]
        while fr and b not in prev:
            nf = []
            for s in fr:
                for s2, x, y, d in adj.get(s, ()):
                    if s2 not in prev:
                        prev[s2] = (s, x, y, d); nf.append(s2)
            fr = nf
        path = []; s = b
        while prev[s] is not None:
            s0, x, y, d = prev[s]; path.append((x, y, d)); s = s0
        return '%s%s%d' % (hit[0], hit[1], j), path[::-1]
    return None


def pmul(p, q): return tuple(p[i] for i in q)
def ppow(p, k):
    r = tuple(range(len(p)))
    for _ in range(k): r = pmul(r, p)
    return r
def pinv(p):
    r = [0] * len(p)
    for i, x in enumerate(p): r[x] = i
    return tuple(r)
def pval(L, s):
    r = L[s[0]]
    for q in s[1:]: r = pmul(r, L[q])
    return r
def is_model(L):
    """the letters pairwise apart and the six exchanges, in a group of permutations"""
    if len({L['F'], L['B'], L['T']}) != 3: return False
    c = {q: ppow(L[q], 3) for q in L}
    return all(pmul(L[p], c[q]) == pmul(c[q], L[r]) for p, q, r in EX)


def s3_action(r, t, s, f):
    """the cubes' group S3 on 6r + 3t + 2s + f points: r regular orbits, t natural, s sign, f fixed points; a
    rotation sigma and a reflection tau"""
    sig, tau = [], []
    for sg, ta in [([1, 2, 0, 5, 3, 4], [3, 4, 5, 0, 1, 2])] * r + [([1, 2, 0], [0, 2, 1])] * t \
            + [([0, 1], [1, 0])] * s + [([0], [0])] * f:
        o = len(sig)
        sig.extend(o + x for x in sg); tau.extend(o + x for x in ta)
    return tuple(sig), tuple(tau)


def threes(items):
    """every set of disjoint oriented triples of the items"""
    items = list(items)
    if not items:
        yield []; return
    x, rest = items[0], items[1:]
    yield from threes(rest)
    for i in range(len(rest)):
        for k in range(len(rest)):
            if i != k:
                for res in threes([rest[n] for n in range(len(rest)) if n != i and n != k]):
                    yield [(x, rest[i], rest[k])] + res


def cube_roots(tau):
    """every permutation a with a^3 = 1 that commutes with the involution tau"""
    n = len(tau)
    two = [(i, tau[i]) for i in range(n) if i < tau[i]]
    fix = [i for i in range(n) if tau[i] == i]
    for t2 in threes(range(len(two))):
        for flips in itertools.product((0, 1), repeat=2 * len(t2)):
            for t1 in threes(fix):
                a = list(range(n))
                for k, (p, q, r) in enumerate(t2):
                    P, Q, R = two[p], two[q], two[r]; e1, e2 = flips[2 * k], flips[2 * k + 1]; e3 = e1 ^ e2
                    a[P[0]], a[P[1]] = Q[e1], Q[1 - e1]
                    a[Q[0]], a[Q[1]] = R[e2], R[1 - e2]
                    a[R[0]], a[R[1]] = P[e3], P[1 - e3]
                for p, q, r in t1:
                    a[p], a[q], a[r] = q, r, p
                yield tuple(a)


def models(n):
    """every model on n points with F^6 the identity, up to conjugacy: the cubes act as S3 (their orbits regular,
    natural, sign or a fixed point), tau = F^3, a = F^4 a cube root of the identity that commutes with tau; F = a tau,
    and T, B its conjugates by the other two reflections. Each is checked by is_model."""
    for r in range(n // 6 + 1):
        for t in range((n - 6 * r) // 3 + 1):
            for s in range((n - 6 * r - 3 * t) // 2 + 1):
                sig, tau = s3_action(r, t, s, n - 6 * r - 3 * t - 2 * s)
                s1 = pmul(pmul(sig, tau), pinv(sig)); s2 = pmul(pmul(pinv(sig), tau), sig)
                for a in cube_roots(tau):
                    Fp = pmul(a, tau); X, Y = pmul(pmul(s1, Fp), s1), pmul(pmul(s2, Fp), s2)
                    for L in ({'F': Fp, 'T': X, 'B': Y}, {'F': Fp, 'B': X, 'T': Y}):
                        if is_model(L):
                            yield L; break


def tval(L, memo, u):
    """the value of a written word in a model, by its tree"""
    if isinstance(u, str): return L[u]
    v = memo.get(u)
    if v is None:
        v = memo[u] = pmul(pmul(tval(L, memo, u[1]), tval(L, memo, u[2])), tval(L, memo, u[3]))
    return v


def model_rows(inst, left, ns):
    """for the instances named in `left`: the first model on n points, n in ns, where the hypothesis holds and the
    conclusion fails"""
    rows = {}
    for n in ns:
        for L in models(n):
            memo = {}
            for fam, name, hyp, con in inst:
                if name in left and name not in rows and tval(L, memo, hyp[0]) == tval(L, memo, hyp[1]) \
                        and tval(L, memo, con[0]) != tval(L, memo, con[1]):
                    rows[name] = 'M %s %s %d %s' % (fam, name, n, ' '.join(
                        '%s=%s' % (q, ','.join(map(str, L[q]))) for q in 'FBT'))
        print('models on %d points: %d of %d instances have one so far' % (n, len(rows), len(left)), flush=True)
    return rows


def search_one(args):
    fam, name, hyp, con = args
    r = find_path(fs(hyp[0]), fs(hyp[1]), fs(con[0]), fs(con[1]))
    if r is None: return name, None
    pad, path = r
    return name, 'C %s %s %s %s' % (fam, name, pad, ';'.join('%s|%s|%d' % s for s in path))


NSMALL, NMAX = 8, 12          # models on at most NSMALL points before the chains are searched, NMAX after


def search(pin, jobs):
    import multiprocessing
    inst = instances()
    names = {i[1] for i in inst}
    print('%d instances' % len(inst), flush=True)
    rows = model_rows(inst, names, range(3, NSMALL + 1))
    todo = [i for i in inst if i[1] not in rows]
    print('%d with a model on at most %d points; %d to search' % (len(rows), NSMALL, len(todo)), flush=True)
    with multiprocessing.Pool(jobs) as pool:
        for k, (name, row) in enumerate(pool.imap_unordered(search_one, todo, chunksize=1)):
            if row is not None: rows[name] = row
            if k % 50 == 0: print('searched', k, flush=True)
    rows.update(model_rows(inst, names - set(rows), range(NSMALL + 1, NMAX + 1)))
    with open(pin, 'w', encoding='utf-8') as f:
        for fam, name, hyp, con in inst:
            f.write(rows.get(name, 'O %s %s' % (fam, name)) + '\n')
    print('pin written:', pin)


# ---- the deeper search, one instance of each orbit of the symmetries
SYM = [(dict(zip('FBT', perm)), rev) for perm in itertools.permutations('FBT') for rev in (0, 1)]


def img(s, m, rev):
    """the image of a string under a permutation of the letters and, if `rev`, the reversal (the six exchanges are
    carried to one another by both, so a path is carried to a path; the writer checks every step)"""
    return ''.join(m[c] for c in (s[::-1] if rev else s))


def carry_over(row, m, rev, swap):
    """the pinned path `row` (pad, steps) carried by a symmetry; `swap`: the image's two sides are the target's in
    the other order, so the path is walked backwards"""
    pad, path = row
    side = pad[0] if not rev else {'f': 'b', 'b': 'f'}[pad[0]]
    steps = [((img(y, m, rev), img(x, m, rev), d) if rev else (img(x, m, rev), img(y, m, rev), d)) for x, y, d in path]
    return side + m[pad[1]] + pad[2:], (steps[::-1] if swap else steps)


def open_orbits(inst, rows):
    """the open rows of the pin: their strings, their names, for each the first of its orbit with the symmetry that
    carries that one to it, and the firsts"""
    strs = {i[1]: (fs(i[2][0]), fs(i[2][1]), fs(i[3][0]), fs(i[3][1])) for i in inst}
    left = {i[1] for i, r in zip(inst, rows) if r.split()[0] == 'O'}
    by = {strs[n]: n for n in left}
    orbit = {}; reps_ = []
    for i in inst:
        n = i[1]
        if n not in left or n in orbit: continue
        reps_.append(n)
        for m, rev in SYM:
            U, V, P, Q = (img(s, m, rev) for s in strs[n])
            for swap, k in ((0, (U, V, P, Q)), (1, (V, U, Q, P))):
                if k in by: orbit.setdefault(by[k], (n, m, rev, swap))
    assert set(orbit) == left
    return strs, left, orbit, reps_


def deep_one(args):
    name, u, v, p, q = args
    return name, find_path(u, v, p, q)


def deepen(pin, free, jobs):
    """the open rows of the pin searched again inside longer strings, one instance of each orbit of the letter
    permutations and the reversal, the path found carried to the rest of its orbit"""
    import multiprocessing
    global FREE
    FREE = free
    inst = instances()
    rows = [l.rstrip('\n') for l in open(pin, encoding='utf-8')]
    assert len(rows) == len(inst)
    strs, left, orbit, reps_ = open_orbits(inst, rows)
    print('%d open rows in %d orbits; strings of at most the hypothesis and %d letters' % (len(left), len(reps_), free),
          flush=True)
    found = {}
    with multiprocessing.Pool(jobs) as pool:
        for name, r in pool.imap_unordered(deep_one, [(n,) + strs[n] for n in reps_], chunksize=1):
            print(name, None if r is None else (r[0], len(r[1])), flush=True)
            if r is not None: found[name] = r
    fam = {i[1]: i[0] for i in inst}; k = 0
    for j, i in enumerate(inst):
        n = i[1]
        if n in left and orbit[n][0] in found:
            rep, m, rev, swap = orbit[n]
            pad, path = carry_over(found[rep], m, rev, swap)
            rows[j] = 'C %s %s %s %s' % (fam[n], n, pad, ';'.join('%s|%s|%d' % st for st in path)); k += 1
    with open(pin, 'w', encoding='utf-8') as f:
        f.write('\n'.join(rows) + '\n')
    print('%d rows filled; pin written: %s' % (k, pin))


# ---- models on more points, one instance of each orbit, by backtracking
def big_models(n, hu, hv, cp, cq, seconds):
    """the models on n points in which the strings hu and hv are equal and cp, cq are not: the cubes' S3 on each of
    its sets of n points on which it is faithful, tau = F^3, and a = F^4 filled in point by point (a commutes with
    tau, a^3 = 1), the point that the first unfinished trace of hu or hv waits for first, a search cut as soon as
    two finished traces differ. Each S3-set is given `seconds`; the second value says whether every one was finished."""
    import time
    whole = True
    for r in range(n // 6, -1, -1):
        for t in range((n - 6 * r) // 3, -1, -1):
            if r + t == 0: continue
            for s in range((n - 6 * r - 3 * t) // 2 + 1):
                sig, tau = s3_action(r, t, s, n - 6 * r - 3 * t - 2 * s)
                s1 = pmul(pmul(sig, tau), pinv(sig)); s2 = pmul(pmul(pinv(sig), tau), sig)
                t0 = time.time()
                for lab in (('T', 'B'), ('B', 'T')):
                    conj = {'F': None, lab[0]: s1, lab[1]: s2}
                    a = [-1] * n; ai = [-1] * n

                    def trace(w, i):
                        for q in reversed(w):
                            c = conj[q]
                            y = a[tau[i]] if c is None else a[tau[c[i]]]
                            if y < 0: return -1
                            i = y if c is None else c[y]
                        return i

                    def fits():
                        for i in range(n):
                            x = trace(hu, i)
                            if x >= 0:
                                y = trace(hv, i)
                                if y >= 0 and x != y: return False
                        return True

                    def need():
                        for i in range(n):
                            for w in (hu, hv):
                                j = i
                                for q in reversed(w):
                                    c = conj[q]
                                    x = tau[j] if c is None else tau[c[j]]
                                    if a[x] < 0: return x
                                    j = a[x] if c is None else c[a[x]]
                        return a.index(-1) if -1 in a else -1

                    def put(x, y, trail):
                        todo = [(x, y)]
                        while todo:
                            x, y = todo.pop()
                            if a[x] == y: continue
                            if a[x] >= 0 or ai[y] >= 0: return False
                            a[x] = y; ai[y] = x; trail.append(x)
                            todo.append((tau[x], tau[y]))
                            if a[y] >= 0: todo.append((a[y], x))
                            if ai[x] >= 0: todo.append((y, ai[x]))
                        return True

                    def rec():
                        if time.time() - t0 > seconds: raise TimeoutError
                        x = need()
                        if x < 0:
                            Fp = tuple(a[tau[i]] for i in range(n))
                            L = {'F': Fp, lab[0]: pmul(pmul(s1, Fp), s1), lab[1]: pmul(pmul(s2, Fp), s2)}
                            if is_model(L) and pval(L, hu) == pval(L, hv) and pval(L, cp) != pval(L, cq): yield L
                            return
                        for y in range(n):
                            if ai[y] >= 0: continue
                            trail = []
                            if put(x, y, trail) and fits(): yield from rec()
                            for z in trail:
                                ai[a[z]] = -1; a[z] = -1
                    try:
                        for L in rec(): return L, whole
                    except TimeoutError:
                        whole = False
    return None, whole


def big_one(args):
    name, strs, lo, hi, seconds = args
    out = []
    for n in range(lo, hi + 1):
        L, whole = big_models(n, *strs, seconds)
        out.append((n, L is not None, whole))
        if L is not None: return name, (n, L), out
    return name, None, out


def bigger(pin, hi, seconds, jobs):
    """the open rows of the pin against the models on NMAX + 1 to `hi` points, one instance of each orbit of the
    letter permutations and the reversal, the model found carried to the rest of its orbit (the letters renamed, and
    for the reversal each permutation inverted)"""
    import multiprocessing
    inst = instances()
    rows = [l.rstrip('\n') for l in open(pin, encoding='utf-8')]
    assert len(rows) == len(inst)
    strs, left, orbit, reps_ = open_orbits(inst, rows)
    print('%d open rows in %d orbits; models on %d to %d points, %s seconds for each S3-set'
          % (len(left), len(reps_), NMAX + 1, hi, seconds), flush=True)
    found = {}
    with multiprocessing.Pool(jobs) as pool:
        for name, r, log in pool.imap_unordered(big_one, [(n, strs[n], NMAX + 1, hi, seconds) for n in reps_], chunksize=1):
            print(name, 'a model on %d points' % r[0] if r else 'none',
                  '; '.join('%d points: %s' % (n, 'found' if f else 'none' if w else 'none, not every S3-set finished')
                            for n, f, w in log), flush=True)
            if r is not None: found[name] = r
    fam = {i[1]: i[0] for i in inst}; k = 0
    for j, i in enumerate(inst):
        n = i[1]
        if n in left and orbit[n][0] in found:
            rep, m, rev, swap = orbit[n]
            pts, L = found[rep]
            Lm = {m[q]: (pinv(L[q]) if rev else L[q]) for q in 'FBT'}
            U, V, P, Q = strs[n]
            assert is_model(Lm) and pval(Lm, U) == pval(Lm, V) and pval(Lm, P) != pval(Lm, Q), n
            rows[j] = 'M %s %s %d %s' % (fam[n], n, pts, ' '.join('%s=%s' % (q, ','.join(map(str, Lm[q]))) for q in 'FBT'))
            k += 1
    with open(pin, 'w', encoding='utf-8') as f:
        f.write('\n'.join(rows) + '\n')
    print('%d rows filled; pin written: %s' % (k, pin))


# ---- the writer
HEAD = '''module

prelude

/-! %s Generated by `results/src/places/gen_places.py`; the lines are the section variables of `prelude/Prelude.lean`,
word for word. No `Init`, no inductive type, no recursor, no axiom. -/

set_option linter.unusedSectionVars false

@[expose] public section

namespace Tristar3
namespace %s

section Lines
variable {Word : Type} {tri : Word → Word → Word → Word} {F B T : Word} {K : Word → Word → Prop}
variable (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
  (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
  (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
variable (eBTF : ∀ w : Word, K (tri B T (tri T T w)) (tri T T (tri T F w)))
  (eFTB : ∀ w : Word, K (tri F T (tri T T w)) (tri T T (tri T B w)))
  (eTFB : ∀ w : Word, K (tri T F (tri F F w)) (tri F F (tri F B w)))
  (eBFT : ∀ w : Word, K (tri B F (tri F F w)) (tri F F (tri F T w)))
  (eTBF : ∀ w : Word, K (tri T B (tri B B w)) (tri B B (tri B F w)))
  (eFBT : ∀ w : Word, K (tri F B (tri B B w)) (tri B B (tri B T w)))
variable (meet : ∀ a b c : Word, K a c → K b c → K a b)
  (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest

'''

FOOT = '''
end Lines

end %s
end Tristar3
'''


def c_front(g, c, w):
    """`K <c w> <c letters of w>`: the word w, behind the pairs of c, tied to the comb of its letters"""
    return g.ctx(list(c), g.flatpf(w))


class CGen(Gen):
    """the chain generator of native, with a hypothesis `h : K U V` rewritten inside a word"""

    def pure(self, a, b):
        """the tie of two written words with one reading"""
        fa, fb = flat(a), flat(b)
        if fa == fb:
            return trans(self.flatpf(a), symm(self.flatpf(b)))
        pa, sa, xa = self.norm(fa, ())
        pb, sb, xb = self.norm(fb, ())
        assert sa == sb and xa == xb, (fa, fb)
        return trans(trans(self.flatpf(a), pa), symm(trans(self.flatpf(b), pb)))

    def inctx(self, x, y, p):
        """`K <x p.lhs y> <x p.rhs y>` from `p`, the word of `p` one item of the comb"""
        i = len(x); k = i // 2
        c = list(x[:2 * k]); rl = list(x[2 * k:]) + [p.lhs] + list(y); rr = list(x[2 * k:]) + [p.rhs] + list(y)
        if len(rl) == 1:
            core = p
        elif i == 2 * k:
            b, d = rl[1], comb(rl[2:])
            core = Pf(tri(p.lhs, b, d), tri(p.rhs, b, d), '(c1 %s %s %s %s)' % (LN, t(b), t(d), p.s))
        else:
            core = carry(rl[0], comb(rl[2:]), p)
        assert core.lhs == comb(rl) and core.rhs == comb(rr)
        return self.ctx(c, core)

    def cond(self, name, hyp, con, pad, path):
        """the theorem `name (h : K U V) : K P Q`, along the pinned path; `pad`: the side, the letter and the number
        of pairs of letters the two words of the conclusion are padded by (pulled off at the end)"""
        U, V = hyp; P, Q = con
        h = Pf(U, V, 'h')
        side, l, j = pad[0], pad[1], int(pad[2:])
        def padw(w):
            if j == 0: return w
            if side == 'f': return comb([l] * (2 * j) + flat(w))
            return tri(w, l, comb([l] * (2 * j - 1)))
        cur = padw(P); ps = []
        if side == 'f' and j: ps.append(c_front(self, [l] * (2 * j), P))
        for x, y, d in path:
            a, b = (U, V) if d else (V, U)
            A = comb(list(x) + [a] + list(y)); Bw = comb(list(x) + [b] + list(y))
            assert state(''.join(flat(cur))) == state(''.join(flat(A))), (name, x, y)
            ps.append(self.pure(cur, A))
            ps.append(self.inctx(list(x), list(y), h if d else symm(h)))
            assert ps[-1].lhs == A and ps[-1].rhs == Bw
            cur = Bw
        goal = padw(Q)
        assert state(''.join(flat(cur))) == state(''.join(flat(goal))), name
        ps.append(self.pure(cur, goal))
        if side == 'f' and j: ps.append(symm(c_front(self, [l] * (2 * j), Q)))
        p = chain(ps)
        if side == 'f':
            for _ in range(j): p = pullF(p)
        elif j:
            p = pullB(p)
        assert p.lhs == P and p.rhs == Q, name
        self.out.append('theorem %s (h : K %s %s) : K %s %s :=\n  %s\n' % (name, t(U), t(V), t(P), t(Q), p.s))
        self.names.append(name)

    def file(self, doc, ns):
        import re
        ax = ''.join('#print axioms %s\n' % n for n in re.findall(r'^theorem\s+(\S+)', '\n'.join(self.out), re.M))
        return HEAD % (doc, ns) + '\n'.join(self.out) + '\n' + ax + FOOT % ns


DOC = ('The palindrome cancellation and the cube cancellation at written words, over the eleven lines: the tie of '
       '[u x u] and [v x v], or of [u u u] and [v v v], gives the tie of u and v, one instance per theorem.')
PART = 2500000                # characters of conditionals in one Lean file


def write(pin, outdir):
    inst = instances()
    rows = [l.rstrip('\n').split(' ') for l in open(pin, encoding='utf-8') if l.strip()]
    assert [r[2] for r in rows] == [i[1] for i in inst], 'the pin is not the list of instances, in order'
    files = {}
    tab = {}
    todo = []
    for (fam, name, hyp, con), r in zip(inst, rows):
        assert r[1] == fam
        hu, hv, cp, cq = fs(hyp[0]), fs(hyp[1]), fs(con[0]), fs(con[1])
        if r[0] == 'C':
            path = [] if len(r) < 5 or not r[4] else [(x, y, int(d)) for x, y, d in (s.split('|') for s in r[4].split(';'))]
            todo.append((name, hyp, con, r[3], path))
        elif r[0] == 'M':
            L = {kv[0]: tuple(int(c) for c in kv[2:].split(',')) for kv in r[4:7]}
            assert len(L['F']) == int(r[3]) and is_model(L), name
            assert pval(L, hu) == pval(L, hv) and pval(L, cp) != pval(L, cq), name
        else:
            assert r[0] == 'O'
        tab.setdefault(fam, {}).setdefault(r[0] + (r[3] if r[0] == 'M' else ''), []).append(name)
    nth = {}
    # parts of at most PART characters of Lean, cut in order (the size of each term read off a first writing)
    g = CGen(); parts = [[]]; size = 0
    for it in todo:
        g.cond(*it); n = len(g.out[-1])
        if parts[-1] and size + n > PART: parts.append([]); size = 0
        parts[-1].append(it); size += n
    for k, part in enumerate(parts):
        g = CGen()
        for name, hyp, con, pad, path in part:
            g.cond(name, hyp, con, pad, path)
        mod = 'Places%d' % (k + 1)
        files[mod] = g.file(DOC, mod)
        nth[mod] = len(g.names)
    earlier = priors_of(*EARLIER)
    for mod, text in files.items():
        open(os.path.join(outdir, mod + '.lean'), 'w', encoding='utf-8').write(relabel(close_exchanges(text), earlier)[0])
    print('MODULES ' + ' '.join(sorted(files)))
    lab = {'p13': '[u x u] ~ [v x v] gives u ~ v, u and v letters, x a letter or three letters',
           'p123': '[u u u] ~ [v v v] gives u ~ v, u and v letters or words of three letters'}
    for fam in ('p13', 'p123'):
        d = tab[fam]; n = sum(len(v) for v in d.values())
        mk = sorted((k for k in d if k[0] == 'M'), key=lambda k: int(k[1:]))
        ms = ', '.join('%d on %s points' % (len(d[k]), k[1:]) for k in mk)
        print('%s (%s): %d instances; %d with a chain; %d with a model of the lines where the hypothesis holds and the '
              'conclusion fails%s; %d open' % (fam, lab[fam], n, len(d.get('C', [])), sum(len(d[k]) for k in mk),
                                               (' (' + ms + ')') if ms else '', len(d.get('O', []))))
    print('conditionals written: ' + ', '.join('%s %d' % (m, nth[m]) for m in sorted(nth)))

    def wrap(head, names):
        line = head
        for nm in names:
            if len(line) + 1 + len(nm) > 118:
                print(line); line = '   '
            line += ' ' + nm
        print(line)
    for fam in ('p13',):
        for k in sorted((k for k in tab[fam] if k[0] == 'M' and k != 'M3'), key=lambda k: int(k[1:])):
            wrap('%s, a model on %s points:' % (fam, k[1:]), tab[fam][k])
    for fam in ('p13', 'p123'):
        if tab[fam].get('O'): wrap('%s, open:' % fam, tab[fam]['O'])


FORBID = [r'\bsorry\b', r'\baxiom\b', r'\binductive\b', r'\bstructure\b', r'\bclass\b', r'\binstance\b', r'\bdef\b',
          r'\bopaque\b', r'\bunsafe\b', r'\bpartial\b', r'\bClassical\b', r'native_decide', r'\bimport\b', r'\bopen\b',
          r'\bmatch\b', r'\brec\b', r'\bby\b', r'\bEq\b', r'\bNat\b', r'\bFalse\b', r'\bNot\b', r'¬', r'∃', r'∧', r'∨']


def check(outdir, prelude):
    """the generated files after Lean: a `module` in `prelude` mode, none of the constructs of FORBID in the text (the
    imports of files of the prelude and of the lemmas aside), the eleven section variables the prelude's lines word for
    word, every binder of a theorem a word or one tie of written words, no error or warning, and no axiom under any
    theorem"""
    import glob
    import re
    bad = 0; nth = 0; ncond = 0; nfiles = 0
    pc = re.sub(r'/-.*?-/', '', open(prelude, encoding='utf-8').read(), flags=re.S)
    pc = re.sub(r'--.*', '', pc)
    norm = lambda x: re.sub(r'\s+', ' ', x).strip()
    for f in sorted(glob.glob(os.path.join(outdir, 'Places*.lean'))):
        nfiles += 1
        c = re.sub(r'/-.*?-/', '', open(f, encoding='utf-8').read(), flags=re.S)
        body = re.sub(r'^#print axioms \S+$', '', c, flags=re.M)
        if not c.startswith('module\n\nprelude\n'): print('FAIL places: not a module in prelude mode', f); bad = 1
        # the imports: Base6 of the prelude, where a chain reads a line at a word (Base6.exch_of), and the files of the
        # prelude and of the lemmas whose chains the pass of relabel.py cites
        for m in re.findall(r'^public import (\S+)$', body, re.M):
            if 'prelude/' + m not in EARLIER and 'lemmas/' + m not in EARLIER:
                print('FAIL places:', f, 'imports', m); bad = 1
        body = re.sub(r'^public import \S+\n', '', body, flags=re.M)
        for tk in FORBID:
            if re.search(tk, body): print('FAIL places:', f, 'has', tk); bad = 1
        for n in LN.split():
            m = re.search(r'^(?:variable)?\s*\(' + n + r' : (.*)\)\s*$', pc, re.M)
            h = re.search(r'^(?:variable)?\s*\(' + n + r' : (.*)\)\s*$', c, re.M)
            if not m or not h or norm(m.group(1)) != norm(h.group(1)): print('FAIL places: line', n, 'in', f); bad = 1
        if len(re.findall(r'^variable', c, re.M)) != 4 or 'include ' + LN not in c:
            print('FAIL places: the section variables of', f); bad = 1
        ths = re.findall(r'^theorem\s+(\S+)', c, re.M)
        for th in re.finditer(r'^theorem\s+(\S+)(.*?):=', c, re.M | re.S):
            sig = th.group(2).rsplit(' : K ', 1)[0]
            bs = re.findall(r'[({]([^(){}:]*?) : ((?:[^(){}]|\((?:[^()]|\((?:[^()]|\([^()]*\))*\))*\))*)[)}]', sig)
            for b in bs:
                ty = b[1].strip()
                if ty != 'Word' and not ty.startswith('K '): print('FAIL places: binder', th.group(1), b); bad = 1
            # a conditional: its one binder a tie of two written words (no variable in it)
            if len(bs) == 1 and bs[0][1].startswith('K ') and set(re.findall(r'[A-Za-z_]\w*', bs[0][1])) <= {'K', 'tri', 'F', 'B', 'T'}:
                ncond += 1
        ns = re.search(r'^namespace (\S+)\n\nsection Lines', c, re.M).group(1)
        out = open(f[:-5] + '.out', encoding='utf-8').read()
        if re.search(r'error|warning|sorry', out): print('FAIL places: error or warning in', f); bad = 1
        clean = set(re.findall(r"'Tristar3\." + ns + r"\.(\S+)' does not depend on any axioms", out))
        for th in ths:
            if th not in clean: print('FAIL places: axioms of', th, 'in', f); bad = 1
        nth += len(ths)
    print(('places: %d files in prelude mode, %d theorems over the eleven lines alone (%d of them with one tie of two '
           'written words as hypothesis), none depends on an axiom' % (nfiles, nth, ncond)) if not bad else 'places: FAIL')
    return bad


if __name__ == '__main__':
    if sys.argv[1] == 'check':
        sys.exit(check(sys.argv[2], sys.argv[3]))
    elif sys.argv[1] == 'search':
        search(sys.argv[2], int(sys.argv[3]) if len(sys.argv) > 3 else 1)
    elif sys.argv[1] == 'deepen':
        deepen(sys.argv[2], int(sys.argv[3]), int(sys.argv[4]) if len(sys.argv) > 4 else 1)
    elif sys.argv[1] == 'bigger':
        bigger(sys.argv[2], int(sys.argv[3]), float(sys.argv[4]), int(sys.argv[5]) if len(sys.argv) > 5 else 1)
    elif sys.argv[1] == 'write':
        write(sys.argv[2], sys.argv[3])
