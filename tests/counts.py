"""The counts at which a system of congruences holds: the construction carried out on given solutions, and one pair that says a
product in a quotient of class two (python3 -I counts.py; standard library only, with premises.py beside it).

A string of letters is written as a list of names in the free product H = Z3 * Z3 * Z3: a letter a is one step in the factor
that the letters before it send a to, and a transposition. Two strings are congruent in front of every word exactly when they
have one length and one image in G0 = H x| S3.
 C1 To length seven the lists are one to one with the strings; the image is the product of the steps along the list with the
    product of the transpositions of its names, taken backwards.
 `pump` takes pairs of terms, strings that satisfy them, and says which of these are powers of which string. It finds the runs,
 the long segments of a word along the periodic word of a power, their classes, the linear system for their lengths with
 one unknown more for the powers of L at each string in place of a variable, and all extreme rays of the solutions that are
 not negative (double description). For each ray it lengthens the runs, adds the powers of L, and gives the new strings.
 C2 Five systems written by hand: two segments of (xxz)^40 exchanged; (xxyxxz)^30 turned round by yyy; a string that commutes
    with X c, at X = (xxz)^30 and (xxxz)^30, beside (xy)^150; twelve strings that make Y^12 step by step. At every ray the new
    strings satisfy the pairs again, in image and in length, the powers stay powers, and some ray raises every count.
 C3 The same on 39 systems made at random from a fixed seed: products, inverses, segments inside one another, and powers of
    a product by commuting with it.
 C4 In G0 modulo the third term of the lower central series of F4 = [G0+, G0+]: an element of F4 is written on the basis
    s(i, j) = t^i c^j t c^-j t^(-i-1), i = 0, 1, j = 1, 2, as four exponents and six exponents of commutators. With u, v of
    images s(0, 1), s(0, 2) and q of the image u^-1 v^-1 u v and of length 6k, the strings u^a v^b L^(kc) and v^b u^a q^c
    have one image there exactly when c = ab, for a, b to six and c to forty, and one length always. In G0 itself, for the
    same a, b, c, they have one image at (1, 1, 1) alone.
Exit 1 on a FAIL; the last line is ALL True or ALL False."""
import os
import random
import sys
from fractions import Fraction
from itertools import permutations, product
from math import gcd

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import premises as P    # noqa: E402

N = 'xyz'
OK = []


def check(name, ok, detail=''):
    OK.append(bool(ok))
    print('%s %s%s' % ('PASS' if ok else 'FAIL', name, (': ' + str(detail)) if detail != '' else ''))


# --------------------------------------------------------------------------------------------- strings and values
def swap(a):
    b, c = [i for i in range(3) if i != a]
    p = [a] * 3
    p[b], p[c] = c, b
    return tuple(p)


def push(w, f, e):
    """one syllable more at the end of a reduced word"""
    if w and w[-1][0] == f:
        e = (w.pop()[1] + e) % 3
    if e:
        w.append((f, e))


def ev(s):
    """the value of a string: a reduced word and a permutation"""
    w, p = [], (0, 1, 2)
    for ch in s:
        i = N.index(ch)
        push(w, p[i], 1)
        p = tuple(p[k] for k in swap(i))
    return tuple(w), p


def relabel(p, w):
    return tuple((p[f], e) for f, e in w)


def flip(w):
    return tuple((f, 3 - e) for f, e in reversed(w))


def times(v, w):
    out = list(v)
    for f, e in w:
        push(out, f, e)
    return tuple(out)


def factors(s):
    out, p = [], (0, 1, 2)
    for ch in s:
        i = N.index(ch)
        out.append(p[i])
        p = tuple(p[k] for k in swap(i))
    return out


def string(fs):
    out, p = [], (0, 1, 2)
    for f in fs:
        i = p.index(f)
        out.append(N[i])
        p = tuple(p[k] for k in swap(i))
    return ''.join(out)


def back(s):
    """a string whose value is the inverse of that of s"""
    w, p = ev(s)
    q = tuple(p.index(i) for i in range(3))
    want = (relabel(q, flip(w)), q)
    base = string([f for f, e in want[0] for _ in range(e)])
    todo = ['']
    for t in todo:
        if ev(base + t) == want:
            return base + t
        todo += [t + c * 3 for c in N]


# ------------------------------------------------------------------------------------------------------- runs
class Line:
    """the periodic word that the powers of u run along, with its relabellings and its inverse"""
    def __init__(self, u):
        w = ev(u * 60)[0]
        mid = w[len(w) // 3:2 * len(w) // 3]
        self.u, self.p = u, next(p for p in range(1, len(mid)) if mid[p:] == mid[:-p])
        self.steps = {}
        for v in (mid, flip(mid)):
            for q in permutations(range(3)):
                r = relabel(q, v)
                for i in range(self.p):
                    self.steps[r[i:i + self.p]] = sum(e for _, e in r[i:i + self.p])
        self.grow = len(ev(u * 66)[0]) - len(ev(u * 60)[0])           # syllables that six more copies of u add
        assert self.grow % self.p == 0

    def runs(self, w, least):
        """the maximal segments [i, j) of w along the line, at least `least` syllables long"""
        out, i, p = [], 0, self.p
        while i + p <= len(w):
            if w[i:i + p] not in self.steps:
                i += 1
                continue
            j = i + p
            while j < len(w) and w[j] == w[j - p]:
                j += 1
            if j - i >= least:
                out.append((i, j))
            i = j - p + 1
        return out


def find(up, k):
    while up.setdefault(k, k) != k:
        k = up[k]
    return k


# ------------------------------------------------------------------------------------- rays of {v >= 0, rows v = 0}
def rays(rows, n):
    """extreme rays, by the double description method, as whole numbers without a common factor"""
    have = [tuple(int(i == j) for j in range(n)) for i in range(n)]
    for row in rows:
        val = [(sum(a * b for a, b in zip(row, r)), r) for r in have]
        new = [r for v, r in val if v == 0]
        plus, minus = [t for t in val if t[0] > 0], [t for t in val if t[0] < 0]
        zero = {r: frozenset(i for i in range(n) if r[i] == 0) for r in have}
        for a, r in plus:
            for b, s in minus:
                both = zero[r] & zero[s]
                if any(both <= zero[t] for t in have if t not in (r, s)):
                    continue
                t = [a * y - b * x for x, y in zip(r, s)]
                g = 0
                for x in t:
                    g = gcd(g, x)
                new.append(tuple(x // g for x in t))
        have = sorted(set(new))
    return have


# ------------------------------------------------------------------------------------------------------- pumping
def pump(pairs, at, given):
    """pairs: pairs of lists of names; at: name -> string; given: name -> (u, a) for a power, None for a constant; every
    other name is a string in place of a variable. Returns the names of the counts; for each ray the rise of each count and
    the function t -> strings; and the numbers of equations and unknowns."""
    own = {u: Line(u) for u in sorted({g[0] for g in given.values() if g})}
    lines, on = {}, {}                                                # strings that run along one line share it
    for u, ln in own.items():
        on[u] = next((v for v in lines if lines[v].steps == ln.steps), u)
        lines.setdefault(on[u], ln)
    least = 4 * max(ln.p for ln in lines.values()) + 2
    val = {k: ev(s) for k, s in at.items()}
    helper = [k for k in at if k not in given]
    up, words = {}, {('w', k): v[0] for k, v in val.items()}
    lists = {}

    def of(key):
        if key not in lists:
            lists[key] = sorted((i, j, u) for u, ln in lines.items() for i, j in ln.runs(words[key], least))
            for a, b in zip(lists[key], lists[key][1:]):
                assert a[1] - b[0] < least // 2                       # runs that meet share less than two periods
        return lists[key]

    def end_run(leg):
        """the longest segment along a line at the end of leg, if it is long"""
        for u, ln in lines.items():
            for i, j in ln.runs(leg, least):
                if j == len(leg):
                    return j - i, u
        return None

    rows, legs = [], []
    for no, sides in enumerate(pairs):
        last = []
        for side, names in enumerate(sides):
            pre, perm, pkey = (), (0, 1, 2), None
            for step, k in enumerate(names):
                g2, k2 = relabel(perm, val[k][0]), ('w', k)
                g3 = times(pre, g2)
                perm = tuple(perm[i] for i in val[k][1])
                if pkey is None:
                    pre, pkey = g3, k2
                    continue
                k3 = ('p', no, side, step)
                words[k3] = g3
                c = 0
                while c < min(len(pre), len(g2)) and pre[-1 - c] == (g2[c][0], 3 - g2[c][1]):
                    c += 1
                merge = c < min(len(pre), len(g2)) and pre[-1 - c][0] == g2[c][0]
                a, b = len(pre) - c - merge, len(g2) - c - merge
                # the three legs, each read towards the centre
                leg = [pre[:a], flip(g2[len(g2) - b:]), flip(pre[len(pre) - c:])]
                names3 = []
                for x in range(3):
                    if end_run(leg[x]):
                        legs.append((no, side, step, x))
                        names3.append(('leg',) + legs[-1])
                    else:
                        names3.append(None)
                long = [end_run(x)[0] if end_run(x) else 0 for x in leg]
                mid = int(merge)
                # (word, its two legs, length of the first)
                for key, one, two in ((pkey, 0, 2), (k2, 2, 1), (k3, 0, 1)):
                    n1 = len(leg[one])
                    for idx, (i, j, u) in enumerate(of(key)):
                        if j < n1:                                    # inside the first leg
                            up_key(up, (key, idx), (no, side, step, one, i, j))
                        elif i > n1 + mid:                            # inside the second, read from the far end
                            total = len(words[key])
                            up_key(up, (key, idx), (no, side, step, two, total - j, total - i))
                        else:
                            part1, part2 = max(0, n1 - i), max(0, j - n1 - mid)
                            row = {('run', key, idx): 1}
                            for part, x in ((part1, one), (part2, two)):
                                if part >= least:
                                    assert part == long[x]
                                    row[names3[x]] = -1
                            rows.append(row)
                pre, pkey = g3, k3
            last.append((pkey, pre, perm))
        (ka, va, pa), (kb, vb, pb) = last
        assert va == vb and pa == pb and sum(len(at[k]) for k in sides[0]) == sum(len(at[k]) for k in sides[1])
        for idx in range(len(of(ka))):
            join(up, ('run', ka, idx), ('run', kb, idx))
    counts = {}
    for k, g in given.items():
        long_runs = of(('w', k))
        main = [i for i, (i0, j0, u) in enumerate(long_runs) if g and u == on[g[0]]][:1]
        for i in range(len(long_runs)):
            if i in main:
                counts[k] = ('run', ('w', k), i)
            else:
                rows.append({('run', ('w', k), i): 1})
    # one unknown for each class of runs, each leg, and the powers of L at each string in place of a variable
    var = {}

    def v(key):
        if key[0] == 'run':
            key = ('class', find(up, key))
        return var.setdefault(key, len(var))
    eqs = [[(v(k), c) for k, c in row.items()] for row in rows]
    inc = {}
    for k in at:
        inc[k] = [(v(('run', ('w', k), i)), Fraction(lines[u].steps[words[('w', k)][i0:i0 + lines[u].p]], lines[u].p))
                  for i, (i0, j0, u) in enumerate(of(('w', k)))]
        if given.get(k) and k in counts:                              # its letters, not its steps: |u| for each copy
            u = given[k][0]
            inc[k] = [(v(counts[k]), Fraction(6 * len(u), own[u].grow))]
        elif k in given:
            inc[k] = []
        else:
            inc[k].append((v(('more', k)), Fraction(6)))
    for a, b in pairs:
        eqs.append([t for k in a for t in inc[k]] + [(i, -c) for k in b for i, c in inc[k]])
    n = len(var)
    mat = []
    for eq in eqs:
        row = [Fraction(0)] * n
        for i, c in eq:
            row[i] += c
        den = 1
        for c in row:
            den = den * c.denominator // gcd(den, c.denominator)
        row = [int(c * den) for c in row]
        if any(row) and row not in mat:
            mat.append(row)
    # classes that no equation meets are left as they are
    met = {i for row in mat for i, c in enumerate(row) if c} | {v(c) for c in counts.values()}
    mat += [[int(i == j) for j in range(n)] for i in range(n) if i not in met]
    unit = 6
    for ln in own.values():
        unit = unit * ln.grow // gcd(unit, ln.grow)
        unit = unit * 6 * ln.p // gcd(unit, 6 * ln.p)
    out = []
    for ray in rays(mat, n):
        rise = {k: ray[v(c)] * unit * 6 // own[given[k][0]].grow for k, c in counts.items()}

        def strings(t, ray=ray, rise=rise):
            new = {}
            for k, s in at.items():
                if k in given:
                    new[k] = given[k][0] * (given[k][1] + t * rise.get(k, 0)) if given[k] else s
                    continue
                more = {i: t * unit * ray[v(('run', ('w', k), i))] for i in range(len(of(('w', k))))}
                new[k] = lengthen(s, [(i0, j0, lines[u].p, more[i]) for i, (i0, j0, u) in enumerate(of(('w', k)))])
                new[k] += 'x' * (6 * t * unit * ray[v(('more', k))])
            return new
        out.append((rise, strings))
    return sorted(counts), out, (len(mat), n)


def join(up, a, b):
    up[find(up, a)] = find(up, b)


def up_key(up, run, place):
    join(up, ('run',) + run, ('place',) + place)


def lengthen(s, runs):
    """put into the string, in the middle of each run, the given number of syllables of its own period"""
    fs = factors(s)
    stack = []                                                        # syllables that are left, with their places
    for i, f in enumerate(fs):
        if stack and stack[-1][0] == f:
            stack[-1][1].append(i)
            if len(stack[-1][1]) == 3:
                stack.pop()
        else:
            stack.append((f, [i]))
    word = tuple((f, len(pl)) for f, pl in stack)
    assert word == ev(s)[0]
    cuts = []
    for i, j, p, more in runs:
        if more:
            m = (i + j) // 2
            block = [word[m + 1 - p + (k % p)] for k in range(more)]
            cuts.append((stack[m][1][-1] + 1, [f for f, e in block for _ in range(e)]))
    for place, block in sorted(cuts, key=lambda c: -c[0]):
        fs[place:place] = block
    return string(fs)


def holds(pairs, at):
    return all(ev(''.join(at[k] for k in a)) == ev(''.join(at[k] for k in b))
               and sum(len(at[k]) for k in a) == sum(len(at[k]) for k in b) for a, b in pairs)


def level(pairs, at, given):
    """make the two sides of each pair of one length, by a power of L at the end, as one more variable"""
    at, given, new = dict(at), dict(given), []
    for no, (a, b) in enumerate(pairs):
        gap = sum(len(at[k]) for k in a) - sum(len(at[k]) for k in b)
        assert gap % 6 == 0
        name = 'P%d' % no                                             # in no other pair
        if gap:
            at[name] = 'x' * abs(gap)
            a, b = (a, b + [name]) if gap > 0 else (a + [name], b)
        new.append((a, b))
    return new, at, given


def tried(pairs, at, given):
    assert holds(pairs, at)
    counts, found, size = pump(pairs, at, given)
    good = all(holds(pairs, strings(t)) for _, strings in found for t in (1, 2))
    total = {k: sum(r[k] for r, _ in found) for k in counts}
    return good, len(found), size, total


# --------------------------------------------------------------------------------------- C1: strings as lists
def lists_ok(most):
    for n in range(1, most + 1):
        seen = set()
        for s in product(N, repeat=n):
            fs = factors(s)
            w, p = [], (0, 1, 2)
            for f in fs:
                push(w, f, 1)
            for f in reversed(fs):
                p = tuple(p[k] for k in swap(f))
            seen.add(tuple(fs))
            if (tuple(w), p) != ev(s) or string(fs) != ''.join(s):
                return False
        if len(seen) != 3 ** n:
            return False
    return True


check('C1 the strings to length seven and their lists', lists_ok(7))


# ---------------------------------------------------------------------------------------------- C2: systems by hand
def by_hand():
    out = []
    x = 'xxz' * 40
    p, q, r = x[:30], x[30:75], x[75:]
    out.append(('W A B ~ X B A, two segments of X = (xxz)^40 exchanged', [(['W', 'A', 'B'], ['X', 'B', 'A'])],
                {'X': x, 'W': p + r + q, 'A': back(q), 'B': back(r)}, {'X': ('xxz', 40)}))
    u = 'xxyxxz'
    x = u * 30
    out.append(('X c X ~ c N, X = (xxyxxz)^30 turned round by c = yyy', [(['X', 'c', 'X'], ['c', 'N'])],
                {'X': x, 'c': 'yyy', 'N': 'x' * (2 * len(x))}, {'X': (u, 30), 'c': None}))
    for u in ('xxz', 'xxxz'):
        x = u * 30
        w = (x + 'yx') * 5
        out.append(('W X c ~ X c W, W V ~ Y, X = (%s)^30, W = (X c)^5, Y = (xy)^150' % u,
                    [(['W', 'X', 'c'], ['X', 'c', 'W']), (['W', 'V'], ['Y'])],
                    {'X': x, 'c': 'yx', 'W': w, 'Y': 'xy' * 150, 'V': back(w) + 'xy' * 150},
                    {'X': (u, 30), 'c': None, 'Y': ('xy', 150)}))
    x, y = 'xxz' * 12, 'xxz' * 31                             # Z = Y^12 at the counts 12, 31 and 12 * 31, step by step
    at, pairs = {'X': x, 'Y': y, 'Z': 'xxz' * 372, 'W1': y}, [(['W1'], ['Y'])]
    for i in range(2, 13):
        at['W%d' % i] = y * i
        pairs.append((['W%d' % i], ['W%d' % (i - 1), 'Y']))
    pairs.append((['W12'], ['Z']))
    out.append(('Z ~ Y^12 step by step, beside X = (xxz)^12', pairs, at,
                {'X': ('xxz', 12), 'Y': ('xxz', 31), 'Z': ('xxz', 372)}))
    return out


for name, pairs, at, given in by_hand():
    good, many, size, total = tried(*level(pairs, at, given))
    check('C2 %s: rays, equations and unknowns, rises added up' % name, good and all(total.values()),
          (many, size, total))

# ------------------------------------------------------------------------------------------------ C3: at random
random.seed(1228)
POOL = ['xxz', 'xy', 'xxxz', 'xxyxxz', 'xxyzy', 'xyz', 'xxyy']
bad, sizes, rose, seen = [], [], 0, 0
for trial in range(40):
    given, at, pairs = {}, {}, []
    for k in 'XYZ'[:random.randint(1, 3)]:
        u, a = random.choice(POOL[:3 + trial % 5]), random.randint(90, 160)
        given[k], at[k] = (u, a), u * a
    for k in ('c', 'd'):
        given[k], at[k] = None, ''.join(random.choice(N) for _ in range(random.randint(1, 7)))
    for i in range(random.randint(2, 5)):
        k, kind = 'W%d' % i, random.random()
        have = [h for h in at if at[h]]
        if kind < .3:                                                 # a product
            some = [random.choice(have) for _ in range(random.randint(2, 3))]
            at[k] = ''.join(at[h] for h in some)
            pairs.append(([k], some))
        elif kind < .55:                                              # an inverse
            h = random.choice(have)
            at[k], at[k + 'L'] = back(at[h]), 'x' * 6
            pairs.append(([k, h], [k + 'L']))
            at[k + 'L'] = 'x' * (len(at[k]) + len(at[h]))
        elif kind < .8:                                               # two cuts of one word, one inside the other
            h = random.choice([h for h in have if len(at[h]) > 5])
            m, n = sorted(random.sample(range(1, len(at[h])), 2))
            at.update({k: at[h][:m], k + 'a': at[h][m:], k + 'b': at[h][:n], k + 'c': at[h][n:], k + 'd': at[h][m:n]})
            pairs += [([h], [k, k + 'a']), ([h], [k + 'b', k + 'c']), ([k + 'b'], [k, k + 'd']),
                     ([k + 'a'], [k + 'd', k + 'c'])]
        else:                                                         # a power of a product, by commuting with it
            some = [random.choice(have) for _ in range(2)]
            at[k] = ''.join(at[h] for h in some) * random.randint(2, 3)
            pairs.append(([k] + some, some + [k]))
    if max(map(len, at.values())) > 12000:
        continue
    seen += 1
    pairs, at, given = level(pairs, at, given)
    good, many, size, total = tried(pairs, at, given)
    sizes.append(size[1])
    rose += all(total.values())
    if not good:
        bad.append(trial)
check('C3 systems tried, those where some ray fails, the most unknowns, systems in which every count can rise', not bad
      and rose == seen, (seen, bad, max(sizes), rose))



# ----------------------------------------------------------------------------------- C4: a quotient of class two
def basis(word):
    """an element of F4, a word in t, T, c, C, as a list of (k, e): k = 0 to 3 the number of s(i, j), e = 1 or -1"""
    out, i, j = [], 0, 0

    def add(i, j, e):
        if j and i < 2:
            out.append((2 * i + j - 1, e))
        elif j:                                                       # s(0, j) s(1, j) s(2, j) = 1
            out.extend([(j + 1, -1), (j - 1, -1)] if e > 0 else [(j - 1, 1), (j + 1, 1)])
    for ch in word:
        if ch == 't':
            add(i, j, 1)
            i = (i + 1) % 3
        elif ch == 'T':
            i = (i - 1) % 3
            add(i, j, -1)
        else:
            j = (j + (1 if ch == 'c' else -1)) % 3
    assert (i, j) == (0, 0)
    return out


def times2(a, b):
    """the product in the free group of class two on four generators"""
    com = [x + y for x, y in zip(a[1], b[1])]
    for n, (k, m) in enumerate(PAIRS):
        com[n] += a[0][m] * b[0][k]                                   # g_m^i g_k^j = g_k^j g_m^i [g_m, g_k]^(i j)
    return tuple(x + y for x, y in zip(a[0], b[0])), tuple(com)


PAIRS = [(k, m) for k in range(4) for m in range(k + 1, 4)]
ONE = ((0,) * 4, (0,) * 6)


def class2(s):
    out = ONE
    odd, word = P.value(s)
    assert not odd
    for k, e in basis(word):
        gen = tuple(e if i == k else 0 for i in range(4))
        out = times2(out, (gen, (0,) * 6))
    return out


def powers(g, n):
    out = [ONE]
    for _ in range(n):
        out.append(times2(out[-1], g))
    return out


def says_product():
    u = 'xxyyyy'                                                      # c t c^-1 t^-1
    v = next(''.join(s) for n in (6, 12) for s in product(N, repeat=n)
             if P.value(s)[0] == 0 and P.value(s)[1] == 'CtcT')
    q = back(u) + back(v) + u + v
    k, rest = divmod(len(q), 6)
    gens = [class2(w)[0] for w in (u, v)]
    good = not rest and gens == [(1, 0, 0, 0), (0, 1, 0, 0)] and class2(q)[0] == (0,) * 4 and class2(q) != ONE
    us, vs, qs = powers(class2(u), 6), powers(class2(v), 6), powers(class2(q), 40)
    here, there = set(), set()
    for a, b, c in product(range(1, 7), range(1, 7), range(1, 41)):
        good &= len(u) * a + len(v) * b + 6 * k * c == len(v) * b + len(u) * a + len(q) * c
        if times2(us[a], vs[b]) == times2(times2(vs[b], us[a]), qs[c]):
            here.add((a, b, c))
        if c <= 36 and ev(u * a + v * b) == ev(v * b + u * a + q * c):
            there.add((a, b, c))
    return good and here == {(a, b, a * b) for a in range(1, 7) for b in range(1, 7)}, there, (u, v, len(q))


good, there, size = says_product()
check('C4 in class two the pair holds exactly at c = ab, in G0 at (1, 1, 1) alone; u, v and the length of q',
      good and there == {(1, 1, 1)}, size)

print('ALL', all(OK))
sys.exit(0 if all(OK) else 1)
