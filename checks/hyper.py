"""The closings x^(6m) ~ lap^m, the hyperbolic shells of incidence 6m (python3 -I hyper.py; standard library only).

M = <x, y, z | yx ~ xz ~ zy>, the centre d = yx, the lap = d d d = yxyxyx. Every tie below relates two words of one
count (number of letters), so the classes of a set of ties at count k are the components of the one-step
substitutions among the 3^k words of count k: a union-find over all of them, exact. Nothing is read back (no
cancellation): a class is reached by substituting one side of a tie for the other at a place, and nothing else.

  H1  [exact, count 12] In M, y^6 (xyz)^2 ~ lap^2, and its two turns (x -> y -> z -> x): z^6 (yzx)^2 ~ lap^2,
      x^6 (zxy)^2 ~ lap^2. The classes of M at count 12 number 2^13 - 1 = 8191 (the free model's count), and the
      class of lap^2 has 23823 writings.
      At count 6, y^6 and (xyz)^2 are in two classes of M: the closing of H3 is not a tie of M.
      The same shape at count 6, the flat shell's: s^3 (b s a) ~ lap for xxx.zxy, yyy.xyz, zzz.yzx.
  H2  [arithmetic, printed as NOTE and kept out of ALL] x^(6m) ~ lap^m keeps the count: both sides have 6m
      letters, m = 1..6, so the count is an invariant of every class of M with this closing. Against it, x^n ~ lap
      for n = 2..5, 7..12 ties words of n and 6 letters. [exact] In M with the flat closing x^6 ~ lap,
      x^12 ~ lap^2 (count 12), so the flat shell is a quotient of the shell closed at m = 2.
  H3  [exact, count 12] The n = 12 family: M with (xyz)^2 ~ y^6 ties y^12 to lap^2, and an explicit chain is
      written and checked step by step: y^12 -> y^6 (xyz)^2 by the closing at the seventh place, then a chain of
      26 single moves of M to (yx)^6, found breadth first. Nothing is read back. With the closing and its two turns,
      x^12 ~ y^12 ~ z^12 ~ lap^2.
      The flat closing F6, s^3 ~ b s a, gives the n = 12 closing F12, (b s a)^2 ~ s^6 (two substitutions), each
      leg; F12 does not give F6 (the classes at counts 1..6, 3, 7, 15, 31, 63, 124 against 3, 7, 12, 19, 27, 37).
  H4  [exact, counts 6m, m = 1..6] The family F6m, s^(3m) ~ (b s a)^m (F6 and F12 at m = 1, 2): s^(6m) ~ lap^m for
      each leg, by a chain written out and checked move by move: the closing once, then s^3 (b s a) ~ lap and
      s lap ~ lap s (chains of M found at counts 6 and 7) applied in place, m times. The chain's form is the same at
      every m [argument]; it reads nothing back and uses no normal form.
Bounds: counts 6, 7 and 12, every word of each count; counts 6m, m = 1..6, along the chains. Exit 1 on a FAIL; the
last line is ALL True or ALL False."""
import sys
from collections import deque

LET = 'xyz'
DIG = {c: i for i, c in enumerate(LET)}
RESULTS = []


def check(name, ok, info=''):
    RESULTS.append(bool(ok))
    print(('PASS ' if ok else 'FAIL ') + name + ((': ' + str(info)) if info != '' else ''))


def note(name, value):
    """arithmetic that cannot fail, printed and kept out of ALL"""
    print('NOTE [arithmetic] ' + name + ': ' + str(value))


def code(w):
    n = 0
    for c in w:
        n = 3 * n + DIG[c]
    return n


def word(n, k):
    s = []
    for _ in range(k):
        n, r = divmod(n, 3)
        s.append(LET[r])
    return ''.join(reversed(s))


class Classes:
    """The classes of the words of count k under TIES (pairs of words of one length), by union-find over all 3^k
    words. A tie is used at every place where one of its sides is written, in both directions."""

    def __init__(self, k, ties):
        for u, v in ties:
            assert len(u) == len(v), ('a tie that changes the count', u, v)
        self.k = k
        n = 3 ** k
        par = list(range(n))
        self.par = par

        def find(i):
            r = i
            while par[r] != r:
                r = par[r]
            while par[i] != r:
                par[i], i = r, par[i]
            return r
        self.find = find
        # the blocks of each length, tied among themselves by the ties of that length: block code -> a member code
        by_len = {}
        for u, v in ties:
            by_len.setdefault(len(u), []).append((code(u), code(v)))
        canon = {}
        for L, pairs in by_len.items():
            bp = {}

            def bf(a):
                while bp.setdefault(a, a) != a:
                    a = bp[a]
                return a
            for a, b in pairs:
                ra, rb = bf(a), bf(b)
                if ra != rb:
                    bp[ra] = rb
            canon[L] = {a: bf(a) for a in list(bp)}
        for L, cmap in canon.items():
            if L > k:
                continue
            mod = 3 ** L
            pows = [3 ** (k - L - i) for i in range(k - L + 1)]
            for w in range(n):
                for p in pows:
                    blk = (w // p) % mod
                    c = cmap.get(blk)
                    if c is not None and c != blk:
                        a, b = find(w), find(w + (c - blk) * p)
                        if a != b:
                            par[a] = b

    def same(self, u, v):
        assert len(u) == len(v) == self.k
        return self.find(code(u)) == self.find(code(v))

    def count(self):
        return len({self.find(i) for i in range(3 ** self.k)})

    def size(self, u):
        r = self.find(code(u))
        return sum(1 for i in range(3 ** self.k) if self.find(i) == r)


def neighbours(w, ties):
    for u, v in ties:
        for a, b in ((u, v), (v, u)):
            i = w.find(a)
            while i >= 0:
                yield w[:i] + b + w[i + len(a):], (a, b, i)
                i = w.find(a, i + 1)


def chain(s, t, ties):
    """A shortest chain of single substitutions from s to t (breadth first over the class of s), or None."""
    prev = {s: None}
    q = deque([s])
    while q:
        w = q.popleft()
        if w == t:
            out = [t]
            while prev[out[-1]] is not None:
                out.append(prev[out[-1]][0])
            return list(reversed(out))
        for w2, step in neighbours(w, ties):
            if w2 not in prev:
                prev[w2] = (w, step)
                q.append(w2)
    return None


def one_step(u, v, ties):
    """u and v differ by one side of one tie written in place of the other at one place."""
    return any(w2 == v for w2, _ in neighbours(u, ties))


def turn(w):
    return w.translate(str.maketrans('xyz', 'yzx'))


TIE = [('yx', 'xz'), ('xz', 'zy')]
LAP = 'yx' * 3
LAP2 = LAP * 2

# ---- H1
M12 = Classes(12, TIE)
check('H1 the classes of M at count 12 number 2^13 - 1', M12.count() == 2 ** 13 - 1, M12.count())
lhs = 'y' * 6 + 'xyz' * 2
check('H1 y^6 (xyz)^2 ~ lap^2 in M, and the class of lap^2 has 23823 writings',
      M12.same(lhs, LAP2) and M12.size(LAP2) == 23823, M12.size(LAP2))
check('H1 the turns: z^6 (yzx)^2 ~ lap^2, x^6 (zxy)^2 ~ lap^2',
      M12.same(turn(lhs), LAP2) and M12.same(turn(turn(lhs)), LAP2), [turn(lhs), turn(turn(lhs))])
M6 = Classes(6, TIE)
check('H1 y^6 and (xyz)^2 are two classes of M at count 6 (the closing is not a tie of M)',
      not M6.same('y' * 6, 'xyz' * 2))
check('H1 the flat shape at count 6: s^3 (b s a) ~ lap for xxx.zxy, yyy.xyz, zzz.yzx',
      all(M6.same(s * 3 + bsa, LAP) for s, bsa in (('x', 'zxy'), ('y', 'xyz'), ('z', 'yzx'))))

# ---- H2
note('H2 x^(6m) and lap^m have one count, m = 1..6',
     all(len('x' * (6 * m)) == len(LAP * m) == 6 * m for m in range(1, 7)))
note('H2 against it, x^n ~ lap changes the count for n = 2..5, 7..12',
     all(len('x' * n) != len(LAP) for n in list(range(2, 6)) + list(range(7, 13))))
FLAT1 = [('x' * 6, LAP)]
F12 = Classes(12, TIE + FLAT1)
check('H2 in M with x^6 ~ lap, x^12 ~ lap^2 (the flat shell a quotient of the shell closed at m = 2)',
      F12.same('x' * 12, LAP2))

# ---- H3
CL = [('xyz' * 2, 'y' * 6)]
C12 = Classes(12, TIE + CL)
check('H3 M with (xyz)^2 ~ y^6 ties y^12 to lap^2 (count 12)', C12.same('y' * 12, LAP2))
step1 = 'y' * 6 + 'xyz' * 2
ok1 = one_step('y' * 12, step1, CL)
path = chain(step1, LAP2, TIE)
ok2 = path is not None and all(one_step(path[i], path[i + 1], TIE) for i in range(len(path) - 1))
check('H3 the chain y^12 -> y^6 (xyz)^2 (the closing at the seventh place) -> (yx)^6 by a chain of 26 single moves '
      'of M (found breadth first)', ok1 and ok2 and len(path) - 1 == 26,
      '%d moves of M after the closing' % (len(path) - 1 if path else -1))
if path:
    print('    ' + ' -> '.join(['y' * 12] + path))
CL3 = CL + [(turn(u), turn(v)) for u, v in CL] + [(turn(turn(u)), turn(turn(v))) for u, v in CL]
C12t = Classes(12, TIE + CL3)
check('H3 with the closing and its two turns, x^12 ~ y^12 ~ z^12 ~ lap^2',
      all(C12t.same(s * 12, LAP2) for s in 'xyz'), [u + '~' + v for u, v in CL3])
single = [s for s in 'xyz' if C12.same(s * 12, LAP2)]
print('    (the closing alone, without its turns, ties to lap^2 the twelfth powers of: %s)' % ', '.join(single))
BSA = {'x': 'zxy', 'y': 'xyz', 'z': 'yzx'}       # b s a: the leg s with the two others round it
FLAT = [(s * 3, BSA[s]) for s in LET]
F6 = Classes(6, TIE + FLAT)
check('H3 the flat closing s^3 ~ b s a gives (b s a)^2 ~ s^6 at count 6, each leg',
      all(F6.same(BSA[s] * 2, s * 6) for s in LET))
check('H3 ... by two substitutions, nothing read back', all(
    one_step(s * 6, BSA[s] + s * 3, FLAT) and one_step(BSA[s] + s * 3, BSA[s] * 2, FLAT) for s in LET))

F12 = [(BSA[s] * 2, s * 6) for s in LET]
t12 = [Classes(k, TIE + F12).count() for k in range(1, 7)]
t6 = [Classes(k, TIE + FLAT).count() for k in range(1, 7)]
check('H3 F12 does not give F6: the classes at counts 1..6 are 3, 7, 15, 31, 63, 124 with F12 against 3, 7, 12, 19, 27, '
      '37 with F6; at count 3 s^3 and b s a stay apart with F12', t12 == [3, 7, 15, 31, 63, 124]
      and t6 == [3, 7, 12, 19, 27, 37] and not any(Classes(3, TIE + F12).same(s * 3, BSA[s]) for s in LET),
      (t12, t6))

# ---- H4: the family F6m, s^(3m) ~ (b s a)^m, ties s^(6m) to lap^m, m = 1..6, by a chain written out
C1 = {s: chain(s * 3 + BSA[s], LAP, TIE) for s in LET}           # s^3 (b s a) -> lap in M, count 6
C2 = {s: chain(s + LAP, LAP + s, TIE) for s in LET}             # s lap -> lap s in M, count 7


def in_place(w, i, path):
    """the chain PATH (of words of one length) applied at the place i of w"""
    L = len(path[0])
    assert w[i:i + L] == path[0]
    return [w[:i] + p + w[i + L:] for p in path[1:]]


def family_chain(s, m):
    """s^(6m) -> s^(3m) (b s a)^m by the closing F6m, then to lap^m by moves of M alone; None when M has no
    chain for one of the two pieces"""
    if C1[s] is None or C2[s] is None:
        return None
    w = s * (3 * m) + BSA[s] * m
    out = [s * (6 * m), w]
    for i in range(m, 0, -1):
        # w = lap^(m-i) s^(3i) (b s a)^i: the s^3 (b s a) in the middle becomes a lap ...
        pos = 6 * (m - i) + 3 * (i - 1)
        out += in_place(out[-1], pos, C1[s])
        # ... which passes the 3(i-1) legs s before it, one at a time
        for q in range(3 * (i - 1), 0, -1):
            out += in_place(out[-1], 6 * (m - i) + q - 1, C2[s])
    return out


ok4, lens = True, {}
for s in LET:
    for m in range(1, 7):
        ch = family_chain(s, m)
        if ch is None:
            ok4 = False
            lens[(s, m)] = None
            continue
        closing_ok = one_step(ch[0], ch[1], [(s * (3 * m), BSA[s] * m)])
        moves_ok = all(one_step(ch[k], ch[k + 1], TIE) for k in range(1, len(ch) - 1))
        ok4 &= closing_ok and moves_ok and ch[-1] == LAP * m
        lens[(s, m)] = len(ch) - 2
check('H4 the family F6m: with s^(3m) ~ (b s a)^m, s^(6m) ~ lap^m for each leg, m = 1..6: one closing, then single '
      'moves of M (s^3 (b s a) ~ lap and s lap ~ lap s, in place), nothing read back', ok4,
      'moves of M at m = 1..6 for y: %s' % [lens[('y', m)] for m in range(1, 7)])

ok = all(RESULTS)
print('ALL', ok)
sys.exit(0 if ok else 1)
