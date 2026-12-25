"""The braid and the trefoil in the cube law, against its free model (python3 -I braid.py; standard library only).

Q6 is the monoid of x, y, z with the six cube clauses aaa b ~ c aaa (b not a, c the third letter) and the shared
square x^6 ~ y^6 ~ z^6: the cube law with the square of `lean/ternary/Prelude3.lean` (the tie `Tie`, its rules assumed)
read on strings at the frame of the letters, the square's links among its rules and the other pairs in
`lean/ternary/Q6.lean`.
Every clause keeps the count, so the classes at count k are computed exactly by a union-find of single clause steps
over all 3^k rows of k letters, and the class of one row by a search of its clause steps.
`lean/ternary/Q6Braid.lean` states the braid and the trefoil ties of (1) as closed ties of `Tie`; the cubes crossing
follow from `lean/ternary/Q6Rows.lean` (its ties among the words of the hub at count 6). (2) to (4) are separations
and readings, facts of the model, not statements of the kernel.

Checks, exact to the bounds named:
  (1) the ties hold in the model: the cubes cross, aaa bbb ~ ccc aaa (count 6); the braid relation
      aaa bbb aaa ~ bbb aaa bbb (count 9); with d = xxx yyy xxx and T = xxx yyy, d d, T T T and x^18 are one class,
      and so is T' T' T' (T' = yyy xxx), a search of the class of x^18, which has 63399 rows;
  (2) the image of the braid monoid is a proper quotient: in the braid monoid <a, b | aba = bab> no relation applies
      to aa or to bb, so each is alone in its class and the two are apart, while their images x^6 and y^6 are tied in
      Q6 (count 6);
  (3) in the braid group the two squares are apart too: a -> (1, 1; 0, 1), b -> (1, 0; -1, 1) in SL(2, Z) keeps
      aba = bab and sends a^2 and b^2 to two matrices;
  (4) the levels of the rows of three, a reading: the 27 rows are 27 classes of Q6; they
      fall into the cubes (3), the nine (xxy yyz zzx, xyy yzz zxx, xzy yxz zyx), the nine' (the nine read backwards)
      and the palindromes aba (b not a) in two lines, xyx yzy zxz and xzx yxy zyz (3 + 3'). The turn T carries each
      set onto itself (T r ~ r' T, every letter of r turned x -> y -> z -> x); each cube aaa exchanges the nine and
      the nine' and exchanges the two lines of the palindromes (aaa r ~ r' aaa, r' the row with b and c exchanged).
      These sets are a reading, not classes. (`Q6Rows` groups the rows of two letters as one place row, the
      palindromes among them: another reading of the same ties.)
Every separation here ("apart", "alone") is a fact of the free model to the bound, not a statement of the kernel.
Exit 1 on a FAIL; the last line is ALL True or ALL False."""
import collections
import itertools
import sys

L = 'xyz'
EXPECT_X18 = 63399


def third(a, b):
    return next(c for c in L if c not in (a, b))


def exch(a):
    o = [c for c in L if c != a]
    return {a: a, o[0]: o[1], o[1]: o[0]}


ROT = {'x': 'y', 'y': 'z', 'z': 'x'}
CLAUSES = [(a * 3 + b, third(a, b) + a * 3) for a in L for b in L if b != a]
Q6 = CLAUSES + [('x' * 6, 'y' * 6), ('y' * 6, 'z' * 6)]

ok = True


def check(cond, msg):
    global ok
    print(('ok    ' if cond else 'FAIL  ') + msg)
    ok = ok and bool(cond)


def steps(w, ties):
    for l, r in ties:
        for p, q in ((l, r), (r, l)):
            i = w.find(p)
            while i >= 0:
                yield w[:i] + q + w[i + len(p):]
                i = w.find(p, i + 1)


def classes(k, ties=Q6):
    """the class of every row of k letters, as a dict row -> root"""
    words = [''.join(t) for t in itertools.product(L, repeat=k)]
    par = {w: w for w in words}

    def f(w):
        while par[w] != w:
            par[w] = par[par[w]]
            w = par[w]
        return w
    for w in words:
        for v in steps(w, ties):
            a, b = f(w), f(v)
            if a != b:
                par[a] = b
    return {w: f(w) for w in words}


def cls(w, ties):
    seen, dq = {w}, collections.deque([w])
    while dq:
        u = dq.popleft()
        for v in steps(u, ties):
            if v not in seen:
                seen.add(v)
                dq.append(v)
    return seen


X, Y = 'xxx', 'yyy'
T, T_ = X + Y, Y + X
D = X + Y + X
C6, C9 = classes(6), classes(9)

# (1) the ties of Q6Braid, and the cubes crossing of Q6Rows
check(all(C6[a * 3 + b * 3] == C6[third(a, b) * 3 + a * 3] for a in L for b in L if b != a),
      '(1) the cubes cross: aaa bbb ~ ccc aaa, the six pairs')
check(all(C9[a * 3 + b * 3 + a * 3] == C9[b * 3 + a * 3 + b * 3] for a, b in (('x', 'y'), ('y', 'z'), ('z', 'x'))),
      '(1) the braid relation aaa bbb aaa ~ bbb aaa bbb, the three pairs')
x18 = cls('x' * 18, Q6)
check(len(x18) == EXPECT_X18, f'(1) the class of x^18 has {len(x18)} rows')
check(D * 2 in x18 and T * 3 in x18 and T_ * 3 in x18, '(1) d d, T T T, T\' T\' T\' and x^18 are one class')

# (2) the braid monoid: aa and bb alone in their classes; their images tied
BRAID = [('aba', 'bab')]
check(cls('aa', BRAID) == {'aa'} and cls('bb', BRAID) == {'bb'},
      '(2) in the braid monoid aa and bb are each alone in their class, so apart')
check(C6[X + X] == C6[Y + Y], '(2) their images xxx xxx and yyy yyy are tied in Q6: the image is a proper quotient')


# (3) the braid group: the squares apart in SL(2, Z)
def mul(p, q):
    return tuple(tuple(sum(p[i][k] * q[k][j] for k in range(2)) for j in range(2)) for i in range(2))


A, B = ((1, 1), (0, 1)), ((1, 0), (-1, 1))
check(mul(mul(A, B), A) == mul(mul(B, A), B), '(3) a -> (1, 1; 0, 1), b -> (1, 0; -1, 1) keeps aba = bab')
check(mul(A, A) != mul(B, B), '(3) and sends a^2 and b^2 to two matrices: apart in the braid group')

# (4) the levels of the rows of three, a reading
C3 = classes(3)
rows = [''.join(t) for t in itertools.product(L, repeat=3)]
check(len(set(C3.values())) == 27, '(4) the 27 rows of three are 27 classes of Q6')
CUBES = [a * 3 for a in L]
NINE = ['xxy', 'yyz', 'zzx', 'xyy', 'yzz', 'zxx', 'xzy', 'yxz', 'zyx']
NINE_ = [r[::-1] for r in NINE]
PAL, PAL_ = ['xyx', 'yzy', 'zxz'], ['xzx', 'yxy', 'zyz']
SETS = {'cubes': CUBES, 'nine': NINE, "nine'": NINE_, 'palindromes': PAL, "palindromes'": PAL_}
check(sorted(CUBES + NINE + NINE_ + PAL + PAL_) == sorted(rows), '(4) the five sets are the 27 rows, each once')
turn = lambda r: ''.join(ROT[c] for c in r)
twist = lambda a, r: ''.join(exch(a)[c] for c in r)
check(all(C9[T + r] == C9[turn(r) + T] for r in rows), '(4) T r ~ r\' T for every row r of three, r\' turned')
check(all(set(map(turn, s)) == set(s) for s in SETS.values()), '(4) the turn carries each of the five sets onto itself')
check(all(C6[a * 3 + r] == C6[twist(a, r) + a * 3] for a in L for r in rows),
      '(4) aaa r ~ r\' aaa for every cube and every row r of three, r\' with b and c exchanged')
check(all(set(twist(a, r) for r in NINE) == set(NINE_) and set(twist(a, r) for r in PAL) == set(PAL_)
          and set(twist(a, r) for r in CUBES) == set(CUBES) for a in L),
      '(4) each cube exchanges the nine and the nine\', and the two lines of the palindromes, and keeps the cubes')

print('ALL', ok)
sys.exit(0 if ok else 1)
