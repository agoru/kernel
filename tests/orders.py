"""The square of a word with any order, and the closings of a turn and a step (python3 -I orders.py; standard library
only).

An element of G0^+ = <t> * <c>, both of order three, is a list of (letter, exponent). It is read at two matrices S, C
of SL(2) with trace -1 and tr(SC) = u, exactly, in the basis 1, S, C, SC over Z[u]; a polynomial in u is the tuple of
its coefficients. An element of odd length is one of G0^+ times tau = x^3, which inverts t and fixes c.
 O1 x^6 = 1, x^3 y^3 = t, x^2 = c and x^2 y^4 = [c, t], in the reading of the letters used below.
 O2 The trace of a string of n pairs t^a c^b, a and b not zero, is a polynomial in u of degree n with leading
    coefficient 1 or -1: 3,000 strings from a fixed seed, to n = 9.
 O3 tau carries the square of each word of 1, 3 or 5 letters to a conjugate of it.
 O4 At four squares of words and at the products of two reflections with no common TriStar, of one colour and of two,
    and at every m from 2 to 13: a prime q that does not divide 6m and matrices modulo q at which the element, and its
    image under tau, have order exactly m modulo the scalars, with S and C of order three.
 O5 (xyz)^2 is conjugate to the cube of c^-1 t^-1 c^-1 t, whose trace is 1 + u - u^2.
 O6 Two different cyclic permutations of (tc)^m, (t^-1 c)^m and their inverses, starting in a syllable or inside one,
    have a common start of at most three syllables, m = 3 to 14; [t, c t c^-1] has eight syllables.
Exit 1 on a FAIL; the last line is ALL True or ALL False."""
import itertools
import math
import random
import sys

OK = True


def check(name, ok):
    global OK
    OK &= bool(ok)
    print('%s %s' % ('PASS' if ok else 'FAIL', name))


# --- polynomials in u
def add(*ps):
    return trim(tuple(sum(p[i] for p in ps if i < len(p)) for i in range(max(map(len, ps)))))


def mul(p, q):
    r = [0] * (len(p) + len(q) - 1) if p and q else []
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            r[i + j] += x * y
    return trim(tuple(r))


def neg(p):
    return tuple(-x for x in p)


def trim(p):
    while p and p[-1] == 0:
        p = p[:-1]
    return p


# --- a + b S + c C + d SC, by S^2 = -1 - S, C^2 = -1 - C and CS = u - 1 - S - C - SC
def times_s(x):
    a, b, c, d = x
    return add(neg(b), mul(c, (-1, 1)), d), add(a, neg(b), neg(c), mul(d, (0, 1))), add(neg(c), d), neg(c)


def times_c(x):
    a, b, c, d = x
    return neg(c), neg(d), add(a, neg(c)), add(b, neg(d))


def trace(r):
    x = ((1,), (), (), ())
    for g, k in r:
        for _ in range(k % 3):
            x = (times_s if g == 't' else times_c)(x)
    a, b, c, d = x
    return add(mul((2,), a), neg(b), neg(c), mul(d, (0, 1)))


# --- the free product
def reduced(r):
    o = []
    for g, k in r:
        if o and o[-1][0] == g:
            k += o.pop()[1]
        if k % 3:
            o.append((g, k % 3))
    return o


def cyclic(r):
    r = reduced(r)
    while len(r) > 1 and r[0][0] == r[-1][0]:
        r = reduced([r[-1]] + r[:-1])
    return r


def inverse(r):
    return [(g, -k % 3) for g, k in reversed(r)]


def tau(r):
    """conjugation by tau = g_x^3, which inverts t and fixes c"""
    return [(g, -k % 3 if g == 't' else k) for g, k in r]


def conjugate(r, s):
    r, s = cyclic(r), cyclic(s)
    return len(r) == len(s) and any(r[i:] + r[:i] == s for i in range(max(1, len(r))))


def even(word):
    """a string of even length in x = tau c^-1, y = t x t^-1, z = t^-1 x t, as an element of G0^+: each letter is
    t^k tau c^-1 t^-k, and a tau, moved to the front, inverts the t behind it"""
    sign, o = 1, []
    for a in word:
        k = {'x': 0, 'y': 1, 'z': -1}[a]
        o.append(('t', sign * k))
        sign = -sign
        o += [('c', -1), ('t', -sign * k)]
    assert sign == 1
    return reduced(o)


# --- matrices modulo a prime q
def mm(x, y, q):
    a, b, c, d = x
    e, f, g, h = y
    return (a*e + b*g) % q, (a*f + b*h) % q, (c*e + d*g) % q, (c*f + d*h) % q


def power(x, n, q):
    r = (1, 0, 0, 1)
    for _ in range(n):
        r = mm(r, x, q)
    return r


def scalar(x):
    return x[1] == x[2] == 0 and x[0] == x[3]


def order(x, q):
    r, n = x, 1
    while not scalar(r):
        r, n = mm(r, x, q), n + 1
    return n


def pair(u, q):
    """S, C of trace -1 and determinant 1 with tr(SC) = u, C not scalar"""
    for b in range(q):
        for d in range(q):
            a, c = -1 - d, u + b + d
            if (a*d - b*c - 1) % q == 0:
                return (0, 1, q - 1, q - 1), (a % q, b, c % q, d)


def model(r, m):
    """a prime q, not dividing 6m, and S, C modulo q at which r has trace e + 1/e with e of order 2m"""
    f = trace(r)
    q = 2*m + 1
    while True:
        if q > 3 and all(q % d for d in range(2, math.isqrt(q) + 1)):
            for g in range(2, q):
                e = pow(g, (q - 1)//(2*m), q)
                if all(pow(e, 2*m//d, q) != 1 for d in range(2, 2*m + 1) if 2*m % d == 0):
                    a = (e + pow(e, -1, q)) % q
                    for u in range(q):
                        if (sum(c * pow(u, i, q) for i, c in enumerate(f)) - a) % q == 0:
                            p = pair(u, q)
                            if p:
                                return q, *p
        q += 2*m


def read(r, s, c, q):
    x = (1, 0, 0, 1)
    for g, k in r:
        x = mm(x, power(s if g == 't' else c, k, q), q)
    return x


def closures(m):
    """the weakly cyclically reduced conjugates of the strings (t^a c^b)^m, a, b = 1, 2: the cyclic permutations, and
    those that start and end inside one syllable e = s s, with s = e^-1"""
    out = set()
    for a, b in itertools.product((1, 2), (1, 2)):
        w = [('t', a), ('c', b)] * m
        for i in range(2):
            v = w[i:] + w[:i]
            g, e = v[0]
            out |= {tuple(v), ((g, 3 - e), *v[1:], (g, 3 - e))}
    return out


def piece(r, s):
    """the syllables of the longest common start of two of them, its last syllable possibly a part of one"""
    k = 0
    while k < min(len(r), len(s)) and r[k] == s[k]:
        k += 1
    return k + (k < min(len(r), len(s)) and r[k][0] == s[k][0])


def main():
    check('O1 x^6 = 1, x^3 y^3 = t, x^2 = c, x^2 y^4 = [c, t]', even('xxxxxx') == [] and even('xxxyyy') == [('t', 1)]
          and even('xx') == [('c', 1)] and even('xxyyyy') == [('c', 1), ('t', 1), ('c', 2), ('t', 2)])

    rnd = random.Random(2)
    ok = True
    for _ in range(3000):
        n = rnd.randint(1, 9)
        p = trace([x for _ in range(n) for x in (('t', rnd.choice((1, 2))), ('c', rnd.choice((1, 2))))])
        ok &= len(p) == n + 1 and abs(p[-1]) == 1
    check('O2 the trace of n pairs t^a c^b has degree n in u and leading coefficient 1 or -1 (3000 strings)', ok)

    words = [even(w + w) for n in (1, 3, 5) for w in itertools.product('xyz', repeat=n)]
    far = sum(len(cyclic(r)) > 1 for r in words)
    check('O3 tau carries the square of each word of 1, 3 or 5 letters to a conjugate of it; %d of the %d squares have '
          'infinite order' % (far, len(words)), all(conjugate(tau(r), r) for r in words))

    tests = {'(xyz)^2': even('xyzxyz'), '(xxy)^2': even('xxyxxy'), '(xyx)^2': even('xyxxyx'),
             '(xyxxz)^2': even('xyxxzxyxxz'), 'two reflections of one colour': [('c', 1), ('t', 1), ('c', 2), ('t', 2)],
             'two reflections of two colours': [('t', 1), ('c', 1), ('t', 1), ('c', 2)]}
    for name, r in tests.items():
        ok, top = conjugate(tau(r), r) or conjugate(tau(r), inverse(r)), 0
        for m in range(2, 14):
            q, s, c = model(cyclic(r), m)
            top = max(top, q)
            ok &= (scalar(power(s, 3, q)) and scalar(power(c, 3, q)) and not scalar(s)
                   and order(read(r, s, c, q), q) == m == order(read(tau(r), s, c, q), q))
        check('O4 %s: the order exactly m at every m from 2 to 13, the letters apart (primes to %d)' % (name, top), ok)

    root = [('c', 2), ('t', 2), ('c', 2), ('t', 1)]
    check('O5 (xyz)^2 is conjugate to (c^-1 t^-1 c^-1 t)^3, whose root has trace 1 + u - u^2',
          conjugate(even('xyzxyz'), root * 3) and trace(root) == (1, 1, -1))

    check('O6 a common start of two of the cyclic strings has at most three syllables, m = 3 to 14; [t, c t c^-1] has '
          'eight',
          all(max(piece(r, s) for r in R for s in R if r != s) == 3 for R in map(closures, range(3, 15)))
          and len(cyclic([('t', 1), ('c', 1), ('t', 1), ('c', 2), ('t', 2), ('c', 1), ('t', 2), ('c', 2)])) == 8)


main()
print('ALL', OK)
sys.exit(0 if OK else 1)
