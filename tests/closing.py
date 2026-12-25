"""The closings at the 27 words of three letters, in the group of counts and permutations (python3 -I closing.py;
standard library only).

The model: a letter c is (e_c, t_c, 1), with e_c the unit vector of c in Z3^3, t_c the transposition of the two other
letters, and 1 the count; the product is (n, s, k)(n', s', k') = (n + s.n', s s', k + k'), with s.n' the vector n'
with its places permuted by s. This is the group (Z3 * Z3 * Z3) x| S3 beside the count, its free product made
abelian, (Z3^3 x| S3) x Z. A word is read as the product of its letters, the tie as equality. The closing at k at a
word X of three letters is X^(2k) w ~ L^k w, L = x^6; the lap L is (0, 1, 6), so the closing ties the vector part of
X X, n + s.n, to 0. The quotient by the closings at the 27 words and k = 1, 2, 3 is the quotient of Z3^3 by the
span of these vectors and their images under S3 (the normal closure). Checks, exact:
  (C1) the span has 3 elements, so the vectors modulo it are 9;
  (C2) the six cube clauses p q^3 ~ q^3 r (p, q, r the three letters) hold, so with the group's carry, meet, nest and
       pulls the model holds the eleven lines; the closings hold at the 27 words and k = 1, 2, 3;
  (C3) xx and yy are apart, so the closings do not give the tie of squares; the three letters are apart;
  (C4) on the values of the words of odd count to nine, the cube map is one to one and each map u -> u a u is one to
       one: the two instances of the join, and so the join, hold on those words. Every word has an
       odd count; with a middle of even count, which no word has, the cancellation of palindromes fails here (y yy y
       and z yy z are equal, y and z apart).
A separation here is a fact of this model, never a step of the kernel. Exit 1 on a FAIL; the last line is
ALL True or ALL False."""
import itertools
import sys

LET = 'xyz'
IDX = {c: i for i, c in enumerate(LET)}


def transposition(q):
    o = [c for c in LET if c != q]
    return {q: q, o[0]: o[1], o[1]: o[0]}


TAU = {q: transposition(q) for q in LET}
ID = {c: c for c in LET}
PERMS = []
for img in itertools.permutations(LET):
    PERMS.append(dict(zip(LET, img)))


def comp(s, t):
    return {c: s[t[c]] for c in LET}


def act(s, v):
    out = [0, 0, 0]
    for c in LET:
        out[IDX[s[c]]] = (out[IDX[s[c]]] + v[IDX[c]]) % 3
    return out


def add(u, v):
    return [(a + b) % 3 for a, b in zip(u, v)]


def unit(c):
    v = [0, 0, 0]
    v[IDX[c]] = 1
    return v


def elem(word):
    n, s = [0, 0, 0], ID
    for c in word:
        n, s = add(n, act(s, unit(c))), comp(s, TAU[c])
    return n, s


# the closings: X X has vector n + s.n; the lap has vector 0
RELS = []
for w in itertools.product(LET, repeat=3):
    n, s = elem(w)
    r = add(n, act(s, n))
    for k in (1, 2, 3):
        RELS += [act(p, [(k * a) % 3 for a in r]) for p in PERMS]
SPAN = {(0, 0, 0)}
for v in RELS:
    SPAN |= {tuple((a + m * b) % 3 for a, b in zip(x, v)) for x in SPAN for m in range(3)}
SPAN = frozenset(SPAN)


def coset(n):
    return frozenset(tuple((a + b) % 3 for a, b in zip(n, m)) for m in SPAN)


def key(word):
    n, s = elem(word)
    return (coset(n), tuple(s[c] for c in LET), len(word))


def main():
    ok = True

    def check(name, cond):
        nonlocal ok
        print(name, cond)
        ok = ok and cond
    check('C1 the span has 3 elements:', len(SPAN) == 3)
    check('C2 the six cube clauses hold:',
          all(key(p + q * 3 + 'x') == key(q * 3 + r + 'x') for p, q, r in itertools.permutations(LET)))
    lap = 'x' * 6
    check('C2 the closings hold at the 27 words, k = 1, 2, 3:',
          all(key(''.join(w) * (2 * k) + 'y') == key(lap * k + 'y')
              for w in itertools.product(LET, repeat=3) for k in (1, 2, 3)))
    check('C3 xx and yy apart:', key('xx' + 'z') != key('yy' + 'z'))
    check('C3 the three letters apart:', len({key(c) for c in LET}) == 3)
    vals = {}
    per = []
    for n in (1, 3, 5, 7, 9):
        here = set()
        for w in itertools.product(LET, repeat=n):
            here.add(key(w))
            vals.setdefault(key(w), ''.join(w))
        per.append(len(here))
    reps = list(vals.values())
    check('C4 values of the words at the counts 1, 3, 5, 7, 9: 3, 9, 9, 9, 9:', per == [3, 9, 9, 9, 9])
    cubes = {}
    bad = 0
    for u in reps:
        c = key(u * 3)
        if c in cubes and cubes[c] != key(u):
            bad += 1
        cubes.setdefault(c, key(u))
    check('C4 cube roots unique, failures 0:', bad == 0)
    bad = 0
    for a in reps:
        seen = {}
        for u in reps:
            k = key(u + a + u)
            if k in seen and seen[k] != key(u):
                bad += 1
            seen.setdefault(k, key(u))
    check('C4 palindromes cancel, failures 0:', bad == 0)
    print('ALL', ok)
    return ok


if __name__ == '__main__':
    sys.exit(0 if main() else 1)
