"""The named models of the article and what each holds (python3 -I models.py;
standard library only).

A word is a letter or an act (u, c, w). A model is a set with a ternary operation and the images of the three letters,
a word read as its value, two words tied when their values are equal; or a relation on words, given as a test. A rule
holds in a model when it holds at every value (at every element of the carrier where the carrier is finite and small,
else at the words of the pool). A statement that holds in a model and is no theorem of the kernel is made in that named
model alone. The checks:
 Z9a  Z/9, the letters 0, 3, 6, the act u + 2c + w: the form, the nesting at the letters, the six clauses, both
      pull-backs, the reading backwards and the four copies hold at every element; the one-load statement
      [[x b c] d x] ~ [x [b c d] x] fails at b = d = 0, c = 1: 1 against 4;
 Z9b  Z/9, the letters 1, 4, 7, the act u + 2c + w: every part but the nesting at the letters holds, which fails at
      the letter 1;
 STR  plain strings, the act the concatenation of its three places: every part but the clauses holds on the pool; the
      clause y xxx ~ xxx z fails;
 PT   the letters and one more element, every act that element: every part but the pull-backs holds; the pull-back
      ties x to y;
 CNT  the relation |u| <= |v| of the counts: every part but the meet holds on the pool, the plain pull-backs among
      them; x <= xxx and x <= x, and not xxx <= x;
 CON  the strings equal in Q6, read in its faithful model (Z3 * Z3 * Z3, S3 and the count), with the letters x and
      y tied besides: refl, the meet, the nesting, the clauses and both pull-backs hold on the pool, and compatibility
      fails, x ~ y and not [x x x] ~ [y x x];
 LST  the relation of one last letter: the form, the nesting at the letters, the clauses in front and the pull-back in
      front hold on the pool; the pull-back behind fails at xyxxx xx ~ xxxxz xx;
 SL3  SL(3, F19), x = 2 P1 + 14 P2 + 17 P3 with P1, P2, P3 the projections on the orthogonal lines (1, 7, 7),
      (14, -1, -1), (0, 1, -1), y and z its images under the exchanges of the coordinates 1, 2 and then 2, 3: the six
      clauses and the shared lap, of order three; each letter symmetric, so reading backwards is the transpose and the
      mirror holds; the tie (xy)^4 x ~ x holds and its copy along a -> a^5 fails, the two images differing by the
      lap squared; the copies of yyyyy and xyxyxyx are tied and the two are not;
 S3   S3, the letters the transpositions x = (2 3), y = (1 3), z = (1 2), the act the product of its three places: the
      six clauses at every element, the nesting and both pull-backs (a group), the letters apart; [x x x] ~ x, a word
      of odd count a transposition, so every word tied to one letter, and a doubled letter a neutral, aa w ~ w; the
      nine pairs x^6, xxxyyy, yyyxxx; x^9, y^9, z^9; x^12, (xxxyyy)^2, (yyyxxx)^2 apart; xyxxx and xxxxz both z,
      so the Horn reading of the pull-back behind fails; at every numbering of the letters by Z/3 the act is the heap
      u - c + w, the alternating sum of the letters;
 S5   S5, x = (1 2 3)(4 5), y = (1 2 4)(3 5), z = (1 2 5)(3 4), the act the product of its three places: the six
      clauses, the nesting and both pull-backs (a group), each letter of order six, the letters apart, the cubes the
      transpositions (4 5), (3 5), (3 4), the group of order 120; [x x x] ~ [y z [y z y]], which S3 keeps apart, x
      against z, so the tie has no collapse form;
 S5b  S5 read further: the nine pairs apart; x^5 ~ yyzyy, apart in S3; xxx ~ yzyzy and x ~ xxxyxxz, whose images
      under a -> a^3 and a -> a^9 are apart, so a -> a^3 carries no premise; xyx and zyz, xyz and xxx, xyzyx and yxzxy apart; every
      string of three letters tied to one of five, no neutral string of two or four letters and 21 of six; the 240
      triples of S5 holding the six clauses with the letters apart give two relations on words, those of S3 and of S5;
 PGL7 PGL(2,7), x: t -> t/(2t + 3), y: t -> (t + 2)/3, z: t -> (t + 3)/(3t) on the projective line over F7: the six
      clauses, the letters apart, the group of order 336; xyx ~ zyz and its two relabellings, apart in S3 and S5;
 REV  S4 with x, y, z = 1230, 1302, 3201: one clause at each cube holds, the three reverses fail, x^6 and y^6 apart;
      S3 with x = (2 3), y = (1 2 3), z = (1 3 2): the clauses at one cube alone;
 S13  the permutations of 13 points, x = (0 3 12 11 2 4)(1 5 10)(6 7)(8 9), s2 = (1 8)(2 7)(3 4)(6 12)(10 11),
      y = t3 x t3 with t3 = x^3 s2 x^3, z = s2 x s2, a word the composite of its letters, the first applied first: the
      six clauses, each letter of order six, so the lap is the identity, and the letters apart; the tie
      (xxyxyz)^13 x ~ x^79, of one count, holds, its three twists hold, and its mirror and its copy along a -> a^5 fail;
      the copies of x (zyxyxx)^13 and x^79 are tied and the two are not (the copy at a premise);
 F17  dimension 8 over F17 from the 4 x 4 matrices P, S of order three: J = diag(1, -1), M the exchange of the two
      blocks, s = diag(S, S^-1), rho = ((A, B), (B, A)) with A = (P + P^-1)/2, B = (P - P^-1)/2, x = 8 J s,
      y = rho x rho^-1, z = rho^2 x rho^-2: the six clauses, the lap the scalar 4 of order four, the letters apart,
      the copy a -> a^5 the conjugation by M; with w = xxyxyz and K = (17^7 - 1)/8, w^K is the scalar 2, the tie
      w^(2K) x ~ x^7 holds, its copy holds, and read backwards it is -x^7, so the mirror fails;
 MIR  the words of at most five letters read backwards as an exchange of the letters: 39 palindromes, 13 kept by the
      frame's duality D_a at each letter a, and none read backwards as a turn of the three letters;
 S7   x = (2 3 4 5 6 7), y = (1 2 3 7 5 6), z = (1 5 6 4 2 3) on seven points, a word the composite of its letters, the
      last applied first: the six clauses and x^6 = 1 hold, the letters and the cubes are three apiece, the ties
      XX ~ YZ, YY ~ ZX, ZZ ~ XY at the merged frame (xxz, yyx, zzy) and at the mirror merge (xxy, zzx, yyz) hold and
      none at the frame of the cubes; the group is S7, of order
      5040.
 FRB  {0, 1}, the act the largest of its places, x = z = 1, y = 0: of the twelve lines of the centre and the load
      triplet, all but the read-back in front along xx hold at every element, and that one fails;
 FCL  S5, the first letter applied first: each of the three clauses in front of the load triplet, z xxx ~ xxx y,
      z yyy ~ yyy x, y zzz ~ zzz x, fails at a triple of permutations that holds the other two.
 TWL  the cube clauses and the letters: the six relabellings act simply transitively on the six clauses b aaa ~ aaa c; a set
      of clauses fixed by a rotation is a union of the two cyclic triples, one fixed by a transposition a union of its
      three pairs, one of each kind (the two clauses at one cube, two carrying one letter, two exchanging their
      letters); every four clauses hold a non-cyclic triple. In S5, the first letter applied first, three triples hold
      exactly a pair of each kind, x = (2 4 3 5), y = (1 4 3 2), z = (1 5 4 2 3) hold no clause, and
      x = (1 2 5 3 4), y = (1 3 4)(2 5), z = (1 5 2 3 4) hold the two clauses at y^3 with y^6 = 1 and x^6 not;
 CYC  the group of order 150 on fifteen points beside the length, the first letter applied first: it holds the cyclic
      triple z xxx ~ xxx y, x yyy ~ yyy z, y zzz ~ zzz x and fails the other three clauses; the values of the words
      of each odd length are those of length 9 from length 9 on, and at each odd length the cube and u -> u a u, at
      every value a, are one to one on them, so the join holds (the lengths add);
 APX  the 27 words [u c w] of three letters: at each letter a, [a a a] is the one the twist at a keeps letter by
      letter, and the one kept by all four maps at the load (no change, the twist, the reading backwards with the
      twist, the reading backwards).
 NST  a word read as its count, odd, and a transposition of S3, the act adding the counts and composing; x, y, z at
      count three, a, b, c the words of count one with their loads. With the act moved to c at (a, b, X) the nesting
      from the left at X fails, at (X, a, b) the nesting from the right, and every other of the twelve lines holds.
      A move needs two places of count one and a frame letter, and in no line but the one broken do
      its acts meet them, so the check to count seven is the whole check.
 ELV  the eleven rules of the law, each failing alone: the nestings in the models of NST, which also hold the lap rule
      and the pull-back behind; the clause z xxx in S3 with x = z the identity and y a transposition, and x yyy with x
      the identity and y = z a transposition, the lap shared in both (in a group the other eight rules hold).
 TWN  the twin in S5, three distinct letters: 8160 models, each with x^6 = y^6 = z^6; read at the words of at most five
      letters, each twist fails to keep a premise in 7280, some twist in 7920, and a -> a^5 in 5280.
"""
import itertools
import sys

LET = ('x', 'y', 'z')
OTHER = {'x': ('y', 'z'), 'y': ('z', 'x'), 'z': ('x', 'y')}


def tau(a, b):
    return [c for c in LET if c not in (a, b)][0]


def trees(n):
    """The words of n letters, n odd."""
    if n == 1:
        return list(LET)
    out = []
    for i in range(1, n - 1, 2):
        for j in range(1, n - i, 2):
            k = n - i - j
            if k < 1 or k % 2 == 0:
                continue
            for u in trees(i):
                for c in trees(j):
                    for w in trees(k):
                        out.append((u, c, w))
    return out


POOL = trees(1) + trees(3) + trees(5)
SMALL = trees(1) + trees(3)


def leaves(t):
    return t if isinstance(t, str) else leaves(t[0]) + leaves(t[1]) + leaves(t[2])


def rev(t):
    return t if isinstance(t, str) else (rev(t[2]), rev(t[1]), rev(t[0]))


def relabel(t, m):
    return m[t] if isinstance(t, str) else tuple(relabel(s, m) for s in t)


def fifth(t):
    return (t, t, (t, t, t)) if isinstance(t, str) else tuple(fifth(s) for s in t)


results = []


def check(tag, ok, text):
    results.append(bool(ok))
    print('%-5s %s  %s' % (tag, 'holds' if ok else 'FAILS', text))


# ---------------------------------------------------------------- affine models on Z/9
def affine(letters, k, q=9):
    img = dict(zip(LET, letters))
    act = lambda u, c, w: (u + k * c + w) % q
    els = range(q)
    let = list(letters)
    nest = all(act(act(a, b, c), d, e) == act(a, act(b, c, d), e) == act(a, b, act(c, d, e))
               for c in let for a in els for b in els for d in els for e in els)
    clause = all(act(img[b], img[a], act(img[a], img[a], w)) == act(img[a], img[a], act(img[a], img[tau(a, b)], w))
                 for a in LET for b in OTHER[a] for w in els)
    pb = all((act(c, c, u) == act(c, c, v)) == (u == v) and (act(u, c, c) == act(v, c, c)) == (u == v)
             for c in let for u in els for v in els)
    mirror = all(act(u, c, w) == act(w, c, u) for u in els for c in els for w in els)
    return img, act, nest, clause, pb, mirror


def ev_alg(t, img, act):
    return img[t] if isinstance(t, str) else act(ev_alg(t[0], img, act), ev_alg(t[1], img, act), ev_alg(t[2], img, act))


img, act, nest, clause, pb, mirror = affine((0, 3, 6), 2)
# the copies: the twists as the affine maps -t, -t + 6, -t + 3, and a -> a^5 as the identity
maps = {'tx': lambda t: (-t) % 9, 'ty': lambda t: (-t + 6) % 9, 'tz': lambda t: (-t + 3) % 9, 'f5': lambda t: t}
images = {'tx': {'x': 'x', 'y': 'z', 'z': 'y'}, 'ty': {'y': 'y', 'x': 'z', 'z': 'x'}, 'tz': {'z': 'z', 'x': 'y', 'y': 'x'}}
copies = all(all(f(act(u, c, w)) == act(f(u), f(c), f(w)) for u in range(9) for c in range(9) for w in range(9))
             for f in maps.values())
copies &= all(maps[m](img[a]) == img[images[m][a]] for m in images for a in LET)
copies &= all(ev_alg(fifth(a), img, act) == img[a] for a in LET)
oneload = act(act(0, 0, 1), 0, 0), act(0, act(0, 1, 0), 0)
check('Z9a', nest and clause and pb and mirror and copies and oneload == (1, 4),
      'Z/9, letters 0, 3, 6, act u + 2c + w: nesting %s, clauses %s, pull-backs %s, mirror %s, copies %s; the one-load '
      'statement at c = 1: %d against %d' % (nest, clause, pb, mirror, copies, oneload[0], oneload[1]))

img, act, nest, clause, pb, mirror = affine((1, 4, 7), 2)
fails_at_1 = act(act(0, 0, 1), 0, 0) != act(0, act(0, 1, 0), 0)
check('Z9b', (not nest) and fails_at_1 and clause and pb and mirror,
      'Z/9, letters 1, 4, 7, act u + 2c + w: the nesting at the letters fails at 1 (%s); clauses %s, pull-backs %s, '
      'mirror %s' % (fails_at_1, clause, pb, mirror))


# ---------------------------------------------------------------- relations on words, read on the pool
def parts(tied, pool=POOL, small=SMALL):
    """Which parts of the law a relation on words holds, on the pool."""
    refl = all(tied(u, u) for u in pool)
    meet = all(tied(a, c) for s in small for a in small for c in small if tied(s, a) and tied(s, c))
    cong = all(tied((u, c, v), (u2, c2, v2)) for u, u2 in itertools.product(SMALL[:6], repeat=2) if tied(u, u2)
               for c, c2 in itertools.product(LET, repeat=2) if tied(c, c2)
               for v, v2 in itertools.product(LET, repeat=2) if tied(v, v2))
    nest = all(tied(((a, b, c), d, e), (a, (b, c, d), e)) and tied((a, (b, c, d), e), (a, b, (c, d, e)))
               for c in LET for a in SMALL[:6] for b in LET for d in LET for e in SMALL[:6])
    clause = all(tied((b, a, (a, a, w)), (a, a, (a, tau(a, b), w))) for a in LET for b in OTHER[a] for w in pool)
    pbf = all(tied(u, v) for c in LET for u in small for v in small if tied((c, c, u), (c, c, v)))
    pbb = all(tied(u, v) for c in LET for u in small for v in small if tied((u, c, c), (v, c, c)))
    mir = all(tied(rev(u), rev(v)) for u in small for v in small if tied(u, v))
    tw = all(tied(relabel(u, m), relabel(v, m)) for m in images.values() for u in small for v in small if tied(u, v))
    f5 = all(tied(fifth(u), fifth(v)) for u in small for v in small if tied(u, v))
    return dict(refl=refl, meet=meet, cong=cong, nest=nest, clause=clause, pbf=pbf, pbb=pbb, mirror=mir, twists=tw,
                f5=f5)


string = lambda t: ''.join(leaves(t))
p = parts(lambda u, v: string(u) == string(v))
check('STR', all(v for k, v in p.items() if k != 'clause') and not p['clause'],
      'plain strings: every part but the clauses holds (%s); the clause y xxx ~ xxx z fails' %
      sorted(k for k, v in p.items() if v))

PT = '*'
pt_val = lambda t: t if isinstance(t, str) else PT
p = parts(lambda u, v: pt_val(u) == pt_val(v))
check('PT', all(v for k, v in p.items() if k not in ('pbf', 'pbb')) and not p['pbf'] and not p['pbb'],
      'every act one value: every part but the pull-backs holds; [x x x] ~ [x x y] gives x ~ y')

count = lambda t: len(leaves(t))
p = parts(lambda u, v: count(u) <= count(v))
check('CNT', all(v for k, v in p.items() if k != 'meet') and not p['meet'],
      'the relation |u| <= |v|: every part but the meet holds; x <= xxx, x <= x, and not xxx <= x')

# Q6 in its faithful model: a letter a goes to (s_a^-1, tau_a, 1) in ((Z3 * Z3 * Z3) x| S3) x Z
def q6_val(w):
    g, perm, m = [], {a: a for a in LET}, 0
    for a in w:
        b, e = perm[a], 2                       # the factor sigma(s_a^-1), sigma the permutation up to here
        if g and g[-1][0] == b:
            k = (g[-1][1] + e) % 3
            g.pop()
            if k:
                g.append((b, k))
        else:
            g.append((b, e))
        t = {a: a, OTHER[a][0]: OTHER[a][1], OTHER[a][1]: OTHER[a][0]}
        perm = {c: perm[t[c]] for c in LET}
        m += 1
    return tuple(g), tuple(perm[c] for c in LET), m


def con_tied(u, v):
    su, sv = string(u), string(v)
    return q6_val(su) == q6_val(sv) or {su, sv} == {'x', 'y'}


p = parts(con_tied)
check('CON', all(p[k] for k in ('refl', 'meet', 'nest', 'clause', 'pbf', 'pbb')) and not p['cong']
      and q6_val('yxxx') == q6_val('xxxz') and q6_val('xxx') != q6_val('yxx'),
      'Q6 with x and y tied besides: refl, meet, nesting, clauses, pull-backs %s; compatibility fails %s'
      % (sorted(k for k in ('refl', 'meet', 'nest', 'clause', 'pbf', 'pbb') if p[k]), not p['cong']))

last = lambda t: leaves(t)[-1]
p = parts(lambda u, v: last(u) == last(v))
u0, v0 = (('x', 'y', 'x'), 'x', 'x'), (('x', 'x', 'x'), 'x', 'z')
premise = last(((u0, 'x', 'x'))) == last((v0, 'x', 'x'))
check('LST', p['refl'] and p['meet'] and p['cong'] and p['nest'] and p['clause'] and p['pbf'] and not p['pbb'] and premise
      and last(u0) != last(v0),
      'one last letter: the form, the nesting, the clauses in front and the pull-back in front hold; behind, '
      'xyxxx xx ~ xxxxz xx and xyxxx, xxxxz end in x and z')


# ---------------------------------------------------------------- matrices
def mm(A, B, q):
    n = len(A)
    return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(n)) % q for j in range(n)) for i in range(n))


def ident(n):
    return tuple(tuple(int(i == j) for j in range(n)) for i in range(n))


def scal(c, A, q):
    return tuple(tuple(c * a % q for a in r) for r in A)


def add(A, B, q):
    return tuple(tuple((a + b) % q for a, b in zip(r, s)) for r, s in zip(A, B))


def powm(A, e, q):
    R = ident(len(A))
    while e:
        if e & 1:
            R = mm(R, A, q)
        A = mm(A, A, q)
        e >>= 1
    return R


def word_val(w, img, q, n):
    R = ident(n)
    for ch in w:
        R = mm(R, img[ch], q)
    return R


def transpose(A):
    return tuple(tuple(A[j][i] for j in range(len(A))) for i in range(len(A)))


# SL(3, F19)
q = 19
inv = lambda a: pow(a % q, q - 2, q)


def proj(v):
    n = sum(a * a for a in v) % q
    return tuple(tuple(v[i] * v[j] * inv(n) % q for j in range(3)) for i in range(3))


P1, P2, P3 = proj((1, 7, 7)), proj((14, -1 % q, -1 % q)), proj((0, 1, -1 % q))
X = add(add(scal(2, P1, q), scal(14, P2, q), q), scal(17, P3, q), q)
Pxy = ((0, 1, 0), (1, 0, 0), (0, 0, 1))
Pyz = ((1, 0, 0), (0, 0, 1), (0, 1, 0))
Y = mm(mm(Pxy, X, q), Pxy, q)
Z = mm(mm(Pyz, Y, q), Pyz, q)
IMG3 = {'x': X, 'y': Y, 'z': Z}
v3 = lambda w: word_val(w, IMG3, q, 3)
cl3 = all(v3(b + a * 3) == v3(a * 3 + tau(a, b)) for a in LET for b in OTHER[a])
lap3 = v3('x' * 6)
lapok = lap3 == v3('y' * 6) == v3('z' * 6) and lap3 == scal(lap3[0][0], ident(3), q) and powm(lap3, 3, q) == ident(3) \
    and lap3 != ident(3)
sym = all(transpose(A) == A for A in (X, Y, Z)) and len({X, Y, Z}) == 3
mir3 = all(v3(w[::-1]) == transpose(v3(w)) for n in range(1, 6) for w in map(''.join, itertools.product(LET, repeat=n)))
u3, w3 = 'xyxyxyxyx', 'x'
f5s = lambda s: ''.join(ch * 5 for ch in s)
tie3 = v3(u3) == v3(w3)
copy_fails = v3(f5s(u3)) != v3(f5s(w3)) and v3(f5s(u3)) == mm(v3(f5s(w3)), mm(lap3, lap3, q), q)
pull3 = v3(f5s('yyyyy')) == v3(f5s('xyxyxyx')) and v3('yyyyy') != v3('xyxyxyx')
check('SL3', cl3 and lapok and sym and mir3 and tie3 and copy_fails and pull3,
      'SL(3, F19): clauses %s, the lap shared of order three %s, the letters symmetric and apart %s, reading backwards '
      'the transpose %s; (xy)^4 x ~ x %s, and its copies differ by the lap squared %s; the copies of yyyyy and '
      'xyxyxyx tied and the two apart %s' % (cl3, lapok, sym, mir3, tie3, copy_fails, pull3))

# S3: the letters the three transpositions, the act the product of its three places
def p3(p, r):
    return tuple(r[i] for i in p)


E3 = (0, 1, 2)
IMGS3 = {'x': (0, 2, 1), 'y': (2, 1, 0), 'z': (1, 0, 2)}
ELS3 = list(itertools.permutations(range(3)))


def vs3(w, start=E3):
    p = start
    for a in w:
        p = p3(p, IMGS3[a])
    return p


cls3 = all(vs3(b + a * 3, g) == vs3(a * 3 + tau(a, b), g) for a in LET for b in OTHER[a] for g in ELS3)
grp3 = all(p3(p3(f, g), h) == p3(f, p3(g, h)) for f in ELS3 for g in ELS3 for h in ELS3) \
    and all(len({p3(f, g) for g in ELS3}) == 6 and len({p3(g, f) for g in ELS3}) == 6 for f in ELS3)
apart_s3 = len(set(IMGS3.values())) == 3
cube_s3 = all(vs3(a * 3) == vs3(a) for a in LET)
TRANS3 = set(IMGS3.values())
odd_s3 = all(vs3(''.join(w)) in TRANS3 for n in (1, 3, 5) for w in itertools.product(LET, repeat=n))
neut_s3 = all(vs3(a * 2, g) == g for a in LET for g in ELS3)
T3w, T3m = 'xxxyyy', 'yyyxxx'
PAIRS9 = [('x' * 6, T3w), ('x' * 6, T3m), (T3w, T3m), ('x' * 9, 'y' * 9), ('x' * 9, 'z' * 9), ('y' * 9, 'z' * 9),
          ('x' * 12, T3w * 2), ('x' * 12, T3m * 2), (T3w * 2, T3m * 2)]
pairs_s3 = all(vs3(u) != vs3(v) for u, v in PAIRS9)
last_s3 = vs3('xyxxx') == vs3('xxxxz') == vs3('z')
heap_s3 = all(vs3(u + c + w) == IMGS3[{num[k]: k for k in LET}[(num[u] - num[c] + num[w]) % 3]]
              for num in (dict(zip(LET, n)) for n in itertools.permutations(range(3)))
              for u in LET for c in LET for w in LET)
check('S3', cls3 and grp3 and apart_s3 and cube_s3 and odd_s3 and neut_s3 and pairs_s3 and last_s3 and heap_s3,
      'S3 with the transpositions: the six clauses at every element %s, the nesting and both pull-backs %s, the letters '
      'apart %s; [x x x] ~ x %s, every word of 1, 3, 5 letters a transposition %s, aa w ~ w %s; the nine pairs apart %s; '
      'xyxxx and xxxxz both z %s; the act u - c + w at every numbering by Z/3 %s'
      % (cls3, grp3, apart_s3, cube_s3, odd_s3, neut_s3, pairs_s3, last_s3, heap_s3))

# S5: the letters (1 2 3)(4 5), (1 2 4)(3 5), (1 2 5)(3 4), the act the product of its three places
def perm5(cycles):
    p = list(range(6))
    for c in cycles:
        for i, a in enumerate(c):
            p[a] = c[(i + 1) % len(c)]
    return tuple(p)


E5 = tuple(range(6))
IMG5 = {'x': perm5([(1, 2, 3), (4, 5)]), 'y': perm5([(1, 2, 4), (3, 5)]), 'z': perm5([(1, 2, 5), (3, 4)])}


def pthen3(p, r):
    return tuple(r[i] for i in p)


def v5(w):
    p = E5
    for a in w:
        p = pthen3(p, IMG5[a])
    return p


cl5 = all(v5(b + a * 3) == v5(a * 3 + tau(a, b)) for a in LET for b in OTHER[a])
lap5 = all(v5(a * 6) == E5 and all(v5(a * k) != E5 for k in range(1, 6)) for a in LET)
apart5 = len(set(IMG5.values())) == 3
cubes5 = [v5(a * 3) for a in LET] == [perm5([(4, 5)]), perm5([(3, 5)]), perm5([(3, 4)])]
grp5, todo5 = {E5}, [E5]
while todo5:
    g = todo5.pop()
    for a in LET:
        h = pthen3(g, IMG5[a])
        if h not in grp5:
            grp5.add(h)
            todo5.append(h)
tie5 = v5('xxx') == v5('yzyzy') and vs3('xxx') == IMGS3['x'] and vs3('yzyzy') == IMGS3['z']
check('S5', cl5 and lap5 and apart5 and cubes5 and len(grp5) == 120 and tie5,
      'S5 with x = (1 2 3)(4 5), y = (1 2 4)(3 5), z = (1 2 5)(3 4): the six clauses %s, each letter of order six %s, the '
      'letters apart %s, the cubes (4 5), (3 5), (3 4) %s, the group of order %d; [x x x] ~ [y z [y z y]] there, x '
      'against z in S3 %s' % (cl5, lap5, apart5, cubes5, len(grp5), tie5))

# S5 read further: the separations, the closings across two counts, the scale map s_3, and the models of S5
pairs5 = all(v5(u) != v5(v) for u, v in PAIRS9)
fifth5 = v5('xxxxx') == v5('yyzyy') and vs3('xxxxx') != vs3('yyzyy')
cubed = lambda w: ''.join(a * 3 for a in w)   # noqa: E731
s3fold5 = all(v5(u) == v5(v) and v5(cubed(u)) != v5(cubed(v)) and v5(cubed(cubed(u))) != v5(cubed(cubed(v)))
              for u, v in (('xxx', 'yzyzy'), ('x', 'xxxyxxz')))
apart_more5 = all(v5(u) != v5(v) for u, v in (('xyx', 'zyz'), ('xyz', 'xxx'), ('xyzyx', 'yxzxy')))
strs = {n: [''.join(w) for w in itertools.product(LET, repeat=n)] for n in (2, 3, 4, 5, 6)}
val5 = {n: {v5(w) for w in strs[n]} for n in (5,)}
close5 = all(v5(w) in val5[5] for w in strs[3])
neut5 = [sum(v5(w) == E5 for w in strs[n]) for n in (2, 4, 6)]
mul5 = pthen3


def inv5(p):
    r = [0] * len(p)
    for i, a in enumerate(p):
        r[a] = i
    return tuple(r)


def canon(gens, e):
    idx, order, table, i = {e: 0}, [e], [], 0
    while i < len(order):
        row = []
        for g in gens:
            h = mul5(order[i], g)
            if h not in idx:
                idx[h] = len(order)
                order.append(h)
            row.append(idx[h])
        table.append(tuple(row))
        i += 1
    return tuple(table)


P5 = [(0,) + tuple(1 + i for i in p) for p in itertools.permutations(range(5))]


def val_at(img, w, e):
    p = e
    for a in w:
        p = mul5(p, img[a])
    return p


CLAUSES6 = [(b + a * 3, a * 3 + tau(a, b)) for a in LET for b in OTHER[a]]
trip5 = []
for px in P5:
    c3 = inv5(mul5(mul5(px, px), px))
    for py in P5:
        pz = mul5(mul5(c3, py), inv5(c3))     # y xxx = xxx z, the first applied first
        img = {'x': px, 'y': py, 'z': pz}
        if len({px, py, pz}) == 3 and all(val_at(img, u, E5) == val_at(img, v, E5) for u, v in CLAUSES6):
            trip5.append((px, py, pz))
cls5 = {}
for t in trip5:
    cls5.setdefault(canon(t, E5), []).append(t)
sizes5 = sorted(len(c) for c in cls5)
check('S5b', pairs5 and fifth5 and s3fold5 and apart_more5 and close5 and neut5 == [0, 0, 21]
      and len(trip5) == 240 and sizes5 == [6, 120],
      'S5 read further: the nine pairs apart %s; x^5 ~ yyzyy, apart in S3 %s; xxx ~ yzyzy and x ~ xxxyxxz with their '
      'images under a -> a^3 and a -> a^9 apart %s; xyx and zyz, xyz and xxx, xyzyx and yxzxy apart %s; every string of three '
      'letters tied to one of five %s; neutral strings of 2, 4, 6 letters %s; the triples of S5 that hold the six '
      'clauses with the letters apart: %d, giving the relations on words of the groups of orders %s'
      % (pairs5, fifth5, s3fold5, apart_more5, close5, neut5, len(trip5), sizes5))

# PGL(2,7) on the projective line over F7, the point 7 at infinity; a word the composite of its letters, the first
# applied first
INF7 = 7


def mob7(a, b, c, d):
    def f(t):
        if t == INF7:
            return INF7 if c == 0 else a * pow(c, -1, 7) % 7
        den = (c * t + d) % 7
        return INF7 if den == 0 else (a * t + b) * pow(den, -1, 7) % 7
    return tuple(f(t) for t in range(8))


IMG7 = {'x': mob7(1, 0, 2, 3), 'y': mob7(1, 2, 0, 3), 'z': mob7(1, 3, 3, 0)}
E8 = tuple(range(8))


def v7(w):
    p = E8
    for a in w:
        p = pthen3(p, IMG7[a])
    return p


cl7 = all(v7(b + a * 3) == v7(a * 3 + tau(a, b)) for a in LET for b in OTHER[a])
apart7 = len(set(IMG7.values())) == 3 and all(v7(a * 6) == E8 for a in LET)
grp7, todo7 = {E8}, [E8]
while todo7:
    g = todo7.pop()
    for a in LET:
        h = pthen3(g, IMG7[a])
        if h not in grp7:
            grp7.add(h)
            todo7.append(h)
ties7 = all(v7(u) == v7(v) for u, v in (('xyx', 'zyz'), ('yzy', 'xzx'), ('zxz', 'yxy')))
kept7 = vs3('xyx') != vs3('zyz') and v5('xyx') != v5('zyz')
check('PGL7', cl7 and apart7 and len(grp7) == 336 and ties7 and kept7,
      'PGL(2,7) with x: t -> t/(2t + 3), y: t -> (t + 2)/3, z: t -> (t + 3)/(3t): the six clauses %s, the letters apart '
      'and of order six %s, the group of order %d; xyx ~ zyz, yzy ~ xzx, zxz ~ yxy %s, apart in S3 and S5 %s'
      % (cl7, apart7, len(grp7), ties7, kept7))

# S4: three clauses, one at each cube, and not their reverses; S3: the clauses at one cube alone
IMG4 = {'x': (1, 2, 3, 0), 'y': (1, 3, 0, 2), 'z': (3, 2, 0, 1)}


def v4(w):
    p = (0, 1, 2, 3)
    for a in w:
        p = pthen3(p, IMG4[a])
    return p


THREE = [('zxxx', 'xxxy'), ('xyyy', 'yyyz'), ('yzzz', 'zzzx')]
three4 = all(v4(u) == v4(v) for u, v in THREE)
rev4 = not any(v4(u[::-1]) == v4(v[::-1]) for u, v in THREE)
lap4 = v4('x' * 6) != v4('y' * 6) and len(set(IMG4.values())) == 3
IMGC = {'x': (0, 2, 1), 'y': (1, 2, 0), 'z': (2, 0, 1)}


def vc(w):
    p = E3
    for a in w:
        p = p3(p, IMGC[a])
    return p


onecube = all(vc(b + 'xxx') == vc('xxx' + tau('x', b)) for b in OTHER['x']) and not any(
    vc(b + a * 3) == vc(a * 3 + tau(a, b)) for a in 'yz' for b in OTHER[a])
check('REV', three4 and rev4 and lap4 and onecube,
      'S4 with x, y, z = 1230, 1302, 3201 (the images of 0, 1, 2, 3), the first letter applied first: z xxx ~ xxx y, '
      'x yyy ~ yyy z, y zzz ~ zzz x hold %s, their three reverses fail %s, x^6 and y^6 apart %s; S3 with x = (2 3), '
      'y = (1 2 3), z = (1 3 2): the clauses at the cube of x hold and those at the cubes of y and z fail %s'
      % (three4, rev4, lap4, onecube))

# the permutations of 13 points
def perm13(cycles):
    p = list(range(13))
    for c in cycles:
        for i, a in enumerate(c):
            p[a] = c[(i + 1) % len(c)]
    return tuple(p)


def pthen(p, r):
    return tuple(r[i] for i in p)


X13 = perm13([(0, 3, 12, 11, 2, 4), (1, 5, 10), (6, 7), (8, 9)])
S2_13 = perm13([(1, 8), (2, 7), (3, 4), (6, 12), (10, 11)])
X13C = pthen(pthen(X13, X13), X13)
T3_13 = pthen(pthen(X13C, S2_13), X13C)
IMG13 = {'x': X13, 'y': pthen(pthen(T3_13, X13), T3_13), 'z': pthen(pthen(S2_13, X13), S2_13)}
E13 = tuple(range(13))


def v13(w):
    p = E13
    for a in w:
        p = pthen(p, IMG13[a])
    return p


cl13 = all(v13(b + a * 3) == v13(a * 3 + tau(a, b)) for a in LET for b in OTHER[a])
lap13 = all(v13(a * 6) == E13 and all(v13(a * k) != E13 for k in range(1, 6)) for a in LET)
apart13 = len(set(IMG13.values())) == 3
w13, r13 = 'xxyxyz' * 13 + 'x', 'x' * 79
tie13 = len(w13) == len(r13) and v13(w13) == v13(r13)
mir13 = v13(w13[::-1]) == v13(r13[::-1])
copy13 = v13(''.join(a * 5 for a in w13)) == v13(''.join(a * 5 for a in r13))
TW13 = [{'x': 'x', 'y': 'z', 'z': 'y'}, {'y': 'y', 'x': 'z', 'z': 'x'}, {'z': 'z', 'x': 'y', 'y': 'x'}]
tw13 = all(v13(''.join(m[a] for a in w13)) == v13(''.join(m[a] for a in r13)) for m in TW13)
u13 = w13[::-1]
pull13 = v13(''.join(a * 5 for a in u13)) == v13(''.join(a * 5 for a in r13)) and v13(u13) != v13(r13)
check('S13', cl13 and lap13 and apart13 and tie13 and tw13 and not mir13 and not copy13 and pull13,
      'permutations of 13 points: the six clauses %s, each letter of order six %s, the letters apart %s; '
      '(xxyxyz)^13 x ~ x^79 holds %s, its twists hold %s, its mirror holds %s, its copy along a -> a^5 holds %s; the '
      'copies of x (zyxyxx)^13 and x^79 tied and the two apart %s' % (cl13, lap13, apart13, tie13, tw13, mir13, copy13,
                                                                     pull13))

# dimension 8 over F17
q = 17
P4 = ((12, 6, 10, 8), (0, 10, 7, 11), (4, 5, 7, 0), (10, 5, 12, 6))
S4 = ((0, 3, 5, 9), (16, 16, 3, 4), (12, 5, 5, 1), (0, 13, 12, 14))


def block(A, B, C, D):
    return tuple(tuple(A[i]) + tuple(B[i]) for i in range(4)) + tuple(tuple(C[i]) + tuple(D[i]) for i in range(4))


I4, I8 = ident(4), ident(8)
O4 = tuple((0,) * 4 for _ in range(4))
P4i, S4i = mm(P4, P4, q), mm(S4, S4, q)
order3 = mm(P4, P4i, q) == I4 and mm(S4, S4i, q) == I4 and P4 != I4 and S4 != I4
half = pow(2, q - 2, q)
A4, B4 = scal(half, add(P4, P4i, q), q), scal(half, add(P4, scal(q - 1, P4i, q), q), q)
RHO = block(A4, B4, B4, A4)
J8 = block(I4, O4, O4, scal(q - 1, I4, q))
M8 = block(O4, I4, I4, O4)
S8 = block(S4, O4, O4, S4i)
RHO2 = mm(RHO, RHO, q)
X8 = scal(8, mm(J8, S8, q), q)
Y8 = mm(mm(RHO, X8, q), RHO2, q)
Z8 = mm(mm(RHO2, X8, q), RHO, q)
IMG8 = {'x': X8, 'y': Y8, 'z': Z8}
v8 = lambda w: word_val(w, IMG8, q, 8)
cl8 = all(v8(b + a * 3) == v8(a * 3 + tau(a, b)) for a in LET for b in OTHER[a])
lap8 = v8('x' * 6) == v8('y' * 6) == v8('z' * 6) == scal(4, I8, q) and [pow(4, e, q) for e in (1, 2, 4)] == [4, 16, 1]
apart8 = len({X8, Y8, Z8}) == 3
copy8 = mm(M8, M8, q) == I8 and all(mm(mm(M8, IMG8[a], q), M8, q) == v8(a * 5) for a in LET)
W, K = 'xxyxyz', (17 ** 7 - 1) // 8
wK = powm(v8(W), K, q)
tie8 = mm(powm(v8(W), 2 * K, q), X8, q) == v8('x' * 7)
copied8 = mm(powm(v8(f5s(W)), 2 * K, q), v8('x' * 5), q) == v8('x' * 35)
back8 = mm(X8, powm(v8(W[::-1]), 2 * K, q), q)
mirror_fails8 = back8 == scal(q - 1, v8('x' * 7), q) and back8 != v8('x' * 7)
diff = (12 * K + 1 - 7) % 4
check('F17', order3 and cl8 and lap8 and apart8 and copy8 and wK == scal(2, I8, q) and tie8 and copied8 and mirror_fails8
      and diff == 2,
      'dimension 8 over F17: clauses %s, the lap the scalar 4 of order four %s, letters apart %s, the copy the '
      'conjugation by M %s; w^K = 2 %s; w^(2K) x ~ x^7 %s, its copy %s, read backwards -x^7 %s; counts differ by %d '
      'modulo 4' % (cl8, lap8, apart8, copy8, wK == scal(2, I8, q), tie8, copied8, mirror_fails8, diff))

# ---------------------------------------------------------------- a frame of seven places
def pcomp(p, q):
    return tuple(p[i] for i in q)            # p after q: the last letter of a word acts first


def pval(img, s):
    p = tuple(range(7))
    for a in s:
        p = pcomp(p, img[a])
    return p


def cyc(*cycles):
    p = list(range(7))
    for c in cycles:
        for i, a in enumerate(c):
            p[a - 1] = c[(i + 1) % len(c)] - 1
    return tuple(p)


S7IMG = {'x': cyc((2, 3, 4, 5, 6, 7)), 'y': cyc((1, 2, 3, 7, 5, 6)), 'z': cyc((1, 5, 6, 4, 2, 3))}
CLAUSES = [(b + a * 3, a * 3 + tau(a, b)) for a in LET for b in LET if b != a]
s7_clauses = all(pval(S7IMG, u) == pval(S7IMG, v) for u, v in CLAUSES)
s7_lap = all(pval(S7IMG, a * 6) == tuple(range(7)) for a in LET)
s7_apart = len({pval(S7IMG, a) for a in LET}) == 3 and len({pval(S7IMG, a * 3) for a in LET}) == 3
MRG = {'x': 'xxz', 'y': 'yyx', 'z': 'zzy'}
MIRM = {'x': 'xxy', 'y': 'zzx', 'z': 'yyz'}
mties = [(F[a] * 2, F[b] + F[c]) for F in (MRG, MIRM) for a, b, c in (('x', 'y', 'z'), ('y', 'z', 'x'), ('z', 'x', 'y'))]
s7_tie = all(pval(S7IMG, u) == pval(S7IMG, v) for u, v in mties)
cube_of = lambda s: ''.join(a * 3 for a in s)   # noqa: E731
s7_cubes = not any(pval(S7IMG, cube_of(u)) == pval(S7IMG, cube_of(v)) for u, v in mties)
grp, todo = {tuple(range(7))}, [tuple(range(7))]
while todo:
    g = todo.pop()
    for a in LET:
        h = pcomp(g, S7IMG[a])
        if h not in grp:
            grp.add(h)
            todo.append(h)
check('S7', s7_clauses and s7_lap and s7_apart and s7_tie and s7_cubes and len(grp) == 5040,
      'x = (2 3 4 5 6 7), y = (1 2 3 7 5 6), z = (1 5 6 4 2 3) on seven points: the six clauses %s, x^6 = y^6 = z^6 = 1 '
      '%s, letters and cubes three apiece %s; the ties XX ~ YZ, YY ~ ZX, ZZ ~ XY at the two merged frames hold %s, and at '
      'the frame of the cubes none holds %s; the group has %d elements' % (s7_clauses, s7_lap, s7_apart, s7_tie,
                                                                          s7_cubes, len(grp)))


# ---------------------------------------------------------------- the words read backwards as an exchange of letters
TW = {a: {a: a, OTHER[a][0]: OTHER[a][1], OTHER[a][1]: OTHER[a][0]} for a in LET}
TURNS = [{'x': 'y', 'y': 'z', 'z': 'x'}, {'x': 'z', 'y': 'x', 'z': 'y'}]
pal = [t for t in POOL if rev(t) == t]
kept = {a: [t for t in POOL if rev(t) == relabel(t, TW[a])] for a in LET}
turned = [t for t in POOL if any(rev(t) == relabel(t, m) for m in TURNS)]
W7 = (('y', 'x', 'z'), 'x', ('y', 'x', 'z'))
check('MIR', len(POOL) == 759 and len(pal) == 39 and all(len(kept[a]) == 13 for a in LET) and not turned
      and ('y', 'x', 'z') in kept['x'] and rev(W7) == relabel(W7, TW['x']),
      'of the 759 words of at most five letters, 39 are palindromes, 13 are kept by D_a at each letter a (read '
      'backwards as the twist at a), [y x z] and [[y x z] x [y x z]] among them, and none reads backwards as a turn')
# ---------------------------------------------------------------- the twelve lines of the centre and the load triplet
# The centre: the congruence and the read-backs with the meet, in front along xx and behind along yy. The load triplet
# at the frames (x; y, z), (y; x, z), (z; x, y): the nesting from both sides at the letter and the clauses
# z xxx ~ xxx y, z yyy ~ yyy x, y zzz ~ zzz x in front of every word. In a model read on a finite carrier, each line is
# checked at every element.
FRONT_CLAUSES = [('z', 'x', 'y'), ('z', 'y', 'x'), ('y', 'z', 'x')]   # (Z, X, Y): the clause Z X^3 w ~ X^3 Y w


def front_lines(act, img, carrier):
    nest = {(n, c): all((act(act(a, b, img[c]), d, e) == act(a, act(b, img[c], d), e)) if n == 12 else
                        (act(a, act(b, img[c], d), e) == act(a, b, act(img[c], d, e)))
                        for a, b, d, e in itertools.product(carrier, repeat=4)) for n in (12, 23) for c in LET}
    clause = {zxy: all(act(img[zxy[0]], img[zxy[1]], act(img[zxy[1]], img[zxy[1]], w)) ==
                       act(img[zxy[1]], img[zxy[1]], act(img[zxy[1]], img[zxy[2]], w)) for w in carrier)
              for zxy in FRONT_CLAUSES}
    pmf = all(u == v for u in carrier for v in carrier if act(img['x'], img['x'], u) == act(img['x'], img['x'], v))
    pmb = all(u == v for u in carrier for v in carrier if act(u, img['y'], img['y']) == act(v, img['y'], img['y']))
    return nest, clause, pmf, pmb


# the read-back in front: {0, 1}, the act the largest of its places, x = z = 1, y = 0 (a word is 1 when it holds x or z)
nest_or, clause_or, pmf_or, pmb_or = front_lines(lambda a, b, c: max(a, b, c), {'x': 1, 'y': 0, 'z': 1}, (0, 1))
or_fails = max(1, 1, 1) == max(1, 1, 0)   # [x x x] and [x x y] have one value, x and y two
check('FRB', all(nest_or.values()) and all(clause_or.values()) and pmb_or and not pmf_or and or_fails,
      'the act the largest of its places on {0, 1}, x = z = 1, y = 0: the six nestings, the three clauses in front and '
      'the read-back behind along yy hold at every element; [x x x] and [x x y] have one value, x and y two, so the '
      'read-back in front along xx fails')


def perm_then(p, q):
    return tuple(q[p[i]] for i in range(len(p)))


def perm_word(w, img):
    r = tuple(range(len(img['x'])))
    for a in w:
        r = perm_then(r, img[a])
    return r


# the clauses: in S5, a word the composite of its letters, the first applied first; in a group the nestings, the
# congruence and every read-back hold, and each triple below holds two of the three clauses in front and not the third
FRONT_S5 = {('z', 'x', 'y'): ((0, 2, 3, 4, 1), (1, 4, 0, 3, 2), (3, 1, 4, 2, 0)),
            ('z', 'y', 'x'): ((0, 2, 3, 4, 1), (0, 2, 4, 1, 3), (0, 4, 3, 1, 2)),
            ('y', 'z', 'x'): ((0, 2, 3, 4, 1), (1, 3, 0, 2, 4), (2, 1, 4, 0, 3))}
alone5 = []
for failing, xyz in FRONT_S5.items():
    img = dict(zip(LET, xyz))
    holds = {zxy: perm_word(zxy[0] + zxy[1] * 3, img) == perm_word(zxy[1] * 3 + zxy[2], img) for zxy in FRONT_CLAUSES}
    alone5.append(all(v == (zxy != failing) for zxy, v in holds.items()))
check('FCL', all(alone5),
      'S5, the first letter applied first: each of the three clauses in front, z xxx ~ xxx y, z yyy ~ yyy x, '
      'y zzz ~ zzz x, fails at a triple that holds the other two: %s' % alone5)


# the cube clauses and the letters: the six clauses b aaa ~ aaa c (c the third letter), the relabellings on them, and the
# permutation models of the proof, a word the composite of its letters, the first applied first
SIX = [(b, a, tau(a, b)) for a in LET for b in LET if b != a]
RELAB = [dict(zip(LET, q)) for q in itertools.permutations(LET)]
ROT = [m for m in RELAB if all(m[c] != c for c in LET)]
TRANS = [m for m in RELAB if sum(m[c] == c for c in LET) == 1]


def on_clause(m, cl):
    return tuple(m[c] for c in cl)


transitive = sorted(on_clause(m, SIX[0]) for m in RELAB) == sorted(SIX)
CYCLIC = sorted({frozenset(on_clause(m, cl) for m in ROT + [dict(zip(LET, LET))]) for cl in SIX}, key=sorted)
SUBSETS = [frozenset(c) for k in range(7) for c in itertools.combinations(SIX, k)]


def fixed(m):
    return [t for t in SUBSETS if frozenset(on_clause(m, cl) for cl in t) == t]


def unions(orbits):
    return sorted({frozenset().union(*c) for k in range(len(orbits) + 1) for c in itertools.combinations(orbits, k)},
                  key=sorted)


rot_fixed = all(sorted(fixed(m), key=sorted) == unions(CYCLIC) for m in ROT) and len(CYCLIC) == 2
PAIR_KIND = {'one cube': lambda p, q: p[1] == q[1], 'one letter carried': lambda p, q: p[0] == q[0],
             'letters exchanged': lambda p, q: p[0] == q[1] and p[1] == q[0]}
trans_ok = []
for m in TRANS:
    orbits = sorted({frozenset((cl, on_clause(m, cl))) for cl in SIX}, key=sorted)
    kinds = sorted(k for o in orbits for k, f in PAIR_KIND.items() if f(*sorted(o)))
    trans_ok.append(sorted(fixed(m), key=sorted) == unions(orbits) and kinds == sorted(PAIR_KIND))
four_noncyclic = all(any(frozenset(t) not in CYCLIC for t in itertools.combinations(f, 3))
                     for f in itertools.combinations(SIX, 4))


def cycles_on(n, *cycles):
    q = list(range(n))
    for c in cycles:
        for i, a in enumerate(c):
            q[a - 1] = c[(i + 1) % len(c)] - 1
    return tuple(q)


def clauses_held(img):
    return sorted(cl for cl in SIX if perm_word(cl[0] + cl[1] * 3, img) == perm_word(cl[1] * 3 + cl[2], img))


TWL_PAIRS = {'one cube': ({'x': [(1, 4, 5), (2, 3)], 'y': [(1, 2), (3, 4, 5)], 'z': [(1, 3)]},
                          [('x', 'z', 'y'), ('y', 'z', 'x')]),
             'one letter carried': ({'x': [(1, 2, 5, 3)], 'y': [(1, 4, 3, 2)], 'z': [(1, 5, 2, 4)]},
                                    [('z', 'x', 'y'), ('z', 'y', 'x')]),
             'letters exchanged': ({'x': [(1, 2, 3, 4)], 'y': [(1, 3, 5, 2)], 'z': [(1, 4, 2, 5)]},
                                   [('x', 'y', 'z'), ('y', 'x', 'z')])}
pairs_exact = [clauses_held({a: cycles_on(5, *cs[a]) for a in LET}) == sorted(want) and PAIR_KIND[k](*want)
               for k, (cs, want) in TWL_PAIRS.items()]
none_img = {'x': cycles_on(5, (2, 4, 3, 5)), 'y': cycles_on(5, (1, 4, 3, 2)), 'z': cycles_on(5, (1, 5, 4, 2, 3))}
turn_img = {'x': cycles_on(5, (1, 2, 5, 3, 4)), 'y': cycles_on(5, (1, 3, 4), (2, 5)), 'z': cycles_on(5, (1, 5, 2, 3, 4))}
none_ok = clauses_held(none_img) == []
turn_ok = (clauses_held(turn_img) == sorted([('x', 'y', 'z'), ('z', 'y', 'x')])
           and perm_word('y' * 6, turn_img) == tuple(range(5)) and perm_word('x' * 6, turn_img) != tuple(range(5)))
check('TWL', transitive and rot_fixed and all(trans_ok) and four_noncyclic and all(pairs_exact) and none_ok and turn_ok,
      'the six relabellings simply transitive on the six clauses %s; fixed by a rotation: unions of the two cyclic '
      'triples %s; by a transposition: unions of its three pairs, one of each kind %s; four clauses hold a non-cyclic '
      'triple %s; S5: a pair of each kind held exactly %s, no clause %s, the two at y^3 with y^6 = 1, x^6 not %s'
      % (transitive, rot_fixed, trans_ok, four_noncyclic, pairs_exact, none_ok, turn_ok))

# the cyclic triple with the join: the group of order 150 on fifteen points beside the length
IMG150 = {'x': cycles_on(15, (1, 2), (3, 13, 12, 6, 9, 8, 7, 15, 4, 11), (5, 14)),
          'y': cycles_on(15, (1, 11, 2, 15, 5, 8, 10, 6, 14, 13), (3, 4), (7, 12)),
          'z': cycles_on(15, (1, 9, 14, 12, 10, 3, 5, 4, 2, 7), (6, 11), (8, 15))}
E15 = tuple(range(15))
grp150, front150 = {E15}, [E15]
while front150 and len(grp150) <= 150:
    g = front150.pop()
    for gen in IMG150.values():
        h = perm_then(g, gen)
        if h not in grp150:
            grp150.add(h)
            front150.append(h)
VAL150 = {1: frozenset(IMG150.values())}
TWO150 = frozenset(perm_then(a, b) for a in IMG150.values() for b in IMG150.values())
n150 = 1
while len(grp150) == 150 and VAL150[n150] not in [VAL150[k] for k in VAL150 if k < n150]:
    VAL150[n150 + 2] = frozenset(perm_then(v, t) for v in VAL150[n150] for t in TWO150)
    n150 += 2
stable150 = n150 > 1 and VAL150[n150] == VAL150[n150 - 2]
every150 = frozenset().union(*VAL150.values())
cube_one = all(len({perm_then(perm_then(u, u), u) for u in V}) == len(V) for V in VAL150.values())
uau_one = all(len({perm_then(perm_then(u, a), u) for u in V}) == len(V) for V in VAL150.values() for a in every150)
cyc150 = clauses_held(IMG150) == sorted([('z', 'x', 'y'), ('x', 'y', 'z'), ('y', 'z', 'x')])
check('CYC', len(grp150) == 150 and cyc150 and stable150 and n150 - 2 == 9 and cube_one and uau_one,
      'the group of order %d on fifteen points beside the length: the cyclic triple z xxx, x yyy, y zzz alone of the '
      'six clauses %s; the values of each odd length those of length %d from it on %s; the cube one to one at each '
      'length %s, and u -> u a u at every value a %s: the join holds'
      % (len(grp150), cyc150, n150 - 2, stable150, cube_one, uau_one))

# the exponent three: the 27 words of three letters and the four maps at the load a
apx = []
for a in LET:
    tw = {c: (c if c == a else tau(a, c)) for c in LET}
    maps = [lambda t: t, lambda t: tuple(tw[c] for c in t), lambda t: tuple(tw[c] for c in reversed(t)),
            lambda t: tuple(reversed(t))]
    words3 = list(itertools.product(LET, repeat=3))
    by_twist = [t for t in words3 if maps[1](t) == t]
    by_four = [t for t in words3 if all(f(t) == t for f in maps)]
    apx.append(len(words3) == 27 and by_twist == [(a, a, a)] and by_four == [(a, a, a)])
check('APX', all(apx),
      'the 27 words of three letters: at each letter a, [a a a] alone kept letter by letter by the twist at a, and '
      'alone kept by the four maps at the load: %s' % apx)



# the nestings: a word read as (its count, odd; a transposition of S3), the act adding the counts and composing the
# transpositions; x, y, z the words of count three, a, b, c those of count one with the same loads. The act moved to c at
# one triple: at (a, b, X) only the nesting from the left at X meets it, at (X, a, b) only the nesting from the right.
LOADS3 = {'x': (1, 0, 2), 'y': (2, 1, 0), 'z': (0, 2, 1)}
A1, B1, C1 = ((1, LOADS3[c]) for c in LET)


def count_load(u, c, w):
    return u[0] + c[0] + w[0], perm_then(perm_then(u[1], c[1]), w[1])


IMG_N = {c: count_load(L, L, L) for c, L in zip(LET, (A1, B1, C1))}
CARRIER_N = [(n, t) for n in (1, 3, 5, 7) for t in LOADS3.values()]


def moved_at(triple):
    return lambda u, c, w: C1 if (u, c, w) == triple else count_load(u, c, w)


def twelve_hold(act):
    nest, clause, pmf, pmb = front_lines(act, IMG_N, CARRIER_N)
    return nest, all(clause.values()) and pmf and pmb


nest_plain, rest_plain = twelve_hold(count_load)
alone_n = [all(nest_plain.values()) and rest_plain and IMG_N['x'] == (3, LOADS3['x'])]
for c in LET:
    for n, triple in ((12, (A1, B1, IMG_N[c])), (23, (IMG_N[c], A1, B1))):
        nest_m, rest_m = twelve_hold(moved_at(triple))
        alone_n.append(rest_m and all(v == (k != (n, c)) for k, v in nest_m.items()))
check('NST', all(alone_n),
      'a word as its count and a transposition of S3, the act moved to c at (a, b, X) or (X, a, b): the plain act '
      'holds the twelve lines, and each move breaks one nesting alone: %s' % alone_n)


# the eleven: the nesting models hold the lap rule (x^6 u ~ y^6 v gives u ~ v) and the pull-back behind along yy
def lap_and_behind(act):
    x6 = lambda w: act(IMG_N['x'], IMG_N['x'], act(IMG_N['x'], IMG_N['x'], act(IMG_N['x'], IMG_N['x'], w)))
    y6 = lambda w: act(IMG_N['y'], IMG_N['y'], act(IMG_N['y'], IMG_N['y'], act(IMG_N['y'], IMG_N['y'], w)))
    lap = all(u == v for u in CARRIER_N for v in CARRIER_N if x6(u) == y6(v))
    behind = all(u == v for u in CARRIER_N for v in CARRIER_N
                 if act(u, IMG_N['y'], IMG_N['y']) == act(v, IMG_N['y'], IMG_N['y']))
    return lap and behind


elv_nest = all(lap_and_behind(moved_at(t)) for c in LET for t in ((A1, B1, IMG_N[c]), (IMG_N[c], A1, B1)))
E3, T3 = (0, 1, 2), (1, 0, 2)
ELV_S3 = {'zxxx': {'x': E3, 'y': T3, 'z': E3}, 'xyyy': {'x': E3, 'y': T3, 'z': T3}}
ELEVEN = {'zxxx': ('zxxx', 'xxxy'), 'xyyy': ('xyyy', 'yyyz')}
elv_cl = []
for failing, img in ELV_S3.items():
    holds = {k: perm_word(a, img) == perm_word(b, img) for k, (a, b) in ELEVEN.items()}
    elv_cl.append(all(v == (k != failing) for k, v in holds.items()) and perm_word('x' * 6, img) == perm_word('y' * 6, img))
check('ELV', elv_nest and all(elv_cl),
      'the eleven: the nesting models hold the lap rule and the pull-back behind; in S3 with x the identity and y a '
      'transposition, z the identity breaks z xxx alone of the two clauses and z = y breaks x yyy alone, x^6 = y^6 in '
      'both: %s %s' % (elv_nest, elv_cl))


# the twin in S5: the clauses a bbb ~ ccc a, three distinct letters; a twist fails to keep a premise when two words of
# odd count at most five with one value have images of two values
S5 = list(itertools.permutations(range(5)))
S5I = {p: i for i, p in enumerate(S5)}
S5M = [[S5I[perm_then(p, q)] for q in S5] for p in S5]
S5E = S5I[tuple(range(5))]


def s5pow(a, n):
    r = S5E
    for _ in range(n):
        r = S5M[r][a]
    return r


CUBE5 = [s5pow(a, 3) for a in range(120)]
TWIN = [(a, b, OTHER[a][1] if b == OTHER[a][0] else OTHER[a][0]) for a in LET for b in OTHER[a]]
twin_models = [m for m in itertools.permutations(range(120), 3)
               if all(S5M[dict(zip(LET, m))[a]][CUBE5[dict(zip(LET, m))[b]]] ==
                      S5M[CUBE5[dict(zip(LET, m))[c]]][dict(zip(LET, m))[a]] for a, b, c in TWIN)]
ODD5 = [''.join(w) for k in (1, 3, 5) for w in itertools.product(LET, repeat=k)]
TWISTS = {a: {a: a, OTHER[a][0]: OTHER[a][1], OTHER[a][1]: OTHER[a][0]} for a in LET}


def twin_reads(m):
    img = dict(zip(LET, m))
    img5 = {a: s5pow(g, 5) for a, g in img.items()}
    val = {'': S5E}
    val5 = {'': S5E}
    for k in range(1, 6):
        for w in itertools.product(LET, repeat=k):
            w = ''.join(w)
            val[w] = S5M[val[w[:-1]]][img[w[-1]]]
            val5[w] = S5M[val5[w[:-1]]][img5[w[-1]]]

    def functional(pairs):
        seen = {}
        return all(seen.setdefault(g, h) == h for g, h in pairs)
    fails = [not functional((val[w], val[''.join(t[ch] for ch in w)]) for w in ODD5) for t in TWISTS.values()]
    return fails, not functional((val[w], val5[w]) for w in ODD5)


reads = [twin_reads(m) for m in twin_models]
six_shared = all(s5pow(m[0], 6) == s5pow(m[1], 6) == s5pow(m[2], 6) for m in twin_models)
per_twist = [sum(f[0][i] for f in reads) for i in range(3)]
some_twist = sum(any(f[0]) for f in reads)
fifth = sum(f[1] for f in reads)
check('TWN', len(twin_models) == 8160 and six_shared and per_twist == [7280] * 3 and some_twist == 7920 and fifth == 5280,
      'the twin in S5, three distinct letters: %d models, x^6 = y^6 = z^6 in each %s; each twist fails to keep a premise '
      'in %s, some twist in %d, a -> a^5 in %d' % (len(twin_models), six_shared, per_twist, some_twist, fifth))

print('ALL', all(results))
sys.exit(0 if all(results) else 1)
