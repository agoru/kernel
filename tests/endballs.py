"""The endomorphisms of G0 and of G, by exhaustion on balls (python3 -I endballs.py; standard library only).

G is the group of Q6 and G0 = G/<L> (the
library `cosets.py`); g_a is the image of the letter a in G0, phi the automorphism g_a -> g_a^-1 and s3 the endomorphism
g_a -> g_a^3 of G0, iota_h the conjugation by h and s_m the scale map a -> a^m. A homomorphism from G0 is a triple
(X, Y, Z) of elements at which its relators hold: X^6 = Y^6 = Z^6 = 1 and the six cube clauses B A^3 = A^3 tau_a(B)
(A, B the images of two letters a != b, tau_a the exchange of the two letters other than a); from G, the six clauses and
X^6 = Y^6 = Z^6. Every pair (X, Y) of a ball is tried (in G0 the elements with X^6 = 1, in G the pairs with one sixth
power), Z = X^-3 Y X^3 forced by the clause at the pivot x. Each non-constant solution is identified: h is read off
the frames of the three cubes (each the conjugate h s_a h^-1 of the transposition s_a, as in `levels.py`), and the
solution is then checked to be iota_h psi with psi among g_a -> g_a, g_a^-1, g_a^3 (in G0), or iota_h s_m with m the
count of X (in G).
 B1 G0, X and Y in the ball of radius seven (60,858 elements, 906 with X^6 = 1): 3,000 homomorphisms, the 906 constant ones
    g -> w^lambda(g) and 2,094 others, each iota_h psi: 762 iota_h, 762 iota_h phi, 570 iota_h s3. So no endomorphism
    other than a constant or an iota_h psi has X and Y in the ball.
 B2 G, X and Y in the ball of radius five (4,087 elements): 4,651 homomorphisms, the 4,087 constant ones g -> u^|g| and 564
    others, each iota_h s_m with m odd, by m: 6 at -5, 90 at -3, 186 at -1, 186 at 1, 90 at 3, 6 at 5. So no
    endomorphism other than a constant or an iota_h s_m with m odd has X and Y in the ball.
Exit 1 on a FAIL; the last line is ALL True or ALL False."""
import os
import sys
from collections import Counter, defaultdict

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cosets import ONE, LET, ID, mul, inv, gpow, frame, tau   # noqa: E402

RESULTS = []


def check(name, ok, detail=''):
    RESULTS.append(bool(ok))
    print('%s %s%s' % ('PASS' if ok else 'FAIL', name, (': ' + detail) if detail else ''))


def g0(g):
    return (g[0], g[1], 0)


def ball(gens, one, r):
    seen, front = {one}, [one]
    for _ in range(r):
        nxt = []
        for g in front:
            for s in gens:
                h = mul(g, s)
                if h not in seen:
                    seen.add(h)
                    nxt.append(h)
        front = nxt
    return seen


GENS_G = [LET[a] for a in range(3)] + [inv(LET[a]) for a in range(3)]
GENS_0 = [g0(s) for s in GENS_G]


def clauses_hold(img):
    for a in range(3):
        c3 = gpow(img[a], 3)
        for b in range(3):
            if a != b and mul(img[b], c3) != mul(c3, img[tau(a, b)]):
                return False
    return True


def read_h(img):
    cubes = [frame(gpow(g, 3)) for g in img]
    fixed = []
    for w, s in cubes:
        f = [i for i in range(3) if s[i] == i]
        if s == ID or len(f) != 1:
            return None
        fixed.append(f[0])
    if sorted(fixed) != [0, 1, 2]:
        return None
    return (max((w[:len(w) // 2] for w, _ in cubes), key=len), tuple(fixed), 0)


def solve(elements):
    """the triples with X, Y among the elements, X^6 = Y^6, Z forced, at which the clauses hold"""
    by6 = defaultdict(list)
    for g in elements:
        by6[gpow(g, 6)].append(g)
    out = []
    for group in by6.values():
        cubes = {g: gpow(g, 3) for g in group}
        for X in group:
            X3, X3i = cubes[X], inv(cubes[X])
            for Y in group:
                Z = mul(X3i, Y, X3)
                if mul(X, cubes[Y]) == mul(cubes[Y], Z) and clauses_hold((X, Y, Z)) and gpow(Z, 6) == gpow(X, 6):
                    out.append((X, Y, Z))
    return out


# ---------------------------------------------------------------- B1: G0, radius seven
B0 = ball(GENS_0, g0(ONE), 7)
TOR = [g for g in B0 if gpow(g, 6) == g0(ONE)]
SOL0 = solve(TOR)
const0 = [t for t in SOL0 if t[0] == t[1] == t[2]]
kinds0, bad0 = Counter(), 0
for img in SOL0:
    if img[0] == img[1] == img[2]:
        continue
    h = read_h(img)
    kind = None
    if h is not None:
        hi = inv(h)
        for name, r in (('iota_h', 1), ('iota_h phi', 5), ('iota_h s3', 3)):
            if all(mul(h, gpow(g0(LET[a]), r), hi) == img[a] for a in range(3)):
                kind = name
    if kind is None:
        bad0 += 1
    else:
        kinds0[kind] += 1
check('B1 G0, ball of radius 7: %d elements, %d with X^6 = 1, %d homomorphisms, %d constant, the others %s'
      % (len(B0), len(TOR), len(SOL0), len(const0), dict(sorted(kinds0.items()))),
      len(B0) == 60858 and len(TOR) == 906 and len(SOL0) == 3000 and len(const0) == 906 and bad0 == 0
      and kinds0 == {'iota_h': 762, 'iota_h phi': 762, 'iota_h s3': 570}, '%d not identified' % bad0)

# ---------------------------------------------------------------- B2: G, radius five
BG = ball(GENS_G, ONE, 5)
SOLG = solve(BG)
constg = [t for t in SOLG if t[0] == t[1] == t[2]]
by_m, badg = Counter(), 0
for img in SOLG:
    if img[0] == img[1] == img[2]:
        continue
    m, h = img[0][2], read_h(img)
    if h is not None and m % 2 and all(mul(h, gpow(LET[a], m), inv(h)) == img[a] for a in range(3)):
        by_m[m] += 1
    else:
        badg += 1
check('B2 G, ball of radius 5: %d elements, %d homomorphisms, %d constant, the others iota_h s_m by m %s'
      % (len(BG), len(SOLG), len(constg), dict(sorted(by_m.items()))),
      len(BG) == 4087 and len(SOLG) == 4651 and len(constg) == 4087 and badg == 0
      and by_m == {-5: 6, -3: 90, -1: 186, 1: 186, 3: 90, 5: 6}, '%d not identified' % badg)

print('ALL', all(RESULTS))
sys.exit(0 if all(RESULTS) else 1)
