"""The flat shell as a clause of M, on strings (python3 -I shell.py [--full]; exact integer arithmetic, standard
library only).

Strings of x, y, z of one odd count n. Every tie below keeps the count, so each partition is computed whole on the 3^n
strings of count n by union-find over the moves, a move replacing one substring by a tied one at every place inside a
string or at either end. The partitions:
  M      the moves yx ~ xz ~ zy (the monoid M = <x, y, z | yx = xz = zy>);
  M6     M with the sixth power of each leg tied to the lap: x^6 ~ lap, y^6 ~ lap, z^6 ~ lap, the lap being (yx)^3;
  M6x    M with x^6 ~ lap at the leg x alone, and M6xz, M6x with its image under the duality (the string read
         backwards, x and z exchanged), z^6 ~ lap: for comparison with M6;
  MS     M with F_6: xxx ~ zxy, yyy ~ xyz, zzz ~ yzx;
  SCREW  the screw model of thm:flat(3), the model of flat.py: a word acts on the triangular lattice Z[w] (w a sixth
         root of unity, a + b w written (a, b), w w = w - 1) times the line of heights, each letter a sixth turn about a
         point of its own (x about (0, 0), y about (-2, 0), z about (-2, 2)) followed by one step up, a word's screw
         composed from its first letter's; two strings are tied when they are one screw.
Claims, at every odd n from 3 to 9, and to 13 with --full:
  S1 the classes (n = 3, 5, ..., 13): M 15, 63, 255, 1023, 4095, 16383; M6 15, 63, 243, 927, 3519, 13389; M6x 15,
     63, 250, 975, 3791, 14772; M6xz 15, 63, 246, 947, 3631, 13955; MS 12, 27, 48, 75, 108, 147; SCREW as MS;
  S2 MS and SCREW are one partition, class for class, with 3 m^2 classes at n = 2m - 1;
  S3 M is finer than M6x, M6x than M6xz, M6xz than M6, and M6 than MS, at the odd counts and at count 6 (the count
     of x^6): x^6 ~ lap at every leg follows from F_6, as thm:flat(2) proves.
Marks: S1 to S3 are [exact] to the bound; SCREW is a [model]. That two strings are not tied (every class count; a
count above another's; F_6 not a consequence of M, xxx and zxy being two classes of M) is a separation read in the
model it is computed in, never a step of the kernel."""
import sys
from array import array

FULL = '--full' in sys.argv[1:]
NS = (3, 5, 7, 9, 11, 13) if FULL else (3, 5, 7, 9)

RESULTS = []


def check(name, ok, info=''):
    RESULTS.append(bool(ok))
    print('%s %s%s' % ('PASS' if ok else 'FAIL', name, (': ' + info) if info else ''))


LET = 'xyz'


def code(s):
    c = 0
    for a in s:
        c = 3 * c + LET.index(a)
    return c


# ---- union-find over the strings of count n, the moves at every place
def find(par, i):
    while par[i] != i:
        par[i] = par[par[i]]
        i = par[i]
    return i


def classes(n, groups):
    """roots of the strings of count n under the groups of tied substrings (each group: strings of one count): every
    member at every place of the string, tied to the group's first member there."""
    N = 3 ** n
    par = array('l', range(N))
    for g in groups:
        L = len(g[0])
        if L > n:
            continue
        canon = code(g[0])
        for s in {code(t) for t in g} - {canon}:
            for i in range(n - L + 1):
                sh = 3 ** (n - i - L)
                for pre in range(3 ** i):
                    base_s, base_c = (pre * 3 ** L + s) * sh, (pre * 3 ** L + canon) * sh
                    for suf in range(sh):
                        a, b = find(par, base_s + suf), find(par, base_c + suf)
                        if a != b:
                            par[a] = b
    return [find(par, c) for c in range(N)]


def ncls(roots):
    return len(set(roots))


def same(a, b):
    return len(set(zip(a, b))) == len(set(a)) == len(set(b))


def finer(a, b):
    """every class of a lies in one class of b"""
    return len(set(zip(a, b))) == len(set(a))


CENTRE = ['yx', 'xz', 'zy']
LAP = 'yx' * 3
M_G = [CENTRE]
M6_G = [CENTRE, ['x' * 6, LAP], ['y' * 6, LAP], ['z' * 6, LAP]]
M6X_G = [CENTRE, ['x' * 6, LAP]]
M6XZ_G = [CENTRE, ['x' * 6, LAP], ['z' * 6, LAP]]
MS_G = [CENTRE, ['xxx', 'zxy'], ['yyy', 'xyz'], ['zzz', 'yzx']]


# ---- the screw model: (k, v, h) is p -> w^k p + v, height + h, on Z[w] with w w = w - 1
def add(p, q): return (p[0] + q[0], p[1] + q[1])
def neg(p): return (-p[0], -p[1])
def rot(k, p):
    for _ in range(k % 6):
        p = (-p[1], p[0] + p[1])
    return p


def comp(f, g):                             # f after g
    k, v, h = f
    l, u, e = g
    return ((k + l) % 6, add(rot(k, u), v), h + e)


def turn_about(P):                          # p -> w (p - P) + P, one step up
    return (1, add(P, neg(rot(1, P))), 1)


SCREW = {'x': turn_about((0, 0)), 'y': turn_about((-2, 0)), 'z': turn_about((-2, 2))}


def screws(n):
    """the screw of every string of count n, in the order of the codes: a word's screw from its first letter's"""
    out = [SCREW[a] for a in LET]
    for _ in range(n - 1):
        out = [comp(f, SCREW[a]) for f in out for a in LET]
    return out


def relabel(keys):
    ids = {}
    return [ids.setdefault(k, len(ids)) for k in keys]


WANT = {
    'M': {3: 15, 5: 63, 7: 255, 9: 1023, 11: 4095, 13: 16383},
    'M6': {3: 15, 5: 63, 7: 243, 9: 927, 11: 3519, 13: 13389},
    'M6x': {3: 15, 5: 63, 7: 250, 9: 975, 11: 3791, 13: 14772},
    'M6xz': {3: 15, 5: 63, 7: 246, 9: 947, 11: 3631, 13: 13955},
    'MS': {3: 12, 5: 27, 7: 48, 9: 75, 11: 108, 13: 147},
    'SCREW': {3: 12, 5: 27, 7: 48, 9: 75, 11: 108, 13: 147},
}
okS1 = {k: True for k in WANT}
okS2 = okS3 = True
for n in NS:
    rM, rM6, rM6x, rM6xz, rMS = (classes(n, g) for g in (M_G, M6_G, M6X_G, M6XZ_G, MS_G))
    sc = relabel(screws(n))
    got = {'M': ncls(rM), 'M6': ncls(rM6), 'M6x': ncls(rM6x), 'M6xz': ncls(rM6xz), 'MS': ncls(rMS), 'SCREW': ncls(sc)}
    for key in WANT:
        okS1[key] &= got[key] == WANT[key][n]
    okS2 &= same(rMS, sc) and ncls(sc) == 3 * ((n + 1) // 2) ** 2
    okS3 &= finer(rM, rM6x) and finer(rM6x, rM6xz) and finer(rM6xz, rM6) and finer(rM6, rMS)
    print('    n = %2d: M %5d  M6 %5d  M6x %5d  M6xz %5d  MS %3d  SCREW %3d'
          % (n, got['M'], got['M6'], got['M6x'], got['M6xz'], got['MS'], got['SCREW']))

bound = 'n = 3..%d odd' % NS[-1]
for key, label in (('M', 'M'), ('M6', 'M with x^6, y^6, z^6 ~ lap'), ('M6x', 'M with x^6 ~ lap, the leg x alone'),
                   ('M6xz', 'M with x^6 ~ lap and z^6 ~ lap'), ('MS', 'M with F_6'),
                   ('SCREW', 'the screw model of thm:flat(3)')):
    check('S1 %s: %s, %s' % (label, [WANT[key][n] for n in NS], bound), okS1[key])
check('S2 M with F_6 and the screw model are one partition, class for class, 3 m^2 classes at n = 2m - 1, %s' % bound,
      okS2)
r6 = [classes(6, g) for g in (M_G, M6X_G, M6XZ_G, M6_G, MS_G)]
okS3 &= all(finer(r6[i], r6[i + 1]) for i in range(4))
check('S3 M finer than M6x, finer than M6xz, finer than M6, finer than M with F_6: x^6 ~ lap at every leg follows from '
      'F_6, %s and count 6' % bound, okS3)
m3 = classes(3, M_G)
print('NOTE (separation, in M) xxx and zxy are two classes of M:', m3[code('xxx')] != m3[code('zxy')])

ok = all(RESULTS)
print('ALL', ok)
sys.exit(0 if ok else 1)
