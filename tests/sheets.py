"""The cube law read back into the law of M on 27 sheets (python3 -I sheets.py; standard
library only).

A reading has sheets, and at each sheet s and letter a of the cube law a next sheet NEXT[s][a] and a label LABEL[s][a],
a positive word of M. A word of the cube law is read from a sheet letter by letter: its labels written one after the
other, ending at a sheet. The table below is fixed: a reading of the groups, with positive labels.

M is the dual braid monoid of three strands: x, y, z with the ties yx ~ xz ~ zy, the centre d = yx, the lap d d d. A tie of M is computed in the
braid group B3 = <s, t | sts = tst>, x = s, y = t, z = s^-1 t s, in which M embeds, through Artin's representation of
B3 as automorphisms of the free group on three letters, which is faithful.

Checks, exact on the table:
 T1  the shape: 27 sheets; each letter moves the sheets one to one; each of the 81 labels a positive word of odd
     count, 30 of one letter, 48 of three and 3 of five;
 T2  the rules with no premise: each of the six cube clauses b aaa ~ aaa c (b not a, c the third letter) and each of
     the three ties of sixth powers a^6 ~ b^6, read from each sheet, ends at one sheet on both sides, and the two labels
     are tied in M: 243 of 243;
 T3  the round trip: the merge mu(a) = a a rho(a) (rho: x -> z -> y -> x), read from the sheet 0, ends at the sheet 0
     and reads a followed by one lap, at each letter;
 T4  the sixth power moves the sheets: x^6 moves them in nine cycles of three, and x^18 read from the sheet 0 ends
     there and reads the lap seven times;
 T5  the doubled letters complete to the lap: zzyyxx, xxzzyy and yyxxzz are the lap in M, so each doubled letter
     completes to it in front (zzyy.xx) and behind (xx.zzyy);
 T6  the group of the sheets: the three permutations of the letters generate a group of order 1458 = 2.3^6, transitive
     on the 27 sheets, and the count modulo three grades the sheets, each letter moving a sheet up one grade; by T2
     the permutations hold the relations of Q6, so the group is a quotient of Q6's group of fractions and the sheets
     are the cosets of the stabilizer of the sheet 0, of order 54.
Exit 1 on a FAIL; the last line is ALL True or ALL False."""
import sys

NEXT = [
    [1, 3, 5], [2, 17, 9], [18, 26, 0], [12, 4, 22], [0, 13, 10], [15, 20, 6], [7, 0, 21], [8, 8, 8], [9, 15, 4],
    [10, 11, 18], [16, 16, 16], [3, 5, 1], [13, 7, 11], [14, 23, 19], [4, 6, 2], [21, 10, 24], [22, 2, 20],
    [24, 18, 7], [23, 19, 14], [20, 9, 12], [11, 21, 26], [19, 14, 23], [26, 24, 13], [17, 22, 15], [5, 1, 3],
    [6, 12, 17], [25, 25, 25],
]
LABEL = [
    ['x', 'z', 'z'], ['z', 'z', 'x'], ['yxy', 'x', 'yxyxx'], ['z', 'y', 'y'], ['yxyxy', 'yxx', 'yxx'],
    ['x', 'y', 'x'], ['z', 'yxyxy', 'z'], ['yxz', 'yxz', 'yxz'], ['yxx', 'yzx', 'yxz'], ['zxx', 'zxx', 'zxy'],
    ['yxx', 'yxx', 'yxx'], ['yxz', 'yxz', 'yxx'], ['yzx', 'y', 'yxz'], ['z', 'z', 'z'], ['yxx', 'yxx', 'yxz'],
    ['z', 'zzx', 'zzz'], ['z', 'z', 'z'], ['xyz', 'yxy', 'x'], ['x', 'x', 'x'], ['yxz', 'zxx', 'yxz'],
    ['yxz', 'x', 'x'], ['yxx', 'yxx', 'yxx'], ['x', 'yyz', 'yxx'], ['yxy', 'yxz', 'zzx'], ['yyz', 'yxz', 'yyz'],
    ['zxx', 'yxx', 'zxy'], ['zxx', 'zxx', 'zxx'],
]
L = 'xyz'
IDX = {a: i for i, a in enumerate(L)}


# ---------------------------------------------------------------- B3 as automorphisms of the free group F3
def red(w):
    out = []
    for t in w:
        if out and out[-1] == -t:
            out.pop()
        else:
            out.append(t)
    return tuple(out)


def apply(aut, w):
    r = []
    for t in w:
        im = aut[abs(t) - 1]
        r.extend(im if t > 0 else [-u for u in reversed(im)])
    return red(r)


def bmul(f, g):
    return tuple(apply(f, g[i]) for i in range(3))


ONE = ((1,), (2,), (3,))
S = ((1, 2, -1), (1,), (3,))
SI = ((2,), (-2, 1, 2), (3,))
T = ((1,), (2, 3, -2), (2,))
GEN = {'x': S, 'y': T, 'z': bmul(bmul(SI, T), S)}


def ev(w):
    r = ONE
    for ch in w:
        r = bmul(r, GEN[ch])
    return r


LAP = ev('yx' * 3)


def read(s, w):
    lab = ''
    for ch in w:
        lab += LABEL[s][IDX[ch]]
        s = NEXT[s][IDX[ch]]
    return s, lab


results = []


def check(tag, ok, text):
    results.append(bool(ok))
    print('%-3s %s  %s' % (tag, 'holds' if ok else 'FAILS', text))


base = bmul(S, SI) == ONE and bmul(bmul(S, T), S) == bmul(bmul(T, S), T) \
    and ev('yx') == ev('xz') == ev('zy') and all(bmul(LAP, GEN[a]) == bmul(GEN[a], LAP) for a in L)
check('B3', base, 'the representation keeps sts = tst, yx = xz = zy, and the lap is central')

n = len(NEXT)
perm = all(sorted(NEXT[s][i] for s in range(n)) == list(range(n)) for i in range(3))
labels = [lab for row in LABEL for lab in row]
pos = all(lab and set(lab) <= set(L) and len(lab) % 2 == 1 for lab in labels)
lengths = {k: sum(1 for lab in labels if len(lab) == k) for k in (1, 3, 5)}
check('T1', n == 27 and perm and pos and lengths == {1: 30, 3: 48, 5: 3},
      '27 sheets %s, each letter one to one on them %s, the labels positive of odd count %s, %s of lengths 1, 3, 5'
      % (n == 27, perm, pos, lengths))


def third(a, b):
    return next(c for c in L if c not in (a, b))


RULES = [(b + a * 3, a * 3 + third(a, b)) for a in L for b in L if b != a] \
    + [('x' * 6, 'y' * 6), ('y' * 6, 'z' * 6), ('x' * 6, 'z' * 6)]
good = 0
for s in range(n):
    for lhs, rhs in RULES:
        (t1, a1), (t2, a2) = read(s, lhs), read(s, rhs)
        good += t1 == t2 and ev(a1) == ev(a2)
check('T2', len(RULES) * n == 243 and good == 243,
      'the six clauses and the three ties of sixth powers at the 27 sheets: %d of %d read as ties of M' % (good, 243))

RHO = {'x': 'z', 'z': 'y', 'y': 'x'}
trips = {}
for a in L:
    t, lab = read(0, a + a + RHO[a])
    trips[a] = (t, lab, ev(lab) == bmul(GEN[a], LAP))
check('T3', all(t == 0 and ok for t, _, ok in trips.values()),
      'mu(a) from the sheet 0: %s' % ', '.join('%s reads %s = %s.lap, back at %d' % (a + a + RHO[a], lab, a, t)
                                              for a, (t, lab, _) in trips.items()))

mv = [read(s, 'x' * 6)[0] for s in range(n)]
seen, cycles = set(), []
for s in range(n):
    if s in seen:
        continue
    k, j = 0, s
    while j not in seen:
        seen.add(j)
        j = mv[j]
        k += 1
    cycles.append(k)
t18, lab18 = read(0, 'x' * 18)
lap7 = ONE
for _ in range(7):
    lap7 = bmul(lap7, LAP)
check('T4', sorted(cycles) == [3] * 9 and t18 == 0 and ev(lab18) == lap7,
      'x^6 moves the sheets in cycles %s; x^18 from the sheet 0 ends at %d and reads lap^7 %s'
      % (sorted(cycles), t18, ev(lab18) == lap7))

COMP = ['zzyyxx', 'xxzzyy', 'yyxxzz']
check('T5', all(ev(w) == LAP for w in COMP),
      'zzyyxx, xxzzyy, yyxxzz are the lap in M: %s; so zzyy.xx and xx.zzyy, and their kin' % [ev(w) == LAP for w in COMP])

GENS = [tuple(NEXT[s][i] for s in range(n)) for i in range(3)]
IDP = tuple(range(n))
group, frontier = {IDP}, [IDP]
while frontier:
    new = []
    for g in frontier:
        for h in GENS:
            k = tuple(h[g[i]] for i in range(n))
            if k not in group:
                group.add(k)
                new.append(k)
    frontier = new
orbit = {g[0] for g in group}
grade, graded, todo = {0: 0}, True, [0]
while todo:
    s = todo.pop()
    for h in GENS:
        t = h[s]
        if t in grade:
            graded &= grade[t] == (grade[s] + 1) % 3
        else:
            grade[t] = (grade[s] + 1) % 3
            todo.append(t)
stab = sum(1 for g in group if g[0] == 0)
check('T6', len(group) == 1458 and len(orbit) == 27 and graded and stab == 54,
      'the group of the sheets has order %d, its orbit of the sheet 0 has %d sheets, graded by the count modulo three '
      '%s, the stabilizer of the sheet 0 of order %d' % (len(group), len(orbit), graded, stab))

print('ALL', all(results))
sys.exit(0 if all(results) else 1)
