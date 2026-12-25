#!/usr/bin/env python3
"""The floor of the law: no twelve of the twenty-one rules of `R` carry the law, and no ten rules of the catalogue
of part 8; and the rules of the law as the congruence and one triplet are needed, as schemas, as the map's rules, as
roles and as the lines of three frames in a row. Read in models.

Models are guides and no proof: each is a carrier, an act on it, a frame and a relation `R`; a rule holds when every
instance holds, and a rule that fails in a model where a set of rules holds is no theorem of that set. Nothing here is
a statement of the kernel, and the kernel reads none of it.

The twenty-one are the law's rules of `R` (`ternary/Prelude3`, no copy): `refl`, `meet`, `cong`, the nestings
`N12_c`, `N23_c` at the three letters, the six cube clauses `F_baaa` (`b.aaa.w ~ aaa.c.w` in front of every word, `c`
the third letter), the pull-backs `pbF_c` (from `[c c u] ~ [c c v]`, `u ~ v`) and `pbB_c` (from `[u c c] ~ [v c c]`).

The law's own rules, in six parts. A set of the twenty-one that carries the law holds
1. the meet: it fails alone, every other rule holding (counts, `R` "at most");
2. the congruence: it fails alone (the three loads, `R` coarser than the loads);
3. each of the six nestings: each fails alone (counts and loads, one value of the act moved);
4. three clauses at least: for each two clauses, a group where they and every rule that is no clause hold, and a
   clause fails;
5. a pull-back in front and one behind: in front alone, the act reading its last word; behind alone, the bicyclic
   monoid, where `p` cancels on the right and not on the left.
So a set that carries the law has at least 1 + 1 + 6 + 3 + 2 = 13 rules; reflexivity is never needed, and `E13` of
`NativeFloor.lean` is a set of thirteen that carry it, in Lean. Then the sets of thirteen
(three clauses, a pull-back in front at `a` and behind at `b`): 6. the pull-backs at one letter fail (a monoid of two
elements), and so do the clauses of one turn, `y.xxx z.yyy x.zzz` or `z.xxx x.yyy y.zzz` (a group of 24); 7. eighteen
others fail in a Rees quotient each; the other 90 give the law's classes and its clauses to nine letters (9, the
bounded closure, `--classify`).

8. No ten. The catalogue: the twenty-one, and pull-backs of these shapes, at a doubled letter or at
the lap `a^6`, in front, behind or both, of one letter or of two (`a^6` against `b^6`), each with or without the meet
folded in. A presentation drawn from it holds (a) the congruence and each nesting, the only rule of the catalogue that
fails in its model; (b) three relations at least, the relations being the clauses and the laps of two letters
(groups). So a presentation of ten is those seven and three relations, and its rules with no premise are nestings and
clauses. (c) Then no rule with premises other than the congruence ever fires: the ties of the nestings, the clauses
and the congruence's images have no letter as a child, and no relation's premises are met by them (a unification,
run); so `x ~ x` is never reached (every side has five letters or more). At least 7 + 3 + 1 = 11, then. Eleven are
reached: the congruence, the six nestings, the clauses `z.xxx` and `x.yyy`, the lap of `x` against `y` in front, and
the pull-back behind along `yy` with the meet folded in (not compiled in this folder). Outside the catalogue nothing
is shown.

10. The congruence and one triplet over the turn (`OneThree` of `NativeOneThree.lean`: the turn as a relation by its
three images, the congruence, the nesting, the pull-back with the meet and the clause of the turn's frame, each part
read in front and backwards; ten rules). Each of the ten fails alone, the law failing with it: the congruence (the
loads), each reading of the nesting (one act moved), each image of the turn (one act moved, the turn without that
image), the pull-back in front (the bicyclic monoid at `p`), behind (at `q`, its mirror) and both (a monoid of two
elements), the clause in front and behind (the two groups of 24 of part 6) and both (a group of two).

11. The frames of one map: a frame is a side (in front, or the act read backwards) and the three letters in an order;
the map turns the letters and changes the side, and has order six. Of the 16 subgroups of the frame symmetries (the
letters permuted, the act read backwards), the frames the start reaches give the law, with the congruence and the
triplet at each, only for the map's own (order six) and the whole group: their frames hold the lines of `Row3_x`
(Lean). Each other set fails in a model (the act reading its last word, one act moved, a group of 24), the turn of
order three among them.
12. Roles, a part at a letter read both ways (`Seven`): with the clause and the pull-back at `x` left out (theorems,
Lean), each of the seven others fails alone (one act moved; a group where the clause holds at one letter of two; the
words with two of the letters read as 0), and so does the congruence.
13. Three frames of the map in a row (`Row3_x`, `Row3_z`), the nesting as the law's two lines: of the two pull-backs
in front, either is a theorem of the twelve other lines (Lean); each of the twelve fails alone (one act moved; a group
in S_4 or S_5 for each clause line; the bicyclic monoid at `q` and at `p` for the pull-backs), and with both pull-backs
in front left out the law fails (at `p`). With plain pull-backs the meet is not reached: part 1's counts read "at
most" hold every other rule of the law.
14. The centre and the load triplet written in front at three frames (`Nine`, Lean: the twelve carry the twenty-one):
the congruence, the pull-backs with the meet in front along `xx` and behind along `yy`, the nestings at the three
letters and the clauses `z.xxx`, `z.yyy`, `y.zzz` in front. Each of the twelve fails alone: the congruence (part 2's
loads); each of the six nestings (part 3's models, one act moved: every other rule of the law holds there); each clause
(a group, where the clause `z.yyy ~ yyy.x` and the clause behind `w.yyy.x ~ w.z.yyy` are one relation); the pull-back
in front (the bicyclic monoid at `p`) and behind (at `q`).

The infinite carriers (the counts, the bicyclic monoid, the Rees quotients) are checked on their elements to a bound,
and the argument that the check is the whole check is given at each model.

    python3 -I floor.py              the models, each against the rules it reads
    python3 -I floor.py --classify   and the bounded closure on the 180 sets of thirteen (slower)
"""
import functools
import itertools
import re
import sys

LET = 'xyz'
CLAUSES = [('y', 'x', 'z'), ('z', 'x', 'y'), ('x', 'y', 'z'), ('z', 'y', 'x'), ('x', 'z', 'y'), ('y', 'z', 'x')]
CNAME = {t: f'F_{t[0]}{t[1] * 3}' for t in CLAUSES}
RULES = (['refl', 'meet', 'cong'] + [f'N{h}_{c}' for h in ('12', '23') for c in LET] + [CNAME[t] for t in CLAUSES]
         + [f'pb{s}_{c}' for s in 'FB' for c in LET])
NONCLAUSE = [r for r in RULES if not r.startswith('F_')]
CPARTS = {CNAME[t]: t for t in CLAUSES}
ORDER = [CNAME[t] for t in CLAUSES]


def third(a, b): return ({*LET} - {a, b}).pop()


bad = 0


def holds(V, f, fr, R):
    """the rules of the twenty-one that hold, each checked at every instance whose free words read in V"""
    out = {}
    out['refl'] = all(R(w, w) for w in V)
    out['meet'] = all(R(a, c) for s in V for a in V if R(s, a) for c in V if R(s, c))
    pairs = [(u, v) for u in V for v in V if R(u, v)]
    out['cong'] = all(R(f(u, c, v), f(u2, c2, v2)) for u, u2 in pairs for c, c2 in pairs for v, v2 in pairs)
    for c in LET:
        C = fr[c]
        q = list(itertools.product(V, repeat=4))
        out[f'N12_{c}'] = all(R(f(f(a, b, C), d, e), f(a, f(b, C, d), e)) for a, b, d, e in q)
        out[f'N23_{c}'] = all(R(f(a, f(b, C, d), e), f(a, b, f(C, d, e))) for a, b, d, e in q)
    for b, a, c in CLAUSES:
        B, A, C = fr[b], fr[a], fr[c]
        out[CNAME[(b, a, c)]] = all(R(f(B, A, f(A, A, w)), f(A, A, f(A, C, w))) for w in V)
    for c in LET:
        C = fr[c]
        out[f'pbF_{c}'] = all(R(u, v) for u in V for v in V if R(f(C, C, u), f(C, C, v)))
        out[f'pbB_{c}'] = all(R(u, v) for u in V for v in V if R(f(u, C, C), f(v, C, C)))
    return out


def report(name, why, V, f, fr, R, expect_fail, expect_hold=None):
    """checks that exactly the rules `expect_fail` fail (or, with `expect_hold`, that those hold and at least one
    of `expect_fail` fails)"""
    global bad
    h = holds(V, f, fr, R)
    fails = [r for r in RULES if not h[r]]
    if expect_hold is None:
        ok = fails == list(expect_fail)
    else:
        ok = all(h[r] for r in expect_hold) and any(not h[r] for r in expect_fail)
    print(f"  {name}: fails {', '.join(fails) or 'nothing'}{'' if ok else '   UNEXPECTED'}")
    if why:
        print(f"    {why}")
    if not ok:
        bad = 1
    return fails


# ---------------------------------------------------------------- carriers
def perm_mul(p, q):
    """p after q, as maps of points: a word [a b c] reads a.b.c"""
    return tuple(p[i] for i in q)


def group_act(a, b, c): return perm_mul(perm_mul(a, b), c)


def odd_products(letters, mul):
    """the values of the words at the frame of the letters: products of an odd count of letters"""
    out, frontier = set(letters), list(letters)
    sq = {mul(a, b) for a in letters for b in letters}
    while frontier:
        nxt = []
        for w in frontier:
            for s in sq:
                for v in (mul(s, w), mul(w, s)):
                    if v not in out:
                        out.add(v)
                        nxt.append(v)
        frontier = nxt
    return sorted(out)


T12, T13, T23 = (1, 0, 2), (2, 1, 0), (0, 2, 1)   # the three transpositions of three points: the loads
LOADS = {'x': T12, 'y': T13, 'z': T23}
eq = lambda u, v: u == v


def part1_meet():
    print("1. The meet fails alone")
    V = list(range(1, 12, 2))
    report("the counts, the act their sum, the frame the letters (count 1), u ~ v when u has at most v's count",
           "every other rule holds at every count: refl, the nestings and the clauses tie two words of one count, the act "
           "adds counts, and the pull-backs subtract 2 from both sides",
           V, lambda a, b, c: a + b + c, {'x': 1, 'y': 1, 'z': 1}, lambda u, v: u <= v, ['meet'])


def part2_cong():
    print("2. The congruence fails alone")
    V = odd_products(list(LOADS.values()), perm_mul)
    block = {T12: 0, T13: 0, T23: 1}
    report("the loads: the transpositions of S_3, the act their product, the frame the letters, u ~ v when (12) and "
           "(13) are one class and (23) another", "", V, group_act, LOADS, lambda u, v: block[u] == block[v], ['cong'])


def part3_nestings(bound=7):
    print("3. Each nesting fails alone")
    A, B, C = (1, T12), (1, T13), (1, T23)
    fr = {c: (3, LOADS[c]) for c in LET}          # the frame [A A A], [B B B], [C C C]
    V = [(n, t) for n in range(1, bound + 1, 2) for t in (T12, T13, T23)]

    def act(moved):
        def f(u, c, v):
            if (u, c, v) == moved:
                return C
            return (u[0] + c[0] + v[0], group_act(u[1], c[1], v[1]))
        return f
    assert all(act(None)(L, L, L) == fr[c] for c, L in zip(LET, (A, B, C)))
    report("unmoved: a word read as (its count, its load)", "", V, act(None), fr, eq, [])
    why = ("the moved triple has two words of count 1 in two of its places and a frame word (count 3) in the third; "
           "in an instance of any other rule, the rule's own acts hold there a frame word, or a word of count 5 or more, "
           "so the check at the bound is the whole check")
    for c in LET:
        report(f"[A B {c}] read as C", why, V, act((A, B, fr[c])), fr, eq, [f'N12_{c}'])
        report(f"[{c} A B] read as C", why, V, act((fr[c], A, B)), fr, eq, [f'N23_{c}'])


def clause_holds(fr):
    out = {}
    for b, a, c in CLAUSES:
        A3 = perm_mul(perm_mul(fr[a], fr[a]), fr[a])
        out[CNAME[(b, a, c)]] = perm_mul(fr[b], A3) == perm_mul(A3, fr[c])
    return out


@functools.lru_cache(maxsize=None)
def find_group(want_hold, n_max=5):
    """letters in S_n (n at most n_max) where the clauses `want_hold` hold and another clause fails; the first found"""
    for n in range(2, n_max + 1):
        P = list(itertools.permutations(range(n)))
        for X, Y, Z in itertools.product(P, repeat=3):
            h = clause_holds({'x': X, 'y': Y, 'z': Z})
            if all(h[w] for w in want_hold) and not all(h.values()):
                return X, Y, Z
    return None


def part4_clauses():
    print("4. No two clauses give the six (a group: the act the product, R equality, so every rule that is no clause"
          " holds)")
    names = [CNAME[t] for t in CLAUSES]
    for pair in itertools.combinations(names, 2):
        fr3 = find_group(pair)
        if fr3 is None:
            global bad
            print(f"  {pair}: no group found   UNEXPECTED")
            bad = 1
            continue
        fr = dict(zip(LET, fr3))
        V = odd_products(list(fr3), perm_mul)
        report(f"{' '.join(pair)} at x, y, z = {fr3[0]}, {fr3[1]}, {fr3[2]}", "", V, group_act, fr, eq,
               [n for n in names if n not in pair], expect_hold=NONCLAUSE + list(pair))


def bicyclic(u, v):
    """the bicyclic monoid: q^a p^b, p q = 1; (a, b)(c, d) = (a - b + max(b, c), d - c + max(b, c))"""
    (a, b), (c, d) = u, v
    m = max(b, c)
    return (a - b + m, d - c + m)


def part5_pullbacks(bound=4):
    print("5. A pull-back in front and one behind")
    L = {'x': 'A', 'y': 'B', 'z': 'C'}
    report("the act reads its last word, [a b c] = c, the frame the letters", "", ['A', 'B', 'C'],
           lambda a, b, c: c, L, eq, ['pbB_x', 'pbB_y', 'pbB_z'])
    V = [(a, b) for a in range(bound + 1) for b in range(bound + 1)]
    p = (0, 1)
    report("the bicyclic monoid, the act the product, the frame x = y = z = p",
           "right multiplication by p is (a, b) -> (a, b + 1), one to one at every element, so every pull-back behind "
           "holds; the clauses read p^4.w on both sides; p p . p = p p . q p p, so the pull-backs in front fail",
           V, lambda a, b, c: bicyclic(bicyclic(a, b), c), {'x': p, 'y': p, 'z': p}, eq,
           ['pbF_x', 'pbF_y', 'pbF_z'])


def part6_thirteens():
    print("6. Two kinds of thirteen fail")
    report("the pull-backs at one letter: the monoid {1, 0}, x = 1, y = z = 0 (by the relabellings, at every letter)",
           "every clause, nesting and the form hold, and the pull-backs in front and behind along xx", [1, 0],
           lambda a, b, c: a * b * c, {'x': 1, 'y': 0, 'z': 0}, eq,
           ['pbF_y', 'pbF_z', 'pbB_y', 'pbB_z'])
    for turn in (('F_yxxx', 'F_zyyy', 'F_xzzz'), ('F_zxxx', 'F_xyyy', 'F_yzzz')):
        fr3 = find_group(turn, 4)
        fr = dict(zip(LET, fr3))
        V = odd_products(list(fr3), perm_mul)
        report(f"the clauses of one turn, {' '.join(turn)}, at x, y, z = {fr3[0]}, {fr3[1]}, {fr3[2]}", "", V,
               group_act, fr, eq, [CNAME[t] for t in CLAUSES if CNAME[t] not in turn],
               expect_hold=NONCLAUSE + list(turn))


def rees(zero, forb, L=7):
    """The Rees quotient of the free monoid on the letters: a word with a letter of `zero` or a factor in `forb` reads
    as 0, any other word as its string; the act is the product and `R` equality. The quotient is a monoid, so the form
    and the nestings hold. The clauses and the pull-backs: a word's value turns on its factors of four letters, so the
    words of at most seven letters show every case. The rules that fail, among the clauses and pull-backs."""
    W = [w for n in range(1, L + 1, 2) for w in itertools.product(LET, repeat=n)]

    def val(w):
        s = ''.join(w)
        return 0 if any(c in zero for c in s) or any(q in s for q in forb) else s
    fails = []
    for b, a, c in CLAUSES:
        if not all(val((b, a, a, a) + w) == val((a, a, a, c) + w) for w in W):
            fails.append(CNAME[(b, a, c)])
    for side in 'FB':
        for c in LET:
            seen, ok = {}, True
            for w in W:
                k = val((c, c) + w if side == 'F' else w + (c, c))
                if seen.setdefault(k, val(w)) != val(w):
                    ok = False
                    break
            if not ok:
                fails.append(f'pb{side}_{c}')
    return fails


# the eighteen sets of thirteen with the pull-backs at two letters and no turn that give no law: a Rees quotient each,
# found by a search over the letter read as 0 and up to three forbidden words of four letters
REES = [
    (('F_yxxx', 'F_zxxx', 'F_xyyy'), 'z', 'y', 'x', ('yyyz',)),
    (('F_yxxx', 'F_zxxx', 'F_zyyy'), 'y', 'z', 'x', ('zyyy',)),
    (('F_yxxx', 'F_zxxx', 'F_xzzz'), 'y', 'z', 'x', ('zzzy',)),
    (('F_yxxx', 'F_zxxx', 'F_yzzz'), 'z', 'y', 'x', ('yzzz',)),
    (('F_yxxx', 'F_xyyy', 'F_zyyy'), 'z', 'x', 'y', ('xxxz',)),
    (('F_yxxx', 'F_xyyy', 'F_xzzz'), 'z', 'x', 'y', ('xxxz', 'xzzz')),
    (('F_yxxx', 'F_xyyy', 'F_yzzz'), 'z', 'y', 'x', ('yyyz', 'yzzz')),
    (('F_yxxx', 'F_zyyy', 'F_yzzz'), 'x', 'y', 'z', ('yxxx', 'yyyx')),
    (('F_yxxx', 'F_xzzz', 'F_yzzz'), 'x', 'y', 'z', ('yxxx',)),
    (('F_zxxx', 'F_xyyy', 'F_zyyy'), 'x', 'z', 'y', ('zxxx',)),
    (('F_zxxx', 'F_xyyy', 'F_xzzz'), 'y', 'x', 'z', ('xxxy', 'xyyy')),
    (('F_zxxx', 'F_zyyy', 'F_xzzz'), 'y', 'z', 'x', ('zyyy', 'zzzy')),
    (('F_zxxx', 'F_zyyy', 'F_yzzz'), 'x', 'z', 'y', ('zxxx', 'zzzx')),
    (('F_zxxx', 'F_xzzz', 'F_yzzz'), 'y', 'x', 'z', ('xxxy',)),
    (('F_xyyy', 'F_zyyy', 'F_xzzz'), 'z', 'x', 'y', ('xzzz',)),
    (('F_xyyy', 'F_zyyy', 'F_yzzz'), 'x', 'z', 'y', ('zzzx',)),
    (('F_xyyy', 'F_xzzz', 'F_yzzz'), 'y', 'x', 'z', ('xyyy',)),
    (('F_zyyy', 'F_xzzz', 'F_yzzz'), 'x', 'y', 'z', ('yyyx',)),
]


def part7_rees():
    print("7. The other eighteen sets of thirteen that give no law: a Rees quotient each (the letter with no pull-back"
          " read as 0)")
    global bad
    for T, a, b, zero, forb in REES:
        fails = rees(zero, forb)
        ok = not any(t in fails for t in T) and f'pbF_{a}' not in fails and f'pbB_{b}' not in fails and fails
        print(f"  {' '.join(T)}, undo at {a}, odnu at {b}: {zero} read as 0, {', '.join(forb)} forbidden: fails "
              f"{', '.join(fails)}{'' if ok else '   UNEXPECTED'}")
        if not ok:
            bad = 1


# ---------------------------------------------------------------- no ten: the rules of the catalogue
def extra_holds(V, f, fr, R):
    """The pull-backs of the catalogue beyond the law's six: at a doubled letter with the meet folded in
    (front, behind; in a model where `R` is an equivalence, the rule with the meet reads as the pull-back itself);
    composite `[a a [u c c]]` and joint `[a [a u c] c]`; at the lap `a^6` in front, behind, and in front with a doubled
    letter behind, with the lap of one letter or of two (`a` against `b`), each with or without the meet folded in."""
    out = {}
    L6F = lambda a, u: f(a, a, f(a, a, f(a, a, u)))
    L6B = lambda u, a: f(f(f(u, a, a), a, a), a, a)

    def pull(gu, gv): return all(R(u, v) for u in V for v in V if R(gu(u), gv(v)))
    for c in LET:
        C = fr[c]
        out[f'mpF_{c}'] = pull(lambda u: f(C, C, u), lambda u: f(C, C, u))
        out[f'mpB_{c}'] = pull(lambda u: f(u, C, C), lambda u: f(u, C, C))
        for a in LET:
            A = fr[a]
            out[f'comp_{a}{c}'] = pull(lambda u: f(A, A, f(u, C, C)), lambda u: f(A, A, f(u, C, C)))
            out[f'joint_{a}{c}'] = pull(lambda u: f(A, f(A, u, C), C), lambda u: f(A, f(A, u, C), C))
    for a in LET:
        for b in LET:
            A, B = fr[a], fr[b]
            out[f'lapF_{a}{b}'] = pull(lambda u: L6F(A, u), lambda v: L6F(B, v))
            out[f'lapB_{a}{b}'] = pull(lambda u: L6B(u, A), lambda v: L6B(v, B))
            for c in LET:
                C = fr[c]
                out[f'lapT_{a}{b}{c}'] = pull(lambda u: L6F(A, f(u, C, C)), lambda v: L6F(B, f(v, C, C)))
    return out


def is_relation(name):
    """the rules that carry a tie of closed words: the clauses, and the laps of two letters"""
    if name.startswith('F_'):
        return True
    m = re.fullmatch(r'lap[FBT]_(.)(.).?', name)
    return bool(m) and m.group(1) != m.group(2)


def catalogue(V, f, fr, R):
    """every rule of the catalogue: the twenty-one and the pull-backs of `extra_holds`; `R` an equivalence on V"""
    assert all(R(u, u) for u in V) and all(R(v, u) for u in V for v in V if R(u, v))
    assert all(R(u, w) for u in V for v in V if R(u, v) for w in V if R(v, w))
    return {**holds(V, f, fr, R), **extra_holds(V, f, fr, R)}


def check(name, h, expect):
    global bad
    fails = sorted(k for k, v in h.items() if not v)
    ok = expect(fails)
    print(f"  {name}: fails {', '.join(fails) or 'nothing'}{'' if ok else '   UNEXPECTED'}")
    if not ok:
        bad = 1


# a pattern: a letter, a variable ('?' and a name), or ('t', a, b, c)
def walk(p, s):
    while isinstance(p, str) and p.startswith('?') and p in s:
        p = s[p]
    return p


def occurs(v, p, s):
    p = walk(p, s)
    return p == v if isinstance(p, str) else any(occurs(v, q, s) for q in p[1:])


def unify(p, q, s):
    """a most general unifier extending s, or None"""
    p, q = walk(p, s), walk(q, s)
    if p == q:
        return s
    if isinstance(p, str) and p.startswith('?'):
        return None if occurs(p, q, s) else {**s, p: q}
    if isinstance(q, str) and q.startswith('?'):
        return unify(q, p, s)
    if isinstance(p, str) or isinstance(q, str):
        return None
    for a, b in zip(p[1:], q[1:]):
        s = unify(a, b, s)
        if s is None:
            return None
    return s


def axioms(k):
    """the rules with no premise, their variables renamed by k: the six nestings and the six clauses"""
    v = lambda n: f'?{n}{k}'
    out = []
    for c in LET:
        a, b, d, e = v('a'), v('b'), v('d'), v('e')
        out.append((f'N12_{c}', tri(tri(a, b, c), d, e), tri(a, tri(b, c, d), e)))
        out.append((f'N23_{c}', tri(a, tri(b, c, d), e), tri(a, b, tri(c, d, e))))
    for b, a, c in CLAUSES:
        w = v('w')
        out.append((CNAME[(b, a, c)], tri(b, a, tri(a, a, w)), tri(a, a, tri(a, c, w))))
    return out


def tri(a, b, c): return ('t', a, b, c)


def relation_premises():
    """the premises of each relation-carrying rule of the catalogue that has premises: the laps of two letters, each
    plain or with the meet folded in on either side"""
    L6F = lambda a, u: tri(a, a, tri(a, a, tri(a, a, u)))
    L6B = lambda u, a: tri(tri(tri(u, a, a), a, a), a, a)
    out = {}
    for a in LET:
        for b in LET:
            if a == b:
                continue
            shapes = {f'lapF_{a}{b}': (L6F(a, '?u'), L6F(b, '?v')), f'lapB_{a}{b}': (L6B('?u', a), L6B('?v', b))}
            for c in LET:
                shapes[f'lapT_{a}{b}{c}'] = (L6F(a, tri('?u', c, c)), L6F(b, tri('?v', c, c)))
            for n, (p, q) in shapes.items():
                out[n] = [(p, q)]
                out[n + ' with the meet, s behind'] = [(p, '?s'), (q, '?s')]
                out[n + ' with the meet, s in front'] = [('?s', p), ('?s', q)]
    return out


def first_tie(prems):
    """the premises met at once by instances of the rules with no premise, or None"""
    def go(i, s):
        if i == len(prems):
            return s
        for name, l, r in axioms(i):
            t = unify(prems[i][0], l, s)
            t = t if t is None else unify(prems[i][1], r, t)
            if t is not None:
                found = go(i + 1, t)
                if found is not None:
                    return found
        return None
    return go(0, {})


def letter_child(p):
    return not isinstance(p, str) and any(isinstance(q, str) and not q.startswith('?') for q in p[1:])


# a group for each two relations: the two hold, the act the product, R equality, and a clause fails
GROUPS = {
    'y swapped (S_2)': ((0, 1), (1, 0), (0, 1)),
    'z swapped (S_2)': ((0, 1), (0, 1), (1, 0)),
    'y and z swapped (S_2)': ((0, 1), (1, 0), (1, 0)),
}


def part8_ten():
    print("8. No ten among the rules of the catalogue (the twenty-one, and the pull-backs at a doubled letter or at"
          " the lap, in front, behind or both, of one letter or two, with or without the meet folded in)")
    print("  a. The congruence and the six nestings: each the only rule of the catalogue that fails in its model, so"
          " each is a rule of every presentation from the catalogue")
    V = odd_products(list(LOADS.values()), perm_mul)
    block = {T12: 0, T13: 0, T23: 1}
    check("the congruence's model", catalogue(V, group_act, LOADS, lambda u, v: block[u] == block[v]),
          lambda fl: fl == ['cong'])
    A, B, C = (1, T12), (1, T13), (1, T23)
    fr = {c: (3, LOADS[c]) for c in LET}
    V = [(n, t) for n in range(1, 8, 2) for t in (T12, T13, T23)]

    def act(moved):
        def f(u, c, v):
            if (u, c, v) == moved:
                return C
            return (u[0] + c[0] + v[0], group_act(u[1], c[1], v[1]))
        return f
    for c in LET:
        check(f"[A B {c}] read as C", catalogue(V, act((A, B, fr[c])), fr, eq), lambda fl, c=c: fl == [f'N12_{c}'])
        check(f"[{c} A B] read as C", catalogue(V, act((fr[c], A, B)), fr, eq), lambda fl, c=c: fl == [f'N23_{c}'])
    print("  b. Three relations at least: the relations are the clauses and the laps of two letters (in a group, a lap"
          " of a and b holds when a^6 = b^6); in each group below every other rule of the catalogue holds")
    names = [CNAME[t] for t in CLAUSES]
    for label, fr3 in GROUPS.items():
        frg = dict(zip(LET, fr3))
        h = catalogue(odd_products(list(fr3), perm_mul), group_act, frg, eq)
        held = [n for n in names if h[n]]
        check(f"{label}: every lap holds, the clauses {', '.join(held)} hold", h,
              lambda fl: all(is_relation(n) for n in fl) and not any(n.startswith('lap') for n in fl)
              and any(n.startswith('F_') for n in fl))
    print("    so a clause with a lap, or two laps, give no law; two clauses give none either (part 4, its groups hold"
          " every rule of the catalogue that is no relation, as every group does)")
    for pair in itertools.combinations(names, 2):
        fr3 = find_group(pair)
        frg = dict(zip(LET, fr3))
        h = catalogue(odd_products(list(fr3), perm_mul), group_act, frg, eq)
        if not (all(is_relation(n) for n in h if not h[n]) and h[pair[0]] and h[pair[1]]):
            global bad
            print(f"  {pair}: UNEXPECTED")
            bad = 1
    print("  c. The first tie. By (a) and (b) a presentation of ten is the seven of (a) and three relations, so its rules"
          " with no premise are nestings and clauses. Until a rule with premises other than the congruence fires, the"
          " ties are their instances and the congruence's images of them, whose sides have no letter as a child. Every"
          " premise of a relation with premises has a letter as a child, so it must be met by an instance of a nesting"
          " or a clause; it never is:")
    prems = relation_premises()
    met = []
    for n, ps in prems.items():
        assert all(letter_child(p) or letter_child(q) for p, q in ps), n
        if first_tie(ps) is not None:
            met.append(n)
    print(f"    {len(prems)} relation rules with premises; met by the rules with no premise: {', '.join(met) or 'none'}")
    if met:
        bad = 1
    print("  So a presentation of ten ties only words of five letters or more, and `x ~ x` is not reached: at least"
          " 7 + 3 + 1 = 11 rules of the catalogue. Eleven are reached: the congruence, the six nestings, the clauses"
          " z.xxx and x.yyy, the lap of x against y in front, and the pull-back behind along yy with the meet folded in"
          " (not compiled in this folder).")


# ---------------------------------------------------------------- 10. the congruence and one triplet over the turn
TURN_PAIRS = [('x', 'y'), ('y', 'z'), ('z', 'x')]
ONETHREE = ['n_x', 'n_y', 'n_z', 'cong', 'N12', 'N23', 'pmF', 'pmB', 'CF', 'CB']


def onethree_holds(V, f, fr, R, pairs=TURN_PAIRS):
    """the ten rules of `OneThree` (`NativeOneThree.lean`), `Φn` the pairs of letters given; `R` an equivalence, so a
    pull-back with the meet holds when the pull-back does"""
    out = {f'n_{a}': (a, b) in pairs for a, b in TURN_PAIRS}
    h = holds(V, f, fr, R)
    out['cong'] = h['cong']
    out['N12'] = all(h[f'N12_{c}'] for c, _ in pairs)
    out['N23'] = all(h[f'N23_{c}'] for c, _ in pairs)

    def pull(g): return all(R(u, v) for u in V for v in V if R(g(u), g(v)))
    out['pmF'] = all(pull(lambda u, C=fr[c]: f(C, C, u)) for c, _ in pairs)
    out['pmB'] = all(pull(lambda u, C=fr[c]: f(u, C, C)) for c, _ in pairs)
    nxt = dict(pairs)
    frames = [(a, b, nxt[b]) for a, b in pairs if b in nxt]
    out['CF'] = all(R(f(fr[c], fr[a], f(fr[a], fr[a], w)), f(fr[a], fr[a], f(fr[a], fr[b], w)))
                    for a, b, c in frames for w in V)
    out['CB'] = all(R(f(f(w, fr[a], fr[a]), fr[a], fr[c]), f(f(w, fr[b], fr[a]), fr[a], fr[a]))
                    for a, b, c in frames for w in V)
    return out, [r for r in RULES if not h[r]]


def part10_onethree():
    print("10. The congruence and one triplet over the turn, read both ways (`OneThree`, ten rules): each fails alone,"
          " the law failing with it")
    global bad

    def run(name, V, f, fr, R, want, pairs=TURN_PAIRS):
        global bad
        assert all(R(u, u) for u in V) and all(R(v, u) for u in V for v in V if R(u, v))
        h, law_fails = onethree_holds(V, f, fr, R, pairs)
        fails = [r for r in ONETHREE if not h[r]]
        ok = fails == want and law_fails
        print(f"  {name}: fails {', '.join(fails)}; the law's {', '.join(law_fails)}{'' if ok else '   UNEXPECTED'}")
        if not ok:
            bad = 1
    V = odd_products(list(LOADS.values()), perm_mul)
    block = {T12: 0, T13: 0, T23: 1}
    run("the loads, R coarser (part 2)", V, group_act, LOADS, lambda u, v: block[u] == block[v], ['cong'])
    A, B, C = (1, T12), (1, T13), (1, T23)
    fr = {c: (3, LOADS[c]) for c in LET}
    V = [(n, t) for n in range(1, 8, 2) for t in (T12, T13, T23)]

    def act(moved):
        def f(u, c, v):
            if (u, c, v) == moved:
                return C
            return (u[0] + c[0] + v[0], group_act(u[1], c[1], v[1]))
        return f
    run("[A B x] read as C (part 3)", V, act((A, B, fr['x'])), fr, eq, ['N12'])
    run("[x A B] read as C (part 3)", V, act((fr['x'], A, B)), fr, eq, ['N23'])
    for (a, b), c in zip(TURN_PAIRS, LET):
        run(f"[A B {a}] read as C, the turn without {a} -> {b}", V, act((A, B, fr[a])), fr, eq, [f'n_{a}'],
            [p for p in TURN_PAIRS if p != (a, b)])
    W = [(i, j) for i in range(5) for j in range(5)]
    mul = lambda a, b, c: bicyclic(bicyclic(a, b), c)
    run("the bicyclic monoid, x = y = z = p (part 5)", W, mul, {c: (0, 1) for c in LET}, eq, ['pmF'])
    # at q: left multiplication by q is (c, d) -> (c + 1, d), one to one at every element, so every pull-back in front
    # holds; the clauses read q^4.w on both sides; right multiplication by q sends (a, 1) and (a - 1, 0) both to (a, 0),
    # so the pull-backs behind fail
    run("the bicyclic monoid, x = y = z = q, read backwards", W, mul, {c: (1, 0) for c in LET}, eq, ['pmB'])
    run("the monoid {1, 0}, x = y = z = 0", [1, 0], lambda a, b, c: a * b * c, {c: 0 for c in LET}, eq, ['pmF', 'pmB'])
    for turn, want in ((('F_yxxx', 'F_zyyy', 'F_xzzz'), ['CF']), (('F_zxxx', 'F_xyyy', 'F_yzzz'), ['CB'])):
        fr3 = find_group(turn, 4)
        run(f"the group of part 6 where {' '.join(turn)} hold", odd_products(list(fr3), perm_mul), group_act,
            dict(zip(LET, fr3)), eq, want)
    fr3 = GROUPS['y swapped (S_2)']
    run("S_2, y swapped (part 8)", odd_products(list(fr3), perm_mul), group_act, dict(zip(LET, fr3)), eq, ['CF', 'CB'])



# ---------------------------------------------------------------- the frames of one map
PERMS3 = list(itertools.permutations(range(3)))
START = (0, ('x', 'y', 'z'))
MAP_G = (1, (1, 2, 0))          # the map: the act read backwards, the loads X Y Z to Y Z X


def fmul(g, h):
    """the frame group, the loads' places permuted and the act read backwards or not: g after h"""
    (r1, p1), (r2, p2) = g, h
    return (r1 ^ r2, tuple(p2[i] for i in p1))


def fact(g, frame):
    (r, p), (r0, loads) = g, frame
    return (r0 ^ r, tuple(loads[i] for i in p))


def fgen(gens):
    out, frontier = {(0, (0, 1, 2))}, [(0, (0, 1, 2))]
    while frontier:
        nxt = []
        for a in frontier:
            for g in gens:
                b = fmul(a, g)
                if b not in out:
                    out.add(b)
                    nxt.append(b)
        frontier = nxt
    return frozenset(out)


def triplet_holds(V, f, fr, R, frame):
    """the three parts of the triplet at a frame: read in front (r = 0) or backwards (r = 1)"""
    r, (X, Y, Z) = frame
    A, B, C = fr[X], fr[Y], fr[Z]
    q = list(itertools.product(V, repeat=4))
    if r == 0:
        g, k = (lambda u: f(A, A, u)), (lambda w: R(f(C, A, f(A, A, w)), f(A, A, f(A, B, w))))
        n = all(R(f(a, f(b, A, d), e), f(a, b, f(A, d, e))) for a, b, d, e in q)
    else:
        g, k = (lambda u: f(u, A, A)), (lambda w: R(f(f(w, A, A), A, C), f(f(w, B, A), A, A)))
        n = all(R(f(e, f(d, A, b), a), f(f(e, d, A), b, a)) for a, b, d, e in q)
    return {'tN': n, 'tM': all(R(u, v) for u in V for v in V if R(g(u), g(v))), 'tK': all(k(w) for w in V)}


def part11_frames():
    print("11. The frames of one map: of the frame group's 16 subgroups, the frames of the start under each, only the"
          " map's own (order 6) and the whole group give the law")
    global bad
    G = [(r, p) for r in (0, 1) for p in PERMS3]
    subs = sorted({fgen(gens) for k in (1, 2) for gens in itertools.combinations(G, k)}, key=len)
    z6 = fgen([MAP_G])
    assert fact(MAP_G, START) == (1, ('y', 'z', 'x')) and len(subs) == 16 and len(z6) == 6
    V = [(n, t) for n in range(1, 8, 2) for t in (T12, T13, T23)]
    frc = {c: (3, LOADS[c]) for c in LET}
    A, B, C = (1, T12), (1, T13), (1, T23)

    def moved(m):
        def f(u, c, v):
            return C if (u, c, v) == m else (u[0] + c[0] + v[0], group_act(u[1], c[1], v[1]))
        return f
    models = [("the act reads its last word", ['A', 'B', 'C'], lambda a, b, c: c, {'x': 'A', 'y': 'B', 'z': 'C'}, eq),
              ("the act reads its first word", ['A', 'B', 'C'], lambda a, b, c: a, {'x': 'A', 'y': 'B', 'z': 'C'}, eq)]
    for c in LET:
        models.append((f"[A B {c}] read as C", V, moved((A, B, frc[c])), frc, eq))
        models.append((f"[{c} A B] read as C", V, moved((frc[c], A, B)), frc, eq))
    for turn in (('F_yxxx', 'F_zyyy', 'F_xzzz'), ('F_zxxx', 'F_xyyy', 'F_yzzz')):
        fr3 = find_group(turn, 4)
        models.append((f"the group where {' '.join(turn)} hold", odd_products(list(fr3), perm_mul), group_act,
                       dict(zip(LET, fr3)), eq))
    frames = [(r, loads) for r in (0, 1) for loads in itertools.permutations(LET)]
    read = []
    for name, V_, f, fr, R in models:
        h = holds(V_, f, fr, R)
        read.append((name, h['cong'], {x: triplet_holds(V_, f, fr, R, x) for x in frames},
                     [r for r in RULES if not h[r]]))
    for H in subs:
        orbit = sorted({fact(g, START) for g in H})
        sep = next(((name, lf) for name, cg, th, lf in read
                    if cg and lf and all(all(th[x].values()) for x in orbit)), None)
        want = H == z6 or len(H) == 12
        what = 'the map' if H == z6 else 'the whole group' if len(H) == 12 else f'order {len(H)}'
        fs = ' '.join(("°" if r else "") + "".join(l) for r, l in orbit)
        ok = (sep is None) == want
        print(f"  {what}: frames {fs}: " + ("they hold the lines of `Row3_x` (Lean)" if sep is None
              else f"{sep[0]} holds them, the law's {', '.join(sep[1])} fail") + ('' if ok else '   UNEXPECTED'))
        if not ok:
            bad = 1



# ---------------------------------------------------------------- seven of the nine roles
ROLES9 = [f'{p}_{c}' for p in 'NKM' for c in LET]
SEVEN = ['N_x', 'N_y', 'N_z', 'K_y', 'K_z', 'M_y', 'M_z']


def roles_hold(V, f, fr, R):
    """the nine roles of the triplet, a part at a load read both ways: the nesting (both halves), the clause of the
    turn's frame at the load (in front and behind every word), the pull-back with the meet (in front and behind)"""
    h = holds(V, f, fr, R)
    out = {'cong': h['cong']}
    for a in LET:
        b, c = TURN_NEXT[a], TURN_NEXT[TURN_NEXT[a]]
        A, B, C = fr[a], fr[b], fr[c]
        out[f'N_{a}'] = h[f'N12_{a}'] and h[f'N23_{a}']
        out[f'K_{a}'] = (all(R(f(C, A, f(A, A, w)), f(A, A, f(A, B, w))) for w in V)
                         and all(R(f(f(w, A, A), A, C), f(f(w, B, A), A, A)) for w in V))
        out[f'M_{a}'] = (all(R(u, v) for u in V for v in V if R(f(A, A, u), f(A, A, v)))
                         and all(R(u, v) for u in V for v in V if R(f(u, A, A), f(v, A, A))))
    return out, [r for r in RULES if not h[r]]


TURN_NEXT = {'x': 'y', 'y': 'z', 'z': 'x'}


def zero_monoid(zero):
    """the free monoid on the letters with every word that has a letter of `zero` read as 0: the act the product, `R`
    equality, read on the words of at most five letters"""
    V = sorted({0 if any(c in zero for c in w) else ''.join(w)
                for n in (1, 3, 5) for w in itertools.product(LET, repeat=n)}, key=str)
    return V, (lambda a, b, c: 0 if 0 in (a, b, c) else a + b + c), {c: 0 if c in zero else c for c in LET}


def clause_relations(fr):
    """in a group (the act the product, `R` equality, every nesting and pull-back holding) the clause of the turn's
    frame at a letter reads as one relation in front (`c.aaa = aaa.b`) and one behind (`aaa.c = b.aaa`)"""
    out = {}
    for a in LET:
        b, c = TURN_NEXT[a], TURN_NEXT[TURN_NEXT[a]]
        A3 = perm_mul(perm_mul(fr[a], fr[a]), fr[a])
        out[f'KF_{a}'] = perm_mul(fr[c], A3) == perm_mul(A3, fr[b])
        out[f'KB_{a}'] = perm_mul(A3, fr[c]) == perm_mul(fr[b], A3)
    return out


@functools.lru_cache(maxsize=None)
def clause_group(want, fail):
    """letters in S_2 to S_5 where the clause relations `want` hold and `fail` fails; the first found"""
    for n in (2, 3, 4, 5):
        P = list(itertools.permutations(range(n)))
        for X, Y, Z in itertools.product(P, repeat=3):
            r = clause_relations({'x': X, 'y': Y, 'z': Z})
            if all(r[k] for k in want) and not r[fail]:
                return X, Y, Z
    return None


def part12_seven():
    print("12. Roles, a role being a part at a letter read both ways (`Seven`, Lean): the clause and the pull-back at x"
          " are theorems of the other seven and the congruence; each of the seven fails alone, and so does the"
          " congruence")
    global bad
    V = [(n, t) for n in range(1, 8, 2) for t in (T12, T13, T23)]
    frc = {c: (3, LOADS[c]) for c in LET}
    A, B, C = (1, T12), (1, T13), (1, T23)

    def moved(m):
        def f(u, c, v):
            return C if (u, c, v) == m else (u[0] + c[0] + v[0], group_act(u[1], c[1], v[1]))
        return f
    Vl = odd_products(list(LOADS.values()), perm_mul)
    block = {T12: 0, T13: 0, T23: 1}
    cases = [('cong', "the loads, R coarser (part 2)", Vl, group_act, LOADS, lambda u, v: block[u] == block[v])]
    for c in LET:
        cases.append((f'N_{c}', f"[A B {c}] read as C (part 3)", V, moved((A, B, frc[c])), frc, eq))
    for k, keep in (('y', 'z'), ('z', 'y')):
        fr3 = clause_group((f'KF_{keep}', f'KB_{keep}'), f'KF_{k}')
        cases.append((f'K_{k}', f"a group where the clause at {keep} holds both ways and the one at {k} fails",
                      odd_products(list(fr3), perm_mul), group_act, dict(zip(LET, fr3)), eq))
    for k, zero in (('M_y', 'xy'), ('M_z', 'xz')):
        V2, f2, fr2 = zero_monoid(zero)
        cases.append((k, f"the words with {' or '.join(zero)} read as 0", V2, f2, fr2, eq))
    for drop, name, V_, f, fr, R in cases:
        r, law_fails = roles_hold(V_, f, fr, R)
        fails = [k for k in ['cong'] + SEVEN if not r[k]]
        ok = fails == [drop] and law_fails
        print(f"  without {drop}: {name}: fails {', '.join(fails)}; the law's {', '.join(law_fails)}"
              f"{'' if ok else '   UNEXPECTED'}")
        if not ok:
            bad = 1


ROW = ['cong', 'N12_x', 'N23_x', 'N12_y', 'N23_y', 'N12_z', 'N23_z', 'KF_x', 'KB_y', 'KF_z', 'MB_y', 'MF_x', 'MF_z']


def row_holds(V, f, fr, R):
    """the thirteen lines of three frames of the map in a row (`Row3_x`, `Row3_z`)"""
    h = holds(V, f, fr, R)
    out = {k: h[k] for k in ROW[:7]}
    for a in LET:
        b, c = TURN_NEXT[a], TURN_NEXT[TURN_NEXT[a]]
        A, Bb, Cc = fr[a], fr[b], fr[c]
        out[f'KF_{a}'] = all(R(f(Cc, A, f(A, A, w)), f(A, A, f(A, Bb, w))) for w in V)
        out[f'KB_{a}'] = all(R(f(f(w, A, A), A, Cc), f(f(w, Bb, A), A, A)) for w in V)
        out[f'MF_{a}'] = all(R(u, v) for u in V for v in V if R(f(A, A, u), f(A, A, v)))
        out[f'MB_{a}'] = all(R(u, v) for u in V for v in V if R(f(u, A, A), f(v, A, A)))
    return out, [r for r in RULES if not h[r]]


def part13_rows():
    print("13. Three frames of the map in a row, one pull-back in front left out (`Row3_x`, `Row3_z`, twelve lines,"
          " Lean): each of the twelve fails alone; with both pull-backs in front left out the law fails")
    global bad
    V = [(n, t) for n in range(1, 8, 2) for t in (T12, T13, T23)]
    frc = {c: (3, LOADS[c]) for c in LET}
    A, B, C = (1, T12), (1, T13), (1, T23)

    def moved(m):
        def f(u, c, v):
            return C if (u, c, v) == m else (u[0] + c[0] + v[0], group_act(u[1], c[1], v[1]))
        return f
    Vl = odd_products(list(LOADS.values()), perm_mul)
    block = {T12: 0, T13: 0, T23: 1}
    W = [(i, j) for i in range(5) for j in range(5)]
    mul = lambda a, b, c: bicyclic(bicyclic(a, b), c)
    cases = [('cong', "the loads, R coarser (part 2)", Vl, group_act, LOADS, lambda u, v: block[u] == block[v])]
    for c in LET:
        cases.append((f'N12_{c}', f"[A B {c}] read as C (part 3)", V, moved((A, B, frc[c])), frc, eq))
        cases.append((f'N23_{c}', f"[{c} A B] read as C (part 3)", V, moved((frc[c], A, B)), frc, eq))
    lines = ['KF_x', 'KB_y', 'KF_z']
    groups = {k: dict(zip(LET, clause_group(tuple(x for x in lines if x != k), k))) for k in lines}
    cases.append(('MB_y', "the bicyclic monoid, x = y = z = q", W, mul, {c: (1, 0) for c in LET}, eq))
    cases.append(('MF_*', "the bicyclic monoid, x = y = z = p (part 5)", W, mul, {c: (0, 1) for c in LET}, eq))
    for keep in 'xz':
        row = [k for k in ROW if k != f"MF_{'z' if keep == 'x' else 'x'}"]
        for k, fr in groups.items():
            # a group: the act the product and `R` equality, so the congruence, the nestings and the pull-backs hold,
            # and each clause is its relation of the letters
            r = clause_relations(fr)
            fails = [x for x in row if x.startswith('K') and not r[x]]
            law_fails = [n for n, ok in clause_holds(fr).items() if not ok]
            ok = fails == [k] and law_fails
            print(f"  Row3_{keep} without {k}: a group, x y z = {' '.join(''.join(map(str, fr[c])) for c in LET)}: fails"
                  f" {', '.join(fails)}; the law's {', '.join(law_fails)}{'' if ok else '   UNEXPECTED'}")
            if not ok:
                bad = 1
        for drop, name, V_, f, fr, R in cases:
            r, law_fails = row_holds(V_, f, fr, R)
            fails = [k for k in row if not r[k]]
            want = [f'MF_{keep}'] if drop == 'MF_*' else [drop]
            ok = fails == want and law_fails
            print(f"  Row3_{keep} without {want[0]}: {name}: fails {', '.join(fails)}; the law's {', '.join(law_fails)}"
                  f"{'' if ok else '   UNEXPECTED'}")
            if not ok:
                bad = 1


NINE = ['cong', 'N12_x', 'N23_x', 'N12_y', 'N23_y', 'N12_z', 'N23_z', 'F_zxxx', 'F_zyyy', 'F_yzzz', 'MF_x', 'MB_y']


def nine_holds(V, f, fr, R):
    """the twelve lines of `Nine`: the law's rules, the pull-backs with the meet in front along `xx`, behind along `yy`"""
    h = holds(V, f, fr, R)
    out = {k: h[k] for k in NINE[:10]}
    X, Y = fr['x'], fr['y']
    pm = lambda g: all(R(u, v) for s_ in V for u in V if R(s_, g(u)) for v in V if R(s_, g(v)))
    out['MF_x'] = pm(lambda u: f(X, X, u))
    out['MB_y'] = pm(lambda u: f(u, Y, Y))
    return out, [r for r in RULES if not h[r]]


def part14_nine():
    print("14. The centre and the load triplet written in front at three frames (`Nine`, twelve lines, Lean): each of the"
          " twelve fails alone")
    global bad
    V = [(n, t) for n in range(1, 8, 2) for t in (T12, T13, T23)]
    frc = {c: (3, LOADS[c]) for c in LET}
    A, B, C = (1, T12), (1, T13), (1, T23)

    def moved(m):
        def f(u, c, v):
            return C if (u, c, v) == m else (u[0] + c[0] + v[0], group_act(u[1], c[1], v[1]))
        return f
    Vl = odd_products(list(LOADS.values()), perm_mul)
    block = {T12: 0, T13: 0, T23: 1}
    W = [(i, j) for i in range(5) for j in range(5)]
    mul = lambda a, b, c: bicyclic(bicyclic(a, b), c)
    cases = [('cong', "the loads, R coarser (part 2)", Vl, group_act, LOADS, lambda u, v: block[u] == block[v])]
    for c in LET:
        cases.append((f'N12_{c}', f"[A B {c}] read as C (part 3)", V, moved((A, B, frc[c])), frc, eq))
        cases.append((f'N23_{c}', f"[{c} A B] read as C (part 3)", V, moved((frc[c], A, B)), frc, eq))
    cases.append(('MF_x', "the bicyclic monoid, x = y = z = p (part 5)", W, mul, {c: (0, 1) for c in LET}, eq))
    cases.append(('MB_y', "the bicyclic monoid, x = y = z = q", W, mul, {c: (1, 0) for c in LET}, eq))
    # in a group the clause z.yyy ~ yyy.x and the clause behind w.yyy.x ~ w.z.yyy are one relation, `KB_y`
    rel = {'F_zxxx': 'KF_x', 'F_zyyy': 'KB_y', 'F_yzzz': 'KF_z'}
    for k, kk in rel.items():
        fr = dict(zip(LET, clause_group(tuple(v for v in rel.values() if v != kk), kk)))
        cases.append((k, f"a group, the act the product, x y z = {' '.join(''.join(map(str, fr[c])) for c in LET)}",
                      odd_products([fr[c] for c in LET], perm_mul), group_act, fr, eq))
    for drop, name, V_, f, fr, R in cases:
        r, law_fails = nine_holds(V_, f, fr, R)
        fails = [k for k in NINE if not r[k]]
        ok = fails == [drop] and law_fails
        print(f"  Nine without {drop}: {name}: fails {', '.join(fails)}; the law's {', '.join(law_fails)}"
              f"{'' if ok else '   UNEXPECTED'}")
        if not ok:
            bad = 1


# ---------------------------------------------------------------- the bounded closure on the sets of thirteen
def closure(clauses, fronts, backs, N):
    """the ties of closed strings of odd length at most N: the clauses in front of at least one letter, anywhere, and
    the pull-backs along a doubled letter in front (`fronts`) and behind (`backs`); a union-find on the strings"""
    strs = [s for n in range(1, N + 1, 2) for s in itertools.product(LET, repeat=n)]
    parent = {s: s for s in strs}

    def find(s):
        r = s
        while parent[r] != r:
            r = parent[r]
        while parent[s] != r:
            parent[s], s = r, parent[s]
        return r

    def union(a, b):
        ra, rb = find(a), find(b)
        if ra != rb:
            parent[ra] = rb

    def place(s, t, k_min):
        k = len(s)
        for m in range(k + k_min, N + 1, 2):
            for i in range(m - k - k_min + 1):
                for pre in itertools.product(LET, repeat=i):
                    for suf in itertools.product(LET, repeat=m - k - i):
                        union(pre + s + suf, pre + t + suf)
    for b, a, c in clauses:
        place((b, a, a, a), (a, a, a, c), 1)
    while True:
        new = []
        for n in range(N - 2, 0, -2):
            for side, cs in (('F', fronts), ('B', backs)):
                for c in cs:
                    seen = {}
                    for rest in itertools.product(LET, repeat=n):
                        r = find((c, c) + rest if side == 'F' else rest + (c, c))
                        if r not in seen:
                            seen[r] = rest
                        elif find(seen[r]) != find(rest):
                            union(seen[r], rest)
                            new.append((seen[r], rest))
        if not new:
            return find
        for s, t in new:
            place(s, t, 0)


def classify(N=9):
    print(f"9. The 180 sets of thirteen (three clauses, a pull-back in front at a, behind at b), by the bounded closure "
          f"to length {N} [computed]")
    full = closure(CLAUSES, ['x'], ['y'], N)
    counts = lambda find: [len({find(s) for s in itertools.product(LET, repeat=n)}) for n in range(1, N + 1, 2)]
    want = counts(full)
    good = []
    for T in itertools.combinations(CLAUSES, 3):
        for a, b in itertools.product(LET, repeat=2):
            find = closure(T, [a], [b], N)
            # sufficient for the law, as E13 is written: each clause read behind the pull-back's letter in front,
            # and the squares in front of a and behind b
            ok = all(find((a, bb, aa, aa, aa)) == find((a, aa, aa, aa, cc)) for bb, aa, cc in CLAUSES)
            ok = ok and all(find((a,) * 7) == find((a,) + (c,) * 6) and find((b,) * 7) == find((c,) * 6 + (b,))
                            for c in LET)
            if ok:
                assert counts(find) == want
                good.append((tuple(CNAME[t] for t in T), a, b))
    print(f"  the law's classes to length {N}: {want}; sets that give the clauses and the squares: {len(good)}")
    turns = (('F_yxxx', 'F_zyyy', 'F_xzzz'), ('F_zxxx', 'F_xyyy', 'F_yzzz'))
    allsets = {(tuple(CNAME[t] for t in T), a, b) for T in itertools.combinations(CLAUSES, 3)
               for a, b in itertools.product(LET, repeat=2)}
    one = {k for k in allsets if k[1] == k[2]}
    turn = {k for k in allsets if k[0] in turns and k[1] != k[2]}
    rees_sets = {(T, a, b) for T, a, b, _, _ in REES}
    parts = [len(good), len(one), len(turn), len(rees_sets)]
    ok = set(good) | one | turn | rees_sets == allsets and sum(parts) == 180 and len(good) == 90
    print(f"  the 180: {parts[0]} give the law, {parts[1]} at one letter (part 6), {parts[2]} with the clauses of one turn"
          f" (part 6), {parts[3]} in a Rees quotient (part 7){'' if ok else '   UNEXPECTED'}")
    # the exchanges: read backwards, then two letters swapped. A clause b.aaa ~ aaa.c, read as a relation of the
    # letters, goes to c.aaa ~ aaa.b, then each letter to its image; undo at a goes to odnu at the image of a
    kept = set()
    for sw in (('x', 'y'), ('y', 'z'), ('x', 'z')):
        t = {sw[0]: sw[1], sw[1]: sw[0], third(*sw): third(*sw)}
        for T, a, b in good:
            img = sorted(CNAME[(t[c], t[aa], t[bb])] for bb, aa, c in (CPARTS[n] for n in T))
            if img == sorted(T) and t[a] == b:
                kept.add((T, a, b))
    e13 = [('z', 'x', 'y'), ('x', 'y', 'z'), ('x', 'z', 'y')]
    orbit = set()
    for q in itertools.permutations(LET):
        pm_ = dict(zip(LET, q))
        orbit.add((tuple(sorted((CNAME[(pm_[b], pm_[a], pm_[c])] for b, a, c in e13), key=ORDER.index)),
                   pm_['x'], pm_['y']))
    ok2 = kept == orbit
    print(f"  kept by an exchange: {len(kept)} sets, the relabellings of E13 (z.xxx x.yyy x.zzz, undo at x, odnu at y)"
          f"{'' if ok2 else '   UNEXPECTED'}")
    if not (ok and ok2):
        global bad
        bad = 1
    return good


if __name__ == '__main__':
    part1_meet()
    part2_cong()
    part3_nestings()
    part4_clauses()
    part5_pullbacks()
    part6_thirteens()
    part7_rees()
    part8_ten()
    part10_onethree()
    part11_frames()
    part12_seven()
    part13_rows()
    part14_nine()
    if '--classify' in sys.argv:
        classify()
    print("FLOOR: ALL GOOD" if not bad else "FLOOR: FAILED")
    sys.exit(bad)
