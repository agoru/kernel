#!/usr/bin/env python3
"""Write LinearLevels.lean: over the eleven lines, the six cube clauses at the level
(x^m, y^m, z^m), b^m (a^m)^3 w ~ (a^m)^3 c^m w in front of every word w, at each odd m of the list below, by derivations
whose size grows linearly in m. Each step rewrites the head of a word, with a lemma in front of every word, or puts a
pair of letters in front of both sides of a tie (`Base6.c3_of`); no step reaches into a word. With m = 2k + 1 and
a^(3m) = a^(6k) a^3:
  (B) b^m a^(3m) w ~ b^(6k) b^m a^3 w: the tie D_j, b a^(6j) a^3 w ~ b b^(6j) a^3 w, is built for j = 0 .. k, each from
      the one before by a^6 put in front (three pairs), the lap of a crossing b at the head of the left side (lapx_ba,
      read backwards) and the lap a^6 ~ b^6 at the head of the right side (lap_ab); then b^(2k) in front (k pairs);
  (C) b^m a^3 w ~ a^3 c^m w: E_i, b^i a^3 w ~ a^3 c^i w, for odd i, E_1 the exchange e_bac and E_(i+2) from E_i by b b in
      front and the two exchanges b b a^3 u w ~ a^3 c c u w at the head (pass2_bac); then b^(6k) in front (3k pairs);
  (D) b^(6k) V ~ a^(6k) V, V = a^3 c^m w: F_j from F_(j-1) by b^6 in front and the lap b^6 ~ a^6 at the head;
  the nested words of the statement are brought to the strings and back by the rebracketing of the chain engine.
Every step is a lemma of bounded size, and there are O(m) of them, so written as a tree, each lemma unfolded at each of
its uses, the derivation has size O(m) (the size of each lemma at a word variable does not depend on the word put in
its place). pass2_bac (chain): b b a^3 u w ~ a^3 c c u w, at each of the six (b, a, c), its path found by the chain
engine's bounded search over the exchanges (depth 4) and checked by Lean, no term depending on the search.
At m = 3 and m = 5 the statements are those of ThmEN.cube_e* and Spine.Kernel.colour_F_* (m = 3) and of ThmEN.fifth_e*
and Spine.Kernel.lv5F_* (m = 5), proved there by other derivations; here they are the first members of the family.
Usage: python3 -I gen_linear.py OUT.lean"""
import itertools, os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'shells'))
sys.path.insert(0, os.path.join(HERE, '..', 'common'))
import chainlib as C  # noqa: E402
from chainlib import R, TR, SY, RF, C3, flat, run, path, direct, Rule, RULES, LET, SIG, ARGS  # noqa: E402
from closed import close_exchanges  # noqa: E402

LEVELS = (3, 5, 7, 9, 11, 13, 15, 17, 19, 21)
out, names = [], []
C.CAN2 = lambda a, c, p: f'(CubeClosings.cancel_2 carry pullF pullB meet nest {a} {c} _ _ {p})'


def thm(name, binders, stmt, proof, doc):
    out.append(f'/-- {doc} -/\ntheorem {name} {SIG}{binders} :\n    {stmt} :=\n  {proof}\n')
    names.append(name)


# the laps of CubeClosings as rules of the engine
for p, q in itertools.permutations(LET, 2):
    nm = f'lapx_{p}{q}'
    RULES[nm] = Rule(nm, [p] + [q] * 6, [q] * 6 + [p],
                     (lambda nm: lambda a, w: f'(CubeClosings.{nm} {ARGS} {a} {w})')(nm), wild=True)
    nm = f'lap_{p}{q}'
    RULES[nm] = Rule(nm, [p] * 6, [q] * 6, (lambda nm: lambda w: f'(CubeClosings.{nm} {ARGS} {w})')(nm))
EX = [f'e{p}{q}{r}' for p, q, r in itertools.permutations(LET)]

# pass2_bac: b b a^3 w ~ a^3 c c w, the exchange e_bac twice
for b, a, c in itertools.permutations(LET):
    s = [b, b, a, a, a, 'u', 'w']
    t = [a, a, a, c, c, 'u', 'w']
    s2, pr = run(s, path(s, t, EX, depth=4))
    assert s2 == t
    nm = f'pass2_{b}{a}{c}'
    thm(nm, ' (u w : Word)', f'K {R(s)} {R(t)}', pr,
        f'two letters {b} pass the cube of {a}: {b} {b} {a}^3 u w ~ {a}^3 {c} {c} u w')
    RULES[nm] = Rule(nm, [b, b, a, a, a], [a, a, a, c, c],
                     (lambda nm: lambda u, w: f'({nm} {ARGS} {u} {w})')(nm), wild=True)


def head(s, nm, rev=False):
    """the rule nm at the head of the string s, read backwards when rev: (the new string, the proof)"""
    t, p = direct(list(s), RULES[nm], 0, rev)
    return t, p


def front(pairs, p):
    """the tie p with the letters of `pairs` (a string of even length) put in front of both sides"""
    for i in range(len(pairs) - 2, -1, -2):
        p = C3(pairs[i], pairs[i + 1], p)
    return p


def level(b, a, c, m):
    """the proof of K R(b^m a^(3m) w) R(a^(3m) c^m w), linear in m"""
    k = (m - 1) // 2
    w = ['w']
    # (B)
    D = RF(R([b] + [a] * 3 + w))
    for j in range(k):
        s = [b] + [a] * (6 * (j + 1)) + [a] * 3 + w
        t1, left = head(s, f'lapx_{b}{a}')                       # b a^6 X ~ a^6 b X
        assert t1 == [a] * 6 + [b] + [a] * (6 * j) + [a] * 3 + w
        mid = front([a] * 6, D)                                   # a^6 b a^6j a^3 w ~ a^6 b b^6j a^3 w
        s2 = [a] * 6 + [b] + [b] * (6 * j) + [a] * 3 + w
        t2, right = head(s2, f'lap_{a}{b}')                       # a^6 X ~ b^6 X
        assert t2 == [b] * 6 + [b] + [b] * (6 * j) + [a] * 3 + w
        D = TR(left, TR(mid, right))
    PB = front([b] * (2 * k), D)               # b^m a^(3m) w ~ b^(6k) b^m a^3 w
    # (C)
    _, E = head([b] + [a] * 3 + w, f'e{b}{a}{c}')
    for i in range(1, m, 2):
        s = [b, b] + [a] * 3 + [c] * i + w
        t, h = head(s, f'pass2_{b}{a}{c}')
        assert t == [a] * 3 + [c] * (i + 2) + w
        E = TR(front([b, b], E), h)
    PC = front([b] * (6 * k), E)               # b^(6k) b^m a^3 w ~ b^(6k) a^3 c^m w
    # (D)
    V = [a] * 3 + [c] * m + w
    Fp = RF(R(V))
    for j in range(k):
        s = [b] * 6 + [a] * (6 * j) + V
        t, h = head(s, f'lap_{b}{a}')
        assert t == [a] * 6 + [a] * (6 * j) + V
        Fp = TR(front([b] * 6, Fp), h)
    return TR(PB, TR(PC, Fp))


for m in LEVELS:
    for b, a, c in itertools.permutations(LET):
        Bm, Am, Cm = [b] * m, [a] * m, [c] * m
        lhs = f'(tri {R(Bm)} {R(Am)} (tri {R(Am)} {R(Am)} w))'
        rhs = f'(tri {R(Am)} {R(Am)} (tri {R(Am)} {R(Cm)} w))'
        lflat = TR(C3(R(Bm), R(Am), flat(Am, Am, ['w'])), flat(Bm, Am, Am + Am + ['w']))
        rflat = TR(C3(R(Am), R(Am), flat(Am, Cm, ['w'])), flat(Am, Am, Am + Cm + ['w']))
        proof = TR(lflat, TR(level(b, a, c, m), SY(rflat)))
        thm(f'lvl{m}_{b}{a}', ' (w : Word)', f'K {lhs} {rhs}', proof,
            f'the clause at {b}, {a} at the level m = {m}: {b}^{m} ({a}^{m})^3 w ~ ({a}^{m})^3 {c}^{m} w, '
            f'in a number of steps linear in m')

head_text = '''module

prelude
public import Base6
public import CubeClosings

/-! The cube clauses at the level `(x^m, y^m, z^m)`, over the eleven lines
(`results/src/levels/gen_linear.py`): `b^m (a^m)^3 w ~ (a^m)^3 c^m w` in front of every word, at each odd `m` from 3 to
21 and each of the six clauses (`lvl{m}_{b}{a}`), each by a derivation whose number of steps grows linearly in `m`: the
power `a^(3m)` is `a^(6k) a^3`, its laps become laps of `b` behind one `b` and are brought in front, the `m` letters `b`
cross the one cube `a^3` two at a time (`pass2_{b}{a}{c}`), and the laps of `b` become laps of `a` again; every step
rewrites the head of a word or puts a pair of letters in front of both sides of a tie. All chains, each family at every
member of its permutation family; `pass2_{b}{a}{c}` is a path found by the engine's bounded search, which Lean checks.
At m = 3 and m = 5 the statements are those of `ThmEN.cube_e*` and `Spine.Kernel.colour_F_*`, and of `ThmEN.fifth_e*`
and `Spine.Kernel.lv5F_*`, proved there by other derivations. No axiom, no `Init`. -/

set_option linter.unusedVariables false

@[expose] public section

namespace Tristar3
namespace LinearLevels

'''
text = head_text + '\n'.join(out) + '\nend LinearLevels\nend Tristar3\n' + ''.join(
    f'#print axioms Tristar3.LinearLevels.{n}\n' for n in names)
text = close_exchanges(text)
open(sys.argv[1], 'w', encoding='utf-8').write(text)
print(f'LinearLevels.lean: {len(names)} declarations')
