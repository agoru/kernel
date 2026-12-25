#!/usr/bin/env python3
"""Write CubeTurns.lean: over the eleven lines, the cube against the turn, as chains of the
exchanges and the laps inside words, with the chain engine of `results/src/shells/chainlib.py` and the laps of CubeClosings
(`lapx_pq`: p q^6 a w ~ q^6 p a w; `lap_qr`: q^6 w ~ r^6 w). Each family is stated at every member of its permutation
family.
  rev_rpq    (chain): the cube of r reverses the turn p^3 q^3:  r^3 p^3 q^3 a w ~ q^3 p^3 r^3 a w.
  revd_rpq   (chain): the same at the half twist r^9:          r^9 p^3 q^3 a w ~ q^3 p^3 r^9 a w.
  keep_pq    (chain): the cubing keeps the turn, up to two laps:  p^9 q^9 w ~ p^3 q^3 p^12 w.
  comm_pq_r  (chain): the cubing of "turn . step ~ step . turn":  p^9 q^9 r^6 w ~ r^6 p^9 q^9 w.
  sc35_qr, sc55_qr (chains, q != r): q^15 a w ~ q^3 r^12 a w and q^25 a w ~ q r^24 a w, the lap lap_qr two or
             four times.
Usage: python3 -I gen_turns.py OUT.lean"""
import itertools, os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'shells'))
sys.path.insert(0, os.path.join(HERE, '..', 'common'))
import chainlib as C  # noqa: E402
from chainlib import R, TR, run, path, Rule, RULES, LET, SIG, ARGS  # noqa: E402
from closed import close_exchanges  # noqa: E402
sys.path.insert(0, os.path.join(HERE, '..', '..', '..'))   # relabel.py, for the generators of lean/
from relabel import relabel, priors_of, EARLIER  # noqa: E402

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

# the cube of r reverses the turn p^3 q^3
for r, p, q in itertools.permutations(LET):
    s = [r] * 3 + [p] * 3 + [q] * 3 + ['a', 'w']
    t = [q] * 3 + [p] * 3 + [r] * 3 + ['a', 'w']
    s2, pr = run(s, path(s, t, EX, depth=8))
    assert s2 == t
    thm(f'rev_{r}{p}{q}', ' (a w : Word)', f'K {R(s)} {R(t)}', pr,
        f'the cube of {r} reverses the turn {p}^3 {q}^3: {r}^3 {p}^3 {q}^3 a w ~ {q}^3 {p}^3 {r}^3 a w')

# the half twist r^9 reverses the turn: r^9 p^3 q^3 -> r^3 p^3 q^3 r^6 (laps) -> q^3 p^3 r^3 r^6 (exchanges)
for r, p, q in itertools.permutations(LET):
    s = [r] * 9 + [p] * 3 + [q] * 3 + ['a', 'w']
    m1 = [r] * 3 + [p] * 3 + [q] * 3 + [r] * 6 + ['a', 'w']
    t = [q] * 3 + [p] * 3 + [r] * 9 + ['a', 'w']
    s2, pr = run(s, path(s, m1, [f'lapx_{p}{r}', f'lapx_{q}{r}'], depth=8) + path(m1, t, EX, depth=8))
    assert s2 == t
    thm(f'revd_{r}{p}{q}', ' (a w : Word)', f'K {R(s)} {R(t)}', pr,
        f'the half twist {r}^9 reverses the turn {p}^3 {q}^3: {r}^9 {p}^3 {q}^3 a w ~ {q}^3 {p}^3 {r}^9 a w')

# the cubing keeps the turn, up to two laps
for p, q in itertools.permutations(LET, 2):
    s = [p] * 9 + [q] * 9 + ['w']
    t = [p] * 3 + [q] * 3 + [p] * 12 + ['w']
    s2, pr = run(s, path(s, t, [f'lapx_{q}{p}', f'lap_{q}{p}'], depth=8))
    assert s2 == t
    thm(f'keep_{p}{q}', ' (w : Word)', f'K {R(s)} {R(t)}', pr,
        f'the cubing keeps the turn {p}^3 {q}^3 up to two laps: {p}^9 {q}^9 w ~ {p}^3 {q}^3 {p}^12 w')

# the cubing of "turn . step ~ step . turn"
for p, q in itertools.permutations(LET, 2):
    for r in LET:
        s = [p] * 9 + [q] * 9 + [r] * 6 + ['w']
        t = [r] * 6 + [p] * 9 + [q] * 9 + ['w']
        s2, pr = run(s, path(s, t, [f'lapx_{l}{r}' for l in (p, q) if l != r], depth=14))
        assert s2 == t
        thm(f'comm_{p}{q}_{r}', ' (w : Word)', f'K {R(s)} {R(t)}', pr,
            f'the cubing of turn . step ~ step . turn ({p}^3 {q}^3 against {r}^2): '
            f'{p}^9 {q}^9 {r}^6 w ~ {r}^6 {p}^9 {q}^9 w')

# the scalings s_3 s_5 = s_15 and s_5 s_5 = s_25 at a letter q, the laps of another letter r in place of q's: the lap
# lap_qr of CubeClosings, applied two or four times behind q^3 or q (at each ordered pair q, r of two letters)
for q, r in itertools.permutations(LET, 2):
    for nm, k, j, doc in (('sc35', 15, 3, 's_3 after s_5'), ('sc55', 25, 1, 's_5 after s_5')):
        s = [q] * k + ['a', 'w']
        t = [q] * j + [r] * (k - j) + ['a', 'w']
        s2, pr = run(s, [(f'lap_{q}{r}', j + 6 * i, False) for i in range((k - j) // 6)])
        assert s2 == t, (s2, t)
        thm(f'{nm}_{q}{r}', ' (a w : Word)', f'K {R(s)} {R(t)}', pr,
            f'{doc} at {q}, with the laps of {r}: {q}^{k} a w ~ {q}^{j} {r}^{k - j} a w')

head = '''module

prelude
public import Base6
public import CubeClosings

/-! The cube against the turn, over the eleven lines (`results/src/turns/gen_turns.py`). The cube of a
letter reverses the turn `p^3 q^3` (`rev_*`), and so does the half twist `r^9` (`revd_*`); the cubing keeps the turn up
to two laps (`keep_*`) and takes the tie of the turn and the step `r^2` to a chain (`comm_*`); the scalings `s_15` and
`s_25` at a letter `q` with the laps of a letter `r` (`sc35_qr`, `sc55_qr`, the lap `lap_qr` of `CubeClosings` two or
four times). All chains, each a path of the exchanges and of the laps of `CubeClosings` inside words, each family at
every member of its permutation family. No axiom, no `Init`. -/

set_option linter.unusedVariables false

@[expose] public section

namespace Tristar3
namespace CubeTurns

'''
text = head + '\n'.join(out) + '\nend CubeTurns\nend Tristar3\n' + ''.join(
    f'#print axioms Tristar3.CubeTurns.{n}\n' for n in names)
text = relabel(close_exchanges(text), priors_of(*EARLIER))[0]
open(sys.argv[1], 'w', encoding='utf-8').write(text)
print(f'CubeTurns.lean: {len(names)} declarations')
