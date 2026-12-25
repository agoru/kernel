#!/usr/bin/env python3
"""Write TurnHosts.lean and CubeShadows.lean: over the eleven lines, chains of the exchanges and the
laps inside words, with the chain engine of `results/src/shells/chainlib.py` and the laps of CubeClosings (`lap_pq`:
p^6 w ~ q^6 w). Each family is stated at every member of its permutation family. Thirteen members restate chains
already in the kernel, each named in its docstring: `zzz_*` the `Spine.Kernel.hub9_*`, `braid_*` the
`Spine.Kernel.braid_*` (three with their sides swapped) and `Layout.braid_cubes`, `eng_TF` `Layout.turn_a4_a0`.
TurnHosts.lean, the turn against the steps, and the two engines (read through the tree of the amalgam, a metatheorem and
not a tie, `host_*` is the turn of a TriStar carrying its three hosts round):
  host_pq_r  (chain): the turn p^3 q^3 carries the step of r to the step of the next letter, p -> q -> s -> p (s the
             third letter):  p^3 q^3 r^2 w ~ n(r)^2 p^3 q^3 w.
  eng_pq     (chain): the cube of p carries the engine p^3 q^3 p^2 to q^3 p^3 p^2:  p^3 p^3 q^3 p^2 a w ~ q^3 p^3 p^2 p^3 a w.
CubeShadows.lean, named ties at the frame of the cubes, each the image of a tie apart at the letters (a separation in
Q6, not a theorem):
  zzz_pq     (chain): the image of p q p ~ r r r, r the third letter:  p^3 q^3 p^3 a w ~ r^9 a w.
  braid_pq   (chain): the braid at the cubes, the image of p q p ~ q p q:  p^3 q^3 p^3 a w ~ q^3 p^3 q^3 a w.
  y5_pq      (chain): the image of p p q p p ~ q^5:  p^6 q^3 p^6 a w ~ q^15 a w.
  gstar_pq   (chain): the image of p^2 q^2 ~ q^2 p^2:  p^6 q^6 w ~ q^6 p^6 w.
  p54_pq     (chain): the image of (P54), p^2 q^2 r^2 ~ p^6:  p^6 q^6 r^6 w ~ p^18 w.
  p162_pq    (chain): the image of (P162), R p^2 R p^4 ~ p^2 R p^4 R, R = p^3 q^3:  R' p^6 R' p^12 w ~ p^6 R' p^12 R' w,
             R' = p^9 q^9.
Usage: python3 -I gen_orbits.py OUTDIR"""
import itertools, os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'shells'))
sys.path.insert(0, os.path.join(HERE, '..', 'common'))
import chainlib as C  # noqa: E402
from chainlib import R, run, path, Rule, RULES, LET, SIG, ARGS  # noqa: E402
from closed import close_exchanges  # noqa: E402
sys.path.insert(0, os.path.join(HERE, '..', '..', '..'))   # relabel.py, for the generators of lean/
from relabel import relabel, priors_of, EARLIER  # noqa: E402

C.CAN2 = lambda a, c, p: f'(CubeClosings.cancel_2 carry pullF pullB meet nest {a} {c} _ _ {p})'
for p, q in itertools.permutations(LET, 2):
    nm = f'lap_{p}{q}'
    RULES[nm] = Rule(nm, [p] * 6, [q] * 6, (lambda nm: lambda w: f'(CubeClosings.{nm} {ARGS} {w})')(nm))
EX = [f'e{p}{q}{r}' for p, q, r in itertools.permutations(LET)]
LAP = [f'lap_{p}{q}' for p, q in itertools.permutations(LET, 2)]


def third(a, b):
    return next(c for c in LET if c not in (a, b))


XYZ = {'T': 'x', 'F': 'y', 'B': 'z'}
BRAID = {('T', 'F'): 'xy', ('F', 'B'): 'yz', ('B', 'T'): 'zx'}


def restates_braid(p, q):
    """the kernel's chains with the statement of braid_pq: Spine.Kernel.braid_xy, braid_yz, braid_zx, read with their
    sides swapped for the other three pairs, and Layout.braid_cubes at the pair (F, T), with its sides swapped at (T, F)"""
    if (p, q) in BRAID:
        out = [f'`Spine.Kernel.braid_{BRAID[(p, q)]}`']
    else:
        out = [f'`Spine.Kernel.braid_{BRAID[(q, p)]}` with its sides swapped']
    if (p, q) == ('F', 'T'): out.append('`Layout.braid_cubes`')
    if (p, q) == ('T', 'F'): out.append('`Layout.braid_cubes` with its sides swapped')
    return ' and '.join(out)


def S(*parts):
    out = []
    for ch, n in parts:
        out += [ch] * n
    return out


class File:
    def __init__(self, name, doc):
        self.name, self.doc, self.out, self.names = name, doc, [], []

    def thm(self, name, binders, s, t, proof, doc):
        self.out.append(f'/-- {doc} -/\ntheorem {name} {SIG}{binders} :\n    K {R(s)} {R(t)} :=\n  {proof}\n')
        self.names.append(name)

    def text(self, imports):
        head = (f'module\n\nprelude\n{imports}\n/-! {self.doc} -/\n\nset_option linter.unusedVariables false\n\n'
                f'@[expose] public section\n\nnamespace Tristar3\nnamespace {self.name}\n\n')
        t = head + '\n'.join(self.out) + f'\nend {self.name}\nend Tristar3\n' + ''.join(
            f'#print axioms Tristar3.{self.name}.{n}\n' for n in self.names)
        return close_exchanges(t)


def prove(s, t, names, depth):
    s2, pr = run(s, path(s, t, names, depth=depth))
    assert s2 == t, (s2, t)
    return pr


TH = File('TurnHosts', 'The turn against the steps, and the two engines, over the eleven lines '
          '(`results/src/orbits/gen_orbits.py`). The turn `p^3 q^3` carries the step `r^2` of each '
          'letter to the step of the next letter of the cycle `p -> q -> s -> p` (`host_*`); read through the tree of '
          'the amalgam (a metatheorem, not a tie), this is the turn of a TriStar carrying its three hosts round. The cube '
          'of `p` carries the engine `p^3 q^3 p^2` to `q^3 p^3 p^2` (`eng_*`; `eng_TF` restates `Layout.turn_a4_a0`). '
          'All chains, each a path of the exchanges and of the laps of `CubeClosings` inside words, each family at every '
          'member of its permutation family. That the three steps are different, and that the engine has infinite order, '
          'are computed in Q6, not theorems. No axiom, no `Init`.')
for p, q in itertools.permutations(LET, 2):
    s_ = third(p, q)
    nxt = {p: q, q: s_, s_: p}
    for r in (p, q, s_):
        s = S((p, 3), (q, 3), (r, 2)) + ['w']
        t = S((nxt[r], 2), (p, 3), (q, 3)) + ['w']
        TH.thm(f'host_{p}{q}_{r}', ' (w : Word)', s, t, prove(s, t, EX, 8),
               f'the turn {p}^3 {q}^3 carries the step of {r} to the step of {nxt[r]}: '
               f'{p}^3 {q}^3 {r}^2 w ~ {nxt[r]}^2 {p}^3 {q}^3 w')
for p, q in itertools.permutations(LET, 2):
    s = S((p, 3), (p, 3), (q, 3), (p, 2)) + ['a', 'w']
    t = S((q, 3), (p, 3), (p, 2), (p, 3)) + ['a', 'w']
    TH.thm(f'eng_{p}{q}', ' (a w : Word)', s, t, prove(s, t, LAP, 6),
           f'the cube of {p} carries the engine {p}^3 {q}^3 {p}^2 to {q}^3 {p}^3 {p}^2: '
           f'{p}^3 {p}^3 {q}^3 {p}^2 a w ~ {q}^3 {p}^3 {p}^2 {p}^3 a w'
           + (' (restates `Layout.turn_a4_a0`)' if (p, q) == ('T', 'F') else ''))

CS = File('CubeShadows', 'Named ties at the frame of the cubes, over the eleven lines '
          '(`results/src/orbits/gen_orbits.py`): each tie below is the image under the cube level, every letter '
          'to its cube, of a tie apart at the letters (a separation in Q6, not a theorem): `p q p ~ r r r` (`zzz_*`), '
          'the braid `p q p ~ q p q` (`braid_*`), `p p q p p ~ q^5` (`y5_*`), (G*) `p^2 q^2 ~ q^2 p^2` (`gstar_*`), '
          '(P54) `p^2 q^2 r^2 ~ p^6` (`p54_*`) and (P162) `R p^2 R p^4 ~ p^2 R p^4 R` with `R = p^3 q^3` (`p162_*`). '
          'All chains, each a path of the exchanges and of the laps of `CubeClosings` inside words, each family at every '
          'member of its permutation family. The members of `zzz_*` and `braid_*` restate chains of the kernel, named in '
          'their docstrings; in `braid_*` and `gstar_*` three members are the other three with their sides swapped. No '
          'axiom, no `Init`.')
for p, q in itertools.permutations(LET, 2):
    r = third(p, q)
    # p^3 q^3 p^3 -> (exchanges) p^3 p^3 r^3 = p^6 r^3 -> (lap) r^6 r^3
    s = S((p, 3), (q, 3), (p, 3)) + ['a', 'w']
    m = S((p, 6), (r, 3)) + ['a', 'w']
    t = S((r, 9)) + ['a', 'w']
    s2, pr = run(s, path(s, m, EX, 8) + [(f'lap_{p}{r}', 0, False)])
    assert s2 == t
    CS.thm(f'zzz_{p}{q}', ' (a w : Word)', s, t, pr,
           f'the image of {p} {q} {p} ~ {r} {r} {r} at the cubes: {p}^3 {q}^3 {p}^3 a w ~ {r}^9 a w (restates '
           f'`Spine.Kernel.hub9_{XYZ[p] * 3}{XYZ[q] * 3}{XYZ[p] * 3}`)')
for p, q in itertools.permutations(LET, 2):
    r = third(p, q)
    s = S((p, 3), (q, 3), (p, 3)) + ['a', 'w']
    t = S((q, 3), (p, 3), (q, 3)) + ['a', 'w']
    m1 = S((p, 6), (r, 3)) + ['a', 'w']
    m2 = S((q, 6), (r, 3)) + ['a', 'w']
    s2, pr = run(s, path(s, m1, EX, 8) + [(f'lap_{p}{q}', 0, False)] + path(m2, t, EX, 8))
    assert s2 == t
    CS.thm(f'braid_{p}{q}', ' (a w : Word)', s, t, pr,
           f'the braid at the cubes, the image of {p} {q} {p} ~ {q} {p} {q}: '
           f'{p}^3 {q}^3 {p}^3 a w ~ {q}^3 {p}^3 {q}^3 a w (restates {restates_braid(p, q)})')
for p, q in itertools.permutations(LET, 2):
    # p^6 q^3 p^6 -> (lap) q^6 q^3 p^6 -> (lap at 9) q^9 q^6 = q^15
    s = S((p, 6), (q, 3), (p, 6)) + ['a', 'w']
    t = S((q, 15)) + ['a', 'w']
    s2, pr = run(s, [(f'lap_{p}{q}', 0, False), (f'lap_{p}{q}', 9, False)])
    assert s2 == t
    CS.thm(f'y5_{p}{q}', ' (a w : Word)', s, t, pr,
           f'the image of {p} {p} {q} {p} {p} ~ {q}^5 at the cubes: {p}^6 {q}^3 {p}^6 a w ~ {q}^15 a w')
for p, q in itertools.permutations(LET, 2):
    # p^6 q^6 -> (lap, lap) q^6 p^6 by renaming: p^6 -> q^6 at 0, q^6 -> p^6 at 6
    s = S((p, 6), (q, 6)) + ['w']
    t = S((q, 6), (p, 6)) + ['w']
    s2, pr = run(s, [(f'lap_{p}{q}', 0, False), (f'lap_{q}{p}', 6, False)])
    assert s2 == t
    CS.thm(f'gstar_{p}{q}', ' (w : Word)', s, t, pr,
           f'the image of {p}^2 {q}^2 ~ {q}^2 {p}^2 at the cubes: {p}^6 {q}^6 w ~ {q}^6 {p}^6 w')
for p, q in itertools.permutations(LET, 2):
    r = third(p, q)
    s = S((p, 6), (q, 6), (r, 6)) + ['w']
    t = S((p, 18)) + ['w']
    s2, pr = run(s, [(f'lap_{q}{p}', 6, False), (f'lap_{r}{p}', 12, False)])
    assert s2 == t
    CS.thm(f'p54_{p}{q}', ' (w : Word)', s, t, pr,
           f'the image of (P54), {p}^2 {q}^2 {r}^2 ~ {p}^6, at the cubes: {p}^6 {q}^6 {r}^6 w ~ {p}^18 w')
for p, q in itertools.permutations(LET, 2):
    # R' = p^9 q^9; s = R' p^6 R' p^12, t = p^6 R' p^12 R'. Carry the blocks p^6 and p^12 (laps) across R'.
    Rp = S((p, 9), (q, 9))
    s = Rp + S((p, 6)) + Rp + S((p, 12)) + ['w']
    t = S((p, 6)) + Rp + S((p, 12)) + Rp + ['w']
    # s = p9 q9 p15 q9 p12 and t = p15 q9 p21 q9: each block p^6 is carried across a block q^9 by two laps, the
    # block renamed q^6 on one side of the run of q and the block q^6 on its other side renamed p^6
    mv = []
    # step 1: in s, the run q9 p15 q9: the p6 next to q9 (at 18) -> q6 (lap_pq): p9 q15 p9 q9 p12
    mv.append((f'lap_{p}{q}', 18, False))
    # step 2: the q6 at 9 (start of q15) -> p6 (lap_qp): p15 q9 p9 q9 p12
    mv.append((f'lap_{q}{p}', 9, False))
    # step 3: the p12 at the end, at 42 (after p15 q9 p9 q9 = 42): move its first p6 across q9 at 33: rename p6 -> q6
    # at 42 (q9 p6 -> q15), then the q6 at 33 -> p6: p15 q9 p9 p6 q9 p6 = p15 q9 p15 q9 p6
    mv.append((f'lap_{p}{q}', 42, False))
    mv.append((f'lap_{q}{p}', 33, False))
    # step 4: the same with the last p6, at 48: p15 q9 p21 q9
    mv.append((f'lap_{p}{q}', 48, False))
    mv.append((f'lap_{q}{p}', 39, False))
    s2, pr = run(s, mv)
    assert s2 == t, (''.join(s2), ''.join(t))
    CS.thm(f'p162_{p}{q}', ' (w : Word)', s, t, pr,
           f'the image of (P162), R {p}^2 R {p}^4 ~ {p}^2 R {p}^4 R, R = {p}^3 {q}^3, at the cubes: '
           f'{p}^9 {q}^9 {p}^6 {p}^9 {q}^9 {p}^12 w ~ {p}^6 {p}^9 {q}^9 {p}^12 {p}^9 {q}^9 w')

out = sys.argv[1]
open(os.path.join(out, 'TurnHosts.lean'), 'w', encoding='utf-8').write(
    relabel(TH.text('public import Base6\npublic import CubeClosings'), priors_of(*EARLIER, 'results/Layout'))[0])
open(os.path.join(out, 'CubeShadows.lean'), 'w', encoding='utf-8').write(
    relabel(CS.text('public import Base6\npublic import CubeClosings'), priors_of(*EARLIER))[0])
print(f'TurnHosts.lean: {len(TH.names)} declarations; CubeShadows.lean: {len(CS.names)} declarations')
