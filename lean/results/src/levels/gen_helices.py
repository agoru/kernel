#!/usr/bin/env python3
"""Write Helices.lean: over the eleven lines, the helix closings at the letters, at n = 3 and
n = 5: the image under s_n of the turn p^3 q^3, cubed, is tied to the square of the half twist c^(9n),
(p^(3n) q^(3n))^3 w ~ c^(18n) w, at each ordered pair p, q of two letters and each letter c. At n = 1 they are the turns
of HostBonds, (p^3 q^3)^3 w ~ c^18 w (turn_p_q_c).
The plan, at each member: in each of the three factors p^(3n) q^(3n), the laps of q behind its first q^3 become laps of
p (lap_qp, (3n - 3)/6 times); each block q^3 crosses the laps of p in front of it, one p^6 at a time (cr1_qp: with the
letter p before it, so that each step starts at an even place; each three times lapx_qp read backwards), to give
(p^3 q^3)^3 p^(18n - 18) w; the turn of HostBonds at the head gives p^18 p^(18n - 18) w; and where c is not p the laps
of p become laps of c (lap_pc). A crossing at an even place (cr_qp, with no letter before it) would serve the same
plan at another n; at n = 3 and n = 5 no step needs it, and a crossing lemma is written only where a closing uses it.
Usage: python3 -I gen_helices.py HOST.lean OUT.lean, HOST.lean the HostBonds module as check.sh writes it"""
import itertools, os, re, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'shells'))
sys.path.insert(0, os.path.join(HERE, '..', 'common'))
import chainlib as C  # noqa: E402
from chainlib import R, TR, run, step, chain, Rule, RULES, LET, SIG, ARGS  # noqa: E402
from closed import close_exchanges  # noqa: E402
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..'))   # relabel.py, for the generators of lean/
from relabel import relabel, priors_of, EARLIER  # noqa: E402

NS = (3, 5)
out, names = [], []
C.CAN2 = lambda a, c, p: f'(CubeClosings.cancel_2 carry pullF pullB meet nest {a} {c} _ _ {p})'
host = open(sys.argv[1], encoding='utf-8').read()


lemmas, used, closings = {}, set(), []


def decl(name, binders, stmt, proof, doc):
    return f'/-- {doc} -/\ntheorem {name} {SIG}{binders} :\n    {stmt} :=\n  {proof}\n'


for p, q in itertools.permutations(LET, 2):
    nm = f'lapx_{p}{q}'
    RULES[nm] = Rule(nm, [p] + [q] * 6, [q] * 6 + [p],
                     (lambda nm: lambda a, w: f'(CubeClosings.{nm} {ARGS} {a} {w})')(nm), wild=True)
    nm = f'lap_{p}{q}'
    RULES[nm] = Rule(nm, [p] * 6, [q] * 6, (lambda nm: lambda w: f'(CubeClosings.{nm} {ARGS} {w})')(nm))

# the turns of HostBonds, each with the lines its `include` names, in their order
for p, q in itertools.permutations(LET, 2):
    nm = f'turn_{p}_{q}_{p}'
    m = re.search(r'^include ([^\n]*) in\n(?:/--[^\n]*-/\n)?theorem ' + nm + r' ', host, re.M)
    assert m, nm
    args = m.group(1)
    RULES[nm] = Rule(nm, ([p] * 3 + [q] * 3) * 3, [p] * 18,
                     (lambda nm, args: lambda w: f'((HostBonds.{nm} {args}) {w})')(nm, args))


# the block q^3 crossing one lap of p, at an even offset (cr_qp) and, with the letter p before it, at an odd one (cr1_qp)
EX = [f'e{a}{b}{c}' for a, b, c in itertools.permutations(LET)]
for q, p in itertools.permutations(LET, 2):
    for nm, pre, tail in ((f'cr_{q}{p}', [], ['u', 'w']), (f'cr1_{q}{p}', [p], ['w'])):
        s = pre + [p] * 6 + [q] * 3 + tail
        t = pre + [q] * 3 + [p] * 6 + tail
        mv = []
        cur = list(s)
        for k in range(3):                       # the three letters q, the first one first
            i = len(pre) + 6 + k
            cur, pr = step(cur, RULES[f'lapx_{q}{p}'], i - 6, True)
            mv.append(pr)
        assert cur == t, (cur, t)
        vs = ' '.join(tail)
        lemmas[nm] = decl(nm, f' ({vs} : Word)', f'K {R(s)} {R(t)}', chain(mv),
                          f'the cube of {q} crosses a lap of {p}: {"".join(pre)}{p}^6 {q}^3 {vs} ~ '
                          f'{"".join(pre)}{q}^3 {p}^6 {vs}')
        if tail == ['w']:
            RULES[nm] = Rule(nm, s[:-1], t[:-1], (lambda nm: lambda w: f'({nm} {ARGS} {w})')(nm))
        else:
            RULES[nm] = Rule(nm, s[:-2], t[:-2], (lambda nm: lambda u, w: f'({nm} {ARGS} {u} {w})')(nm), wild=True)


def apply(s, moves, nm, off, rev=False):
    if nm in lemmas:
        used.add(nm)
    s2, pr = step(s, RULES[nm], off, rev)
    moves.append(pr)
    return s2


for n in NS:
    for p, q in itertools.permutations(LET, 2):
        for c in LET:
            s0 = ([p] * (3 * n) + [q] * (3 * n)) * 3 + ['w']
            s, prs = list(s0), []
            blk = 6 * n
            # the laps of q behind each first q^3 become laps of p
            for b in range(3):
                for i in range((3 * n - 3) // 6):
                    off = b * blk + 3 * n + 3 + 6 * i
                    assert off % 2 == 0
                    s = apply(s, prs, f'lap_{q}{p}', off)
            # each block q^3, the first one first, crosses the laps of p in front of it
            tgt = ([p] * 3 + [q] * 3) * 3 + [p] * (18 * n - 18) + ['w']
            for b in range(3):
                i, t = b * blk + 3 * n, 6 * b + 3
                assert s[i:i + 3] == [q] * 3
                while i > t:
                    o = i - 6
                    assert s[o:i] == [p] * 6, (''.join(s), i)
                    if o % 2 == 0:
                        s = apply(s, prs, f'cr_{q}{p}', o)
                    else:
                        assert s[o - 1] == p
                        s = apply(s, prs, f'cr1_{q}{p}', o - 1)
                    i -= 6
            assert s == tgt, (''.join(s), ''.join(tgt))
            s = apply(s, prs, f'turn_{p}_{q}_{p}', 0)
            assert s == [p] * (18 * n) + ['w']
            if c != p:
                for i in range(3 * n):
                    s = apply(s, prs, f'lap_{p}{c}', 6 * i)
            assert s == [c] * (18 * n) + ['w']
            nm = f'helix{n}_{p}{q}_{c}'
            closings.append((nm, decl(nm, ' (w : Word)', f'K {R(s0)} {R(s)}', chain(prs),
                                      f'the helix closing at n = {n}: the image of the turn {p}^3 {q}^3 under s_{n}, '
                                      f'cubed, and the square of the half twist {c}^{9 * n}: '
                                      f'({p}^{3 * n} {q}^{3 * n})^3 w ~ {c}^{18 * n} w')))

for nm in lemmas:
    if nm in used:
        out.append(lemmas[nm])
        names.append(nm)
for nm, t in closings:
    out.append(t)
    names.append(nm)

head_text = '''module

prelude
public import Base6
public import CubeClosings
public import HostBonds

/-! The helix closings at the letters, over the eleven lines
(`results/src/levels/gen_helices.py`): at n = 3 and n = 5, the image of the turn `p^3 q^3` under `s_n`, cubed, is tied to
the square of the half twist `c^(9n)`, `(p^(3n) q^(3n))^3 w ~ c^(18n) w` (`helix{n}_{p}{q}_{c}`), at each ordered pair
of two letters and each letter. At n = 1 these are the turns of `HostBonds`. Each a path of the laps of `CubeClosings`
and the turn of `HostBonds` inside words; `cr1_{q}{p}`, the cube of `q` crossing a lap of `p` behind the letter `p`, the
lemma of the crossings. All chains, each family at every member of its permutation family. No axiom, no `Init`. -/

set_option linter.unusedVariables false

@[expose] public section

namespace Tristar3
namespace Helices

'''
text = head_text + '\n'.join(out) + '\nend Helices\nend Tristar3\n' + ''.join(
    f'#print axioms Tristar3.Helices.{n}\n' for n in names)
text = relabel(close_exchanges(text), priors_of(*EARLIER))[0]
open(sys.argv[2], 'w', encoding='utf-8').write(text)
print(f'Helices.lean: {len(names)} declarations')
