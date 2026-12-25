#!/usr/bin/env python3
"""Write LevelsFrame.lean: the cube clauses at the levels as corollaries of the frame lemmas of
`../../../lemmas/SpineFrames.lean`, beside the derivations of LinearLevels.lean, with the same statements, word for word.

The clause at the level (x^m, y^m, z^m), b^m (a^m)^3 w ~ (a^m)^3 c^m w in front of every word w: at m = 3 and m = 5 the
clause of SixSpine with the same tie (`Spine.Kernel.colour_F_*`, `lv5F_*`, the letters x, y, z read T, F, B), over
two of the six exchanges, cited with the lines of its reading, or the clause of SixSpine it is read from
(../../../relabel.py, over the files of ../../../lemmas/ alone); from m = 7 on the lap
shift (`Spine.Frames.frame_shift`) of the clause at m - 6 (at m = 7 the exchange, a line), its hypotheses the laps
tied (`Spine.Centre.lap`, three exchanges each) and the passes of a lap over a power (`Spine.Frames.selfpass_step`, a
regrouping). Then the frame of the letters inside one act, [q a q^5], by the conjugation (`star_{q}_{p}{a}`, `Spine.Frames.frame_conj`,
its passes `cen_{q}_{a}`), one act further in (`star_{s}{q}_{p}{a}`, the passes by `Spine.Frames.central_tri`), and two
families read at a frame by one application each, the frame's six closed ties in place of the six exchanges: the level 5
clauses at the level 7 frame (`lvl5at7_{p}{q}`) and the cube clauses at the frame [s a s^5] of each letter s
(`lvl3at{s}_{p}{q}`). Each family at every member: the six clauses, at each letter or pair of letters.

usage: python3 -I gen_levels_frame.py LinearLevels.lean OUT.lean"""
import itertools, os, re, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'shells'))
import chainlib as C  # noqa: E402
from chainlib import TR, SY, RF, C1, C2, C3, chain, Rule  # noqa: E402
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..'))   # relabel.py, for the generators of lean/
from relabel import relabel, priors_of, EARLIER  # noqa: E402
SPINE = [p for p in EARLIER if p.startswith('lemmas/')]

L5 = 'carry pullF pullB meet nest'
C.CAN2 = lambda a, c, p: f'(@Spine.Six.midpull Word tri K {L5} {a} {c} _ _ {p})'
LET = 'FBT'
TOP = 21

def S(t): return t if isinstance(t, str) else f'(tri {S(t[0])} {S(t[1])} {S(t[2])})'
def fl(t): return [t] if isinstance(t, str) else fl(t[0]) + fl(t[1]) + fl(t[2])
def comb(s):
    s = list(s)
    return s[0] if len(s) == 1 else (s[0], s[1], comb(s[2:]))
def assoc(t):
    """K S(t) R(fl(t)), or None when t is its own comb"""
    if isinstance(t, str): return None
    A, B, Cc = t
    fa, fb = fl(A), fl(B)
    ps = []
    pa, pb, pc = assoc(A), assoc(B), assoc(Cc)
    if pa: ps.append(C1(S(B), S(Cc), pa))
    if pb: ps.append(C2(C.R(fa), S(Cc), pb))
    if pc: ps.append(C3(C.R(fa), C.R(fb), pc))
    if len(fa) > 1 or len(fb) > 1: ps.append(C.flat(fa, fb, fl(Cc)))
    return chain(ps) if ps else None
def prove(lhs, rhs, ml, mr, rules, pad):
    """K S(lhs) S(rhs): both regrouped to rows, the moves ml on the left row, mr on the right, to one row"""
    s, t = fl(lhs), fl(rhs)
    pl, pr = [], []
    for nm, off, rev in ml:
        s, p = C.step(s, rules[nm], off, rev, pad); pl.append(p)
    for nm, off, rev in mr:
        t, p = C.step(t, rules[nm], off, rev, pad); pr.append(p)
    assert s == t, (''.join(s), ''.join(t))
    ps = [assoc(lhs)] + pl
    back = [p for p in [assoc(rhs)] + pr if p is not None]
    if back: ps.append(SY(chain(back)))
    ps = [p for p in ps if p is not None]
    return chain(ps) if ps else RF(S(lhs))

src = open(sys.argv[1], encoding='utf-8').read()
stm = {m.group(2): m.group(1) for m in re.finditer(r'(theorem (lvl\d+_\w\w) .*?) :=\n', src, re.S)}
SIG = re.search(r'theorem lvl3_FB (.*?) \(w : Word\) :', src, re.S).group(1)
ARGS = 'tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest'
def ex(p, q, r): return f'(Base6.exch_of {L5} e{p}{q}{r})'
def cmb(a, m): return a if m == 1 else f'(tri {a} {a} {cmb(a, m - 2)})'
def third(*xs): return next(c for c in LET if c not in xs)
def lap(q, p):
    r = third(q, p)
    return f'(Spine.Centre.lap {L5} {ex(r, q, p)} {ex(r, p, q)} {ex(q, r, p)}'

# at 3 and 5 the clause is SixSpine's (`colour_F_*`, `lv5F_*`, the letters x, y, z read T, F, B), cited with the lines
# of its reading in their order
SIXSRC = open(os.path.join(HERE, '..', '..', '..', 'lemmas', 'SixSpine.lean'), encoding='utf-8').read()
SIX = {3: 'Spine.Kernel.colour_F', 5: 'Spine.Kernel.lv5F'}
XYZ = {'T': 'x', 'F': 'y', 'B': 'z'}
EXO = ['eBTF', 'eFTB', 'eTFB', 'eBFT', 'eTBF', 'eFBT']
def six_args(name):
    inc = re.search(r'^include ([^\n]*) in\n(?:/--[^\n]*-/\n)?theorem ' + name.split('.')[-1] + r' ', SIXSRC, re.M).group(1).split()
    return 'tri F B T K carry pullF pullB ' + ' '.join(e for e in EXO if e in inc) + ' meet nest'

out = ['module', '', 'prelude', 'public import SpineCentre', 'public import SpinePow', 'public import SpineFrames',
       'public import SixSpine', '',
       '/-! The cube clauses at the levels by the frame lemmas, over the eleven lines',
       '(`results/src/levels/gen_levels_frame.py`), each a corollary: at 3 and 5 the clause of SixSpine with the same',
       'statement read at a relabelling (`Spine.Kernel.colour_F_yx`, `Spine.Kernel.lv5F_yx`), from 7 on the lap shift',
       '`Spine.Frames.frame_shift` of the clause six levels below (`lvl{m}_{b}{a}`, `m` odd from 3 to 21, the statements of',
       '`LinearLevels.lvl{m}_{b}{a}` word for word, proved there by derivations of another shape).',
       'Then the six clauses at the frame of the letters inside one act `[q a q⁵]` at each letter `q`, by the conjugation',
       '`Spine.Frames.frame_conj` (`star_{q}_{p}{a}`), one act further in at each letter `s` (`star_{s}{q}_{p}{a}`), and',
       'two families read at a frame by one application each, the frame\'s six closed ties in place of the exchanges: the',
       'level 5 clauses at the level 7 frame (`lvl5at7_{p}{q}`) and the cube clauses at the frame `[s a s⁵]` of each letter',
       '`s` (`lvl3at{s}_{p}{q}`). All chains, each family at every member. No axiom, no',
       '`Init`. -/', '',
       'set_option linter.unusedVariables false', '', '@[expose] public section', '',
       'namespace Tristar3', 'namespace LevelsFrame', '']
names = []
def th(name, doc, text):
    names.append(name); out.append(f'/-- {doc} -/'); out.append(text); out.append('')

# the lap of a passes a power of a two letters longer, from a^7 ~ [a a a^5] (one comb): a regrouping of a power of a,
# written as selfpass_step applied (m - 1) / 2 times, inside each proof that uses it
def sp(a, m):
    return '(Base6.refl meet nest pullF _)' if m == 1 else f'(Spine.Frames.selfpass_step {L5} {sp(a, m - 2)})'
# the levels
for m in range(3, TOP + 1, 2):
    for p, q in itertools.permutations(LET, 2):
        r = third(p, q)
        nm = f'lvl{m}_{p}{q}'
        head = stm[nm]
        if m in (3, 5):
            pf = f'{SIX[m]}_{XYZ[p]}{XYZ[q]} {six_args(f"{SIX[m]}_{XYZ[p]}{XYZ[q]}")} w'
        else:
            cl = f'e{p}{q}{r}' if m == 7 else f'(lvl{m - 6}_{p}{q} {ARGS} w)'
            pf = (f'Spine.Frames.frame_shift {L5} {cl} {lap(q, p)} w) {lap(q, r)} w) '
                  f'{sp(q, m - 6)} {sp(p, m - 6)} w')
        how = (f' (`{SIX[m]}_{XYZ[p]}{XYZ[q]}`, the same statement)' if m in (3, 5)
               else f': the lap shift of the level {m - 6}')
        th(nm, f'the level {m}, front `{p}`, pivot `{q}`{how}', head + ' :=\n  ' + pf)
nlv = sum(n.startswith('lvl') for n in names)
# the lap of q passes a letter: K [q^5 q a] [a q^5 q]
RU = {f'lap_{q}{p}': Rule(f'lap_{q}{p}', [q] * 6, [p] * 6, (lambda q, p: lambda w: f'{lap(q, p)} {w})')(q, p))
      for q, p in itertools.permutations(LET, 2)}
Q5 = lambda q: comb([q] * 5)
for q in LET:
    for a in LET:
        if a == q: continue
        lhs, rhs = (Q5(q), q, a), (a, Q5(q), q)
        pf = prove(lhs, rhs, [(f'lap_{q}{a}', 0, False)], [(f'lap_{q}{a}', 1, False)], RU, 'T')
        th(f'cen_{q}_{a}', f'the lap of `{q}` passes `{a}`, as a row of two words', f'theorem cen_{q}_{a} {SIG} :\n    K {S(lhs)} {S(rhs)} :=\n  {pf}')
def cen(q, a):
    """a term of K [q^5 q a] [a q^5 q]: a chain at two letters, the regrouping at one"""
    if a != q: return f'(cen_{q}_{a} {ARGS})'
    return prove((Q5(q), q, q), (q, Q5(q), q), [], [], RU, 'T')
# the clauses at the frame of the letters inside one act [q a q^5]
ld = lambda q, a: (q, a, Q5(q))
for q in LET:
    for p, a in itertools.permutations(LET, 2):
        r = third(p, a)
        X, Y, Z = ld(q, a), ld(q, p), ld(q, r)
        th(f'star_{q}_{p}{a}', f'the clause at the frame `[{q} x {q}⁵]`, front `{p}`, pivot `{a}`: the conjugation of the exchange',
           f'theorem star_{q}_{p}{a} {SIG} (w : Word) :\n    K {S((Y, X, (X, X, "w")))} {S((X, X, (X, Z, "w")))} :=\n'
           f'  Spine.Frames.frame_conj {L5} e{p}{a}{r} {cen(q, a)} {cen(q, r)} w')
# one act further in: [s [q a q^5] s^5]; the lap of s passes [q a q^5] by central_tri
def cenw(s, t):
    """a term of K [s^5 s t] [t s^5 s] for t a letter or a written act of such"""
    if isinstance(t, str): return cen(s, t)
    return f'(Spine.Frames.central_tri {L5} {cenw(s, t[0])} {cenw(s, t[1])} {cenw(s, t[2])})'
for s, q in itertools.product(LET, repeat=2):
    for p, a in itertools.permutations(LET, 2):
        r = third(p, a)
        X0, Y0, Z0 = ld(q, a), ld(q, p), ld(q, r)
        X, Y, Z = (s, X0, Q5(s)), (s, Y0, Q5(s)), (s, Z0, Q5(s))
        th(f'star_{s}{q}_{p}{a}', f'the clause at the frame `[{s} [{q} x {q}⁵] {s}⁵]`, front `{p}`, pivot `{a}`: the conjugation of `star_{q}_{p}{a}`',
           f'theorem star_{s}{q}_{p}{a} {SIG} (w : Word) :\n    K {S((Y, X, (X, X, "w")))} {S((X, X, (X, Z, "w")))} :=\n'
           f'  Spine.Frames.frame_conj {L5} (star_{q}_{p}{a} {ARGS} {s}) {cenw(s, X0)} {cenw(s, Z0)} w')

# a chain read at a frame: its letters the frame's words, its six lines the frame's six closed ties
def at_frame(nm, new, doc, W, tie, concl):
    ties = ' '.join(tie(p, q) for p, q in ('BT', 'FT', 'TF', 'BF', 'TB', 'FB'))
    th(new, doc, f'theorem {new} {SIG} (w : Word) :\n    {concl} :=\n'
       f'  {nm} tri {W["F"]} {W["B"]} {W["T"]} K carry pullF pullB {ties} meet nest w')
W7 = {a: cmb(a, 7) for a in LET}
WQ = {q: {a: S(ld(q, a)) for a in LET} for q in LET}
p5 = lambda x: f'(tri {x} {x} (tri {x} {x} {x}))'
p3 = lambda x: f'(tri {x} {x} {x})'
for p, q in itertools.permutations(LET, 2):
    r = third(p, q)
    X, Y, Z = p5(W7[q]), p5(W7[p]), p5(W7[r])
    at_frame(f'lvl5_{p}{q}', f'lvl5at7_{p}{q}', f'the level 5 clause, front `{p}`, pivot `{q}`, read at the frame of the level 7',
             W7, lambda a, b: f'(lvl7_{a}{b} {ARGS} {W7[b]})',
             f'K (tri {Y} {X} (tri {X} {X} w)) (tri {X} {X} (tri {X} {Z} w))')
for s_ in LET:
    WB = WQ[s_]
    for p, q in itertools.permutations(LET, 2):
        r = third(p, q)
        X, Y, Z = p3(WB[q]), p3(WB[p]), p3(WB[r])
        at_frame(f'lvl3_{p}{q}', f'lvl3at{s_}_{p}{q}', f'the cube clause, front `{p}`, pivot `{q}`, read at the frame `[{s_} x {s_}⁵]`',
                 WB, (lambda s_, WB: lambda a, b: f'(star_{s_}_{a}{b} {ARGS} {WB[b]})')(s_, WB),
                 f'K (tri {Y} {X} (tri {X} {X} w)) (tri {X} {X} (tri {X} {Z} w))')
out += ['end LevelsFrame', 'end Tristar3', ''] + [f'#print axioms Tristar3.LevelsFrame.{n}' for n in names] + ['']
# the pass reads the files of lemmas/ alone: the clauses at 3 and 5 are the spine's, never a chain of prelude/
open(sys.argv[2], 'w', encoding='utf-8').write(relabel('\n'.join(out), priors_of(*SPINE))[0])
print(len(names), 'theorems:', nlv, 'levels,', sum(n.startswith('cen') for n in names), 'passes of a letter,', sum(n.startswith('star') for n in names),
      'clauses at the acts,', sum('at' in n for n in names), 'read at a frame')
