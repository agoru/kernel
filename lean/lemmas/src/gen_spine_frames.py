"""The frame lemmas (`SpineFrames.lean`): the cube clause at a frame of words `(X; Y, Z)`, that is `Y X X X ~ X X X Z` in
front of every word, moved to other frames. Each lemma is a theorem over the five core lines (`carry`, `pullF`,
`pullB`, `meet`, `nest`) that names no letter, its hypotheses ties: the lap shift (`frame_shift`, the loads each behind
the lap of a word), the shift by a row of two words that passes the loads (`frame_central`), the conjugation
(`frame_conj`, the loads each inside one act `[h X g]` when the row `g h` passes them), and two passes (`selfpass_step`,
`central_tri`) that the corollaries use to write the hypotheses.

A proof is a path of steps on the row of the letters of a word: both sides regrouped to rows (the right comb), each
step a hypothesis in front of every word at an offset of the row, the two rows met. The steps and the regroupings are
those of `../../results/src/shells/chainlib.py`, written out here so that this folder reads no file of `results/`.

usage: gen_spine_frames.py OUT.lean   (Python 3, standard library)"""
import sys

LINES = ('    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))\n'
         '    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)\n'
         '    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)\n'
         '    (meet : ∀ a b c : Word, K a c → K b c → K a b)\n'
         '    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))')
L5 = 'carry pullF pullB meet nest'

# the proof terms of the steps
def R(s):
    s = list(s)
    return s[0] if len(s) == 1 else f'(tri {s[0]} {s[1]} {R(s[2:])})'
def TR(p, q): return f'(Base6.trans meet nest pullF {p} {q})'
def SY(p): return f'(Base6.symm meet nest pullF {p})'
def RF(t): return f'(Base6.refl meet nest pullF {t})'
def C1(b, c, p): return f'(Base6.c1_of {L5} _ _ {b} {c} {p})'
def C2(a, c, p): return f'(carry _ _ {a} {c} {p})'
def C3(a, b, p): return f'(Base6.c3_of {L5} _ _ {a} {b} {p})'
def N23(a, b, c, d, e): return f'(Base6.n23 {L5} {a} {b} {c} {d} {e})'
def GLUE(a, b, c, d, e): return f'(Base6.glue_of {L5} {a} {b} {c} {d} {e})'
def CAN2(a, c, p): return f'(@Spine.Six.midpull Word tri K {L5} {a} {c} _ _ {p})'
def chain(ps):
    ps = [p for p in ps if p is not None]
    r = ps[-1]
    for p in reversed(ps[:-1]): r = TR(p, r)
    return r

class Rule:
    """U w ~ V w in front of every word w, term(w) its proof; wild (U, V of odd length): U a w ~ V a w for every two
    words a, w, term(a, w) its proof"""
    def __init__(self, name, U, V, term, wild=False):
        self.name, self.U, self.V, self.term, self.wild = name, list(U), list(V), term, wild

def nrm(x, s, y):
    """K (tri x R(s) y) R(x s y)"""
    s = list(s)
    if len(s) == 1: return RF(f'(tri {x} {s[0]} {y})')
    return TR(N23(x, s[0], s[1], R(s[2:]), y), C3(x, s[0], nrm(s[1], s[2:], y)))
def flat(sA, sB, sC):
    """K (tri R(sA) R(sB) R(sC)) R(sA sB sC)"""
    sA, sB, sC = list(sA), list(sB), list(sC)
    if len(sA) > 1:
        return TR(GLUE(sA[0], sA[1], R(sA[2:]), R(sB), R(sC)), C3(sA[0], sA[1], flat(sA[2:], sB, sC)))
    if len(sB) > 1:
        return TR(N23(sA[0], sB[0], sB[1], R(sB[2:]), R(sC)), C3(sA[0], sB[0], flat([sB[1]], sB[2:], sC)))
    return RF(R(sA + sB + sC))
def direct(s, rule, off, rev):
    U, V = (rule.V, rule.U) if rev else (rule.U, rule.V)
    A, rest = s[:off], s[off + len(U):]
    assert s[off:off + len(U)] == U, (s, rule.name, off, rev)
    assert len(A) % 2 == 0
    if rule.wild:
        assert len(rest) % 2 == 0 and len(rest) >= 2
        p = rule.term(rest[0], R(rest[1:]))
    else:
        assert len(rest) % 2 == 1
        p = rule.term(R(rest))
    if rev: p = SY(p)
    for i in range(len(A) - 2, -1, -2): p = C3(A[i], A[i + 1], p)
    return A + V + rest, p
def step(s, rule, off, rev, pad):
    """one rule inside the row s at the offset off: the new row and the proof of K R(s) R(new)"""
    s = list(s)
    r = len(s) - off - len(rule.U)
    if off % 2 == 1:      # the row in the middle of [pad . pad], the middle cancelled
        t1, pe = direct([pad] + s + [pad], rule, off + 1, rev)
        t = t1[1:-1]
        return t, CAN2(pad, pad, chain([nrm(pad, s, pad), pe, SY(nrm(pad, t, pad))]))
    if rule.wild and r == 0:   # the row in front of two pads, pulled behind
        t1, pe = direct(s + [pad, pad], rule, off, rev)
        t = t1[:-2]
        return t, f'(pullB {pad} {pad} _ _ {chain([flat(s, [pad], [pad]), pe, SY(flat(t, [pad], [pad]))])})'
    return direct(s, rule, off, rev)

# words: an atom (a string) or a triple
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
    if pb: ps.append(C2(R(fa), S(Cc), pb))
    if pc: ps.append(C3(R(fa), R(fb), pc))
    if len(fa) > 1 or len(fb) > 1: ps.append(flat(fa, fb, fl(Cc)))
    return chain(ps) if ps else None
def prove(lhs, rhs, ml, mr, rules, pad):
    """K S(lhs) S(rhs): both regrouped to rows, the moves ml on the left row, mr on the right, to one row"""
    s, t = fl(lhs), fl(rhs)
    pl, pr = [], []
    for nm, off, rev in ml:
        s, p = step(s, rules[nm], off, rev, pad); pl.append(p)
    for nm, off, rev in mr:
        t, p = step(t, rules[nm], off, rev, pad); pr.append(p)
    assert s == t, (''.join(s), ''.join(t))
    ps = [assoc(lhs)] + pl
    back = [p for p in [assoc(rhs)] + pr if p is not None]
    if back: ps.append(SY(chain(back)))
    ps = [p for p in ps if p is not None]
    return chain(ps) if ps else RF(S(lhs))

a6 = lambda a, t: (a, a, (a, a, (a, a, t)))
T2 = lambda h, w: f'(Spine.Six.tail2 {L5} {h} {w})'
T4 = lambda h, w: f'(Spine.Six.tail4 {L5} {h} {w})'
T6 = lambda h, w: f'(Spine.Six.tail6 {L5} {h} {w})'
def odd(name, U, V):
    """a tie of two words, K R(U) R(V), read as the rule U u w ~ V u w"""
    return Rule(name, U, V, lambda u, w: chain([SY(flat(U, [u], [w])), C1(u, w, name), flat(V, [u], [w])]), wild=True)

out = ['module', '', 'prelude', 'public import SpineSix', '',
       '/-! The frame lemmas. The cube clause at a frame of words `(X; Y, Z)` is `Y X X X ~ X X X Z` in front of every',
       'word. Lemmas over the five core lines, no letter named, each hypothesis a tie (a row in front of one word, or two',
       'words): the clause moved to the frame of the loads each behind a lap (`frame_shift`) or behind a row of two words',
       'that passes the loads (`frame_central`), and to the frame of the loads each inside one act `[h X g]` when `g h`',
       'passes the loads (`frame_conj`); a row of two words that passes three words passes their act (`central_tri`), and',
       'the lap of a word `a` passes a load two copies of `a` longer (`selfpass_step`). -/', '',
       'set_option linter.unusedVariables false', '', '@[expose] public section', '',
       'namespace Tristar3', 'namespace Spine', 'namespace Frames', '',
       'variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop}', '']
names = []
def th(name, doc, binders, hyps, lhs, rhs, pf, tail='(w : Word)'):
    names.append(name)
    out.extend([f'/-- {doc} -/', f'theorem {name}\n' + LINES + f' {binders}'] + [f'    {h}' for h in hyps[:-1]]
               + [f'    {hyps[-1]} {tail} :'.replace('  :', ' :'), f'    K {S(lhs)} {S(rhs)} :=', '  ' + pf, ''])
# selfpass_step
A5 = comb(['a'] * 5)
lhs = a6('a', ('a', 'a', 'X')); rhs = (('a', 'a', 'X'), 'a', A5)
pf = TR(C3('a', 'a', 'p'), SY(GLUE('a', 'a', 'X', 'a', S(A5))))
th('selfpass_step', 'the lap of `a` passes a load two letters `a` longer: from `a⁶ X ~ X a⁶`, `a⁶ [a a X] ~ [a a X] a⁶`',
   '{a X : Word}', [f"(p : K {S(a6('a', 'X'))} {S(('X', 'a', A5))})"], lhs, rhs, pf, tail='')
# central_tri
rules = {n: odd(n, ['p', 'q', x], [x, 'p', 'q']) for n, x in (('cu', 'u'), ('cv', 'v'), ('cw', 'w'))}
lhs = ('p', 'q', ('u', 'v', 'w')); rhs = (('u', 'v', 'w'), 'p', 'q')
pf = prove(lhs, rhs, [('cu', 0, False), ('cv', 1, False), ('cw', 2, False)], [], rules, 'p')
th('central_tri', 'a row of two words that passes each of three words passes their act', '{p q u v w : Word}',
   [f"(c{x} : K {S(('p', 'q', x))} {S((x, 'p', 'q'))})" for x in 'uvw'], lhs, rhs, pf, tail='')
# frame_shift
a, b, c, X, Y, Z = 'abcXYZ'
rules = {'cl': Rule('cl', [Y, X, X, X], [X, X, X, Z], lambda w: T4('cl', w)),
         'lab': Rule('lab', [a] * 6, [b] * 6, lambda w: T6('lab', w)),
         'lac': Rule('lac', [a] * 6, [c] * 6, lambda w: T6('lac', w)),
         'pX': odd('pX', [a] * 6 + [X], [X] + [a] * 6), 'pY': odd('pY', [b] * 6 + [Y], [Y] + [b] * 6)}
X1, Y1, Z1 = a6(a, X), a6(b, Y), a6(c, Z)
lhs = (Y1, X1, (X1, X1, 'w')); rhs = (X1, X1, (X1, Z1, 'w'))
ml = [('lab', 7, False), ('pY', 6, True), ('pX', 13, True), ('lab', 13, False), ('pY', 12, True), ('pX', 20, True),
      ('pX', 19, True), ('lab', 19, False), ('pY', 18, True), ('cl', 24, False)]
mr = [('pX', 6, True), ('pX', 13, True), ('pX', 12, True), ('lac', 21, True), ('pX', 20, True), ('pX', 19, True),
      ('pX', 18, True), ('lab', 0, False), ('lab', 6, False), ('lab', 12, False), ('lab', 18, False)]
th('frame_shift', 'the lap shift of a frame: the clause at `(X; Y, Z)` gives the clause at `(a⁶ X; b⁶ Y, c⁶ Z)` when the '
   'three laps are tied\nand the laps of `a` and of `b` pass `X` and `Y`', '{X Y Z a b c t0 t1 t2 : Word}',
   [f'(cl : K {S((Y, X, (X, X, "t0")))} {S((X, X, (X, Z, "t0")))})',
    f'(lab : K {S(a6(a, "t1"))} {S(a6(b, "t1"))})', f'(lac : K {S(a6(a, "t2"))} {S(a6(c, "t2"))})',
    f'(pX : K {S(a6(a, X))} {S((X, a, comb([a] * 5)))})', f'(pY : K {S(a6(b, Y))} {S((Y, b, comb([b] * 5)))})'],
   lhs, rhs, prove(lhs, rhs, ml, mr, rules, 'w'))
# frame_central
l1, l2, m1, m2, n1, n2 = 'l1 l2 m1 m2 n1 n2'.split()
rules = {'cl': Rule('cl', [Y, X, X, X], [X, X, X, Z], lambda w: T4('cl', w)),
         'lab': Rule('lab', [l1, l2], [m1, m2], lambda w: T2('lab', w)),
         'lac': Rule('lac', [l1, l2], [n1, n2], lambda w: T2('lac', w)),
         'pX': odd('pX', [l1, l2, X], [X, l1, l2]), 'pY': odd('pY', [m1, m2, Y], [Y, m1, m2])}
X1, Y1, Z1 = (l1, l2, X), (m1, m2, Y), (n1, n2, Z)
lhs = (Y1, X1, (X1, X1, 'w')); rhs = (X1, X1, (X1, Z1, 'w'))
ml = [('lab', 3, False), ('pY', 2, True), ('pX', 5, True), ('lab', 5, False), ('pY', 4, True), ('pX', 8, True),
      ('pX', 7, True), ('lab', 7, False), ('pY', 6, True), ('cl', 8, False)]
mr = [('pX', 2, True), ('pX', 5, True), ('pX', 4, True), ('lac', 9, True), ('pX', 8, True), ('pX', 7, True),
      ('pX', 6, True), ('lab', 0, False), ('lab', 2, False), ('lab', 4, False), ('lab', 6, False)]
th('frame_central', 'the clause at `(X; Y, Z)` gives the clause at `([l1 l2 X]; [m1 m2 Y], [n1 n2 Z])` when the three rows '
   'of two words are tied\nand the first two pass `X` and `Y`', '{X Y Z l1 l2 m1 m2 n1 n2 t0 t1 t2 : Word}',
   [f'(cl : K {S((Y, X, (X, X, "t0")))} {S((X, X, (X, Z, "t0")))})',
    f'(lab : K {S((l1, l2, "t1"))} {S((m1, m2, "t1"))})', f'(lac : K {S((l1, l2, "t2"))} {S((n1, n2, "t2"))})',
    f'(pX : K {S((l1, l2, X))} {S((X, l1, l2))})', f'(pY : K {S((m1, m2, Y))} {S((Y, m1, m2))})'],
   lhs, rhs, prove(lhs, rhs, ml, mr, rules, 'w'))
# frame_conj
h, g = 'h', 'g'
rules = {'cl': Rule('cl', [Y, X, X, X], [X, X, X, Z], lambda w: T4('cl', w)),
         'cX': odd('cX', [g, h, X], [X, g, h]), 'cZ': odd('cZ', [g, h, Z], [Z, g, h])}
X1, Y1, Z1 = (h, X, g), (h, Y, g), (h, Z, g)
lhs = (Y1, X1, (X1, X1, 'w')); rhs = (X1, X1, (X1, Z1, 'w'))
ml = [('cX', 2, False), ('cX', 5, False), ('cX', 3, False), ('cX', 8, False), ('cX', 6, False), ('cX', 4, False),
      ('cl', 1, False)]
mr = [('cX', 2, False), ('cX', 5, False), ('cX', 3, False), ('cZ', 8, False), ('cZ', 6, False), ('cZ', 4, False)]
th('frame_conj', 'the clause at `(X; Y, Z)` gives the clause at `([h X g]; [h Y g], [h Z g])`, each load inside one act, '
   'when the row `g h`\npasses `X` and `Z`', '{X Y Z h g t0 : Word}',
   [f'(cl : K {S((Y, X, (X, X, "t0")))} {S((X, X, (X, Z, "t0")))})',
    f'(cX : K {S((g, h, X))} {S((X, g, h))})', f'(cZ : K {S((g, h, Z))} {S((Z, g, h))})'],
   lhs, rhs, prove(lhs, rhs, ml, mr, rules, 'w'))
out += ['end Frames', 'end Spine', 'end Tristar3', ''] + [f'#print axioms Tristar3.Spine.Frames.{n}' for n in names] + ['']
open(sys.argv[1], 'w').write('\n'.join(out))
print(len(names), 'lemmas')
