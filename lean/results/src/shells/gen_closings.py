#!/usr/bin/env python3
"""Write CubeClosings.lean: ties of words derived from the eleven lines, as chains of the six
exchanges inside words.

A word of letters a_1 ... a_n (n odd) is written nested to the right, [a_1 a_2 [a_3 a_4 [...]]]. A step replaces a
factor U by V inside a word, by a rule "U w ~ V w in front of every word w" (a line, or a lemma proved here): after an
even number of letters it is the rule under the carry at the third place; after an odd number the word is put in the
middle of [x . y], the step is made there, and the middle is cancelled (the carry, the nest and the two pulls).
Usage: python3 -I gen_closings.py OUT.lean"""
import itertools, sys

LET = 'FBT'
SIG = ('{Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)\n'
       '    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))\n'
       '    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)\n'
       '    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)\n'
       '    (eBTF : ∀ w : Word, K (tri B T (tri T T w)) (tri T T (tri T F w)))\n'
       '    (eFTB : ∀ w : Word, K (tri F T (tri T T w)) (tri T T (tri T B w)))\n'
       '    (eTFB : ∀ w : Word, K (tri T F (tri F F w)) (tri F F (tri F B w)))\n'
       '    (eBFT : ∀ w : Word, K (tri B F (tri F F w)) (tri F F (tri F T w)))\n'
       '    (eTBF : ∀ w : Word, K (tri T B (tri B B w)) (tri B B (tri B F w)))\n'
       '    (eFBT : ∀ w : Word, K (tri F B (tri B B w)) (tri B B (tri B T w)))\n'
       '    (meet : ∀ a b c : Word, K a c → K b c → K a b)\n'
       '    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))')
ARGS = 'tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest'

def R(s):
    s = list(s)
    return s[0] if len(s) == 1 else f'(tri {s[0]} {s[1]} {R(s[2:])})'
def TR(p, q): return f'(Base6.trans meet nest pullF {p} {q})'
def SY(p): return f'(Base6.symm meet nest pullF {p})'
def RF(t): return f'(Base6.refl meet nest pullF {t})'
def C1(b, c, p): return f'(Base6.c1_of carry pullF pullB meet nest _ _ {b} {c} {p})'
def C2(a, c, p): return f'(carry _ _ {a} {c} {p})'
def C3(a, b, p): return f'(Base6.c3_of carry pullF pullB meet nest _ _ {a} {b} {p})'
def N23(a, b, c, d, e): return f'(Base6.n23 carry pullF pullB meet nest {a} {b} {c} {d} {e})'
def GLUE(a, b, c, d, e): return f'(Base6.glue_of carry pullF pullB meet nest {a} {b} {c} {d} {e})'
def CAN2(a, c, p): return f'(cancel_2 carry pullF pullB meet nest {a} {c} _ _ {p})'
def PULLF(a, b, p): return f'(pullF {a} {b} _ _ {p})'
def chain(ps):
    ps = [p for p in ps if p is not None]
    r = ps[-1]
    for p in reversed(ps[:-1]): r = TR(p, r)
    return r

class Rule:
    """even: U w ~ V w in front of every word w, term(w) its proof. wild (U, V of odd length): U a w ~ V a w for
    every two words a, w, term(a, w) its proof"""
    def __init__(self, name, U, V, term, wild=False):
        self.name, self.U, self.V, self.term, self.wild = name, list(U), list(V), term, wild
RULES = {}
for p, q, r in itertools.permutations(LET):
    nm = f'e{p}{q}{r}'
    RULES[nm] = Rule(nm, [p, q, q, q], [q, q, q, r], (lambda nm: lambda w: f'({nm} {w})')(nm))

def nrm(x, S, y):
    """K (tri x R(S) y) R(x S y)"""
    S = list(S)
    if len(S) == 1: return RF(f'(tri {x} {S[0]} {y})')
    return TR(N23(x, S[0], S[1], R(S[2:]), y), C3(x, S[0], nrm(S[1], S[2:], y)))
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
def step(s, rule, off, rev=False, pad='T'):
    """one rule inside the word s at the offset off: the new word and the proof of K R(s) R(new)"""
    s = list(s)
    r = len(s) - off - len(rule.U)
    if off % 2 == 1:      # the word in the middle of [pad . pad], the middle cancelled
        t1, pe = direct([pad] + s + [pad], rule, off + 1, rev)
        t = t1[1:-1]
        return t, CAN2(pad, pad, chain([nrm(pad, s, pad), pe, SY(nrm(pad, t, pad))]))
    if rule.wild and r == 0:   # the word in front of two pads, pulled behind
        t1, pe = direct(s + [pad, pad], rule, off, rev)
        t = t1[:-2]
        return t, f'(pullB {pad} {pad} _ _ {chain([flat(s, [pad], [pad]), pe, SY(flat(t, [pad], [pad]))])})'
    return direct(s, rule, off, rev)
def run(s, moves):
    """moves: (rule name, offset, rev); the final word and the proof"""
    s = list(s); ps = []
    for nm, off, rev in moves:
        s, p = step(s, RULES[nm], off, rev)
        ps.append(p)
    return s, (chain(ps) if ps else RF(R(s)))
def moves_of(s, names):
    out = []
    for nm in names:
        r = RULES[nm]
        for rev in (False, True):
            U, V = (r.V, r.U) if rev else (r.U, r.V)
            for off in range(len(s) - len(U) + 1):
                if s[off:off + len(U)] == U:
                    out.append(((nm, off, rev), tuple(s[:off] + V + s[off + len(U):])))
    return out
def path(s, t, names, depth=12):
    """a shortest sequence of moves from s to t (two-sided breadth first)"""
    s, t = tuple(s), tuple(t)
    if s == t: return []
    fa, fb = {s: None}, {t: None}
    qa, qb = [s], [t]
    for _ in range(depth):
        nq = []
        for u in qa:
            for mv, v in moves_of(list(u), names):
                if v not in fa:
                    fa[v] = (u, mv); nq.append(v)
                    if v in fb: return _join(fa, fb, v)
        qa = nq
        nq = []
        for u in qb:
            for mv, v in moves_of(list(u), names):
                if v not in fb:
                    fb[v] = (u, mv); nq.append(v)
                    if v in fa: return _join(fa, fb, v)
        qb = nq
    raise SystemExit(f'no path {"".join(s)} -> {"".join(t)}')
def _join(fa, fb, v):
    left = []; u = v
    while fa[u] is not None:
        u, mv = fa[u]; left.append(mv)
    left.reverse()
    right = []; u = v
    while fb[u] is not None:
        p, (nm, off, rev) = fb[u]; right.append((nm, off, not rev)); u = p
    return left + right

out = []
def thm(name, binders, stmt, proof, doc):
    out.append(f'/-- {doc} -/\ntheorem {name} {SIG}{binders} :\n    {stmt} :=\n  {proof}\n')
names_out = []
def emit(name, binders, stmt, proof, doc):
    thm(name, binders, stmt, proof, doc); names_out.append(name)

LINES = [f'e{p}{q}{r}' for p, q, r in itertools.permutations(LET)]
def other(p, q): return [c for c in LET if c not in (p, q)][0]

# 1. the lap crosses a letter: p q^6 a w ~ q^6 p a w
for p, q in itertools.permutations(LET, 2):
    s = [p] + [q] * 6 + ['a', 'w']; t = [q] * 6 + [p, 'a', 'w']
    s2, pr = run(s, path(s, t, LINES))
    assert s2 == t
    nm = f'lapx_{p}{q}'
    emit(nm, ' (a w : Word)', f'K {R(s)} {R(t)}', pr, f'the lap of {q} crosses {p}: {p} {q}^6 a w ~ {q}^6 {p} a w')
    RULES[nm] = Rule(nm, s[:-2], t[:-2], (lambda nm: lambda a, w: f'({nm} {ARGS} {a} {w})')(nm), wild=True)
# 2. the shared lap: q^6 w ~ r^6 w, the cube of the third letter t carrying q to r, then two pulls in front
for q, r in itertools.permutations(LET, 2):
    t = other(q, r)
    s = [t] * 4 + [q] * 6 + ['w']
    mv = [(f'lapx_{t}{q}', off, False) for off in (3, 2, 1)]
    mv += [(f'e{q}{t}{r}', off, False) for off in range(6, 0, -1)]
    s2, pr = run(s, mv)
    assert s2 == [t] * 4 + [r] * 6 + ['w'], s2
    nm = f'lap_{q}{r}'
    emit(nm, ' (w : Word)', f'K {R([q] * 6 + ["w"])} {R([r] * 6 + ["w"])}', PULLF(t, t, PULLF(t, t, pr)),
         f'the shared lap: {q}^6 w ~ {r}^6 w')
    RULES[nm] = Rule(nm, [q] * 6, [r] * 6, (lambda nm: lambda w: f'({nm} {ARGS} {w})')(nm))
ALL = list(RULES)

# 3. the frame of the cubes: the act of three cubes is a cube with a lap, [a^3 b^3 c^3] ~ m^9, at all 27
def mid(a, b, c):
    if a == b: return c
    if b == c: return a
    if a == c: return other(a, b)
    return b
for a, b, c in itertools.product(LET, repeat=3):
    m = mid(a, b, c)
    s = [a] * 3 + [b] * 3 + [c] * 3; t = [m] * 9
    s2, pr = run(s, path(s, t, ALL))
    assert s2 == t
    tree = f'(tri (tri {a} {a} {a}) (tri {b} {b} {b}) (tri {c} {c} {c}))'
    emit(f'atom_{a}{b}{c}', '', f'K {tree} {R(t)}', TR(flat([a] * 3, [b] * 3, [c] * 3), pr),
         f'at the frame of the cubes the act of three loads is a load with a lap: [{a}^3 {b}^3 {c}^3] ~ {m}^9')
# 4. so every closing holds at the frame of the cubes: [X X u] ~ m^18 u for X = [a^3 b^3 c^3]
for a, b, c in itertools.product(LET, repeat=3):
    m = mid(a, b, c)
    X = f'(tri (tri {a} {a} {a}) (tri {b} {b} {b}) (tri {c} {c} {c}))'
    M9 = R([m] * 9)
    at = f'(atom_{a}{b}{c} {ARGS})'
    pr = chain([C1(X, 'u', at), C2(M9, 'u', at), flat([m] * 9, [m] * 9, ['u'])])
    emit(f'close_{a}{b}{c}', ' (u : Word)', f'K (tri {X} {X} u) {R([m] * 18 + ["u"])}', pr,
         f'the closing at the frame of the cubes, X = [{a}^3 {b}^3 {c}^3]: [X X u] ~ {m}^18 u, three laps')
# 5. Artin A2 at (B^4 T^3, T^3 B^4): x y x ~ y x y
x, y = list('BBBBTTT'), list('TTTBBBB')
s = x + y + x; t = y + x + y
s2, p1 = run(s, [('lap_TB', 4, False)])
assert s2 == list('B' * 18 + 'TTT')
mv = [('lap_TB', 11, False)] + [('lapx_TB', i + 6 * j, False) for j in range(3) for i in (2, 1, 0)]
t2, p2 = run(t, mv)
assert t2 == s2, ''.join(t2)
emit('artin_B4T3', '', f'K (tri {R(x)} {R(y)} {R(x)}) (tri {R(y)} {R(x)} {R(y)})',
     chain([flat(x, y, x), p1, SY(p2), SY(flat(y, x, y))]),
     'Artin A2 at x = B^4 T^3, y = T^3 B^4: [x y x] ~ [y x y] (both are B^18 T^3)')
# 6. the dual law at three-letter words: Y X w ~ X Z w ~ Z Y w
for X, Y, Z in (('FFT', 'BBF', 'TTB'), ('FFB', 'TTF', 'BBT'), ('FBB', 'TFF', 'BTT'), ('FTT', 'BFF', 'TBB')):
    for (p, q), nm in (((Y, X), 'a'), ((X, Z), 'b')):
        r_, s_ = ((X, Z), (Z, Y)) if nm == 'b' else ((Y, X), (X, Z))
        s = list(r_[0] + r_[1]) + ['w']; t = list(s_[0] + s_[1]) + ['w']
        s2, pr = run(s, path(s, t, ALL))
        emit(f'dual_{X}_{nm}', ' (w : Word)', f'K {R(s)} {R(t)}', pr,
             f'the dual law at ({X}, {Y}, {Z}): {r_[0]} {r_[1]} w ~ {s_[0]} {s_[1]} w')
# 7. the braid at the 21 pairs of three-letter words that braid in the least model
three = [''.join(w) for w in itertools.product(LET, repeat=3)]
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import env
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'common'))
from closed import close_exchanges
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..'))   # relabel.py, for the generators of lean/
from relabel import relabel, priors_of, EARLIER  # noqa: E402
nb = 0
for X, Y in itertools.combinations(three, 2):
    if env.W(X + Y + X) != env.W(Y + X + Y): continue
    s = list(X + Y + X); t = list(Y + X + Y)
    s2, pr = run(s, path(s, t, ALL))
    tx, ty = f'(tri {X[0]} {X[1]} {X[2]})', f'(tri {Y[0]} {Y[1]} {Y[2]})'
    emit(f'braid_{X}_{Y}', '', f'K (tri {tx} {ty} {tx}) (tri {ty} {tx} {ty})',
         chain([flat(X, Y, X), pr, SY(flat(Y, X, Y))]), f'the braid at ({X}, {Y}): [X Y X] ~ [Y X Y]')
    nb += 1
assert nb == 21, nb

HEAD = """module

prelude
public import Base6

/-! Ties of words derived from the eleven lines (generated by
`results/src/shells/gen_closings.py`). The lap crosses every letter and is shared; at the frame of the cubes the act of
three loads is a load with a lap, so every closing holds there with no further line; Artin A2 at (B^4 T^3, T^3 B^4);
the dual law at three-letter words; the braid at the 21 pairs of three-letter words that braid in the least model.
Each theorem takes the eleven lines as hypotheses (no axiom); no `Init`. -/

set_option linter.unusedVariables false

@[expose] public section

namespace Tristar3
namespace CubeClosings

/-- the middle place cancels: the carry, the nest and the two pulls -/
theorem cancel_2 {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop}
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (a c u v : Word)
    (h : K (tri a u c) (tri a v c)) : K u v :=
  pullF a a u v (pullB c a _ _ (Base6.trans meet nest pullF (nest a a u c a)
    (Base6.trans meet nest pullF (carry _ _ a a h) (Base6.symm meet nest pullF (nest a a v c a)))))

"""
FOOT = "end CubeClosings\nend Tristar3\n\n" + ''.join(f'#print axioms Tristar3.CubeClosings.{n}\n' for n in names_out)
open(sys.argv[1], 'w', encoding='utf-8').write(relabel(close_exchanges(HEAD + '\n'.join(out) + '\n' + FOOT),
                                                         priors_of(*EARLIER))[0])
print(f'NATIVE:{len(names_out)}')
