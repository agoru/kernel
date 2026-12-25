#!/usr/bin/env python3
"""The chain engine of `gen_closings.py`, from its first line of code to the end of the path search; nothing here
writes a file. A word of letters a_1 ... a_n (n odd)
is written nested to the right, [a_1 a_2 [a_3 a_4 [...]]]; a step replaces a factor U by V inside a word by a rule
"U w ~ V w in front of every word w" (a line, or a lemma proved before it)."""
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

