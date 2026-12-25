#!/usr/bin/env python3
"""Write LoopsChain: the closing loops at the words of three letters, each tie a chain of the lines.

The closing of prelude/Closing.lean at k = 1 is `[X X u] ~ lap u` for a word X of three letters. At a letter's cube
it is a theorem of the lines. At each of the 24 other words the lines give a loop that X X closes, as one tie of two
words of one length in front of every word:

    X X y x w ~ x y lap w        (18 words: X has a repeated letter p)
    X X z y x w ~ x y z lap w    (6 words: X has three letters)

Here x, y, z are turns, or reverses of turns, of TriStars at one shared load p. The turn of the k-th TriStar at the
load p is the word p^k r^3 p^(3-k), and its reverse is p^k q^3 p^(3-k), with r the letter before p and q the letter
after p in the order T, F, B (k = 0, 1, 2). The file states these ties and no more: the lines have no inverse, and
what the ties say of the closing is not a theorem here.

Also written: the laps of F and B tie to the lap of T (`lap_F`, `lap_B`), the turn of the first TriStar is one word
at the three loads (`turn_TF`, `turn_FB`), and a turn followed by its reverse is two laps (`back_*`, 9). `lap_F` and
`lap_B` have the statements of `RG.Orb3.lapF` and `RG.Orb3.lapB`, proved here from the lines since the chains step
by them.

How the chains are found. TURNS below lists, for each X, the turns x, y (, z): data, and no proof rests on it. For
each row a shortest chain between the two words is searched from both ends over the words of one length, by the six
exchanges at any place and the laps of F and B, and Lean checks every step of it. A row with no chain stops the
generator. What the table does fix is which loop is written, one per word, and it is not the only one: at TTF the
same search also finds a square at the load F (x = BBBFFF, y = FFTTTF), and each hexagon is written at one load.

Proof terms: a word is a nested triple of atoms and a proof is (lhs, rhs, term) over the lemmas of
prelude/Base6.lean.

usage: gen_loops.py OUT.lean     (prints one line per theorem)
"""
import sys

LET = 'TFB'
PREV = {'T': 'B', 'F': 'T', 'B': 'F'}
NEXT = {'T': 'F', 'F': 'B', 'B': 'T'}
EX = [('B', 'T', 'F'), ('F', 'T', 'B'), ('T', 'F', 'B'), ('B', 'F', 'T'), ('T', 'B', 'F'), ('F', 'B', 'T')]
HYPS = 'carry pullF pullB meet nest eBTF eFTB eTFB eBFT eTBF eFBT'
# X: the turns x, y (, z), each "load, k, cube": the word load^k cube^3 load^(3-k)
TURNS = {
    'TTF': 'T2B T0B', 'TTB': 'T2F T0F', 'TFT': 'T1B T2F', 'TFF': 'F0B F1T', 'TFB': 'T1B T2B T0F', 'TBT': 'T1F T2B',
    'TBF': 'T1F T2F T0B', 'TBB': 'B0F B1T', 'FTT': 'T0B T1F', 'FTF': 'F1B F2T', 'FTB': 'F1B F2B F0T', 'FFT': 'F2B F0B',
    'FFB': 'F2T F0T', 'FBT': 'T0B T1B T2B', 'FBF': 'F1T F2B', 'FBB': 'B0T B1F', 'BTT': 'T0F T1B', 'BTF': 'F0T F1T F2T',
    'BTB': 'B1F B2T', 'BFT': 'T0F T1F T2F', 'BFF': 'F0T F1B', 'BFB': 'B1T B2F', 'BBT': 'B2F B0F', 'BBF': 'B2T B0T',
}


# ---- proof terms
def show(t):
    return t if isinstance(t, str) else '(tri %s %s %s)' % tuple(show(x) for x in t)


def atoms(t):
    return [t] if isinstance(t, str) else atoms(t[0]) + atoms(t[1]) + atoms(t[2])


def spine(L):
    assert len(L) % 2 == 1, L
    return L[0] if len(L) == 1 else (L[0], L[1], spine(L[2:]))


class P:
    def __init__(self, l, r, t):
        self.l, self.r, self.t = l, r, t


def refl(t):
    return P(t, t, '(Base6.refl meet nest pullF %s)' % show(t))


def isrefl(p):
    return p.t.startswith('(Base6.refl')


def trans(p, q):
    assert p.r == q.l, (show(p.r), show(q.l))
    if isrefl(p):
        return q
    if isrefl(q):
        return p
    return P(p.l, q.r, '(Base6.trans meet nest pullF %s %s)' % (p.t, q.t))


def symm(p):
    if isrefl(p):
        return P(p.r, p.l, p.t)
    return P(p.r, p.l, '(Base6.symm meet nest pullF %s)' % p.t)


def chain(*ps):
    r = ps[0]
    for p in ps[1:]:
        r = trans(r, p)
    return r


def c1(p, b, c):
    if p.l == p.r:
        return refl((p.l, b, c))
    return P((p.l, b, c), (p.r, b, c), '(Base6.c1_of carry pullF pullB meet nest %s %s %s %s %s)'
             % (show(p.l), show(p.r), show(b), show(c), p.t))


def c2(p, a, c):
    if p.l == p.r:
        return refl((a, p.l, c))
    return P((a, p.l, c), (a, p.r, c), '(carry %s %s %s %s %s)' % (show(p.l), show(p.r), show(a), show(c), p.t))


def c3(p, a, b):
    if p.l == p.r:
        return refl((a, b, p.l))
    return P((a, b, p.l), (a, b, p.r), '(Base6.c3_of carry pullF pullB meet nest %s %s %s %s %s)'
             % (show(p.l), show(p.r), show(a), show(b), p.t))


def glue(a, b, c, d, e):
    return P(((a, b, c), d, e), (a, b, (c, d, e)),
             '(Base6.glue_of carry pullF pullB meet nest %s %s %s %s %s)' % tuple(map(show, (a, b, c, d, e))))


def n23(a, b, c, d, e):
    return P((a, (b, c, d), e), (a, b, (c, d, e)),
             '(Base6.n23 carry pullF pullB meet nest %s %s %s %s %s)' % tuple(map(show, (a, b, c, d, e))))


def merge3(L1, L2, L3):
    s1, s2, s3 = spine(L1), spine(L2), spine(L3)
    if len(L1) >= 3:
        return trans(glue(L1[0], L1[1], spine(L1[2:]), s2, s3), c3(merge3(L1[2:], L2, L3), L1[0], L1[1]))
    if len(L2) >= 3:
        return trans(n23(L1[0], L2[0], L2[1], spine(L2[2:]), s3), c3(merge3([L2[1]], L2[2:], L3), L1[0], L2[0]))
    return refl((s1, s2, s3))


def norm(t):
    """t tied to the spine of its atoms"""
    if isinstance(t, str):
        return refl(t)
    p, q, r = t
    hp, hq, hr = norm(p), norm(q), norm(r)
    sp, sq, sr = hp.r, hq.r, hr.r
    return trans(chain(c1(hp, q, r), c2(hq, sp, r), c3(hr, sp, sq)), merge3(atoms(sp), atoms(sq), atoms(sr)))


def eqp(t1, t2):
    """two bracketings of one row of atoms"""
    assert atoms(t1) == atoms(t2), (atoms(t1), atoms(t2))
    return trans(norm(t1), symm(norm(t2)))


def lift_pairs(p, L, i):
    for k in range(i - 2, -1, -2):
        p = c3(p, L[k], L[k + 1])
    return p


def apply_at(inst, A, B, L, i):
    """the row L (letters, then the tail atom) with A at place i rewritten to B; inst(w) proves
    spine(A + [w]) ~ spine(B + [w]), A of even length. A proof of spine(L) ~ spine(L[:i] + B + L[i+len(A):])."""
    r = len(A)
    assert L[i:i + r] == list(A) and len(L) > i + r, (L, i, A)
    R = L[i + r:]
    L2 = L[:i] + list(B) + R
    if i % 2 == 0:
        p = inst(spine(R))
        assert p.l == spine(L[i:]) and p.r == spine(L2[i:])
        return lift_pairs(p, L, i)
    p = inst(R[0])
    q = c2(p, L[i - 1], spine(R[1:]))
    loc = chain(eqp(spine(L[i - 1:]), q.l), q, eqp(q.r, spine(L2[i - 1:])))
    return lift_pairs(loc, L, i - 1)


def cancel_pre(p, j):
    """from spine(X + U) ~ spine(X + V), X of even length j: spine(U) ~ spine(V), by pullF pair by pair"""
    for _ in range(j // 2):
        (x, y, su), (x2, y2, sv) = p.l, p.r
        assert (x, y) == (x2, y2)
        p = P(su, sv, '(pullF %s %s %s %s %s)' % (show(x), show(y), show(su), show(sv), p.t))
    return p


# ---- the moves and the search
EXRULES = []
for _k, (_p, _q, _r) in enumerate(EX):
    EXRULES.append((_p + _q * 3, _q * 3 + _r, ('ex', _k)))
    EXRULES.append((_q * 3 + _r, _p + _q * 3, ('ex', _k)))
LAPRULES = []
for _x in 'FB':
    LAPRULES.append((_x * 6, 'T' * 6, ('lap', _x)))
    LAPRULES.append(('T' * 6, _x * 6, ('lap', _x)))


def search(a, b, rules, cap=4000000):
    """a shortest list of moves (from, to, tag, place, A, B) from the word a to the word b, searched from both ends"""
    if a == b:
        return []

    def nbrs(s):
        for A, B, tag in rules:
            i = s.find(A)
            while i != -1:
                yield s[:i] + B + s[i + len(A):], (tag, i, A, B)
                i = s.find(A, i + 1)
    pa, pb = {a: None}, {b: None}
    fa, fb = [a], [b]
    while fa and fb and len(pa) + len(pb) < cap:
        fwd = len(fa) <= len(fb)
        fr, par, oth = (fa, pa, pb) if fwd else (fb, pb, pa)
        nf, hit = [], None
        for s in fr:
            for t, mv in nbrs(s):
                if t in par:
                    continue
                par[t] = (s, mv)
                nf.append(t)
                if t in oth:
                    hit = t
                    break
            if hit:
                break
        if fwd:
            fa = nf
        else:
            fb = nf
        if hit:
            st, s = [], hit
            while pa[s] is not None:
                s0, (tag, i, A, B) = pa[s]
                st.append((s0, s, tag, i, A, B))
                s = s0
            st.reverse()
            s = hit
            while pb[s] is not None:
                s1, (tag, i, A, B) = pb[s]
                st.append((s, s1, tag, i, B, A))
                s = s1
            return st
    raise SystemExit('gen_loops: no chain from %s to %s' % (a, b))


def inst_of(tag, A):
    if tag[0] == 'ex':
        p, q, r = EX[tag[1]]

        def base(w):
            return P(spine([p, q, q, q, w]), spine([q, q, q, r, w]), '(Base6.exch_of carry pullF pullB meet nest e%s%s%s %s)' % (p, q, r, show(w)))
        fwd = A == p + q * 3
    else:
        x = tag[1]

        def base(w):
            return P(spine(list(x * 6) + [w]), spine(list('T' * 6) + [w]), '(lap_%s %s %s)' % (x, HYPS, show(w)))
        fwd = A == x * 6
    return base if fwd else (lambda w: symm(base(w)))


def run(moves, a, tail):
    """the proof of spine(a + tail) ~ spine(b + tail) along the moves"""
    p = refl(spine(list(a) + tail))
    for s0, _s1, tag, i, A, B in moves:
        p = trans(p, apply_at(inst_of(tag, A), A, B, list(s0) + tail, i))
    return p


# ---- the statements
def tword(p, k, c):
    return p * k + c * 3 + p * (3 - k)


def ttree(p, k, c, rest):
    if k == 0:
        return ((c, c, c), (p, p, p), rest)
    if k == 1:
        return (p, (c, c, c), (p, p, rest))
    return (p, p, ((c, c, c), p, rest))


def laptree(rest):
    return ('T', 'T', ('T', 'T', ('T', 'T', rest)))


def parse(s):
    return [(t[0], int(t[1]), t[2]) for t in s.split()]


def tname(t):
    p, k, c = t
    return '`%s`, the %s of TriStar %d at the load `%s`' % (tword(*t), 'turn' if c == PREV[p] else 'reverse turn', k, p)


LINES = '''variable {Word : Type} {tri : Word → Word → Word → Word} {F B T : Word} {K : Word → Word → Prop}
variable (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
    (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
    (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
    (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
    (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include carry pullF pullB meet nest eBTF eFTB eTFB eBFT eTBF eFBT
'''
HEAD = '''module

prelude
public import Base6

/-! The closing loops at the words of three letters (generated by `lemmas/src/gen_loops.py`).
The closing of `Closing.lean` at `k = 1` is `[X X u] ~ lap u`, `X` a word of three letters and
`lap u = [T T [T T [T T u]]]`. At each of the 24 words `X` other than a letter's cube the lines give a loop that
`X X` closes, one written per word (it is not the only one). The turn of the k-th TriStar at the load `p` is the word
`p^k r^3 p^(3-k)` and its reverse is `p^k q^3 p^(3-k)`, `r` the letter before `p` and `q` the letter after `p` in the
order `T, F, B`.
`lap_F`, `lap_B`: the laps of the letters tie (the statements of `RG.Orb3.lapF`, `RG.Orb3.lapB`, proved here from the
lines since the chains step by them). `turn_TF`, `turn_FB`: the turn of the first TriStar is one word at the three
loads. `back_*` (9): a turn and then its reverse are two laps. `square_*` (18): for `X` with a repeated letter `p`,
`X X y x w ~ x y lap w`, with `x`, `y` turns or reverses of turns of two TriStars at the load `p`. `hexagon_*` (6): for
`X` of three letters, `X X z y x w ~ x y z lap w`, with the three TriStars at one load. The lap is written as in
`Closing.lean`. Each a theorem over the eleven lines (no axiom); no `Init`. Each exchange step is a
line, a closed tie at its pivot, at the word of the step (`Base6.exch_of`). The file states these ties and no more: the
names `square` and `hexagon` name the shape of the tie, the lines have no inverse, and what the ties say of the closing
at `X` is not a theorem here. -/

@[expose] public section

namespace Tristar3
namespace LoopsChain

set_option linter.unusedSectionVars false

section Lines
'''


def main(out):
    S = [HEAD, LINES, '\n']
    names, log = [], []

    def emit(name, doc, pr, flat, n):
        S.append('/-- %s -/\ntheorem %s (w : Word) : K %s %s :=\n  %s\n' % (doc, name, show(pr.l), show(pr.r), pr.t))
        names.append(name)
        log.append('%s: %s, %d moves' % (name, flat, n))

    def prove(a, b, lt, rt, rules):
        mv = search(a, b, rules)
        pr = run(mv, a, ['w'])
        return chain(eqp(lt, pr.l), pr, eqp(pr.r, rt)), len(mv)

    # the laps of F and B: exchanges behind the lap of the third letter, three pairs pulled off
    for x in 'FB':
        y = 'B' if x == 'F' else 'F'
        a, b = y * 6 + x * 6, y * 6 + 'T' * 6
        mv = search(a, b, EXRULES)
        pr = cancel_pre(run(mv, a, ['w']), 6)
        assert pr.l == spine(list(x * 6) + ['w']) and pr.r == laptree('w')
        emit('lap_' + x, 'the lap of `%s` ties to the lap of `T` (%d exchanges behind the lap of `%s`, pulled off)'
             % (x, len(mv), y), pr, '%s w ~ %s w' % (x * 6, 'T' * 6), len(mv))
    rules = EXRULES + LAPRULES
    # the turn of the first TriStar, written at the three loads
    for p in 'TF':
        q = NEXT[p]
        a, b = tword(p, 0, PREV[p]), tword(q, 0, PREV[q])
        pr, n = prove(a, b, ttree(p, 0, PREV[p], 'w'), ttree(q, 0, PREV[q], 'w'), rules)
        emit('turn_%s%s' % (p, q), 'the turn of the first TriStar, written at the loads `%s` and `%s`, is one word (%d moves)'
             % (p, q, n), pr, '%s w ~ %s w' % (a, b), n)
    # a turn and then its reverse are two laps
    for p in LET:
        for k in range(3):
            t, tr = (p, k, PREV[p]), (p, k, NEXT[p])
            a, b = tword(*t) + tword(*tr), 'T' * 12
            pr, n = prove(a, b, ttree(*t, ttree(*tr, 'w')), laptree(laptree('w')), rules)
            emit('back_%s%d' % (p, k), 'the turn `%s` of TriStar %d at the load `%s` and then its reverse `%s` are two laps (%d moves)'
                 % (tword(*t), k, p, tword(*tr), n), pr, '%s %s w ~ lap lap w' % (tword(*t), tword(*tr)), n)
    # the squares and the hexagons
    for X in [a + b + c for a in LET for b in LET for c in LET]:
        if X not in TURNS:
            continue
        ts = parse(TURNS[X])
        a = X + X + ''.join(tword(*t) for t in reversed(ts))
        b = ''.join(tword(*t) for t in ts) + 'T' * 6
        lt = 'w'
        for t in ts:                      # x innermost: X X ... y x w
            lt = ttree(*t, lt)
        lt = (tuple(X), tuple(X), lt)
        rt = laptree('w')
        for t in reversed(ts):            # x outermost: x y ... lap w
            rt = ttree(*t, rt)
        pr, n = prove(a, b, lt, rt, rules)
        kind = 'square' if len(ts) == 2 else 'hexagon'
        who = ', '.join('`%s` = %s' % (v, tname(t)) for v, t in zip('xyz', ts))
        form = '`X X y x w ~ x y lap w`' if kind == 'square' else '`X X z y x w ~ x y z lap w`'
        flat = '%s %s %s w ~ %s lap w' % (X, X, ' '.join(tword(*t) for t in reversed(ts)), ' '.join(tword(*t) for t in ts))
        emit('%s_%s' % (kind, X), 'a loop at `%s`: %s, with %s (%d moves)' % (X, form, who, n), pr, flat, n)
    assert len(names) == 37 and len(TURNS) == 24
    S.append('end Lines\n\nend LoopsChain\nend Tristar3\n\n')
    for n in names:
        S.append('#print axioms Tristar3.LoopsChain.%s\n' % n)
    open(out, 'w', encoding='utf-8').write(''.join(S))
    print('LOOPS:%d theorems (2 laps, 2 turns, 9 turns with their reverses, 18 squares, 6 hexagons)' % len(names))
    for l in log:
        print('  ' + l)


if __name__ == '__main__':
    main(sys.argv[1])
