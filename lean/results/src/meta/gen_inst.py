#!/usr/bin/env python3
"""Writes MetaInst.lean: the closing of the fifth powers at the letters, the lap powers passing the letters, and mirror
cancellation read through the reversal at named written pairs, each built along the words by the lemmas of
MetaClose.lean. Every regrouping is written by one normal form (the right comb), with no search.

    python3 -I gen_inst.py OUT      writes OUT/MetaInst.lean (OUT a folder)

The letters are (x, y, z) = (T, F, B), as in the article. A word is a letter or a triple of words."""
import os, re, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'common'))
from closed import close_exchanges
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..'))   # relabel.py, for the generators of lean/
from relabel import relabel, priors_of, EARLIER  # noqa: E402

C5 = 'carry pullF pullB meet nest'
C11 = 'carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest'
LET = {'x': 'T', 'y': 'F', 'z': 'B'}
NAME = {'T': 'x', 'F': 'y', 'B': 'z'}


# ---------------------------------------------------------------- words
def w(t):
    """a word as Lean"""
    if isinstance(t, str):
        return t
    return f'(tri {w(t[0])} {w(t[1])} {w(t[2])})'


def s5(t):
    """the image at the frame of the fifth powers: each letter a to [a [a a a] a], a palindrome"""
    if isinstance(t, str):
        if t in ('T', 'F', 'B'):
            return (t, (t, t, t), t)
        return t
    return (s5(t[0]), s5(t[1]), s5(t[2]))


def mirror(t):
    """the word read backwards"""
    if isinstance(t, str):
        return t
    return (mirror(t[2]), mirror(t[1]), mirror(t[0]))


def flat(t):
    return [t] if isinstance(t, str) else flat(t[0]) + flat(t[1]) + flat(t[2])


def comb(seq):
    return seq[0] if len(seq) == 1 else (seq[0], seq[1], comb(seq[2:]))


def enc(t):
    """a name for a written word: letters x y z, a triple o...c"""
    return NAME[t] if isinstance(t, str) else 'o' + enc(t[0]) + enc(t[1]) + enc(t[2]) + 'c'


def count(t):
    return len(flat(t))


# ---------------------------------------------------------------- proofs (None: the two sides are one word)
def tr(p, q):
    if p is None:
        return q
    if q is None:
        return p
    return ('tr', p, q)


def sy(p):
    return None if p is None else ('sy', p)


def k1(b, c, p):
    return None if p is None else ('k1', b, c, p)


def k2(a, c, p):
    return None if p is None else ('k2', a, c, p)


def k3(a, b, p):
    return None if p is None else ('k3', a, b, p)


def render(p):
    k = p[0]
    if k == 'tr':
        return f'(MetaClose.tr {C5} {render(p[1])} {render(p[2])})'
    if k == 'sy':
        return f'(MetaClose.sy {C5} {render(p[1])})'
    if k in ('gl', 'n3'):
        return f'(MetaClose.{k} {C5} ' + ' '.join(w(x) for x in p[1:]) + ')'
    if k in ('k1', 'k2', 'k3'):
        return f'(MetaClose.{k} {C5} {w(p[1])} {w(p[2])} {render(p[3])})'
    if k == 'raw':
        return p[1]
    raise ValueError(k)


def merge(X, Y, Z):
    """[X Y Z] with X, Y, Z right combs, to the right comb of its letters"""
    if isinstance(X, str):
        if isinstance(Y, str):
            return None, (X, Y, Z)
        b1, b2, Y1 = Y
        q, c = merge(b2, Y1, Z)
        return tr(('n3', X, b1, b2, Y1, Z), k3(X, b1, q)), (X, b1, c)
    a1, a2, X1 = X
    q, c = merge(X1, Y, Z)
    return tr(('gl', a1, a2, X1, Y, Z), k3(a1, a2, q)), (a1, a2, c)


def norm(t):
    """a proof of t ~ the right comb of its letters"""
    if isinstance(t, str):
        return None, t
    (px, cx), (py, cy), (pz, cz) = norm(t[0]), norm(t[1]), norm(t[2])
    p0 = tr(k1(t[1], t[2], px), tr(k2(cx, t[2], py), k3(cx, cy, pz)))
    q, c = merge(cx, cy, cz)
    return tr(p0, q), c


def regroup(s, t):
    """a proof of s ~ t, two bracketings of one string; None if they are one word"""
    if s == t:
        return None
    (ps, cs), (pt, ct) = norm(s), norm(t)
    assert cs == ct, (s, t)
    return tr(ps, sy(pt))


def proof(p, word):
    return f'(MetaClose.rf {C5} {w(word)})' if p is None else render(p)


# ---------------------------------------------------------------- the lap powers
PL, QL = ('T', ('T', 'T', 'T'), 'T'), 'T'   # the lap at the letter T, [[T [T T T] T] T w] = T^6 w
LEAF = ('L',)


def ctx(t):
    """the lap power at which the word closes: a leaf per letter, composed as lam_act composes them"""
    if isinstance(t, str):
        return LEAF
    return ('C', ctx(t[2]), ('C', ctx(t[1]), ctx(t[0])))


def PQ(c):
    if c == LEAF:
        return PL, QL
    P1, Q1 = PQ(c[1])
    P2, Q2 = PQ(c[2])
    return (P1, Q1, P2), Q2


def pass_(c, t):
    """a proof term of [P Q t] ~ [t P Q], P Q the lap power c"""
    if c != LEAF:
        return f'(MetaClose.pass_comp {C5} {pass_(c[1], t)} {pass_(c[2], t)})'
    if isinstance(t, str):
        return f'(pass_{NAME[t]} {C11})'
    return f'(MetaClose.pass_act {C5} {pass_(c, t[0])} {pass_(c, t[1])} {pass_(c, t[2])})'


# ---------------------------------------------------------------- the file
def parse(s):
    """a written word: a letter x y z, or (a b c)"""
    s = s.replace('(', ' ( ').replace(')', ' ) ').split()
    def go(i):
        if s[i] == '(':
            a, i = go(i + 1); b, i = go(i); c, i = go(i)
            assert s[i] == ')'
            return (a, b, c), i + 1
        return LET[s[i]], i + 1
    t, i = go(0)
    assert i == len(s)
    return t


def show(t):
    return NAME[t] if isinstance(t, str) else '[' + ' '.join(show(x) for x in t) + ']'


# the pairs: name, u, v, and which statements are written at it
PAIRS = [
    ('p5a', '(x z (y y x))', '(y y (x z y))', ('mc', 'm9')),
    ('p5b', '(x z (y y x))', '((y y x) z y)', ('mc', 'm9')),
    ('p7', '(x y (z (x x y) z))', '((z y x) (x y z) x)', ('mc',)),
    ('p5pal', '(x (y z y) x)', '(z (y x y) z)', ('m9',)),
]

HEAD = '''module

prelude
public import Base6
public import ENative
public import MetaClose

/-! Written by `results/src/meta/gen_inst.py`. The closing of the fifth powers at each written word: `lam_N` ties
`[s5(m) m' w]` to a lap power in front of every word `w`, for the word `m` named `N`, its image `s5(m)` at the frame
of the fifth powers (each letter `a` to the palindrome `[a [a a a] a]`) and `m'` the word read backwards. At the
letters it is the sixth-power tie (`ThmEN.lapF_w`, `ThmEN.lapB_w`), and at a triple it is `MetaClose.lam_act`, with
the lap powers passing the images (`pass_x`, `pass_y`, `pass_z` at the letters, from `ThmEN.lapC_F`, `ThmEN.lapC_B`
and regrouping; `MetaClose.pass_act`, `MetaClose.pass_comp` above them). At each named pair `(u, v)` of one count:
`mc_P`, mirror cancellation read through the reversal (the images of the words read backwards tied give `u ~ v`;
where a theorem of the lines ties the images, that theorem read at the act read backwards, `MetaMirror`, gives the
premise, and only then is it mirror cancellation itself); `m9f_P` and `m9b_P`,
in every relation holding the eleven lines, the images tied exactly when the words read backwards are (at a pair of
palindromes, `p5pal`, mirror cancellation itself); `fifth_yx`, the closing at the letters: the fifth powers of `y`
and `x` tied give `y ~ x`. No statement quantifies over acts, frames or relations.
Names: the letters x y z, a triple `o..c`. Each a term over the lines it names, with no axiom. -/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Tristar3
namespace MetaInst

section Lines
variable {Word : Type} {tri : Word → Word → Word → Word} {F B T : Word} {K : Word → Word → Prop}
variable (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
  (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
  (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
variable (eBTF : ∀ w : Word, K (tri B T (tri T T w)) (tri T T (tri T F w)))
  (eFTB : ∀ w : Word, K (tri F T (tri T T w)) (tri T T (tri T B w)))
  (eTFB : ∀ w : Word, K (tri T F (tri F F w)) (tri F F (tri F B w)))
  (eBFT : ∀ w : Word, K (tri B F (tri F F w)) (tri F F (tri F T w)))
  (eTBF : ∀ w : Word, K (tri T B (tri B B w)) (tri B B (tri B F w)))
  (eFBT : ∀ w : Word, K (tri F B (tri B B w)) (tri B B (tri B T w)))
variable (meet : ∀ a b c : Word, K a c → K b c → K a b)
  (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
'''



def main(out):
    L = [HEAD]
    names = []

    def thm(name, doc, stmt, body):
        L.append(f'/-- {doc} -/\ntheorem {name} {stmt} :=\n  {body}\n')
        names.append(name)

    # the letters
    thm('six5', 'the fifth power and the letter, glued: `[[a [a a a] a] a w] ~ [a a [a a [a a w]]]`',
        '(a w : Word) : K (tri (tri a (tri a a a) a) a w) (tri a a (tri a a (tri a a w)))',
        f'MetaClose.tr {C5} (MetaClose.gl {C5} a (tri a a a) a a w) (MetaClose.n3 {C5} a a a a (tri a a w))')
    lap = f'(tri {w(PL)} {QL} w)'
    thm('lam_x', 'the closing at `x`: its image and the letter are the lap, word for word',
        f': ∀ w : Word, K (tri {w(s5("T"))} T w) {lap}', f'fun w => MetaClose.rf {C5} {lap}')
    for n, l, lw in (('y', 'F', 'lapF_w'), ('z', 'B', 'lapB_w')):
        thm(f'lam_{n}', f'the closing at `{n}`: the sixth power of `{n}` is the lap (`ThmEN.{lw}`)',
            f': ∀ w : Word, K (tri {w(s5(l))} {l} w) {lap}',
            f'fun w => MetaClose.tr {C5} (six5 {C11} {l} w) (MetaClose.tr {C5} (ThmEN.{lw} {C11} w) '
            f'(MetaClose.sy {C5} (six5 {C11} T w)))')
    thm('pass_x', 'the lap passes `x`: a regrouping', f': K (tri {w(PL)} {QL} T) (tri T {w(PL)} {QL})',
        proof(regroup((PL, QL, 'T'), ('T', PL, QL)), None))
    for n, l, lc in (('y', 'F', 'lapC_F'), ('z', 'B', 'lapC_B')):
        X, Y = (PL, QL, l), (l, PL, QL)
        ch = tr(regroup(('T', X, 'T'), comb(flat(('T', X, 'T')))),
                tr(sy(('raw', f'(ThmEN.{lc} {C11} T T)')), regroup(comb(flat(('T', Y, 'T'))), ('T', Y, 'T'))))
        thm(f'pass_{n}', f'the lap passes `{n}`: `ThmEN.{lc}` between two `x`, pulled through the middle place',
            f': K (tri {w(PL)} {QL} {l}) (tri {l} {w(PL)} {QL})',
            f'MetaClose.mp {C5} T T _ _ {render(ch)}')

    done = set()

    def lam(m):
        """the theorem lam_<enc m>, written once; returns its name"""
        nm = 'lam_' + enc(m)
        if nm in done or isinstance(m, str):
            return nm
        p, q, r = m
        for x in (p, q, r):
            lam(x)
        P, Q = PQ(ctx(m))
        body = (f'fun w => MetaClose.lam_act {C5} ({lam(p)} {C11} w) ({lam(q)} {C11} w) ({lam(r)} {C11} w) '
                f'{pass_(ctx(r), s5(q))} {pass_(ctx(r), s5(p))} {pass_(ctx(q), s5(p))} w')
        thm(nm, f'the closing at `{show(m)}`, carried by the act',
            f': ∀ w : Word, K (tri {w(s5(m))} {w(mirror(m))} w) (tri {w(P)} {w(Q)} w)', body)
        done.add(nm)
        return nm

    def at(text, x):
        """a term written at the leaf `w`, read at the word x"""
        assert 'fun w' not in text, text
        return re.sub(r"(?<![A-Za-z0-9_.'])w(?![A-Za-z0-9_'])", lambda _: w(x), text)

    def hPQ(a, b, x):
        """the two lap powers of a and b tied in front of the word x, by regrouping"""
        (P, Q), (Pv, Qv) = PQ(ctx(a)), PQ(ctx(b))
        p = regroup((P, Q, 'w'), (Pv, Qv, 'w'))
        return at(proof(p, (P, Q, "w")), x)

    def close(way, a, b):
        """`MetaClose.close_fwd` or `close_bwd` at the closings of a and b, each tie in front of one word read at the
        word the lemma reads it, the reading backwards of a"""
        x = mirror(a)
        return f'MetaClose.close_{way} {C5} ({lam(a)} {C11} {w(x)}) ({lam(b)} {C11} {w(x)}) {hPQ(a, b, x)} h'

    for name, us, vs, what in PAIRS:
        u, v = parse(us), parse(vs)
        assert count(u) == count(v)
        ub, vb = mirror(u), mirror(v)
        for x in (u, v, ub, vb):
            lam(x)
        pair = f'`{show(u)}` and `{show(v)}`'
        if 'mc' in what:
            thm(f'mc_{name}', f'mirror cancellation at {pair}, read through the reversal: the images of the two words '
                'read backwards tied give the words tied (a theorem tying the images, read at the reversed act, gives '
                'this premise)',
                f'(h : K {w(s5(ub))} {w(s5(vb))}) : K {w(u)} {w(v)}',
                close('fwd', ub, vb))
        if 'm9' in what:
            thm(f'm9f_{name}', f'at {pair}, the images tied give the words read backwards tied',
                f'(h : K {w(s5(u))} {w(s5(v))}) : K {w(ub)} {w(vb)}',
                close('fwd', u, v))
            thm(f'm9b_{name}', f'at {pair}, the words read backwards tied give the images tied',
                f'(h : K {w(ub)} {w(vb)}) : K {w(s5(u))} {w(s5(v))}',
                close('bwd', u, v))

    six = ('T', 'T', ('T', 'T', 'T'))
    thm('fifth_yx', 'the closing at the letters: the fifth powers of `y` and `x` tied give `y ~ x`, the sixth powers '
        'glued (`MetaClose.g6`) and tied (`ThmEN.lapF_w`), then `MetaClose.close_fwd`',
        f'(h : K {w(("F", "F", ("F", "F", "F")))} {w(six)}) : K F T',
        f'MetaClose.close_fwd {C5} (MetaClose.tr {C5} (MetaClose.g6 {C5} F F) (MetaClose.tr {C5} '
        f'(ThmEN.lapF_w {C11} F) (MetaClose.sy {C5} (MetaClose.g6 {C5} T F)))) '
        f'(MetaClose.rf {C5} (tri {w(six)} T F)) (MetaClose.rf {C5} (tri {w(six)} T F)) h')
    L.append('end Lines\n\nend MetaInst\nend Tristar3\n')
    L.append(''.join(f'#print axioms Tristar3.MetaInst.{n}\n' for n in names))
    open(f'{out}/MetaInst.lean', 'w', encoding='utf-8').write(relabel(close_exchanges('\n'.join(L)), priors_of(*EARLIER))[0])
    print(f'MetaInst.lean: {len(names)} theorems')


if __name__ == '__main__':
    main(sys.argv[1])
