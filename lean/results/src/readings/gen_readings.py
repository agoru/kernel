"""Writes Readings.lean: readings of the lines written as chains over the eleven lines, each theorem a term over the
lines it names.

  python3 -I gen_readings.py OUT    (OUT a folder)

Every tie is built by `chains.py` step by step (its two sides computed as it is written); Lean checks the whole.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..'))
from relabel import relabel, priors_of, EARLIER  # noqa: E402
from chains import (CORE, LIB, Rule, Pf, carry, chain, comb, hyp, lcomb, pullB, pullF, rebr, run, symm, t, tri,  # noqa
                    trans, find)

LINES = {
    'carry': '(carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))',
    'pullF': '(pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)',
    'pullB': '(pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)',
    'eBTF': '(eBTF : ∀ w : Word, K (tri B T (tri T T w)) (tri T T (tri T F w)))',
    'eFTB': '(eFTB : ∀ w : Word, K (tri F T (tri T T w)) (tri T T (tri T B w)))',
    'eTFB': '(eTFB : ∀ w : Word, K (tri T F (tri F F w)) (tri F F (tri F B w)))',
    'eBFT': '(eBFT : ∀ w : Word, K (tri B F (tri F F w)) (tri F F (tri F T w)))',
    'eTBF': '(eTBF : ∀ w : Word, K (tri T B (tri B B w)) (tri B B (tri B F w)))',
    'eFBT': '(eFBT : ∀ w : Word, K (tri F B (tri B B w)) (tri B B (tri B T w)))',
    'meet': '(meet : ∀ a b c : Word, K a c → K b c → K a b)',
    'nest': '(nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))',
}
EX = ['eBTF', 'eFTB', 'eTFB', 'eBFT', 'eTBF', 'eFBT']
# the exchange (p, q, r): [p q [q q w]] ~ [q q [q r w]]
PQR = {n: (n[1], n[2], n[3]) for n in EX}
SIX = ' '.join(LINES[n] for n in EX)


def K(a, b): return 'K %s %s' % (t(a), t(b))


class Out:
    def __init__(self):
        self.parts = []

    def thm(self, doc, name, binders, stmt, body):
        self.parts.append('/-- %s -/\ntheorem %s %s:\n    %s :=\n  %s\n' % (doc, name, binders + ' ' if binders else '',
                                                                          stmt, body))

    def raw(self, s):
        self.parts.append(s)


HEAD = '''module

prelude
{imports}
/-! {doc} -/

@[expose] public section

namespace Tristar3
namespace Readings

set_option linter.unusedSectionVars false

'''

CORE_VARS = '''section Core
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop}
variable %s
    %s
    %s
    %s
    %s
include carry pullF pullB meet nest
variable {F B T : Word}

''' % tuple(LINES[n] for n in CORE.split())


def lib_flips(o):
    """a tie of two rows in front of one witness gives it in front of and behind every word"""
    for n in (2, 4, 6, 8):
        X = ['p%d' % i for i in range(1, n + 1)]
        Y = ['r%d' % i for i in range(1, n + 1)]
        tw = 'tw'
        hX, hY = comb(X + [tw]), comb(Y + [tw])
        h = hyp(hX, hY, 'h')
        bind = '(%s %s %s : Word) (h : %s)' % (' '.join(X), ' '.join(Y), tw, K(hX, hY))
        c = carry('u', tw, h)
        L, R = tri(lcomb(['u'] + X), tw, tw), tri(lcomb(['u'] + Y), tw, tw)
        p = pullB(chain([rebr(L, c.lhs), c, rebr(c.rhs, R)]))
        o.thm('the flip behind (rows of %d): the tie in front of the witness `tw` gives the tie behind every word' % n,
              'flipB%d' % n, bind + ' (u : Word)', K(p.lhs, p.rhs), p.s)
        hb = hyp(lcomb([tw] + X), lcomb([tw] + Y), '(flipB%d %s %s %s %s h %s)' % (n, CORE, ' '.join(X), ' '.join(Y),
                                                                                    tw, tw))
        c = carry(tw, 'w', hb)
        p = pullF(chain([rebr(comb([tw, tw] + X + ['w']), c.lhs), c, rebr(c.rhs, comb([tw, tw] + Y + ['w']))]))
        o.thm('the flip in front (rows of %d): the tie in front of the witness gives the tie in front of every word: '
              'the flip behind at `u = tw`, carried in front of `w`, pulled along `tw tw`' % n,
              'flipF%d' % n, bind + ' (w : Word)', K(p.lhs, p.rhs), p.s)


def front_one(X, Y, ww, h):
    """the hypothesis `h`, a tie of the rows of words X, Y in front of the one word `ww`, read in front of every word
    by `flipF`: its binder and the term of its tie in front of `w`"""
    b = '(%s : %s)' % (h, K(comb(list(X) + [ww]), comb(list(Y) + [ww])))
    return b, lambda w: '(flipF%d %s %s %s %s %s %s)' % (len(X), CORE, ' '.join(t(x) for x in X),
                                                          ' '.join(t(y) for y in Y), ww, h, w)


def ground(o):
    """a cube clause at every word from its closed tie at the pivot"""
    g = '(h : K (tri b a (tri a a a)) (tri a a (tri a c a)))'
    o.thm('in front: the closed tie `[b a [a a a]] ~ [a a [a c a]]` (the witness the pivot `a`) '
          'gives the clause `[b a [a a w]] ~ [a a [a c w]]` at every word `w`',
          'ground_front', '(a b c : Word) %s' % g, '∀ w : Word, K (tri b a (tri a a w)) (tri a a (tri a c w))',
          'flipF4 %s b a a a a a a c a h' % CORE)
    o.thm('behind: the same closed tie gives `[[u b a] a a] ~ [[u a a] a c]` at every word `u`',
          'ground_back', '(a b c : Word) %s' % g, '∀ u : Word, K (tri (tri u b a) a a) (tri (tri u a a) a c)',
          'flipB4 %s b a a a a a a c a h' % CORE)
    for n in EX:
        p, q, r = PQR[n]
        gt = 'K (tri %s %s (tri %s %s %s)) (tri %s %s (tri %s %s %s))' % (p, q, q, q, q, q, q, q, r, q)
        o.thm('the line `%s` from its closed tie at the pivot `%s` (`ground_front` at the frame)' % (n, q),
              '%s_of_ground' % n, '(g : %s)' % gt, LINES[n][len(n) + 4:-1],
              'ground_front %s %s %s %s g' % (CORE, q, p, r))
        o.thm('the closed tie of the line `%s` at its pivot (the line at `w = %s`)' % (n, q),
              'ground_of_%s' % n, LINES[n], gt, '%s %s' % (n, q))


def transport(o):
    """the transport of a state across a word, in its closed form [A u B] ~ [u' B B]"""
    o.thm('the transport in front of every word: `[A u B] ~ [u\' B B]` gives `[A u W] ~ [u\' B W]`',
          'st_front', "(A u u' B : Word) (h : K (tri A u B) (tri u' B B)) (W : Word)",
          "K (tri A u W) (tri u' B W)", "flipF2 %s A u u' B B h W" % CORE)
    o.thm('the transport behind every word: `[A u B] ~ [u\' B B]` gives `[V A u] ~ [V u\' B]`',
          'st_back', "(A u u' B : Word) (h : K (tri A u B) (tri u' B B)) (V : Word)",
          "K (tri V A u) (tri V u' B)", "flipB2 %s A u u' B B h V" % CORE)

    def st(A, u, up, B, h):
        return Rule([A, u], [up, B], pf=lambda w: hyp(tri(A, u, w), tri(up, B, w),
                                                      "(st_front %s %s %s %s %s %s %s)" % (CORE, A, u, up, B, h, t(w))))
    # horizontal
    R1, R2, R3 = st('A0', 'u', "u'", 'A1', 'h1'), st('A1', 'c', "c'", 'A2', 'h2'), st('A2', 'w', "w'", 'A3', 'h3')
    s = ['A0', 'u', 'c', 'w', 'A3']
    p, s2 = run(s, [(0, R1), (1, R2), (2, R3)])
    L, R = tri('A0', tri('u', 'c', 'w'), 'A3'), tri(tri("u'", "c'", "w'"), 'A3', 'A3')
    p = chain([rebr(L, p.lhs), p, rebr(p.rhs, R)])
    o.thm('horizontal composition: three transports in a row carry the state across the act `[u c w]`',
          'st_horiz', "(A0 A1 A2 A3 u u' c c' w w' : Word) (h1 : K (tri A0 u A1) (tri u' A1 A1)) "
          "(h2 : K (tri A1 c A2) (tri c' A2 A2)) (h3 : K (tri A2 w A3) (tri w' A3 A3))", K(L, R), p.s)
    # vertical
    R1, R2, R3 = st('C', 'u0', 'u1', 'Cp', 'h1'), st('B', 'u1', 'u2', 'Bp', 'h2'), st('A', 'u2', 'u3', 'Ap', 'h3')
    s = ['A', 'B', 'C', 'u0', 'Ap', 'Bp', 'Cp']
    p, s2 = run(s, [(2, R1), (1, R2), (0, R3)])
    S = tri('Ap', 'Bp', 'Cp')
    L, R = tri(tri('A', 'B', 'C'), 'u0', S), tri('u3', S, S)
    p = chain([rebr(L, p.lhs), p, rebr(p.rhs, R)])
    o.thm('vertical composition: three transports stacked are one transport of the state `[A B C]`',
          'st_vert', "(A B C Ap Bp Cp u0 u1 u2 u3 : Word) (h1 : K (tri C u0 Cp) (tri u1 Cp Cp)) "
          "(h2 : K (tri B u1 Bp) (tri u2 Bp Bp)) (h3 : K (tri A u2 Ap) (tri u3 Ap Ap))", K(L, R), p.s)
    # the premise pushed across and pulled back
    hu = hyp(tri('A', 'u', 'B'), tri("u'", 'B', 'B'), 'hu')
    hv = hyp(tri('A', 'v', 'B'), tri("v'", 'B', 'B'), 'hv')
    p = pullB(chain([symm(hu), carry('A', 'B', hyp('u', 'v', 'h')), hv]))
    o.thm("a tie pushed across a transport: two transports from the same states and `u ~ v` give `u' ~ v'`",
          'st_push', "(A B u u' v v' : Word) (hu : K (tri A u B) (tri u' B B)) (hv : K (tri A v B) (tri v' B B)) "
                     "(h : K u v)", "K u' v'", p.s)
    bu = hyp(tri('A', 'A', 'u'), tri('A', "u'", 'B'), "(st_back %s A u u' B hu A)" % CORE)
    bv = hyp(tri('A', 'A', 'v'), tri('A', "v'", 'B'), "(st_back %s A v v' B hv A)" % CORE)
    p = pullF(chain([bu, carry('A', 'B', hyp("u'", "v'", 'h')), symm(bv)]))
    o.thm("a tie pulled back across a transport: two transports from the same states and `u' ~ v'` give "
          "`u ~ v`", 'st_pull', "(A B u u' v v' : Word) (hu : K (tri A u B) (tri u' B B)) "
                                 "(hv : K (tri A v B) (tri v' B B)) (h : K u' v')", "K u v", p.s)


def ACT(u, c, w): return tri(tri(u, 'p', 'q'), c, tri('p', 'q', w))
def IOTA(x): return tri('q', x, 'p')
def ACTS(u, c, w): return '(tri (tri %s p q) %s (tri p q %s))' % (u, c, w)


def isotope(o):
    """the isotope act [u c w]_pq = [[u p q] c [p q w]] and the sandwich [q u p]"""
    L = IOTA(ACT('u', 'c', 'w'))
    R = tri(IOTA('u'), IOTA('c'), IOTA('w'))
    o.thm('the sandwich `[q . p]` carries the isotope act to the act (nine words rebracketed)',
          'iso_hom', '(p q u c w : Word)', K(L, R), rebr(L, R).s)
    c = carry('q', 'p', hyp(tri('q', 'u', 'p'), tri('q', 'v', 'p'), 'h'))
    p = pullB(pullF(chain([rebr(comb(['q', 'q', 'u', 'p', 'p']), c.lhs), c,
                           rebr(c.rhs, comb(['q', 'q', 'v', 'p', 'p']))])))
    o.thm('the middle cancellation: `[q u p] ~ [q v p]` gives `u ~ v` (carried between `q` and `p`, pulled along '
          '`q q` in front and `p p` behind)', 'iso_mid', '(p q u v : Word) (h : K (tri q u p) (tri q v p))',
          'K u v', p.s)
    o.thm('the line `carry` at the isotope act', 'carry_iso', '(p q : Word)',
          '∀ u v a c : Word, K u v → K %s %s' % (ACTS('a', 'u', 'c'), ACTS('a', 'v', 'c')),
          'fun u v a c h => carry u v (tri a p q) (tri p q c) h')
    o.thm('the line `pullF` at the isotope act', 'pullF_iso', '(p q : Word)',
          '∀ a b u v : Word, K %s %s → K u v' % (ACTS('a', 'b', 'u'), ACTS('a', 'b', 'v')),
          'fun a b u v h => pullF p q u v (pullF (tri a p q) b (tri p q u) (tri p q v) h)')
    o.thm('the line `pullB` at the isotope act', 'pullB_iso', '(p q : Word)',
          '∀ a b u v : Word, K %s %s → K u v' % (ACTS('u', 'a', 'b'), ACTS('v', 'a', 'b')),
          'fun a b u v h => pullB p q u v (pullB a (tri p q b) (tri u p q) (tri v p q) h)')
    L = ACT(ACT('a', 'b', 'l'), 'd', 'e')
    R = ACT('a', ACT('b', 'l', 'd'), 'e')
    o.thm('the line `nest` at the isotope act (thirteen words rebracketed)', 'nest_iso',
          '(p q a b l d e : Word)', K(L, R), rebr(L, R).s)
    # the core lines at the isotope act feed the core's own derivations: the right link there, the derivation of
    # `n23` written out at the isotope act, its words written (no act passed as a function of words)
    o.thm('the isotope act carries the core: the right link of the nest at the isotope act, the derivation of `n23` '
          'written out at the isotope act over the lines above', 'n23_iso', '(p q a b c d e : Word)',
          'K %s %s' % (ACTS('a', ACTS('b', 'c', 'd'), 'e'), ACTS('a', 'b', ACTS('c', 'd', 'e'))),
          'pullB_iso %s p q a a _ _ (trans %s (trans %s (nest_iso %s p q a %s e a a)\n'
          '    (carry_iso %s p q _ _ a a (nest_iso %s p q b c d e a))) (symm %s (nest_iso %s p q a b %s a a)))'
          % (CORE, CORE, CORE, CORE, ACTS('b', 'c', 'd'), CORE, CORE, CORE, CORE, ACTS('c', 'd', 'e')))
    # a clause at the isotope act and at the sandwiched frame
    Lw = ACT('b', 'a', ACT('a', 'a', 'w'))
    Rw = ACT('a', 'a', ACT('a', 'c', 'w'))
    ib, ia, ic = IOTA('b'), IOTA('a'), IOTA('c')
    hc, hcw = front_one([ib, ia, ia, ia], [ia, ia, ia, ic], 'w0', 'hc')
    m = hyp(tri(ib, ia, tri(ia, ia, IOTA('w'))), tri(ia, ia, tri(ia, ic, IOTA('w'))), hcw(t(IOTA('w'))))
    p = chain([rebr(IOTA(Lw), m.lhs), m, rebr(m.rhs, IOTA(Rw))])
    o.thm('a cube clause at the sandwiched words `[q a p]`, `[q b p]`, `[q c p]`, in front of one word `w0`, gives it '
          'at `a`, `b`, `c` for the isotope act', 'iso_clause_down', '(p q a b c w0 : Word) %s (w : Word)' % hc,
          K(Lw, Rw), 'iso_mid %s p q _ _ %s' % (CORE, p.s))
    X2 = [tri('b', 'p', 'q'), 'a', 'p', 'q', tri('a', 'p', 'q'), 'a', 'p', 'q']
    Y2 = [tri('a', 'p', 'q'), 'a', 'p', 'q', tri('a', 'p', 'q'), 'c', 'p', 'q']
    assert comb(X2 + ['w0']) == ACT('b', 'a', ACT('a', 'a', 'w0')) and comb(Y2 + ['w0']) == ACT('a', 'a', ACT('a', 'c', 'w0'))
    hc2, hc2w = front_one(X2, Y2, 'w0', 'hc')
    La, Ra = ACT('b', 'a', ACT('a', 'a', 'a')), ACT('a', 'a', ACT('a', 'c', 'a'))
    m = carry('q', 'p', hyp(La, Ra, hc2w('a')))
    g0L, g0R = tri(ib, ia, tri(ia, ia, ia)), tri(ia, ia, tri(ia, ic, ia))
    p = chain([rebr(g0L, m.lhs), m, rebr(m.rhs, g0R)])
    o.thm('conversely: the clause for the isotope act at `a`, `b`, `c`, in front of one word `w0`, gives the cube '
          'clause at the sandwiched words in front of every word (its closed tie at the pivot `[q a p]`, then '
          '`ground_front`)',
          'iso_clause_up', '(p q a b c w0 : Word) %s' % hc2,
          '∀ w : Word, K (tri %s %s (tri %s %s w)) (tri %s %s (tri %s %s w))' % (
              t(ib), t(ia), t(ia), t(ia), t(ia), t(ia), t(ia), t(ic)),
          'ground_front %s %s %s %s %s' % (CORE, t(ia), t(ib), t(ic), p.s))


def holonomy(o):
    """the induced clause across a 2-path bridge"""
    binders = []

    def cl(p, q, r, h):
        b, front = front_one([p, q, q, q], [q, q, q, r], 'w' + h[1:], h)
        binders.append(b)
        return Rule([p, q, q, q], [q, q, q, r], front=front)
    Rbae, Rfbc, Rfad, Rdec = cl('b', 'a', 'e', 'hbae'), cl('f', 'b', 'c', 'hfbc'), cl('f', 'a', 'd', 'hfad'), \
        cl('d', 'e', 'cp', 'hdec')
    s = ['b', 'b', 'b', 'b', 'c', 'a', 'a', 'a', 'w']
    mv = [(1, Rfbc.rev()), (4, Rbae), (3, Rbae), (2, Rbae), (1, Rfad), (4, Rdec), (1, Rbae.rev()), (2, Rbae.rev()),
          (3, Rbae.rev())]
    p, s2 = run(s, mv)
    assert s2 == ['b', 'b', 'b', 'b', 'a', 'a', 'a', 'cp', 'w'], s2
    p = pullF(pullF(p))
    o.thm('the clause induced across a 2-path bridge: the clauses `b a³ ~ a³ e`, `f b³ ~ b³ c`, `f a³ ~ a³ d`, '
          '`d e³ ~ e³ cp` (one of each of four TriStars), each in front of one word of its own, give `c a³ ~ a³ cp` '
          'in front of every word, nine clause steps behind `b⁴` and two pulls along `b b`', 'holo2',
          '(a b c e f d cp wbae wfbc wfad wdec : Word) %s (w : Word)' % ' '.join(binders), K(p.lhs, p.rhs), p.s)
    o.thm('two bridges that induce `c a³ ~ a³ c1` and `c a³ ~ a³ c2` in front of one word tie `c1` and `c2`',
          'holo_tie', '(a c c1 c2 w : Word) (h1 : K (tri c a (tri a a w)) (tri a a (tri a c1 w))) '
                      '(h2 : K (tri c a (tri a a w)) (tri a a (tri a c2 w)))', 'K c1 c2',
          'iso_mid %s w a c1 c2 (pullF a a _ _ (trans %s (symm %s h1) h2))' % (CORE, CORE, CORE))


def merges(o):
    """the merge mu(a) = a^(k-1) rho(a), rho: y -> x -> z -> y, at an odd exponent k"""
    def law(p, q, r, k, s):
        """the law `s`: `p q^k ~ q^k r` in front of the one word `w` + the name of `s` past its `h`"""
        X = [p] + [q] * k
        Y = [q] * k + [r]
        b, front = front_one(X, Y, 'w' + s[1:], s)
        R = Rule(X, Y, front=front)
        R.binder = b
        return R

    def two(k, Ryx, Rxz, Rzy, x, y, z):
        """mu(y) mu(x) W ~ mu(x) mu(z) W and mu(x) mu(z) W ~ mu(z) mu(y) W, through x^k z^k W"""
        mu = {y: [y] * (k - 1) + [x], x: [x] * (k - 1) + [z], z: [z] * (k - 1) + [y]}
        tgt = [x] * k + [z] * k + ['W']
        s = mu[y] + mu[x] + ['W']
        p1, e = run(s, [(i, Ryx) for i in range(k - 2, -1, -1)])
        assert e == tgt, e
        s = mu[x] + mu[z] + ['W']
        p2, e = run(s, [(k - 1, Rxz.rev())])
        assert e == tgt, e
        s = mu[z] + mu[y] + ['W']
        p3, e = run(s, [(k - 1, Rzy.rev())] + [(i, Rxz.rev()) for i in range(k)])
        assert e == tgt, e
        return trans(p1, symm(p2)), trans(p2, symm(p3))

    for k in (3, 5, 7):
        Ryx, Rxz, Rzy = law('y', 'x', 'z', k, 'hyx'), law('x', 'z', 'y', k, 'hxz'), law('z', 'y', 'x', k, 'hzy')
        q1, q2 = two(k, Ryx, Rxz, Rzy, 'x', 'y', 'z')
        hy = {h: R.binder for h, R in (('hyx', Ryx), ('hxz', Rxz), ('hzy', Rzy))}
        o.thm('at k = %d: the laws `y x^%d ~ x^%d z` and `x z^%d ~ z^%d y`, each in front of one word, give '
              '`mu(y) mu(x) ~ mu(x) mu(z)` in front of every word, `mu(a) = a^%d rho(a)`, `rho: y -> x -> z -> y`'
              % (k, k, k, k, k, k - 1),
              'merge%d_yx_xz' % k, '(x y z wyx wxz : Word) %s %s (W : Word)' % (hy['hyx'], hy['hxz']),
              K(q1.lhs, q1.rhs), q1.s)
        o.thm('at k = %d: the laws `x z^%d ~ z^%d y` and `z y^%d ~ y^%d x`, each in front of one word, give '
              '`mu(x) mu(z) ~ mu(z) mu(y)`' % (k, k, k, k, k),
              'merge%d_xz_zy' % k, '(x y z wxz wzy : Word) %s %s (W : Word)' % (hy['hxz'], hy['hzy']),
              K(q2.lhs, q2.rhs), q2.s)
    # the ninth power at a cube, from two exchanges at that cube
    R1 = Rule(['p', 'q', 'q', 'q'], ['q', 'q', 'q', 'r'], front=lambda w: '(h1 %s)' % w)
    R2 = Rule(['r', 'q', 'q', 'q'], ['q', 'q', 'q', 'p'], front=lambda w: '(h2 %s)' % w)
    p, e = run(['p'] + ['q'] * 9 + ['w'], [(0, R1), (3, R2), (6, R1)])
    assert e == ['q'] * 9 + ['r', 'w']
    o.thm('the law at the ninth power: the two exchanges at the cube `q` give `p q^9 ~ q^9 r` (three steps)',
          'law9', '(p q r : Word) (h1 : ∀ w : Word, K (tri p q (tri q q w)) (tri q q (tri q r w))) '
                  '(h2 : ∀ w : Word, K (tri r q (tri q q w)) (tri q q (tri q p w))) (w : Word)', K(p.lhs, p.rhs), p.s)
    # at the frame: x = T, y = F, z = B
    def law9r(p, q, r, a, b):
        X, Y = [p] + [q] * 9, [q] * 9 + [r]
        return Rule(X, Y, front=lambda w: '(law9 %s %s %s %s %s %s %s)' % (CORE, p, q, r, a, b, w))
    q1, q2 = two(9, law9r('F', 'T', 'B', 'eFTB', 'eBTF'), law9r('T', 'B', 'F', 'eTBF', 'eFBT'),
                 law9r('B', 'F', 'T', 'eBFT', 'eTFB'), 'T', 'F', 'B')
    for nm, q, ls in (('merge9_FT_TB', q1, ('eFTB', 'eBTF', 'eTBF', 'eFBT')),
                      ('merge9_TB_BF', q2, ('eTBF', 'eFBT', 'eBFT', 'eTFB'))):
        o.thm('at k = 9 at the frame (x, y, z) = (T, F, B): the ninth-power laws from the exchanges at two cubes, '
              'so a chain over the lines: `%s`' % ('mu(F) mu(T) ~ mu(T) mu(B)' if nm.endswith('TB') else
                                                  'mu(T) mu(B) ~ mu(B) mu(F)'),
              nm, '%s (W : Word)' % ' '.join(LINES[n] for n in ls), K(q.lhs, q.rhs), q.s)
    # at k = 3 at the frame: the cyclic triple alone
    def cl3(p, q, r, h):
        return Rule([p, q, q, q], [q, q, q, r], front=lambda w: '(%s %s)' % (h, w))
    q1, q2 = two(3, cl3('F', 'T', 'B', 'eFTB'), cl3('T', 'B', 'F', 'eTBF'), cl3('B', 'F', 'T', 'eBFT'), 'T', 'F', 'B')
    for nm, q, ls in (('merge3_FT_TB', q1, ('eFTB', 'eTBF')), ('merge3_TB_BF', q2, ('eTBF', 'eBFT'))):
        o.thm('at k = 3 at the frame: the merge of the kernel from two exchanges of the cyclic triple `eFTB`, '
              '`eTBF`, `eBFT`', nm, '%s %s (W : Word)' % (LINES[ls[0]], LINES[ls[1]]), K(q.lhs, q.rhs), q.s)
    # the other 3-cycle: (x, y, z) = (T, B, F), the other cyclic triple
    q1, q2 = two(3, cl3('B', 'T', 'F', 'eBTF'), cl3('T', 'F', 'B', 'eTFB'), cl3('F', 'B', 'T', 'eFBT'), 'T', 'B', 'F')
    for nm, q, ls in (('merge3_BT_TF', q1, ('eBTF', 'eTFB')), ('merge3_TF_FB', q2, ('eTFB', 'eFBT'))):
        o.thm('at k = 3 at the frame, the other 3-cycle: from two exchanges of the other cyclic triple `eBTF`, '
              '`eTFB`, `eFBT`', nm, '%s %s (W : Word)' % (LINES[ls[0]], LINES[ls[1]]), K(q.lhs, q.rhs), q.s)


def opposite(o):
    """the opposite act tri^op u c w = tri w c u carries the eleven lines"""
    o.thm('the line `carry` at the opposite act', 'carry_op', '',
          '∀ u v a c : Word, K u v → K (tri c u a) (tri c v a)', 'fun u v a c h => carry u v c a h')
    o.thm('the line `pullF` at the opposite act is `pullB`', 'pullF_op', '',
          '∀ a b u v : Word, K (tri u b a) (tri v b a) → K u v', 'fun a b u v h => pullB b a u v h')
    o.thm('the line `pullB` at the opposite act is `pullF`', 'pullB_op', '',
          '∀ a b u v : Word, K (tri b a u) (tri b a v) → K u v', 'fun a b u v h => pullF b a u v h')
    o.thm('the line `nest` at the opposite act is the right link, reversed', 'nest_op', '',
          '∀ a b l d e : Word, K (tri e d (tri l b a)) (tri e (tri d l b) a)',
          'fun a b l d e => symm %s (n23 %s e d l b a)' % (CORE, CORE))
    o.thm('the exchange `(p, q, r)` at the opposite act is the exchange `(r, q, p)` read behind (the flip)',
          'clause_op', '(p q r : Word) (h : ∀ w : Word, K (tri r q (tri q q w)) (tri q q (tri q p w)))',
          '∀ w : Word, K (tri (tri w q q) q p) (tri (tri w r q) q q)',
          'fun w => symm %s (ground_back %s q r p (h q) w)' % (CORE, CORE))


RIGHT = """section Right
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop}

/-- reflexivity from the right link in place of the nest -/
theorem refl_r (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (right : ∀ a b c d e : Word, K (tri a (tri b c d) e) (tri a b (tri c d e))) (u : Word) : K u u :=
  pullF u (tri u u u) u u (meet _ _ _ (right u u u u u) (right u u u u u))
theorem symm_r (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (right : ∀ a b c d e : Word, K (tri a (tri b c d) e) (tri a b (tri c d e))) {x y : Word} (h : K x y) : K y x :=
  meet y x y (refl_r meet pullF right y) h
/-- transitivity from the right link in place of the nest -/
theorem trans_r (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (right : ∀ a b c d e : Word, K (tri a (tri b c d) e) (tri a b (tri c d e))) {x y z : Word} (h1 : K x y)
    (h2 : K y z) : K x z :=
  meet x z y h1 (symm_r meet pullF right h2)
/-- the right link taken in place of the nest gives the nest back: the derivation of `n23` at the opposite act
(whose nest is the right link reversed) written out at the act, its pull behind the pull in front, so the pull
behind is not used; either link, with the other lines, gives the other -/
theorem nest_of_right (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (right : ∀ a b c d e : Word, K (tri a (tri b c d) e) (tri a b (tri c d e))) :
    ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e) :=
  fun a b l d e => symm_r meet pullF right (pullF e e _ _
    (trans_r meet pullF right
      (trans_r meet pullF right (symm_r meet pullF right (right e e a (tri b l d) e))
        (carry _ _ e e (symm_r meet pullF right (right e a b l d))))
      (right e e (tri a b l) d e)))

end Right
"""


def main(out):
    os.makedirs(out, exist_ok=True)
    o = Out()
    o.raw(LIB)
    lib_flips(o)
    ground(o)
    transport(o)
    isotope(o)
    holonomy(o)
    merges(o)
    opposite(o)
    doc = ('Readings of the lines, each written as a chain over the lines it names: the five lines that name no letter '
           'are the section variables, and the other lines a theorem uses (the exchanges) are its hypotheses; '
           'a theorem with another hypothesis is a rule. The flips of rows of two, four, six and eight; each cube clause at every '
           'word from its closed tie at the pivot and back (`ground_front`, `e*_of_ground`, `ground_of_e*`); the '
           'transports (`st_*`); the isotope act `[[u p q] c [p q w]]`, its sandwich `[q u p]`, and the lines at it (`*_iso`, '
           '`n23_iso`, `nest_of_right`); the clauses induced across bridges (`holo2`, `holo_tie`); the merges at '
           'the powers (`merge*`, `law9`); and the lines at the opposite act `fun u c w => tri w c u` (`*_op`). '
           'No axiom (generated by `results/src/readings/gen_readings.py`).')
    txt = HEAD.format(imports='', doc=doc) + CORE_VARS + '\n'.join(o.parts) + '\nend Core\n\n' + RIGHT + \
        '\nend Readings\nend Tristar3\n'
    txt += '\n' + ''.join('#print axioms Tristar3.Readings.%s\n' % n for n in names(txt))
    txt = relabel(txt, priors_of(*EARLIER))[0]     # ../../../relabel.py: a chain built before carries is applied
    open(os.path.join(out, 'Readings.lean'), 'w').write(txt)


def names(txt):
    import re
    return re.findall(r'^theorem (\S+)', txt, re.M)


if __name__ == '__main__':
    main(sys.argv[1])
