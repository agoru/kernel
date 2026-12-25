"""Chains over the eleven lines, written from the normal form of the strings, with no search.

A tie of two closed words (letters, the act, and word variables kept in place at the end) that have one normal form
is derived from the eleven lines by a term of Lean in `prelude` mode: no `Init`, no inductive type, no recursor, no
axiom. Each word is tied to the comb of its letters, each letter is read into the normal form (carried in front of
the cubes, a cube closed and merged into the cubes), and the two combs meet at the string of the common state.

  from native import Gen                      g = Gen(); g.tie(name, u, v, vars); g.text()

Every step is checked here as it is written (each rule computes its conclusion), and Lean checks the whole. The
generators that use this module replace the namespace `Chains` and the comment of HEAD with their own.
"""
import sys

LN = 'carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest'
SW = {'T': {'T': 'T', 'F': 'B', 'B': 'F'}, 'F': {'T': 'B', 'F': 'F', 'B': 'T'}, 'B': {'T': 'F', 'F': 'T', 'B': 'B'}}
LET = 'TFB'
E = ('T', 'F', 'B')                       # a relabelling: the images of T, F, B


def sw(q, p): return SW[q][p]
def act(s, q): return s[LET.index(q)]
def mulT(x, s): return tuple(sw(x, a) for a in s)
def tr(d): return tuple(sw(d, a) for a in E)
def dl(s):
    for d in LET:
        if tr(d) == s: return d
    raise ValueError('not an exchange')


def cubes(s, j):
    """the letters of the cubes of a normal form: cubes of T, then one cube"""
    if j == 0:
        assert s == E; return []
    if j == 1: return [dl(s)]
    return ['T'] + cubes(mulT('T', s), j - 1)


def tri(a, b, c): return ('tri', a, b, c)
def comb(X):
    assert len(X) % 2 == 1, X
    if len(X) == 1: return X[0]
    return tri(X[0], X[1], comb(X[2:]))
def t(u):
    if isinstance(u, str): return u
    return '(tri %s %s %s)' % (t(u[1]), t(u[2]), t(u[3]))
def flat(u):
    if isinstance(u, str): return [u]
    return flat(u[1]) + flat(u[2]) + flat(u[3])


class Pf:
    """a derived tie `K lhs rhs` and its term"""
    __slots__ = ('lhs', 'rhs', 's', 'isrefl')
    def __init__(self, lhs, rhs, s, isrefl=False):
        self.lhs, self.rhs, self.s, self.isrefl = lhs, rhs, s, isrefl


def refl(u): return Pf(u, u, '(refl %s %s)' % (LN, t(u)), True)
def symm(p):
    if p.isrefl: return p
    return Pf(p.rhs, p.lhs, '(symm %s %s)' % (LN, p.s))
def trans(p, q):
    assert p.rhs == q.lhs, (t(p.rhs), t(q.lhs))
    if p.isrefl: return q
    if q.isrefl: return p
    return Pf(p.lhs, q.rhs, '(trans %s %s %s)' % (LN, p.s, q.s))
def chain(ps):
    """a list of consecutive ties, joined as a balanced tree"""
    ps = [p for p in ps if not p.isrefl] or ps[:1]
    if len(ps) == 1: return ps[0]
    m = len(ps) // 2
    return trans(chain(ps[:m]), chain(ps[m:]))
def c3(a, b, p):
    if p.isrefl: return refl(tri(a, b, p.lhs))
    return Pf(tri(a, b, p.lhs), tri(a, b, p.rhs), '(c3 %s %s %s %s)' % (LN, t(a), t(b), p.s))
def carry(a, c, p):
    if p.isrefl: return refl(tri(a, p.lhs, c))
    return Pf(tri(a, p.lhs, c), tri(a, p.rhs, c), '(carry _ _ %s %s %s)' % (t(a), t(c), p.s))
def pullF(p):
    assert p.lhs[0] == 'tri' and p.rhs[0] == 'tri' and p.lhs[1:3] == p.rhs[1:3]
    return Pf(p.lhs[3], p.rhs[3], '(pullF %s %s _ _ %s)' % (t(p.lhs[1]), t(p.lhs[2]), p.s))
def pullB(p):
    assert p.lhs[0] == 'tri' and p.rhs[0] == 'tri' and p.lhs[2:4] == p.rhs[2:4]
    return Pf(p.lhs[1], p.rhs[1], '(pullB %s %s _ _ %s)' % (t(p.lhs[2]), t(p.lhs[3]), p.s))
def n23(a, b, c, d, e):
    return Pf(tri(a, tri(b, c, d), e), tri(a, b, tri(c, d, e)), '(n23 %s %s %s %s %s %s)' % (LN, t(a), t(b), t(c), t(d), t(e)))
def glue(a, b, c, d, e):
    return Pf(tri(tri(a, b, c), d, e), tri(a, b, tri(c, d, e)), '(glue %s %s %s %s %s %s)' % (LN, t(a), t(b), t(c), t(d), t(e)))
def cong(p1, p2, p3):
    if p1.isrefl and p2.isrefl: return c3(p1.lhs, p2.lhs, p3)
    return Pf(tri(p1.lhs, p2.lhs, p3.lhs), tri(p1.rhs, p2.rhs, p3.rhs), '(cong %s %s %s %s)' % (LN, p1.s, p2.s, p3.s))


LIB = '''theorem refl (u : Word) : K u u :=
  pullF (tri u u u) u u u (meet _ _ _ (nest u u u u u) (nest u u u u u))
theorem symm {a b : Word} (hab : K a b) : K b a := meet b a b (refl LN b) hab
theorem trans {a b c : Word} (h1 : K a b) (h2 : K b c) : K a c := meet a c b h1 (symm LN h2)
theorem n23 (a b c d e : Word) : K (tri a (tri b c d) e) (tri a b (tri c d e)) :=
  pullB a a _ _ (trans LN (trans LN (nest a (tri b c d) e a a) (carry _ _ a a (nest b c d e a)))
    (symm LN (nest a b (tri c d e) a a)))
theorem glue (a b c d e : Word) : K (tri (tri a b c) d e) (tri a b (tri c d e)) :=
  trans LN (nest a b c d e) (n23 LN a b c d e)
theorem c3 {u v : Word} (a b : Word) (huv : K u v) : K (tri a b u) (tri a b v) :=
  pullB a a _ _ (trans LN (nest a b u a a)
    (trans LN (carry _ _ a a (carry _ _ b a huv)) (symm LN (nest a b v a a))))
theorem c1 {u v : Word} (b c : Word) (huv : K u v) : K (tri u b c) (tri v b c) :=
  pullF b b _ _ (trans LN (symm LN (n23 LN b b u b c))
    (trans LN (carry _ _ b c (carry _ _ b b huv)) (n23 LN b b v b c)))
theorem cong {u u' c c' v v' : Word} (h1 : K u u') (h2 : K c c') (h3 : K v v') :
    K (tri u c v) (tri u' c' v') :=
  trans LN (c1 LN c v h1) (trans LN (carry _ _ u' v h2) (c3 LN u' c' h3))
'''.replace('LN', LN)

DOC = '/-! Ties over the eleven lines, each a term over the lines alone. -/'

HEAD = '''module

prelude

/-! Ties over the eleven lines, each a term over the lines alone. -/

set_option linter.unusedSectionVars false

@[expose] public section

namespace Tristar3
namespace Chains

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

FOOT = '''
end Lines

end Chains
end Tristar3
'''


class Gen:
    def __init__(self):
        self.out = [LIB]
        self.done = set()
        self.names = []

    # ---- schematic lemmas, written when first used
    def _vars(self, n): return ['x%d' % i for i in range(1, n + 1)]

    def ctx(self, c, p):
        """`K u v` in the third place behind the pairs of `c`"""
        assert len(c) % 2 == 0
        k = len(c) // 2
        if k == 0 or p.isrefl:
            return p if k == 0 else refl(comb(list(c) + [p.lhs]))
        for i in range(1, k + 1):
            if ('ctx', i) in self.done: continue
            self.done.add(('ctx', i))
            xs = self._vars(2 * i)
            lhs = t(comb(xs + ['u'])); rhs = t(comb(xs + ['v']))
            body = 'h' if i == 0 else None
            inner = 'h' if i == 1 else '(ctx%d %s %s h)' % (i - 1, LN, ' '.join(xs[2:]))
            self.out.append('theorem ctx%d (%s : Word) {u v : Word} (h : K u v) : K %s %s :=\n  c3 %s x1 x2 %s\n'
                            % (i, ' '.join(xs), lhs, rhs, LN, inner))
        return Pf(comb(list(c) + [p.lhs]), comb(list(c) + [p.rhs]),
                  '(ctx%d %s %s %s)' % (k, LN, ' '.join(t(x) for x in c), p.s))

    def mid(self, y, X, z):
        """`[y x1 [x2 x3 [... z]]] ~ [y <x1 ... > z]`, `X` of odd length"""
        assert len(X) % 2 == 1
        k = (len(X) - 1) // 2
        lhs = comb([y] + list(X) + [z]); rhs = tri(y, comb(list(X)), z)
        if k == 0: return refl(lhs)
        for i in range(1, k + 1):
            if ('mid', i) in self.done: continue
            self.done.add(('mid', i))
            xs = self._vars(2 * i + 1)
            L = t(comb(['y'] + xs + ['z'])); R = t(tri('y', comb(xs), 'z'))
            rest = comb(xs[2:])
            ih = ('(refl %s %s)' % (LN, t(tri(xs[1], xs[2], 'z')))) if i == 1 else \
                '(mid%d %s %s %s z)' % (i - 1, LN, xs[1], ' '.join(xs[2:]))
            self.out.append('theorem mid%d (y %s z : Word) : K %s %s :=\n  trans %s (c3 %s y x1 %s) (symm %s (n23 %s y x1 x2 %s z))\n'
                            % (i, ' '.join(xs), L, R, LN, LN, ih, LN, LN, t(rest)))
        return Pf(lhs, rhs, '(mid%d %s %s %s %s)' % (k, LN, t(y), ' '.join(t(x) for x in X), t(z)))

    def snoc2(self, X, p, q):
        """`<x1 ... p q> ~ [<x1 ...> p q]`, `X` of odd length"""
        assert len(X) % 2 == 1
        k = (len(X) - 1) // 2
        lhs = comb(list(X) + [p, q]); rhs = tri(comb(list(X)), p, q)
        if k == 0: return refl(lhs)
        for i in range(1, k + 1):
            if ('snoc', i) in self.done: continue
            self.done.add(('snoc', i))
            xs = self._vars(2 * i + 1)
            L = t(comb(xs + ['p', 'q'])); R = t(tri(comb(xs), 'p', 'q'))
            rest = comb(xs[2:])
            ih = ('(refl %s %s)' % (LN, t(tri(xs[2], 'p', 'q')))) if i == 1 else \
                '(snoc%d %s %s p q)' % (i - 1, LN, ' '.join(xs[2:]))
            self.out.append('theorem snoc%d (%s p q : Word) : K %s %s :=\n  trans %s (c3 %s x1 x2 %s) (symm %s (glue %s x1 x2 %s p q))\n'
                            % (i, ' '.join(xs), L, R, LN, LN, ih, LN, LN, t(rest)))
        return Pf(lhs, rhs, '(snoc%d %s %s %s %s)' % (k, LN, ' '.join(t(x) for x in X), t(p), t(q)))

    # ---- a law `a -> b` (strings of one even length, in front of every word) at a place of a comb
    def at(self, X, i, a, b, law):
        """the tie `<X> ~ <X'>`, `X'` being `X` with `a` at place `i` rewritten to `b`; `law(w)` proves the law in front of `w`"""
        X = list(X); n = len(a)
        assert n % 2 == 0 and len(b) == n and X[i:i + n] == list(a), (X, i, a)
        c, d = X[:i], X[i + n:]
        if len(c) % 2 == 0:
            p = law(comb(d))
            assert p.lhs == comb(list(a) + d) and p.rhs == comb(list(b) + d)
            return self.ctx(c, p), c + list(b) + d
        y, c0 = c[-1], c[:-1]
        if d:
            z, d0 = d[-1], d[:-1]
            p = law(comb(d0))
            core = trans(self.mid(y, list(a) + d0, z), trans(carry(y, z, p), symm(self.mid(y, list(b) + d0, z))))
        else:
            p = law(y)
            pad = trans(self.mid(y, list(a) + [y], y), trans(carry(y, y, p), symm(self.mid(y, list(b) + [y], y))))
            b1 = self.snoc2([y] + list(a), y, y); b2 = self.snoc2([y] + list(b), y, y)
            core = pullB(trans(symm(b1), trans(pad, b2)))
        return self.ctx(c0, core), c + list(b) + d

    # ---- the laws
    def mv(self, q, r):
        """`q q q r -> r' q q q`"""
        r1 = sw(q, r)
        a, b = [q, q, q, r], [r1, q, q, q]
        if r == q: return a, b, lambda w: refl(comb(a + [w]))
        def law(w):
            return Pf(comb(a + [w]), comb(b + [w]), '(symm %s (e%s%s%s %s))' % (LN, r1, q, r, t(w)))
        return a, b, law

    def named(self, name, a, b, build):
        """a law proved once as a theorem `name (w : Word)`, then used by name"""
        if name not in self.done:
            self.done.add(name)
            p = build('w')
            assert p.lhs == comb(list(a) + ['w']) and p.rhs == comb(list(b) + ['w'])
            self.out.append('theorem %s (w : Word) : K %s %s :=\n  %s\n' % (name, t(p.lhs), t(p.rhs), p.s))
        return lambda w: Pf(comb(list(a) + [w]), comb(list(b) + [w]), '(%s %s %s)' % (name, LN, t(w)))

    def cc(self, q, r):
        """`q q q r r r -> r' r' r' q q q`"""
        r1 = sw(q, r)
        a, b = [q] * 3 + [r] * 3, [r1] * 3 + [q] * 3
        if q == r: return a, b, lambda w: refl(comb(a + [w]))
        def build(w):
            X = a + [w]; ps = []
            for i in range(3):
                p, X = self.at(X, i, *self.mv(q, r))
                ps.append(p)
            return chain(ps)
        return a, b, self.named('cc%s%s' % (q, r), a, b, build)

    def ccinv(self, q, r):
        a, b, law = self.cc(q, r)
        return b, a, lambda w: symm(law(w))

    def lap(self, x):
        """`x^6 -> T^6`, `x` not `T`"""
        assert x in 'FB'
        a_, b_, c_ = 'T', x, sw('T', x)
        a, b = [b_] * 6, [a_] * 6
        def build(w):
            X = [c_] * 4 + [b_] * 6 + [w]; ps = []
            for i, (q, r) in ((1, (c_, b_)), (4, (c_, b_)), (4, (a_, c_)), (1, (a_, b_))):
                p, X = self.at(X, i, *self.cc(q, r))
                ps.append(p)
            assert X == [c_] * 4 + [a_] * 6 + [w]
            return pullF(pullF(chain(ps)))
        return a, b, self.named('lap%s' % x, a, b, build)

    # ---- the normal form, read letter by letter
    def read(self, X, off, n):
        """the tie of `<X>` to `<X'>`, the letters `X[off:off+n]` read to their normal form in place, and the state"""
        X = list(X); ps = []
        w, sg, j = [], E, 0
        for k in range(n):
            q = X[off + k]
            cl = cubes(sg, j)
            pos = len(w) + 3 * j
            assert X[off:off + pos] == w[::-1] + [x for c in cl for x in (c, c, c)] and k == pos
            x = q
            for i in range(j - 1, -1, -1):
                p0 = off + len(w) + 3 * i
                if cl[i] != x:
                    p, X = self.at(X, p0, *self.mv(cl[i], x)); ps.append(p)
                x = sw(cl[i], x)
            a = act(sg, q)
            assert x == a, (x, a)
            if len(w) >= 2 and w[0] == a and w[1] == a:
                w = w[2:]
                p0 = off + len(w); x = a; s2 = sg; j2 = j
                while True:
                    if j2 == 0: break
                    if j2 == 1:
                        d = dl(s2)
                        if x == 'T': pass
                        elif d == x: p, X = self.at(X, p0, *self.lap(x)); ps.append(p)
                        elif d == 'T': p, X = self.at(X, p0, *self.ccinv('T', sw('T', x))); ps.append(p)
                        else: p, X = self.at(X, p0, *self.cc(x, d)); ps.append(p)
                        break
                    if x != 'T':
                        p, X = self.at(X, p0, *self.ccinv('T', sw('T', x))); ps.append(p)
                    p0 += 3; x = sw('T', x); s2 = mulT('T', s2); j2 -= 1
                sg = mulT(a, sg); j += 1
            else:
                w = [a] + w
        cl = cubes(sg, j)
        assert X[off:off + n] == w[::-1] + [x for c in cl for x in (c, c, c)], (X, w, cl)
        return (chain(ps) if ps else refl(comb(X))), (tuple(w), sg, j), X

    def norm(self, X, vars):
        """every run of letters between two variables read to its normal form; the states, in order"""
        X = list(X); ps = []; sts = []; i = 0
        while i <= len(X):
            k = i
            while k < len(X) and X[k] not in vars: k += 1
            p, st, X = self.read(X, i, k - i)
            ps.append(p); sts.append(st)
            i = k + 1
        return chain(ps), sts, X

    # ---- a word tied to the comb of its letters
    def flatpf(self, u):
        if isinstance(u, str): return refl(u)
        a, b, c = u[1], u[2], u[3]
        ia, ib, ic = self.flatpf(a), self.flatpf(b), self.flatpf(c)
        A, M, C = flat(a), flat(b), flat(c)
        p0 = cong(ia, ib, ic)
        s1 = symm(self.snoc2(A, comb(M), comb(C)))
        mm = symm(self.mid(A[-1], M, comb(C)))
        s2 = self.ctx(A[:-1], mm)
        return trans(p0, trans(s1, s2))

    def tie(self, name, u, v, vars=()):
        """the theorem `name`: `K u v` for all words `vars`, or None when the two words are not tied by the lines

        The variables stand in the same order in both words, and the letters between two variables are read to one
        state: that is the normal form of the free product of the letters' words with the variables.
        """
        fu, fv = flat(u), flat(v)
        if [x for x in fu if x in vars] != [x for x in fv if x in vars]: return None
        if [state(x) for x in runs(fu, vars)] != [state(x) for x in runs(fv, vars)]: return None
        pu, su, Xu = self.norm(fu, vars)
        pv, sv, Xv = self.norm(fv, vars)
        assert su == sv and Xu == Xv
        p = trans(trans(self.flatpf(u), pu), symm(trans(self.flatpf(v), pv)))
        assert p.lhs == u and p.rhs == v
        vs = ('(%s : Word) ' % ' '.join(vars)) if vars else ''
        self.out.append('theorem %s %s: K %s %s :=\n  %s\n' % (name, vs, t(u), t(v), p.s))
        self.names.append(name)
        return p

    def text(self):
        import re
        ax = ''.join('#print axioms %s\n' % n for n in re.findall(r'^theorem\s+(\S+)', '\n'.join(self.out), re.M))
        return HEAD + '\n'.join(self.out) + '\n' + ax + FOOT


def runs(fl, vars):
    """the runs of letters of a string, cut at the variables"""
    out = [[]]
    for x in fl:
        if x in vars: out.append([])
        else: out[-1].append(x)
    return out


def state(s):
    """the state a string of letters is read to: its normal form"""
    w, sg, j = [], E, 0
    for q in s:
        a = act(sg, q)
        if len(w) >= 2 and w[0] == a and w[1] == a: w, sg, j = w[2:], mulT(a, sg), j + 1
        else: w = [a] + w
    return tuple(w), sg, j


def parse(sx):
    """a word written with brackets: `[T F [F F w]]`, letters and variables separated by spaces"""
    toks = sx.replace('[', ' [ ').replace(']', ' ] ').split()
    def go(i):
        if toks[i] == '[':
            a, i = go(i + 1); b, i = go(i); c, i = go(i)
            assert toks[i] == ']'
            return tri(a, b, c), i + 1
        return toks[i], i + 1
    u, i = go(0)
    assert i == len(toks)
    return u
