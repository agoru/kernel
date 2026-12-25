"""Written chains over the lines, with no search: each tie is built step by step here, its two sides
computed as it is written, and Lean checks the whole term.

A term is an atom (a Lean identifier: a letter or a word variable) or ('tri', a, b, c). A row is an even list of
atoms. `rebr` ties two bracketings of one string of atoms (through the right comb, by nest and its right link, the
three places' congruence); `Rule` is a tie of two rows in front of every word, applied at any place of a string by its
front form (an even prefix) or its back form (an odd prefix, the witness the last atom of the row).
"""

CORE = 'carry pullF pullB meet nest'


def tri(a, b, c): return ('tri', a, b, c)


def comb(X):
    """the right comb of an odd list of atoms or terms"""
    assert len(X) % 2 == 1, X
    if len(X) == 1: return X[0]
    return tri(X[0], X[1], comb(X[2:]))


def lcomb(X):
    """the left comb: [[[x0 x1 x2] x3 x4] ...]"""
    assert len(X) % 2 == 1, X
    t = X[0]
    for i in range(1, len(X), 2):
        t = tri(t, X[i], X[i + 1])
    return t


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


def refl(u): return Pf(u, u, '(refl %s %s)' % (CORE, t(u)), True)


def symm(p):
    if p.isrefl: return p
    return Pf(p.rhs, p.lhs, '(symm %s %s)' % (CORE, p.s))


def trans(p, q):
    assert p.rhs == q.lhs, (t(p.rhs), t(q.lhs))
    if p.isrefl: return q
    if q.isrefl: return p
    return Pf(p.lhs, q.rhs, '(trans %s %s %s)' % (CORE, p.s, q.s))


def chain(ps):
    """consecutive ties joined as a balanced tree"""
    ps = [p for p in ps if not p.isrefl] or ps[:1]
    if len(ps) == 1: return ps[0]
    m = len(ps) // 2
    return trans(chain(ps[:m]), chain(ps[m:]))


def c3(a, b, p):
    if p.isrefl: return refl(tri(a, b, p.lhs))
    return Pf(tri(a, b, p.lhs), tri(a, b, p.rhs), '(c3 %s %s %s %s)' % (CORE, t(a), t(b), p.s))


def c1(b, c, p):
    if p.isrefl: return refl(tri(p.lhs, b, c))
    return Pf(tri(p.lhs, b, c), tri(p.rhs, b, c), '(c1 %s %s %s %s)' % (CORE, t(b), t(c), p.s))


def carry(a, c, p):
    if p.isrefl: return refl(tri(a, p.lhs, c))
    return Pf(tri(a, p.lhs, c), tri(a, p.rhs, c), '(carry _ _ %s %s %s)' % (t(a), t(c), p.s))


def cong(p1, p2, p3):
    if p1.isrefl and p2.isrefl: return c3(p1.lhs, p2.lhs, p3)
    if p2.isrefl and p3.isrefl: return c1(p2.lhs, p3.lhs, p1)
    if p1.isrefl and p3.isrefl: return carry(p1.lhs, p3.lhs, p2)
    return Pf(tri(p1.lhs, p2.lhs, p3.lhs), tri(p1.rhs, p2.rhs, p3.rhs),
              '(cong %s %s %s %s)' % (CORE, p1.s, p2.s, p3.s))


def pullF(p):
    assert p.lhs[0] == 'tri' and p.rhs[0] == 'tri' and p.lhs[1:3] == p.rhs[1:3], (t(p.lhs), t(p.rhs))
    return Pf(p.lhs[3], p.rhs[3], '(pullF %s %s _ _ %s)' % (t(p.lhs[1]), t(p.lhs[2]), p.s))


def pullB(p):
    assert p.lhs[0] == 'tri' and p.rhs[0] == 'tri' and p.lhs[2:4] == p.rhs[2:4], (t(p.lhs), t(p.rhs))
    return Pf(p.lhs[1], p.rhs[1], '(pullB %s %s _ _ %s)' % (t(p.lhs[2]), t(p.lhs[3]), p.s))


def n23(a, b, c, d, e):
    return Pf(tri(a, tri(b, c, d), e), tri(a, b, tri(c, d, e)),
              '(n23 %s %s %s %s %s %s)' % (CORE, t(a), t(b), t(c), t(d), t(e)))


def glue(a, b, c, d, e):
    return Pf(tri(tri(a, b, c), d, e), tri(a, b, tri(c, d, e)),
              '(glue %s %s %s %s %s %s)' % (CORE, t(a), t(b), t(c), t(d), t(e)))


def hyp(lhs, rhs, s):
    """a tie given by a hypothesis or an earlier theorem, written `s`"""
    return Pf(lhs, rhs, s)


def to_comb(u):
    """u tied to the right comb of its atoms"""
    if isinstance(u, str): return refl(u)
    p = cong(to_comb(u[1]), to_comb(u[2]), to_comb(u[3]))
    return trans(p, _norm(p.rhs))


def _norm(v):
    """v = tri(A, B, C) with A, B, C right combs, tied to the right comb"""
    a, b, c = v[1], v[2], v[3]
    if not isinstance(a, str):                       # [[a1 a2 A'] B C] ~ [a1 a2 [A' B C]]
        g = glue(a[1], a[2], a[3], b, c)
        return trans(g, c3(a[1], a[2], _norm(g.rhs[3])))
    if isinstance(b, str): return refl(v)              # [a b C] is a comb
    g = n23(a, b[1], b[2], b[3], c)                    # [a [b1 b2 B'] C] ~ [a b1 [b2 B' C]]
    return trans(g, c3(a, b[1], _norm(g.rhs[3])))


def rebr(u, v):
    """two bracketings of one string of atoms tied"""
    assert flat(u) == flat(v), (flat(u), flat(v))
    if u == v: return refl(u)
    return trans(to_comb(u), symm(to_comb(v)))


class Rule:
    """a tie of two rows X, Y in front of every word: front(w) is the Lean term of K comb(X + [w]) comb(Y + [w])"""

    def __init__(self, X, Y, front=None, pf=None):
        assert len(X) % 2 == 0 and len(Y) % 2 == 0
        self.X, self.Y = list(X), list(Y)
        X0, Y0 = self.X, self.Y
        self._pf = pf or (lambda w: hyp(comb(X0 + [w]), comb(Y0 + [w]), front(t(w))))

    def fpf(self, w):
        p = self._pf(w)
        assert p.lhs == comb(self.X + [w]) and p.rhs == comb(self.Y + [w])
        return p

    def rev(self):
        f = self._pf
        return Rule(self.Y, self.X, pf=lambda w: symm(f(w)))

    def bpf(self, U):
        """K lcomb([U] + X) lcomb([U] + Y): the front form at the witness, carried in front of it and pulled behind"""
        X, Y = self.X, self.Y
        tw = X[-1]
        h = self.fpf(tw)                               # K comb(X tw) comb(Y tw)
        c = carry(U, tw, h)                            # [U comb(X tw) tw] ~ [U comb(Y tw) tw]
        L = tri(lcomb([U] + X), tw, tw)
        R = tri(lcomb([U] + Y), tw, tw)
        return pullB(chain([rebr(L, c.lhs), c, rebr(c.rhs, R)]))


def step(s, i, rule):
    """the string s with the rule's row X at position i replaced by Y: K comb(s) comb(s')"""
    X, Y = rule.X, rule.Y
    assert s[i:i + len(X)] == X, (s, i, X)
    P, S = s[:i], s[i + len(X):]
    s2 = P + Y + S
    if len(P) % 2 == 0 and S:                          # front form at the comb of S, under the pairs of P
        p = rule.fpf(comb(S))
        for k in range(len(P) - 2, -1, -2):
            p = c3(P[k], P[k + 1], p)
        assert p.lhs == comb(s) and p.rhs == comb(s2)
        return p, s2
    assert len(P) % 2 == 1
    p = rule.bpf(comb(P))                              # back form at the comb of P, then the pairs of S behind
    for k in range(0, len(S), 2):
        p = c1(S[k], S[k + 1], p)
    return chain([rebr(comb(s), p.lhs), p, rebr(p.rhs, comb(s2))]), s2


def run(s, moves):
    """a list of (position, rule) applied in turn; the chain and the last string"""
    ps = []
    for i, r in moves:
        p, s = step(s, i, r)
        ps.append(p)
    return chain(ps), s


def find(s, rule):
    """the one place of the rule's row in s (it must be one)"""
    X = rule.X
    at = [i for i in range(len(s) - len(X) + 1) if s[i:i + len(X)] == X]
    assert len(at) == 1, (s, X, at)
    return at[0]


LIB = '''/-- reflexivity: the nest met with itself, pulled along `[u u u]` and `u` -/
theorem refl (u : Word) : K u u :=
  pullF (tri u u u) u u u (meet _ _ _ (nest u u u u u) (nest u u u u u))
theorem symm {a b : Word} (h : K a b) : K b a := meet b a b (refl CORE b) h
theorem trans {a b c : Word} (h1 : K a b) (h2 : K b c) : K a c := meet a c b h1 (symm CORE h2)
/-- the right link of the nest: `[a [b c d] e] ~ [a b [c d e]]`, pulled behind along `a a` -/
theorem n23 (a b c d e : Word) : K (tri a (tri b c d) e) (tri a b (tri c d e)) :=
  pullB a a _ _ (trans CORE (trans CORE (nest a (tri b c d) e a a) (carry _ _ a a (nest b c d e a)))
    (symm CORE (nest a b (tri c d e) a a)))
theorem glue (a b c d e : Word) : K (tri (tri a b c) d e) (tri a b (tri c d e)) :=
  trans CORE (nest a b c d e) (n23 CORE a b c d e)
/-- the third place: pulled behind along `a a` -/
theorem c3 {u v : Word} (a b : Word) (h : K u v) : K (tri a b u) (tri a b v) :=
  pullB a a _ _ (trans CORE (nest a b u a a)
    (trans CORE (carry _ _ a a (carry _ _ b a h)) (symm CORE (nest a b v a a))))
/-- the first place: pulled in front along `b b` -/
theorem c1 {u v : Word} (b c : Word) (h : K u v) : K (tri u b c) (tri v b c) :=
  pullF b b _ _ (trans CORE (symm CORE (n23 CORE b b u b c))
    (trans CORE (carry _ _ b c (carry _ _ b b h)) (n23 CORE b b v b c)))
theorem cong {u u' c c' v v' : Word} (h1 : K u u') (h2 : K c c') (h3 : K v v') :
    K (tri u c v) (tri u' c' v') :=
  trans CORE (c1 CORE c v h1) (trans CORE (carry _ _ u' v h2) (c3 CORE u' c' h3))
'''.replace('CORE', CORE)
