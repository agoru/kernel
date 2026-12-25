"""Write CubeCancel.lean: the cancellation of Q6, read at the ties, as derived rules of the cube law at the frame
of the letters, every word a variable. Usage: gen_cancel.py OUT.lean

The cube law is the kernel's (ternary/Q6.lean): the form (tie_refl, tie_meet, tie_cong), the nesting at a
letter (tie_N12_*, tie_N23_*), the six cube clauses in front of every word (tie_F_*) and the pull-back along a doubled
letter in front (tie_pbF_*) and behind (tie_pbB_*): twenty-one rules, each a hypothesis over a relation R on a variable
word type with a variable act. No pull-back along a pair of two different letters and none along one letter is a rule;
each is derived here as one chain per instance:

  pull2F_p_q   R [p q u] [p q v]  ->  R u v            (p, q two different letters)
  swapF_a_c    R [a u w] [a v w'] ->  R [c u w] [c v w'] (a, c two different letters: the front letter cancels)
  pull2B_p_q, swapB_a_c: the same behind, the front chains read at the reversed act tri' a b c = tri c b a
  clauseB_*    the six clauses behind every word (the kernel's tie_B_*), which the reversed reading needs
  mergeF_a_b, mergeB_a_b: the common merged pair [mu(a) mu(b) _] in front and behind, three pulls each

The chain of pull2F_p_q: the row q^5 p^5 is carried in front of the premise; q^5 p^6 q W ~ q^6 p^6 W in front of every
word W, two clause steps (the lap p^6 passing q); the pull-back along q q three times and along p p three times. The
chain of swapF_a_c: the row c a^5 carried in front; c a^6 ~ a^6 c in front of every pair of words, two clause steps;
the pull-back along a a three times. A clause step at an odd place of a string is taken with the nesting at the
letters of its window (N23 at q, N23 at s, N12 and N23 at r, and back), the word after the window kept whatever it is.
Every statement is checked here on the trees before it is written; Lean checks every proof.
"""
import sys

LET = 'xyz'
def third(a, b):
    return next(c for c in LET if c not in (a, b))
def tau(a, b):
    """tau_a(b): the exchange of the two letters other than a, a kept"""
    return b if b == a else third(a, b)

RULES = ['tie_refl', 'tie_meet', 'tie_cong'] + [f'tie_N12_{c}' for c in LET] + [f'tie_N23_{c}' for c in LET] + \
    [f'tie_F_{b}{a}{a}{a}' for a in LET for b in LET if b != a] + [f'tie_pbF_{c}' for c in LET] + [f'tie_pbB_{c}' for c in LET]
ARGS = ' '.join(RULES)
DECL = ('(tie_refl : ∀ (w : Word), R w w)\n'
        '    (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)\n'
        '    (tie_cong : ∀ {u u\' c c\' v v\' : Word}, R u u\' → R c c\' → R v v\' → R (tri u c v) (tri u\' c\' v\'))\n')
for c in LET:
    DECL += f'    (tie_N12_{c} : ∀ (a b d e : Word), R (tri (tri a b {c}) d e) (tri a (tri b {c} d) e))\n'
for c in LET:
    DECL += f'    (tie_N23_{c} : ∀ (a b d e : Word), R (tri a (tri b {c} d) e) (tri a b (tri {c} d e)))\n'
for a in LET:
    for b in LET:
        if b != a:
            DECL += f'    (tie_F_{b}{a}{a}{a} : ∀ (w : Word), R (tri {b} {a} (tri {a} {a} w)) (tri {a} {a} (tri {a} {tau(a, b)} w)))\n'
for c in LET:
    DECL += f'    (tie_pbF_{c} : ∀ {{u v : Word}}, R (tri {c} {c} u) (tri {c} {c} v) → R u v)\n'
for c in LET:
    DECL += f'    (tie_pbB_{c} : ∀ {{u v : Word}}, R (tri u {c} {c}) (tri v {c} {c}) → R u v)\n'
DECL = DECL.rstrip('\n')

def T(a, b, c): return ('t', a, b, c)

class Act:
    """the act read straight (mirror False) or reversed (mirror True): a tree of the reading is written in Lean
    through show, and each primitive returns (proof, lhs, rhs) with lhs and rhs trees of the reading"""
    def __init__(self, mirror):
        self.m = mirror
    def show(self, t):
        if isinstance(t, str): return t
        _, a, b, c = t
        if self.m: a, c = c, a
        return f'(tri {self.show(a)} {self.show(b)} {self.show(c)})'
    # the form
    def refl(self, t): return (f'(tie_refl {self.show(t)})', t, t)
    def symm(self, p):
        pr, l, r = p
        return (f'(tie_meet {pr} (tie_refl {self.show(l)}))', r, l)
    def trans(self, p, q):
        if p is None: return q
        if q is None: return p
        assert p[2] == q[1], ('trans', p[2], q[1])
        return (f'(tie_meet {self.symm(p)[0]} {q[0]})', p[1], q[2])
    def cong(self, i, t, p):
        """p : R u v carried into place i (0, 1, 2) of the reading's tree t, whose place i is u"""
        pr, u, v = p
        assert t[1 + i] == u, ('cong', t, u)
        parts = [self.refl(t[1]), self.refl(t[2]), self.refl(t[3])]
        parts[i] = p
        if self.m: parts = parts[::-1]
        out = list(t); out[1 + i] = v
        return (f'(tie_cong {parts[0][0]} {parts[1][0]} {parts[2][0]})', t, tuple(out))
    # the nesting at a letter
    def n12(self, c, a, b, d, e):
        """[[a b c] d e] ~ [a [b c d] e] in the reading"""
        l, r = T(T(a, b, c), d, e), T(a, T(b, c, d), e)
        if not self.m:
            return (f'(tie_N12_{c} {self.show(a)} {self.show(b)} {self.show(d)} {self.show(e)})', l, r)
        # reversed: tri e (tri d c b) a ~ tri e d (tri c b a) is N23 at c read at e d b a; so this is its symmetric
        p = (f'(tie_N23_{c} {self.show(e)} {self.show(d)} {self.show(b)} {self.show(a)})', r, l)
        return self.symm(p)
    def n23(self, c, a, b, d, e):
        """[a [b c d] e] ~ [a b [c d e]] in the reading"""
        l, r = T(a, T(b, c, d), e), T(a, b, T(c, d, e))
        if not self.m:
            return (f'(tie_N23_{c} {self.show(a)} {self.show(b)} {self.show(d)} {self.show(e)})', l, r)
        p = (f'(tie_N12_{c} {self.show(e)} {self.show(d)} {self.show(b)} {self.show(a)})', r, l)
        return self.symm(p)
    # the clause in front of every word: [b a [a a w]] ~ [a a [a c w]], c = tau_a(b)
    def clause(self, b, a, w):
        c = tau(a, b)
        l, r = T(b, a, T(a, a, w)), T(a, a, T(a, c, w))
        if not self.m:
            return (f'(tie_F_{b}{a}{a}{a} {self.show(w)})', l, r)
        # reversed: [[w a a] a b] ~ [[w c a] a a], the clause behind clauseB_{c a} read backwards
        p = (f'(clauseB_{c}{a} {ARGS} {self.show(w)})', r, l)
        return self.symm(p)
    def pull(self, c, p):
        """from R [c c u] [c c v] (in the reading) to R u v"""
        pr, l, r = p
        assert l[:3] == ('t', c, c) and r[:3] == ('t', c, c), ('pull', l, r)
        name = 'tie_pbB_' if self.m else 'tie_pbF_'
        return (f'({name}{c} {pr})', l[3], r[3])

def comb(ls):
    """the right comb of an odd list of leaves: [l0 l1 [l2 l3 [... [l(n-3) l(n-2) l(n-1)]]]]"""
    assert len(ls) % 2 == 1
    if len(ls) == 1: return ls[0]
    return T(ls[0], ls[1], comb(ls[2:]))

def wrap(A, ls, j, p):
    """p : R (comb ls[j:]) (comb ls'[j:]) carried under the rows ls[0:j] (j even), in the third place"""
    for i in range(j - 2, -1, -2):
        p = A.cong(2, T(ls[i], ls[i + 1], p[1]), p)
    return p

def step(A, ls, j, fwd):
    """one clause at place j of the string ls (letters, then words): fwd reads b a a a -> a a a c, else back"""
    win = ls[j:j + 4]
    if fwd:
        b, a = win[0], win[1]
        assert win == [b, a, a, a] and b in LET and a in LET and b != a, ('window', win)
        new = [a, a, a, tau(a, b)]
    else:
        a, c = win[0], win[3]
        assert win == [a, a, a, c] and c in LET and c != a, ('window', win)
        new = [tau(a, c), a, a, a]
    ls2 = ls[:j] + new + ls[j + 4:]
    def cl(src, dst, rest):
        """the clause from the window src to dst in front of the word rest"""
        if fwd:
            if src == win: return A.clause(src[0], src[1], rest)
            return A.symm(A.clause(dst[0], dst[1], rest))
        if src == win: return A.symm(A.clause(dst[0], dst[1], rest))
        return A.clause(src[0], src[1], rest)
    if j % 2 == 0:
        rest = comb(ls[j + 4:])
        p = cl(win, new, rest)
        assert p[1] == comb(ls[j:]) and p[2] == comb(ls2[j:])
        p = wrap(A, ls, j, p)
    else:
        a0 = ls[j - 1]; n = ls[j + 4]; Rr = comb(ls[j + 5:])
        def to_inner(w4):
            """[a0 p [q r [s n R]]] ~ [a0 [p q [r s n]] R], by the nesting at q, s and r"""
            p_, q_, r_, s_ = w4
            t0 = T(a0, p_, T(q_, r_, T(s_, n, Rr)))
            e1 = A.symm(A.n23(q_, a0, p_, r_, T(s_, n, Rr)))                  # t0 ~ [a0 [p q r] [s n R]]
            e2 = A.symm(A.n23(s_, a0, T(p_, q_, r_), n, Rr))                   # ~ [a0 [[p q r] s n] R]
            inner = A.trans(A.n12(r_, p_, q_, s_, n), A.n23(r_, p_, q_, s_, n))  # [[p q r] s n] ~ [p q [r s n]]
            e3 = A.cong(1, e2[2], inner)
            out = A.trans(e1, A.trans(e2, e3))
            assert out[1] == t0
            return out
        g1 = to_inner(win)
        g2 = to_inner(new)
        mid = A.cong(1, g1[2], cl(win, new, n))
        p = A.trans(g1, A.trans(mid, A.symm(g2)))
        assert p[1] == comb(ls[j - 1:]) and p[2] == comb(ls2[j - 1:]), (p[1], p[2])
        p = wrap(A, ls, j - 1, p)
    assert p[1] == comb(ls) and p[2] == comb(ls2)
    return p, ls2

def chain(A, ls, steps):
    p = None
    for j, fwd in steps:
        q, ls = step(A, ls, j, fwd)
        p = A.trans(p, q)
    return p, ls

out = []
def thm(name, doc, binders, stmt, proof):
    out.append(f'/-- {doc} -/\ntheorem {name} {DECL}\n    {binders} :\n    {stmt} :=\n  {proof}\n')

S = Act(False)

# the six clauses behind every word: [[w b a] a a] ~ [[w a a] a c], c = tau_a(b)
for a in LET:
    for b in LET:
        if b == a: continue
        c = tau(a, b); w = 'w'
        # [[[w b a] a a] a a] ~ [w [b a [a a a]] a] ~ [w [a a [a c a]] a] ~ [[[w a a] a c] a a], then the pull behind
        L0 = T(T(T(w, b, a), a, a), a, a)
        e1 = S.cong(0, L0, S.n12(a, w, b, a, a))                             # ~ [[w [b a a] a] a a]
        e2 = S.n12(a, w, T(b, a, a), a, a)                                  # ~ [w [[b a a] a a] a]
        inner = S.trans(S.n12(a, b, a, a, a), S.n23(a, b, a, a, a))          # [[b a a] a a] ~ [b a [a a a]]
        e3 = S.cong(1, e2[2], inner)
        e4 = S.cong(1, e3[2], S.clause(b, a, a))                             # ~ [w [a a [a c a]] a]
        lhs = S.trans(e1, S.trans(e2, S.trans(e3, e4)))
        R0 = T(T(T(w, a, a), a, c), a, a)
        f1 = S.cong(0, R0, S.n12(a, w, a, a, c))                             # ~ [[w [a a a] c] a a]
        f2 = S.n12(c, w, T(a, a, a), a, a)                                  # ~ [w [[a a a] c a] a]
        inner2 = S.trans(S.n12(a, a, a, c, a), S.n23(a, a, a, c, a))         # [[a a a] c a] ~ [a a [a c a]]
        f3 = S.cong(1, f2[2], inner2)
        rhs = S.trans(f1, S.trans(f2, f3))
        p = S.trans(lhs, S.symm(rhs))
        assert p[1] == L0 and p[2] == R0
        pr = f'(tie_pbB_{a} {p[0]})'
        thm(f'clauseB_{b}{a}', f'the cube clause behind every word, `w {b} {a}{a}{a} ~ w {a}{a}{a} {c}`: the doubled `{a}` put '
            f'behind, the nesting at letters, the clause in front, the pull-back behind (the kernel\'s `tie_B_{b}{a}{a}{a}`)',
            '(w : Word)', f'R (tri (tri w {b} {a}) {a} {a}) (tri (tri w {a} {a}) {a} {c})', pr)

def pull2(A, p, q, h, u, v):
    """from h : R [p q u] [p q v] (in the reading) to R u v"""
    X = [q] * 5 + [p] * 5
    carried = h
    for i in range(len(X) - 2, -1, -2):
        carried = A.cong(2, T(X[i], X[i + 1], carried[1]), carried)
    steps = [(8, False), (5, False)]
    Su, endu = chain(A, X + [p, q, u], steps)
    Sv, endv = chain(A, X + [p, q, v], steps)
    assert endu == [q] * 6 + [p] * 6 + [u]
    e = A.trans(A.symm(Su), A.trans(carried, Sv))
    for c in [q, q, q, p, p, p]:
        e = A.pull(c, e)
    assert e[1] == u and e[2] == v
    return e

def swap(A, a, c, h, rest_u, rest_v):
    """from h : R [a u w] [a v w'] (in the reading) to R [c u w] [c v w']; rest_* = (u, w)"""
    X = [c] + [a] * 5
    carried = h
    for i in range(len(X) - 2, -1, -2):
        carried = A.cong(2, T(X[i], X[i + 1], carried[1]), carried)
    steps = [(0, True), (3, True)]
    Su, endu = chain(A, X + [a] + list(rest_u), steps)
    Sv, endv = chain(A, X + [a] + list(rest_v), steps)
    assert endu == [a] * 6 + [c] + list(rest_u)
    e = A.trans(A.symm(Su), A.trans(carried, Sv))
    for _ in range(3):
        e = A.pull(a, e)
    return e

for mirror, side in ((False, 'F'), (True, 'B')):
    A = Act(mirror)
    for p in LET:
        for q in LET:
            if p == q: continue
            # in the reading the premise is [p q u] ~ [p q v]; behind, the reading's row (p, q) is the row q p of tri
            h = ('h', T(p, q, 'u'), T(p, q, 'v'))
            e = pull2(A, p, q, h, 'u', 'v')
            if not mirror:
                name, doc, prem = f'pull2F_{p}_{q}', f'the pull-back along `{p} {q}` in front, a derived rule of the cube law', \
                    f'(h : R (tri {p} {q} u) (tri {p} {q} v))'
            else:
                name, doc, prem = f'pull2B_{q}_{p}', f'the pull-back along `{q} {p}` behind, a derived rule of the cube law: ' \
                    f'`pull2F_{p}_{q}` read at the reversed act', f'(h : R (tri u {q} {p}) (tri v {q} {p}))'
            thm(name, doc, f'{{u v : Word}} {prem}', 'R u v', e[0])
    for a in LET:
        for c in LET:
            if a == c: continue
            h = ('h', T(a, 'u', 'w'), T(a, 'v', "w'"))
            e = swap(A, a, c, h, ('u', 'w'), ('v', "w'"))
            assert e[1] == T(c, 'u', 'w') and e[2] == T(c, 'v', "w'")
            if not mirror:
                name, doc = f'swapF_{a}_{c}', f'the front letter cancels: a tie of two words that begin with `{a}` holds with `{c}` in its place'
                prem, stmt = f"(h : R (tri {a} u w) (tri {a} v w'))", f"R (tri {c} u w) (tri {c} v w')"
            else:
                name, doc = f'swapB_{a}_{c}', f'the last letter cancels: a tie of two words that end with `{a}` holds with `{c}` in its place ' \
                    f'(`swapF_{a}_{c}` read at the reversed act)'
                prem, stmt = f"(h : R (tri w u {a}) (tri w' v {a}))", f"R (tri w u {c}) (tri w' v {c})"
            thm(name, doc, f"{{u v w w' : Word}} {prem}", stmt, e[0])

# the common merged pair, mu(x) = x x z, mu(y) = y y x, mu(z) = z z y (a step of the article's cancellation along the merge): three pulls along pairs
MU = {'x': 'xxz', 'y': 'yyx', 'z': 'zzy'}
def p2(side, p, q, h):
    if p == q: return f'(tie_pb{side}_{p} {h})'
    return f'(pull2{side}_{p}_{q} {ARGS} {h})'
def mu(a): return f'(tri {MU[a][0]} {MU[a][1]} {MU[a][2]})'
for a in LET:
    for b in LET:
        m = MU[a] + MU[b]
        # [[m0 m1 m2] [m3 m4 m5] u] ~ [m0 m1 [m2 m3 [m4 m5 u]]]: N12 at m2, N23 at m2, N23 at m4 (in the third place)
        def reg(u):
            t0 = T(T(m[0], m[1], m[2]), T(m[3], m[4], m[5]), u)
            e1 = S.n12(m[2], m[0], m[1], T(m[3], m[4], m[5]), u)
            e2 = S.n23(m[2], m[0], m[1], T(m[3], m[4], m[5]), u)
            e3 = S.cong(2, e2[2], S.n23(m[4], m[2], m[3], m[5], u))
            out = S.trans(e1, S.trans(e2, e3))
            assert out[1] == t0 and out[2] == comb(list(m) + [u])
            return out
        ru, rv = reg('u'), reg('v')
        body = S.trans(S.symm(ru), S.trans(('h', ru[1], rv[1]), rv))[0]
        pr = p2('F', m[4], m[5], p2('F', m[2], m[3], p2('F', m[0], m[1], body)))
        thm(f'mergeF_{a}_{b}', f'a common merged pair cancels in front: `[mu({a}) mu({b}) u] ~ [mu({a}) mu({b}) v]` gives `u ~ v`',
            f'{{u v : Word}} (h : R (tri {mu(a)} {mu(b)} u) (tri {mu(a)} {mu(b)} v))', 'R u v', pr)
        # behind: [u [m0 m1 m2] [m3 m4 m5]] ~ [[[u m0 m1] m2 m3] m4 m5] by N23 at m4 (in the first place) read backwards...
        def regB(u):
            t0 = T(u, T(m[0], m[1], m[2]), T(m[3], m[4], m[5]))
            # [u [m0 m1 m2] [m3 m4 m5]] ~ [[u m0 m1] m2 [m3 m4 m5]] (N12 at m1 backwards)
            e1 = S.symm(S.n12(m[1], u, m[0], m[2], T(m[3], m[4], m[5])))
            # [[u m0 m1] m2 [m3 m4 m5]] ~ [[u m0 m1] [m2 m3 m4] m5] (N23 at m3 backwards)
            e2 = S.symm(S.n23(m[3], T(u, m[0], m[1]), m[2], m[4], m[5]))
            # ~ [[[u m0 m1] m2 m3] m4 m5] (N12 at m3 backwards)
            e3 = S.symm(S.n12(m[3], T(u, m[0], m[1]), m[2], m[4], m[5]))
            out = S.trans(e1, S.trans(e2, e3))
            assert out[1] == t0 and out[2] == T(T(T(u, m[0], m[1]), m[2], m[3]), m[4], m[5])
            return out
        ru, rv = regB('u'), regB('v')
        body = S.trans(S.symm(ru), S.trans(('h', ru[1], rv[1]), rv))[0]
        pr = p2('B', m[0], m[1], p2('B', m[2], m[3], p2('B', m[4], m[5], body)))
        thm(f'mergeB_{a}_{b}', f'a common merged pair cancels behind: `[u mu({a}) mu({b})] ~ [v mu({a}) mu({b})]` gives `u ~ v`',
            f'{{u v : Word}} (h : R (tri u {mu(a)} {mu(b)}) (tri v {mu(a)} {mu(b)}))', 'R u v', pr)

HEAD = '''module

prelude

/-! The cancellation of Q6, read at the ties, as derived rules of the cube law at the frame of the letters.

The cube law's twenty-one rules (the kernel's `Q6.lean`) are hypotheses over a relation `R` on a variable word type
with a variable act `tri` and a frame `x`, `y`, `z` of three words. Its pull-back is along a doubled letter only.
Each statement of this file is a closed chain of those rules, every word in it a variable but the letters of the frame:

* `pull2F_p_q`, `pull2B_p_q` (p, q two different letters): the pull-back along any row of two letters, in front and
  behind. With the pull-back along a doubled letter, the pull-back along every written row of letters is a chain of
  these, one pull per pair.
* `swapF_a_c`, `swapB_a_c`: the front (last) letter cancels: a tie of two words that begin (end) with `a` holds with
  `c` in its place. This is the left (right) cancellation of one letter of Q6 written in a language whose terms have
  odd counts only.
* `clauseB_b_a`: the six cube clauses behind every word, which the behind chains read.
* `mergeF_a_b`, `mergeB_a_b`: the common merged pair of the dual braid monoid's merge cancels.

The behind theorems are the front chains read at the reversed act `fun a b c => tri c b a` (the nesting at a letter
read backwards is the nesting at that letter, the clause in front is the clause behind, the pull-back in front is the
pull-back behind), each written out by the generator `results/src/cancel/gen_cancel.py`. No axiom, no inductive type, no recursor, no
definition; no statement quantifies over a proposition or a relation but `R`. -/

set_option linter.unusedVariables false

@[expose] public section

namespace Tristar3
namespace CubeCancel

variable {Word : Type} {tri : Word → Word → Word → Word} {x y z : Word} {R : Word → Word → Prop}

'''
TAIL = '''
end CubeCancel
end Tristar3
'''
import re
AX = ''.join('#print axioms Tristar3.CubeCancel.%s\n' % n for n in re.findall(r'^theorem (\S+)', '\n'.join(out), re.M))
open(sys.argv[1], 'w', encoding='utf-8').write(HEAD + '\n'.join(out) + TAIL + '\n' + AX)
print(f'CANCEL: {len(out)} theorems written')
