# Writes the Lean chains of the count split's collapse form: from a tie of two one-letter words of different counts,
# K a^n a^(n+d), the power a^d acts as a neutral in front and behind, at every word w, and at d = 2 the doubled letter
# and the lap are neutral.  The letter `a` and the word `w` are word variables: the statements hold at every word `a`,
# a letter among them.  Every step is one instance of a line (carry, pullF, pullB, meet, nest) or of a lemma of `Base6`
# (derived from those lines); the regroupings between two trees of one string are written out by `norm`.
# usage: gen_split.py OUT.lean NAME "n,d ..."     gen_split.py conv OUT.lean NAME "e,n,d ..."
import sys

ARGS_L = ['carry', 'pullF', 'pullB', 'meet', 'nest']
LINES = {
    'carry': '(carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))',
    'pullF': '(pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)',
    'pullB': '(pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)',
    'meet': '(meet : ∀ a b c : Word, K a c → K b c → K a b)',
    'nest': '(nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))',
}
B5 = 'carry pullF pullB meet nest'
TR = 'meet nest pullF'

def canon(s):
    s = list(s)
    assert len(s) % 2 == 1, s
    return s[0] if len(s) == 1 else (s[0], s[1], canon(s[2:]))
def flat(t): return [t] if isinstance(t, str) else flat(t[0]) + flat(t[1]) + flat(t[2])
def lean(t): return t if isinstance(t, str) else f"(tri {lean(t[0])} {lean(t[1])} {lean(t[2])})"
def subst(t, v, r): return (r if t == v else t) if isinstance(t, str) else tuple(subst(x, v, r) for x in t)

def trans(p, q):
    if p is None: return q
    if q is None: return p
    return f"(Base6.trans {TR} {p} {q})"
def symm(p): return None if p is None else f"(Base6.symm {TR} {p})"
def refl(t): return f"(Base6.refl {TR} {lean(t)})"
def c1(u, v, b, c, p): return None if p is None else f"(Base6.c1_of {B5} {lean(u)} {lean(v)} {lean(b)} {lean(c)} {p})"
def c2(u, v, a, c, p): return None if p is None else f"(carry {lean(u)} {lean(v)} {lean(a)} {lean(c)} {p})"
def c3(u, v, a, b, p): return None if p is None else f"(Base6.c3_of {B5} {lean(u)} {lean(v)} {lean(a)} {lean(b)} {p})"

def norm(t):
    """(proof of K t (canon (flat t)) or None when t is already canonical, canon tree)"""
    if isinstance(t, str): return None, t
    A, Bt, C = t
    pA, cA = norm(A); pB, cB = norm(Bt); pC, cC = norm(C)
    p = c1(A, cA, Bt, C, pA)
    p = trans(p, c2(Bt, cB, cA, C, pB))
    p = trans(p, c3(C, cC, cA, cB, pC))
    if isinstance(cA, str) and isinstance(cB, str): return p, (cA, cB, cC)
    if not isinstance(cA, str):
        a1, a2, A1 = cA
        step = f"(Base6.glue_of {B5} {lean(a1)} {lean(a2)} {lean(A1)} {lean(cB)} {lean(cC)})"
        pi, ci = norm((A1, cB, cC))
        return trans(trans(p, step), c3((A1, cB, cC), ci, a1, a2, pi)), (a1, a2, ci)
    b1, b2, B1 = cB
    step = f"(Base6.n23 {B5} {lean(cA)} {lean(b1)} {lean(b2)} {lean(B1)} {lean(cC)})"
    pi, ci = norm((b2, B1, cC))
    return trans(trans(p, step), c3((b2, B1, cC), ci, cA, b1, pi)), (cA, b1, ci)

class Book:
    def __init__(self, name, n, d):
        self.name, self.n, self.d = name, n, d
        self.lines = ARGS_L
        self.thms = []; self.k = 0
    def call(self, nm): return f"({nm} a w {' '.join(self.lines)} h)"
    def add(self, lt, rt, term, nm=None, doc=None):
        """record a theorem K lt rt := term; return (canon lt, canon rt, proof term of K canon canon)"""
        self.k += 1; nm = nm or f"s{self.k}"
        self.thms.append((nm, lt, rt, term, doc))
        pl, cl = norm(lt); pr, cr = norm(rt)
        return cl, cr, trans(symm(pl), trans(self.call(nm), pr))
    # a tie is (tree, tree, proof)
    def ctx(self, tie, p, s):
        """K u v gives K (p u s) (p v s), p and s strings of words with an even count together"""
        u, v, pr = tie
        assert (len(p) + len(s)) % 2 == 0
        if not p and not s: return tie
        if len(p) >= 2:
            U, V, q = self.ctx(tie, p[2:], s)
            return (p[0], p[1], U), (p[0], p[1], V), c3(U, V, p[0], p[1], q)
        if len(s) >= 2:
            U, V, q = self.ctx(tie, p, s[:-2])
            return (U, s[-2], s[-1]), (V, s[-2], s[-1]), c1(U, V, s[-2], s[-1], q)
        return (p[0], u, s[0]), (p[0], v, s[0]), c2(u, v, p[0], s[0], pr)
    def stepc(self, tie, doc=None):
        """a theorem for the tie at its canonical trees"""
        u, v, pr = tie
        pl, cl = norm(u); pr2, cr = norm(v)
        return self.add(cl, cr, trans(symm(pl), trans(pr, pr2)), doc=doc)
    def strip_front(self, tie):
        u, v, pr = tie
        _, cu = norm(u); _, cv = norm(v)
        assert cu[:2] == cv[:2], (cu, cv)
        return self.add(cu[2], cv[2], f"(pullF {lean(cu[0])} {lean(cu[1])} {lean(cu[2])} {lean(cv[2])} {self.fix(tie)})")
    def strip_back(self, tie):
        u, v, pr = tie
        fu, fv = flat(u), flat(v)
        assert fu[-2:] == fv[-2:]
        U, V = (canon(fu[:-2]), fu[-2], fu[-1]), (canon(fv[:-2]), fv[-2], fv[-1])
        pU, _ = norm(U); pV, _ = norm(V)
        pr2 = trans(pU, trans(self.fix(tie), symm(pV)))
        return self.add(U[0], V[0], f"(pullB {lean(U[1])} {lean(U[2])} {lean(U[0])} {lean(V[0])} {pr2})")
    def fix(self, tie):
        """proof of K (canon u) (canon v) from the tie"""
        u, v, pr = tie
        pu, _ = norm(u); pv, _ = norm(v)
        return trans(symm(pu), trans(pr, pv))
    def sym(self, tie): return tie[1], tie[0], symm(tie[2])
    def tr(self, t1, t2):
        assert flat(t1[1]) == flat(t2[0])
        p1, _ = norm(t1[1]); p2, _ = norm(t2[0])
        return t1[0], t2[1], trans(t1[2], trans(p1, trans(symm(p2), t2[2])))
    def jn(self, t1, t2):
        """t1: K (u x u) (v y v), t2: K (x x x) (y y y), as strings with u, x, v, y given by the caller"""
        raise NotImplementedError

def power(k, tail=None): return ['a'] * k + ([tail] if tail else [])

def write(path, name, cases):
    out = []
    lines = ARGS_L
    hdr = f"""module

prelude
public import Base6

/-! Written by `results/src/count/gen_split.py`. The count split's collapse form over the eleven lines: a tie
of two one-letter words of different counts, `K a^n a^(n+d)`, makes `a^d` a neutral in front and behind, at every word
`w`. `a` and `w` are
word variables, so each statement holds at every word `a`, a letter among them. A word `x1 x2 ... xk` is written as
its canonical tree `[x1 x2 [x3 x4 [...]]]`. Each theorem is one instance of a line or of a lemma of `Base6`, with the
regroupings by the nesting. Every theorem takes the lines it uses as hypotheses, and no axiom. -/

@[expose] public section

set_option linter.unusedVariables false

namespace Tristar3
namespace {name}
"""
    out.append(hdr)
    finals = []
    for (n, d) in cases:
        bk = Book(f"c{n}_{d}", n, d)
        res = derive(bk, n, d)
        ns = f"n{n}d{d}"
        out.append(f"\nnamespace {ns}\n")
        sig = "{Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (a w : Word)\n    " + \
              "\n    ".join(LINES[l] for l in lines) + f"\n    (h : K {lean(canon(power(n)))} {lean(canon(power(n + d)))})"
        for nm, lt, rt, term, doc in bk.thms:
            if doc: out.append(f"/-- {doc} -/")
            out.append(f"theorem {nm} {sig} :\n    K {lean(lt)} {lean(rt)} :=\n  {term}")
        out.append(f"\nend {ns}\n")
        for nm in res: finals.append(f"{ns}.{nm}")
    out.append(f"end {name}\nend Tristar3\n")
    for f in finals: out.append(f"#print axioms Tristar3.{name}.{f}")
    open(path, 'w').write('\n'.join(out) + '\n')

def neutral_pair(bk, t1, e):
    """from t1 : K a a^(e+1), the neutral a^e in front and behind, at the word w"""
    f = bk.ctx(t1, ['a'], ['w'])                  # a a w ~ a a^(e+1) w
    f = bk.strip_front(bk.stepc(f))               # w ~ a^e w
    front = bk.add(canon(power(e, 'w')), 'w', symm(bk.fix(f)) , nm=f"front{e}",
                   doc=f"the neutral in front: `a^{e} w ~ w`")
    g = bk.ctx(t1, ['w', 'a'], [])                # w a a ~ w a a^(e+1)
    g = bk.strip_back(bk.stepc(g))                # w ~ w a^e
    back = bk.add(canon(['w'] + ['a'] * e), 'w', symm(bk.fix(g)), nm=f"back{e}",
                  doc=f"the neutral behind: `w a^{e} ~ w`")
    return front, back

def front_at(bk, e, X):
    """the theorem front{e} at w := X (a tree): K (a^e X) X"""
    t = subst(canon(power(e, 'w')), 'w', X)
    call = f"(front{e} a {lean(X)} {' '.join(bk.lines)} h)"
    return t, X, call

def derive(bk, n, d):
    h = (canon(power(n)), canon(power(n + d)), 'h')
    t = h
    for _ in range((n - 1) // 2): t = bk.strip_front(t)
    t = bk.stepc(t, doc=f"the premise pulled to `a ~ a^{d + 1}`") if n > 1 else t
    names = []
    e = d
    neutral_pair(bk, t, e); names += [f"front{e}", f"back{e}"]
    if e == 2:
        # the lap a^6 from the doubled letter, three times
        W = 'w'
        s1 = front_at(bk, 2, canon(power(4, 'w')))
        s2 = front_at(bk, 2, canon(power(2, 'w')))
        s3 = (canon(power(2, 'w')), 'w', f"(front2 a w {' '.join(bk.lines)} h)")
        tt = bk.tr(bk.tr(s1, s2), s3)
        bk.add(canon(power(6, 'w')), 'w', bk.fix(tt), nm="lap", doc="the lap is a neutral: `a^6 w ~ w`")
        names.append("lap")
    return names

def main():
    path, name = sys.argv[1], sys.argv[2]
    cases = [tuple(map(int, c.split(','))) for c in (sys.argv[3] if len(sys.argv) > 3 else '1,2').split()]
    write(path, name, cases)

def write_conv(path, name, triples):
    """the converse at each written (e, n, d), e | d: the neutral a^e gives the tie K a^n a^(n+d) back"""
    out = [f"""module

prelude
public import Base6
public import SpineShift

/-! Written by `results/src/count/gen_split.py`. The converse of the count split's collapse form over the eleven lines: if `a^e`
is a neutral in front of one word `w0`, then `a^n ~ a^(n+d)` at each written `n` and each written `d` that `e` divides:
the neutral in front of `w0` is a neutral in front of every word by `Spine.Six.tail2_0` (`e = 2`) or
`Spine.Shift.tailE_0`. With `Split11`, at the counts it writes, this states the tie of two one-letter words at its
closing (reading A): `a^n ~ a^(n+d)` exactly when `a^e` is a neutral. Each theorem takes the lines it uses and the neutral as
hypotheses, and no axiom. -/

@[expose] public section

set_option linter.unusedVariables false

namespace Tristar3
namespace {name}
"""]
    finals = []
    for (e, n, d) in triples:
        assert d % e == 0 and e % 2 == 0
        sig = "{Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (a : Word)\n    " + \
              "\n    ".join(LINES[l] for l in ARGS_L) + f"\n    (w0 : Word) (hn : K {lean(canon(power(e, 'w0')))} w0)"
        tail = 'Spine.Six.tail2_0' if e == 2 else f'Spine.Shift.tail{e}_0'
        p = None; cur = canon(power(n + d))
        for k in range(d // e, 0, -1):
            X = canon(power(n + (k - 1) * e))
            t = subst(canon(power(e, 'w')), 'w', X)
            pt, ct = norm(t)
            assert flat(t) == power(n + k * e)
            p = trans(p, trans(symm(pt), f"({tail} {' '.join(ARGS_L)} hn {lean(X)})"))     # a^(n+ke) ~ a^(n+(k-1)e)
        nm = f"e{e}_n{n}_d{d}"
        out.append(f"/-- the neutral `a^{e}` gives `a^{n} ~ a^{n + d}` -/")
        out.append(f"theorem {nm} {sig} :\n    K {lean(canon(power(n)))} {lean(canon(power(n + d)))} :=\n  {symm(p)}")
        finals.append(nm)
    out.append(f"end {name}\nend Tristar3\n")
    for f in finals: out.append(f"#print axioms Tristar3.{name}.{f}")
    open(path, 'w').write('\n'.join(out) + '\n')

if __name__ == '__main__':
    if sys.argv[1] == 'conv':
        write_conv(sys.argv[2], sys.argv[3], [tuple(map(int, c.split(','))) for c in sys.argv[4].split()])
    else:
        main()
