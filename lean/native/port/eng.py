"""A small emitter of chains in the kernel's form: every step one rule of the pull law (or a theorem of Q6), every
proof a term over a bare relation R. Strings are lists of atoms; a string of odd length is read as its right comb.
Atoms: the frame letters x, y, z (centres of the nesting), and variables (any other name), which may stand last only.
Each proof carries its statement, checked here before any Lean is written."""
import re

LET = 'xyz'
Q6_INCLUDES = {}


def load_q6(path):
    src = open(path).read()
    for m in re.finditer(r'include ([^\n]*) in\n(?:/--(?:.|\n)*?-/\n)?theorem (\S+)', src):
        Q6_INCLUDES[m.group(2)] = m.group(1).split()


def third(a, b):
    return [c for c in LET if c not in (a, b)][0]


# ---- terms
def comb(s):
    s = list(s)
    assert len(s) % 2 == 1, s
    t = s[-1]
    for i in range(len(s) - 3, -1, -2):
        t = (s[i], s[i + 1], t)
    return t


def leaves(t):
    return [t] if isinstance(t, str) else leaves(t[0]) + leaves(t[1]) + leaves(t[2])


def lean(t):
    if isinstance(t, str):
        return t
    return f'(Word.tri {lean(t[0])} {lean(t[1])} {lean(t[2])})'


class Pf:
    def __init__(self, lhs, rhs, txt, uses=()):
        self.lhs, self.rhs, self.txt, self.uses = lhs, rhs, txt, set(uses)


def q6(name, *args):
    inc = Q6_INCLUDES[name]
    return f'({name} {" ".join(inc)}{"".join(" " + a for a in args)})', inc


def refl(t):
    return Pf(t, t, f'(tie_refl {lean(t)})', ['tie_refl'])


def back(p):
    return Pf(p.rhs, p.lhs, f'(tie_back tie_refl tie_meet {p.txt})', p.uses | {'tie_refl', 'tie_meet'})


def trans(p, q):
    assert p.rhs == q.lhs, (lean(p.rhs), lean(q.lhs))
    if isinstance(p.txt, str) and p.txt.startswith('(tie_refl'):
        return q
    if q.txt.startswith('(tie_refl'):
        return p
    return Pf(p.lhs, q.rhs, f'(tie_trans tie_refl tie_meet {p.txt} {q.txt})', p.uses | q.uses | {'tie_refl', 'tie_meet'})


def chain(*ps):
    r = ps[0]
    for p in ps[1:]:
        r = trans(r, p)
    return r


def cong(p1, p2, p3):
    if p1.txt.startswith('(tie_refl') and p2.txt.startswith('(tie_refl'):
        if p3.txt.startswith('(tie_refl'):
            return refl((p1.lhs, p2.lhs, p3.lhs))
        return Pf((p1.lhs, p2.lhs, p3.lhs), (p1.rhs, p2.rhs, p3.rhs), f'(tie_push tie_refl tie_cong {p3.txt})',
                  p3.uses | {'tie_refl', 'tie_cong'})
    return Pf((p1.lhs, p2.lhs, p3.lhs), (p1.rhs, p2.rhs, p3.rhs), f'(tie_cong {p1.txt} {p2.txt} {p3.txt})',
              p1.uses | p2.uses | p3.uses | {'tie_cong'})


def lift(c, a, b, d, e):
    """[[a b c] d e] ~ [a b [c d e]], c a letter"""
    assert c in LET, c
    txt, inc = q6(f'tie_lift_{c}', lean(a), lean(b), lean(d), lean(e))
    return Pf(((a, b, c), d, e), (a, b, (c, d, e)), txt, inc)


def n23(c, a, b, d, e):
    """[a [b c d] e] ~ [a b [c d e]], c a letter"""
    assert c in LET, c
    return Pf((a, (b, c, d), e), (a, b, (c, d, e)), f'(tie_N23_{c} {lean(a)} {lean(b)} {lean(d)} {lean(e)})',
              [f'tie_N23_{c}'])


# ---- the nesting at letter centres: any tree to its right comb
def to_left(U):
    """a right comb ~ the left comb of its leaves: [[[l0 l1 l2] l3 l4] ...]"""
    if isinstance(U, str):
        return refl(U)
    a, b, T = U
    cur = refl(U)
    L, q, T = a, b, T
    if isinstance(T, str):
        return refl(U)
    # state: cur proves U ~ (L, q, T) with L a left comb, T a right comb
    while not isinstance(T, str):
        r, s, T2 = T
        step = back(lift(r, L, q, s, T2))          # (L, q, (r, s, T2)) ~ ((L, q, r), s, T2)
        cur = trans(cur, step)
        L, q, T = (L, q, r), s, T2
    return cur                                      # U ~ (L, q, T), T a letter: a left comb


def peel(UL, C, V):
    """[UL C V] ~ comb, UL a left comb, C and V right combs"""
    if isinstance(UL, str):
        return join_atom(UL, C, V)
    L, l1, l2 = UL                                  # [[L l1 l2] C V] ~ [L l1 [l2 C V]]
    s1 = lift(l2, L, l1, C, V)
    s2 = cong(refl(L), refl(l1), join_atom(l2, C, V))
    cur = trans(s1, s2)
    W = cur.rhs[2]
    while not isinstance(L, str):
        L2, a, b = L                                # [[L2 a b] l1 W] ~ [L2 a [b l1 W]]
        st = lift(b, L2, a, l1, W)
        cur = trans(cur, st)
        L, l1, W = L2, a, (b, l1, W)
    return cur


def join_atom(U, C, V):
    """[U C V] ~ comb, U a letter, C and V right combs"""
    if isinstance(C, str):
        return refl((U, C, V))
    c1, c2, C2 = C
    s1 = n23(c2, U, c1, C2, V)                     # [U [c1 c2 C2] V] ~ [U c1 [c2 C2 V]]
    s2 = cong(refl(U), refl(c1), join_atom(c2, C2, V))
    return trans(s1, s2)


def join(U, C, V):
    """[U C V] ~ comb, for U, C, V right combs"""
    if isinstance(U, str):
        return join_atom(U, C, V)
    p = to_left(U)
    s1 = cong(p, refl(C), refl(V))
    return trans(s1, peel(p.rhs, C, V))


def norm(t):
    if isinstance(t, str):
        return refl(t)
    p = cong(norm(t[0]), norm(t[1]), norm(t[2]))
    return trans(p, join(*p.rhs))


def renorm(p):
    """a proof between two trees, read between their combs"""
    return chain(back(norm(p.lhs)), p, norm(p.rhs))


# ---- facts between strings: Pf whose sides are combs
def ctx(P, f, Q):
    """from R comb(U) comb(V), R comb(P+U+Q) comb(P+V+Q)"""
    P, Q = list(P), list(Q)
    if not P and not Q:
        return f
    if len(P) % 2 == 1:
        assert len(Q) % 2 == 1, (P, Q)
        g = cong(refl(comb(P)), f, refl(comb(Q)))
        return renorm(g)
    if Q:
        assert len(Q) % 2 == 0
        f = cong(f, refl(Q[0]), refl(comb(Q[1:])))
        if len(Q) > 0:
            f = renorm(f)
    for i in range(len(P) - 2, -1, -2):
        f = cong(refl(P[i]), refl(P[i + 1]), f)
    return f


def fact_check(f, s, t):
    assert f.lhs == comb(s), (lean(f.lhs), s)
    assert f.rhs == comb(t), (lean(f.rhs), t)
    return f


# the rules as string rewrites: (pattern, image, instance builder)
def inst_F(b, a, W):
    """b.aaa.W ~ aaa.c.W in front of a word W (a term)"""
    c = third(a, b)
    return Pf((b, a, (a, a, W)), (a, a, (a, c, W)), f'(tie_F_{b}{a}{a}{a} {lean(W)})', [f'tie_F_{b}{a}{a}{a}'])


def inst_B(b, a, W):
    """W.b.aaa ~ W.aaa.c behind a word W"""
    c = third(a, b)
    txt, inc = q6(f'tie_B_{b}{a}{a}{a}', lean(W))
    return Pf(((W, b, a), a, a), ((W, a, a), a, c), txt, inc)


def inst_SF(a, b, W):
    txt, inc = q6(f'tie_SF_{a}_{b}', lean(W))
    return Pf(comb([a] * 6 + [W]), comb([b] * 6 + [W]), txt, inc)


def inst_SB(a, b, W):
    txt, inc = q6(f'tie_SB_{a}_{b}', lean(W))
    return Pf((((W, a, a), a, a), a, a), (((W, b, b), b, b), b, b), txt, inc)


class Rule:
    """a rewrite pat -> img at a place of a string; front(W) gives the instance with a word behind, behindw(W) with a
    word in front (or None), closed() the closed instance (or None)"""
    def __init__(self, pat, img, front=None, behind=None, closed=None, name=''):
        self.pat, self.img, self.front, self.behind, self.closed, self.name = list(pat), list(img), front, behind, closed, name

    def rev(self):
        r = Rule(self.img, self.pat, name=self.name + "'")
        if self.front:
            r.front = lambda W, f=self.front: back(f(W))
        if self.behind:
            r.behind = lambda W, f=self.behind: back(f(W))
        if self.closed:
            r.closed = lambda f=self.closed: back(f())
        return r


def rule_F(b, a):
    c = third(a, b)
    return Rule([b, a, a, a], [a, a, a, c], front=lambda W: inst_F(b, a, W), behind=lambda W: inst_B(b, a, W),
                name=f'F_{b}{a}')


def rule_S(a, b):
    return Rule([a] * 6, [b] * 6, front=lambda W: inst_SF(a, b, W), behind=lambda W: inst_SB(a, b, W), name=f'S_{a}{b}')


def rule_closed(pat, img, pf, name):
    """a closed tie between two words (pf: R comb(pat) comb(img))"""
    return Rule(pat, img, closed=lambda: pf, name=name)


def rule_front(pat, img, mk, name):
    """a rule in front of every word: mk(W) proves R comb(pat+[W]) comb(img+[W]) (pat, img of even length)"""
    return Rule(pat, img, front=mk, name=name)


def apply(s, i, r):
    """R comb(s) comb(s') with s' = s with r applied at place i"""
    s = list(s)
    k = len(r.pat)
    assert s[i:i + k] == r.pat, (s, i, r.pat, r.name)
    P, rest = s[:i], s[i + k:]
    t = P + r.img + rest
    if r.closed is not None:
        f = r.closed()
        fact_check(f, r.pat, r.img)
        return fact_check(ctx(P, f, rest), s, t)
    if len(P) % 2 == 0 and rest and r.front:
        f = r.front(comb(rest))
        fact_check(f, r.pat + rest, r.img + rest)
        return fact_check(ctx(P, f, []), s, t)
    if len(P) % 2 == 1 and rest and r.front:
        f = r.front(rest[0])
        fact_check(f, r.pat + rest[:1], r.img + rest[:1])
        return fact_check(ctx(P, f, rest[1:]), s, t)
    if not rest and P and r.behind:
        f = r.behind(comb(P))
        return fact_check(renorm(f), s, t)
    raise ValueError(f'no instance of {r.name} at {i} in {"".join(s)}')


class Chain:
    """a chain of rewrites from a string, as one proof between combs"""
    def __init__(self, s, pf=None):
        self.s = list(s)
        self.pf = pf if pf is not None else refl(comb(self.s))
        self.start = list(pf.lhs and leaves(pf.lhs)) if pf is not None else list(s)

    def step(self, i, r):
        f = apply(self.s, i, r)
        self.pf = trans(self.pf, f)
        self.s = leaves(f.rhs)
        return self

    def find(self, r, start=0):
        k = len(r.pat)
        for i in range(start, len(self.s) - k + 1):
            if self.s[i:i + k] == r.pat:
                return i
        raise ValueError(f'{r.name} not found in {"".join(self.s)}')

    def do(self, r, at=None):
        return self.step(self.find(r) if at is None else at, r)


def pbF(a, f):
    """from R comb(aa+U) comb(aa+V), R comb(U) comb(V)"""
    assert f.lhs[0] == a and f.lhs[1] == a and f.rhs[0] == a and f.rhs[1] == a
    return Pf(f.lhs[2], f.rhs[2], f'(tie_pbF_{a} {f.txt})', f.uses | {f'tie_pbF_{a}'})


def pbB(a, f):
    """from R comb(U+aa) comb(V+aa), R comb(U) comb(V)"""
    U, V = leaves(f.lhs), leaves(f.rhs)
    assert U[-2:] == [a, a] and V[-2:] == [a, a]
    g = chain(norm((comb(U[:-2]), a, a)), f, back(norm((comb(V[:-2]), a, a))))
    return Pf(comb(U[:-2]), comb(V[:-2]), f'(tie_pbB_{a} {g.txt})', g.uses | {f'tie_pbB_{a}'})


def pb_front(f, n):
    """strip n doubled letters in front, each read off the string"""
    for _ in range(n):
        a = f.lhs[0]
        f = pbF(a, f)
    return f


def pb_back(f, n):
    for _ in range(n):
        a = leaves(f.lhs)[-1]
        f = pbB(a, f)
    return f


ORDER = ['tie_refl', 'tie_meet', 'tie_cong', 'tie_N12_x', 'tie_N12_y', 'tie_N12_z', 'tie_N23_x', 'tie_N23_y',
         'tie_N23_z', 'tie_F_yxxx', 'tie_F_zxxx', 'tie_F_xyyy', 'tie_F_zyyy', 'tie_F_xzzz', 'tie_F_yzzz', 'tie_pbF_x',
         'tie_pbF_y', 'tie_pbF_z', 'tie_pbB_x', 'tie_pbB_y', 'tie_pbB_z']


def theorem(name, doc, hyps, concl, pf, binders=''):
    """hyps: list of (name, Lean type); concl: (lhs, rhs) terms; the include line names the law's rules used"""
    assert pf.lhs == concl[0] and pf.rhs == concl[1], (lean(pf.lhs), lean(concl[0]), lean(pf.rhs), lean(concl[1]))
    hnames = {h for h, _ in hyps}
    used = [u for u in ORDER if u in pf.uses]
    extra = pf.uses - set(ORDER) - hnames
    assert not extra, extra
    hs = ''.join(f' ({h} : {ty})' for h, ty in hyps)
    inc = f'include {" ".join(used)} in\n' if used else ''
    return (f'{inc}/-- {doc} -/\ntheorem {name}{binders}{hs} :\n    R {lean(concl[0])}\n      {lean(concl[1])} :=\n'
            f'  {pf.txt}\n')


def hyp(name, lhs, rhs):
    return Pf(lhs, rhs, name, [name])
