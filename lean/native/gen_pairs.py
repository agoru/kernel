#!/usr/bin/env python3
"""Writes the Lean files of `native/` for a tie of two contexts added to the cube law or to the twin's: C1, the law J at
a frame, J read at the cubes of each law, the twin's cross ties, and the twin's fold ties with the squares tied.

A theorem here is a chain, each step one rule at one place, written as a kernel term at words. The chains are found
outside Lean, by a closure of each law on the strings of letters up to a count (every tie it joins recorded with its
reason: a rule at a place, a shorter tie in a context, the pull-back along a doubled letter, a premise)
or by a search on strings with a word variable; neither is a step of a proof, and Lean checks each term. Every tie a
closure joins and a chain cites is written once, as a theorem of its own that the chains name: the law's own ties
before the ties that need a premise, so those are shared by every theorem of the law.

    python3 -I gen_pairs.py           write the files
    python3 -I gen_pairs.py --check   compare the files with what would be written
"""
import itertools, os, re, sys
from collections import deque

HERE = os.path.dirname(os.path.abspath(__file__))
_OV = os.path.join(HERE, 'oversort.py'); OV = {}
exec(compile(open(_OV, encoding='utf-8').read(), _OV, 'exec'), OV)
NAMES = []
L3 = 'xyz'


def third(a, b): return next(c for c in L3 if c not in (a, b))


# ---------------------------------------------------------------- words: a symbol, or ('t', u, c, w)
def T(u, c, w): return ('t', u, c, w)
def sym(t): return isinstance(t, str)
def Lw(t): return t if sym(t) else f"(Word.tri {Lw(t[1])} {Lw(t[2])} {Lw(t[3])})"
def leaves(t): return [t] if sym(t) else leaves(t[1]) + leaves(t[2]) + leaves(t[3])
def comb(s):
    s = list(s)
    return s[0] if len(s) == 1 else T(s[0], s[1], comb(s[2:]))
def combT(l, tail): return tail if not l else T(l[0], l[1], combT(l[2:], tail))
def lcomb(w, l):
    for i in range(0, len(l), 2): w = T(w, l[i], l[i + 1])
    return w
def is_comb(t):
    while not sym(t):
        if not (sym(t[1]) and sym(t[2])): return False
        t = t[3]
    return True
def subst(t, m): return m.get(t, t) if sym(t) else T(subst(t[1], m), subst(t[2], m), subst(t[3], m))


# ---------------------------------------------------------------- ties with their terms
class P:
    """a tie `R lhs rhs` with its term"""
    def __init__(self, lhs, rhs, term, is_refl=False):
        self.lhs, self.rhs, self.term, self.is_refl = lhs, rhs, term, is_refl
def refl(t): return P(t, t, f"(tie_refl {Lw(t)})", True)
def back(p): return p if p.is_refl else P(p.rhs, p.lhs, f"(tie_back tie_refl tie_meet {p.term})")
def trans(*ps):
    """the chain of the ties, balanced so that its nesting grows with the logarithm of its length"""
    for a, b in zip(ps, ps[1:]):
        assert a.rhs == b.lhs, (Lw(a.rhs), Lw(b.lhs))
    qs = [p for p in ps if not p.is_refl]
    if not qs: return refl(ps[0].lhs)
    def bal(l):
        if len(l) == 1: return l[0].term
        k = len(l) // 2
        return f"(tie_trans tie_refl tie_meet {bal(l[:k])}\n    {bal(l[k:])})"
    return P(ps[0].lhs, ps[-1].rhs, bal(qs))
def cong(pu, pc, pw):
    lhs, rhs = T(pu.lhs, pc.lhs, pw.lhs), T(pu.rhs, pc.rhs, pw.rhs)
    if pu.is_refl and pc.is_refl and pw.is_refl: return refl(lhs)
    if pu.is_refl and pc.is_refl: return P(lhs, rhs, f"(tie_push tie_refl tie_cong {pw.term})")
    return P(lhs, rhs, f"(tie_cong {pu.term} {pc.term} {pw.term})")
def push(a, b, p): return cong(refl(a), refl(b), p)


def lift(c, a, b, d, e):
    """the lift at the letter c: [[a b c] d e] ~ [a b [c d e]]"""
    return P(T(T(a, b, c), d, e), T(a, b, T(c, d, e)),
             f"(tie_lift_{c} tie_refl tie_meet tie_N12_{c} tie_N23_{c} {Lw(a)} {Lw(b)} {Lw(d)} {Lw(e)})")
def n23(c, a, b, d, e):
    """the nesting at the letter c: [a [b c d] e] ~ [a b [c d e]]"""
    return P(T(a, T(b, c, d), e), T(a, b, T(c, d, e)), f"(tie_N23_{c} {Lw(a)} {Lw(b)} {Lw(d)} {Lw(e)})")


def norm(t):
    """t tied to the right comb of its string, by the nesting at the letters it writes"""
    if sym(t) or is_comb(t): return refl(t)
    pu, pc, pv = norm(t[1]), norm(t[2]), norm(t[3])
    return trans(cong(pu, pc, pv), merge3(pu.rhs, pc.rhs, pv.rhs))
def merge3(U, C, V):
    """U, C, V right combs: [U C V] tied to the right comb of its string"""
    t = T(U, C, V)
    if is_comb(t): return refl(t)
    if sym(U):
        c0, c1, Cr = C[1], C[2], C[3]
        st = n23(c1, U, c0, Cr, V)
        return trans(st, push(U, c0, merge3(c1, Cr, V)))
    u0, u1, Ur = U[1], U[2], U[3]
    if sym(Ur):
        st = lift(Ur, u0, u1, C, V)
        return trans(st, push(u0, u1, merge3(Ur, C, V)))
    s = leaves(U)
    left = T(comb(s[:-2]), s[-2], s[-1])
    s1 = trans(cong(back(norm(left)), refl(C), refl(V)), lift(s[-1], comb(s[:-2]), s[-2], C, V))
    tail = merge3(s[-1], C, V)
    s2 = push(comb(s[:-2]), s[-2], tail)
    return trans(s1, s2, merge3(comb(s[:-2]), s[-2], tail.rhs))
def to_tree(t): return back(norm(t))   # comb(leaves t) ~ t


# ---------------------------------------------------------------- a section of a file: its law and its theorems
FORM = ["(tie_refl : ∀ (w : Word), R w w)",
        "(tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)",
        "(tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (Word.tri u c v) (Word.tri u' c' v'))"]
def NRULES():
    return ([f"(tie_N12_{c} : ∀ (a b d e : Word), R (Word.tri (Word.tri a b {c}) d e) (Word.tri a (Word.tri b {c} d) e))" for c in L3]
            + [f"(tie_N23_{c} : ∀ (a b d e : Word), R (Word.tri a (Word.tri b {c} d) e) (Word.tri a b (Word.tri {c} d e)))" for c in L3])
CL = [(a, b, third(a, b)) for a in L3 for b in L3 if b != a]
def q6_front(): return [(f"tie_F_{b}{a * 3}", b + a * 3, a * 3 + c) for (a, b, c) in CL]
def twin_front(): return [(f"tie_TF_{a}{b * 3}", a + b * 3, c * 3 + a) for (a, b, c) in CL]
def clause_line(n, p, q): return f"({n} : ∀ (w : Word), R {Lw(combT(list(p), 'w'))} {Lw(combT(list(q), 'w'))})"
def PB():
    return ([f"(tie_pbF_{c} : ∀ {{u v : Word}}, R (Word.tri {c} {c} u) (Word.tri {c} {c} v) → R u v)" for c in L3]
            + [f"(tie_pbB_{c} : ∀ {{u v : Word}}, R (Word.tri u {c} {c}) (Word.tri v {c} {c}) → R u v)" for c in L3])
CUBE3 = {c: T(c, c, c) for c in L3}


class Law:
    """a law at the frame (x, y, z): its variable block, its rule names in order, its clauses in front of every word"""
    def __init__(self, key, lines, clauses):
        self.key, self.lines = key, lines
        self.names = [re.match(r"\((\w+) :", l).group(1) for l in lines]
        self.clauses = clauses          # [(name, lhs string, rhs string)], each in front of every word
    def block(self):
        return "variable {x y z : Word} {R : Word → Word → Prop}\n" + "\n".join("  " + l for l in self.lines)


def q6_law():
    """the kernel's law, its 21 rules, as `Prelude3` writes them: no relation of a map beside `R`"""
    k = open(os.path.join(HERE, '..', 'ternary', 'Prelude3.lean'), encoding='utf-8').read()
    blk = re.search(r"variable \{x y z : Word\} \{R : Word → Word → Prop\}\n(.*?)\n\n", k, re.S).group(1)
    lines = [l.strip() for l in blk.split('\n')]
    return lines
Q6LINES = q6_law()
assert len(Q6LINES) == 21
def twin_lines():
    """the twin's pull law: the kernel's rules with the twin's clauses in place of the cube clauses (`emit.py`,
    `law('pull-twin')`), with no relation beside `R`"""
    out = []
    for l in Q6LINES:
        if l.startswith('(tie_F_'): continue
        if l.startswith('(tie_pbF_x'): out += [clause_line(n, p, q) for (n, p, q) in twin_front()]
        out.append(l)
    return out
LAWS = {
    'q6': Law('q6', Q6LINES, q6_front()),
    'tw': Law('tw', twin_lines(), twin_front()),
    'J': Law('J', FORM + NRULES() + [clause_line(*c) for c in q6_front()] + [clause_line(*c) for c in twin_front()]
             + PB(), q6_front() + twin_front()),
}
assert LAWS['q6'].names[:3] == ['tie_refl', 'tie_meet', 'tie_cong']


class Sec:
    """the theorems of one section: each with the rules it includes and the premises it takes"""
    def __init__(self, law, prems=None):
        self.law, self.prems, self.text, self.used, self.pused, self.memo = law, dict(prems or {}), [], {}, {}, {}
        self.n = 0
    def used_in(self, term, names):
        return [n for n in names if re.search(r"(?<![\w.])%s(?!\w)" % re.escape(n), term)]
    def thm(self, name, binders, p, doc, lhs=None, rhs=None, prems=None):
        if lhs is not None: assert p.lhs == lhs and p.rhs == rhs, name
        prems = self.prems if prems is None else prems
        term = p.term
        u = self.used_in(term, self.law.names)
        pr = self.used_in(term, list(prems))
        self.used[name], self.pused[name] = u, pr
        NAMES.append(name)
        inc = f"include {' '.join(u)} in\n" if u else ""
        bs = (" " + binders if binders else "") + "".join(f" ({q} : {prems[q]})" for q in pr)
        self.text.append(f"{inc}/-- {doc} -/\ntheorem {name}{bs} :\n    R {Lw(p.lhs)}\n      {Lw(p.rhs)} :=\n  {term}\n")
        return name
    def fn(self, name):
        """the theorem with its rules, before its own arguments (it takes no premise)"""
        assert not self.pused[name], name
        return ' '.join([name] + self.used[name])
    def call(self, name, args=''):
        a = ' '.join(self.used[name] + ([args] if args else []) + self.pused[name])
        return f"({name} {a})" if a else name


# ---------------------------------------------------------------- the closure of a law on strings, with reasons
def words(n): return (''.join(p) for p in itertools.product(L3, repeat=n))


class Closure:
    """The ties of a law on the strings of letters up to the count N, each union with its reason. The rules are
    (lhs, rhs, mode) with mode 'any', 'front' (a letter after) or 'behind' (a letter before). `base` rules and the
    pull-backs and contexts are closed first; then the other rules and the pins. So every tie of the base law has a
    chain in it alone. No relabelling of the letters is a step: a closure of a law whose rules every relabelling keeps
    is kept by them, and a premise read at relabelled letters is a rule of its own, written out."""
    def __init__(self, N, rules, nbase, pins=()):
        self.N, self.rules, self.nbase, self.pins = N, rules, nbase, list(pins)
        self.lens = list(range(1, N + 1, 2))
        self.par, self.adj, self.mem, self.pending = {}, {}, {}, []
    def find(self, w):
        p = self.par; r = w
        while p.get(r, r) != r: r = p[r]
        while p.get(w, w) != r: p[w], w = r, p[w]
        return r
    def union(self, a, b, just):
        if len(a) != len(b) or len(a) > self.N: return
        ra, rb = self.find(a), self.find(b)
        if ra == rb: return
        if rb < ra: ra, rb = rb, ra
        self.par[rb] = ra
        moved = self.mem.pop(rb, [rb])
        self.mem.setdefault(ra, [ra]).extend(moved)
        self.pending.extend(moved)
        self.adj.setdefault(a, []).append((b, just, 1)); self.adj.setdefault(b, []).append((a, just, -1))
        self.changed = True
    def same(self, a, b): return len(a) == len(b) and self.find(a) == self.find(b)
    def seed(self, ks):
        for n in self.lens:
            for w in words(n):
                for k in ks:
                    P_, Q_, mode = self.rules[k]
                    for (A, B, d) in ((P_, Q_, 1), (Q_, P_, -1)):
                        s = 0
                        while True:
                            i = w.find(A, s)
                            if i < 0: break
                            s = i + 1
                            if mode == 'front' and i + len(A) >= n: continue
                            if mode == 'behind' and i == 0: continue
                            self.union(w, w[:i] + B + w[i + len(A):], ('rule', k, i, d))
    def sweep(self):
        """one pass: each word whose class has changed since the last pass is carried into the contexts, and each
        class that has changed is read back along a doubled letter"""
        pend, self.pending, seen, changed = self.pending, [], set(), []
        for w in pend:
            if w not in seen: seen.add(w); changed.append((w, self.find(w)))
        for w, r in changed:
            if len(w) + 2 <= self.N:
                for a in L3:
                    for b in L3:
                        self.union(a + b + w, a + b + r, ('pre', a + b, w, r))
                        self.union(w + a + b, r + a + b, ('suf', a + b, w, r))
                        self.union(a + w + b, a + r + b, ('wrap', a, b, w, r))
        for n in self.lens:
            m = n + 2
            if m > self.N: break
            touched = []
            for w, r in changed:
                if len(w) == m and self.find(w) not in touched: touched.append(self.find(w))
            for mem in (sorted(self.mem[r]) for r in touched):
                if len(mem) < 2: continue
                for c in L3:
                    fr = [w for w in mem if w.startswith(c + c)]
                    for u in fr[1:]: self.union(fr[0][2:], u[2:], ('canF', c, fr[0], u))
                    bh = [w for w in mem if w.endswith(c + c)]
                    for u in bh[1:]: self.union(bh[0][:-2], u[:-2], ('canB', c, bh[0], u))
    def extend(self, rules, pins=(), targets=()):
        """a closure of this one's law with more rules and pins: its ties and their reasons first, then the new ones,
        until each pair of `targets` is tied (to the end if none is given)"""
        c = Closure(self.N, self.rules + list(rules), self.nbase, pins)
        c.par = dict(self.par)
        c.adj = {w: list(l) for w, l in self.adj.items()}
        c.mem = {r: list(l) for r, l in self.mem.items()}
        c.done = True
        return c.close(targets)
    def close(self, targets=()):
        for phase in (0, 1):
            if phase == 0 and getattr(self, 'done', False): continue
            if phase == 0: self.seed(range(self.nbase))
            else:
                for (u, v) in self.pins: self.union(u, v, ('pin', u, v))
                self.seed(range(self.nbase, len(self.rules)))
            while True:
                if phase == 1 and targets and all(self.same(a, b) for a, b in targets): return self
                self.changed = False
                self.sweep()
                if not self.changed: break
        return self
    def path(self, a, b):
        prev = {a: None}; q = [a]
        while q and b not in prev:
            nq = []
            for u in q:
                for (v, j, o) in self.adj.get(u, []):
                    if v not in prev: prev[v] = (u, j, o); nq.append(v)
            q = nq
        assert b in prev, ('no path', a, b)
        out, v = [], b
        while prev[v] is not None:
            u, j, o = prev[v]; out.append((u, v, j, o)); v = u
        return out[::-1]


# ---------------------------------------------------------------- one step of a chain on strings
def at_front(F, A, B, s, i, rev):
    """the clause F (A in front of every word to B) at the even place i of the string s, whose letters after A are
    a word: the clause at that word, pushed past the pairs in front"""
    tail = comb(s[i + len(A):])
    p = P(combT(list(A), tail), combT(list(B), tail), f"({F} {Lw(tail)})")
    if rev: p = back(p)
    for j in range(i - 2, -2, -2): p = push(s[j], s[j + 1], p)
    return p


def at_place(F, A, B, s, i, rev):
    """the clause F at any place i of s (letters, a word variable possibly first or last): in front at an even place;
    at an odd place, inside the self-dual place of an act, in front of the next letter; at the end, behind a doubled x
    pulled back. s[i:i+len(A)] is A (B if rev)."""
    s = list(s); n = len(A)
    src, dst = (B, A) if rev else (A, B)
    assert s[i:i + n] == list(src), (s, i, src)
    t = s[:i] + list(dst) + s[i + n:]
    suf = s[i + n:]
    if i % 2 == 0:
        assert suf
        p = at_front(F, A, B, s if not rev else t, i, False)
        if rev: p = back(p)
        return p, t
    if suf:
        pre = s[:i]
        ta = T(comb(pre), combT(list(src), suf[0]), comb(suf[1:]))
        tb = T(comb(pre), combT(list(dst), suf[0]), comb(suf[1:]))
        q = P(combT(list(A), suf[0]), combT(list(B), suf[0]), f"({F} {suf[0]})")
        if rev: q = back(q)
        p = trans(to_tree(ta), cong(refl(comb(pre)), q, refl(comb(suf[1:]))), norm(tb))
        return p, t
    pp, _ = at_place(F, A, B, s + ['x', 'x'], i, rev)
    su, sv = T(comb(s), 'x', 'x'), T(comb(t), 'x', 'x')
    q = trans(norm(su), pp, to_tree(sv))
    return P(comb(s), comb(t), f"(tie_pbB_x {q.term})"), t


class Chains:
    """The ties of a closure as theorems of a section. tie(a, b) is a P from comb(a) to comb(b), the term a call of
    the theorem that writes it (written once). `rule_term` gives each rule of the closure its clause name or, for a
    premise, a function of (string, place, reversed) to (P, result)."""
    def __init__(self, sec, cl, rulefns, prefix, pins=None, doc='', base=None, prems=None):
        self.sec, self.cl, self.rulefns, self.prefix, self.pins, self.doc = sec, cl, rulefns, prefix, pins or {}, doc
        self.base, self.prems, self.memo, self.n = base, prems, {}, 0
    def tie(self, a, b, name=None, doc=None):
        """comb(a) ~ comb(b), a call of the theorem that writes it; a tie of the base law is the base's"""
        if a == b: return refl(comb(a))
        if name is None:
            if (a, b) in self.memo: return self.memo[(a, b)]
            if (b, a) in self.memo: return back(self.memo[(b, a)])
            if self.base is not None and self.base.cl.same(a, b): return self.base.tie(a, b)
        steps = [self.edge(u, v, j) if o == 1 else back(self.edge(v, u, j)) for (u, v, j, o) in self.cl.path(a, b)]
        p = trans(*steps)
        assert p.lhs == comb(a) and p.rhs == comb(b)
        if name is None:
            self.n += 1
            name = f"{self.prefix}{self.n}"
        self.sec.thm(name, '', p, doc or f"{self.doc}`{a} ~ {b}`", prems=self.prems)
        q = P(p.lhs, p.rhs, self.sec.call(name))
        self.memo[(a, b)] = q
        return q
    def edge(self, u, v, j):
        kind = j[0]
        if kind == 'rule':
            _, k, i, d = j
            A, B, mode = self.cl.rules[k]
            f = self.rulefns[k]
            if d == 1:
                p, t = f(u, i, False)
            else:
                p, t = f(u, i, True)
            assert ''.join(t) == v and p.lhs == comb(u) and p.rhs == comb(v), (u, v, j)
            return p
        if kind == 'pre':
            _, ab, w, r = j
            return push(ab[0], ab[1], self.tie(w, r))
        if kind == 'suf':
            _, ab, w, r = j
            tu, tv = T(comb(w), ab[0], ab[1]), T(comb(r), ab[0], ab[1])
            return trans(to_tree(tu), cong(self.tie(w, r), refl(ab[0]), refl(ab[1])), norm(tv))
        if kind == 'wrap':
            _, a, b, w, r = j
            tu, tv = T(a, comb(w), b), T(a, comb(r), b)
            return trans(to_tree(tu), cong(refl(a), self.tie(w, r), refl(b)), norm(tv))
        if kind == 'canF':
            _, c, U, V = j
            p = self.tie(U, V)
            return P(comb(U[2:]), comb(V[2:]), f"(tie_pbF_{c} {p.term})")
        if kind == 'canB':
            _, c, U, V = j
            q = trans(norm(T(comb(U[:-2]), c, c)), self.tie(U, V), to_tree(T(comb(V[:-2]), c, c)))
            return P(comb(U[:-2]), comb(V[:-2]), f"(tie_pbB_{c} {q.term})")
        if kind == 'pin':
            _, a, b = j
            return self.pins[(a, b)]
        raise ValueError(j)


def clause_fn(F, A, B):
    def f(s, i, rev): return at_place(F, A, B, s, i, rev)
    return f


# ---------------------------------------------------------------- a search on strings with a word variable
class SRule:
    """a rule on strings: lhs to rhs, in front of every word (its name and the arguments before the word)"""
    def __init__(self, lhs, rhs, F): self.lhs, self.rhs, self.F = list(lhs), list(rhs), F


def search(s, t, rules, limit=400000):
    s, t = tuple(s), tuple(t); prev = {s: None}; dq = deque([s])
    while dq:
        u = dq.popleft()
        if u == t: break
        if len(prev) > limit: return None
        for ri, r in enumerate(rules):
            for rev in (False, True):
                src, dst = (r.rhs, r.lhs) if rev else (r.lhs, r.rhs)
                n = len(src)
                for i in range(len(u) - n + 1):
                    if list(u[i:i + n]) == src and (i + n < len(u) or 'x' in L3):
                        v = u[:i] + tuple(dst) + u[i + n:]
                        if v not in prev: prev[v] = (u, i, ri, rev); dq.append(v)
    if t not in prev: return None
    path = []
    while prev[t] is not None:
        u, i, ri, rev = prev[t]; path.append((i, ri, rev)); t = u
    return path[::-1]


def walk(s, path, rules):
    ps, cur = [refl(comb(s))], list(s)
    for i, ri, rev in path:
        r = rules[ri]
        p, cur = at_place(r.F, r.lhs, r.rhs, cur, i, rev)
        ps.append(p)
    return trans(*ps), cur


def prove_front(p, q, rules, pads=('',) + tuple(c * 2 for c in L3) + tuple(c * 4 for c in L3), limit=400000):
    """comb(p W) ~ comb(q W): a chain, behind doubled letters pulled back in front if it needs them"""
    for pad in pads:
        st, go = list(pad) + list(p) + ['W'], list(pad) + list(q) + ['W']
        path = search(st, go, rules, limit)
        if path is None: continue
        pr, end = walk(st, path, rules)
        assert end == go
        for k in range(len(pad) // 2):
            rest_l, rest_r = st[2 * (k + 1):], go[2 * (k + 1):]
            pr = P(comb(rest_l), comb(rest_r), f"(tie_pbF_{pad[0]} {pr.term})")
        return pr
    raise AssertionError(('no chain', p, q))


def prove_behind(p, q, rules, pads=tuple(c * 2 for c in L3) + tuple(c * 4 for c in L3) + tuple(c * 6 for c in L3), limit=400000):
    """comb(W p) ~ comb(W q): a chain in front of doubled letters pulled back behind"""
    for pad in ('',) + pads:
        st, go = ['W'] + list(p) + list(pad), ['W'] + list(q) + list(pad)
        if not pad and len(st) == 1: continue
        path = search(st, go, rules, limit) if pad else None
        if path is None: continue
        pr, end = walk(st, path, rules)
        assert end == go
        c = pad[0]
        for k in range(len(pad), 0, -2):
            ul, vl = st[:len(st) - len(pad) + k - 2], go[:len(go) - len(pad) + k - 2]
            q2 = trans(norm(T(comb(ul), c, c)), pr, to_tree(T(comb(vl), c, c)))
            pr = P(comb(ul), comb(vl), f"(tie_pbB_{c} {q2.term})")
        return pr
    raise AssertionError(('no chain behind', p, q))



class Prem:
    """a tie of two contexts as a premise: `[a b w] ~ [a' b' w]` in front of every word (side F) or `[w a b] ~ [w a' b']`
    behind it (side B), its loads words of the frame. Either one premise at every word (`forall`, its name), or one
    premise at each word it is used at (`h1`, `h2`, ...), with `at` giving the term of each."""
    def __init__(self, loadsA, loadsB, side, forall=None, at=None):
        self.la, self.lb, self.side, self.forall, self.atfn = loadsA, loadsB, side, forall, at
        self.A = leaves(loadsA[0]) + leaves(loadsA[1]); self.B = leaves(loadsB[0]) + leaves(loadsB[1])
        self.inst, self.prems = {}, {}
    def lhs(self, w): return T(self.la[0], self.la[1], w) if self.side == 'F' else T(w, self.la[0], self.la[1])
    def rhs(self, w): return T(self.lb[0], self.lb[1], w) if self.side == 'F' else T(w, self.lb[0], self.lb[1])
    def forall_type(self): return f"∀ (w : Word), R {Lw(self.lhs('w'))} {Lw(self.rhs('w'))}"
    def at(self, w):
        if self.forall: return P(self.lhs(w), self.rhs(w), f"({self.forall} {Lw(w)})")
        if w not in self.inst:
            k = f"h{len(self.inst) + 1}"
            self.inst[w] = k
            self.prems[k] = f"R {Lw(self.lhs(w))} {Lw(self.rhs(w))}"
        return P(self.lhs(w), self.rhs(w), self.inst[w])
    def fn(self):
        def f(s, i, rev):
            s = list(s); A, B = self.A, self.B; n = len(A)
            src, dst = (B, A) if rev else (A, B)
            assert s[i:i + n] == list(src), (s, i, src)
            t = s[:i] + list(dst) + s[i + n:]
            pre, suf = s[:i], s[i + n:]
            def place(q, X):
                """the premise q (or its reverse) inside the tree around the pair; X picks the side of each load"""
                if self.side == 'F':
                    if i % 2 == 0:
                        assert suf
                        return combT(pre, X(comb(suf)))
                    return T(comb(pre), X(suf[0]), comb(suf[1:]))
                assert i >= 1
                if len(pre) % 2 == 1:
                    return X(comb(pre)) if not suf else T(X(comb(pre)), suf[0], comb(suf[1:]))
                return T(comb(pre[:-1]), X(pre[-1]), comb(suf))
            if self.side == 'F':
                w = comb(suf) if i % 2 == 0 else suf[0]
            else:
                w = comb(pre) if len(pre) % 2 == 1 else pre[-1]
            q = self.at(w)
            if rev: q = back(q)
            Xs = self.rhs if rev else self.lhs
            Xd = self.lhs if rev else self.rhs
            tu, tv = place(q, Xs), place(q, Xd)
            # the premise in its place: pushed past the pairs in front, or in a place of an act
            if self.side == 'F' and i % 2 == 0:
                mid = q
                for j in range(i - 2, -2, -2): mid = push(pre[j], pre[j + 1], mid)
            elif self.side == 'F':
                mid = cong(refl(comb(pre)), q, refl(comb(suf[1:])))
            elif len(pre) % 2 == 1:
                mid = q if not suf else cong(q, refl(suf[0]), refl(comb(suf[1:])))
            else:
                mid = cong(refl(comb(pre[:-1])), q, refl(comb(suf)))
            assert mid.lhs == tu and mid.rhs == tv
            return trans(to_tree(tu), mid, norm(tv)), t
        return f


# ---------------------------------------------------------------- the frames of the ties of two contexts
FRAMES = {'letters': ('x', 'y', 'z'), 'merge': ('xxz', 'yyx', 'zzy'), 'mirror': ('xxy', 'zzx', 'yyz')}
FNAME = {'letters': 'letter', 'merge': 'merge', 'mirror': 'mirror'}   # the frame's name in Jheld_* and cubeheld_*
HUB, MRG, MIR = ['XX', 'YY', 'ZZ'], ['YX', 'XZ', 'ZY'], ['XY', 'YZ', 'ZX']
PAIRS = HUB + MRG + MIR
def kind(p): return 'hub' if p in HUB else 'M' if p in MRG else 'mir'
def ties(): return [(p, q, 'fold' if kind(p) == kind(q) else 'cross') for p, q in itertools.combinations(PAIRS, 2)]
def spell(frame, pair): return ''.join(dict(zip('XYZ', FRAMES[frame]))[c] for c in pair)
# the open cross ties of two contexts: with the tie added, no closure of the law to the count 9 ties
# the two contexts without it, or two loads, or two letters
Q6_CROSS = [(f, s, p, q) for f in ('merge', 'mirror') for s in 'FB' for (p, q) in (('XX', 'YZ'), ('YY', 'ZX'), ('ZZ', 'XY'))]
TW_CROSS = [(f, s, p, q) for f in FRAMES for s in 'FB'
            for (p, q) in (('XX', 'ZY'), ('XX', 'YZ'), ('YY', 'XZ'), ('YY', 'ZX'), ('ZZ', 'YX'), ('ZZ', 'XY'),
                           ('YX', 'XY'), ('XZ', 'ZX'), ('ZY', 'YZ'))]
FOLD = [(f, s, p, q) for f in FRAMES for s in 'FB' for (p, q, k) in ties() if k == 'fold']


def load(frame, c):
    """the load c (X, Y or Z) of the frame, as a word"""
    s = dict(zip('XYZ', FRAMES[frame]))[c]
    return s if len(s) == 1 else T(s[0], s[1], s[2])
def loads(frame, pair): return (load(frame, pair[0]), load(frame, pair[1]))
def side_tree(side, lg, w): return T(lg[0], lg[1], w) if side == 'F' else T(w, lg[0], lg[1])
def where(f, s): return f"at the {f} frame, {'in front of' if s == 'F' else 'behind'} every word"


def prove_tree(lhs, rhs, rules, side):
    """the tie of two trees with a word variable W, through the chain on their strings"""
    a, b = leaves(lhs), leaves(rhs)
    if side == 'F':
        assert a[-1] == 'W' and b[-1] == 'W'
        mid = prove_front(a[:-1], b[:-1], rules)
    else:
        assert a[0] == 'W' and b[0] == 'W'
        mid = prove_behind(a[1:], b[1:], rules)
    return trans(norm(lhs), mid, to_tree(rhs))


# ================================================================ the files
FILES = {}
def header(imports, title, text):
    imp = "\n".join(f"public import {i}" for i in imports)
    return f"module\n\nprelude\n{imp}\n\n/-!\n# {title}\n\n{text}\n-/\n\npublic section\n\nnamespace Tristar3\n"
def section(name, sec, intro='', part=slice(None)):
    return (f"\n{intro}section {name}\n{sec.law.block()}\n\n" + "\n".join(sec.text[part]) + f"\nend {name}\n")


# ---------------------------------------------------------------- J at a frame
JSEC = Sec(LAWS['J'])
HUBPREM = {f"h{a}{b}": f"∀ (w : Word), R {Lw(T(a, a, 'w'))} {Lw(T(b, b, 'w'))}" for (a, b) in (('x', 'y'), ('y', 'z'), ('z', 'x'))}
HUBSEC = {'q6': Sec(LAWS['q6'], HUBPREM), 'tw': Sec(LAWS['tw'], HUBPREM)}
JRULES = [SRule(A, B, n) for (n, A, B) in LAWS['J'].clauses]
JHUB = {}


def mod_J():
    sec = JSEC
    for (a, b) in (('x', 'y'), ('y', 'z'), ('z', 'x')):
        lhs, rhs = T(a, a, 'W'), T(b, b, 'W')
        sec.thm(f"J_hub_{a}{b}", "(W : Word)", prove_tree(lhs, rhs, JRULES, 'F'),
                f"J: the hub `{a}{a}.W ~ {b}{b}.W` in front of every word", lhs, rhs)
        JHUB[(a, b)] = f"J_hub_{a}{b}"
    hr = JRULES + [SRule(a + a, b + b, sec.fn(n)) for (a, b), n in JHUB.items()]
    # either law with the hub holds the other's clauses
    for (law, other, nm) in (('q6', twin_front(), 'hub_TF'), ('tw', q6_front(), 'thub_F')):
        hs = HUBSEC[law]
        rules = [SRule(A, B, n) for (n, A, B) in LAWS[law].clauses] + [SRule(k[1] * 2, k[2] * 2, k) for k in HUBPREM]
        for (n, A, B) in other:
            lhs, rhs = combT(list(A), 'W'), combT(list(B), 'W')
            hs.thm(f"{nm}_{n.split('_')[-1]}", "(W : Word)", prove_tree(lhs, rhs, rules, 'F'),
                   f"{'the cube law' if law == 'q6' else 'the twin'} with the hub: "
                   f"{'the twin clause' if law == 'q6' else 'the cube clause'} `{A}.W ~ {B}.W`", lhs, rhs)
    for (f, s, p, q) in FOLD:
        lhs, rhs = side_tree(s, loads(f, p), 'W'), side_tree(s, loads(f, q), 'W')
        sec.thm(f"Jheld_{FNAME[f]}_{s}_{p}_{q}", "(W : Word)", prove_tree(lhs, rhs, hr, s),
                f"J holds the fold tie `{p} ~ {q}` {where(f, s)}", lhs, rhs)
    # the cross ties of the cube law: J with the tie, read at the words it is used at, ties two letters
    cl0 = [(A, B, 'any') for (n, A, B) in LAWS['J'].clauses]
    fns0 = [clause_fn(n, A, B) for (n, A, B) in LAWS['J'].clauses]
    jbase = Chains(sec, Closure(7, cl0, len(cl0)).close(), fns0, 'J_', doc="J: ")
    for (f, s, p, q) in Q6_CROSS:
        pm = Prem(loads(f, p), loads(f, q), s)
        cl = jbase.cl.extend([(''.join(pm.A), ''.join(pm.B), 'front' if s == 'F' else 'behind')], targets=[('x', 'y')])
        assert cl.same('x', 'y')
        name = f"Jcross_{f}_{s}_{p}_{q}"
        ch = Chains(sec, cl, fns0 + [pm.fn()], f"{name}_", base=jbase,
                    doc=f"J with the cross tie `{p} ~ {q}` {where(f, s)}: ")
        ch.prems = pm.prems
        top = ch.tie('x', 'y', name=name, doc=f"J with the cross tie `{p} ~ {q}` {where(f, s)}, at the words it "
                     f"is used at: two letters tie")
        JCROSS[(f, s, p, q)] = (name, dict(pm.inst))
JCROSS = {}


# ---------------------------------------------------------------- the kernel's theorems, each with the rules it includes
KERNEL = os.path.join(HERE, '..', 'ternary')
KUSED = {}
for _f in sorted(os.listdir(KERNEL)):
    if _f.endswith('.lean'):
        for _m in re.finditer(r"^include ([^\n]*) in\n(?:/--(?:.|\n)*?-/\n)?theorem ([\w']+)",
                              open(os.path.join(KERNEL, _f), encoding='utf-8').read(), re.M):
            KUSED[_m.group(2)] = _m.group(1).split()
def kfn(name): return ' '.join([name] + KUSED[name])


# ---------------------------------------------------------------- J at the frame of the cubes of a law
def j_at(sec, name, image, args=''):
    """the theorem `name` of J, read at the frame (xxx, yyy, zzz) of the law of `sec`: each rule of J it includes,
    given by `image`, a theorem of that law there"""
    used = JSEC.used[name]
    a = ' '.join(image[u] for u in used)
    fr = ' '.join(f"({c} := {Lw(CUBE3[c])})" for c in L3)
    return f"({name} {fr} {a}{' ' + args if args else ''})"


def cube_image(clauses):
    """J's rules at the frame of the cubes: the nesting and the pull-back as the kernel writes them at that frame
    (`colour_N*`, `pbF3_*`, `pbB3_*`), the clauses by `clauses`"""
    img = {'tie_refl': 'tie_refl', 'tie_meet': 'tie_meet', 'tie_cong': 'tie_cong'}
    for c in L3:
        img[f"tie_N12_{c}"] = f"({kfn(f'colour_N12_{c}')})"
        img[f"tie_N23_{c}"] = f"({kfn(f'colour_N23_{c}')})"
        img[f"tie_pbF_{c}"] = f"({kfn(f'pbF3_{c}')})"
        img[f"tie_pbB_{c}"] = f"({kfn(f'pbB3_{c}')})"
    img.update(clauses)
    return img


# ---------------------------------------------------------------- C1, and J read at the cubes of each law
CUBESEC = {}


def cube_clauses(sec, law):
    """each side's clauses at the frame of the cubes, in front of every word, as theorems of `law`: from the turn of a
    cube across a cube, `ccc.aaa ~ aaa.bbb` and `ccc.aaa ~ bbb.ccc` (b the third letter), three clause steps each"""
    rules = [SRule(A, B, n) for (n, A, B) in LAWS[law].clauses]
    k1, k2 = [], []
    for (a, c, b) in CL:
        for (kk, lst, rhs) in (('1', k1, a * 3 + b * 3), ('2', k2, b * 3 + c * 3)):
            lhs_s = c * 3 + a * 3
            if law == 'q6' and kk == '1': continue
            st, go = list(lhs_s) + ['W'], list(rhs) + ['W']
            pr, end = walk(st, search(st, go, rules), rules)
            nm = sec.thm(f"cube{kk}_{law}_{c}{a}", "(W : Word)", pr,
                         f"{'the cube law' if law == 'q6' else 'the twin'}: the cube `{c}{c}{c}` carried across the cube "
                         f"`{a}{a}{a}`, `{lhs_s}.W ~ {rhs}.W`", comb(st), comb(go))
            lst.append(SRule(lhs_s, rhs, sec.fn(nm)))
    out = {}
    sides = [('F', 'tie_F', k1)] if law != 'q6' else []
    sides.append(('TF', 'tie_TF', k2))
    for (kind, pre, ks) in sides:
        for (n, A, B) in (q6_front() if kind == 'F' else twin_front()):
            C3 = lambda s: [CUBE3[ch] for ch in s]
            lhs, rhs = combT(C3(A), 'W'), combT(C3(B), 'W')
            st, go = [ch for ch in A for _ in range(3)] + ['W'], [ch for ch in B for _ in range(3)] + ['W']
            pr, end = walk(st, search(st, go, ks), ks)
            p = trans(norm(lhs), pr, to_tree(rhs))
            nm = sec.thm(f"cube{kind}_{law}_{n.split('_')[-1]}", "(W : Word)", p,
                         f"{'the cube law' if law == 'q6' else 'the twin'}, at the frame of its cubes: "
                         f"{'the cube clause' if kind == 'F' else 'the twin clause'} `{A}.W ~ {B}.W` with every letter "
                         f"its cube", lhs, rhs)
            out[n] = f"({sec.fn(nm)})"
    if law == 'q6':
        for (n, A, B) in q6_front():
            b, a = A[0], A[1]
            out[n] = f"({kfn(f'colour_F_{b}{a}')})"
    return out


def mod_cubes():
    # C1 at the cube law: a closure to count 9 with xxx ~ yyy pinned, read back to the letters
    q6 = Sec(LAWS['q6'], {'h_cubes': f"R {Lw(CUBE3['x'])} {Lw(CUBE3['y'])}"})
    rules = [(A, B, 'any') for (n, A, B) in LAWS['q6'].clauses]
    fns = [clause_fn(n, A, B) for (n, A, B) in LAWS['q6'].clauses]
    cl = Closure(9, rules, len(rules), pins=[('xxx', 'yyy')]).close([('x', 'y')])
    ch = Chains(q6, cl, fns, 'c1_', pins={('xxx', 'yyy'): P(comb('xxx'), comb('yyy'), 'h_cubes')},
                doc="the cube law with `xxx ~ yyy`: ")
    ch.tie('x', 'y', name='q6_c1', doc="C1, a derived rule of the cube law: two cubes tied, `xxx ~ yyy`, tie the "
           "two letters (a closure to count 9 with the tie of the cubes as its one premise)")
    c1 = q6.fn('q6_c1') if not q6.pused['q6_c1'] else None
    c1call = lambda prf: f"(q6_c1 {' '.join(q6.used['q6_c1'])} {prf})"
    # J's rules at the cubes of each law, and the fold ties J holds, read there
    for law in ('q6', 'tw'):
        sec = q6 if law == 'q6' else Sec(LAWS['tw'])
        CUBESEC[law] = sec
        img = cube_image(cube_clauses(sec, law))
        for (f, s, p, q) in FOLD:
            jn = f"Jheld_{FNAME[f]}_{s}_{p}_{q}"
            lhs = subst(side_tree(s, loads(f, p), 'W'), CUBE3); rhs = subst(side_tree(s, loads(f, q), 'W'), CUBE3)
            sec.thm(f"cubeheld_{law}_{FNAME[f]}_{s}_{p}_{q}", "(W : Word)", P(lhs, rhs, j_at(sec, jn, img, 'W')),
                    f"{'the cube law' if law == 'q6' else 'the twin'}: the cube image of the fold tie `{p} ~ {q}` "
                    f"{where(f, s)}, a tie of the law (`{jn}` read at the frame of the cubes)", lhs, rhs)
    # the cube law's 12 cross ties: the tie read at the frame of the cubes
    imgq = cube_image({n: f"({kfn(f'colour_F_{A[0]}{A[1]}')})" for (n, A, B) in q6_front()})
    imgq.update({n: f"({q6.fn('cubeTF_q6_' + n.split('_')[-1])})" for (n, A, B) in twin_front()})
    for (f, s, p, q) in Q6_CROSS:
        jn, inst = JCROSS[(f, s, p, q)]
        lp, lq = loads(f, p), loads(f, q)
        # read at the cube frame: the premise in front of (behind) every word at that frame
        cl_, cr_ = subst(side_tree(s, lp, 'w'), CUBE3), subst(side_tree(s, lq, 'w'), CUBE3)
        prem = {'hypc': f"∀ (w : Word), R {Lw(cl_)} {Lw(cr_)}"}
        hs = ' '.join(f"(hypc {Lw(subst(w, CUBE3))})" for w, k in sorted(inst.items(), key=lambda e: int(e[1][1:])))
        term = c1call(j_at(q6, jn, imgq, hs))
        q6.thm(f"q6_cubeframe_{f}_{s}_{p}_{q}", '', P(comb('x'), comb('y'), term),
               f"the cube law with the cross tie `{p} ~ {q}` {where(f, s)}, read at the frame of the cubes: two letters "
               f"tie (`{jn}` read at that frame, then C1)", 'x', 'y', prems=prem)


# ---------------------------------------------------------------- the twin: its cross ties, and the cycle
TWSEC = {}
TWBASE = {}


def twin_base(sec, N=9):
    """the twin's own ties to the count N, each a theorem written once (`tw<N>_<n>`), shared by every theorem of the
    twin that reads that closure"""
    if N not in TWBASE:
        rules = [(A, B, 'any') for (n, A, B) in LAWS['tw'].clauses]
        fns = [clause_fn(n, A, B) for (n, A, B) in LAWS['tw'].clauses]
        cl = Closure(N, rules, len(rules)).close()
        TWBASE[N] = Chains(sec, cl, fns, f'tw{N}_', doc="the twin: ")
        TWBASE['rules'], TWBASE['fns'] = rules, fns
    return TWBASE[N]


SQUARES = [('x', 'y'), ('x', 'z'), ('y', 'z')]


def mod_twin():
    sec = Sec(LAWS['tw'])
    TWSEC['tw'] = sec
    for a in L3:   # the twin's own ties that NativeCycle reads: written with the others, before the cross ties
        for (b, c) in SQUARES:
            twin_base(sec, 9).tie(b * 6 + a * 3, c * 6 + a * 3)
    sec.cut = None
    for (f, s, p, q) in TW_CROSS:
        if f == 'mirror' and sec.cut is None: sec.cut = len(sec.text)
        pm = Prem(loads(f, p), loads(f, q), s, forall='hyp')
        name = f"twin_{f}_{s}_{p}_{q}"
        for N in (5, 7, 9):
            base = twin_base(sec, N)
            cl = base.cl.extend([(''.join(pm.A), ''.join(pm.B), 'front' if s == 'F' else 'behind')], targets=[('xxx', 'yyy')])
            if cl.same('xxx', 'yyy'): break
        assert cl.same('xxx', 'yyy') and not cl.same('x', 'y')
        ch = Chains(sec, cl, TWBASE['fns'] + [pm.fn()], f"{name}_", base=base,
                    prems={'hyp': pm.forall_type()}, doc=f"the twin with the cross tie `{p} ~ {q}` {where(f, s)}: ")
        ch.tie('xxx', 'yyy', name=name, doc=f"the twin with the cross tie `{p} ~ {q}` {where(f, s)}: two cubes tie")


def mod_cycle():
    tw = TWSEC['tw']
    base = twin_base(tw, 9)
    hubprem = {f"hub_{b}{c}_{a}": f"R {Lw(T(b, b, a))} {Lw(T(c, c, a))}" for a in L3 for (b, c) in SQUARES}
    sec = Sec(LAWS['tw'], hubprem)
    TWSEC['twc'] = sec
    pins = {}
    for a in L3:
        for (b, c) in SQUARES:
            u, v = T(b, b, a), T(c, c, a)
            tu, tv = subst(u, CUBE3), subst(v, CUBE3)
            six = base.tie(b * 6 + a * 3, c * 6 + a * 3)
            r = trans(norm(tu), six, to_tree(tv))
            sec.thm(f"twin_cycle_hub_{b}{c}_{a}", '', P(u, v, f"(pb {r.term})"),
                    f"the twin with the pull-back along the cube map at one pair, a premise (`pb`): the hub "
                    f"`{b}{b}.{a} ~ {c}{c}.{a}`, the twin's own `{b}^6.{a * 3} ~ {c}^6.{a * 3}` read back", u, v,
                    prems={'pb': f"R {Lw(tu)} {Lw(tv)} → R {Lw(u)} {Lw(v)}"})
            pins[(b + b + a, c + c + a)] = P(u, v, f"hub_{b}{c}_{a}")
    goals = [((spell(f, p) + w, spell(f, q) + w) if s == 'F' else (w + spell(f, p), w + spell(f, q)))
             for (f, s, p, q) in FOLD for w in L3]
    cb = twin_base(tw, 7)
    cl = cb.cl.extend([], pins=list(pins), targets=goals)
    ch = Chains(sec, cl, TWBASE['fns'], 'cyc_', pins=pins, base=cb, prems=hubprem,
                doc="the twin with the squares tied at the letters (premises): ")
    sec.cut = None
    for (f, s, p, q) in FOLD:
        if f == 'mirror' and sec.cut is None: sec.cut = len(sec.text)
        P_, Q_ = spell(f, p), spell(f, q)
        for w in L3:
            a, b = (P_ + w, Q_ + w) if s == 'F' else (w + P_, w + Q_)
            assert cl.same(a, b) and not cb.cl.same(a, b)
            ch.tie(a, b, name=f"twin_cycle_{f}_{s}_{p}_{q}_{w}",
                   doc=f"the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie "
                   f"`{p} ~ {q}` {where(f, s)}, at the letter `{w}`")


# ================================================================ main
FORMLINE = "Under `prelude`: no inductive type declared, no recursor named, no `Eq`, `Or`, `And`, `Exists`, no axiom."
DOC_J = """The law J at the frame `(x, y, z)`: the nesting at the three letters, the cube clauses `b.aaa ~ aaa.c` and the
twin's clauses `a.bbb ~ ccc.a`, each in front of every word, and the pull-back along a doubled letter in front and
behind. No rule of J is added to the kernel's law: J is a law of its own, carried. Each of its rules at the frame of the
cubes `(xxx, yyy, zzz)` is a theorem of each law there (`NativeCubes`), so each theorem of J holds at that frame by one
application, with no map on words and no closure over the words.

J is either law with the hub. J ties the hub (`J_hub_*`); each law with the hub, in front of every word, holds the other
side's clauses (`hub_TF_*` at the cube law, `thub_F_*` at the twin), so it holds every rule of J.

| theorem | what |
|---|---|
| `J_hub_xy`, `J_hub_yz`, `J_hub_zx` | the hub, `aa.W ~ bb.W` in front of every word |
| `hub_TF_<a><bbb>`, `thub_F_<b><aaa>` | the cube law with the hub holds the twin's clauses; the twin with the hub holds the cube clauses |
| `Jheld_<frame>_<F or B>_<PQ>_<RS>` | J holds each fold tie of two contexts, `[P Q W] ~ [R S W]` in front of every word (F) or `[W P Q] ~ [W R S]` behind it (B), at the frame of the letters (`letter`), of the merge (`merge`, the loads `xxz`, `yyx`, `zzy`) and of the mirror merge (`mirror`, `xxy`, `zzx`, `yyz`): 54 |
| `Jcross_<frame>_<F or B>_<PQ>_<RS>` | the cube law's 12 open cross ties: J with the tie at the words its chain uses (each such word a premise, `h1`, ...) ties two letters |
| `J_<n>`, `Jcross_..._<n>` | the ties the chains cite, each written once: J's own (`J_<n>`), and those that need the premises |

A chain here is found by a search on strings with the word variable `W`, or by a closure of J to the count 7 with the
tie added, outside Lean; each step is one rule at one place."""
DOC_CUBES = """The frame of the cubes `(xxx, yyy, zzz)` of each law, and C1. Each rule of J (`NativeJ`) at that frame is a theorem
of the cube law and of the twin: the nesting is `colour_N12_*`, `colour_N23_*` and the pull-back `pbF3_*`, `pbB3_*` of
the kernel (`ternary/Q6Colour`, `ternary/Q6Cubes`, whose chains name only the nesting and the pull-back, so they are
read at the twin too), the cube clauses at the cube law are `colour_F_*`. The other
clauses at the cubes are written here: each turns a cube across a cube (`cube1_*`, `cube2_*`, three clause steps), and
three such turns make a clause at the cubes (`cubeF_tw_*`, `cubeTF_q6_*`, `cubeTF_tw_*`). A theorem of J then holds at
the cubes by one application, its frame given as `(x := xxx)`, `(y := yyy)`, `(z := zzz)` and each of its rules as one
of these theorems.

| theorem | what |
|---|---|
| `q6_c1` | C1, a derived rule of the cube law: from `xxx ~ yyy`, `x ~ y` (a closure to the count 9 with the tie of the cubes as its premise; its steps `c1_<n>`) |
| `cube1_tw_<c><a>`, `cube2_q6_<c><a>`, `cube2_tw_<c><a>` | the cube `ccc` across the cube `aaa`: `ccc.aaa ~ aaa.bbb` and `ccc.aaa ~ bbb.ccc`, `b` the third letter, in front of every word |
| `cubeTF_q6_<a><bbb>`, `cubeF_tw_<b><aaa>`, `cubeTF_tw_<a><bbb>` | the clauses with every letter its cube, `A.B.B.B.W ~ C.C.C.A.W` and `B.A.A.A.W ~ A.A.A.C.W` with `A = aaa` |
| `cubeheld_q6_<frame>_<F or B>_<PQ>_<RS>`, `cubeheld_tw_...` | each law, with no premise and nothing added, holds the cube image of each fold tie of two contexts, in front of every word and behind it: `Jheld_...` read at the frame of the cubes (54 each) |
| `q6_cubeframe_<frame>_<F or B>_<PQ>_<RS>` | the cube law with a cross tie read at the frame of the cubes, in front of every word there (or behind), ties two letters: `Jcross_...` read at that frame, then C1 (12) |

The premise of `q6_cubeframe_*` is the tie at the frame of the cubes. The tie at the letters' frame, pushed to the cubes,
is that premise: the push-forward of a premise along `a -> aaa` is no rule of the law, so it is the premise here, written
out. Whether the tie at the letters' frame alone gives it is not decided here."""
DOC_TWIN = """The twin's 54 open cross ties of two contexts, at the frame of the letters, of the merge and of the mirror merge, in
front of every word and behind it: the twin with the tie ties the cubes `xxx ~ yyy` (`twin_<frame>_<F or B>_<PQ>_<RS>`,
the tie `[P Q w] ~ [R S w]` or `[w P Q] ~ [w R S]` a premise at every word). Among them the 37 that the law of M
reads apart. With C1 each would tie two letters; C1 is a theorem of the cube law (`q6_c1`) and is not proved at the twin.

Each chain is a closure of the twin with the tie added, to the count 5, 7 or 9, the first that ties the cubes, found
outside Lean, with no relabelling of the letters as a step: the tie alone, at every word, is the one premise. The twin's own ties come first, each written once and cited by every theorem (`tw<N>_<n>`,
at the count `N`); the ties that need a premise are the theorem's own (`twin_..._<n>`)."""
DOC_TWINM = """The twin's open cross ties of two contexts at the frame of the mirror merge (the loads `xxy`, `zzx`, `yyz`), in front
of every word and behind it, as in `NativeTwin`: the twin with the tie ties the cubes `xxx ~ yyy`
(`twin_mirror_<F or B>_<PQ>_<RS>`). A file of its own so that no file has more than 10,000 lines; the twin's own ties
that its chains cite are those of `NativeTwin` (`tw<N>_<n>`)."""
DOC_CYCLEM = """The twin's fold ties of two contexts at the frame of the mirror merge (the loads `xxy`, `zzx`, `yyz`), as in
`NativeCycle`: with the squares tied at the letters, the hubs `hub_<b><c>_<a>` as premises, the twin ties each at
each letter (`twin_cycle_mirror_<F or B>_<PQ>_<RS>_<a>`). A file of its own so that no file has more than 10,000 lines;
the ties its chains cite are those of `NativeCycle` (`cyc_<n>`) and its own."""
DOC_CYCLE = """The twin's 54 fold ties of two contexts, with the squares tied at the letters. The twin ties
`b^6.aaa ~ c^6.aaa` at each two letters `b`, `c` and each letter `a` (a closure of the twin to the count 9, `tw9_<n>` of
`NativeTwin`). Read back along the cube map it would be the hub `bb.a ~ cc.a`; the pull-back along `a -> aaa` is no rule
of the law, so each hub here is a premise: `twin_cycle_hub_<b><c>_<a>` takes the pull-back at its one pair as its
premise (`pb`), and the other theorems take the hubs (`hub_<b><c>_<a>`). With the hubs at the three pairs, the twin
ties each fold tie at each letter, in front and behind (the chains cite those at `xy` and `xz` alone, six; the hub at
`yz` is their meet): `twin_cycle_<frame>_<F or B>_<PQ>_<RS>_<a>`; the 38 open fold ties that the law of
M reads apart are among them; three of the ties at each letter are a hub or a meet of two. With the three hubs of
one pair alone, the closure below reaches 6 of the 162, three of them those hubs; the models of the twin in S4 with
`xx ~ yy` hold exactly those 6 (computed). That J
ties words that neither law ties is read in their models, not here; the theorems here say what
the hubs give, and decide nothing at the letters without them. At the frames of the merge and the mirror merge a tie
is stated at the right comb of its string, as `x x (z x (x z x))`, which the nesting ties to the act of the loads.

The chains are a closure of the twin to the count 7 with the nine hubs pinned, the twin's own ties first; each tie they
cite is written once (`cyc_<n>`)."""


def main():
    mod_J(); mod_cubes(); mod_twin(); mod_cycle()
    FILES['NativeJ.lean'] = (header(['Q6'], "J: the law with both sides' clauses, at a frame", DOC_J + "\n\n" + FORMLINE)
                             + section('J', JSEC) + section('q6hub', HUBSEC['q6'], "/-! ## The cube law with the hub -/\n\n")
                             + section('twhub', HUBSEC['tw'], "/-! ## The twin with the hub -/\n\n") + "\nend Tristar3\n")
    FILES['NativeCubes.lean'] = (header(['NativeJ', 'Q6Colour', 'Q6Cubes'], "C1, and J at the frame of the cubes of each law",
                                        DOC_CUBES + "\n\n" + FORMLINE)
                                 + section('q6', CUBESEC['q6'], "/-! ## The cube law -/\n\n")
                                 + section('tw', CUBESEC['tw'], "/-! ## The twin -/\n\n")
                                 + "\nend Tristar3\n")
    tw, twc = TWSEC['tw'], TWSEC['twc']
    FILES['NativeTwin.lean'] = (header(['Q6'], "The twin with a cross tie of two contexts: two cubes tie", DOC_TWIN + "\n\n" + FORMLINE)
                                + section('tw', tw, '', slice(None, tw.cut)) + "\nend Tristar3\n")
    FILES['NativeTwinMirror.lean'] = (header(['NativeTwin'], "The twin with a cross tie of two contexts at the mirror merge",
                                             DOC_TWINM + "\n\n" + FORMLINE)
                                      + section('tw', tw, '', slice(tw.cut, None)) + "\nend Tristar3\n")
    FILES['NativeCycle.lean'] = (header(['NativeTwin'], "The twin's fold ties with the squares tied at the letters", DOC_CYCLE + "\n\n" + FORMLINE)
                                 + section('twc', twc, '', slice(None, twc.cut)) + "\nend Tristar3\n")
    FILES['NativeCycleMirror.lean'] = (header(['NativeCycle'], "The twin's fold ties at the mirror merge, with the squares tied",
                                              DOC_CYCLEM + "\n\n" + FORMLINE)
                                       + section('twc', twc, '', slice(twc.cut, None)) + "\nend Tristar3\n")
    mods = ['NativeJ', 'NativeCubes', 'NativeTwin', 'NativeTwinMirror', 'NativeCycle', 'NativeCycleMirror']
    assert len(NAMES) == len(set(NAMES))
    # each file names only the theorems it states or its imports state, and keeps to Palomar's 10,000 lines
    own = {m: set(re.findall(r'^theorem (\S+)', FILES[m + '.lean'], re.M)) for m in mods}
    names = set(NAMES)
    for m in mods:
        text = FILES[m + '.lean']
        seen, todo = set(), [m]
        while todo:
            k = todo.pop()
            if k in seen or k not in own: continue
            seen.add(k); todo += re.findall(r'^public import (\S+)', FILES[k + '.lean'], re.M)
        reach = set().union(*(own[k] for k in seen))
        cited = set(re.findall(r'[\w.]+', re.sub(r'/-.*?-/', '', text, flags=re.S))) & names
        assert cited <= reach, (m, sorted(cited - reach)[:5])
        assert text.count('\n') <= 10_000, (m, text.count('\n'))
    FILES['AxiomsPairs.lean'] = ("module\n\n" + "".join(f"import all {m}\n" for m in mods) + "open Tristar3\n"
                                 + "".join(f"#print axioms {n}\n" for n in NAMES))
    bad = 0
    for f, text in FILES.items():
        path = os.path.join(HERE, f)
        text = OV['over_var'](text)
        if '--check' in sys.argv:
            if not os.path.exists(path) or open(path, encoding='utf-8').read() != text: print('DIFFERS', f); bad = 1
        else:
            open(path, 'w', encoding='utf-8').write(text)
    print(f"{len(NAMES)} theorems in {len(FILES) - 1} files" + ('' if not bad else ' (check failed)'))
    sys.exit(bad)


if __name__ == '__main__': main()
