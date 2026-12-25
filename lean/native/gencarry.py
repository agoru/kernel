#!/usr/bin/env python3
"""Writes the carried law of `native/` that is not `gen.py`'s: the bonds of the shell of four in the cube law
(`NativeCubeShell.lean`), and the axioms of its theorems (`AxiomsCarry.lean`). `gen_floor.py` reads this file as source
for its words, its rules of the law at the Q6 side, its bounded closure and its writer.

Every file is `module` and `prelude` and imports the kernel's prelude alone (the word), or a file written here. Each
section writes its own block of rules, each a Horn clause of the relation `R` (ties in, one tie out), and every theorem
names by `include` the rules its chain applies. A statement that is a rule of the law is written from the law's own
text, as the kernel's emitter writes it (`emit.law`).

A proof is a flat chain on strings of letters (and one word variable at an end): each step is one tie at one place,
written on the right combs of the two strings with the nesting at letters alone (no nesting at a written word
is needed: no nesting here is at a word variable). A chain is found by a bounded closure on strings
(the ties of the rules and the pull-backs along a doubled letter, to a fixed length) or by a search on strings; the
closure and the search are no step of a proof, and Lean checks each term.

    python3 -I gencarry.py           write the files
    python3 -I gencarry.py --check   compare the files with what would be written
"""
import os
import re
import sys
import types
from collections import deque
from itertools import product

HERE = os.path.dirname(os.path.abspath(__file__))
_OV = os.path.join(HERE, 'oversort.py'); OV = {}
exec(compile(open(_OV, encoding='utf-8').read(), _OV, 'exec'), OV)
# the kernel's emitter, the law's own text, read as source by its path: no folder of the tree is put on `sys.path`, so
# no module planted beside `emit.py` and no bytecode cache of it is loaded in its place (as `emit.py` reads `tpp.py`)
_EMIT = os.path.join(os.path.dirname(HERE), 'emit.py')
emit = types.ModuleType('emit')
emit.__file__ = _EMIT
sys.modules['emit'] = emit
exec(compile(open(_EMIT, encoding='utf-8').read(), _EMIT, 'exec'), emit.__dict__)

LAWQ6 = {n: h for n, h, _ in emit.law('pull')}
# ---------------------------------------------------------------- words
def T(a, b, c): return ('t', a, b, c)
def leaf(t): return isinstance(t, str)
def L(t): return t if leaf(t) else f"(Word.tri {L(t[1])} {L(t[2])} {L(t[3])})"
def S(t): return [t] if leaf(t) else S(t[1]) + S(t[2]) + S(t[3])


def rc(s):
    """the right comb of a string of odd length"""
    s = list(s)
    return s[0] if len(s) == 1 else T(s[0], s[1], rc(s[2:]))


def lc(s):
    """the left comb of a string of odd length"""
    s = list(s)
    return s[0] if len(s) == 1 else T(lc(s[:-2]), s[-2], s[-1])


# ---------------------------------------------------------------- ties with their terms
class P:
    """a tie of two words with its Lean term"""
    def __init__(self, lhs, rhs, term, refl=False):
        self.lhs, self.rhs, self.term, self.refl = lhs, rhs, term, refl


class Ctx:
    """The relation's own steps and the nesting of a section. `centres`: the letters at which the section has the
    nesting as a rule (`tie_N12_c`, `tie_N23_c`); `every`: the section has it at every word (`tie_N12`, `tie_N23`)."""
    def __init__(self, centres=(), every12=None, every23=None, refl='tie_refl', meet='tie_meet'):
        self.centres, self.every12, self.every23 = set(centres), every12, every23
        self.R, self.M = refl, meet

    def refl(self, t): return P(t, t, f"({self.R} {L(t)})", True)

    def back(self, p): return p if p.refl else P(p.rhs, p.lhs, f"(tie_back {self.R} {self.M} {p.term})")

    def trans(self, *ps):
        for a, b in zip(ps, ps[1:]):
            assert a.rhs == b.lhs, (L(a.rhs), L(b.lhs))
        qs = [p for p in ps if not p.refl]
        if not qs:
            return self.refl(ps[0].lhs)

        def tree(qs):
            if len(qs) == 1:
                return qs[0].term
            k = len(qs) // 2
            return f"(tie_trans {self.R} {self.M} {tree(qs[:k])}\n    {tree(qs[k:])})"
        return P(ps[0].lhs, ps[-1].rhs, tree(qs))

    def cong(self, pa, pb, pc):
        lhs, rhs = T(pa.lhs, pb.lhs, pc.lhs), T(pa.rhs, pb.rhs, pc.rhs)
        if pa.refl and pb.refl and pc.refl:
            return self.refl(lhs)
        return P(lhs, rhs, f"(tie_cong {pa.term} {pb.term} {pc.term})")

    def push(self, a, b, p): return self.cong(self.refl(a), self.refl(b), p)

    def n12(self, a, b, c, d, e):
        """[[a b c] d e] ~ [a [b c d] e]"""
        if leaf(c) and c in self.centres:
            t = f"(tie_N12_{c} {L(a)} {L(b)} {L(d)} {L(e)})"
        else:
            assert self.every12, ('no nesting at the word', L(c))
            t = f"({self.every12} {L(a)} {L(b)} {L(c)} {L(d)} {L(e)})"
        return P(T(T(a, b, c), d, e), T(a, T(b, c, d), e), t)

    def n23(self, a, b, c, d, e):
        """[a [b c d] e] ~ [a b [c d e]]"""
        if leaf(c) and c in self.centres:
            t = f"(tie_N23_{c} {L(a)} {L(b)} {L(d)} {L(e)})"
        else:
            assert self.every23, ('no nesting at the word', L(c))
            t = f"({self.every23} {L(a)} {L(b)} {L(c)} {L(d)} {L(e)})"
        return P(T(a, T(b, c, d), e), T(a, b, T(c, d, e)), t)

    def lift(self, a, b, c, d, e):
        """[[a b c] d e] ~ [a b [c d e]]"""
        return self.trans(self.n12(a, b, c, d, e), self.n23(a, b, c, d, e))

    # ------------------------------------------------ regrouping, at the letters the section nests at
    def peel(self, A, p, Q):
        """[A p Q] tied to the right comb of its string: A a left comb, p a leaf, Q a right comb"""
        if leaf(A):
            return self.refl(T(A, p, Q))
        a2, p2, c2 = A[1], A[2], A[3]
        return self.trans(self.lift(a2, p2, c2, p, Q), self.peel(a2, p2, T(c2, p, Q)))

    def lc_rc(self, s):
        """the left comb of s tied to its right comb"""
        s = list(s)
        return self.refl(s[0]) if len(s) == 1 else self.peel(lc(s[:-2]), s[-2], s[-1])

    def merge(self, A, B, C):
        """[A B C] tied to the right comb of its string: A, B, C right combs"""
        if not leaf(B):
            b0, b1, b2 = B[1], B[2], B[3]
            p1 = self.n23(A, b0, b1, b2, C)
            inner = self.merge(b1, b2, C)
            p2 = self.push(A, b0, inner)
            return self.trans(p1, p2, self.merge(A, b0, inner.rhs))
        if leaf(A):
            return self.refl(T(A, B, C))
        sa = S(A)
        p1 = self.cong(self.back(self.lc_rc(sa)), self.refl(B), self.refl(C))
        return self.trans(p1, self.peel(lc(sa), B, C))

    def to_rc(self, t):
        """t tied to the right comb of its string"""
        if leaf(t):
            return self.refl(t)
        pa, pb, pc = self.to_rc(t[1]), self.to_rc(t[2]), self.to_rc(t[3])
        p1 = self.cong(pa, pb, pc)
        p = self.trans(p1, self.merge(pa.rhs, pb.rhs, pc.rhs))
        assert p.rhs == rc(S(t))
        return p

    def via(self, p):
        """a tie of two words read on the right combs of their strings"""
        return self.trans(self.back(self.to_rc(p.lhs)), p, self.to_rc(p.rhs))

    def place(self, X, i, p):
        """one step on the right comb of the string X: the tie p, whose left string stands at place i"""
        s, t = S(p.lhs), S(p.rhs)
        X = list(X)
        k = len(s)
        assert X[i:i + k] == s and k % 2 == 1 and len(t) % 2 == 1, (X, i, s)
        Y, q = X[:i] + t + X[i + k:], X[i + k:]
        if i % 2 == 0:
            w = self.via(self.cong(p, self.refl(q[0]), self.refl(rc(q[1:])))) if q else self.via(p)
            j = i - 2
        else:
            w = self.via(self.cong(self.refl(X[i - 1]), p, self.refl(rc(q))))
            j = i - 3
        for jj in range(j, -1, -2):
            w = self.push(X[jj], X[jj + 1], w)
        assert w.lhs == rc(X) and w.rhs == rc(Y), (X, Y)
        return w, Y


# ---------------------------------------------------------------- the bounded closure on strings of letters
class Closure:
    """The ties of closed strings of odd length at most N: generated by closed ties placed anywhere, front rules
    (a block followed by at least one letter) and the pull-backs along a doubled letter in front (`cf`) and behind
    (`cb`). Each union is an edge of a spanning forest, so each tie found has a chain."""
    def __init__(self, letters, N, closed, front, cf, cb):
        self.letters, self.N, self.cf, self.cb = letters, N, cf, cb
        self.front = [(tuple(s), tuple(t)) for s, t in front]
        self.facts = [(tuple(s), tuple(t), ('base', k)) for k, (s, t) in enumerate(closed)]
        self.parent, self.adj = {}, {}
        for n in range(1, N + 1, 2):
            for s in product(letters, repeat=n):
                self.parent[s] = s
                self.adj[s] = []
        for s, t in self.front:
            k = len(s)
            for m in range(k + 1, N + 1, 2):
                for i in range(m - k):
                    for pre in product(letters, repeat=i):
                        for suf in product(letters, repeat=m - k - i):
                            self.union(pre + s + suf, pre + t + suf, ('front', (s, t), i))
        todo = list(range(len(self.facts)))
        while True:
            for fid in todo:
                self.propagate(fid)
            todo = self.cancel()
            if not todo:
                break

    def find(self, s):
        p, r = self.parent, s
        while p[r] != r:
            r = p[r]
        while p[s] != r:
            p[s], s = r, p[s]
        return r

    def union(self, a, b, why):
        ra, rb = self.find(a), self.find(b)
        if ra == rb:
            return False
        self.parent[ra] = rb
        self.adj[a].append((b, why, False))
        self.adj[b].append((a, why, True))
        return True

    def same(self, a, b): return self.find(tuple(a)) == self.find(tuple(b))

    def propagate(self, fid):
        s, t, _ = self.facts[fid]
        k = len(s)
        for m in range(k, self.N + 1, 2):
            for i in range(m - k + 1):
                for pre in product(self.letters, repeat=i):
                    for suf in product(self.letters, repeat=m - k - i):
                        self.union(pre + s + suf, pre + t + suf, ('fact', fid, i))

    def cancel(self):
        new = []
        for n in range(self.N - 2, 0, -2):
            for side, cs in (('F', self.cf), ('B', self.cb)):
                for c in cs:
                    seen = {}
                    for rest in product(self.letters, repeat=n):
                        A = (c, c) + rest if side == 'F' else rest + (c, c)
                        r = self.find(A)
                        if r not in seen:
                            seen[r] = (A, rest)
                            continue
                        B, brest = seen[r]
                        if self.find(brest) != self.find(rest):
                            self.facts.append((brest, rest, ('pb' + side, c, B, A)))
                            self.union(brest, rest, ('fact', len(self.facts) - 1, 0))
                            new.append(len(self.facts) - 1)
        return new

    def path(self, a, b):
        """the edges from a to b in the forest: (u, v, why, reversed)"""
        a, b = tuple(a), tuple(b)
        assert self.same(a, b), ('not tied within the bound', ''.join(a), ''.join(b))
        prev, dq = {a: None}, deque([a])
        while dq:
            u = dq.popleft()
            if u == b:
                break
            for v, why, rev in self.adj[u]:
                if v not in prev:
                    prev[v] = (u, why, rev)
                    dq.append(v)
        out, v = [], b
        while prev[v] is not None:
            u, why, rev = prev[v]
            out.append((u, v, why, rev))
            v = u
        return out[::-1]


# ---------------------------------------------------------------- a file: sections of hypotheses and theorems
class Section:
    """A namespace with one block of rules. `hyps`: (name, Lean text) in order. Theorems name by `include` the
    rules their terms use, and a theorem cited is cited with the rules it includes."""
    def __init__(self, ns, hyps, doc, frame='{x y z : Word}'):
        self.ns, self.hyps, self.doc, self.frame = ns, list(hyps), doc, frame
        self.names = [n for n, _ in hyps]
        self.used, self.thms = {}, []

    def used_in(self, term):
        return [n for n in self.names if re.search(r"(?<![\w.'])%s(?![\w'])" % re.escape(n), term)]

    def call(self, name, *args):
        """a theorem of this section, cited with the rules it includes, then its other arguments"""
        u = ['(R := R)'] + self.used[name] + list(args)
        return f"({name} {' '.join(u)})"

    def add(self, name, binders, statement, term, doc):
        assert name not in self.used, name
        u = self.used_in(term)
        self.used[name] = u
        inc = f"include {' '.join(u)} in\n" if u else ""
        b = f" {binders}" if binders else ""
        self.thms.append(f"{inc}/-- {doc} -/\ntheorem {name}{b} :\n    {statement} :=\n  {term}\n")

    def tie(self, name, p, doc, binders=""):
        self.add(name, binders, f"R {L(p.lhs)}\n      {L(p.rhs)}", p.term, doc)

    def text(self):
        hy = "\n".join(f"  ({n} : {h})" for n, h in self.hyps)
        return (f"/-! ## {self.ns}\n\n{self.doc}\n-/\n\nnamespace {self.ns}\n\nsection\nvariable {self.frame} "
                f"{{R : Word → Word → Prop}}\n{hy}\n\n" + "\n".join(self.thms) + f"\nend\n\nend {self.ns}\n")


def cite(sec, name, args, *extra):
    """the theorem `name` of the section `sec`, with each rule it includes given by `args` (a rule's name, or a term),
    then its other arguments"""
    a = ['(R := R)'] + [args.get(n, n) for n in sec.used[name]] + list(extra)
    return f"({sec.ns}.{name} {' '.join(a)})"


HELPERS = """/-! ## The relation's own steps

The symmetry and the transitivity of a relation that holds reflexivity and the meet. -/

section
variable {R : Word → Word → Prop}
  (tie_refl : ∀ (w : Word), R w w)
  (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)

include tie_refl tie_meet in
/-- the meet at reflexivity -/
theorem tie_back {a b : Word} (h : R a b) : R b a := tie_meet h (tie_refl a)

include tie_refl tie_meet in
/-- the meet at the symmetry -/
theorem tie_trans {a b c : Word} (h : R a b) (k : R b c) : R a c :=
  tie_meet (tie_back tie_refl tie_meet h) k

end
"""


def header(title, text, imports=('Prelude3',)):
    imp = "\n".join(f"public import {i}" for i in imports)
    return f"module\n\nprelude\n{imp}\n\n/-!\n# {title}\n\n{text}\n-/\n\npublic section\n\n"


def third(a, b, letters='xyz'):
    return ({*letters} - {a, b}).pop()


FILES = {}


# ---------------------------------------------------------------- chains from the closure, written in a section
class Deriv:
    """The Lean chains of the ties a closure found, written in a section. A tie that a pull-back gives is a theorem
    of its own (`t_<left>_<right>`); a base closed tie is a rule of the section; a front rule is cited at its word."""
    def __init__(self, clo, ctx, sec, closed_names, front_names):
        self.clo, self.ctx, self.sec = clo, ctx, sec
        self.closed_names, self.front_names = closed_names, front_names
        self.lemma = {}

    def fact(self, fid):
        s, t, why = self.clo.facts[fid]
        if why[0] == 'base':
            return P(rc(s), rc(t), self.closed_names[why[1]])
        if fid not in self.lemma:
            kind, c, A, B = why
            inner = self.chain(A, B)
            ctx = self.ctx
            if kind == 'pbF':
                term, how = f"(tie_pbF_{c} {inner.term})", f"in front along the doubled `{c}`"
            else:
                q = ctx.trans(ctx.to_rc(T(rc(s), c, c)), inner, ctx.back(ctx.to_rc(T(rc(t), c, c))))
                term, how = f"(tie_pbB_{c} {q.term})", f"behind along the doubled `{c}`"
            name = f"t_{''.join(s)}_{''.join(t)}"
            self.sec.tie(name, P(rc(s), rc(t), term),
                         f"`{''.join(s)} ~ {''.join(t)}`: the chain `{''.join(A)} ~ {''.join(B)}`, then the pull-back {how}")
            self.lemma[fid] = name
        return P(rc(s), rc(t), self.sec.call(self.lemma[fid]))

    def front(self, rule, u, i):
        """a front rule at place i of u, at the word that follows it: the rest of u (even place) or its next letter"""
        s, t = rule
        q = list(u[i + len(s):])
        W = rc(q) if i % 2 == 0 else q[0]
        return P(T(s[0], s[1], T(s[2], s[3], W)), T(t[0], t[1], T(t[2], t[3], W)), f"({self.front_names[rule]} {L(W)})")

    def chain(self, a, b):
        """the right comb of a tied to the right comb of b, along the closure's forest"""
        ctx, ps, cur = self.ctx, [self.ctx.refl(rc(a))], list(a)
        for u, v, why, rev in self.clo.path(a, b):
            assert list(u) == cur
            p = self.fact(why[1]) if why[0] == 'fact' else self.front(why[1], u, why[2])
            if rev:
                p = ctx.back(p)
            step, cur = ctx.place(cur, why[2], p)
            ps.append(step)
        assert cur == list(b)
        return ctx.trans(*ps)

    def closed(self, name, a, b, doc):
        """a theorem of this section: the closed tie of a and b"""
        p = self.chain(tuple(a), tuple(b))
        self.sec.tie(name, p, doc)
        return P(p.lhs, p.rhs, self.sec.call(name))


def split_rule(text):
    """a rule of the law as a theorem's binders and statement: `∀ (vs : Word), Q` or `∀ {vs : Word}, P → Q`"""
    m = re.fullmatch(r'∀ ([({])([^(){}]*) : Word[)}], (.*)', text)
    if not m:
        return "", text
    vs, body = m.group(2), m.group(3)
    parts = body.split(' → ')
    if m.group(1) == '(':
        assert len(parts) == 1
        return f"({vs} : Word)", body
    prem = " ".join(f"(h{i + 1} : {q})" for i, q in enumerate(parts[:-1]))
    return f"{{{vs} : Word}} {prem}", parts[-1]


# ================================================================ the Q6 side: the law's rules and chains, read by gen_floor.py
NEST = ['tie_N12_x', 'tie_N12_y', 'tie_N12_z', 'tie_N23_x', 'tie_N23_y', 'tie_N23_z']
CLAUSES = ['tie_F_yxxx', 'tie_F_zxxx', 'tie_F_xyyy', 'tie_F_zyyy', 'tie_F_xzzz', 'tie_F_yzzz']
PULLS = ['tie_pbF_x', 'tie_pbF_y', 'tie_pbF_z', 'tie_pbB_x', 'tie_pbB_y', 'tie_pbB_z']
RULES21 = ['tie_refl', 'tie_meet', 'tie_cong'] + NEST + CLAUSES + PULLS


def law_thm(sec, law, name, term, doc):
    """a rule of the law, as the law writes it, proved in `sec`"""
    binders, statement = split_rule(law[name])
    LAWTHMS.append((sec.ns, name, binders, statement, law))
    sec.add(name, binders, statement, term, doc)


def law_hyps(law, names): return [(n, law[n]) for n in names]


def front_clause_parts(name):
    """`tie_F_bAAA` (or the twin's `tie_TF_...`): the strings of its two sides before the word"""
    m = re.fullmatch(r'tie_T?F_(.)(.)\2\2', name)
    return m.group(1), m.group(2)


def pulls_from_squares(sec, ctx, d, law):
    """The pull-backs along the doubled `y` and `z` in front and the doubled `x` and `z` behind, from the squares,
    which come from closed ties of seven letters and the pull-back in front along `xx` and behind along `yy`."""
    for a in 'yz':
        k = d.closed(f"k_sqF_x_{a}", ['x'] * 7, ['x'] + [a] * 6, f"`x.x^6 ~ x.{a}^6`")
        step, _ = ctx.place(['x'] * 8 + ['w'], 1, k)
        sec.tie(f"sqF_x_{a}", P(rc(['x'] * 6 + ['w']), rc([a] * 6 + ['w']), f"(tie_pbF_x {step.term})"),
                f"the square in front of every word, `x^6.w ~ {a}^6.w`: `x.x^6 ~ x.{a}^6` behind `x`, then the pull-back in front along `xx`",
                "(w : Word)")
        sq = lambda w: P(rc(['x'] * 6 + [w]), rc([a] * 6 + [w]), sec.call(f"sqF_x_{a}", w))
        h = P(T(a, a, 'u'), T(a, a, 'v'), 'h1')
        p = ctx.trans(sq('u'), ctx.push(a, a, ctx.push(a, a, h)), ctx.back(sq('v')))
        law_thm(sec, law, f"tie_pbF_{a}", f"(tie_pbF_x (tie_pbF_x (tie_pbF_x {p.term})))",
                f"the pull-back in front along `{a}{a}`: `{a}{a}.u ~ {a}{a}.v` behind `{a}^4`, the square at `u` and at `v`, then the pull-back in front along `xx` three times")
    for a in 'xz':
        k = d.closed(f"k_sqB_y_{a}", ['y'] * 7, [a] * 6 + ['y'], f"`y^6.y ~ {a}^6.y`")
        step, _ = ctx.place(['w'] + ['y'] * 8, 1, k)
        lw = lambda c, w: lc([w] + [c] * 6)
        q = ctx.trans(ctx.to_rc(T(lw('y', 'w'), 'y', 'y')), step, ctx.back(ctx.to_rc(T(lw(a, 'w'), 'y', 'y'))))
        sec.tie(f"sqB_y_{a}", P(lw('y', 'w'), lw(a, 'w'), f"(tie_pbB_y {q.term})"),
                f"the square behind every word, `w.y^6 ~ w.{a}^6`: `y^6.y ~ {a}^6.y` in front of `y`, then the pull-back behind along `yy`",
                "(w : Word)")
        sq = lambda w: P(lw('y', w), lw(a, w), sec.call(f"sqB_y_{a}", w))
        h = P(T('u', a, a), T('v', a, a), 'h1')
        p = ctx.trans(sq('u'), ctx.cong(ctx.cong(h, ctx.refl(a), ctx.refl(a)), ctx.refl(a), ctx.refl(a)), ctx.back(sq('v')))
        law_thm(sec, law, f"tie_pbB_{a}", f"(tie_pbB_y (tie_pbB_y (tie_pbB_y {p.term})))",
                f"the pull-back behind along `{a}{a}`: `u.{a}{a} ~ v.{a}{a}` in front of `{a}^4`, the square at `u` and at `v`, then the pull-back behind along `yy` three times")


def clauses_from_closed(sec, ctx, d, law, names, letters='xyz'):
    """Each clause in front of every word from its closed tie behind `x` (five letters) and the pull-back in front
    along `xx`."""
    for name in names:
        b, a = front_clause_parts(name)
        lhs_s, rhs_s = law_sides(law, name)
        k = d.closed(f"k_{name[4:]}", ['x'] + lhs_s, ['x'] + rhs_s, f"`x.{''.join(lhs_s)} ~ x.{''.join(rhs_s)}`")
        step, _ = ctx.place(['x', 'x'] + lhs_s + ['w'], 1, k)
        law_thm(sec, law, name, f"(tie_pbF_x {step.term})",
                f"the clause `{''.join(lhs_s)}.w ~ {''.join(rhs_s)}.w` in front of every word: its closed tie behind `x`, then the pull-back in front along `xx`")


def law_sides(law, name):
    """the two strings of four letters of a front clause, read off the law's text"""
    m = re.fullmatch(r'∀ \(w : Word\), R \(Word\.tri (\w) (\w) \(Word\.tri (\w) (\w) w\)\) \(Word\.tri (\w) (\w) \(Word\.tri (\w) (\w) w\)\)',
                     law[name])
    g = m.groups()
    return list(g[:4]), list(g[4:])


def explicit_args(binders):
    """the names a theorem's explicit binders take, in order"""
    out = []
    for m in re.finditer(r'\(([^():]*) : ', binders):
        out += m.group(1).split()
    return out


def refl_from_meet(sec, law, pb='tie_pbF_x', meet='tie_meet', n23='tie_N23_x'):
    law_thm(sec, law, 'tie_refl', f"({pb} ({pb} ({meet} ({n23} x x x w) ({n23} x x x w))))",
            "reflexivity: the nesting `[x [x x x] w] ~ [x x [x x w]]` met with itself, then the pull-back in front along `xx` twice")


# ================================================================ the shell of four in the cube law
LOADS = 'abcdef'
TRISTARS = [('a', 'b', 'e'), ('a', 'f', 'd'), ('e', 'c', 'd'), ('b', 'c', 'f')]   # on 3,2,1 / 4,2,1 / 4,3,1 / 4,3,2
FAR = [('a', 'c'), ('b', 'd'), ('e', 'f')]


def shell_clauses():
    """(m, l, n) for each TriStar, each load l of it and each other load m of it, n the third: `m.lll ~ lll.n`"""
    out = []
    for tri in TRISTARS:
        for l in tri:
            for m in tri:
                if m != l:
                    out.append((m, l, [q for q in tri if q not in (l, m)][0]))
    return sorted(out, key=lambda c: (c[1], c[0]))


def front_search(s, t, rules):
    """a chain of front rules from s to t: each step a rule at a place with at least one symbol after it"""
    s, t = tuple(s), tuple(t)
    prev, dq = {s: None}, deque([s])
    while dq:
        u = dq.popleft()
        if u == t:
            break
        for rule in rules:
            for rev in (False, True):
                src, dst = (rule[1], rule[0]) if rev else rule
                for i in range(len(u) - len(src)):
                    if u[i:i + len(src)] == src:
                        v = u[:i] + dst + u[i + len(src):]
                        if v not in prev:
                            prev[v] = (u, rule, i, rev)
                            dq.append(v)
    assert t in prev, ('no chain', s, t)
    out = []
    while prev[t] is not None:
        u, rule, i, rev = prev[t]
        out.append((u, rule, i, rev))
        t = u
    return out[::-1]


def front_chain(ctx, s, t, names):
    """the right comb of s tied to the right comb of t by front rules alone"""
    rules = list(names)
    ps, cur = [ctx.refl(rc(s))], list(s)
    for u, rule, i, rev in front_search(s, t, rules):
        a, b = rule
        q = list(u[i + 4:])
        W = rc(q) if i % 2 == 0 else q[0]
        p = P(T(a[0], a[1], T(a[2], a[3], W)), T(b[0], b[1], T(b[2], b[3], W)), f"({names[rule]} {L(W)})")
        if rev:
            p = ctx.back(p)
        step, cur = ctx.place(cur, i, p)
        ps.append(step)
    assert cur == list(t)
    return ctx.trans(*ps), len(ps) - 1


def cube_shell():
    ctx = Ctx(centres=LOADS)
    cl = shell_clauses()
    names = {((m, l, l, l), (l, l, l, n)): f"tie_F_{m}{l * 3}" for m, l, n in cl}
    hyps = [('tie_refl', "∀ (w : Word), R w w"),
            ('tie_meet', "∀ {s p q : Word}, R s p → R s q → R p q"),
            ('tie_cong', "∀ {u u' t t' v v' : Word}, R u u' → R t t' → R v v' → R (Word.tri u t v) (Word.tri u' t' v')")]
    hyps += [(f"tie_N12_{c}", f"∀ (k1 k2 k3 k4 : Word), R (Word.tri (Word.tri k1 k2 {c}) k3 k4) (Word.tri k1 (Word.tri k2 {c} k3) k4)") for c in LOADS]
    hyps += [(f"tie_N23_{c}", f"∀ (k1 k2 k3 k4 : Word), R (Word.tri k1 (Word.tri k2 {c} k3) k4) (Word.tri k1 k2 (Word.tri {c} k3 k4))") for c in LOADS]
    hyps += [(f"tie_F_{m}{l * 3}", f"∀ (w : Word), R {L(T(m, l, T(l, l, 'w')))} {L(T(l, l, T(l, n, 'w')))}") for m, l, n in cl]
    hyps += [(f"tie_pbF_{c}", f"∀ {{u v : Word}}, R (Word.tri {c} {c} u) (Word.tri {c} {c} v) → R u v") for c in LOADS]
    hyps += [(f"tie_pbB_{c}", f"∀ {{u v : Word}}, R (Word.tri u {c} {c}) (Word.tri v {c} {c}) → R u v") for c in LOADS]
    sec = Section('Shell', hyps,
        "Assumed: the form; the nesting at each of the six loads; the gluing, each TriStar's cube clauses\n"
        "at its own three loads in front of every word, `m.lll.w ~ lll.n.w` for each load `l`, each other load `m` of the\n"
        "TriStar and `n` the third (24); the pull-back along each doubled load, in front and behind (12). No clause is\n"
        "written behind a word, no square and no rule at a far pair. Every theorem names the rules its chain applies:\n"
        "the `bond4*` and `bond7*` chains name no pull-back but `bond7*`'s one step behind.",
        frame='{a b c d e f : Word}')
    steps = {}
    for p, q in FAR:
        for l, m in ((p, q), (q, p)):
            for k in LOADS:
                if k in (l, m):
                    continue
                tag = f"{m}{l * 3}_{k}"
                # in front of every word, no pull-back
                pf, n1 = front_chain(ctx, [k] * 4 + [m] + [l] * 3 + ['w'], [k] * 4 + [l] * 3 + [m] + ['w'], names)
                sec.tie(f"bond4F_{tag}", pf, f"`{k * 4}.{m}.{l * 3}.w ~ {k * 4}.{l * 3}.{m}.w` in front of every word: {n1} clauses in front, no pull-back", "(w : Word)")
                # behind every word, no pull-back: the same clauses in front, each with a letter behind it
                pb, n2 = front_chain(ctx, ['w', m] + [l] * 3 + [k] * 4, ['w'] + [l] * 3 + [m] + [k] * 4, names)
                X, Y = ['w', m] + [l] * 3 + [k] * 4, ['w'] + [l] * 3 + [m] + [k] * 4
                pb = ctx.trans(ctx.to_rc(lc(X)), pb, ctx.back(ctx.to_rc(lc(Y))))
                sec.tie(f"bond4B_{tag}", pb, f"`w.{m}.{l * 3}.{k * 4} ~ w.{l * 3}.{m}.{k * 4}` behind every word: {n2} clauses in front, each with a load behind it, no pull-back", "(w : Word)")
                # the seven letters, with one pull-back behind
                p7, n3 = front_chain(ctx, [k] * 3 + [m] + [l] * 3 + [k] * 2, [k] * 3 + [l] * 3 + [m] + [k] * 2, names)
                A, B = rc([k] * 3 + [m] + [l] * 3), rc([k] * 3 + [l] * 3 + [m])
                p7 = ctx.trans(ctx.to_rc(T(A, k, k)), p7, ctx.back(ctx.to_rc(T(B, k, k))))
                sec.tie(f"bond7_{tag}", P(A, B, f"(tie_pbB_{k} {p7.term})"),
                        f"`{k * 3}.{m}.{l * 3} ~ {k * 3}.{l * 3}.{m}`, seven letters: {n3} clauses in front of `{k * 2}`, then the pull-back behind along `{k * 2}`")
                # the bonds, with the pull-back at the crossing load
                sec.add(f"bondF_{tag}", "(w : Word)", f"R {L(T(m, l, T(l, l, 'w')))}\n      {L(T(l, l, T(l, m, 'w')))}",
                        f"(tie_pbF_{k} (tie_pbF_{k} {sec.call(f'bond4F_{tag}', 'w')}))",
                        f"the bond `{m}.{l * 3}.w ~ {l * 3}.{m}.w` in front of every word: `bond4F_{tag}`, then the pull-back in front along `{k * 2}` twice")
                sec.add(f"bondB_{tag}", "(w : Word)", f"R {L(T(T('w', m, l), l, l))}\n      {L(T(T('w', l, l), l, m))}",
                        f"(tie_pbB_{k} (tie_pbB_{k} {sec.call(f'bond4B_{tag}', 'w')}))",
                        f"the bond `w.{m}.{l * 3} ~ w.{l * 3}.{m}` behind every word: `bond4B_{tag}`, then the pull-back behind along `{k * 2}` twice")
                steps[tag] = (n1, n2, n3)
    out = [header("The shell of four in the cube law: the far loads bond at the cube",
        "The cube shell tie in the kernel's form: no relation is\n"
        "defined, the six loads `a`, ..., `f` are any six words, and every theorem holds at every relation `R` that holds\n"
        "the rules it names. The four TriStars stand on `a b e` (3, 2, 1), `a f d` (4, 2, 1), `e c d` (4, 3, 1) and\n"
        "`b c f` (4, 3, 2); the far pairs, the loads that share no TriStar, are `(a, c)`, `(b, d)`, `(e, f)`, and each of\n"
        "the four other loads crosses a far pair. At each far pair `(l, m)`, in either order, and each crossing load `k`\n"
        "(24 triples), with `tag` = `m lll _ k`:\n\n"
        "| theorem | statement | rules |\n|---|---|---|\n"
        "| `bond4F_tag` | `kkkk.m.lll.w ~ kkkk.lll.m.w`, in front of every word | nine clauses in front, the nesting; no pull-back |\n"
        "| `bond4B_tag` | `w.m.lll.kkkk ~ w.lll.m.kkkk`, behind every word | nine clauses in front, the nesting; no pull-back |\n"
        "| `bond7_tag` | `kkk.m.lll ~ kkk.lll.m`, a word of seven letters | nine clauses in front of `kk`, then the pull-back behind along `kk` |\n"
        "| `bondF_tag` | `m.lll.w ~ lll.m.w`, in front of every word | `bond4F_tag`, then the pull-back in front along `kk` twice |\n"
        "| `bondB_tag` | `w.m.lll ~ w.lll.m`, behind every word | `bond4B_tag`, then the pull-back behind along `kk` twice |\n\n"
        "Why `bond7_tag` takes a pull-back, a reading by hand and no theorem here (a separation has no form in the\n"
        "kernel): a clause in front of a word rewrites four letters with a word behind them, and the nesting regroups, so\n"
        "no step of the clauses in front and the nesting changes the last letter of a string. The seven letters\n"
        "`kkk.m.lll` and `kkk.lll.m` end in `l` and in `m`: the step that ties them is a clause at the end of the string,\n"
        "a clause behind a word, which the shell has from the pull-back behind (the clauses behind every word are\n"
        "theorems of the clauses in front, the nesting and the pull-back behind, as in the kernel).\n"
        "Each chain of clauses is found by a breadth-first search on strings, nine clauses at every triple; that no chain of\n"
        "clauses in front on its strings is shorter is computed by that search, not stated. Lean checks each chain.\n\n"
        "Under `prelude`: no inductive type declared, no recursor named, no `Eq`, `Or`, `And`, `Exists`, no axiom.")]
    out.append("namespace Tristar3.CubeShell\n\n" + HELPERS)
    out.append(sec.text())
    out.append("end Tristar3.CubeShell\n")
    # one line on what the name says, before the module's own documentation
    FILES['NativeCubeShell.lean'] = "\n".join(out).replace('\n/-!\n# The shell of four',
        '\n/-! "Shell" here: the four TriStars on six loads, their cube clauses written as tie premises over word variables. -/\n\n/-!\n# The shell of four', 1)
    assert all(v == (9, 9, 9) for v in steps.values()), steps
    return [sec]


# ================================================================ the rules of the form, read on what this script writes
def gate(secs):
    """Every rule a section assumes is a Horn clause of `R`, as the kernel's own reader reads a rule of the law
    (`emit.horn`: one group of word variables, each premise and the conclusion `R` at two words, a word a variable, a
    letter of the frame or an act of three words), the frame's letters being the section's, and the relations `R`, the
    law's relations of a map (none at the pull law). Every theorem named as a rule of the law states
    it as the law writes it."""
    emit.select('pull')
    bad, n = 0, 0
    saved = emit.L3
    for sec in secs:
        emit.L3 = tuple(LOADS) if sec.ns == 'Shell' else ('x', 'y', 'z')
        for name, h in sec.hyps:
            try:
                emit.horn(name, h)
                n += 1
            except emit.Unwritable as e:
                print('FAIL horn', sec.ns, name, e)
                bad = 1
    emit.L3 = saved
    for sec, name, binders, statement, law in LAWTHMS:
        if fold_rule(binders, statement) != law[name]:
            print('FAIL statement', sec, name)
            bad = 1
    print(f"horn: {n} assumed rules read as Horn clauses of R; {len(LAWTHMS)} theorems state a rule of the law as it writes it")
    return bad


def groups(text):
    """the top-level bracketed groups of a text, each with its brackets"""
    out, depth, start = [], 0, 0
    for i, ch in enumerate(text):
        if ch in '({':
            if depth == 0:
                start = i
            depth += 1
        elif ch in ')}':
            depth -= 1
            if depth == 0:
                out.append(text[start:i + 1])
    return out


def fold_rule(binders, statement):
    """a theorem's binders and statement, read back as the law writes a rule"""
    g = groups(binders)
    if not g:
        return statement
    head, prem = g[0], [x[1:-1].split(' : ', 1)[1] for x in g[1:]]
    assert all(x.startswith('(h') for x in g[1:])
    body = " → ".join(prem + [statement])
    return f"∀ {head}, {body}"


LAWTHMS = []


def axioms_file(secs):
    names = []
    for f, ns in (('NativeCubeShell.lean', 'Tristar3.CubeShell'),):
        names += [f"{ns}.tie_back", f"{ns}.tie_trans"]
        names += [f"{s.file_ns}.{s.ns}.{n}" for s in secs if s.file_ns == ns for n in s.used]
    FILES['AxiomsCarry.lean'] = ("module\n\nimport all NativeCubeShell\n"
                                 + "".join(f"#print axioms {n}\n" for n in names))
    return len(names)


# ================================================================ main
def main():
    sh = cube_shell()
    for s in sh:
        s.file_ns = 'Tristar3.CubeShell'
    secs = sh
    naxioms = axioms_file(secs)
    bad = gate(secs)
    for f, text in FILES.items():
        path = os.path.join(HERE, f)
        text = OV['over_var'](text)
        if '--check' in sys.argv:
            if not os.path.exists(path) or open(path, encoding='utf-8').read() != text:
                print('DIFFERS', f)
                bad = 1
        else:
            open(path, 'w', encoding='utf-8').write(text)
    print(f"{naxioms} theorems in {len(FILES) - 1} files" + ('' if not bad else ' (check failed)'))
    sys.exit(bad)


if __name__ == '__main__':
    main()
