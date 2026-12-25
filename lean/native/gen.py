#!/usr/bin/env python3
"""Writes the Lean files of `native/`: results on the cube law stated as the kernel's theorems are, over a relation that
is a variable, with Horn rules as hypotheses, at a frame of word variables.

A proof is given here as a flat chain: strings of letters and word variables, each step one rule at one place. This
script writes the kernel term of each chain: the nestings between a word and the right comb of its string, at letters
by the rules and at written words by the lift of nesting (`nest12_tri`, `nest23_tri`), and the rule in
front of a word (even place) or behind a word (odd place). A chain between two strings is found by a search on
strings; the search is no step of a proof, and Lean checks each term.

    python3 -I gen.py           write the files
    python3 -I gen.py --check   compare the files with what would be written
"""
import os, re, sys, types
from collections import deque

HERE = os.path.dirname(os.path.abspath(__file__))
_OV = os.path.join(HERE, 'oversort.py'); OV = {}
exec(compile(open(_OV, encoding='utf-8').read(), _OV, 'exec'), OV)

# ---------------------------------------------------------------- words
def T(u, c, w): return ('t', u, c, w)
def sym(t): return isinstance(t, str)
def L(t): return t if sym(t) else f"(Word.tri {L(t[1])} {L(t[2])} {L(t[3])})"
def S(t): return [t] if sym(t) else S(t[1]) + S(t[2]) + S(t[3])
def comb(s):
    s = list(s)
    return s[0] if len(s) == 1 else T(s[0], s[1], comb(s[2:]))
def combT(l, tail): return tail if not l else T(l[0], l[1], combT(l[2:], tail))
def lcomb(w, l):
    for i in range(0, len(l), 2): w = T(w, l[i], l[i + 1])
    return w
def third(a, b): return ({'x', 'y', 'z'} - {a, b}).pop()

# ---------------------------------------------------------------- ties with their terms
class P:
    def __init__(self, lhs, rhs, term, is_refl=False):
        self.lhs, self.rhs, self.term, self.is_refl = lhs, rhs, term, is_refl
def refl(t): return P(t, t, f"(tie_refl {L(t)})", True)
def back(p): return p if p.is_refl else P(p.rhs, p.lhs, f"(tie_back tie_refl tie_meet {p.term})")
def trans(*ps):
    for a, b in zip(ps, ps[1:]):
        assert a.rhs == b.lhs, (L(a.rhs), L(b.lhs))
    qs = [p for p in ps if not p.is_refl]
    if not qs: return refl(ps[0].lhs)
    term = qs[-1].term
    for p in reversed(qs[:-1]): term = f"(tie_trans tie_refl tie_meet {p.term}\n    {term})"
    return P(ps[0].lhs, ps[-1].rhs, term)
def cong(pu, pc, pw):
    lhs, rhs = T(pu.lhs, pc.lhs, pw.lhs), T(pu.rhs, pc.rhs, pw.rhs)
    if pu.is_refl and pc.is_refl and pw.is_refl: return refl(lhs)
    if pu.is_refl and pc.is_refl: return P(lhs, rhs, f"(tie_push tie_refl tie_cong {pw.term})")
    return P(lhs, rhs, f"(tie_cong {pu.term} {pc.term} {pw.term})")
def push(a, b, p): return cong(refl(a), refl(b), p)

class Env:
    """The nesting at each symbol (a rule or a hypothesis, by name) and, from it, at each written word."""
    def __init__(self, n12, n23): self.n12, self.n23, self.memo = dict(n12), dict(n23), {}
    def a12(self, t):
        if sym(t): return self.n12[t]
        if ('12', t) not in self.memo:
            _, c1, c2, c3 = t
            self.memo[('12', t)] = (f"(nest12_tri tie_refl tie_meet tie_cong {self.a12(c1)} {self.a12(c3)} "
                                    f"{self.a23(c1)} {self.a23(c2)} {self.a23(c3)})")
        return self.memo[('12', t)]
    def a23(self, t):
        if sym(t): return self.n23[t]
        if ('23', t) not in self.memo:
            _, c1, c2, c3 = t
            self.memo[('23', t)] = (f"(nest23_tri tie_refl tie_meet tie_cong {self.a12(c3)} {self.a23(c1)} "
                                    f"{self.a23(c2)} {self.a23(c3)})")
        return self.memo[('23', t)]
    def lift(self, c, a, b, d, e):
        return P(T(T(a, b, c), d, e), T(a, b, T(c, d, e)),
                 f"(tie_lift_x tie_refl tie_meet {self.a12(c)} {self.a23(c)} {L(a)} {L(b)} {L(d)} {L(e)})")
    def n23at(self, c, p, q, d, e):
        return P(T(p, T(q, c, d), e), T(p, q, T(c, d, e)), f"({self.a23(c)} {L(p)} {L(q)} {L(d)} {L(e)})")
    def to_comb(self, t):
        """t tied to the right comb of its string, by the nesting at the words that t writes"""
        if sym(t): return refl(t)
        _, u, c, w = t
        if not sym(u):
            p = self.lift(u[3], u[1], u[2], c, w)
        elif not sym(c):
            p = self.n23at(c[2], u, c[1], c[3], w)
        else:
            return push(u, c, self.to_comb(w))
        p = trans(p, self.to_comb(p.rhs))
        assert p.lhs == t and p.rhs == comb(S(t))
        return p

class Rule:
    """A rule on strings, lhs to rhs, of even length: its name in front of every word (F) and behind every word (B)."""
    def __init__(self, lhs, rhs, F=None, B=None): self.lhs, self.rhs, self.F, self.B = list(lhs), list(rhs), F, B

def apply(env, s, i, rule, rev=False):
    """One step on the right comb of s: the rule at place i (in front of a word if i is even, behind one if odd)."""
    s = list(s); n = len(rule.lhs)
    src, dst = (rule.rhs, rule.lhs) if rev else (rule.lhs, rule.rhs)
    assert s[i:i + n] == src
    t = s[:i] + dst + s[i + n:]
    if i % 2 == 0:
        tail = comb(s[i + n:])
        p = P(combT(rule.lhs, tail), combT(rule.rhs, tail), f"({rule.F} {L(tail)})")
        if rev: p = back(p)
        for j in range(i - 2, -2, -2): p = push(s[j], s[j + 1], p)
    else:
        head, q = s[i - 1], s[i + n:]
        p = P(lcomb(head, rule.lhs), lcomb(head, rule.rhs), f"({rule.B} {L(head)})")
        if rev: p = back(p)
        if q: p = cong(p, refl(q[0]), refl(comb(q[1:])))
        p = trans(back(env.to_comb(p.lhs)), p, env.to_comb(p.rhs))
        for j in range(i - 3, -2, -2): p = push(s[j], s[j + 1], p)
    assert p.lhs == comb(s) and p.rhs == comb(t)
    return p, t

def apply_word(env, s, i, hyp, rev=False):
    """One step on the right comb of s: a tie of two words (of odd length) with its string at place i."""
    s = list(s); h = back(hyp) if rev else hyp
    a, b = S(h.lhs), S(h.rhs); n = len(a)
    assert s[i:i + n] == a and n % 2 == 1, (s[i:i + n], a)
    t, q = s[:i] + b + s[i + n:], s[i + n:]
    if i % 2 == 0:
        p = cong(h, refl(q[0]), refl(comb(q[1:]))) if q else h
        k = i - 2
    else:
        p = cong(refl(s[i - 1]), h, refl(comb(q)))
        k = i - 3
    p = trans(back(env.to_comb(p.lhs)), p, env.to_comb(p.rhs))
    for j in range(k, -2, -2): p = push(s[j], s[j + 1], p)
    assert p.lhs == comb(s) and p.rhs == comb(t)
    return p, t

def walk(env, s, moves):
    """the right comb of s tied to the right comb of where the moves lead: a move is (place, rule or tie of words, reversed)"""
    ps, cur = [refl(comb(s))], list(s)
    for i, r, rev in moves:
        p, cur = (apply if isinstance(r, Rule) else apply_word)(env, cur, i, r, rev); ps.append(p)
    return trans(*ps), cur

def search(s, t, rules):
    s, t = tuple(s), tuple(t); prev = {s: None}; dq = deque([s])
    while dq:
        u = dq.popleft()
        if u == t: break
        for ri, rule in enumerate(rules):
            for rev in (False, True):
                src, dst = (rule.rhs, rule.lhs) if rev else (rule.lhs, rule.rhs)
                n = len(src)
                for i in range(len(u) - n + 1):
                    if (rule.F if i % 2 == 0 else rule.B) is None: continue
                    if list(u[i:i + n]) == src:
                        v = u[:i] + tuple(dst) + u[i + n:]
                        if v not in prev: prev[v] = (u, i, ri, rev); dq.append(v)
    assert t in prev, ('no chain', s, t)
    path = []
    while prev[t] is not None:
        u, i, ri, rev = prev[t]; path.append((i, ri, rev)); t = u
    return path[::-1]

def chain(env, s, t, rules):
    """the right comb of s tied to the right comb of t"""
    ps, cur = [refl(comb(s))], list(s)
    for i, ri, rev in search(s, t, rules):
        p, cur = apply(env, cur, i, rules[ri], rev); ps.append(p)
    assert cur == list(t)
    return trans(*ps)

def prove(env, lhs, rhs, rules):
    return trans(env.to_comb(lhs), chain(env, S(lhs), S(rhs), rules), back(env.to_comb(rhs)))

# ---------------------------------------------------------------- the text of a file
FORM = """  (tie_refl : ∀ (w : Word), R w w)
  (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
  (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (Word.tri u c v) (Word.tri u' c' v'))"""
def n12s(c): return f"∀ (k1 k2 k3 k4 : Word), R (Word.tri (Word.tri k1 k2 {c}) k3 k4) (Word.tri k1 (Word.tri k2 {c} k3) k4)"
def n23s(c): return f"∀ (k1 k2 k3 k4 : Word), R (Word.tri k1 (Word.tri k2 {c} k3) k4) (Word.tri k1 k2 (Word.tri {c} k3 k4))"
def nhyps(cs): return "\n".join(f"  (tie_N12_{c} : {n12s(c)})" for c in cs) + "\n" + "\n".join(f"  (tie_N23_{c} : {n23s(c)})" for c in cs)
def all_w(v, lhs, rhs): return f"∀ ({v} : Word), R {L(lhs)} {L(rhs)}"

KERNEL = os.path.join(HERE, '..', 'ternary')
_law = open(os.path.join(KERNEL, 'Q6Merge.lean'), encoding='utf-8').read()
LAW = re.search(r"variable \{x y z : Word\} \{R : Word → Word → Prop\}[^\n]*\n(.*?)\n\n", _law, re.S).group(0).rstrip()
LAWNAMES = re.findall(r"\((tie_\w+) :", LAW)
# the kernel's theorems, each with the rules it includes: a clause behind or a square, a rule of the sixth-power law and
# a theorem of the kernel, is cited so
KUSED = {}
for _f in sorted(os.listdir(KERNEL)):
    if _f.endswith('.lean'):
        for _m in re.finditer(r"^include ([^\n]*) in\n(?:/--(?:.|\n)*?-/\n)?theorem ([\w']+)",
                              open(os.path.join(KERNEL, _f), encoding='utf-8').read(), re.M):
            KUSED[_m.group(2)] = _m.group(1).split()
def kcall(name): return f"({name} {' '.join(KUSED[name])})"
def lawsub(term):
    """a clause behind or a square, written by its name: the law's rule where the law has it, the kernel's theorem otherwise"""
    return re.sub(r"(?<![\w.])(tie_(?:B_[xyz]{4}|S[FB]_[xyz]_[xyz]))(?!\w| tie_refl)",
                  lambda m: m.group(1) if m.group(1) in LAWNAMES else kcall(m.group(1)), term)
LAWRULES = [Rule([b, a, a, a], [a, a, a, third(a, b)], f"tie_F_{b}{a * 3}", f"tie_B_{b}{a * 3}")
            for a in 'xyz' for b in 'xyz' if a != b]
LAWRULES += [Rule(['x'] * 6, ['y'] * 6, 'tie_SF_x_y', 'tie_SB_x_y'), Rule(['y'] * 6, ['z'] * 6, 'tie_SF_y_z', 'tie_SB_y_z')]
def lawenv(): return Env({c: f"tie_N12_{c}" for c in 'xyz'}, {c: f"tie_N23_{c}" for c in 'xyz'})

USED = {}   # theorem -> the hypotheses it includes, in the order of its section
def used_in(term, names): return [n for n in names if re.search(r"(?<![\w.])%s(?!\w)" % re.escape(n), term)]
def thm(name, binders, lhs, rhs, proof, names, doc, rel='R'):
    assert proof.lhs == lhs and proof.rhs == rhs, name
    term = lawsub(proof.term)
    USED[name] = used_in(term, names)
    inc = f"include {' '.join(USED[name])} in\n" if USED[name] else ""
    b = f" {binders}" if binders else ""
    return f"{inc}/-- {doc} -/\ntheorem {name}{b} :\n    {rel} {L(lhs)}\n      {L(rhs)} :=\n  {term}\n"
def call(name): return f"({name} {' '.join(USED[name])})" if USED[name] else name
def thm_back(name, lhs, rhs, term, names, doc):
    """a theorem with one premise, the tie `h` of lhs and rhs, that concludes the tie of `u` and `v`"""
    term = lawsub(term); USED[name] = used_in(term, names)
    return (f"include {' '.join(USED[name])} in\n/-- {doc} -/\ntheorem {name} {{u v : Word}} (h : R {L(lhs)} {L(rhs)}) :\n"
            f"    R u v :=\n  {term}\n")
def peel(term, rule, n, at):
    """the pull-back `rule` n times: at(k, t) is the word left around `t` after the steps that leave k doubled letters"""
    for k in range(n - 1, -1, -1): term = f"({rule} (u := {L(at(k, 'u'))}) (v := {L(at(k, 'v'))}) {term})"
    return term

def header(imports, title, text):
    imp = "\n".join(f"public import {i}" for i in imports)
    return f"module\n\nprelude\n{imp}\n\n/-!\n# {title}\n\n{text}\n-/\n\npublic section\n\nnamespace Tristar3\n"

FILES = {}
# the modules of this folder, in the order of their imports
MODULES = ['NativeSteps', 'NativeMerge', 'NativeReadback', 'NativeScale', 'NativeLoads', 'NativePeriod', 'NativeFrame7',
           'NativeSelfSim', 'NativeOneAction', 'NativeSelfPlace', 'NativeOutNest', 'NativeNestOne', 'NativeBraidLaw',
           'NativeBraidMerge']

# ================================================================ NativeSteps
def steps():
    out = [header(['Q6'], "Steps: a property at an act from the property at its three parts",
        "In place of an induction on the word. Each theorem takes the property at the parts as hypotheses, rule-shaped\n"
        "where it is used in front of every word, and gives it at the act. One closed chain at a written word is the\n"
        "step applied along that word's own writing; the closure over every written word is not stated.\n\n"
        "| theorem | step | in place of |\n|---|---|---|\n"
        "| `nest12_tri`, `nest23_tri` | the nesting at `[c1 c2 c3]` from the nesting at the parts | `nest_all` (the recursor) |\n"
        "| `clause_lift_front`, `clause_lift_back` | a clause at `p` gives it at `[p q r]`, at `[r q p]` | the induction on the word of M's centre clause at every word |\n"
        "| `lap_passes_act` | `x^6` passes `[a b c]` when it passes `a`, `b`, `c` | `lap_central` (induction on written words) |\n"
        "| `tower_act_front`, `tower_act_back`, `tower_centre_front`, `tower_centre_back` | the act and the centre of `[X X X]` from those of `X` | the closed instances of the tower at levels 1, 2, 3 |\n"
        "| `two_loads_tied_third_tied` | two loads tied give the third tied to them behind a cube | the positive form of the base: three loads or one |\n\n"
        "Under `prelude`: no inductive type declared, no recursor named, no `Eq`, `Or`, `And`, `Exists`, no axiom.")]
    out.append("/-! ## The lift of nesting -/\n\n" + open(os.path.join(HERE, 'nestlift.part'), encoding='utf-8').read())
    # --- clause lift
    env = Env({'p': 'n12_p'}, {'p': 'n23_p'})
    names = ['tie_refl', 'tie_meet', 'tie_cong', 'n12_p', 'n23_p']
    clF = P(T('s', 't', 'p'), T('s2', 't2', 'p'), 'cl')
    pf = trans(back(env.lift('p', 's', 't', 'q', 'r')), cong(clF, refl('q'), refl('r')), env.lift('p', 's2', 't2', 'q', 'r'))
    clB = P(T('p', 's', 't'), T('p', 's2', 't2'), 'cl')
    pb = trans(env.lift('p', 'r', 'q', 's', 't'), push('r', 'q', clB), back(env.lift('p', 'r', 'q', 's2', 't2')))
    out.append(f"""/-! ## The lift of a clause along the act -/

section clauselift
variable {{R : Word → Word → Prop}} {{s t s2 t2 p q r : Word}}
{FORM}
  (n12_p : {n12s('p')})
  (n23_p : {n23s('p')})

{thm('clause_lift_front', f"(cl : R {L(clF.lhs)} {L(clF.rhs)})", pf.lhs, pf.rhs, pf, names, "a clause in front of `p` is the same clause in front of `[p q r]`")}
{thm('clause_lift_back', f"(cl : R {L(clB.lhs)} {L(clB.rhs)})", pb.lhs, pb.rhs, pb, names, "a clause behind `p` is the same clause behind `[r q p]`")}
end clauselift
""")
    out.append("/-! ## The lap passes an act -/\n\n" + open(os.path.join(HERE, 'walk.part'), encoding='utf-8').read())
    # --- the tower's step
    env = Env({k: f"n12_{k}" for k in 'XYbc'}, {k: f"n23_{k}" for k in 'XYbc'})
    act = [Rule(['X', 'b'], ['c', 'X'], 'actF_b', 'actB_b'), Rule(['X', 'c'], ['b', 'X'], 'actF_c', 'actB_c')]
    cen = [Rule(['X', 'X'], ['Y', 'Y'], 'cenF', 'cenB')]
    X3, Y3 = T('X', 'X', 'X'), T('Y', 'Y', 'Y')
    names = (['tie_refl', 'tie_meet', 'tie_cong'] + [f"n12_{k}" for k in 'XYbc'] + [f"n23_{k}" for k in 'XYbc']
             + ['actF_b', 'actF_c', 'actB_b', 'actB_c', 'cenF', 'cenB'])
    hy = "\n".join([f"  (n12_{k} : {n12s(k)})" for k in 'XYbc'] + [f"  (n23_{k} : {n23s(k)})" for k in 'XYbc'] + [
        f"  (actF_b : {all_w('w', T('X', 'b', 'w'), T('c', 'X', 'w'))})",
        f"  (actF_c : {all_w('w', T('X', 'c', 'w'), T('b', 'X', 'w'))})",
        f"  (actB_b : {all_w('w', T('w', 'X', 'b'), T('w', 'c', 'X'))})",
        f"  (actB_c : {all_w('w', T('w', 'X', 'c'), T('w', 'b', 'X'))})",
        f"  (cenF : {all_w('w', T('X', 'X', 'w'), T('Y', 'Y', 'w'))})",
        f"  (cenB : {all_w('w', T('w', 'X', 'X'), T('w', 'Y', 'Y'))})"])
    th = []
    for nm, l, r, rules, doc in [
        ('tower_act_front', T(X3, 'b', 'w'), T('c', X3, 'w'), act, "`[X X X] b ~ c [X X X]` in front of every word, from the act of `X` in front and behind"),
        ('tower_act_back', T('w', X3, 'b'), T('w', 'c', X3), act, "`w [X X X] b ~ w c [X X X]`, from the act of `X` in front and behind"),
        ('tower_centre_front', T(X3, X3, 'w'), T(Y3, Y3, 'w'), cen, "`[X X X] [X X X] ~ [Y Y Y] [Y Y Y]` in front of every word, from `X X ~ Y Y`"),
        ('tower_centre_back', T('w', X3, X3), T('w', Y3, Y3), cen, "`w [X X X] [X X X] ~ w [Y Y Y] [Y Y Y]`, from `X X ~ Y Y` in front and behind")]:
        th.append(thm(nm, "(w : Word)", l, r, prove(env, l, r, rules), names, doc))
    out.append(f"""/-! ## The tower's step: the act and the centre of `[X X X]` from those of `X`

`X`, `Y`, `b`, `c` are any four words. With `X` the cube of a load and `b`, `c` the two other loads this is the cube
law's level 1 giving level 2, and so on at every level; the six acts are the six orders of the frame. -/

section tower
variable {{R : Word → Word → Prop}} {{X Y b c : Word}}
{FORM}
{hy}

""" + "\n".join(th) + "\nend tower\n")
    # --- the base
    h = P('x', 'y', 'h')
    pf = trans(cong(h, refl('x'), refl(T('x', 'x', 'w'))), P(T('y', 'x', T('x', 'x', 'w')), T('x', 'x', T('x', 'z', 'w')), "(tie_F_yxxx w)"))
    out.append(f"""/-! ## The base in positive form -/

section
{LAW}

{thm('two_loads_tied_third_tied', "(h : R x y) (w : Word)", pf.lhs, pf.rhs, pf, LAWNAMES, "two loads tied give the third tied to them behind a cube, in front of every word: a frame is three loads or one")}
end

end Tristar3
""")
    FILES['NativeSteps.lean'] = "\n".join(out)

# ================================================================ NativeMerge
def merge():
    out = [header(['NativeSteps', 'Q6Merge', 'Q6Frame5'], "Carried laws: the law of M at the merged frame, and a tie at a composite frame",
        "A law carried at a frame: each rule of the law of M, read at the frame `(xxz, yyx, zzy)`, is a theorem of the\n"
        "kernel's law at `(x, y, z)`, at the same relation. Every theorem of M's law then holds at that frame by one\n"
        "application: every tie of M is carried by the merge, with no map on words and no schema over M's chains.\n\n"
        "| theorem | what |\n|---|---|\n"
        "| `braid_meet_xz`, `braid_meet_xy` | two theorems of M's law, at any frame: `x z x ~ z x z`, `x y x ~ y x y` |\n"
        "| `merged_F1`, `merged_F2`, `merged_B1`, `merged_B2` | M's clauses `y x ~ x z ~ z y`, in front of every word and behind it, at the merged frame |\n"
        "| `braid_meet_xz_merged`, `braid_meet_xy_merged` | the two theorems at the merged frame, each one application |\n"
        "| `merge5_yx_xz` | the merged centre tie at the frame `(x^5, y^5, z^5)`: the merge after the level |\n\n"
        "The nesting at the merged letters and at `x^5` is the lift of nesting (`NativeSteps`). A clause behind every word\n"
        "or a square, where a chain uses one, is the kernel's theorem of that name (`tie_B_*`, `tie_SF_*`, `tie_SB_*`).\n\n"
        "Under `prelude`: no inductive type declared, no recursor named, no `Eq`, `Or`, `And`, `Exists`, no axiom.")]
    # M's law at a frame
    mnames = ['tie_refl', 'tie_meet', 'tie_cong', 'c_F1', 'c_F2', 'c_B1', 'c_B2']
    cF1 = lambda w: P(T('y', 'x', w), T('x', 'z', w), f"(c_F1 {L(w)})")
    cF2 = lambda w: P(T('x', 'z', w), T('z', 'y', w), f"(c_F2 {L(w)})")
    cB1 = lambda w: P(T(w, 'y', 'x'), T(w, 'x', 'z'), f"(c_B1 {L(w)})")
    cB2 = lambda w: P(T(w, 'x', 'z'), T(w, 'z', 'y'), f"(c_B2 {L(w)})")
    m1 = trans(cF2('x'), cB1('z'))
    m2 = trans(cB1('x'), cB2('x'), back(cF1('y')))
    out.append(f"""/-! ## The law of M at a frame: the centre tie in front of every word and behind it -/

section braidlaw
variable {{x y z : Word}} {{R : Word → Word → Prop}}
{FORM}
  (c_F1 : {all_w('w', T('y', 'x', 'w'), T('x', 'z', 'w'))})
  (c_F2 : {all_w('w', T('x', 'z', 'w'), T('z', 'y', 'w'))})
  (c_B1 : {all_w('w', T('w', 'y', 'x'), T('w', 'x', 'z'))})
  (c_B2 : {all_w('w', T('w', 'x', 'z'), T('w', 'z', 'y'))})

{thm('braid_meet_xz', "", m1.lhs, m1.rhs, m1, mnames, "`x z x ~ z x z` in M's law")}
{thm('braid_meet_xy', "", m2.lhs, m2.rhs, m2, mnames, "`x y x ~ y x y` in M's law")}
end braidlaw
""")
    mused = {k: list(USED[k]) for k in ('braid_meet_xz', 'braid_meet_xy')}
    env = lawenv()
    Xm, Ym, Zm = T('x', 'x', 'z'), T('y', 'y', 'x'), T('z', 'z', 'y')
    th = []
    for nm, l, r, doc in [
        ('merged_F1', T(Ym, Xm, 'w'), T(Xm, Zm, 'w'), "M's clause `y x ~ x z` in front of every word, at the merged frame"),
        ('merged_F2', T(Xm, Zm, 'w'), T(Zm, Ym, 'w'), "M's clause `x z ~ z y` in front of every word, at the merged frame"),
        ('merged_B1', T('w', Ym, Xm), T('w', Xm, Zm), "M's clause `y x ~ x z` behind every word, at the merged frame"),
        ('merged_B2', T('w', Xm, Zm), T('w', Zm, Ym), "M's clause `x z ~ z y` behind every word, at the merged frame")]:
        th.append(thm(nm, "(w : Word)", l, r, prove(env, l, r, LAWRULES), LAWNAMES, doc))
    at = {'tie_refl': 'tie_refl', 'tie_meet': 'tie_meet', 'tie_cong': 'tie_cong'}
    for k, v in (('c_F1', 'merged_F1'), ('c_F2', 'merged_F2'), ('c_B1', 'merged_B1'), ('c_B2', 'merged_B2')): at[k] = call(v)
    for nm, src, l, r in [('braid_meet_xz_merged', 'braid_meet_xz', T(Xm, Zm, Xm), T(Zm, Xm, Zm)),
                          ('braid_meet_xy_merged', 'braid_meet_xy', T(Xm, Ym, Xm), T(Ym, Xm, Ym))]:
        term = f"{src} (x := {L(Xm)}) (y := {L(Ym)}) (z := {L(Zm)}) {' '.join(at[k] for k in mused[src])}"
        th.append(thm(nm, "", l, r, P(l, r, term), LAWNAMES, f"`{src}` at the merged frame, by application"))
    # the merge after the level
    X5, Y5, Z5 = [T(c, c, T(c, c, c)) for c in 'xyz']
    P5 = {'x': X5, 'y': Y5, 'z': Z5}
    def at5(rule):
        """a rule of the law at the frame of the fifth powers: the lifted nesting, or the kernel's theorem there"""
        if rule in ('tie_refl', 'tie_meet', 'tie_cong'): return rule
        k, t = rule.split('_')[1:]
        if k == 'N12': return env.a12(P5[t])
        if k == 'N23': return env.a23(P5[t])
        return kcall(f"lv5{k}_{t[:2]}" if k in ('F', 'B') else f"{k}5_{t}")
    l = T(Y5, Y5, T(X5, X5, T(X5, Z5, 'W'))); r = T(X5, X5, T(Z5, Z5, T(Z5, Y5, 'W')))
    term = (f"merge_yx_xz (x := {L(X5)}) (y := {L(Y5)}) (z := {L(Z5)})\n    "
            + "\n    ".join(at5(k) for k in KUSED['merge_yx_xz']) + " W")
    th.append(thm('merge5_yx_xz', "(W : Word)", l, r, P(l, r, term), LAWNAMES, "`merge_yx_xz` at the frame `(x^5, y^5, z^5)`, by application: its rules there are the kernel's theorems at that frame and the lifted nesting"))
    out.append(f"/-! ## The kernel's law carries the law of M at the merged frame -/\n\nsection\n{LAW}\n\n" + "\n".join(th) + "\nend\n\nend Tristar3\n")
    FILES['NativeMerge.lean'] = "\n".join(out)

# ================================================================ NativeReadback
def readback():
    env = lawenv(); th = []
    inlaw = 'tie_pbF_x' in LAWNAMES     # the pull-back along the doubled `x` is a rule of the law, or two rules added here
    U, O = ('tie_pbF_x', 'tie_pbB_x') if inlaw else ('tie_U_x', 'tie_O_x')
    names = LAWNAMES + ([] if inlaw else [U, O])
    sq = LAWRULES[-2:]
    for a in 'xyz':
        for b in 'xyz':
            if a == b == 'x': continue
            pre = [b] * 5 + [a] * 5
            # in front: the prefix makes the pair the lap twice
            def to_x12(tail): return chain(env, pre + [a, b, tail], ['x'] * 12 + [tail], sq)
            h = P(T(a, b, 'u'), T(a, b, 'v'), 'h')
            for j in range(8, -2, -2): h = push(pre[j], pre[j + 1], h)
            big = trans(back(to_x12('u')), h, to_x12('v'))
            term, k = big.term, 5
            while k >= 0:
                term = f"({U} (u := {L(combT(['x'] * (2 * k), 'u'))}) (v := {L(combT(['x'] * (2 * k), 'v'))}) {term})"; k -= 1
            nm = f"readback_{a}{b}"
            term = lawsub(term); USED[nm] = used_in(term, names)
            th.append(f"include {' '.join(USED[nm])} in\n/-- from `{a} {b} u ~ {a} {b} v`, `u ~ v`: the prefix `{''.join(pre)}` makes the pair the lap twice, and the lap is read back -/\n"
                      f"theorem {nm} {{u v : Word}} (h : R {L(T(a, b, 'u'))} {L(T(a, b, 'v'))}) :\n    R u v :=\n  {term}\n")
            # behind: the suffix makes the pair the lap twice
            def to_x12b(head):
                p = env.to_comb(lcomb(T(head, a, b), pre))
                return trans(p, chain(env, [head, a, b] + pre, [head] + ['x'] * 12, sq), back(env.to_comb(lcomb(head, ['x'] * 12))))
            h = P(T('u', a, b), T('v', a, b), 'h')
            for j in range(0, 10, 2): h = cong(h, refl(pre[j]), refl(pre[j + 1]))
            big = trans(back(to_x12b('u')), h, to_x12b('v'))
            term, k = big.term, 5
            while k >= 0:
                term = f"({O} (u := {L(lcomb('u', ['x'] * (2 * k)))}) (v := {L(lcomb('v', ['x'] * (2 * k)))}) {term})"; k -= 1
            nm = f"readback_back_{a}{b}"
            term = lawsub(term); USED[nm] = used_in(term, names)
            th.append(f"include {' '.join(USED[nm])} in\n/-- from `u {a} {b} ~ v {a} {b}`, `u ~ v`: the suffix `{''.join(pre)}` makes the pair the lap twice, and the lap is read back behind -/\n"
                      f"theorem {nm} {{u v : Word}} (h : R {L(T('u', a, b))} {L(T('v', a, b))}) :\n    R u v :=\n  {term}\n")
    if inlaw:
        text = ("In place of `q6_read` and `q6_daer` at a pair of letters (the cancellation of the monoid, read on the least\n"
                "relation). The law has the pull-back along a doubled letter as a rule, in front (`tie_pbF_*`) and behind\n"
                "(`tie_pbB_*`). From the pull-back along the doubled `x` alone, the read-back holds at each of the eight other\n"
                "pairs of letters, in front (`readback_<a><b>`) and behind (`readback_back_<a><b>`): the pair is completed to\n"
                "the lap twice by five letters of each, the squares carry it to `x^12`, and the rule takes it off. The squares\n"
                "are the kernel's theorems `tie_SF_*`, `tie_SB_*`.\n\n")
        extra = ""
    else:
        text = ("In place of `q6_read` and `q6_daer` at a pair of letters (the cancellation of the monoid, read on the least\n"
                "relation). The cancellation at the letters is no consequence of the cube law with the square at a bare relation.\n"
                "With two rules with a premise, the read-back of the doubled letter `x` in front (`tie_U_x`) and behind\n"
                "(`tie_O_x`), the read-back holds at each of the eight other pairs of letters, in front (`readback_<a><b>`) and\n"
                "behind (`readback_back_<a><b>`): the pair is completed to the lap twice by five letters of each, the squares\n"
                "carry it to `x^12`, and the rule takes it off.\n\n")
        extra = ("\n  (tie_U_x : ∀ {u v : Word}, R (Word.tri x x u) (Word.tri x x v) → R u v)"
                 "\n  (tie_O_x : ∀ {u v : Word}, R (Word.tri u x x) (Word.tri v x x) → R u v)")
    FILES['NativeReadback.lean'] = header(['NativeSteps'], "The read-back at every pair of letters", text +
        "Under `prelude`: no inductive type declared, no recursor named, no `Eq`, `Or`, `And`, `Exists`, no axiom.") + f"""
section
{LAW}{extra}

""" + "\n".join(th) + "\nend\n\nend Tristar3\n"

# ================================================================ NativeLoads
def loads():
    """Two loads tied tie the third, by the clauses and by a twist; (D) from (D') at words the lap passes."""
    env = lawenv(); th = []
    rel = lambda a, b: f"R {a} {b}"
    for a in 'xyz':
        for b in 'xyz':
            if a == b: continue
            c = third(a, b)
            h = P(a, b, 'h')
            cl = P(T(c, a, T(a, a, a)), T(a, a, T(a, b, a)), f"(tie_F_{c}{a * 3} {a})")
            top = trans(cl, push(a, a, cong(refl(a), back(h), refl(a))))
            big = trans(env.to_comb(lcomb(c, [a] * 4)), top, back(env.to_comb(lcomb(a, [a] * 4))))
            assert big.lhs == lcomb(c, [a] * 4) and big.rhs == lcomb(a, [a] * 4)
            term = big.term
            for k in (1, 0):
                term = f"(tie_pbB_{a} (u := {L(lcomb(c, [a] * (2 * k)))}) (v := {L(lcomb(a, [a] * (2 * k)))}) {term})"
            nm = f"loads_tied_third_{a}{b}"
            term = lawsub(term); USED[nm] = used_in(term, LAWNAMES)
            th.append(f"include {' '.join(USED[nm])} in\n/-- from `{a} ~ {b}`, `{c} ~ {a}`: the clause `{c}.{a * 3} ~ {a * 3}.{b}` at the word `{a}`, "
                      f"the premise carried into its inner act, then the pull-back along the doubled `{a}` behind, twice -/\n"
                      f"theorem {nm} (h : {rel(a, b)}) :\n    {rel(c, a)} :=\n  {term}\n")
    for c in 'xyz':
        lap6 = lambda w: combT([c] * 6, w)
        lapb = lambda w: lcomb(w, [c] * 6)
        h = P(T(c, c, 'u'), T(c, c, 'v'), 'h')
        p = cong(push(c, c, push(c, c, h)), refl(c), refl(c))
        hu = cong(P(lap6('u'), lapb('u'), 'hu'), refl(c), refl(c))
        hv = cong(P(lap6('v'), lapb('v'), 'hv'), refl(c), refl(c))
        big = trans(back(hu), p, hv)
        assert big.lhs == lcomb('u', [c] * 8) and big.rhs == lcomb('v', [c] * 8)
        term = big.term
        for k in (3, 2, 1, 0):
            term = f"(tie_pbB_{c} (u := {L(lcomb('u', [c] * (2 * k)))}) (v := {L(lcomb('v', [c] * (2 * k)))}) {term})"
        nm = f"undo_of_odnu_{c}"
        term = lawsub(term); USED[nm] = used_in(term, LAWNAMES)
        th.append(f"include {' '.join(USED[nm])} in\n/-- (D) at the doubled `{c}` from (D') alone, at words the lap `{c}^6` passes: the congruence puts `{c}^4` "
                  f"in front and `{c} {c}` behind, the lap passes `u` and `v`, and the pull-back behind takes off the doubled `{c}` four times -/\n"
                  f"theorem {nm} {{u v : Word}} (hu : R {L(lap6('u'))} {L(lapb('u'))}) (hv : R {L(lap6('v'))} {L(lapb('v'))})\n"
                  f"    (h : R {L(T(c, c, 'u'))} {L(T(c, c, 'v'))}) :\n    R u v :=\n  {term}\n")
    text = ("The positive form of the indivisibility of the TriStar, and (D) from (D').\n\n"
            "* `loads_tied_third_<a><b>`: from `a ~ b`, `c ~ a`, `c` the third letter of the frame. The cube clause of `a` at `c`,\n"
            "  read at the word `a`, `c.a.aaa ~ aaa.b.a`; the premise read back into its inner act gives `c.a^4 ~ a^5`, and the\n"
            "  pull-back along the doubled `a` behind, twice, gives `c ~ a`. The clauses, the nesting at `a` and (D') alone.\n"

            "* `undo_of_odnu_<c>`: from `c c u ~ c c v`, `u ~ v`, with the pull-back behind alone, at words that the lap `c^6`\n"
            "  passes. The lap passes each letter (`lap_passes_<a><b>`) and an act whose three parts it passes\n"
            "  (`lap_passes_act`), so this is a step: one closed chain at each written pair, its closure at every word not stated.\n\n"
            "Under `prelude`: no inductive type declared, no recursor named, no `Eq`, `Or`, `And`, `Exists`, no axiom.")
    FILES['NativeLoads.lean'] = header(['NativeSteps'], "Two loads tied tie the third; (D) from (D') at words the lap passes", text) + f"""
section
{LAW}

""" + "\n".join(th) + "\nend\n\nend Tristar3\n"

# ================================================================ NativeScale
def scale():
    env = lawenv(); th = []
    lapx = lambda a: [a] * 6
    for a in 'xyz':
        for b in 'xyz':
            l, r = comb(lapx(a) + [b]), lcomb(b, lapx(a))
            th.append(thm(f"lap_passes_{a}{b}", "", l, r, prove(env, l, r, LAWRULES), LAWNAMES,
                          f"`{a}^6` in front of the letter `{b}` is tied to `{a}^6` behind it"))
    def scale_moves(m, o):
        """from y^m x^(3m) to x^(3m) z^m, the string starting at place o: each letter passes the m cubes"""
        mv = []
        for j in range(m - 1, -1, -1):
            cur = 'y'
            for t in range(m):
                rule = next(r for r in LAWRULES if r.lhs == [cur, 'x', 'x', 'x'])
                mv.append((o + j + 3 * t, rule, False)); cur = rule.rhs[3]
            assert cur == 'z'
        return mv
    sqxy = LAWRULES[-2]
    m = 3
    Xm, Ym, Zm = comb(['x'] * m), comb(['y'] * m), comb(['z'] * m)
    for nm, l, r, s, mv, doc in [
        (f"scale{m}_F_yx", T(Ym, Xm, T(Xm, Xm, 'w')), T(Xm, Xm, T(Xm, Zm, 'w')), ['y'] * m + ['x'] * (3 * m) + ['w'], scale_moves(m, 0),
         f"the clause `y.xxx ~ xxx.z` at the frame `(x^{m}, y^{m}, z^{m})`, in front of every word: each `y` passes the {m} cubes"),
        (f"scale{m}_B_yx", T(T('w', Ym, Xm), Xm, Xm), T(T('w', Xm, Xm), Xm, Zm), ['w'] + ['y'] * m + ['x'] * (3 * m), scale_moves(m, 1),
         "the same clause at that frame, behind every word"),
        (f"scale{m}_SF_x_y", combT([Xm] * 6, 'w'), combT([Ym] * 6, 'w'), ['x'] * (6 * m) + ['w'], [(6 * k, sqxy, False) for k in range(m)],
         f"the square `x^6 ~ y^6` at the frame `(x^{m}, y^{m}, z^{m})`, in front of every word: {m} squares"),
        (f"scale{m}_SB_x_y", lcomb('w', [Xm] * 6), lcomb('w', [Ym] * 6), ['w'] + ['x'] * (6 * m), [(1 + 6 * k, sqxy, False) for k in range(m)],
         "the same square at that frame, behind every word")]:
        mid, end = walk(env, s, mv)
        assert end == S(r), (nm, end, S(r))
        th.append(thm(nm, "(w : Word)", l, r, trans(env.to_comb(l), mid, back(env.to_comb(r))), LAWNAMES, doc))
    inlaw = 'tie_pbF_x' in LAWNAMES     # the law has the pull-back along a doubled letter
    if inlaw:
        l, r = T(Xm, Xm, 'u'), T(Xm, Xm, 'v')
        big = trans(back(env.to_comb(l)), P(l, r, 'h'), env.to_comb(r))
        th.append(thm_back(f"scale{m}_pbF_x", l, r, peel(big.term, 'tie_pbF_x', m, lambda k, t: combT(['x'] * (2 * k), t)), LAWNAMES,
                           f"the pull-back along the doubled `x^{m}` in front: the pull-back along the doubled `x`, {m} times"))
        flat = lambda t: trans(env.to_comb(T(t, Xm, Xm)), back(env.to_comb(lcomb(t, ['x'] * (2 * m)))))
        l, r = T('u', Xm, Xm), T('v', Xm, Xm)
        big = trans(back(flat('u')), P(l, r, 'h'), flat('v'))
        th.append(thm_back(f"scale{m}_pbB_x", l, r, peel(big.term, 'tie_pbB_x', m, lambda k, t: lcomb(t, ['x'] * (2 * k))), LAWNAMES,
                           f"the pull-back along the doubled `x^{m}` behind"))
    lawpart = f"/-! ## The lap passes each letter, and the scale 3 -/\n\nsection\n{LAW}\n\n" + "\n".join(th) + "\nend\n"
    # --- the frame behind the lap
    genv = Env({k: f"n12_{k}" for k in 'xyzXYZ'}, {k: f"n23_{k}" for k in 'xyzXYZ'})
    sq = {('x', 'y'): Rule(lapx('x'), lapx('y'), 'sqF_x_y', 'sqB_x_y'), ('y', 'z'): Rule(lapx('y'), lapx('z'), 'sqF_y_z', 'sqB_y_z')}
    ps = {U: P(comb(lapx('x') + [U]), lcomb(U, lapx('x')), f"pass_{U}") for U in 'XYZ'}
    hpass = {U: P(comb(lapx('x') + [U]), comb([U] + lapx('x')), None) for U in 'XYZ'}
    for U in 'XYZ':   # the passing as a tie of two right combs
        hpass[U] = trans(ps[U], genv.to_comb(ps[U].rhs))
    cl = Rule(['Y', 'X', 'X', 'X'], ['X', 'X', 'X', 'Z'], 'cl_F', 'cl_B')
    sqfr = Rule(['X'] * 6, ['Y'] * 6, 'sqfr_F', 'sqfr_B')
    Xp, Yp, Zp = comb(lapx('x') + ['X']), comb(lapx('y') + ['Y']), comb(lapx('z') + ['Z'])
    names = (['tie_refl', 'tie_meet', 'tie_cong'] + [f"n12_{k}" for k in 'xyzXYZ'] + [f"n23_{k}" for k in 'xyzXYZ']
             + ['sqF_x_y', 'sqF_y_z', 'sqB_x_y', 'sqB_y_z', 'pass_X', 'pass_Y', 'pass_Z', 'cl_F', 'cl_B', 'sqfr_F', 'sqfr_B'])
    hy = "\n".join([f"  (n12_{k} : {n12s(k)})" for k in 'xyzXYZ'] + [f"  (n23_{k} : {n23s(k)})" for k in 'xyzXYZ']
        + [f"  (sqF_{p}_{q} : {all_w('w', combT(lapx(p), 'w'), combT(lapx(q), 'w'))})" for p, q in ('xy', 'yz')]
        + [f"  (sqB_{p}_{q} : {all_w('w', lcomb('w', lapx(p)), lcomb('w', lapx(q)))})" for p, q in ('xy', 'yz')]
        + [f"  (pass_{U} : R {L(ps[U].lhs)} {L(ps[U].rhs)})" for U in 'XYZ']
        + [f"  (cl_F : {all_w('w', combT(cl.lhs, 'w'), combT(cl.rhs, 'w'))})",
           f"  (cl_B : {all_w('w', lcomb('w', cl.lhs), lcomb('w', cl.rhs))})",
           f"  (sqfr_F : {all_w('w', combT(sqfr.lhs, 'w'), combT(sqfr.rhs, 'w'))})",
           f"  (sqfr_B : {all_w('w', lcomb('w', sqfr.lhs), lcomb('w', sqfr.rhs))})"])
    def clause_moves(o):
        """from Y' X' X' X' to X' X' X' Z', the string starting at place o"""
        mv = [(o, sq[('x', 'y')], True), (o, hpass['Y'], False)]
        for k in range(3):                                   # the three X to the front, behind Y
            mv += [(o + 7 + 7 * k - 6 * j, hpass['X'], False) for j in range(k + 2)]
        mv.append((o, cl, False))
        mv += [(o + 3 + 6 * j, hpass['Z'], True) for j in range(4)]
        for k in (2, 1, 0):                                  # each X back behind its lap
            mv += [(o + k + 6 * j, hpass['X'], True) for j in range(k + 1)]
        mv += [(o + 21, sq[('x', 'y')], False), (o + 21, sq[('y', 'z')], False)]
        return mv
    def square_moves(o):
        """from X'^6 to Y'^6, the string starting at place o"""
        mv = []
        for k in range(6):
            mv += [(o + k + 6 * j, hpass['X'], False) for j in range(k, -1, -1)]
        mv.append((o, sqfr, False))
        for k in range(5, -1, -1):
            mv += [(o + k + 6 * j, hpass['Y'], True) for j in range(k + 1)]
        mv += [(o + 7 * k, sq[('x', 'y')], False) for k in range(6)]
        return mv
    gt = []
    for nm, l, r, s, mv, doc in [
        ('lapstep_F', T(Yp, Xp, T(Xp, Xp, 'w')), T(Xp, Xp, T(Xp, Zp, 'w')), S(Yp) + S(Xp) * 3 + ['w'], clause_moves(0),
         "the clause `Y X X X ~ X X X Z` of the frame `(X, Y, Z)`, in front of every word, holds at the frame `(x^6 X, y^6 Y, z^6 Z)`"),
        ('lapstep_B', T(T('w', Yp, Xp), Xp, Xp), T(T('w', Xp, Xp), Xp, Zp), ['w'] + S(Yp) + S(Xp) * 3, clause_moves(1),
         "the same clause behind every word"),
        ('lapstep_SF', combT([Xp] * 6, 'w'), combT([Yp] * 6, 'w'), S(Xp) * 6 + ['w'], square_moves(0),
         "the square `X^6 ~ Y^6` of the frame, in front of every word, holds at the frame behind the lap"),
        ('lapstep_SB', lcomb('w', [Xp] * 6), lcomb('w', [Yp] * 6), ['w'] + S(Xp) * 6, square_moves(1),
         "the same square behind every word")]:
        mid, end = walk(genv, s, mv)
        assert end == S(r), (nm, end, S(r))
        gt.append(thm(nm, "(w : Word)", l, r, trans(genv.to_comb(l), mid, back(genv.to_comb(r))), names, doc))
    if inlaw:
        pbnames = ['pbF_x', 'pbB_x', 'pbfr_F', 'pbfr_B']; names = names + pbnames
        hy += ("\n  (pbF_x : ∀ {u v : Word}, R (Word.tri x x u) (Word.tri x x v) → R u v)"
               "\n  (pbB_x : ∀ {u v : Word}, R (Word.tri u x x) (Word.tri v x x) → R u v)"
               "\n  (pbfr_F : ∀ {u v : Word}, R (Word.tri X X u) (Word.tri X X v) → R u v)"
               "\n  (pbfr_B : ∀ {u v : Word}, R (Word.tri u X X) (Word.tri v X X) → R u v)")
        def front(t):   # x^6 X x^6 X t to x^12 X X t: the second lap passes the first X
            mid, end = walk(genv, S(Xp) * 2 + [t], [(6, hpass['X'], True)])
            assert end == ['x'] * 12 + ['X', 'X', t]
            return trans(genv.to_comb(T(Xp, Xp, t)), mid)
        l, r = T(Xp, Xp, 'u'), T(Xp, Xp, 'v')
        big = trans(back(front('u')), P(l, r, 'h'), front('v'))
        term = peel(big.term, 'pbF_x', 6, lambda k, t: combT(['x'] * (2 * k), T('X', 'X', t)))
        gt.append(thm_back('lapstep_pbF', l, r, f"(pbfr_F {term})", names,
                           "the pull-back along the doubled word `X` of the frame, in front, holds along the doubled `x^6 X`: the second lap passes the first `X`, the pull-back along the doubled `x` takes the two laps off, and the frame's own takes `X X` off"))
        def behind(t):  # t x^6 X x^6 X to t X X x^12: each X passes the laps in front of it
            mid, end = walk(genv, [t] + S(Xp) * 2, [(8, hpass['X'], False), (1, hpass['X'], False), (2, hpass['X'], False)])
            assert end == [t, 'X', 'X'] + ['x'] * 12
            return trans(genv.to_comb(T(t, Xp, Xp)), mid, back(genv.to_comb(lcomb(t, ['X', 'X'] + ['x'] * 12))))
        l, r = T('u', Xp, Xp), T('v', Xp, Xp)
        big = trans(back(behind('u')), P(l, r, 'h'), behind('v'))
        term = peel(big.term, 'pbB_x', 6, lambda k, t: lcomb(T(t, 'X', 'X'), ['x'] * (2 * k)))
        gt.append(thm_back('lapstep_pbB', l, r, f"(pbfr_B {term})", names, "the same pull-back behind"))
    genpart = f"""/-! ## A law carried at a frame is carried at that frame behind the lap

`X`, `Y`, `Z` are any three words that the lap `x^6` passes (`pass_*`: the lap in front of the word tied to the lap
behind it), at which a cube clause and the square hold, in front of every word and behind it. Then the clause and
the square hold at the frame `(x^6 X, y^6 Y, z^6 Z)`. The six clauses are this one at the six orders of the frame,
and the three squares this one at its pairs.""" + ("""

The pull-back is carried too: with the pull-back along the doubled `x` and along the doubled `X`, in front and
behind, the pull-back holds along the doubled `x^6 X` (`lapstep_pbF`, `lapstep_pbB`).""" if inlaw else "") + f""" -/

section lapstep
variable {{x y z X Y Z : Word}} {{R : Word → Word → Prop}}
{FORM}
{hy}

""" + "\n".join(gt) + "\nend lapstep\n"
    # --- the scale 7, by application
    X7, Y7, Z7 = comb(['x'] * 7), comb(['y'] * 7), comb(['z'] * 7)
    at = {'tie_refl': 'tie_refl', 'tie_meet': 'tie_meet', 'tie_cong': 'tie_cong', 'sqF_x_y': 'tie_SF_x_y', 'sqF_y_z': 'tie_SF_y_z',
          'sqB_x_y': 'tie_SB_x_y', 'sqB_y_z': 'tie_SB_y_z', 'cl_F': 'tie_F_yxxx', 'cl_B': 'tie_B_yxxx', 'sqfr_F': 'tie_SF_x_y', 'sqfr_B': 'tie_SB_x_y'}
    for k in 'xyz':
        at[f"n12_{k}"] = at[f"n12_{k.upper()}"] = f"tie_N12_{k}"; at[f"n23_{k}"] = at[f"n23_{k.upper()}"] = f"tie_N23_{k}"
        at[f"pass_{k.upper()}"] = call(f"lap_passes_x{k}")
    ap = []
    for nm, src_, l, r, doc in [
        ('scale7_F_yx', 'lapstep_F', T(Y7, X7, T(X7, X7, 'w')), T(X7, X7, T(X7, Z7, 'w')), "the clause `y.xxx ~ xxx.z` at the frame `(x^7, y^7, z^7)`, in front of every word"),
        ('scale7_B_yx', 'lapstep_B', T(T('w', Y7, X7), X7, X7), T(T('w', X7, X7), X7, Z7), "the same clause at that frame, behind every word"),
        ('scale7_SF_x_y', 'lapstep_SF', combT([X7] * 6, 'w'), combT([Y7] * 6, 'w'), "the square `x^6 ~ y^6` at the frame `(x^7, y^7, z^7)`, in front of every word"),
        ('scale7_SB_x_y', 'lapstep_SB', lcomb('w', [X7] * 6), lcomb('w', [Y7] * 6), "the same square at that frame, behind every word")]:
        fr = "(X := x) (Y := y)" + (" (Z := z)" if 'pass_Z' in USED[src_] else "")
        term = f"{src_} {fr} {' '.join(at[k] for k in USED[src_])} w"
        ap.append(thm(nm, "(w : Word)", l, r, P(l, r, term), LAWNAMES, doc + f": `{src_}` at the letters, one application"))
    if inlaw:
        at.update({'pbF_x': 'tie_pbF_x', 'pbB_x': 'tie_pbB_x', 'pbfr_F': 'tie_pbF_x', 'pbfr_B': 'tie_pbB_x'})
        for nm, src_, l, r, doc in [
            ('scale7_pbF_x', 'lapstep_pbF', T(X7, X7, 'u'), T(X7, X7, 'v'), "the pull-back along the doubled `x^7` in front"),
            ('scale7_pbB_x', 'lapstep_pbB', T('u', X7, X7), T('v', X7, X7), "the pull-back along the doubled `x^7` behind")]:
            ap.append(thm_back(nm, l, r, f"{src_} (X := x) {' '.join(at[k] for k in USED[src_])} h", LAWNAMES,
                               doc + f": `{src_}` at the letters, one application"))
    appart = f"/-! ## The scale 7: the frame of the letters behind the lap -/\n\nsection\n{LAW}\n\n" + "\n".join(ap) + "\nend\n\nend Tristar3\n"
    FILES['NativeScale.lean'] = header(['NativeSteps'], "The frame behind the lap: the scale maps at the odd counts, step by step",
        "In place of \"at every odd `m` the scale `a -> a^m` carries every relation of the law\", read in the model. The\n"
        "kernel holds the frame `(x^5, y^5, z^5)` (`lv5F_*`, `lv5B_*`, `lv5S_*`, `lv5SB_*`). Here is the step from `m` to\n"
        "`m + 6`, at any frame: a clause and a square of a frame `(X, Y, Z)` that the lap passes hold at the frame\n"
        "`(x^6 X, y^6 Y, z^6 Z)`. From the letters it gives `m = 7`, written out below (`scale7_*`); from `x^5` it gives\n"
        "`m = 11`, and so on, one application at each written count. The scale 3, the frame of the cubes, is written\n"
        "by the schema of the article's proof, each letter passing the `m` cubes (`scale3_*`); the generator writes that\n"
        "chain at any odd `m`. The closure over every odd `m` is not stated.\n\n"
        + ("The law's pull-back along a doubled letter goes with them: along the doubled `x^3` it is the pull-back along\n"
           "the doubled `x` three times (`scale3_pbF_x`, `scale3_pbB_x`; the kernel has `x^5` as `pbF5_*`, `pbB5_*`), and\n"
           "the step from `m` to `m + 6` carries it (`lapstep_pbF`, `lapstep_pbB`, and `scale7_pbF_x`, `scale7_pbB_x` by one\n"
           "application). The clauses behind and the squares at the letters are the kernel's theorems `tie_B_*`,\n"
           "`tie_SF_*`, `tie_SB_*`.\n\n" if 'tie_pbF_x' in LAWNAMES else "") +
        "| theorem | what |\n|---|---|\n"
        "| `lap_passes_<a><b>` | the lap `a^6` in front of the letter `b` is tied to the lap behind it |\n"        "| `scale3_F_yx`, `scale3_B_yx`, `scale3_SF_x_y`, `scale3_SB_x_y` | the clause and the square at the frame `(x^3, y^3, z^3)` |\n"
        "| `lapstep_F`, `lapstep_B` | the clause of a frame at that frame behind the lap, in front of every word and behind it |\n"
        "| `lapstep_SF`, `lapstep_SB` | the square of a frame at that frame behind the lap |\n"
        "| `scale7_F_yx`, `scale7_B_yx`, `scale7_SF_x_y`, `scale7_SB_x_y` | the steps applied at the letters |\n"
        + ("| `scale3_pbF_x`, `scale3_pbB_x`, `lapstep_pbF`, `lapstep_pbB`, `scale7_pbF_x`, `scale7_pbB_x` | the pull-back along a doubled word of the frame, in front and behind |\n" if 'tie_pbF_x' in LAWNAMES else "") + "\n"
        "Under `prelude`: no inductive type declared, no recursor named, no `Eq`, `Or`, `And`, `Exists`, no axiom.") + "\n" + lawpart + "\n" + genpart + "\n" + appart

def sibling(name):
    """the script `name.py` beside this one, run from its source alone, with `g` set to this module: no bytecode is read
    or written, and nothing is looked up on a path"""
    path = os.path.join(HERE, name + '.py')
    mod = types.ModuleType(name); mod.__file__ = path; mod.g = sys.modules[__name__]
    exec(compile(open(path, encoding='utf-8').read(), path, 'exec'), mod.__dict__)
    return mod

def main():
    steps(); merge(); readback(); scale(); loads()
    static = ['nest12_tri', 'nest23_tri', 'lap_passes_act']
    allnames = static + sorted(USED)
    # the files written by the scripts beside this one, each run with `g` set to this module, after the files above;
    # each read as source by its path (`sibling`), so no bytecode cache of it (`__pycache__/`) is loaded in its place
    for part in ('gen_period', 'gen_frame7', 'gen_selfsim', 'gen_one', 'gen_out', 'gen_braid'):
        allnames += sibling(part).THEOREMS
    FILES['Axioms.lean'] = ("module\n\n" + "".join(f"import all {m}\n" for m in MODULES) + "open Tristar3\n"
                            + "".join(f"#print axioms {n}\n" for n in allnames))
    bad = 0
    for f, text in FILES.items():
        path = os.path.join(HERE, f)
        text = OV['over_var'](text)
        if '--check' in sys.argv:
            if not os.path.exists(path) or open(path, encoding='utf-8').read() != text: print('DIFFERS', f); bad = 1
        else:
            open(path, 'w', encoding='utf-8').write(text)
    print(f"{len(allnames)} theorems in {len(FILES) - 1} files" + ('' if not bad else ' (check failed)'))
    sys.exit(bad)

if __name__ == '__main__': main()
