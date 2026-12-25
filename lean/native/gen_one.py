"""Writes `NativeOneAction.lean`: closed ties and derived rules of the kernel's law that the one-action picture uses.
Run by `gen.py`, which sets `g` to itself before this file runs; it is no script of its own. It reads
`ternary/Q6.lean` for the kernel's theorems it cites, and finds its chains with `one_engine.py`, read from its source
by `gen.py`.

The law is the kernel's (Prelude3 at the Q6 side): its form, the six nestings at a letter, the six
clauses in front and the six pull-backs along a doubled letter.  The file imports the kernel's Q6 and cites
its theorems (the clauses behind, the square).  Statements:

* undo2_ab, undo2B_ab, odnu2_ab: the string `a b` followed by itself read backwards with every letter to the fifth
  is two laps, written `x^12`, in front of every word and behind it, and preceded by it, in front;
* undo3_r, odnu3_r: the same for the 27 rows of three letters, three laps, written `x^18`, in front;
  at `x x` and `x x x` both sides are one word;
* pbF2_ab, pbB2_ab: the pull-back along the context `[a b _]` or `[_ a b]`, two different letters at the
  self-dual place and one dual place of the act, a derived rule;
* screw3_ab: the string `a^3 b a^3` is a lap followed by the image of `b` under the twist that keeps `a`.

The chains are found on strings (`one_engine.py`) and written step by step; every re-bracketing is a sequence of
nestings at letters, written by the deterministic procedure below.  Nothing found here is trusted: Lean checks
every term.
"""
import os, re

E = g.sibling('one_engine')
globals().update({k: v for k, v in vars(E).items() if not k.startswith('_') and k != 'g'})

E.RULE_ORDER[:] = (["tie_refl", "tie_meet", "tie_cong"]
                   + ["tie_N12_" + a for a in "xyz"] + ["tie_N23_" + a for a in "xyz"]
                   + ["tie_F_yxxx", "tie_F_zxxx", "tie_F_xyyy", "tie_F_zyyy", "tie_F_xzzz", "tie_F_yzzz"]
                   + ["tie_pbF_" + a for a in "xyz"] + ["tie_pbB_" + a for a in "xyz"])
T = lambda *a: tuple(a)


def third(a, b):
    return ({"x", "y", "z"} - {a, b}).pop()


# ------------------------------------------------------------------ the kernel's theorems, read from Q6.lean

def parse_tree(s):
    toks = re.findall(r"\(|\)|[A-Za-z_.0-9']+", s)
    pos = 0

    def term():
        nonlocal pos
        t = toks[pos]
        if t == "(":
            pos += 1
            assert toks[pos] == "Word.tri", toks[pos]
            pos += 1
            a, b, c = term(), term(), term()
            assert toks[pos] == ")"
            pos += 1
            return (a, b, c)
        pos += 1
        return t

    out = []
    while pos < len(toks):
        out.append(term())
    return out


src = open(os.path.join(g.KERNEL, "Q6.lean"), encoding="utf-8").read()
KERNEL = {}
for m in re.finditer(r"include ([^\n]*) in\n(?:/--.*?-/\n)?theorem (\w+)((?: \([wW] : Word\))?) :\n\s+R (.*?)\n\s+(.*?) :=\n",
                     src, flags=re.S):
    deps, name, binder, l, r = m.groups()
    if not binder:
        continue
    var = "W" if "W" in binder else "w"
    lhs, rhs = parse_tree(l)[0], parse_tree(r)[0]
    th = Thm.__new__(Thm)
    th.name, th.deps, th.binders, th.lhs, th.rhs = name, tuple(deps.split()), [binder.strip()], lhs, rhs
    KERNEL[name] = (th, var)
for name, deps in (("tie_back", "tie_refl tie_meet"), ("tie_trans", "tie_refl tie_meet")):
    th = Thm.__new__(Thm)
    th.name, th.deps = name, tuple(deps.split())
    E.THMS[name] = th
CITED = ["tie_B_yxxx", "tie_B_zxxx", "tie_B_xyyy", "tie_B_zyyy", "tie_B_xzzz", "tie_B_yzzz",
         "tie_SF_x_y", "tie_SF_y_z", "tie_SF_x_z", "tie_SB_x_y", "tie_SB_y_z", "tie_SB_x_z"]
db = []
for b, a in (("y", "x"), ("z", "x"), ("x", "y"), ("z", "y"), ("x", "z"), ("y", "z")):
    c = third(a, b)
    db.append(entry_of("tie_F_%s%s" % (b, a * 3), ["w"], T(b, a, T(a, a, "w")), T(a, a, T(a, c, "w"))))
for name in CITED:
    th, var = KERNEL[name]
    E.THMS[name] = th
    db.append(entry_of(name, [var], th.lhs, th.rhs))
KERNEL_NAMES = set(E.THMS)

# ------------------------------------------------------------------ re-bracketing, deterministic


def n12(c, a, b, d, e):
    if not (is_leaf(c) and c in "xyz"):
        raise ValueError("a nesting at a word that is no letter: %s" % lean(c))
    term, deps = E.nrule("N12", c, (a, b, d, e))
    return P(((a, b, c), d, e), (a, (b, c, d), e), term, deps)


def n23(c, a, b, d, e):
    if not (is_leaf(c) and c in "xyz"):
        raise ValueError("a nesting at a word that is no letter: %s" % lean(c))
    term, deps = E.nrule("N23", c, (a, b, d, e))
    return P((a, (b, c, d), e), (a, b, (c, d, e)), term, deps)


def lift(a, b, c, d, e):
    return trans(n12(c, a, b, d, e), n23(c, a, b, d, e))


def app_tree(S, q, Rr):
    if is_leaf(S):
        return (S, q, Rr)
    return (S[0], S[1], app_tree(S[2], q, Rr))


def G(Pw, a, S, q, Rr):
    """[[Pw a S] q Rr] ~ [Pw a App(S, q, Rr)], S a right comb"""
    if is_leaf(S):
        return lift(Pw, a, S, q, Rr)
    s1, s2, S2 = S
    p1 = at(((Pw, a, S), q, Rr), (0,), back(lift(Pw, a, s1, s2, S2)))
    p2 = G((Pw, a, s1), s2, S2, q, Rr)
    X = app_tree(S2, q, Rr)
    p3 = lift(Pw, a, s1, s2, X)
    return trans(trans(p1, p2), p3)


def flatB(a, B, C):
    """[a B C] ~ the comb of a, the leaves of B, then C; B a right comb, C a right comb"""
    if is_leaf(B):
        return refl((a, B, C))
    b1, b2, B2 = B
    p = n23(b2, a, b1, B2, C)
    q = flatB(b2, B2, C)
    return trans(p, at((a, b1, (b2, B2, C)), (2,), q))


def to_right(t):
    """t ~ comb(leaves(t))"""
    if is_leaf(t):
        return refl(t)
    A, B, C = t
    cur = t
    steps = []
    for i, child in enumerate((A, B, C)):
        p = to_right(child)
        if p.lhs != p.rhs:
            steps.append(at(cur, (i,), p))
            cur = put(cur, (i,), p.rhs)
    Ac, Bc, Cc = cur
    if is_leaf(Ac):
        p = flatB(Ac, Bc, Cc)
        if p.lhs != p.rhs:
            steps.append(p)
            cur = p.rhs
    else:
        a1, a2, A2 = Ac
        p = G(a1, a2, A2, Bc, Cc)
        steps.append(p)
        cur = p.rhs
        path = ()
        node = cur
        k = (size(Ac) - 1) // 2
        path = (2,) * k
        last = get(cur, path)
        q = flatB(last[0], last[1], last[2])
        if q.lhs != q.rhs:
            steps.append(at(cur, path, q))
            cur = put(cur, path, q.rhs)
    assert cur == comb(leaves(t)), (lean(cur), lean(comb(leaves(t))))
    return chain(steps, t)


def rebracket(t1, t2):
    assert leaves(t1) == leaves(t2), (leaves(t1), leaves(t2))
    if t1 == t2:
        return refl(t1)
    return trans(to_right(t1), back(to_right(t2)))


def rebracket_to(t, off, sub):
    if find_sub(t, off, sub) is not None:
        return refl(t), t, find_sub(t, off, sub)
    ls = leaves(t)
    n = size(sub)
    assert ls[off:off + n] == leaves(sub)
    HOLE = "<sub>"
    seq = ls[:off] + (HOLE,) + ls[off + n:]
    target = subst(comb(seq), {HOLE: sub})
    try:
        p = rebracket(t, target)
    except ValueError:
        return None
    return p, target, find_sub(target, off, sub)


E.rebracket = rebracket
E.rebracket_to = rebracket_to

# ------------------------------------------------------------------ the statements

texts = []


def raw(name, deps, text):
    th = Thm.__new__(Thm)
    th.name, th.deps = name, tuple(r for r in E.RULE_ORDER if r in deps)
    E.THMS[name] = th
    texts.append("include " + " ".join(th.deps) + " in\n" + text + "\n")


def emit(name, binders, lhs, rhs, proof, doc=""):
    th = add(name, binders, lhs, rhs, proof, doc)
    texts.append(theorem_text(th))
    return th


def need(p, what):
    if p is None:
        raise SystemExit("NOT FOUND: " + what)
    return p


CD = {"tie_refl", "tie_cong"}
raw("tie_c1", CD, "theorem tie_c1 (c v : Word) {u u' : Word} (h : R u u') : R (Word.tri u c v) (Word.tri u' c v) :=\n  tie_cong h (tie_refl c) (tie_refl v)")
raw("tie_c2", CD, "theorem tie_c2 (u v : Word) {c c' : Word} (h : R c c') : R (Word.tri u c v) (Word.tri u c' v) :=\n  tie_cong (tie_refl u) h (tie_refl v)")
raw("tie_c3", CD, "theorem tie_c3 (u c : Word) {v v' : Word} (h : R v v') : R (Word.tri u c v) (Word.tri u c v') :=\n  tie_cong (tie_refl u) (tie_refl c) h")


STATED = {}


def step(name, binders, params, l, r, doc):
    """a member of a family; where both sides are one word, or the statement is an earlier member's, its doc says so"""
    p = need(prove(l, r, db, [], 0), name)
    if l == r:
        doc += ";\nhere both sides are one word, and the tie is reflexivity"
    if (l, r) in STATED:
        doc += ", the same statement as `%s`" % STATED[(l, r)]
    STATED.setdefault((l, r), name)
    emit(name, binders, l, r, p, doc)


def inst(name, lhs, rhs, var, val):
    term, deps = call(name, val)
    return P(subst(lhs, {var: val}), subst(rhs, {var: val}), term, deps)


LET3 = "xyz"
W1 = ["(w : Word)"]

# the string of two letters and itself read backwards with every letter to the fifth: two laps
for a in LET3:
    for b in LET3:
        ab, ba5 = [a, b], [b] * 5 + [a] * 5
        lap2 = ["x"] * 12
        # in front of every word
        l, r = comb(ab + ba5 + ["w"]), comb(lap2 + ["w"])
        step("undo2_%s%s" % (a, b), W1, ["w"], l, r,
             "`%s%s.%s^5%s^5.w ~ x^12.w`: the string `%s %s`, then itself read backwards to the fifth, is two laps"
             % (a, b, b, a, a, b))
        l2, r2 = comb(ba5 + ab + ["w"]), comb(lap2 + ["w"])
        step("odnu2_%s%s" % (a, b), W1, ["w"], l2, r2,
             "`%s^5%s^5.%s%s.w ~ x^12.w`: the same with the reverse in front" % (b, a, a, b))
        # behind every word
        l3, r3 = lcomb(["w"] + ab + ba5), lcomb(["w"] + lap2)
        step("undo2B_%s%s" % (a, b), W1, ["w"], l3, r3,
             "`w.%s%s.%s^5%s^5 ~ w.x^12`: behind every word" % (a, b, b, a))
        if a != b:
            # the pull-back along the context [a b _], in front
            pairs = [(b, b), (b, b), (b, a), (a, a), (a, a)]
            p = P((a, b, "u"), (a, b, "v"), "h", ())
            for (l1, l2_) in reversed(pairs):
                term, deps = call("tie_c3", l1, l2_, p.term)
                p = P((l1, l2_, p.lhs), (l1, l2_, p.rhs), term, set(deps) | p.deps)
            pu = inst("odnu2_%s%s" % (a, b), l2, r2, "w", "u")
            pv = inst("odnu2_%s%s" % (a, b), l2, r2, "w", "v")
            q = trans(back(pu), trans(p, pv))
            q = pull(q, [("F", "x")] * 6)
            emit("pbF2_%s%s" % (a, b),
                 ["{u v : Word}", "(h : R %s %s)" % (lean((a, b, "u")), lean((a, b, "v")))], "u", "v", q,
                 "the pull-back along `[%s %s _]`, two different letters at the first and the self-dual place: "
                 "a derived rule" % (a, b))
            # behind
            p = P(("u", a, b), ("v", a, b), "h", ())
            for (l1, l2_) in pairs:
                term, deps = call("tie_c1", l1, l2_, p.term)
                p = P((p.lhs, l1, l2_), (p.rhs, l1, l2_), term, set(deps) | p.deps)
            pu = inst("undo2B_%s%s" % (a, b), l3, r3, "w", "u")
            pv = inst("undo2B_%s%s" % (a, b), l3, r3, "w", "v")
            q = trans(back(pu), trans(p, pv))
            q = pull(q, [("B", "x")] * 6)
            emit("pbB2_%s%s" % (a, b),
                 ["{u v : Word}", "(h : R %s %s)" % (lean(("u", a, b)), lean(("v", a, b)))], "u", "v", q,
                 "the pull-back along `[_ %s %s]`, two different letters at the self-dual and the last place: "
                 "a derived rule" % (a, b))

# the 27 rows of three letters: three laps
for a in LET3:
    for b in LET3:
        for c in LET3:
            row, rev = [a, b, c], [c] * 5 + [b] * 5 + [a] * 5
            lap3 = ["x"] * 18
            step("undo3_%s%s%s" % (a, b, c), W1, ["w"], comb(row + rev + ["w"]), comb(lap3 + ["w"]),
                 "`%s%s%s.%s^5%s^5%s^5.w ~ x^18.w`: the row, then itself read backwards to the fifth, is three laps" % (a, b, c, c, b, a))
            step("odnu3_%s%s%s" % (a, b, c), W1, ["w"], comb(rev + row + ["w"]), comb(lap3 + ["w"]),
                 "`%s^5%s^5%s^5.%s%s%s.w ~ x^18.w`" % (c, b, a, a, b, c))

# the screw: the string a^3 b a^3 is a lap followed by the image of b under the twist that keeps a
for a in LET3:
    for b in LET3:
        if a == b:
            continue
        c = third(a, b)
        l = comb([a] * 6 + [c, "p", "w"])
        r = comb([a] * 3 + [b] + [a] * 3 + ["p", "w"])
        step("screw3_%s%s" % (a, b), ["(p w : Word)"], ["p", "w"], l, r,
             "`%s^6.%s ~ %s^3.%s.%s^3` in front of two words: the string `%s^3 %s %s^3` is a lap followed by `%s`,\n"
             "the image of `%s` under the twist that keeps `%s`" % (a, c, a, b, a, a, b, a, c, b, a))

HEAD = """module

prelude
public import Q6

/-!
# Closed ties and derived rules read by the one-action picture

Over the kernel's `Q6`, whose law is in `Prelude3`: the ties that the one-action reading of the law uses. That
reading reads the law as one action of period six, the lap, and one exchange; it is a reading, and these ties are
what the law proves of it. The rules used are the kernel's own lines: the form (`tie_refl`, `tie_meet`,
`tie_cong`), the six nestings at a letter, the six clauses in front of every word and the six pull-backs along a
doubled letter. Nothing here is assumed.

* `undo2_ab`, `undo2B_ab`: the string `a b` followed by itself read backwards with every letter to the fifth is two
  laps, written at `x` as `x^12`, in front of every word and behind it; `odnu2_ab`: preceded by it, in front.
* `undo3_r`, `odnu3_r`: the same for the 27 rows of three letters, three laps, `x^18`, in front of every word.
* At `x x` and at `x x x` both sides are one word, and those members are reflexivity. At a doubled or tripled letter
  `a`, `odnu2_aa` and `odnu3_aaa` state the same as `undo2_aa` and `undo3_aaa`. All are stated as members of their
  families.
* `pbF2_ab`, `pbB2_ab`: the pull-back along the context `[a b _]` in front and `[_ a b]` behind, two different
  letters at the self-dual place and one dual place of the act: derived rules, each with one premise, a tie of the
  same relation.
* `screw3_ab`: the string `a^3 b a^3` is a lap followed by the image of `b` under the twist that keeps `a`.

Each proof is a chain of single steps found on strings by `one_engine.py` and written step by step; each
re-bracketing is a sequence of nestings at letters. Each tie says that its pair holds, and no more.

Under `prelude`: no inductive type declared, no recursor named, no `Eq`, `Or`, `And`, `Exists`, no axiom.
-/

public section

namespace Tristar3.One

section
variable {x y z : Word} {R : Word → Word → Prop}
  (tie_refl : ∀ (w : Word), R w w)
  (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
  (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (Word.tri u c v) (Word.tri u' c' v'))
  (tie_N12_x : ∀ (a b d e : Word), R (Word.tri (Word.tri a b x) d e) (Word.tri a (Word.tri b x d) e))
  (tie_N12_y : ∀ (a b d e : Word), R (Word.tri (Word.tri a b y) d e) (Word.tri a (Word.tri b y d) e))
  (tie_N12_z : ∀ (a b d e : Word), R (Word.tri (Word.tri a b z) d e) (Word.tri a (Word.tri b z d) e))
  (tie_N23_x : ∀ (a b d e : Word), R (Word.tri a (Word.tri b x d) e) (Word.tri a b (Word.tri x d e)))
  (tie_N23_y : ∀ (a b d e : Word), R (Word.tri a (Word.tri b y d) e) (Word.tri a b (Word.tri y d e)))
  (tie_N23_z : ∀ (a b d e : Word), R (Word.tri a (Word.tri b z d) e) (Word.tri a b (Word.tri z d e)))
  (tie_F_yxxx : ∀ (w : Word), R (Word.tri y x (Word.tri x x w)) (Word.tri x x (Word.tri x z w)))
  (tie_F_zxxx : ∀ (w : Word), R (Word.tri z x (Word.tri x x w)) (Word.tri x x (Word.tri x y w)))
  (tie_F_xyyy : ∀ (w : Word), R (Word.tri x y (Word.tri y y w)) (Word.tri y y (Word.tri y z w)))
  (tie_F_zyyy : ∀ (w : Word), R (Word.tri z y (Word.tri y y w)) (Word.tri y y (Word.tri y x w)))
  (tie_F_xzzz : ∀ (w : Word), R (Word.tri x z (Word.tri z z w)) (Word.tri z z (Word.tri z y w)))
  (tie_F_yzzz : ∀ (w : Word), R (Word.tri y z (Word.tri z z w)) (Word.tri z z (Word.tri z x w)))
  (tie_pbF_x : ∀ {u v : Word}, R (Word.tri x x u) (Word.tri x x v) → R u v)
  (tie_pbF_y : ∀ {u v : Word}, R (Word.tri y y u) (Word.tri y y v) → R u v)
  (tie_pbF_z : ∀ {u v : Word}, R (Word.tri z z u) (Word.tri z z v) → R u v)
  (tie_pbB_x : ∀ {u v : Word}, R (Word.tri u x x) (Word.tri v x x) → R u v)
  (tie_pbB_y : ∀ {u v : Word}, R (Word.tri u y y) (Word.tri v y y) → R u v)
  (tie_pbB_z : ∀ {u v : Word}, R (Word.tri u z z) (Word.tri v z z) → R u v)

"""
mine = [n for n in E.THMS if n not in KERNEL_NAMES]
g.FILES['NativeOneAction.lean'] = HEAD + "\n".join(texts) + "\nend\n\nend Tristar3.One\n"
THEOREMS = ['One.' + n for n in mine]
