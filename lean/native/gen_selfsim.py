#!/usr/bin/env python3
"""Writes `NativeSelfSim.lean`: the scale schema read as self-similarity (kernel form). Run by `gen.py`, which sets `g`
to itself before this file runs; it is no script of its own. It reads `NativeFrame7.lean`, as `gen_frame7.py` wrote it,
for the rules each `frame7_*` theorem includes.

One frame, the law at the frame `F^7 = (x^7, y^7, z^7)`, each a theorem whose only hypotheses are the law's 21 rules
at `(x, y, z)`:
* `read7_B_yxxx`, `read7_SF_x_y`: Q6's clause behind and square, cited at `F^7`, their rules given by `frame7_*` and the
  nesting at the written word `x^7`;
* `frame7_f5_tied_x`: `x^7` written with `x^5` at each letter is tied to `[X X [X X X]]`, `X = x^7`, by the nesting;
* `frame49_F_yxxx`: `frame7_F_yxxx` cited at its own image `F^7`: the clause at `F^49`.

The image of a written word under a relabelling or under `a -> a^5` is a written word, the letters replaced: notation,
with no relation and nothing to state.

Two frames for one relation:
* `twoframe_ties_yx`: the law at `(x, y, z)` and the clause `tie_F_yxxx` at the frame `(x, x, z)` tie `y` to `x`.
"""
import os, re

T, L, S, P, comb, lcomb = g.T, g.L, g.S, g.P, g.comb, g.lcomb
refl, back, trans = g.refl, g.back, g.trans

F7USED = {}
for m in re.finditer(r"^include ([^\n]*) in\n(?:/--(?:.|\n)*?-/\n)?theorem ([\w']+)",
                     g.FILES['NativeFrame7.lean'], re.M):
    F7USED[m.group(2)] = m.group(1).split()
F7TEXT = g.FILES['NativeFrame7.lean']
KTEXT = "".join(open(os.path.join(g.KERNEL, f), encoding='utf-8').read()
                for f in sorted(os.listdir(g.KERNEL)) if f.endswith('.lean'))

def ordered(names): return [n for n in g.LAWNAMES if n in names]
def f7call(name): return f"({name} {' '.join(ordered(F7USED[name]))})"
USED = {}
def mycall(name): return f"({name} {' '.join(ordered(USED[name]))})"

def stmt(text, name):
    """the binders and the statement of a theorem, as its source writes them"""
    m = re.search(r"^theorem %s((?: \([^)]*\)| \{[^}]*\})*) :\n((?:.|\n)*?) :=\n" % re.escape(name), text, re.M)
    return m.group(1), m.group(2)
def subst_text(s, fr):
    return re.sub(r"(?<![\w.'])([xyz])(?![\w'])", lambda m: L(fr[m.group(1)]), s)
def binder_vars(b): return re.findall(r"[({](\w+(?: \w+)*) :", b)

def subst(t, m): return m.get(t, t) if g.sym(t) else T(subst(t[1], m), subst(t[2], m), subst(t[3], m))
X7, Y7, Z7 = comb(['x'] * 7), comb(['y'] * 7), comb(['z'] * 7)
F7 = {'x': X7, 'y': Y7, 'z': Z7}
env = g.lawenv()

out = []
def thm(name, binders, concl, term, doc):
    USED[name] = g.used_in(term, g.LAWNAMES)
    out.append(f"include {' '.join(ordered(USED[name]))} in\n/-- {doc} -/\ntheorem {name}{binders} :\n    {concl} :=\n  {term}\n")

# ---- x^7 written with x^5 at each letter
X5 = comb(['x'] * 5)
act7 = subst(X7, {'x': X5})
want7 = T(X7, X7, T(X7, X7, X7))
assert act7 != want7 and S(act7) == S(want7)
p = trans(env.to_comb(act7), back(env.to_comb(want7)))
thm("frame7_f5_tied_x", "", f"R {L(act7)}\n      {L(want7)}", p.term,
    "`x^7` written with `x^5` at each letter, the word `a -> a^5` writes at `x^7`, is tied to `[X X [X X X]]` with "
    "`X = x^7` by the nesting at `x` alone: the two are one string and two writings")

# ---- a theorem of the kernel cited at the frame F^7: its rules from frame7_* and the nesting at the word x^7
def at7():
    at = {'tie_refl': 'tie_refl', 'tie_meet': 'tie_meet', 'tie_cong': 'tie_cong'}
    for k, W in F7.items():
        at[f'tie_N12_{k}'] = env.a12(W); at[f'tie_N23_{k}'] = env.a23(W)
        at[f'tie_pbF_{k}'] = f7call(f'frame7_pbF_{k}'); at[f'tie_pbB_{k}'] = f7call(f'frame7_pbB_{k}')
    for a in 'xyz':
        for b in 'xyz':
            if a != b: at[f'tie_F_{b}{a * 3}'] = f7call(f'frame7_F_{b}{a * 3}')
    return at
AT7 = at7()
def cite7(src, name, used, newname, doc):
    b, s = stmt(src, name)
    args = " ".join(AT7[k] for k in ordered(used))
    vs = " ".join(v for grp in binder_vars(b) for v in grp.split())
    term = f"({name} (x := {L(X7)}) (y := {L(Y7)}) (z := {L(Z7)}) {args} {vs})"
    thm(newname, b, subst_text(s.strip(), F7), term, doc)

cite7(KTEXT, 'tie_B_yxxx', g.KUSED['tie_B_yxxx'], 'read7_B_yxxx',
      "Q6's clause behind, `w.y.xxx ~ w.xxx.z`, cited at the frame `F^7`: a frame instance, its rules there given by the "
      "law at `(x, y, z)`")
cite7(KTEXT, 'tie_SF_x_y', g.KUSED['tie_SF_x_y'], 'read7_SF_x_y',
      "Q6's square in front, `x^6 ~ y^6`, cited at the frame `F^7`: `x^42 ~ y^42` in front of every word")
cite7(F7TEXT, 'frame7_F_yxxx', F7USED['frame7_F_yxxx'], 'frame49_F_yxxx',
      "`frame7_F_yxxx` cited at its own image `F^7`: the clause at `F^49`. The step from a frame to `F^7` is one theorem "
      "at a variable frame, and it applies to its own conclusion: a reading multiplies the count")
lawpart = "section\n" + g.LAW + "\n\n" + "\n".join(out) + "\nend\n"

# ---- two frames for one relation: the clause at (x, x, z) with the law at (x, y, z)
X3 = comb(['x'] * 3)
h1 = P(T('y', 'x', T('x', 'x', X3)), T('x', 'x', T('x', 'z', X3)), f"(tie_F_yxxx {L(X3)})")
h2 = P(T('x', 'x', T('x', 'x', X3)), T('x', 'x', T('x', 'z', X3)), f"(fr_F_xxxx {L(X3)})")
h = P(h1.lhs, h2.lhs, f"(tie_meet {back(h1).term} {back(h2).term})")
assert h.lhs == comb(['y'] + ['x'] * 6) and h.rhs == comb(['x'] * 7)
L1, L2 = lcomb('y', ['x'] * 6), lcomb('x', ['x'] * 6)
p = trans(env.to_comb(L1), h, back(env.to_comb(L2)))
term = p.term
for k in (2, 1, 0):
    term = f"(tie_pbB_x (u := {L(lcomb('y', ['x'] * (2 * k)))}) (v := {L(lcomb('x', ['x'] * (2 * k)))}) {term})"
term = g.lawsub(term)
hyps = ['tie_refl', 'tie_meet', 'tie_cong'] + [f'tie_N{n}_{c}' for n in ('12', '23') for c in 'xyz'] + ['tie_F_yxxx', 'fr_F_xxxx', 'tie_pbB_x']
used2 = g.used_in(term, hyps)
twopart = f"""section twoframe
variable {{x y z : Word}} {{R : Word → Word → Prop}}
{g.FORM}
{g.nhyps('xyz')}
  (tie_F_yxxx : ∀ (w : Word), R (Word.tri y x (Word.tri x x w)) (Word.tri x x (Word.tri x z w)))
  (fr_F_xxxx : ∀ (w : Word), R (Word.tri x x (Word.tri x x w)) (Word.tri x x (Word.tri x z w)))
  (tie_pbB_x : ∀ {{u v : Word}}, R (Word.tri u x x) (Word.tri v x x) → R u v)

include {' '.join(used2)} in
/-- one relation holding the law at the frame `(x, y, z)` and the clause `tie_F_yxxx` at the frame `(x, x, z)` ties
`y` to `x`: `x.xxx.xxx ~ xxx.z.xxx ~ y.xxx.xxx`, then the pull-back along the doubled `x` behind, three times -/
theorem twoframe_ties_yx :
    R y x :=
  {term}

end twoframe
"""

head = g.header(['NativeFrame7'], "The scale schema read as self-similarity: one frame multiplies the count, two frames add",
    "A theorem whose only hypotheses are the law's 21 rules at its frame holds at the frame `(x^7, y^7, z^7)`: there the\n"
    "clauses and the pull-backs come by the lap's step (`NativeFrame7`) and the nesting by the lift. The step applies to\n"
    "its own output: one frame multiplies the count. The lap's step holds the law at two frames for one relation, and adds\n"
    "six. At the fifth powers and their fifth powers the law is `NativeEmerge`'s.\n\n"
    "The word `a -> a^5` writes at `x^7`, `x^7` with `x^5` at each letter, is tied to `[X X [X X X]]` with `X = x^7` by the\n"
    "nesting (`frame7_f5_tied_x`). The section of `twoframe_ties_yx` follows.\n\n"
    "Under `prelude`: no inductive type declared, no recursor named, no `Eq`, `Or`, `And`, `Exists`, no axiom.")
g.FILES['NativeSelfSim.lean'] = head + "\n" + lawpart + "\n" + twopart + "\nend Tristar3\n"
THEOREMS = list(USED) + ['twoframe_ties_yx']
