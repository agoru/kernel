#!/usr/bin/env python3
"""Writes `NativeFrame7.lean`, at the kernel's law. Run by `gen.py`, which sets `g` to itself before this file runs; it is
no script of its own.

* `frame7_F_<b><aaa>`, `frame7_pbF_<a>`, `frame7_pbB_<a>`: the frame `a -> a^7`, each rule image by one application of
  `lapstep_*` at the frame of the letters, relabelled.
* `read49_F_yx`: `scale7_F_yx` read at that frame, one instantiation: the clause at `x^49`, not `x^13`.
* `step13_F_yx`: `lapstep_F` at the frame `x^7`, a second application: the clause at `x^13`.
* `pass_lapped`: the lap passes `x^6 X` when it passes `X`, one step.

That the copy `a -> a^p` with its pull-back does not follow from the law is a fact of a model (the count modulo `p`),
not proved here.
"""
import os, re

T, L, S, P, comb, combT, lcomb = g.T, g.L, g.S, g.P, g.comb, g.combT, g.lcomb
refl, back, trans, cong, push, Env, walk, third = g.refl, g.back, g.trans, g.cong, g.push, g.Env, g.walk, g.third

NUSED = {}
for f in ('NativeSteps.lean', 'NativeScale.lean'):
    for m in re.finditer(r"^include ([^\n]*) in\n(?:/--(?:.|\n)*?-/\n)?theorem ([\w']+)", g.FILES[f], re.M):
        NUSED[m.group(2)] = m.group(1).split()
def ncall(name, at=None):
    args = NUSED[name] if at is None else [at[k] for k in NUSED[name]]
    return f"({name} {' '.join(args)})"
kcall = g.kcall
USED = {}
def thm(name, binders, concl, term, doc):
    USED[name] = g.used_in(term, g.LAWNAMES)
    return f"include {' '.join(USED[name])} in\n/-- {doc} -/\ntheorem {name}{binders} :\n    {concl} :=\n  {term}\n"
def mycall(name): return f"({name} {' '.join(USED[name])})"

env = g.lawenv()
lap = lambda a: [a] * 6
out = []
# ---- the frame a -> a^7: the six front clauses, the pull-backs in front and behind at each letter
for a in 'xyz':
    for b in 'xyz':
        if a == b: continue
        c = third(a, b)
        at = {'tie_refl': 'tie_refl', 'tie_meet': 'tie_meet', 'tie_cong': 'tie_cong',
              'n12_x': f'tie_N12_{a}', 'n12_y': f'tie_N12_{b}', 'n12_z': f'tie_N12_{c}', 'n12_X': f'tie_N12_{a}',
              'n12_Y': f'tie_N12_{b}', 'n12_Z': f'tie_N12_{c}', 'n23_x': f'tie_N23_{a}', 'n23_y': f'tie_N23_{b}',
              'n23_z': f'tie_N23_{c}', 'n23_X': f'tie_N23_{a}', 'n23_Y': f'tie_N23_{b}', 'n23_Z': f'tie_N23_{c}',
              'sqF_x_y': kcall(f'tie_SF_{a}_{b}'), 'sqF_y_z': kcall(f'tie_SF_{b}_{c}'),
              'sqB_x_y': kcall(f'tie_SB_{a}_{b}'), 'sqB_y_z': kcall(f'tie_SB_{b}_{c}'),
              'pass_X': ncall(f'lap_passes_{a}{a}'), 'pass_Y': ncall(f'lap_passes_{a}{b}'), 'pass_Z': ncall(f'lap_passes_{a}{c}'),
              'cl_F': f'tie_F_{b}{a * 3}'}
        A7, B7, C7 = comb([a] * 7), comb([b] * 7), comb([c] * 7)
        term = (f"(lapstep_F (x := {a}) (y := {b}) (z := {c}) (X := {a}) (Y := {b}) (Z := {c}) "
                f"{' '.join(at[k] for k in NUSED['lapstep_F'])} w)")
        out.append(thm(f"frame7_F_{b}{a * 3}", " (w : Word)", f"R {L(T(B7, A7, T(A7, A7, 'w')))}\n      {L(T(A7, A7, T(A7, C7, 'w')))}",
                       g.lawsub(term), f"the clause `{b}.{a * 3} ~ {a * 3}.{c}` at the frame `a -> a^7`: `lapstep_F` at the letters, relabelled"))
for a in 'xyz':
    A7 = comb([a] * 7)
    for side, rule, lhs, rhs in [('F', 'tie_pbF', T(A7, A7, 'u'), T(A7, A7, 'v')), ('B', 'tie_pbB', T('u', A7, A7), T('v', A7, A7))]:
        at = {'tie_refl': 'tie_refl', 'tie_meet': 'tie_meet', 'tie_cong': 'tie_cong', 'n12_x': f'tie_N12_{a}', 'n12_X': f'tie_N12_{a}',
              'n23_x': f'tie_N23_{a}', 'n23_X': f'tie_N23_{a}', 'pass_X': ncall(f'lap_passes_{a}{a}'),
              f'pb{side}_x': f'{rule}_{a}', f'pbfr_{side}': f'{rule}_{a}'}
        term = f"(lapstep_pb{side} (x := {a}) (X := {a}) {' '.join(at[k] for k in NUSED[f'lapstep_pb{side}'])} h)"
        nm = f"frame7_pb{side}_{a}"
        USED[nm] = g.used_in(g.lawsub(term), g.LAWNAMES)
        out.append(f"include {' '.join(USED[nm])} in\n/-- the pull-back along the doubled `{a}^7` {'in front' if side == 'F' else 'behind'}: `lapstep_pb{side}` at the letters -/\n"
                   f"theorem {nm} {{u v : Word}} (h : R {L(lhs)} {L(rhs)}) :\n    R u v :=\n  {g.lawsub(term)}\n")

# ---- reading scale7_F_yx at the frame a -> a^7
def subst(t, m):
    return m.get(t, t) if g.sym(t) else T(subst(t[1], m), subst(t[2], m), subst(t[3], m))
X7, Y7, Z7 = comb(['x'] * 7), comb(['y'] * 7), comb(['z'] * 7)
fr = {'x': X7, 'y': Y7, 'z': Z7}
at = {'tie_refl': 'tie_refl', 'tie_meet': 'tie_meet', 'tie_cong': 'tie_cong'}
for k, W in fr.items():
    at[f'tie_N12_{k}'] = env.a12(W); at[f'tie_N23_{k}'] = env.a23(W)
    at[f'tie_pbF_{k}'] = mycall(f'frame7_pbF_{k}'); at[f'tie_pbB_{k}'] = mycall(f'frame7_pbB_{k}')
for a in 'xyz':
    for b in 'xyz':
        if a != b: at[f'tie_F_{b}{a * 3}'] = mycall(f'frame7_F_{b}{a * 3}')
used7 = g.KUSED.get('scale7_F_yx') or NUSED['scale7_F_yx']
term = f"(scale7_F_yx (x := {L(X7)}) (y := {L(Y7)}) (z := {L(Z7)}) {' '.join(at[k] for k in used7)} w)"
l7, r7 = T(Y7, X7, T(X7, X7, 'w')), T(X7, X7, T(X7, Z7, 'w'))
out.append(thm("read49_F_yx", " (w : Word)", f"R {L(subst(l7, fr))}\n      {L(subst(r7, fr))}", g.lawsub(term),
               "`scale7_F_yx` read at the frame `a -> a^7`, one instantiation: the clause at the frame `(x^49, y^49, z^49)`; a reading multiplies the count"))

# ---- the lap step at the frame x^7: the clause at x^13
def pass_letter(W, b):
    """x^6 W ~ W x^6 for W = b^7: the lap passes each of its letters"""
    h = P(comb(lap('x') + [b]), lcomb(b, lap('x')), ncall(f'lap_passes_x{b}'))
    h = trans(h, env.to_comb(h.rhs))
    s = lap('x') + S(W)
    mid, end = walk(env, s, [(i, h, False) for i in range(7)])
    assert end == S(W) + lap('x')
    lhs, rhs = comb(lap('x') + [W]), lcomb(W, lap('x'))
    return trans(env.to_comb(lhs), mid, back(env.to_comb(rhs)))
at2 = {'tie_refl': 'tie_refl', 'tie_meet': 'tie_meet', 'tie_cong': 'tie_cong',
       'n12_x': 'tie_N12_x', 'n12_y': 'tie_N12_y', 'n12_z': 'tie_N12_z', 'n23_x': 'tie_N23_x', 'n23_y': 'tie_N23_y', 'n23_z': 'tie_N23_z',
       'n12_X': env.a12(X7), 'n12_Y': env.a12(Y7), 'n12_Z': env.a12(Z7), 'n23_X': env.a23(X7), 'n23_Y': env.a23(Y7), 'n23_Z': env.a23(Z7),
       'sqF_x_y': kcall('tie_SF_x_y'), 'sqF_y_z': kcall('tie_SF_y_z'), 'sqB_x_y': kcall('tie_SB_x_y'), 'sqB_y_z': kcall('tie_SB_y_z'),
       'pass_X': g.prove(env, comb(lap('x') + [X7]), lcomb(X7, lap('x')), []).term,
       'pass_Y': pass_letter(Y7, 'y').term, 'pass_Z': pass_letter(Z7, 'z').term, 'cl_F': ncall('scale7_F_yx')}
term = (f"(lapstep_F (X := {L(X7)}) (Y := {L(Y7)}) (Z := {L(Z7)}) {' '.join(at2[k] for k in NUSED['lapstep_F'])} w)")
X13, Y13, Z13 = comb(lap('x') + [X7]), comb(lap('y') + [Y7]), comb(lap('z') + [Z7])
out.append(thm("step13_F_yx", " (w : Word)", f"R {L(T(Y13, X13, T(X13, X13, 'w')))}\n      {L(T(X13, X13, T(X13, Z13, 'w')))}",
               g.lawsub(term), "`lapstep_F` at the frame `(x^7, y^7, z^7)`, a second application: the clause at the frame `(x^13, y^13, z^13)`"))
lawpart = "section\n" + g.LAW + "\n\n" + "\n".join(out) + "\nend\n"

# ---- the lap passes x^6 X when it passes X
genv = Env({k: f"n12_{k}" for k in 'xX'}, {k: f"n23_{k}" for k in 'xX'})
hX = trans(P(comb(lap('x') + ['X']), lcomb('X', lap('x')), 'pass_X'), genv.to_comb(lcomb('X', lap('x'))))
Xp = comb(lap('x') + ['X'])
mid, end = walk(genv, lap('x') + S(Xp), [(6, hX, False)])
assert end == lap('x') + ['X'] + lap('x')
pl = trans(genv.to_comb(comb(lap('x') + [Xp])), mid, back(genv.to_comb(lcomb(Xp, lap('x')))))
passpart = f"""section passlap
variable {{x X : Word}} {{R : Word → Word → Prop}}
{g.FORM}
  (n12_x : {g.n12s('x')})
  (n12_X : {g.n12s('X')})
  (n23_x : {g.n23s('x')})
  (n23_X : {g.n23s('X')})
  (pass_X : R {L(comb(lap('x') + ['X']))} {L(lcomb('X', lap('x')))})

include tie_refl tie_meet tie_cong {' '.join(g.used_in(pl.term, ['n12_x', 'n12_X', 'n23_x', 'n23_X', 'pass_X']))} in
/-- the lap passes `x^6 X` when it passes `X`: with `nest12_tri`, `nest23_tri` at `x^6 X`, the hypotheses of
`lapstep_*` at the frame behind the lap are met from those at the frame -/
theorem pass_lapped :
    R {L(comb(lap('x') + [Xp]))}
      {L(lcomb(Xp, lap('x')))} :=
  {pl.term}

end passlap
"""
head = g.header(['NativeScale'], "The frame `a -> a^7`: a reading multiplies the count, the lap's step adds 6",
    "Each clause and each pull-back of the law at the frame `(x^7, y^7, z^7)`, six of each, is one application of the\n"
    "lap's step at the frame of the letters (`frame7_F_*`, `frame7_pbF_*`, `frame7_pbB_*`). The nesting there comes from the\n"
    "lift, inside `read49_F_yx` and `step13_F_yx`. So the law's 21 rules hold at that frame, and a theorem of the law\n"
    "read there reads the count times seven (`NativeSelfSim`); the lap's step adds six.\n\n"
    "Under `prelude`: no inductive type declared, no recursor named, no `Eq`, `Or`, `And`, `Exists`, no axiom.")
g.FILES['NativeFrame7.lean'] = head + "\n" + lawpart + "\n" + passpart + "\nend Tristar3\n"
THEOREMS = list(USED) + ['pass_lapped']
