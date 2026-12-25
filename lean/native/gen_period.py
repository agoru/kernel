#!/usr/bin/env python3
"""Writes `NativePeriod.lean`: the lap's step two-way, a rule at a tied parameter, the tower as a lap step, in the
kernel's form, from the chain machinery of `gen.py`. Run by `gen.py`, which sets `g` to itself before this file runs;
it is no script of its own. Each theorem is a bare relation `R`, Horn rules as hypotheses, a frame of word variables;
no definition, no recursor, no axiom.

1. The way back (the period is two-way): from a clause, a square and a pull-back of the frame behind the lap,
   the same at the frame (`lapback_*`), the converse of `lapstep_*`.
2. The parameter only matters up to a tie: each rule at a word parameter holds at a tied parameter (`*_of_tied`).
3. The tower step is the lap step with the lap replaced by the square of the frame's word: `X X` passes the loads
   (`square_passes_*`), and the act at `[X X X]` is the act at `X` behind `X X` (`tower_act_front` read so).
4. The tower's levels `x^9`, `x^27` are the cube behind one and four laps (`tower9_lap`, `tower27_lap`).
"""
import os

T, L, S, P, comb, combT, lcomb = g.T, g.L, g.S, g.P, g.comb, g.combT, g.lcomb
refl, back, trans, cong, push, Rule, Env, walk = g.refl, g.back, g.trans, g.cong, g.push, g.Rule, g.Env, g.walk
FORM, n12s, n23s, all_w = g.FORM, g.n12s, g.n23s, g.all_w

USED = {}
def used_in(term, names): return g.used_in(term, names)
def thm(name, binders, concl, term, names, doc):
    USED[name] = used_in(term, names)
    return f"include {' '.join(USED[name])} in\n/-- {doc} -/\ntheorem {name} {binders} :\n    {concl} :=\n  {term}\n"

lapx = lambda a: [a] * 6
genv = Env({k: f"n12_{k}" for k in 'xyzXYZ'}, {k: f"n23_{k}" for k in 'xyzXYZ'})
sq = {('x', 'y'): Rule(lapx('x'), lapx('y'), 'sqF_x_y', 'sqB_x_y'), ('y', 'z'): Rule(lapx('y'), lapx('z'), 'sqF_y_z', 'sqB_y_z')}
hpass = {U: trans(P(comb(lapx('x') + [U]), lcomb(U, lapx('x')), f"pass_{U}"), genv.to_comb(lcomb(U, lapx('x')))) for U in 'XYZ'}
Xp, Yp, Zp = comb(lapx('x') + ['X']), comb(lapx('y') + ['Y']), comb(lapx('z') + ['Z'])

def normalize(s, front=True):
    """moves that take every lap block of s to the front (or the end), each y^6, z^6 made x^6 by the square"""
    s, mv = list(s), []
    def do(i, r, rev):
        nonlocal s
        mv.append((i, r, rev))
        if isinstance(r, Rule):
            src, dst = (r.rhs, r.lhs) if rev else (r.lhs, r.rhs)
        else:
            src, dst = (S(r.rhs), S(r.lhs)) if rev else (S(r.lhs), S(r.rhs))
        assert s[i:i + len(src)] == src, (i, s[i:i + len(src)], src)
        s = s[:i] + dst + s[i + len(src):]
    changed = True
    while changed:
        changed = False
        for i in range(len(s) - 5):
            if s[i:i + 6] == lapx('z'): do(i, sq[('y', 'z')], True); changed = True; break
            if s[i:i + 6] == lapx('y'): do(i, sq[('x', 'y')], True); changed = True; break
        if changed: continue
        for i in range(len(s) - 6):
            if front and s[i] in 'XYZ' and s[i + 1:i + 7] == lapx('x'):
                do(i, hpass[s[i]], True); changed = True; break
            if not front and s[i:i + 6] == lapx('x') and s[i + 6] in 'XYZ':
                do(i, hpass[s[i + 6]], False); changed = True; break
    return mv, s

NAMES = (['tie_refl', 'tie_meet', 'tie_cong'] + [f"n12_{k}" for k in 'xyzXYZ'] + [f"n23_{k}" for k in 'xyzXYZ']
         + ['sqF_x_y', 'sqF_y_z', 'sqB_x_y', 'sqB_y_z', 'pass_X', 'pass_Y', 'pass_Z', 'pbF_x', 'pbB_x',
            'clL_F', 'clL_B', 'sqL_F', 'sqL_B', 'pbL_F', 'pbL_B'])
HY = "\n".join([f"  (n12_{k} : {n12s(k)})" for k in 'xyzXYZ'] + [f"  (n23_{k} : {n23s(k)})" for k in 'xyzXYZ']
    + [f"  (sqF_{p}_{q} : {all_w('w', combT(lapx(p), 'w'), combT(lapx(q), 'w'))})" for p, q in ('xy', 'yz')]
    + [f"  (sqB_{p}_{q} : {all_w('w', lcomb('w', lapx(p)), lcomb('w', lapx(q)))})" for p, q in ('xy', 'yz')]
    + [f"  (pass_{U} : R {L(comb(lapx('x') + [U]))} {L(lcomb(U, lapx('x')))})" for U in 'XYZ']
    + ["  (pbF_x : ∀ {u v : Word}, R (Word.tri x x u) (Word.tri x x v) → R u v)",
       "  (pbB_x : ∀ {u v : Word}, R (Word.tri u x x) (Word.tri v x x) → R u v)",
       f"  (clL_F : {all_w('w', T(Yp, Xp, T(Xp, Xp, 'w')), T(Xp, Xp, T(Xp, Zp, 'w')))})",
       f"  (clL_B : {all_w('w', T(T('w', Yp, Xp), Xp, Xp), T(T('w', Xp, Xp), Xp, Zp))})",
       f"  (sqL_F : {all_w('w', combT([Xp] * 6, 'w'), combT([Yp] * 6, 'w'))})",
       f"  (sqL_B : {all_w('w', lcomb('w', [Xp] * 6), lcomb('w', [Yp] * 6))})",
       f"  (pbL_F : ∀ {{u v : Word}}, R {L(T(Xp, Xp, 'u'))} {L(T(Xp, Xp, 'v'))} → R u v)",
       f"  (pbL_B : ∀ {{u v : Word}}, R {L(T('u', Xp, Xp))} {L(T('v', Xp, Xp))} → R u v)"])

def lapback(name, hyp_name, lhsL, rhsL, lhs, rhs, front, doc):
    """from the rule at the frame behind the lap at `w` (hyp_name w), the rule at the frame: every lap to one end,
    then the pull-back along the doubled x, once per pair of x"""
    mvl, sl = normalize(S(lhsL), front); mvr, sr = normalize(S(rhsL), front)
    n = sum(1 for c in sl if c == 'x')
    assert n == sum(1 for c in sr if c == 'x') and n % 2 == 0
    if front:
        assert sl == ['x'] * n + S(lhs) and sr == ['x'] * n + S(rhs), (sl, sr)
        bigl, bigr = combT(['x'] * n, lhs), combT(['x'] * n, rhs)
    else:
        assert sl == S(lhs) + ['x'] * n and sr == S(rhs) + ['x'] * n, (sl, sr)
        bigl, bigr = lcomb(lhs, ['x'] * n), lcomb(rhs, ['x'] * n)
    pl, _ = walk(genv, S(lhsL), mvl); pr, _ = walk(genv, S(rhsL), mvr)
    hyp = P(lhsL, rhsL, f"({hyp_name} w)")
    big = trans(genv.to_comb(bigl), back(pl), back(genv.to_comb(lhsL)), hyp, genv.to_comb(rhsL), pr, back(genv.to_comb(bigr)))
    assert big.lhs == bigl and big.rhs == bigr
    term, rule = big.term, ('pbF_x' if front else 'pbB_x')
    for k in range(n // 2 - 1, -1, -1):
        at = (lambda t: combT(['x'] * (2 * k), t)) if front else (lambda t: lcomb(t, ['x'] * (2 * k)))
        term = f"({rule} (u := {L(at(lhs))}) (v := {L(at(rhs))}) {term})"
    return thm(name, "(w : Word)", f"R {L(lhs)}\n      {L(rhs)}", g.lawsub(term), NAMES, doc), n // 2

out = []
cl = (T('Y', 'X', T('X', 'X', 'w')), T('X', 'X', T('X', 'Z', 'w')))
clb = (T(T('w', 'Y', 'X'), 'X', 'X'), T(T('w', 'X', 'X'), 'X', 'Z'))
sqf = (combT(['X'] * 6, 'w'), combT(['Y'] * 6, 'w'))
sqb = (lcomb('w', ['X'] * 6), lcomb('w', ['Y'] * 6))
counts = {}
for nm, hn, lL, rL, l, r, fr, doc in [
    ('lapback_F', 'clL_F', T(Yp, Xp, T(Xp, Xp, 'w')), T(Xp, Xp, T(Xp, Zp, 'w')), *cl, True,
     "the clause of the frame behind the lap, in front of every word, gives the clause of the frame: the converse of `lapstep_F`"),
    ('lapback_B', 'clL_B', T(T('w', Yp, Xp), Xp, Xp), T(T('w', Xp, Xp), Xp, Zp), *clb, False,
     "the same behind every word: the converse of `lapstep_B`"),
    ('lapback_SF', 'sqL_F', combT([Xp] * 6, 'w'), combT([Yp] * 6, 'w'), *sqf, True,
     "the square of the frame behind the lap gives the square of the frame: the converse of `lapstep_SF`"),
    ('lapback_SB', 'sqL_B', lcomb('w', [Xp] * 6), lcomb('w', [Yp] * 6), *sqb, False,
     "the same behind every word: the converse of `lapstep_SB`")]:
    t, k = lapback(nm, hn, lL, rL, l, r, fr, doc); out.append(t); counts[nm] = k

# the pull-back of the frame from the pull-back of the frame behind the lap: push both sides by x^12, take the
# second lap back behind the first X, then the pull-back behind the lap
def pb_front():
    h = P(T('X', 'X', 'u'), T('X', 'X', 'v'), 'h')
    big = h
    for _ in range(6): big = push('x', 'x', big)
    # x^6 X x^6 X t  ->  x^12 X X t: the second lap passes the first X forwards (X x^6 -> x^6 X at place 7)
    def fwd(t):
        mid, end = walk(genv, S(Xp) * 2 + [t], [(6, hpass['X'], True)])
        assert end == ['x'] * 12 + ['X', 'X', t]
        return trans(genv.to_comb(T(Xp, Xp, t)), mid)     # T(Xp,Xp,t) ~ comb(x^12 X X t)
    left = combT(['x'] * 12, T('X', 'X', 'u')); right = combT(['x'] * 12, T('X', 'X', 'v'))
    assert big.lhs == left and big.rhs == right
    chain = trans(fwd('u'), big, back(fwd('v')))
    return f"(pbL_F {chain.term})"
def pb_behind():
    h = P(T('u', 'X', 'X'), T('v', 'X', 'X'), 'h')
    def fwd(t):    # t x^6 X x^6 X  ->  t X X x^12: each X passes the laps in front of it
        mid, end = walk(genv, [t] + S(Xp) * 2, [(8, hpass['X'], False), (1, hpass['X'], False), (2, hpass['X'], False)])
        assert end == [t, 'X', 'X'] + ['x'] * 12
        return trans(genv.to_comb(T(t, Xp, Xp)), mid, back(genv.to_comb(lcomb(T(t, 'X', 'X'), ['x'] * 12))))
    big = h
    for _ in range(6): big = cong(big, refl('x'), refl('x'))
    chain = trans(fwd('u'), big, back(fwd('v')))
    return f"(pbL_B {chain.term})"
for nm, term, hl, hr, doc in [
    ('lapback_pbF', pb_front(), T('X', 'X', 'u'), T('X', 'X', 'v'),
     "the pull-back along the doubled `x^6 X` gives the pull-back along the doubled `X`: the converse of `lapstep_pbF`"),
    ('lapback_pbB', pb_behind(), T('u', 'X', 'X'), T('v', 'X', 'X'), "the same behind: the converse of `lapstep_pbB`")]:
    USED[nm] = used_in(term, NAMES)
    out.append(f"include {' '.join(USED[nm])} in\n/-- {doc} -/\ntheorem {nm} {{u v : Word}} (h : R {L(hl)} {L(hr)}) :\n    R u v :=\n  {term}\n")

lapsec = f"""/-! ## 1. The way back: the frame behind the lap gives the frame

The converse of `lapstep_*` (`NativeScale`). With the lap passing `X`, `Y`, `Z`, the squares at the letters and
the pull-back along the doubled `x`, each rule at the frame `(x^6 X, y^6 Y, z^6 Z)` gives the same rule at `(X, Y, Z)`:
the laps are taken to one end and pulled back ({counts['lapback_F']} times for the clause, {counts['lapback_SF']} for the square). With
`lapstep_*` the rules at the frame and at the frame behind the lap give each other: the step from `m` to `m + 6` is
two-way. -/

section lapback
variable {{x y z X Y Z : Word}} {{R : Word → Word → Prop}}
{FORM}
{HY}

""" + "\n".join(out) + "\nend lapback\n"

# ---------------------------------------------------------------- 2. the parameter up to a tie (by hand)
tied = r"""/-! ## 2. A rule at a word parameter holds at every tied parameter

The nesting at a word, a clause, a square and a pull-back at a frame, and the act of a word: each, at a word tied
to the parameter, gives the same at the parameter. So the parameters at which a rule holds are whole tie classes. -/

section tied
variable {R : Word → Word → Prop} {c c' X X' Y Y' Z Z' b c2 : Word}
  (tie_refl : ∀ (w : Word), R w w)
  (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
  (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (Word.tri u c v) (Word.tri u' c' v'))
  (hc : R c c') (hX : R X X') (hY : R Y Y') (hZ : R Z Z')

include tie_refl tie_meet tie_cong hc in
/-- the first nesting at `c'` gives it at `c` -/
theorem nest12_of_tied (n12' : ∀ (p q d e : Word), R (Word.tri (Word.tri p q c') d e) (Word.tri p (Word.tri q c' d) e))
    (p q d e : Word) : R (Word.tri (Word.tri p q c) d e) (Word.tri p (Word.tri q c d) e) :=
  tie_trans tie_refl tie_meet (tie_cong (tie_push tie_refl tie_cong hc) (tie_refl d) (tie_refl e))
    (tie_trans tie_refl tie_meet (n12' p q d e)
      (tie_back tie_refl tie_meet (tie_cong (tie_refl p) (tie_cong (tie_refl q) hc (tie_refl d)) (tie_refl e))))

include tie_refl tie_meet tie_cong hc in
/-- the second nesting at `c'` gives it at `c` -/
theorem nest23_of_tied (n23' : ∀ (p q d e : Word), R (Word.tri p (Word.tri q c' d) e) (Word.tri p q (Word.tri c' d e)))
    (p q d e : Word) : R (Word.tri p (Word.tri q c d) e) (Word.tri p q (Word.tri c d e)) :=
  tie_trans tie_refl tie_meet (tie_cong (tie_refl p) (tie_cong (tie_refl q) hc (tie_refl d)) (tie_refl e))
    (tie_trans tie_refl tie_meet (n23' p q d e)
      (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_cong hc (tie_refl d) (tie_refl e)))))

include tie_refl tie_meet tie_cong hX hY hZ in
/-- the clause at `(X', Y', Z')` in front of every word gives it at `(X, Y, Z)` -/
theorem clause_of_tied (cl' : ∀ (w : Word), R (Word.tri Y' X' (Word.tri X' X' w)) (Word.tri X' X' (Word.tri X' Z' w)))
    (w : Word) : R (Word.tri Y X (Word.tri X X w)) (Word.tri X X (Word.tri X Z w)) :=
  tie_trans tie_refl tie_meet (tie_cong hY hX (tie_cong hX hX (tie_refl w)))
    (tie_trans tie_refl tie_meet (cl' w)
      (tie_back tie_refl tie_meet (tie_cong hX hX (tie_cong hX hZ (tie_refl w)))))

include tie_refl tie_meet tie_cong hX hY in
/-- the square at `(X', Y')` in front of every word gives it at `(X, Y)` -/
theorem square_of_tied
    (sq' : ∀ (w : Word), R (Word.tri X' X' (Word.tri X' X' (Word.tri X' X' w))) (Word.tri Y' Y' (Word.tri Y' Y' (Word.tri Y' Y' w))))
    (w : Word) : R (Word.tri X X (Word.tri X X (Word.tri X X w))) (Word.tri Y Y (Word.tri Y Y (Word.tri Y Y w))) :=
  tie_trans tie_refl tie_meet (tie_cong hX hX (tie_cong hX hX (tie_cong hX hX (tie_refl w))))
    (tie_trans tie_refl tie_meet (sq' w)
      (tie_back tie_refl tie_meet (tie_cong hY hY (tie_cong hY hY (tie_cong hY hY (tie_refl w))))))

include tie_refl tie_meet tie_cong hX in
/-- the pull-back along the doubled `X'` gives it along the doubled `X` -/
theorem pullback_of_tied (pb' : ∀ {u v : Word}, R (Word.tri X' X' u) (Word.tri X' X' v) → R u v)
    {u v : Word} (h : R (Word.tri X X u) (Word.tri X X v)) : R u v :=
  pb' (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_cong hX hX (tie_refl u)))
    (tie_trans tie_refl tie_meet h (tie_cong hX hX (tie_refl v))))

include tie_refl tie_meet tie_cong hX in
/-- the act of `X'` (`X' b ~ c2 X'` in front of every word) gives the act of `X` -/
theorem act_of_tied (act' : ∀ (w : Word), R (Word.tri X' b w) (Word.tri c2 X' w)) (w : Word) :
    R (Word.tri X b w) (Word.tri c2 X w) :=
  tie_trans tie_refl tie_meet (tie_cong hX (tie_refl b) (tie_refl w))
    (tie_trans tie_refl tie_meet (act' w) (tie_back tie_refl tie_meet (tie_cong (tie_refl c2) hX (tie_refl w))))

end tied
"""

# ---------------------------------------------------------------- 3. the tower step is a step behind a central word
tenv = Env({k: f"n12_{k}" for k in 'Xbc'}, {k: f"n23_{k}" for k in 'Xbc'})
act = [Rule(['X', 'b'], ['c', 'X'], 'actF_b', 'actB_b'), Rule(['X', 'c'], ['b', 'X'], 'actF_c', 'actB_c')]
tnames = (['tie_refl', 'tie_meet', 'tie_cong'] + [f"n12_{k}" for k in 'Xbc'] + [f"n23_{k}" for k in 'Xbc']
          + ['actF_b', 'actF_c', 'actB_b', 'actB_c'])
thy = "\n".join([f"  (n12_{k} : {n12s(k)})" for k in 'Xbc'] + [f"  (n23_{k} : {n23s(k)})" for k in 'Xbc'] + [
    f"  (actF_b : {all_w('w', T('X', 'b', 'w'), T('c', 'X', 'w'))})",
    f"  (actF_c : {all_w('w', T('X', 'c', 'w'), T('b', 'X', 'w'))})",
    f"  (actB_b : {all_w('w', T('w', 'X', 'b'), T('w', 'c', 'X'))})",
    f"  (actB_c : {all_w('w', T('w', 'X', 'c'), T('w', 'b', 'X'))})"])
tw = []
for nm, l, r, doc in [
    ('square_passes_b', T('X', 'X', T('b', 'u', 'w')), T('b', 'X', T('X', 'u', 'w')), "`X X b ~ b X X`: the square of a word that exchanges `b` and `c` passes `b`"),
    ('square_passes_c', T('X', 'X', T('c', 'u', 'w')), T('c', 'X', T('X', 'u', 'w')), "`X X c ~ c X X`: the same at `c`")]:
    tw.append(thm(nm, "(u w : Word)", f"R {L(l)}\n      {L(r)}", g.prove(tenv, l, r, act).term, tnames, doc))
towsec = f"""/-! ## 3. The tower's step is a step behind a central word

A word `X` that exchanges `b` and `c` (`X b ~ c X`, `X c ~ b X`, in front and behind) has a square `X X` that passes
`b` and `c`. So `[X X X] = (X X) X` is `X` behind a word that passes the loads, as `x^6 X` is in `lapstep_*`: the
tower's step (`tower_act_*`) is the lap's step with the lap replaced by `X X`. At `X = x^(3^k)` that word is the lap
to the power `3^(k-1)`. -/

section towerlap
variable {{R : Word → Word → Prop}} {{X b c : Word}}
{FORM}
{thy}

""" + "\n".join(tw) + "\nend towerlap\n"

# ---------------------------------------------------------------- 4. the tower's levels are lap translates of the cube
xenv = Env({'x': 'n12_x'}, {'x': 'n23_x'})
X3 = T('x', 'x', 'x'); X9 = T(X3, X3, X3); X27 = T(X9, X9, X9)
xnames = ['tie_refl', 'tie_meet', 'tie_cong', 'n12_x', 'n23_x']
tl = []
for nm, l, r, doc in [
    ('tower9_lap', X9, combT(['x'] * 6, X3), "the tower's level 2, `[X X X]` at `X = x^3`, is the cube behind one lap"),
    ('tower27_lap', X27, combT(['x'] * 24, X3), "the tower's level 3 is the cube behind four laps")]:
    tl.append(thm(nm, "", f"R {L(l)}\n      {L(r)}", g.prove(xenv, l, r, []).term, xnames, doc))
toweq = f"""/-! ## 4. The tower's levels are the cube behind laps

The words `x^9` and `x^27` of the tower are tied, by the nesting at `x` alone, to `x^3` behind one lap and behind four
laps. With section 2, a rule at the tower's level 2 or 3 is the rule at the frame `x^3` behind one or four laps,
`3^k - 1` over 2 at `k = 1, 2`. Only these two levels are written: the other levels are not stated. -/

section towerlevels
variable {{x : Word}} {{R : Word → Word → Prop}}
{FORM}
  (n12_x : {n12s('x')})
  (n23_x : {n23s('x')})

""" + "\n".join(tl) + "\nend towerlevels\n"

head = g.header(['NativeScale'], "The 3 and the 8: the way back of the lap's step, the parameter up to a tie, the tower as a lap step",
    "The scale family of steps (`lapstep_*`, `tower_act_*`) read for its period: the lap's step goes both ways, a rule at\n"
    "a parameter holds at every tied parameter, and the tower's step is the lap's step behind the square of the frame's\n"
    "word. The closure at every level is not stated: it is the recursor.\n\n"
    "Under `prelude`: no inductive type declared, no recursor named, no `Eq`, `Or`, `And`, `Exists`, no axiom.")
text = head + "\n" + lapsec + "\n" + tied + "\n" + towsec + "\n" + toweq + "\nend Tristar3\n"
g.FILES['NativePeriod.lean'] = text
THEOREMS = list(USED) + ['nest12_of_tied', 'nest23_of_tied', 'clause_of_tied', 'square_of_tied', 'pullback_of_tied', 'act_of_tied']
