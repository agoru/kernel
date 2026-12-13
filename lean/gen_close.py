"""Writes ternary/Cube3.lean, ternary/Flat3.lean and ternary/Twelve3.lean: the cubes and the rows bsa, the flat
closing and the closing of twelve legs. Each proof of a tie in M = <x, y, z | yx = xz = zy> is a chain of moves found
by a breadth-first search, written out step by step and checked again by Lean.

    python3 -I lean/gen_close.py            the check, then the three files written into lean/ternary/
    python3 -I lean/gen_close.py --check    the check alone

The identities are checked first, exactly, by a union-find of the ties over all rows of the count (as checks/flat.py does),
with controls; the script stops if one fails.
A row m1 ... mn (n even) followed by a word W is the right comb [m1 m2 [m3 m4 [... [m(n-1) mn W]]]], every place read
alike, as in NF3 and Move3. Each move of a chain is one clause of
the centre tie: a front pair (tF_*) at an odd place, carried in by tpush; a back pair across two acts (tbpair, tB_*)
at an even place."""
import itertools, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import plainlib as P
from collections import deque

STAR = {'x': 'z', 'y': 'y', 'z': 'x'}
PAIRS = ('yx', 'xz', 'zy')
TIE = [('yx', 'xz'), ('xz', 'zy')]
NB = (('x', 'y', 'z'), ('y', 'z', 'x'), ('z', 'x', 'y'))   # s, a, b: a the next leg, b the one before, x -> y -> z
LAP = 'yx' * 3


# ---- the exact check: union-find over all rows of count k
def classes(k, rules):
    words = [''.join(t) for t in itertools.product('xyz', repeat=k)]
    idx = {w: i for i, w in enumerate(words)}
    par = list(range(len(words)))
    def f(i):
        while par[i] != i:
            par[i] = par[par[i]]
            i = par[i]
        return i
    for w in words:
        for l, r in rules:
            for u, v in ((l, r), (r, l)):
                i = w.find(u)
                while i >= 0:
                    a, b = f(idx[w]), f(idx[w[:i] + v + w[i + len(u):]])
                    if a != b:
                        par[a] = b
                    i = w.find(u, i + 1)
    return lambda u, v: f(idx[u]) == f(idx[v])


def check():
    ok = True
    m6, m12 = classes(6, TIE), classes(12, TIE)
    close3 = [(s * 3, b + s + a) for s, a, b in NB]
    close12 = [((b + s + a) * 2, s * 6) for s, a, b in NB]
    f6 = classes(6, TIE + close3)
    t12 = classes(12, TIE + close12)
    for s, a, b in NB:
        r = b + s + a
        res = {
            f'M: {s*3}.{r} ~ lap': m6(s * 3 + r, LAP),
            f'M: {r}.{s*3} ~ lap': m6(r + s * 3, LAP),
            f'M: {s*6}.{r*2} ~ lap^2': m12(s * 6 + r * 2, LAP * 2),
            f'M + sss~bsa: {s*6} ~ lap': f6(s * 6, LAP),
            f'M + (bsa)^2~s^6: {s*12} ~ lap^2': t12(s * 12, LAP * 2),
        }
        # controls: the other orders of the three legs of the row bsa, which M does not tie to the lap
        ctl = {f'control M: {s*3}.{q} not ~ lap': not m6(s * 3 + q, LAP)
               for q in map(''.join, itertools.permutations(r)) if q != r}
        ctl[f'control M: {s*6} not ~ lap'] = not m6(s * 6, LAP)
        ctl[f'control M: {s*12} not ~ lap^2'] = not m12(s * 12, LAP * 2)
        for k, v in {**res, **ctl}.items():
            print(('PASS ' if v else 'FAIL ') + k)
            ok = ok and v
    return ok


# ---- the chains
def moves(w):
    for i in range(len(w) - 1):
        p = w[i:i + 2]
        if p in PAIRS:
            for q in PAIRS:
                if q != p:
                    yield i, p, q, w[:i] + q + w[i + 2:]


def chain(u, v):
    prev, dq = {u: None}, deque([u])
    while dq:
        w = dq.popleft()
        if w == v:
            break
        for i, p, q, w2 in moves(w):
            if w2 not in prev:
                prev[w2] = (w, i, p, q)
                dq.append(w2)
    assert v in prev, (u, v)
    out, w = [], v
    while prev[w] is not None:
        w0, i, p, q = prev[w]
        out.append((w0, i, p, q))
        w = w0
    return out[::-1]


def comb(row, tail='W'):
    assert len(row) % 2 == 0
    t = tail
    for i in range(len(row) - 2, -1, -2):
        t = f'(Word.tri {row[i]} {row[i + 1]} {t})'
    return t


def back_comb(row, head='w'):
    """the row after a word: [w m1* [m2 m3* [... [m(n-2) m(n-1)* mn]]]]"""
    t = row[-1]
    for i in range(len(row) - 3, -1, -2):
        t = f'(Word.tri {row[i]} {row[i + 1]} {t})'
    return f'(Word.tri {head} {row[0]} {t})'


def strip(t):
    return t[1:-1] if t.startswith('(') else t


def step(i, p, q, row):
    if i % 2 == 0:
        a, b = p[0] + STAR[p[1]], q[0] + STAR[q[1]]
        t, pushes = f'(tF_{a}_{b} _)', i // 2
    else:
        a, b = STAR[p[0]] + p[1], STAR[q[0]] + q[1]
        t, pushes = f'(tbpair (tB_{a}_{b} {row[i - 1]}))', (i - 1) // 2
    for _ in range(pushes):
        t = f'(tpush {t})'
    return t


def proof(u, v):
    l, r = P.comb(list(u) + ['W']), P.comb(list(v) + ['W'])
    pf = P.proof(l, r, P.Names())
    return pf, len(chain(u, v))


def proof_old(u, v):
    terms = [step(i, p, q, w0) for (w0, i, p, q) in chain(u, v)]
    out = strip(terms[-1])
    for t in reversed(terms[:-1]):
        out = f'ttrans {t}\n    ({out})'
    return out, len(terms)


def wrapdoc(doc, width=120):
    words, lines, cur = doc.split(), [], '/--'
    for w in words:
        if len(cur) + 1 + len(w) > width:
            lines.append(cur)
            cur = w
        else:
            cur = cur + ' ' + w
    cur += ' -/'
    if len(cur) > width:
        lines.append(cur[:-3].rstrip())
        cur = '-/'
    lines.append(cur)
    return '\n'.join(lines)


def thm(name, doc, lhs, rhs, body, tie='TTie', args='(W : Word)'):
    return (f'{wrapdoc(doc)}\ntheorem {name} {args} :\n    {tie} x y z {lhs}\n      {rhs} :=\n'
            f'  {body}\n')


def prints(text):
    names = [l.split()[1] for l in text.split('\n') if l.startswith('theorem ')]
    return '\n'.join(f'#print axioms Tristar3.{n}' for n in names) + '\n'


# ---- Cube3
def cube3():
    parts, nsteps = [], {}
    for s, a, b in NB:
        r = b + s + a
        for name, row, doc in ((f'cube_row_{s}', s * 3 + r, f'`{s*3}.{r} ~ lap`: the cube of `{s}` and then the row `{r}` are the lap'),
                               (f'row_cube_{s}', r + s * 3, f'`{r}.{s*3} ~ lap`: the row `{r}` and then the cube of `{s}` are the lap')):
            pf, n = proof(row, LAP)
            nsteps[name] = n
            parts.append(thm(name, doc + ', before every word', comb(row), comb(LAP), pf))
    for s, a, b in NB:
        r = b + s + a
        name, row = f'six_rows_{s}', s * 6 + r * 2
        pf, n = proof(row, LAP * 2)
        nsteps[name] = n
        parts.append(thm(name, f'`{s*6}.{r}.{r} ~ lap.lap`: six legs `{s}` and then the row `{r}` twice are two laps, '
                         'before every word', comb(row), comb(LAP * 2), pf))
    body = '\n'.join(parts)
    head = f'''module

prelude
public import Tri3

/-!
# The cubes and the rows bsa: each completes the other to the lap

Over `Tri3`. `x`, `y`, `z` are any three words, the legs of the TriStar; at each leg `s`, `a` is the next leg and `b`
the one before, in the turn `x -> y -> z -> x`: `(s, a, b)` is `(x, y, z)`, `(y, z, x)` or `(z, x, y)`. The tie is
the centre tie `TTie x y z` alone: the rules of the positive tie with `yx ~ xz ~ zy` before every word and at the
back. Nothing is read back, and no other tie is added: no closing clause of a shell (those are `Flat3`, `Twelve3`).

**The rows.** A row of legs `m1 m2 ... mn` (`n` even) followed by a word `W` is the right comb
`[m1 m2 [m3 m4 [... [m(n-1) mn W]]]]`, every place read alike, as in `NF3` and `Move3`. So the lap
`yx.yx.yx` is `[y x [y x [y x W]]]`, as in `Tri3`. Every statement below is written out with its legs and its laps,
at each of the three legs.

**What is proved here.**
- `cube_row_x`, `cube_row_y`, `cube_row_z`: `xxx.zxy`, `yyy.xyz`, `zzz.yzx` are each the lap: the cube `sss` and then
  the row `bsa` (the leg with the two others round it, the centre `ba` with `s` put between) are three steps of the
  centre.
- `row_cube_x`, `row_cube_y`, `row_cube_z`: the same in the other order, `bsa.sss ~ lap`.
- `six_rows_x`, `six_rows_y`, `six_rows_z`: `xxxxxx.zxy.zxy`, `yyyyyy.xyz.xyz`, `zzzzzz.yzx.yzx` are each two laps.

Each proof is a chain of moves of the monoid `<x, y, z | yx = xz = zy>` (the shortest, found by a search, written
out step by step and checked here): a move at an odd place is a front clause of the centre tie carried in by
`tpush`, one at an even place a back clause across two acts (`tbpair`). The chains have
{', '.join(f'{nsteps[k]}' for k in ('cube_row_x', 'row_cube_x', 'six_rows_x'))} moves at `x`, and as many at `y` and `z`.
The identities were checked first, exactly, by a union-find of the ties over every row of 6 and of 12 legs, with the
other orders of the row `bsa` as controls (none of them is tied to the lap): `lean/gen_close.py`, which writes this
file and `Flat3`, `Twelve3`, runs that check before it writes.

That the cube of a leg alone is not the lap, and the other controls, are facts of the free model, not theorems: a
statement that two rows are not tied would be a denial.

Under `prelude`: no inductive type, no recursor, no `Eq`, `Or`, `And`, `Exists`, no axiom.
-/

@[expose] public section

namespace Tristar3

section
variable {{x y z : Word}}

'''
    return head + body + '\nend\n\nend Tristar3\n\n' + prints(body)


# ---- Flat3
RULES = '''    (∀ (w : Word), R w w) →
    (∀ {s a c : Word}, R s a → R s c → R a c) →
    (∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (Word.tri u c v) (Word.tri u' c' v')) →
    (∀ (a b c d e : Word), R (Word.tri (Word.tri a b c) d e) (Word.tri a (Word.tri b c d) e)) →
    (∀ (a b c d e : Word), R (Word.tri a (Word.tri b c d) e) (Word.tri a b (Word.tri c d e))) →
    (∀ (w : Word), R (Word.tri y x w) (Word.tri x z w)) →
    (∀ (w : Word), R (Word.tri x z w) (Word.tri z y w)) →
    (∀ (w : Word), R (Word.tri w y x) (Word.tri w x z)) →
    (∀ (w : Word), R (Word.tri w x z) (Word.tri w z y)) →
'''


def tie_file(T, p, extra, extra_names, intro):
    """the rules of a tie T with the centre tie's nine rules and the extra clauses, as theorems"""
    k = len(extra_names)
    allv = 'R r m g l e f1 f2 b1 b2 ' + ' '.join(extra_names)
    us = lambda j: ' '.join('_' if i != j else 'h' for i in range(10 + k))
    out = [f'''{wrapdoc(intro)}
def {T} (x y z : Word) (u v : Word) : Prop :=
  ∀ (R : Word → Word → Prop),
{RULES}{extra}    R u v

section
variable {{x y z : Word}}

theorem {p}refl (w : Word) : {T} x y z w w := fun _ r {' '.join('_' * 1 for _ in range(8 + k))} => r w

theorem {p}meet {{s a c : Word}} (h : {T} x y z s a) (k : {T} x y z s c) : {T} x y z a c :=
  fun {allv} =>
    m (h {allv})
      (k {allv})

theorem {p}back {{a b : Word}} (h : {T} x y z a b) : {T} x y z b a := {p}meet h ({p}refl a)

theorem {p}trans {{a b c : Word}} (h : {T} x y z a b) (k : {T} x y z b c) : {T} x y z a c := {p}meet ({p}back h) k

theorem {p}cong {{u u' c c' v v' : Word}} (hu : {T} x y z u u') (hc : {T} x y z c c') (hv : {T} x y z v v') :
    {T} x y z (Word.tri u c v) (Word.tri u' c' v') :=
  fun {allv} =>
    g (hu {allv})
      (hc {allv})
      (hv {allv})

theorem {p}N12 (a b c d e : Word) : {T} x y z (Word.tri (Word.tri a b c) d e) (Word.tri a (Word.tri b c d) e) :=
  fun {' '.join('_' for _ in range(4))} h {' '.join('_' for _ in range(5 + k))} => h a b c d e

theorem {p}N23 (a b c d e : Word) : {T} x y z (Word.tri a (Word.tri b c d) e) (Word.tri a b (Word.tri c d e)) :=
  fun {' '.join('_' for _ in range(5))} h {' '.join('_' for _ in range(4 + k))} => h a b c d e

theorem {p}lift (a b c d e : Word) : {T} x y z (Word.tri (Word.tri a b c) d e) (Word.tri a b (Word.tri c d e)) :=
  {p}trans ({p}N12 a b c d e) ({p}N23 a b c d e)

theorem {p}F1 (w : Word) : {T} x y z (Word.tri y x w) (Word.tri x z w) := fun {us(6)} => h w

theorem {p}F2 (w : Word) : {T} x y z (Word.tri x z w) (Word.tri z y w) := fun {us(7)} => h w

theorem {p}B1 (w : Word) : {T} x y z (Word.tri w y x) (Word.tri w x z) := fun {us(8)} => h w

theorem {p}B2 (w : Word) : {T} x y z (Word.tri w x z) (Word.tri w z y) := fun {us(9)} => h w

/-- the centre tie is inside `{T}` -/
theorem {p}tie {{u v : Word}} (h : TTie x y z u v) : {T} x y z u v :=
  h ({T} x y z) {p}refl {p}meet {p}cong {p}N12 {p}N23 {p}F1 {p}F2 {p}B1 {p}B2
''']
    return out, us


def flat3():
    extra = ''.join(f'    R {comb3(s*3)} {comb3(b+s+a)} →\n' for s, a, b in NB)
    names = ['cx', 'cy', 'cz']
    out, us = tie_file('FlatTie', 'f', extra, names,
                       'the centre tie of the frame `(x, y, z)` with the flat closing: at each leg `s`, the cube `sss` '
                       'is tied to the row `bsa`, `xxx ~ zxy`, `yyy ~ xyz`, `zzz ~ yzx`, each a word of three legs. The '
                       'closings are premises of the shell, clauses of this tie, not derived from the centre tie')
    body = out[0]
    for j, (s, a, b) in enumerate(NB):
        body += ('\n' + wrapdoc(f'the closing at `{s}`: `{s*3} ~ {b+s+a}`, a clause of `FlatTie`, a premise of the shell '
                 'and not derived from the centre tie') + f'\ntheorem fclose_{s} : FlatTie x y z {comb3(s*3)} '
                 f'{comb3(b+s+a)} :=\n  fun {us(10 + j)} => h\n')
    # the closing family is self-dual: the duality of the frame exchanges the closings at x and z, keeps the one at y
    body += '''
/-- the duality of the frame exchanges the two sides of the closing at `x` with those at `z`: `[x x x] <-> [z z z]` -/
theorem fclose_dual_xz : TDual x y z (Word.tri x x x) (Word.tri z z z) :=
  TDual.tri (TDual.xz x y z) (TDual.xz x y z) (TDual.xz x y z)

/-- and `[z x y] <-> [y z x]` -/
theorem fclose_dual_xz' : TDual x y z (Word.tri z x y) (Word.tri y z x) :=
  TDual.tri (TDual.zx x y z) (TDual.xz x y z) (TDual.yy x y z)

/-- the duality keeps both sides of the closing at `y`: `[y y y]` -/
theorem fclose_dual_y : TDual x y z (Word.tri y y y) (Word.tri y y y) :=
  TDual.tri (TDual.yy x y z) (TDual.yy x y z) (TDual.yy x y z)

/-- and `[x y z]` -/
theorem fclose_dual_y' : TDual x y z (Word.tri x y z) (Word.tri x y z) :=
  TDual.tri (TDual.xz x y z) (TDual.yy x y z) (TDual.zx x y z)
'''
    # x^6 ~ lap: the first cube closed to bsa, then bsa.sss ~ lap in the centre tie
    for s, a, b in NB:
        tail = comb(s * 2, 'W')            # the last two legs s s before W: [s s W]
        bodyp = (f'ftrans (fback (flift {s} {s} {s} {s} {tail}))\n'
                 f'    (ftrans (fcong fclose_{s} (frefl {s}) (frefl {tail}))\n'
                 f'    (ftrans (flift {b} {s} {a} {s} {tail})\n'
                 f'    (ftie (row_cube_{s} W))))')
        body += '\n' + thm(f'flat_{s}', f'`{s*6} ~ lap`: six legs `{s}` are the lap in the flat closing, with nothing '
                           'read back: the first cube is the row `' + b + s + a + '`, which completes the second to the '
                           'lap', comb(s * 6), comb(LAP), bodyp, tie='FlatTie')
    head = f'''module

prelude
public import Cube3

/-!
# The flat closing: three ties of three legs give six legs to the lap

Over `Tri3` and `Cube3`. At each leg `s`, with `a` the next leg and `b` the one before in the turn
`x -> y -> z -> x`, the closing ties the cube `sss` to the row `bsa`:

    xxx ~ zxy        yyy ~ xyz        zzz ~ yzx

Each side is a row of three legs, so a word: the closings are `[x x x] ~ [z x y]`, `[y y y] ~ [x y z]` and
`[z z z] ~ [y z x]`. `FlatTie x y z` is the centre
tie `TTie x y z` with these three clauses. The closings are premises of the shell: clauses of its tie, not derived from
the centre tie (that the centre tie alone does not tie `s^6` to the lap is a fact of the free model, checked by
`lean/gen_close.py`, not a theorem). It has no rule with a premise beyond the positive tie's: nothing is read back,
and no neutral is written. The congruence and the nesting tie carry the closings into every place. The duality of the frame exchanges the
closings at `x` and `z` and keeps the one at `y` (`fclose_dual_*`), so the three are one family, closed under the
duality as the centre tie is.

**What is proved here.**
- the rules of `FlatTie` as theorems, and `ftie`: the centre tie is inside it;
- `flat_x`, `flat_y`, `flat_z`: `xxxxxx ~ lap`, `yyyyyy ~ lap`, `zzzzzz ~ lap`, before every word, the lap written
  `yx.yx.yx`. The first cube is closed to the row `bsa`, and `bsa.sss` is the lap in the centre tie alone
  (`row_cube_*` of `Cube3`).

So the leg taken six times meets the lap, six legs on each side: the flat shell's tie `x^6 ~ lap`, at every leg, from
ties of three legs and with no reading back. That the closing is the screw motions of the triangular lattice at every
count is checked in the free model (`checks/flat.py`), not here.

Under `prelude`: no inductive type, no recursor, no `Eq`, `Or`, `And`, `Exists`, no axiom.
-/

@[expose] public section

namespace Tristar3

'''
    return head + body + '\nend\n\nend Tristar3\n\n' + prints(body)


LETTER = {'x': 'TDual.xz x y z', 'z': 'TDual.zx x y z', 'y': 'TDual.yy x y z'}


def dual_left(row, head="w'"):
    """the dual of the comb [m1 m2 [... [m(n-1) mn w]]], as TDual.tri writes it: a left comb, every letter dualized"""
    t = head
    for i in range(len(row) - 2, -1, -2):
        t = f'(Word.tri {t} {STAR[row[i + 1]]} {STAR[row[i]]})'
    return t


def dual_proof(row):
    parts = [f'TDual.tri ({LETTER[row[i]]}) ({LETTER[row[i + 1]]})' for i in range(0, len(row), 2)]
    out = parts[0]
    for k, q in enumerate(parts[1:], 1):
        out += '\n' + '    ' * (k + 1) + '(' + q
    return out + ' h' + ')' * (len(parts) - 1)


def comb_thm(name, row, s):
    """the dual's left comb tied by the lift to the closing after a word, at the dual leg (six legs)"""
    assert len(row) == 6
    rowd = ''.join(STAR[m] for m in reversed(row))
    a, b, c, d, e, f = rowd
    doc = (f'read by the lift, that row is the {"first" if row[0] != row[1] else "second"} side of the closing at '
           f'`{STAR[s]}` after a word: `{rowd}` after `w\'`')
    bc = back_comb(rowd, "w'")
    return (f"{wrapdoc(doc)}\ntheorem {name} (w' : Word) :\n    ETie {dual_left(row)}\n      {bc} :="
            f"\n  etrans (elift (Word.tri w' {a} {b}) {c} {d} {e} {f}) (elift w' {a} {b} {c} (Word.tri {d} {e} {f}))\n")


def dual_thm(name, row, s, front):
    lhs = comb(row, 'w')
    rhs = dual_left(row)
    doc = (f'the duality of the frame takes the {"first" if front else "second"} side of the closing at `{s}`, the row '
           f'`{row}` before `w`, to that row read backwards with `x` and `z` exchanged, after the dual `w\'` of `w`')
    return (f'{wrapdoc(doc)}\ntheorem {name} {{w w\' : Word}} (h : TDual x y z w w\') :\n    TDual x y z {lhs}\n'
            f'      {rhs} :=\n  {dual_proof(row)}\n')


def comb3(row):
    return f'(Word.tri {row[0]} {row[1]} {row[2]})'


# ---- Twelve3
def twelve3():
    extra = ''.join(f'    (∀ (w : Word), R {comb((b+s+a)*2, "w")}\n      {comb(s*6, "w")}) →\n' for s, a, b in NB)
    extra += ''.join(f'    (∀ (w : Word), R {back_comb((b+s+a)*2)}\n      {back_comb(s*6)}) →\n' for s, a, b in NB)
    names = ['cx', 'cy', 'cz', 'dx', 'dy', 'dz']
    out, us = tie_file('TwelveTie', 'w', extra, names,
                       'the centre tie of the frame `(x, y, z)` with the closing of twelve legs: at each leg `s`, the '
                       'row `bsa` twice is tied to six legs `s`, `zxy.zxy ~ xxxxxx`, `xyz.xyz ~ yyyyyy`, '
                       '`yzx.yzx ~ zzzzzz`, before every word and after every word. The closings are premises of the '
                       'shell, clauses of this tie, not derived from the centre tie')
    body = out[0]
    for j, (s, a, b) in enumerate(NB):
        r = b + s + a
        body += ('\n' + wrapdoc(f'the closing at `{s}`, before every word: `{r}.{r} ~ {s*6}`, a clause of `TwelveTie`, '
                 'a premise of the shell and not derived from the centre tie') + f'\ntheorem wclose_{s} (w : Word) :'
                 f'\n    TwelveTie x y z {comb(r*2, "w")}\n      {comb(s*6, "w")} :=\n  fun {us(10 + j)} => h w\n')
    for j, (s, a, b) in enumerate(NB):
        r = b + s + a
        body += ('\n' + wrapdoc(f'the closing at `{s}`, after every word: `{r}.{r} ~ {s*6}`, a clause of `TwelveTie`, '
                 'a premise of the shell and not derived from the centre tie') + f'\ntheorem wclose_back_{s} (w : Word) :'
                 f'\n    TwelveTie x y z {back_comb(r*2)}\n      {back_comb(s*6)} :=\n  fun {us(13 + j)} => h w\n')
    for s, a, b in NB:
        r = b + s + a
        for side, row, pr in (('', r * 2, ''), ("'", s * 6, "'")):
            body += '\n' + dual_thm(f'wclose_dual_{s}{pr}', row, s, side == '')
            body += '\n' + comb_thm(f'wclose_comb_{s}{pr}', row, s)
    for s, a, b in NB:
        r = b + s + a
        t6 = comb(s * 6, 'W')
        bodyp = (f'wtrans (wback (wpush (wpush (wpush (wclose_{s} W)))))\n'
                 f'    (wtie (six_rows_{s} W))')
        body += '\n' + thm(f'twelve_{s}', f'`{s*12} ~ lap.lap`: twelve legs `{s}` are two laps in the closing of '
                           f'twelve legs, with nothing read back: the last six are the row `{r}` twice, which '
                           'completes the first six to two laps', comb(s * 12), comb(LAP * 2), bodyp, tie='TwelveTie')
    # the push, as in Tri3
    out0 = body.replace('/-- the centre tie is inside `TwelveTie` -/',
                        '/-- congruence in the last place, with the first two kept -/\n'
                        'theorem wpush {a b u v : Word} (h : TwelveTie x y z u v) : TwelveTie x y z (Word.tri a b u) '
                        '(Word.tri a b v) :=\n  wcong (wrefl a) (wrefl b) h\n\n/-- the centre tie is inside `TwelveTie` -/')
    head = f'''module

prelude
public import Cube3

/-!
# The closing of twelve legs: the row bsa twice tied to six legs gives twelve legs to two laps

Over `Tri3` and `Cube3`. At each leg `s`, with `a` the next leg and `b` the one before in the turn
`x -> y -> z -> x`, the closing ties the row `bsa` taken twice to the leg taken six times:

    zxy.zxy ~ xxxxxx        xyz.xyz ~ yyyyyy        yzx.yzx ~ zzzzzz

Each side is a row of six legs, not a word, so the closing is written as the centre tie writes its pairs: before
every word `w`, as the comb `[m1 m2 [m3 m4 [m5 m6 w]]]`, and after every word, as `[w m1 [m2 m3 [m4 m5 m6]]]`,
every place read alike. The closings after a word are the duals of those before a
word: the duality exchanges the closings at `x` and `z` and keeps the one at `y`. `TwelveTie x y z` is the centre tie
`TTie x y z` with these six clauses. The closings are premises of the shell: clauses of its tie, not derived from the
centre tie. Nothing is read back, and no neutral is written.

**What is proved here.**
- the rules of `TwelveTie` as theorems, `wpush`, and `wtie`: the centre tie is inside it;
- `wclose_dual_*`, `wclose_comb_*`: the duality of the frame takes each side of a closing before a word to a row read
  backwards after the dual word, which the lift reads as the side of the closing after a word at the dual leg: the
  six clauses are one family, closed under the duality as the centre tie is;
- `twelve_x`, `twelve_y`, `twelve_z`: twelve legs `s` are two laps, `yx.yx.yx.yx.yx.yx`, before every word. The last
  six legs are closed to the row `bsa` twice, and six legs `s` followed by `bsa.bsa` are two laps in the centre tie
  alone (`six_rows_*` of `Cube3`).

Under `prelude`: no inductive type, no recursor, no `Eq`, `Or`, `And`, `Exists`, no axiom.
-/

@[expose] public section

namespace Tristar3

'''
    return head + out0 + '\nend\n\nend Tristar3\n\n' + prints(out0)


if __name__ == '__main__':
    if not check():
        sys.exit('an identity failed its exact check')
    print('ALL PASS')
    if '--check' in sys.argv[1:]:
        sys.exit(0)
    d = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'ternary')
    for name, f in (('Cube3', cube3), ('Flat3', flat3), ('Twelve3', twelve3)):
        open(os.path.join(d, name + '.lean'), 'w').write(f())
        print('wrote', name)
