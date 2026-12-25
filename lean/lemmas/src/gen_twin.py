"""The exchange chi, instance by instance: each string theorem of the kernel that the spine proves by a chain of the
lines (paths.tsv) carried to the twin, as a chain of the twin's lines, compiled.

The twin is the left-sweeping law `x y y y ~ c c c x` (c the third letter, `tau_x(y)`), in place of the kernel's
`b a a a ~ a a a c`; its eleven lines are the kernel's with the six exchanges replaced by the twin's six (`wXYC`). chi
reads a string letter by letter, the letter at place i turned by tau of every letter before it:
chi(s)_i = (tau_{s_0} ... tau_{s_(i-1)})(s_i). It carries one step of the kernel's lines at place j to one step of the
twin's at the same place, the letters turned by the letters before them, since phi(b a a a) = phi(a a a c) and a
turning of the letters maps the twin's lines onto themselves. A guard in front, pulled at the end, is carried turned
back: the whole chain is turned by the inverse of phi of the guard, which leaves chi of the theorem's own words after
the guard. The script checks every step and both ends; Lean checks the chains. Each twin theorem is
`K (chi(s0) R) (chi(sn) R)` for the kernel theorem's `K (s0 R) (sn R)`, R its rest, untouched by every step and made
of word variables alone (checked): the theorem at R turned by phi(s0) is the image under chi of the kernel theorem
itself. Of the 629, 15 tie two groupings of the same letters (s0 = sn) and carry to a regrouping.

Over the twin's eleven lines. The rows behind a word
(`flip:`) are not carried: chi of a word in front of the letters turns them by an unknown phi.

Usage: gen_twin.py KDIR PATHS OUT.lean OUT.tsv"""
import os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from kparse import load, parse_tie
from regroup import leaves, comb_of

KDIR, PATHS, OUT, TSV = sys.argv[1:5]
th = load(KDIR); th.pop('of', None)
LET = {'x': 'T', 'y': 'F', 'z': 'B'}
THIRD = {('x', 'y'): 'z', ('y', 'x'): 'z', ('x', 'z'): 'y', ('z', 'x'): 'y', ('y', 'z'): 'x', ('z', 'y'): 'x'}
def tau(a, c): return c if c == a else THIRD[(a, c)]
def phi_apply(word, c):
    # (tau_{w0} ... tau_{w(n-1)})(c): the last letter's tau first
    for a in reversed(word): c = tau(a, c)
    return c
def chi(s): return ''.join(phi_apply(s[:i], s[i]) for i in range(len(s)))
def phi_inv(word, s):
    # the inverse of phi(word) on each letter of s: tau of the first letter first
    out = ''
    for c in s:
        for a in word: c = tau(a, c)
        out += c
    return out

# the kernel's lines (b a a a -> a a a c) and the twin's (x y y y -> c c c x), by window
QLINES = {}
for b_, a_ in [('y', 'x'), ('z', 'x'), ('x', 'y'), ('z', 'y'), ('x', 'z'), ('y', 'z')]:
    QLINES['e' + LET[b_] + LET[a_] + LET[THIRD[(b_, a_)]]] = (b_ + a_ * 3, a_ * 3 + THIRD[(b_, a_)])
TLINES = {}
for x_, y_ in [('x', 'y'), ('x', 'z'), ('y', 'x'), ('y', 'z'), ('z', 'x'), ('z', 'y')]:
    c_ = THIRD[(x_, y_)]
    TLINES['w' + LET[x_] + LET[y_] + LET[c_]] = (x_ + y_ * 3, c_ * 3 + x_)
TW = set(TLINES)
ORDER = ['tri', 'F', 'B', 'T', 'K', 'carry', 'pullF', 'pullB'] + sorted(TW) + ['meet', 'nest']
def used(text):
    s = {v for v in ORDER if re.search(r'(?<![\w.])' + v + r'(?![\w\'])', text)}
    if s & ({'carry', 'pullF', 'pullB', 'nest'} | TW): s.add('tri')
    if s & TW: s |= {'F', 'B', 'T'}
    if s & ({'carry', 'pullF', 'pullB', 'nest', 'meet'} | TW): s.add('K')
    return [v for v in ORDER if v in s]
show = lambda t: t if not isinstance(t, tuple) else '(tri ' + ' '.join(show(a) for a in t[1:]) + ')'
showl = lambda t: LET.get(t, t) if not isinstance(t, tuple) else '(tri ' + ' '.join(showl(a) for a in t[1:]) + ')'
R6 = '(Base6.refl meet nest pullF)'
L5 = 'carry pullF pullB meet nest'
def symm(h): return f'(Spine.symm {R6} meet {h})'
def trans(a, b):
    if a is None: return b
    if b is None: return a
    return f'(Spine.trans {R6} meet {a} {b})'
def c3(a, b, h): return f'(Base6.c3_of {L5} _ _ {LET[a]} {LET[b]} {h})'

done = {}   # twin theorem name -> (statement args text, body)
rows_out = []
def tw_call(n):
    stmt, body = done[n]
    return f'(tw_{n} {" ".join(used(stmt + " " + body))})'

def carry_row(n, prefix, steps):
    l, r = parse_tie(th[n]['stmt'])
    ls = leaves(l)
    i = 0
    while i < len(ls) and ls[i] in 'xyz': i += 1
    s0, tail = ''.join(ls[:i]), ls[i:]
    P = '' if prefix == '-' else prefix
    S = P + s0
    states, stepl = [S], []
    for st in steps.split():
        m, d, j = st.split(':'); j = int(j)
        if m.startswith('e'): u, v = QLINES[m]
        else: a_, b_ = m.split('_')[2:4]; u, v = a_ * 6, b_ * 6
        if d == 'b': u, v = v, u
        assert S[j:j + len(u)] == u, (n, st, S)
        S = S[:j] + v + S[j + len(u):]
        states.append(S); stepl.append((m, j, len(u)))
    sn = S[len(P):]
    assert all(not isinstance(t, tuple) and t not in 'xyz' for t in tail), (n, tail)
    assert list(sn) + tail == leaves(r), (n, sn, tail)
    # the twin chain: every state under chi, turned back by phi of the guard
    T = [phi_inv(P, chi(x)) for x in states]
    G = T[0][:len(P)]
    assert T[-1][:len(P)] == G, n
    assert T[0][len(P):] == chi(s0) and T[-1][len(P):] == chi(sn), n
    cores, kinds = [], []
    for k, (m, j, L) in enumerate(stepl):
        a, b = T[k], T[k + 1]
        assert a[:j] == b[:j] and a[j + L:] == b[j + L:], (n, k)
        wa, wb = a[j:j + L], b[j:j + L]
        if L == 4:
            hit = [(nm, 'f') for nm, (p, q) in TLINES.items() if (p, q) == (wa, wb)] + \
                  [(nm, 'b') for nm, (p, q) in TLINES.items() if (q, p) == (wa, wb)]
            assert len(hit) == 1, (n, k, wa, wb)
            h, dd = hit[0]
        else:
            pa, pb = wa[0], wb[0]
            assert wa == pa * 6 and wb == pb * 6, (n, k, wa, wb)
            key = '_'.join(sorted((pa, pb), key='xyz'.index))
            h, dd = tw_call(f'tie_SF_{key}'), ('f' if key == f'{pa}_{pb}' else 'b')
            assert f'tie_SF_{key}' in done, (n, key)
        kinds.append(h if L == 4 else 'tw_tie_SF')
        # a twin line is a tie in front of its own word: at a word by the tail, and passed whole to the place lemma;
        # a square tie is an earlier theorem, in front of every word
        at = (lambda x, h=h: f'(Spine.Six.tail4 {L5} {h} {x})') if L == 4 else (lambda x, h=h: f'({h} {x})')
        if j % 2 == 0:
            core = at('_') if dd == 'f' else symm(at('_'))
            low = j
        else:
            after = (a + '\0')[j + L]
            n_atom = LET[after] if after != '\0' else showl(tail[0])
            # the tie the place lemma takes: the line itself, or the square tie in front of the next word
            hl = h if L == 4 else at(n_atom)
            hn = hl if dd == 'f' else symm(hl)
            core = f'(Spine.Six.shift{L} {L5} {hn} {LET[a[j - 1]]} {n_atom} _)'
            low = j - 1
        cores.append((low, core))
    def emit(i0, i1, base):
        pieces, i = [], i0
        while i < i1:
            if cores[i][0] >= base + 2:
                k = i
                while k < i1 and cores[k][0] >= base + 2: k += 1
                row = T[i][base:base + 2]
                pieces.append(c3(row[0], row[1], emit(i, k, base + 2))); i = k
            else:
                pieces.append(cores[i][1]); i += 1
        body = None
        for p_ in reversed(pieces): body = p_ if body is None else trans(p_, body)
        return body
    body = emit(0, len(cores), 0) if cores else f'({R6} _)'
    for k in range(len(P) // 2):
        body = f'(pullF {LET[G[2 * k]]} {LET[G[2 * k + 1]]} _ _ {body})'
    vars_ = [t for t in tail if t not in 'xyz' and not isinstance(t, tuple)]
    seen = []
    for v in vars_:
        if v not in seen: seen.append(v)
    binders = ''.join(f' ({v} : Word)' for v in seen)
    lhs = showl(comb_of(list(chi(s0)) + tail)); rhs = showl(comb_of(list(chi(sn)) + tail))
    stmt = f'K {lhs} {rhs}'
    done[n] = (binders + ' ' + stmt, body)
    one_var = len(tail) == 1
    rows_out.append((n, 'prefix ' + P if P else '-', len(stepl), 'rest ' + ' '.join(map(str, tail)),
                     s0, sn, chi(s0), chi(sn)))
    return binders, stmt, body, s0, sn

rows = [l.rstrip('\n').split('\t') for l in open(PATHS, encoding='utf-8') if l.strip()]
rows = [r for r in rows if not r[1].startswith('flip:')]
rows.sort(key=lambda r: not r[0].startswith('tie_SF_'))
o = ['''module

prelude
public import SpineSix

/-! The exchange chi, instance by instance (generated by `lemmas/src/gen_twin.py`): each string theorem of the kernel that the spine
proves by a chain of the lines (paths.tsv), carried to the twin, the law `x y y y ~ c c c x`, as a chain of the twin's
lines at the same places, the letters turned by chi. Each of the twin's six exchanges (`wXYC`) is a tie in front of
one word, a word variable of its own (`vXYC`), taken to every word by `Spine.Six.tail4`. Over the
twin's eleven lines. No axiom. -/

set_option linter.unusedVariables false

@[expose] public section

namespace Tristar3
namespace Spine
namespace Twin

section TriStar
variable {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
variable (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
  (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
  (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)''']
tl = []
for nm in sorted(TW):
    p, q = TLINES[nm]
    t = 'v' + nm[1:]
    tl.append(f'  ({nm} : K (tri {LET[p[0]]} {LET[p[1]]} (tri {LET[p[2]]} {LET[p[3]]} {t})) '
              f'(tri {LET[q[0]]} {LET[q[1]]} (tri {LET[q[2]]} {LET[q[3]]} {t})))')
o.append('variable {' + ' '.join('v' + nm[1:] for nm in sorted(TW)) + ' : Word}')
o.append('variable' + '\n'.join(tl)[1:])
o.append('''variable (meet : ∀ a b c : Word, K a c → K b c → K a b)
  (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
''')
names = []
for n, prefix, steps in rows:
    binders, stmt, body, s0, sn = carry_row(n, prefix, steps)
    inc = [v for v in used(body) if v not in used(binders + ' ' + stmt)]
    if inc: o.append(f'include {" ".join(inc)} in')
    o.append(f'/-- `{n}` under chi: `{s0}` ~ `{sn}` read as `{chi(s0)}` ~ `{chi(sn)}` -/\n'
             f'theorem tw_{n}{binders} :\n    {stmt} :=\n  {body}\n')
    names.append(f'tw_{n}')
o.append('end TriStar\n\nend Twin\nend Spine\nend Tristar3\n')
o += [f'#print axioms Tristar3.Spine.Twin.{x}' for x in names]
open(OUT, 'w', encoding='utf-8').write('\n'.join(o) + '\n')
with open(TSV, 'w', encoding='utf-8') as f:
    for r in rows_out: f.write('\t'.join(map(str, r)) + '\n')
print(f'TWIN:{len(names)}:{sum(1 for r in rows_out if r[4] != r[5])}')
