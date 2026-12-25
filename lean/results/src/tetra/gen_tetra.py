"""The tetrahedral assembly over the lines of the prelude: the gluing's clauses as premises, closed ties at the pivots.

  python3 -I gen_tetra.py PRELUDE OUT.lean       (PRELUDE: prelude/Prelude.lean, whose lines are copied word for word)

Six words a, ..., f stand on the TriStars a b e, a d f, c d e, c b f; the far pairs (a, c), (b, d), (e, f) share no
TriStar. The clause of the TriStar at its load l, with m another load and n the third, is the premise
`g_mln : K [m l [l l l]] [l l [l n l]]`, a closed tie at its pivot as the prelude writes its exchanges; `Base6.exch_of`
reads it in front of every word over the five lines that name no letter. Each theorem but the instances takes as
binders the clauses it uses, and nothing else beside the lines, so each is a derived rule (a tie as a binder):

  bond4_mlll_k  k^4 m l^3 w ~ k^4 l^3 m w, for each far pair (l, m) and each load k crossing it, from four clauses;
                the chain of clause steps is a shortest one, found by a breadth-first search on the strings;
  bond_mlll_k   m l^3 w ~ l^3 m w: bond4 with k k pulled off in front, twice (the far clause);
  sq_qp         q^6 W ~ p^6 W at two loads q, p of one TriStar, from three of its clauses: the lap of the general
                lemmas (Spine.Centre.lap);
  sqfar_lm      l^6 W ~ m^6 W at a far pair, the lap at two TriStars through a load that crosses the pair;
  glue_mln_of_T the clause g_mln in front of every word, from the clause of the TriStar T that the far partners
                carry to it and the congruences of those far pairs, by compatibility alone;
  at a = c = x, b = d = y, e = f = z (Lean's T, F, B) and at the cubes of these letters, each clause an exchange of the
  prelude or ThmEN's cube clause at the pivot [L L L]: there each far pair is one word, so bond4, bond and sqfar have
  the same word on both sides, reflexivity (Base6.refl), and are not written; the instances sq_qp_letters, sq_qp_cubes
  of the sixth powers at two loads of each TriStar are chains over the eleven lines, the same three
  congruences at every TriStar, since each TriStar stands on the three letters.

The other placement of the loads (the count of four TriStars at r = 3): one load on each vertex, four words p, q, r, s on the TriStars
p q r, p q s, p r s, q r s, the clause at the load l with m another and n the third the premise
`v_mln : K [m l [l l l]] [l l [l n l]]`. Any two TriStars share two loads l, m; their clauses at l with m have one left
side, so the Euclidean rule, the front cancellation and the middle cancellation tie their third loads:

  vert_nn'_at_l n ~ n' from v_mln and v_mln', over the five lines that name no letter, for each pair n, n' of the four
                loads and each of the two common loads l as the pivot (12); the four loads are congruent.

A path of steps is written by the chain engine `lean/results/src/shells/chainlib.py`: each step a rule in front of
every word at an even place, or at an odd place inside a pad, the middle then cancelled (`cancel_2`).
"""
import itertools
import os
import re
import sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'shells'))
import chainlib as C  # noqa: E402
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..'))
from relabel import relabel  # noqa: E402

PRE, OUT = sys.argv[1], sys.argv[2]
TRI = ['abe', 'adf', 'cde', 'cbf']
FAR = {'a': 'c', 'c': 'a', 'b': 'd', 'd': 'b', 'e': 'f', 'f': 'e'}
LOADS = 'abcdef'
B5 = 'carry pullF pullB meet nest'


def lines_of(pre, names):
    """the declarations `(name : type)` of the prelude's lines, word for word"""
    text = open(pre, encoding='utf-8').read()
    out = []
    for n in names:
        m = re.search(r'\(' + n + r' : [^\n]*\)', text)
        assert m, n
        out.append(m.group(0))
    return out


FIVE = lines_of(PRE, ['carry', 'pullF', 'pullB', 'meet', 'nest'])

# the 24 clauses, in the order of the TriStars and their loads
CL = []
for t in TRI:
    for l in t:
        o = [x for x in t if x != l]
        for m, n in ((o[0], o[1]), (o[1], o[0])):
            CL.append((m, l, n))
CLN = ['g_%s%s%s' % c for c in CL]


def ctype(m, l, n): return f'K (tri {m} {l} (tri {l} {l} {l})) (tri {l} {l} (tri {l} {n} {l}))'


def exch(g): return f'(Base6.exch_of {B5} {g})'


C.RULES.clear()
for (m, l, n), g in zip(CL, CLN):
    C.RULES[g] = C.Rule(g, [m, l, l, l], [l, l, l, n], (lambda g: lambda w: f'({exch(g)} {w})')(g))


def run(s, moves, pad):
    s = list(s); ps = []
    for nm, off, rev in moves:
        s, p = C.step(s, C.RULES[nm], off, rev, pad=pad)
        ps.append(p)
    return s, C.chain(ps)


def binders(prem):
    """the premises in the order of CLN, then the far pairs"""
    out = []
    for g in CLN:
        if g in prem: out.append(f'({g} : {ctype(*g[2:])})')
    for h, (x, y) in (('hac', 'ac'), ('hbd', 'bd'), ('hef', 'ef')):
        if h in prem: out.append(f'({h} : K {x} {y})')
    return out


def args(prem):
    return ' '.join([g for g in CLN if g in prem] + [h for h in ('hac', 'hbd', 'hef') if h in prem])


THMS = []      # (section, text)
PREM = {}      # theorem name -> premises
TABLE = []


INFO = {}      # theorem name -> (extra binders, conclusion)


def theorem(sec, name, doc, prem, extra, concl, proof):
    PREM[name] = set(prem)
    INFO[name] = (extra, concl)
    bs = binders(prem) + extra
    head = f'theorem {name}'
    sig = ''.join('\n    ' + b for b in bs)
    THMS.append((sec, f'/-- {doc} -/\n{head}{sig} :\n    {concl} :=\n  {proof}\n'))


def call(name, *rest):
    a = args(PREM[name])
    return '(' + ' '.join(x for x in [name, B5, a] + list(rest) if x) + ')'

# the bonds
for l in 'acbdef':
    m = FAR[l]
    for k in LOADS:
        if k in (l, m): continue
        s, t = [k] * 4 + [m, l, l, l, 'w'], [k] * 4 + [l, l, l, m, 'w']
        mv = C.path(s, t, CLN, depth=10)
        used = sorted(set(x[0] for x in mv), key=CLN.index)
        end, pf = run(s, mv, pad=k)
        assert end == t
        n4 = f'bond4_{m}{l * 3}_{k}'
        theorem('five', n4, f'`{k * 4} {m} {l * 3} w ~ {k * 4} {l * 3} {m} w` in front of every word: {len(mv)} clause steps',
                used, ['(w : Word)'], f'K {C.R(s)} {C.R(t)}', pf)
        nb = f'bond_{m}{l * 3}_{k}'
        theorem('five', nb, f'the far clause `{m} {l * 3} w ~ {l * 3} {m} w` in front of every word: `{n4}`, `{k} {k}` '
                'pulled off in front twice', used, ['(w : Word)'], f'K {C.R([m, l, l, l, "w"])} {C.R([l, l, l, m, "w"])}',
                f'(pullF {k} {k} _ _ (pullF {k} {k} _ _ {call(n4, "w")}))')
        TABLE.append(f'{nb}: {len(mv)} steps at the places {[x[1] for x in mv]}, the clauses {" ".join(used)}')

# the sixth powers at two loads of a TriStar: Spine.Centre.lap with r q^3 ~ q^3 p, r p^3 ~ p^3 q, q r^3 ~ r^3 p
for t in TRI:
    for q, p in itertools.combinations(t, 2):
        r = next(x for x in t if x not in (q, p))
        gs = [f'g_{r}{q}{p}', f'g_{r}{p}{q}', f'g_{q}{r}{p}']
        theorem('five', f'sq_{q}{p}', f'the sixth powers of `{q}` and `{p}` in front of every word, at the TriStar `{t}`: '
                'three of its clauses, the lap', gs, ['(W : Word)'],
                f'K {C.R([q] * 6 + ["W"])} {C.R([p] * 6 + ["W"])}',
                f'(Spine.Centre.lap {B5} {" ".join(exch(g) for g in gs)} W)')
        TABLE.append(f'sq_{q}{p}: the clauses {" ".join(gs)}')


def sq(x, y, W):
    """K x^6 W ~ y^6 W at two loads of one TriStar"""
    if f'sq_{x}{y}' in PREM: return call(f'sq_{x}{y}', W)
    return C.SY(call(f'sq_{y}{x}', W))


for l, m in (('a', 'c'), ('b', 'd'), ('e', 'f')):
    k = next(x for x in LOADS if x not in (l, m) and any({l, x} <= set(t) for t in TRI)
             and any({m, x} <= set(t) for t in TRI))
    p1, p2 = sq(l, k, 'W'), sq(k, m, 'W')
    used = set()
    for nm in re.findall(r'\((sq_\w+)', p1 + p2): used |= PREM[nm]
    theorem('five', f'sqfar_{l}{m}', f'the sixth powers of the far pair `{l}`, `{m}` in front of every word, through the '
            f'load `{k}`: two laps', used, ['(W : Word)'], f'K {C.R([l] * 6 + ["W"])} {C.R([m] * 6 + ["W"])}',
            C.TR(p1, p2))
    TABLE.append(f'sqfar_{l}{m}: through {k}')

# (2) the clauses carried by the far pairs: compatibility alone
HF = {('a', 'c'): 'hac', ('b', 'd'): 'hbd', ('e', 'f'): 'hef'}


def h(x, y):
    """K x y for x and y equal or a far pair"""
    if x == y: return None
    if (x, y) in HF: return HF[(x, y)]
    return C.SY(HF[(y, x)])


def hp(x, y): return h(x, y) or C.RF(x)


def cong(p1, p2, p3): return f'(cong3 {B5} {p1} {p2} {p3})'


for t in TRI:
    for (m, l, n), g in zip(CL, CLN):
        if {m, l, n} == set(t): continue
        m0, l0, n0 = [x if x in t else FAR[x] for x in (m, l, n)]
        g0 = f'g_{m0}{l0}{n0}'
        assert g0 in CLN and {m0, l0, n0} == set(t)
        hs = {HF.get((x, FAR[x])) or HF.get((FAR[x], x)) for x in (m, l, n) if x not in t}
        left = cong(hp(m, m0), hp(l, l0), cong(hp(l, l0), hp(l, l0), C.RF('w')))
        right = cong(hp(l0, l), hp(l0, l), cong(hp(l0, l), hp(n0, n), C.RF('w')))
        theorem('five', f'glue_{m}{l}{n}_of_{t}', f'the clause `{m} {l * 3} w ~ {l * 3} {n} w` from `{g0}` of the '
                f'TriStar `{t}` and the far pairs', {g0} | hs, ['(w : Word)'],
                f'K {C.R([m, l, l, l, "w"])} {C.R([l, l, l, n, "w"])}',
                C.chain([left, f'({exch(g0)} w)', right]))

# the other placement: one load on each vertex, p, q, r, s; two TriStars on two common vertices tie their third loads
VL = 'pqrs'
VERT = []


def vtri(x): return ''.join(sorted(x, key=VL.index))


for n, n2 in itertools.combinations(VL, 2):
    common = [x for x in VL if x not in (n, n2)]
    for l in common:
        m = next(x for x in common if x != l)
        g1, g2 = f'v_{m}{l}{n}', f'v_{m}{l}{n2}'
        pf = (f'cancel_2 {B5} {l} {l} {n} {n2} (pullF {l} {l} _ _ '
              f'{C.TR(C.SY(g1), g2)})')
        VERT.append(f'/-- `{n} ~ {n2}`: the TriStars `{vtri(m + l + n)}` and `{vtri(m + l + n2)}` share the loads `{l}`, '
                    f'`{m}`; their clauses at `{l}` with `{m}`\nhave one left side, so `[{l} {l} [{l} {n} {l}]] ~ '
                    f'[{l} {l} [{l} {n2} {l}]]`, then the front and the middle cancellation -/\n'
                    f'theorem vert_{n}{n2}_at_{l}\n    ({g1} : {ctype(m, l, n)})\n    ({g2} : {ctype(m, l, n2)}) :\n'
                    f'    K {n} {n2} :=\n  {pf}\n')
        TABLE.append(f'vert_{n}{n2}_at_{l}: the clauses {g1} {g2}')

# the instances: a = c = x, b = d = y, e = f = z (Lean's T, F, B), and at the cubes of these letters. Each clause
# g_mln is then the prelude's exchange at the images of m, l, n, or the cube clause of ThmEN at the pivot [L L L].
IMG = {'a': 'T', 'c': 'T', 'b': 'F', 'd': 'F', 'e': 'B', 'f': 'B'}
LOADS6 = ['eBTF', 'eFTB', 'eTFB', 'eBFT', 'eTBF', 'eFBT']
L11 = B5.split()[:3] + LOADS6 + B5.split()[3:]


def at(word, cubes):
    return re.sub(r'\b([a-f])\b', lambda m: f'(tri {IMG[m.group(1)]} {IMG[m.group(1)]} {IMG[m.group(1)]})'
                  if cubes else IMG[m.group(1)], word)


def load(g, cubes):
    m, l, n = (IMG[x] for x in g[2:])
    if not cubes: return f'e{m}{l}{n}'
    return f'(ThmEN.cube_e{m}{l}{n} {" ".join(L11)} (tri {l} {l} {l}))'


def sides(concl):
    """the two words of `K u v`, each a bracketed term or a name"""
    s, out = concl[2:], []
    while s:
        s = s.lstrip()
        n = 0
        for i, ch in enumerate(s):
            n += (ch == '(') - (ch == ')')
            if n == 0 and (ch == ')' or i + 1 == len(s) or s[i + 1] == ' '):
                break
        out.append(s[:i + 1])
        s = s[i + 1:].lstrip()
    assert len(out) == 2, concl
    return out


# At the assignment each far pair is one letter, so a congruence whose two sides become the same word is reflexivity
# there (Base6.refl) and is not written: the far clauses, their four-cube forms and the sixth powers at far pairs.
INST = []
for name in [n for n in INFO if re.match(r'(bond4?|sq|sqfar)_', n)]:
    extra, concl = INFO[name]
    for cubes, tag in ((False, 'letters'), (True, 'cubes')):
        u, v = sides(at(concl, cubes))
        if u == v: continue
        prf = call(name, *[x.split()[0].strip('(') for x in extra])
        for g in CLN:
            prf = re.sub(r'\b' + g + r'\b', load(g, cubes), prf)
        sig = ''.join(' ' + x for x in extra)
        INST.append(f'/-- `{name}` at the {tag}: a = c = x, b = d = y, e = f = z'
                    + (', each word its cube' if cubes else '') + f' -/\ntheorem {name}_{tag}{sig} :\n    '
                    f'{at(concl, cubes)} :=\n  {prf}\n')

LINES11 = lines_of(PRE, L11)
SIG = '{Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop}'
text = ['module', '', 'prelude', 'public import Base6', 'public import ENative', 'public import SpineCentre', '',
        '/-! The tetrahedral assembly over the lines of the prelude (written by `src/tetra/gen_tetra.py`). Six words `a`, '
        '..., `f`\nstand on the TriStars `a b e`, `a d f`, `c d e`, `c b f`; the far pairs `(a, c)`, `(b, d)`, `(e, f)` '
        'share none.\nThe clause of a TriStar at its load `l`, with `m` another load and `n` the third, is the premise '
        '`g_mln`,\n`[m l [l l l]] ~ [l l [l n l]]`, a closed tie at its pivot as the prelude writes its exchanges; '
        '`Base6.exch_of`\nreads it in front of every word. Each theorem of `Five` takes the clauses it uses, and the congruences '
        'of far pairs it\nuses, as binders: a derived rule. The far clauses (`bond_*`, from `bond4_*`) and the sixth '
        'powers (`sq_*`,\n`sqfar_*`) over the five lines that name no letter; each clause from one TriStar\'s clause '
        'and the far pairs\n(`glue_*_of_*`). At the letters, `a = c = x`, `b = d = y`, `e = f = z` (Lean\'s `T`, `F`, `B`), and at their cubes, each far '
        'pair is one\nword, so the far clauses and the sixth powers at far pairs are reflexivity there (`Base6.refl`) '
        'and are not\nwritten; the sixth powers at two loads of a TriStar, with its clauses given by the exchanges of the '
        'prelude or\n`ThmEN`\'s cube clauses (`sq_*_letters`, `sq_*_cubes`), are chains over the eleven lines,\nthe same '
        'three congruences at each of the four TriStars. Each is derived from the assembly once; a member that one '
        'before it in\nthis file carries is read from it, and no earlier file is read for it. -/', '', '@[expose] public section', '', 'set_option linter.unusedSectionVars false', '',
        'namespace Tristar3', 'namespace Tetra', '',
        '/-- the middle place cancels: the carry, the nest and the two pulls -/',
        f'theorem cancel_2 {SIG}', '    ' + FIVE[0], '    ' + FIVE[1], '    ' + FIVE[2], '    ' + FIVE[3],
        '    ' + FIVE[4] + ' (p r u v : Word)',
        '    (h : K (tri p u r) (tri p v r)) : K u v :=',
        '  pullF p p u v (pullB r p _ _ (Base6.trans meet nest pullF (nest p p u r p)',
        '    (Base6.trans meet nest pullF (carry _ _ p p h) (Base6.symm meet nest pullF (nest p p v r p)))))', '',
        'section Five', f'variable {SIG}', 'variable ' + FIVE[0], '  ' + FIVE[1], '  ' + FIVE[2],
        'variable ' + FIVE[3], '  ' + FIVE[4], 'include ' + B5, 'variable {a b c d e f : Word}', '',
        '/-- compatibility at the three places: the carries at the first, the middle and the third place -/',
        'theorem cong3 {u u\' t t\' v v\' : Word} (h1 : K u u\') (h2 : K t t\') (h3 : K v v\') :',
        '    K (tri u t v) (tri u\' t\' v\') :=',
        f'  {C.chain([C.C1("t", "v", "h1"), C.C2("u\'", "v", "h2"), C.C3("u\'", "t\'", "h3")])}', '']
text += [x for s, x in THMS if s == 'five']
text += ['end Five', '', '/-! The other placement: one load on each vertex, `p`, `q`, `r`, `s`, on the TriStars `p q r`, '
         '`p q s`, `p r s`,\n`q r s`. The clause of a TriStar at its load `l`, with `m` another load and `n` the third, '
         'is the premise\n`v_mln`. Two TriStars share two loads; their clauses at one of them, with the other, tie their '
         'third loads.\nEach theorem takes the two clauses it uses as binders: a derived rule over the five lines that '
         'name no letter. -/',
         'section Vertices', f'variable {SIG}', 'variable ' + FIVE[0], '  ' + FIVE[1], '  ' + FIVE[2],
         'variable ' + FIVE[3], '  ' + FIVE[4], 'include ' + B5, 'variable {p q r s : Word}', '']
text += VERT
text += ['end Vertices', '', 'section Letters',
         'variable {Word : Type} {tri : Word → Word → Word → Word} {F B T : Word} {K : Word → Word → Prop}',
         'variable ' + LINES11[0]] + ['  ' + x for x in LINES11[1:]] + ['include ' + ' '.join(L11), '']
text += INST
text += ['end Letters', '', 'end Tetra', 'end Tristar3', '']
names = re.findall(r'^theorem (\S+)', '\n'.join(text), re.M)
text += [f'#print axioms Tristar3.Tetra.{n}' for n in names]
# the pass reads this file alone: what the assembly derives is what the file shows, so no chain of an earlier file is
# cited for it (../../../relabel.py)
open(OUT, 'w', encoding='utf-8').write(relabel('\n'.join(text) + '\n')[0])
print('\n'.join(TABLE))
print(f'Tetra: {len(names)} theorems')
