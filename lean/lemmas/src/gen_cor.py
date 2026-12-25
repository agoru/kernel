"""Write SpineCor: the kernel's theorems that the spine covers, proved as corollaries of the spine lemmas (SpineSix)
over the prelude's eleven lines, each beside the reading of the kernel's own proof (SixRead) at the same statement.
Usage: gen_cor.py KDIR SIXREAD OUT.lean OUT.tsv PATHS

KDIR     the kernel's modules over a variable sort of words, as prelude/gen_kernel.py writes them
SIXREAD  the kernel's theorems read over the six lines (prelude/SixRead.lean)
PATHS    the chains of the ties of strings (paths.tsv, written by search_str.py)

A corollary's statement is the kernel's statement at the frame (x, y, z) = (T, F, B), the tie R read as K, written
once by this script and used twice: as the type of the corollary `Cor.N` and as the type of `Cor.N_reading`, which is
the kernel's proof read over the lines (`RG.Six.N`). Both compile, so the corollary proves the kernel theorem's own
statement. No corollary names `RG.Six.N` for any N it replaces: the script checks that every reading a corollary body
names is one that is kept.

The families (each row of OUT.tsv: name, family, spine lemma, the theorem it starts from, kernel proof chars):
  behind   a theorem whose two sides are rows behind a word, from its twin with the rows in front (flip_rows)
  pull     a pull along a pair of words: an instance of the line pullF or pullB
  act1     a letter carried across a cube: the clause read as the act of the cube (clause2)
  act2/3   the tower: the act of [P P P] from the acts of P (act3)
  centre1  [P P V] ~ [Q Q V] at cubes: the regrouping (sq3) and the square tie of letters (tie_SF, kept)
  centre2/3 the tower of centres (pow3)
  cube     the regrouping of the square of a cube (sq3): centre*_cube_*, unnest3_*
  colourF  the clause at the frame of cubes: swap_clause of row3 of clause2 of two lines
  colourSF the square tie at cubes, three times (rep3 of centre1)
"""
import os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from kparse import load, parse_tie
from classify import classify, front_rows, behind_rows
from regroup import regroup as regroup_chain, leaves, comb, comb_of
from frames import frame_matches

KDIR, SIXREAD, OUT, TSV, PATHS = sys.argv[1:6]
th = load(KDIR)
th.pop('of', None)
cls = classify(th)
six = open(SIXREAD, encoding='utf-8').read()
readings = dict(re.findall(r'^def (\S+) := (.*)$', six, re.M))

ORDER = ['tri', 'F', 'B', 'T', 'K', 'carry', 'pullF', 'pullB', 'eBTF', 'eFTB', 'eTFB', 'eBFT', 'eTBF', 'eFBT',
         'meet', 'nest']
LET = {'x': 'T', 'y': 'F', 'z': 'B'}
TH = {'x': 'x', 'y': 'y', 'z': 'z'}
THIRD = {('x', 'y'): 'z', ('y', 'x'): 'z', ('x', 'z'): 'y', ('z', 'x'): 'y', ('y', 'z'): 'x', ('z', 'y'): 'x'}

def tr(s):
    s = re.sub(r'\bR\b', 'K', s)
    return re.sub(r'\b([xyz])\b', lambda m: LET[m.group(1)], s)

def show(t):
    if isinstance(t, tuple): return '(tri ' + ' '.join(show(a) for a in t[1:]) + ')'
    return LET.get(t, t)

LINES = {'eBTF', 'eFTB', 'eTFB', 'eBFT', 'eTBF', 'eFBT'}
def used(text):
    """the section variables a text names, with those their types name (Lean includes them too)"""
    s = {v for v in ORDER if re.search(r'(?<![\w.])' + v + r'(?![\w\'])', text)}
    if s & ({'carry', 'pullF', 'pullB', 'nest'} | LINES): s.add('tri')
    if s & LINES: s |= {'F', 'B', 'T'}
    if s & ({'carry', 'pullF', 'pullB', 'nest', 'meet'} | LINES): s.add('K')
    return [v for v in ORDER if v in s]

def line(b, a, c):
    """the line `b a a a ~ a a a c` at the frame, by its name"""
    return 'e' + LET[b] + LET[a] + LET[c]

R6 = '(Base6.refl meet nest pullF)'
L5 = 'carry pullF pullB meet nest'
def exo(n, *a):
    """the line n, a closed tie at its pivot, at every word (Base6.exch_of), applied to the words a"""
    return f'(Base6.exch_of {L5} {n}' + ''.join(' ' + x for x in a) + ')'
def symm(h): return f'(Spine.symm {R6} meet {h})'
def trans(a, b):
    if a is None: return b
    if b is None: return a
    return f'(Spine.trans {R6} meet {a} {b})'

cor = {}      # name -> (family, lemma, source, body)
order = []

def reading(n):
    return readings[n]

def call(n):
    """a reference to the theorem n: its corollary when it has one, otherwise its reading"""
    if n in cor:
        stmt = tr(th[n]['stmt']); bind = tr(th[n]['binders'])
        args = ' '.join(used(stmt + ' ' + bind + ' ' + cor[n][3]))
        return f'(Cor.{n} {args})'
    args = ' '.join(used(reading(n)))
    return f'(RG.Six.{n} {args})'

def add(n, fam, lemma, src, body):
    cor[n] = (fam, lemma, src, body); order.append(n)

def var_of(n):
    m = re.findall(r'\((\w+) : Word\)', th[n]['binders'])
    return m

# the chains of rewritings at every place of a string (paths.tsv, written by search_str.py): each step a line or a
# square tie, applied in front of every word at an even place (the congruence) or one place further in (shift4,
# shift6); a prefix of rows, when there is one, pulled in front at the end
PATHS_ROWS = [l.rstrip('\n').split('\t') for l in open(PATHS, encoding='utf-8') if l.strip()]
def c3(a, b, h): return f'(Base6.c3_of {L5} _ _ {show(a)} {show(b)} {h})'
def chain_proof(name, prefix, steps):
    l, r = parse_tie(th[name]['stmt'])
    ls = leaves(l)
    flip = prefix.startswith('flip:')
    if flip:
        W0, t = ls[0], prefix.split(':')[1]
        s, tail = ''.join(ls[1:]), [t]
    else:
        i = 0
        while i < len(ls) and ls[i] in 'xyz': i += 1
        s, tail = ''.join(ls[:i]), ls[i:]
        if prefix != '-': s = prefix + s
    s0 = s
    steps_l, used_m, states = [], [], []
    for st in steps.split():
        m, d, j = st.split(':'); j = int(j)
        if m.startswith('e'):
            u, v = next((u, v) for (n_, u, v) in LINEDEF if n_ == m); h = exo(m)
        else:
            a_, b_ = m.split('_')[2:4]; u, v = a_ * 6, b_ * 6; h = call(m)
        if d == 'b': u, v = v, u
        assert s[j:j + len(u)] == u, (name, st, s)
        if j % 2 == 0:
            core = f'({h} _)' if d == 'f' else symm(f'({h} _)')
            low = j
        else:
            after = (s + '\0')[j + len(u)]
            n_atom = show(after) if after != '\0' else show(tail[0])
            # the tie in front of the next word, the word the place lemma reads it at
            hn = f'({h} {n_atom})' if d == 'f' else symm(f'({h} {n_atom})')
            core = f'(Spine.Six.shift{len(u)} {L5} {hn} {show(s[j - 1])} {n_atom} _)'
            low = j - 1
        states.append(s); steps_l.append((low, core)); used_m.append(m)
        s = s[:j] + v + s[j + len(u):]
    r_ls = leaves(r)
    if flip: assert [W0] + list(s) == r_ls, (name, s)
    else: assert list((s[len(prefix):] if prefix != '-' else s)) + tail == r_ls, (name, s)
    def emit(i0, i1, base):
        # the steps i0..i1 touch no letter before base: a run that leaves the row at base alone is carried under it
        pieces, i = [], i0
        while i < i1:
            if steps_l[i][0] >= base + 2:
                k = i
                while k < i1 and steps_l[k][0] >= base + 2: k += 1
                row = states[i][base:base + 2]
                pieces.append(c3(row[0], row[1], emit(i, k, base + 2))); i = k
            else:
                pieces.append(steps_l[i][1]); i += 1
        body = None
        for p_ in reversed(pieces): body = p_ if body is None else trans(p_, body)
        return body
    body = emit(0, len(steps_l), 0) if steps_l else None
    if flip:
        # the flip: L and R with the pad t t behind are the letters in front of t, behind the word W0
        FL, FR = comb_of(list(s0) + tail), comb_of(list(s) + tail)
        hl = regroup_chain(('tri', l, t, t), ('tri', W0, FL, t), show)
        hr = regroup_chain(('tri', r, t, t), ('tri', W0, FR, t), show)
        R6r = f'({R6.strip("()")} _)'
        body = (f'(Spine.Six.flip_rows {L5} {show(W0)} {show(t)} {hl or R6r} {hr or R6r} '
                f'{body or R6r})')
        return body, sorted(set(used_m))
    if prefix != '-':
        for k in range(len(prefix) // 2):
            body = f'(pullF {show(prefix[2 * k])} {show(prefix[2 * k + 1])} _ _ {body})'
    # the two sides regrouped to combs at the ends, when they are not
    body = trans(regroup_chain(l, comb(l), show), trans(body, regroup_chain(comb(r), r, show))) \
        if body is not None else regroup_chain(l, r, show)
    return body, sorted(set(used_m))
LINEDEF = []
for b_, a_ in [('y', 'x'), ('z', 'x'), ('x', 'y'), ('z', 'y'), ('x', 'z'), ('y', 'z')]:
    LINEDEF.append((line(b_, a_, THIRD[(b_, a_)]), b_ + a_ * 3, a_ * 3 + THIRD[(b_, a_)]))
def strfam(n):
    return 'str-' + re.sub(r"_[xyz0-9_']*$", '', n).replace("'", 'p')
for n, prefix, steps in PATHS_ROWS:
    if n.startswith('tie_SF_'):
        body, ms = chain_proof(n, prefix, steps)
        add(n, 'square', f'{len(steps.split())} lines, 2 pulls', f'prefix {prefix}', body)

# the tower and the colours first, so that the behind twins read the corollaries
for p, q in [('x', 'y'), ('x', 'z'), ('y', 'x'), ('y', 'z'), ('z', 'x'), ('z', 'y')]:
    r = THIRD[(p, q)]
    n = f'act1_{p}_{q}'
    # [P q V] ~ [r P V] is the clause r p p p ~ p p p q read as the act of P, the sides exchanged
    add(n, 'act1', 'clause2', line(r, p, q), symm(f'(Spine.Six.clause2 {L5} {exo(line(r, p, q))} V)'))
for p, q in [('x', 'y'), ('y', 'z'), ('x', 'z')]:
    add(f'centre1_{p}_{q}', 'centre1', 'sq3', f'tie_SF_{p}_{q}',
        trans(f'(Spine.Six.sq3 {L5} {show(p)} V)',
              trans(f'({call(f"tie_SF_{p}_{q}")} V)', symm(f'(Spine.Six.sq3 {L5} {show(q)} V)'))))
for lv in (2, 3):
    for p, q in [('x', 'y'), ('x', 'z'), ('y', 'x'), ('y', 'z'), ('z', 'x'), ('z', 'y')]:
        r = THIRD[(p, q)]
        a = lambda u, v: call(f'act{lv-1}_{u}_{v}')
        add(f'act{lv}_{p}_{q}', f'act{lv}', 'act3', f'act{lv-1}_{p}_*',
            f'(Spine.Six.act3 {L5} ({a(p, q)} V) ({a(p, r)} V) ({a(p, q)} V) V)')
    for p, q in [('x', 'y'), ('y', 'z'), ('x', 'z')]:
        add(f'centre{lv}_{p}_{q}', f'centre{lv}', 'pow3', f'centre{lv-1}_{p}_{q}',
            f'(Spine.Six.pow3 {L5} ({call(f"centre{lv-1}_{p}_{q}")} V) V)')
def cube(p, k):
    w = show(p)
    for _ in range(k - 1): w = f'(tri {w} {w} {w})'
    return w
for k in (1, 2, 3):
    for p in 'xyz':
        add(f'centre{k}_cube_{p}', 'cube', 'sq3', '-', f'(Spine.Six.sq3 {L5} {cube(p, k)} V)')
for p in 'xyz':
    add(f'unnest3_{p}', 'cube', 'sq3', '-', f'(Spine.Six.sq3 {L5} {show(p)} w)')
for b, a in [('y', 'x'), ('z', 'x'), ('x', 'y'), ('z', 'y'), ('x', 'z'), ('y', 'z')]:
    c = THIRD[(b, a)]
    h1 = f'(Spine.Six.row3 {L5} (Spine.Six.clause2 {L5} {exo(line(b, a, c))} w) w)'
    h2 = f'(Spine.Six.row3 {L5} (Spine.Six.clause2 {L5} {exo(line(c, a, b))} w) w)'
    add(f'colour_F_{b}{a}', 'colourF', 'swap_clause', f'{line(b, a, c)},{line(c, a, b)}',
        f'(Spine.Six.swap_clause {L5} {h1} {h2} w)')
for p, q in [('x', 'y'), ('y', 'z')]:
    add(f'colour_SF_{p}_{q}', 'colourSF', 'rep3', f'centre1_{p}_{q}',
        f'(Spine.Six.rep3 {L5} ({call(f"centre1_{p}_{q}")} W) W)')

# the regroupings: the two sides have the same letters in the same order. A nesting at a word is the line `nest`
# there, or `Base6.n23`, or the glue (`Base6.glue_of`); any other is the chain of nestings that `regroup.py` writes.
for n in sorted(th):
    if n in cor or '→' in th[n]['stmt'] or '(h' in th[n]['binders']: continue
    l, r = parse_tie(th[n]['stmt'])
    if leaves(l) != leaves(r): continue
    S = show
    if isinstance(l[1], tuple) and isinstance(r[2], tuple) and (l[1][1], l[1][2], l[1][3], l[2], l[3]) == (r[1], r[2][1], r[2][2], r[2][3], r[3]):
        add(n, 'regroup', 'nest', '-', f'(nest {S(r[1])} {S(r[2][1])} {S(r[2][2])} {S(r[2][3])} {S(r[3])})')
    elif isinstance(l[2], tuple) and isinstance(r[3], tuple) and (l[1], l[2][1], l[2][2], l[2][3], l[3]) == (r[1], r[2], r[3][1], r[3][2], r[3][3]):
        add(n, 'regroup', 'n23', '-', f'(Base6.n23 {L5} {S(l[1])} {S(l[2][1])} {S(l[2][2])} {S(l[2][3])} {S(l[3])})')
    elif isinstance(l[1], tuple) and isinstance(r[3], tuple) and (l[1][1], l[1][2], l[1][3], l[2], l[3]) == (r[1], r[2], r[3][1], r[3][2], r[3][3]):
        add(n, 'regroup', 'glue', '-', f'(Base6.glue_of {L5} {S(l[1][1])} {S(l[1][2])} {S(l[1][3])} {S(l[2])} {S(l[3])})')
    else:
        add(n, 'regroup', 'regroup', '-', regroup_chain(l, r, S))

# the lines themselves, the congruence and the transitivity of the tie
for n in sorted(th):
    m = re.fullmatch(r'tie_F_([xyz])\1\1([xyz])', n)
    if m:
        a, c = m.group(1), m.group(2); b = THIRD[(a, c)]
        add(n, 'line', line(b, a, c), '-', symm(exo(line(b, a, c), 'w')))
add('tie_push', 'line', 'c3_of', '-', f'(Base6.c3_of {L5} _ _ a b h)')
add('tie_trans', 'line', 'trans', '-', trans('h', 'k'))
add('tie_back', 'line', 'symm', '-', symm('h'))

# the clause at the frame of the fifth powers, from the act of the cube on the letters (Pow.clause5)
for b, a in [('y', 'x'), ('z', 'x'), ('x', 'y'), ('z', 'y'), ('x', 'z'), ('y', 'z')]:
    c = THIRD[(b, a)]
    add(f'lv5F_{b}{a}', 'pow5', 'clause5', f'{line(b, a, c)},{line(c, a, b)}',
        f'(Spine.Pow.clause5 {L5} (Spine.Six.clause2 {L5} {exo(line(b, a, c))} w) (Spine.Six.clause2 {L5} {exo(line(c, a, b))} w) w)')

# the twists: the cube carries three letters in a row (conj3), each letter by the line read as its act, in front of W
def act(q, u):
    Q = show(q)
    if u == q: return f'(Base6.refl meet nest pullF (tri {Q} {Q} (tri {Q} {Q} W)))'
    return symm(exo(line(THIRD[(q, u)], q, u), "W"))
for n in sorted(th):
    m = re.fullmatch(r'twist_([xyz])_([xyz])([xyz])([xyz])', n)
    if m:
        q, u, c, w = m.groups()
        add(n, 'twist', 'conj3', '-', f'(Spine.Six.conj3 {L5} {act(q, u)} {act(q, c)} {act(q, w)} W)')

# the other ties of strings, each a chain of lines and square ties at places of the string
FRAME = frame_matches(th)   # read at a frame: left to the frame corollaries (gen_frame_cor.py)
for n, prefix, steps in PATHS_ROWS:
    if n.startswith('tie_SF_') or n in cor or n in FRAME or prefix.startswith('flip:'): continue
    body, ms = chain_proof(n, prefix, steps)
    k = len(steps.split())
    add(n, strfam(n), f'{k} step' + ('s' if k > 1 else '') + (', 1 pull' if prefix != '-' else ''),
        ' '.join(ms), body)

# the pulls
for n, (k, v) in sorted(cls.items()):
    if k != 'hyp': continue
    l, r = parse_tie(th[n]['binders'].split('(h1 : ')[1][:-1])
    if l[3] == 'u' and r[3] == 'v' and l[1:3] == r[1:3]:
        add(n, 'pull', 'pullF', '-', f'(pullF {show(l[1])} {show(l[2])} u v h1)')
    elif l[1] == 'u' and r[1] == 'v' and l[2:] == r[2:]:
        add(n, 'pull', 'pullB', '-', f'(pullB {show(l[2])} {show(l[3])} u v h1)')

# the behind theorems, each from its twin in front
fidx = {}
for n, (k, v) in cls.items():
    if k == 'front':
        fidx.setdefault((tuple(v[1]), tuple(v[2])), []).append((n, False))
        fidx.setdefault((tuple(v[2]), tuple(v[1])), []).append((n, True))
def reg(w, rows, t):
    if not rows: return f'({R6.strip("()")} (tri {w} {t} {w}))'
    a, b = rows[-1]
    return f'(Spine.Six.regstep pullF meet nest {reg(w, rows[:-1], f"(tri {show(a)} {show(b)} {t})")})'
for n, (k, v) in sorted(cls.items()):
    if k != 'behind' or n in cor: continue
    w, bl, br = v
    key = (tuple(bl), tuple(br))
    if key not in fidx: continue
    cands = sorted(fidx[key], key=lambda c: (c[0] not in cor, c[0]))
    twin, sw = cands[0]
    if n in FRAME and twin not in cor: continue   # a frame corollary (gen_frame_cor.py), not a kernel reading
    h = f'({call(twin)} {w})'
    if sw: h = symm(h)
    add(n, 'behind', 'flip_rows', twin + (' (sides exchanged)' if sw else ''),
        f'(Spine.Six.flip_rows {L5} {w} {w} {reg(w, bl, w)} {reg(w, br, w)} {h})')

# the ties behind every word that no twin in front gives: the letters read in front of a pad letter (flip_rows), their
# chain of rewritings, the two sides regrouped
for n, prefix, steps in PATHS_ROWS:
    if n in cor or not prefix.startswith('flip:'): continue
    body, ms = chain_proof(n, prefix, steps)
    k = len(steps.split())
    add(n, strfam(n), f'flip_rows, {k} step' + ('s' if k > 1 else ''), ' '.join(ms), body)

# the kernel proof sizes
size = {}
for f in sorted(os.listdir(KDIR)):
    if not (f.startswith('Q6') and f.endswith('.lean')): continue
    src = re.sub(r'/-.*?-/', '', open(os.path.join(KDIR, f), encoding='utf-8').read(), flags=re.S)
    for m in re.finditer(r'^theorem (\S+)(.*?):=\s*(.*?)(?=\n\s*\n|\ninclude|\Z)', src, re.S | re.M):
        size[m.group(1)] = len(m.group(3).strip())
relabel = set()
for f in sorted(os.listdir(KDIR)):
    if not (f.startswith('Q6') and f.endswith('.lean')): continue
    src = open(os.path.join(KDIR, f), encoding='utf-8').read()
    for m in re.finditer(r'/--(.*?)-/\s*theorem (\S+)', src, re.S):
        if re.search(r'read at the relabelling|one application', m.group(1)): relabel.add(m.group(2))

# no corollary names the reading of a theorem it replaces
for n in order:
    for m in re.findall(r'RG\.Six\.(\S+?)[ )]', cor[n][3]):
        assert m not in cor, (n, m)

HDR = '''module

prelude
public import SpineSix
public import SpinePow
public import SixRead

/-! The kernel theorems that the spine subsumes, as corollaries over the prelude's eleven lines (generated by
`lemmas/src/gen_cor.py`). Each corollary `N` proves the kernel theorem `N`'s own statement at the frame
(x, y, z) = (T, F, B): the statement is written once by the generator, as the type of `N` and of `N_reading`, the
kernel's proof read over the lines (`RG.Six.N`). No corollary names the reading of a theorem that is replaced here;
a corollary starts from the spine lemmas (`Spine.Six`), the lines, and the readings or corollaries of the theorems it
names in its family. No axiom. -/

set_option linter.unusedVariables false

@[expose] public section

namespace Tristar3
namespace Spine
namespace Cor

section TriStar
variable {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
variable (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
  (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
  (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
variable (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
  (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
  (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
  (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
  (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
  (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
variable (meet : ∀ a b c : Word, K a c → K b c → K a b)
  (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
'''
out = [HDR]
rows = []
for n in order:
    fam, lemma, src, body = cor[n]
    stmt, bind = tr(th[n]['stmt']), tr(th[n]['binders'])
    inc = [v for v in used(body) if v not in used(stmt + ' ' + bind)]
    names = re.findall(r'\((\w+(?: \w+)*) : ', bind)
    expl = ' '.join(' '.join(g.split()) for g in names)
    if inc: out.append(f'include {" ".join(inc)} in')
    out.append(f'/-- `{n}` ({th[n]["file"]}): `{lemma}` from {src} -/')
    out.append(f'theorem {n} {bind} :\n    {stmt} :=\n  {body}\n')
    rd = reading(n)
    rinc = [v for v in used(rd) if v not in used(stmt + ' ' + bind)]
    if rinc: out.append(f'include {" ".join(rinc)} in')
    out.append(f'/-- the kernel\'s proof of `{n}`, read over the lines, at the same statement -/')
    out.append(f'theorem {n}_reading {bind} :\n    {stmt} :=\n  RG.Six.{n} {" ".join(used(rd))} {expl}\n')
    rows.append((n, th[n]['file'], fam, lemma, src, size.get(n, 0), 'relabel' if n in relabel else 'chain',
                 len(body)))
out.append('end TriStar\n\nend Cor\nend Spine\nend Tristar3\n')
open(OUT, 'w', encoding='utf-8').write('\n'.join(out))
with open(TSV, 'w', encoding='utf-8') as o:
    o.write('name\tfile\tfamily\tlemma\tfrom\tkernel_chars\tkernel_kind\tspine_chars\n')
    for r in rows: o.write('\t'.join(map(str, r)) + '\n')
print(f'COR:{len(order)}')
