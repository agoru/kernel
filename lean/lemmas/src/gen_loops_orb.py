"""Write Loops: the closing loops of LoopsChain (the laps, the turns, the backs, the 18 squares and the 6
hexagons), with the relabellings read as frames. Usage:
  gen_loops_orb.py IN.lean OUT.lean OUT.tsv
IN.lean is LoopsChain as gen_loops.py writes it; the namespace written is Loops. The loops go through
../../relabel.py, with the files built before Loops as earlier ones. IN.lean is then written again, each chain one
application of the chain that carries it (a loop of Loops, or the chain of an earlier file that the loop is read
from), so LoopsChain proves no loop a second time.

A relabelling s of the letters carries the six lines onto themselves, so every loop read at the frame (s F, s B, s T)
is a theorem: one application, the lines exchanged with the letters. A lap or a turn is one application of a centre
lemma of SpineCentre (`lap`, `turn_cube`), which names no letter. The loops close on one or two laps of `T`, and s
moves them to laps of `s T`; the laps tie (`lap_F`, `lap_B`, the first two loops), so a loop at the relabelled word is
the loop read at s and then each lap of `s T` carried to the lap of `T` at its place, the innermost first (the
congruence at each row above it). Read so, the written loops are images of each other: under the exchange of `F` and
`B`, which fixes `T` and the lap, exactly; under the rotations of T, F, B, up to the laps. A loop is written as the
image of the first loop before it of which it is one (exactly, else up to the laps), and otherwise keeps its proof.
No axiom."""
import itertools, os, re, sys, textwrap
SRC, OUT, TSV = sys.argv[1:4]
NS = 'Loops'
DOC = textwrap.fill(
    'The closing loops. With `lap u = [T T [T T [T T u]]]`, at each word `X` of three letters other than a letter\'s '
    'cube the lines give a loop that `X X` closes, one tie of two words of one length in front of every word: '
    '`X X y x w ~ x y lap w` at the words with a repeated letter `p` (`square_X`), `x` and `y` turns, or reverses of '
    'turns, of two TriStars at the load `p`; and `X X z y x w ~ x y z lap w` at the words of three letters '
    '(`hexagon_X`), with the three TriStars at one load. The turn of the k-th TriStar at the load `p` is '
    '`p^k r^3 p^(3-k)` and its reverse `p^k q^3 p^(3-k)`, `r` the letter before `p` and `q` the letter after it in the '
    'order `T, F, B`. Beside them: the laps of `F` and `B` tie to the lap of `T` (`lap_F`, `lap_B`), the turn of the '
    'first TriStar is one word at the three loads (`turn_TF`, `turn_FB`), and a turn and then its reverse are two laps '
    '(`back_*`). Each is a theorem over the eleven lines. A lap or a turn is one application of `Spine.Centre.lap` or '
    '`Spine.Centre.turn_cube`, unless a chain of an earlier file carries it, which it is then read from (the note '
    'below); a loop that is the image of an earlier one '
    'under a relabelling of the letters is that loop read at the relabelled frame, each lap of a moved `T` carried back '
    'to the lap of `T` by `lap_F` or `lap_B` at its place; the other loops are chains of the exchanges and the laps, '
    'each step checked by Lean. Each statement is that of the chain written by `gen_loops.py`.', 118,
    initial_indent='/-! ', subsequent_indent='') + ' -/'
src = open(SRC, encoding='utf-8').read()
head, rest = src.split('\n/--', 1)
rest = '/--' + rest
body_end = rest.rindex('\nend Lines')
blocks = re.findall(r'(/--(?:(?!-/).)*?-/\n)?theorem (\S+) (\(\w+ : Word\)) : (.*?) :=\n  (.*?)\n(?=/--|theorem |$)',
                    rest[:body_end + 1], re.S)
assert len(blocks) == len(re.findall(r'^theorem ', src, re.M)), (len(blocks))
LINES = ['eBTF', 'eFTB', 'eTFB', 'eBFT', 'eTBF', 'eFBT']
ALL = 'carry pullF pullB meet nest ' + ' '.join(LINES)
PERMS = [dict(zip('FBT', p)) for p in itertools.permutations('FBT') if p != ('F', 'B', 'T')]
def relabel(s, p): return re.sub(r'\b([FBT])\b', lambda m: p[m.group(1)], s)
def lap(c, v): return f'(tri {c} {c} (tri {c} {c} (tri {c} {c} {v})))'

def parse(s):
    toks = re.findall(r'\(|\)|[A-Za-z_][A-Za-z0-9_]*', s)
    def term(i):
        if toks[i] == '(':
            assert toks[i + 1] == 'tri'
            a, i = term(i + 2); b, i = term(i); c, i = term(i)
            return ('tri', a, b, c), i + 1
        return toks[i], i + 1
    assert toks[0] == 'K'
    l, i = term(1); r, j = term(i)
    return l, r
def show(t): return t if isinstance(t, str) else '(tri ' + ' '.join(show(x) for x in t[1:]) + ')'
def spine_rows(t):
    """the rows along the third places of a right side, and the word at its end"""
    rows = []
    while not isinstance(t, str):
        rows.append((show(t[1]), show(t[2]))); t = t[3]
    return rows, t
def rebuild(rows, v):
    for a, b in reversed(rows): v = f'(tri {a} {b} {v})'
    return v
def lapfix(rhs, c, s_rhs):
    """the right side ending in k laps of c tied to the one ending in k laps of T, when that is the right side s_rhs:
    a proof (the laps carried one at a time, the innermost first, each by lap_c under the rows above it) and k"""
    rows, v = spine_rows(rhs)
    n = 0
    while n < len(rows) and rows[len(rows) - 1 - n] == (c, c): n += 1
    for k in range(n // 3, 0, -1):
        above = rows[:len(rows) - 3 * k]
        if rebuild(above + [('T', 'T')] * (3 * k), v) != show(s_rhs): continue
        steps = []
        for j in range(k, 0, -1):
            inner = v
            for _ in range(k - j): inner = lap('T', inner)
            h = f'(lap_{c} {ALL} {inner})'
            for a, b in reversed(above + [(c, c)] * (3 * (j - 1))):
                h = f'(Base6.c3_of carry pullF pullB meet nest _ _ {a} {b} {h})'
            steps.append(h)
        h = steps[-1]
        for st in reversed(steps[:-1]): h = f'(Base6.trans meet nest pullF {st} {h})'
        return h, k
    return None, 0

THIRD = {frozenset(x): y for x, y in (('FB', 'T'), ('FT', 'B'), ('BT', 'F'))}
# the source's lines: ties at their pivots (the prelude's), each passed to a lemma of SpineCentre at every word by
# Base6.exch_of, or lines stated at every word, passed as they are
TIES = '(eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))' in head
assert TIES or '(eBTF : ∀ w : Word, K (tri B T (tri T T w)) (tri T T (tri T F w)))' in head
def ex(a, b, c):
    e = 'e' + a + b + c
    return f'(Base6.exch_of carry pullF pullB meet nest {e})' if TIES else e


def centre(s, var):
    """the loop as one application of a centre lemma of SpineCentre (the lap, the turn with its cubes grouped), else None"""
    for q, p in itertools.permutations('FBT', 2):
        r = THIRD[frozenset(p + q)]
        if s == f'K {lap(q, var)} {lap(p, var)}':
            return (f'Spine.Centre.lap carry pullF pullB meet nest {ex(r, q, p)} {ex(r, p, q)} {ex(q, r, p)} {var}',
                    f'three turns behind the lap of `{r}`, pulled off: `Spine.Centre.lap` at ({p}, {q}, {r})')
        c = lambda x: f'(tri {x} {x} {x})'
        if s == f'K (tri {c(p)} {c(q)} {var}) (tri {c(q)} {c(r)} {var})':
            return (f'Spine.Centre.turn_cube carry pullF pullB meet nest {ex(p, q, r)} {var}',
                    f'one exchange: `Spine.Centre.turn_cube` at ({p}, {q}, {r})')
    return None


stmt = {}
out, rows = [], []
done = []
for doc, n, b, s, pf in blocks:
    var = re.match(r'\((\w+) : Word\)', b).group(1)
    new, kind, src_n = pf, 'chain', '-'
    cen = centre(s, var)
    if cen is not None:
        new, kind, src_n = cen[0], 'centre', cen[1]
        doc = re.sub(r'( \([^()]*\))? -/\n$', f' ({cen[1]}) -/\n', doc or '/-- -/\n')
    for m in done if kind == 'chain' else []:
        if rows[[r[0] for r in rows].index(m)][1] != 'chain': continue
        bm, sm = stmt[m]
        if bm != b: continue
        for p in PERMS:
            t = relabel(sm, p)
            lines = ' '.join(l[0] + ''.join(p[c] for c in l[1:]) for l in LINES)
            tr = f'@{NS}.{m} Word tri {p["F"]} {p["B"]} {p["T"]} K carry pullF pullB meet nest {lines} {var}'
            if t == s:
                new, kind, src_n = tr, 'frame', f'{m} at ({p["F"]}, {p["B"]}, {p["T"]})'
                break
            if p['T'] != 'T':
                lt, rt = parse(t); ls, rs = parse(s)
                if lt != ls: continue
                fix, k = lapfix(rt, p['T'], rs)
                if fix is None: continue
                new = f'Base6.trans meet nest pullF ({tr})\n    {fix}'
                kind, src_n = 'frame-lap', f'{m} at ({p["F"]}, {p["B"]}, {p["T"]}), lap_{p["T"]}' + (' twice' if k == 2 else f' {k} times' if k > 2 else '')
                break
        if kind != 'chain': break
    if kind in ('frame', 'frame-lap'):
        doc = f'/-- `{n}`: `{src_n.split(" at ")[0]}` read at the relabelling (F, B, T) -> {src_n.split(" at ")[1].split("),")[0].rstrip(")")})' + \
              (', the lap carried back to the lap of `T`' if kind == 'frame-lap' else '') + ' -/\n'
    stmt[n] = (b, s); done.append(n)
    out.append(f'{doc or ""}theorem {n} {b} : {s} :=\n  {new}\n')
    rows.append((n, kind, src_n, len(pf), len(new)))
hdr = head.replace('namespace LoopsChain', f'namespace {NS}')
if any(r[1] == 'centre' for r in rows):
    assert 'public import Base6\n' in hdr
    hdr = hdr.replace('public import Base6\n', 'public import Base6\npublic import SpineCentre\n', 1)
hdr = re.sub(r'/-!.*?-/', lambda m: DOC, hdr, count=1, flags=re.S)
tail = rest[body_end:].replace('end LoopsChain', f'end {NS}').replace('Tristar3.LoopsChain.', f'Tristar3.{NS}.')
# the loops go through ../../relabel.py, with the files built before Loops as earlier: a loop that a chain written
# before it carries (in such a file, or a loop before it) is that chain applied
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..'))
import relabel as rl  # noqa: E402
before = rl.priors_of(*rl.EARLIER[:rl.EARLIER.index('lemmas/' + NS)])
loops = rl.relabel(hdr + '\n' + ''.join(out) + tail, before)[0]
# a lap or a turn read from a chain of an earlier file: its doc names that chain alone, and no centre lemma
loops = re.sub(r' \((?:three turns behind|one exchange)[^()]*\([FBT], [FBT], [FBT]\)\)(?= \(`)', '', loops)
if 'Spine.Centre.' not in re.sub(r'/-.*?-/', '', loops, flags=re.S):      # no proof names a centre lemma
    loops = loops.replace('public import SpineCentre\n', '', 1)
open(OUT, 'w', encoding='utf-8').write(loops)
# IN.lean, read above, is then written again, each of its chains one application of the chain that carries it: a
# loop of OUT.lean, or the chain of an earlier file that loop is read from; LoopsChain keeps its statements
open(SRC, 'w', encoding='utf-8').write(rl.relabel(src, before + [(NS, loops)])[0])
with open(TSV, 'w', encoding='utf-8') as f:
    f.write('name\tkind\tfrom\tsrc_chars\tout_chars\n')
    for r in rows: f.write('\t'.join(map(str, r)) + '\n')
k = {}
for r in rows: k[r[1]] = k.get(r[1], 0) + 1
print(f'LOOPS:{len(rows)}:{k.get("chain", 0)}:{k.get("frame", 0)}:{k.get("frame-lap", 0)}:{k.get("centre", 0)}:'
      f'{sum(r[3] for r in rows)}:{sum(r[4] for r in rows)}')
