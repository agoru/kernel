#!/usr/bin/env python3
"""Writes `NativeMergeCycle.lean` and `AxiomsCycle.lean`: the kernel's ties behind the centre condition of the merge's
pull-back cycle.

The chains are written with `gen.py`'s chain writer, read from its source as a library (no bytecode, no path lookup):
a chain between two strings is found by a search on strings, each step one rule of the law at one place, and Lean
checks every term. The law is the kernel's (Prelude3 at the Q6 side); a clause behind a word or a square, where a chain
uses one, is the kernel's theorem of that name in `ternary/Q6`.

    python3 -I gen_cycle.py           write the files
    python3 -I gen_cycle.py --check   compare the files with what would be written
"""
import os, sys, types

HERE = os.path.dirname(os.path.abspath(__file__))
_OV = os.path.join(HERE, 'oversort.py'); OV = {}
exec(compile(open(_OV, encoding='utf-8').read(), _OV, 'exec'), OV)
_path = os.path.join(HERE, 'gen.py')
g = types.ModuleType('gen'); g.__file__ = _path
exec(compile(open(_path, encoding='utf-8').read(), _path, 'exec'), g.__dict__)

env = g.lawenv()
def front(s): return g.combT(list(s), 'w')
def staged(stages):
    """a chain through the listed strings, each followed by the word `w`, found between consecutive ones"""
    return g.trans(*[g.chain(env, list(a) + ['w'], list(b) + ['w'], g.LAWRULES) for a, b in zip(stages, stages[1:])])

TH, NAMES = [], []
def add(name, stages, doc):
    TH.append(g.thm(name, "(w : Word)", front(stages[0]), front(stages[-1]), staged(stages), g.LAWNAMES, doc))
    NAMES.append(name)

M = {'x': 'xxz', 'y': 'yyx', 'z': 'zzy'}
TAU = {'x': {'x': 'x', 'y': 'z', 'z': 'y'}, 'y': {'x': 'z', 'y': 'y', 'z': 'x'}, 'z': {'x': 'y', 'y': 'x', 'z': 'z'}}
for a in 'xyz':
    for b in 'xyz':
        img = ''.join(TAU[a][c] for c in M[b])
        add(f"cube_moves_{a}_{M[b]}", [a * 3 + M[b], img + a * 3],
            f"`{a * 3} {M[b]} ~ {img} {a * 3}` in front of every word: the cube of `{a}` carries the merged `{b}` to a doubled act")
for a, b in [('x', 'z'), ('y', 'x'), ('z', 'y')]:
    same = "; the same statement as `Q6Merge.merge_turn`" if a + b == 'yx' else ""
    add(f"merged_pair_{a}{b}", [M[a] + M[b], a * 3 + b * 3],
        f"`{M[a]} {M[b]} ~ {a * 3} {b * 3}` in front of every word: the merge of `{a}{b}` is two cubes{same}")
for a, b in [('x', 'z'), ('y', 'x'), ('z', 'y')]:
    left, right = a + a + b + b + b + a, a + a + TAU[b][a] + b * 3
    add(f"doubled_pair_{a}{b}{a}", [left, right],
        f"`{left[:3]} {left[3:]} ~ {right[:3]} {right[3:]}` in front of every word: a merged letter and a doubled act give a doubled act and a cube")
yx = M['y'] + M['x']
add('merge_lap', [yx * 3, 'yyyxxx' + yx * 2, 'yyyxxx' * 2 + yx, 'yyyxxx' * 3,
                  'yyyzzzxxxxxxyyyxxx', 'yyyzzzyxxxxxxyyxxx', 'yyyzzzyyxxxxxxyxxx', 'yyyzzzyyyxxxxxxxxx',
                  'xxxyyyyyyxxxxxxxxx', 'x' * 18],
    "the merge of M's lap, `(yyx xxz)^3`, is `x^18`, the cube of the centre `x^6`, in front of every word; the same "
    "statement as `Q6Merge.close_yx`, at fewer rules")

TEXT = """The kernel's ties behind the centre condition of the merge's pull-back cycle.

The cycle: the merge `x -> xxz, y -> yyx, z -> zzy` pushes the law of M into the kernel's law (`NativeMerge`), and a
reading of the kernel's words back into M on a finite set of sheets pulls it back: each letter at each sheet carries a
word of M, its label, and a next sheet; each rule of the law, read from every sheet, ends at one sheet and its two
label products are ties of M, and each merged letter read from the base sheet returns there reading its own letter times a lap. These
theorems are the kernel's side of why the reading needs sheets that the centre turns:

| theorem | what |
|---|---|
| `cube_moves_<a>_<m>` | the cube of a letter carries a merged letter to a doubled act, `aaa m ~ m' aaa` (nine) |
| `merged_pair_<a><b>` | the merge of `xz`, `yx`, `zy` is two cubes, `xxz zzy ~ xxx zzz` and the like |
| `doubled_pair_<a><b><a>` | `xxz zzx ~ xxy zzz` and the like: a merged letter and a doubled act give a doubled act and a cube |
| `merge_lap` | the merge of M's lap, `(yyx xxz)^3`, is `x^18`, the cube of the centre `x^6` |

Read together, in a model: a reading whose sheets the merged letters keep still keeps them still under every doubled act
(the first nine, with the sheets a group's action) and then under every cube (the next six), so it reads the centre
`x^6` on each sheet as a word of M that commutes with every word of M and whose cube is M's lap (`merge_lap`). M's
central words are the powers of its lap, and none is a cube root of it; a cube root of the lap, such as `y x`, turns the loads.
So the reading turns its sheets by the centre, in 3-cycles. That argument is about readings and M's centre, and is not
a statement here; these are closed ties of the kernel's law, nothing more.

Under `prelude`: no inductive type declared, no recursor named, no `Eq`, `Or`, `And`, `Exists`, no axiom."""

FILES = {
    'NativeMergeCycle.lean': g.header(['Q6'], "The merge's pull-back cycle: the kernel's ties behind the centre condition", TEXT)
        + "\nsection\n" + g.LAW + "\n\n" + "\n".join(TH) + "\nend\n\nend Tristar3\n",
    'AxiomsCycle.lean': "module\n\nimport all NativeMergeCycle\nopen Tristar3\n" + "".join(f"#print axioms {n}\n" for n in NAMES),
}
bad = 0
for f, text in FILES.items():
    path = os.path.join(HERE, f)
    text = OV['over_var'](text)
    if '--check' in sys.argv:
        if not os.path.exists(path) or open(path, encoding='utf-8').read() != text: print('DIFFERS', f); bad = 1
    else:
        open(path, 'w', encoding='utf-8').write(text)
sys.exit(bad)
