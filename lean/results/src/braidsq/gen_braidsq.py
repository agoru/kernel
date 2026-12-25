"""The braid relation from the congruence of squares over the eleven lines.

  python3 -I gen_braidsq.py PRELUDE OUT.lean     (PRELUDE: prelude/Prelude.lean, whose lines are copied word for word)

At two letters a, b, the premise is one congruence of squares in front of one word, `[a a w0] ~ [b b w0]`;
`ClosingEquiv.sq_front` carries it in front of every word. The path from `b b a b a` to `b b b a b` is a shortest one
over the six clauses and the squares, found by a breadth-first search on strings (the chain engine
`lean/results/src/shells/chainlib.py`); two of its steps are clauses, the others squares. The pull in front along
`b b` then gives `[a b a] ~ [b a b]`. Each theorem takes the premise as a binder: a derived rule.
"""
import itertools
import os
import re
import sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'shells'))
import chainlib as C  # noqa: E402

PRE, OUT = sys.argv[1], sys.argv[2]
B5 = 'carry pullF pullB meet nest'
L11 = ['carry', 'pullF', 'pullB', 'eBTF', 'eFTB', 'eTFB', 'eBFT', 'eTBF', 'eFBT', 'meet', 'nest']


def lines_of(pre, names):
    """the declarations `(name : type)` of the prelude's lines, word for word"""
    text = open(pre, encoding='utf-8').read()
    out = []
    for n in names:
        m = re.search(r'\(' + n + r' : [^\n]*\)', text)
        assert m, n
        out.append(m.group(0))
    return out


LINES = lines_of(PRE, L11)
for nm, r in list(C.RULES.items()):
    r.term = (lambda nm: lambda w: f'(Base6.exch_of {B5} {nm} {w})')(nm)
CLAUSES = list(C.RULES)

THMS, TABLE = [], []
for a, b in itertools.permutations('TFB', 2):
    C.RULES['sq'] = C.Rule('sq', [a, a], [b, b], (lambda a, b: lambda w: f'(ClosingEquiv.sq_front {B5} {a} {b} w0 h {w})')(a, b))
    s, t = [b, b, a, b, a], [b, b, b, a, b]
    mv = C.path(s, t, CLAUSES + ['sq'], depth=14)
    end, pf = C.run(s, mv)
    assert end == t
    used = [m[0] for m in mv if m[0] != 'sq']
    THMS.append(f'/-- `[{a} {a} w0] ~ [{b} {b} w0]` gives the braid relation `[{a} {b} {a}] ~ [{b} {a} {b}]`: '
                f'{len(mv)} steps, the clauses {" ".join(used)}, then the pull along `{b} {b}` -/\n'
                f'theorem braid_{a}{b} (w0 : Word) (h : K (tri {a} {a} w0) (tri {b} {b} w0)) :\n'
                f'    K (tri {a} {b} {a}) (tri {b} {a} {b}) :=\n'
                f'  pullF {b} {b} _ _ {pf}\n')
    TABLE.append(f'braid_{a}{b}: {len(mv)} steps {[(m[0], m[1]) for m in mv]}')

text = ['module', '', 'prelude', 'public import Base6', 'public import ClosingEquiv', '',
        '/-! The braid relation from the congruence of squares (written by `src/braidsq/gen_braidsq.py`): at two letters '
        '`a`, `b`,\nthe premise `[a a w0] ~ [b b w0]`, in front of one word, gives `[a b a] ~ [b a b]` over the eleven '
        'lines, by two clauses and the squares in front of every word (`ClosingEquiv.sq_front`) '
        'and the pull in front.\nEach theorem takes the premise as a binder: a derived rule. -/', '',
        '@[expose] public section', '', 'set_option linter.unusedSectionVars false', '',
        'namespace Tristar3', 'namespace BraidSquares', '',
        '/-- the middle place cancels: the carry, the nest and the two pulls -/',
        'theorem cancel_2 {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop}']
text += ['    ' + x for x in lines_of(PRE, ['carry', 'pullF', 'pullB', 'meet'])]
text += ['    ' + lines_of(PRE, ['nest'])[0] + ' (p r u v : Word)',
        '    (h : K (tri p u r) (tri p v r)) : K u v :=',
        '  pullF p p u v (pullB r p _ _ (Base6.trans meet nest pullF (nest p p u r p)',
        '    (Base6.trans meet nest pullF (carry _ _ p p h) (Base6.symm meet nest pullF (nest p p v r p)))))', '',
        'variable {Word : Type} {tri : Word → Word → Word → Word} {F B T : Word} {K : Word → Word → Prop}',
        'variable ' + LINES[0]] + ['  ' + x for x in LINES[1:]] + ['include ' + ' '.join(L11), '']
text += THMS
text += ['end BraidSquares', 'end Tristar3', '']
names = re.findall(r'^theorem (\S+)', '\n'.join(text), re.M)
text += [f'#print axioms Tristar3.BraidSquares.{n}' for n in names]
open(OUT, 'w', encoding='utf-8').write('\n'.join(text) + '\n')
print('\n'.join(TABLE))
print(f'BraidSquares: {len(names)} theorems')
